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
private def s2749055 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1925315) (lf 57349) (lf 57349)) (lf 4094009381) (lf 6510223437) (lf 2056439)) (node (lf 1187977) (lf 29140413874196) (lf 14832853147) (lf 9445872513899808129212)) (node (lf 12282159239) (lf 8523341871) (lf 53332622934096) (lf 3260715)) (node (lf 88255274378863047984037892) (lf 15637995657) (lf 893035) (lf 11275624488))) (node (node (node (lf 873787397950718084) (lf 14362173526) (lf 873787397950718084) (lf 873787397950718084)) (lf 4228259887) (lf 6107619411) (lf 16443416757)) (node (lf 114908697059465) (lf 100617327796375) (lf 6510321741) (lf 9445881521099197104318)) (node (lf 87970997764232) (lf 4161241136) (lf 1876069) (lf 3260743)) (node (lf 56628540153895) (lf 12175328519692063703106) (lf 68726792429613) (lf 98967321215016))) (node (node (node (lf 13221798021) (lf 15772467302) (lf 13221798021) (lf 13221798021)) (lf 26941189333009) (lf 121510330785941) (lf 16577781943)) (node (lf 12013723795) (lf 12819325083) (lf 1135030266232471756) (lf 3350935)) (node (lf 12819112087) (lf 11953868503918561476612) (lf 1892455) (lf 3342687)) (node (lf 8486322024707295297670) (lf 7315497029) (lf 140203773452495) (lf 116560312827956))) (node (node (lf 13355901063) (lf 97318457409680) (lf 122609976631495) (lf 68727732019293)) (node (lf 12147925125) (lf 1024061) (lf 140202833862871) (lf 3244315)) (node (lf 319523) (lf 12027664488512300269574) (lf 7047274597) (lf 3342715)) (node (lf 876603) (lf 6375989319) (lf 59380607877168) (lf 12214689846)))) (node (node (node (node (lf 548871) (lf 17047249022) (lf 548871) (lf 548871)) (lf 12685025453) (lf 15101206735) (lf 2056419)) (node (lf 9887797121270329483268) (lf 9002857884217955877012) (lf 9224371956933029675162) (lf 69827243532351)) (node (lf 14429642899) (lf 12819325111) (lf 141302345490653) (lf 3277107)) (node (lf 125906229469349) (lf 1044949476048404616) (lf 1941739) (lf 548899))) (node (node (node (lf 2483200005) (lf 125359358771296) (lf 2483200005) (lf 2483200005)) (lf 7449600047) (lf 14698586323) (lf 974935)) (node (lf 7674638256168252850316) (lf 1499317) (lf 8389369941) (lf 17249059068)) (node (lf 14698373275) (lf 1597507) (lf 59930162274341) (lf 3195211)) (node (lf 88858040197222780681601030) (lf 1925325) (lf 130307497500845) (lf 116559507521576))) (node (node (node (lf 2617319431) (lf 16913358972) (lf 2617319431) (lf 2617319431)) (lf 3288703017) (lf 990909030104334484) (lf 8389615707)) (node (lf 1220629) (lf 1548349) (lf 53332690001999) (lf 3178765)) (node (lf 999903581619536014) (lf 13758931077) (lf 4353927054535982596166) (lf 3309933)) (node (lf 468396903785332744) (lf 14832771277) (lf 1144045712696983758) (lf 126455917625396))) (node (node (lf 1188959098322862084) (lf 3557187603) (lf 1108003719927611542) (lf 68727664771132)) (node (lf 954862087049461892) (lf 8389107757) (lf 17114603743) (lf 3227941)) (node (lf 1368227) (lf 13893165191) (lf 7047274537) (lf 100065222246416)) (node (lf 1532077) (lf 14966989007) (lf 1007715) (lf 14227767363)))) (node (node (node (node (lf 1204357) (lf 126458065109076) (lf 1204357) (lf 1204357)) (lf 11611185293) (lf 14027432081) (lf 1859763)) (node (lf 113809185431687) (lf 34638307581975) (lf 6510321755) (lf 572024230804963390)) (node (lf 14429905047) (lf 140200551833775) (lf 1013431976714698912) (lf 3350935)) (node (lf 125906229436549) (lf 647245) (lf 1941613) (lf 14362632278))) (node (node (node (lf 10000343173) (lf 138553498501216) (lf 10000343173) (lf 10000343173)) (lf 12819226791) (lf 14698569875) (lf 8523800631)) (node (lf 3422724115) (lf 1531963) (lf 139103053766869) (lf 3187075)) (node (lf 4093911061) (lf 811075) (lf 486445941139210276) (lf 3342667)) (node (lf 127005338443943) (lf 1794243) (lf 8523735143) (lf 126455112319016))) (node (node (lf 4765048839) (lf 401453) (lf 1098999269653250196) (lf 8255135803)) (node (lf 3556941829) (lf 4094124085) (lf 69825364418639) (lf 3178773)) (node (lf 6509830161) (lf 125908377247941) (lf 131407143297191) (lf 3342703)) (node (lf 128104984289447) (lf 15906611405) (lf 7449976881) (lf 139650057355316))) (node (node (lf 1122439) (lf 12282405043) (lf 6376104027) (lf 139105067180253)) (node (lf 1252030384766599174) (lf 138551150198964) (lf 140202699579599) (lf 3211559)) (node (lf 29140078370853) (lf 127008023109831) (lf 7047258153) (lf 117657408552976)) (node (lf 1925295) (lf 16040714439) (lf 811059) (lf 15033172035)))) (node (node (node (node (lf 1335431) (lf 139652204838996) (lf 1335431) (lf 1335431)) (lf 15906218125) (lf 1728595) (lf 16980549845)) (node (lf 13892706439) (lf 531454995955236886) (lf 53332555767885) (lf 140204578824383)) (node (lf 1319063) (lf 4228358193) (lf 1153045214430625952) (lf 3342661)) (node (lf 1368103) (lf 745551) (lf 8389501005) (lf 1335403))) (node (node (node (lf 11074117765) (lf 15772450916) (lf 11074117765) (lf 11074117765)) (lf 16040583343) (lf 50583239802948) (lf 17114783975)) (node (lf 10134659219) (lf 4228341787) (lf 139103053717709) (lf 3260675)) (node (lf 270233571573268492) (lf 1859779) (lf 8707908163813707907236) (lf 3211615)) (node (lf 127005338427527) (lf 5436448837) (lf 8523735087) (lf 139649252048936))) (node (node (lf 13355786375) (lf 401425) (lf 423386199232135190) (lf 16980598971)) (node (lf 10182981059645083369476) (lf 499765) (lf 123710025195735) (lf 3227927)) (node (lf 1843361) (lf 1630279) (lf 9076843046387410583718) (lf 3195259)) (node (lf 8560081976655523119240) (lf 1695823) (lf 60480388137040) (lf 117659958689846))) (node (node (lf 11342520453) (lf 12550824083) (lf 8255168603) (lf 139104127525053)) (node (lf 14429642899) (lf 4228341815) (lf 1843297) (lf 3326247)) (node (lf 55528088969221) (lf 14027382981) (lf 15638257833) (lf 15771762704)) (node (lf 1417261) (lf 8781650092566125265038) (lf 2056437) (lf 15435874371))))) (node (node (node (node (node (lf 155653) (lf 16912449603) (lf 155653) (lf 155653)) (lf 7315234853) (lf 53331750395921) (lf 2023651)) (node (lf 11342585993) (lf 32988905898004) (lf 14967070875) (lf 9335178535360133824700)) (node (lf 14429642887) (lf 69823216705591) (lf 53332622934048) (lf 3309867)) (node (lf 88255274414894044026257412) (lf 15638077637) (lf 909419) (lf 12080021539))) (node (node (node (lf 1409359877) (lf 15772336214) (lf 1409359877) (lf 1409359877)) (lf 7449485359) (lf 5839151123) (lf 2023543)) (node (lf 6493974569610265067656) (lf 105015642742935) (lf 8389402717) (lf 9445881518900173848766)) (node (lf 1269787) (lf 4161241120) (lf 59930162520101) (lf 3293511)) (node (lf 56627600613383) (lf 1695949) (lf 110016824868412175078228012) (lf 100066832859176))) (node (node (node (lf 7231862348606289805445) (lf 138553901154406) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 3288719401) (lf 117112149942421) (lf 16577650871)) (node (lf 14161207443) (lf 12550824091) (lf 1826911) (lf 3178761)) (node (lf 999887088542466190) (lf 11953940561512599404548) (lf 61029808365639) (lf 3195235)) (node (lf 1384489) (lf 5167947789) (lf 140203773452463) (lf 117659824472116))) (node (node (lf 13356032135) (lf 1466419) (lf 1108007568553951430) (lf 68726792364093)) (node (lf 14295408773) (lf 4094074925) (lf 15101321431) (lf 3326235)) (node (lf 417827) (lf 12027736546106338197510) (lf 7047274597) (lf 10939924496)) (node (lf 10994736881380318609442) (lf 7449731143) (lf 1007735) (lf 15772074038)))) (node (node (node (node (lf 548883) (lf 117661971955796) (lf 548883) (lf 548883)) (lf 11879686285) (lf 14027448465) (lf 2056403)) (node (lf 112161729912964) (lf 1499191) (lf 1810525) (lf 69826438225983)) (node (lf 118209782145171) (lf 140200551866551) (lf 141302345474257) (lf 3309875)) (node (lf 125905424130181) (lf 127556637982856) (lf 1958123) (lf 1335363))) (node (node (node (lf 4630683653) (lf 126458870415456) (lf 4630683653) (lf 4630683653)) (lf 4058562945784431820814) (lf 14295916691) (lf 974903)) (node (lf 7674638256168252850312) (lf 1499305) (lf 8389369933) (lf 17249059040)) (node (lf 119859250946194) (lf 565315) (lf 486445941139456068) (lf 3244363)) (node (lf 88859811084653856798556166) (lf 1695939) (lf 1067481769849749676) (lf 117659019165736))) (node (node (node (lf 4764803079) (lf 17046683755) (lf 4764803079) (lf 4764803079)) (lf 26941055115281) (lf 1098999269653364884) (lf 8389615675)) (node (lf 3556941843) (lf 4094124085) (lf 69825498701911) (lf 3293453)) (node (lf 999903581216882830) (lf 15369674949) (lf 4353927054535982596134) (lf 3342701)) (node (lf 468400752277372936) (lf 15906513101) (lf 1076488969238724782) (lf 12080472116))) (node (node (lf 9731907719) (lf 3959873587) (lf 1108007568553853078) (lf 563017030879117372)) (node (lf 1237015) (lf 139100906021045) (lf 140202699612375) (lf 3309861)) (node (lf 1466531) (lf 15503909063) (lf 7047274537) (lf 9664225296)) (node (lf 1925293) (lf 16040730831) (lf 1007699) (lf 14228676692)))) (node (node (node (node (lf 1335429) (lf 14227955796) (lf 1335429) (lf 1335429)) (lf 15906218149) (lf 123709085556881) (lf 1728691)) (node (lf 11745239183) (lf 279253416822489110) (lf 68725718605909) (lf 572024230268092478)) (node (lf 118209782145159) (lf 17114325175) (lf 1153045214564941984) (lf 3178821)) (node (lf 6641602578041397330052) (lf 630851) (lf 8389501029) (lf 15033720928))) (node (node (node (lf 11074084997) (lf 139653010145376) (lf 11074084997) (lf 11074084997)) (lf 11745419407) (lf 8043744303020015894674) (lf 7986798679)) (node (lf 5570207763) (lf 4228358203) (lf 123709890928845) (lf 3195139)) (node (lf 6241394709) (lf 1614019) (lf 130307497435301) (lf 3178833)) (node (lf 127005875314855) (lf 1925339) (lf 7449927759) (lf 11275165736))) (node (node (lf 9597689991) (lf 3288670225) (lf 1761367) (lf 114248139091603012690067514)) (node (lf 5704425477) (lf 68723570860085) (lf 12913153249393756520526) (lf 3293461)) (node (lf 794657) (lf 125907840311429) (lf 9076870068535266394310) (lf 3252619)) (node (lf 15637749927) (lf 14832738445) (lf 7449747505) (lf 12214362166))) (node (node (lf 11342520455) (lf 12148170899) (lf 6241869907) (lf 141304224653533)) (node (lf 1252047976952643590) (lf 138551150198956) (lf 14967038159) (lf 3227943)) (node (lf 55528357437477) (lf 127007486173319) (lf 860201) (lf 123154966773776)) (node (lf 1532067) (lf 13893165199) (lf 679987) (lf 15033983072)))) (node (node (node (node (lf 1597575) (lf 123159664394326) (lf 1597575) (lf 1597575)) (lf 8707709976289488437388) (lf 5839167571) (lf 16980549813)) (node (lf 13892968591) (lf 531458844581478422) (lf 68725987057749) (lf 9445881521099734106334)) (node (lf 1237129) (lf 4228358177) (lf 6913040483) (lf 3162439)) (node (lf 30239724216359) (lf 876623) (lf 8389500973) (lf 1925283))) (node (node (node (lf 13221601413) (lf 138553766936676) (lf 13221601413) (lf 13221601413)) (lf 16040452239) (lf 50583239802900) (lf 17114783959)) (node (lf 10403094675) (lf 8254906427) (lf 1008927827197329612) (lf 3293443)) (node (lf 414348759649124364) (lf 1613893) (lf 9003056068993060733092) (lf 3277151)) (node (lf 127005875298439) (lf 6241787981) (lf 69826438291535) (lf 100067638165556))) (node (node (lf 11208351879) (lf 97318524493969) (lf 531476438915366934) (lf 17114816731)) (node (lf 12147925139) (lf 8389107765) (lf 140202833862875) (lf 3277079)) (node (lf 15100813457) (lf 56630687948871) (lf 9076870068535266164902) (lf 3219847)) (node (lf 385069) (lf 5436465223) (lf 60480388137008) (lf 123157516910646))) (node (node (lf 1122437) (lf 1482805) (lf 4501428942933745877018) (lf 9445872513900345131228)) (node (lf 1237127) (lf 8523341883) (lf 53332690051153) (lf 3162411)) (node (lf 29140078338053) (lf 15637995717) (lf 15638241449) (lf 138548129792016)) (node (lf 3288703013) (lf 1712209) (lf 2007267) (lf 15436636262))))) (node (node (node (node (node (lf 548869) (lf 16913031292) (lf 548869) (lf 548869)) (lf 7315365933) (lf 6510223377) (lf 2023635)) (node (lf 1384585) (lf 12685058213) (lf 14698569883) (lf 9445872510601273245884)) (node (lf 14429905047) (lf 69823216672815) (lf 53332622835744) (lf 3326251)) (node (lf 99517413531813) (lf 127557309087940) (lf 876643) (lf 12080930868))) (node (node (node (lf 2483101701) (lf 138552827412566) (lf 2483101701) (lf 2483101701)) (lf 4228243495) (lf 102157552558725185994768402) (lf 1040503)) (node (lf 7674566190327676371080) (lf 9076653868811560468630) (lf 68725718556749) (lf 9408965512754617893054)) (node (lf 1270064576834265106) (lf 4161142816) (lf 55531981545509) (lf 3342663)) (node (lf 56628540203047) (lf 1679555) (lf 139104127590605) (lf 11274838056))) (node (node (node (lf 1105927) (lf 139653412798566) (lf 1105927) (lf 1105927)) (lf 3288719377) (lf 121510330671253) (lf 2056315)) (node (lf 14161240211) (lf 16845856923) (lf 53332690034775) (lf 3293449)) (node (lf 999903581619568790) (lf 14295867589) (lf 56631493189671) (lf 3309923)) (node (lf 26940786663461) (lf 7315628109) (lf 131407143362735) (lf 123157382692916))) (node (node (lf 7305658333200028598407) (lf 3691421747) (lf 999917328870719638) (lf 68727664902236)) (node (lf 14295670933) (lf 68723570810925) (lf 140202833862863) (lf 3178789)) (node (lf 811043) (lf 14430101703) (lf 57731273498665) (lf 92368640737296)) (node (lf 1433773) (lf 7449862223) (lf 974931) (lf 138550679928886)))) (node (node (node (node (lf 9518817198302440767492) (lf 123159530176596) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 15906250925) (lf 123709085573265) (lf 2056371)) (node (lf 1216014781417381894) (lf 34638307680295) (lf 53332555817045) (lf 572024230805094494)) (node (lf 12282159239) (lf 17114325179) (lf 141302345474209) (lf 3162431)) (node (lf 125906229502117) (lf 127557309087880) (lf 1925347) (lf 1597603))) (node (node (node (lf 4630814725) (lf 15033262176) (lf 4630814725) (lf 4630814725)) (lf 12819243183) (lf 14698602707) (lf 8523800679)) (node (lf 1204243) (lf 1482921) (lf 123709890978005) (lf 17249042656)) (node (lf 4093911067) (lf 581699) (lf 486445941139456036) (lf 3260747)) (node (lf 88859811120685952352403462) (lf 1794255) (lf 1135037413930401964) (lf 123156577386536))) (node (node (node (lf 2617434119) (lf 17047576702) (lf 2617434119) (lf 2617434119)) (lf 3288703017) (lf 1098995421161226388) (lf 8523833435)) (node (lf 5704425491) (lf 499771) (lf 69825498701903) (lf 3326221)) (node (lf 1318945) (lf 14295801989) (lf 4353900032388126785574) (lf 3211631)) (node (lf 468400752277356552) (lf 14832738501) (lf 1144045712696787118) (lf 15772057652))) (node (node (lf 9731907719) (lf 3691405331) (lf 9076798001593970114710) (lf 68726725247036)) (node (lf 47832446984211) (lf 139100905971885) (lf 14967070935) (lf 3326245)) (node (lf 1859747) (lf 14430036103) (lf 860261) (lf 13087408144)) (node (lf 1433763) (lf 14027448463) (lf 1007667) (lf 14362001475)))) (node (node (node (node (lf 1597573) (lf 15772319828) (lf 1597573) (lf 1597573)) (lf 12684992653) (lf 15101206673) (lf 9224480056518695862450)) (node (lf 13892722831) (lf 531458844581576742) (lf 6241869909) (lf 572022031244836926)) (node (lf 10805764245) (lf 17114325167) (lf 9445746397716005126304) (lf 3227973)) (node (lf 8412526037914533249156) (lf 745549) (lf 7315693645) (lf 15302156388))) (node (node (node (lf 13221568645) (lf 126459138850916) (lf 13221568645) (lf 13221568645)) (lf 16040452263) (lf 1744981) (lf 7986798647)) (node (lf 3422740499) (lf 8254890043) (lf 139103322218709) (lf 3227907)) (node (lf 6241624097) (lf 1630403) (lf 9003074085041039229124) (lf 3293521)) (node (lf 127004935774343) (lf 1053962173398220994) (lf 7449927727) (lf 15771959336))) (node (node (lf 10134560903) (lf 401449) (lf 52232641372183) (lf 17114833147)) (node (lf 5704687637) (lf 8389107771) (lf 12913288357932669026382) (lf 3326229)) (node (lf 6509830161) (lf 125908377182341) (lf 9076870068535266394278) (lf 3162491)) (node (lf 11879653541) (lf 15906480269) (lf 7315726385) (lf 13087719478))) (node (node (lf 9731907717) (lf 12550856883) (lf 8255152219) (lf 141304224653501)) (node (lf 1237139) (lf 138551150149804) (lf 17114587351) (lf 3260711)) (node (lf 29139809902597) (lf 127008023044231) (lf 15638257893) (lf 125353990062096)) (node (lf 1925307) (lf 16040845519) (lf 549504032302579762) (lf 15301640259)))) (node (node (node (node (lf 1335443) (lf 125358687682646) (lf 1335443) (lf 1335443)) (lf 1433647) (lf 6107603027) (lf 16443547861)) (node (lf 927837190414786694) (lf 12819292327) (lf 6510321749) (lf 9445881521099734106302)) (node (lf 1319061) (lf 4228259873) (lf 106993846205060452603936802) (lf 3211591)) (node (lf 56628003282983) (lf 745539) (lf 7315497005) (lf 16912769148))) (node (node (node (lf 11074183301) (lf 139653278580836) (lf 11074183301) (lf 11074183301)) (lf 1450033) (lf 46734747664404) (lf 17114783927)) (node (lf 14161191059) (lf 12819341499) (lf 1135030266232520916) (lf 3318163)) (node (lf 414364153214615564) (lf 55531042086981) (lf 9003074083391570215076) (lf 3293535)) (node (lf 6715398561535624495238) (lf 7315529805) (lf 69826438291503) (lf 12080144436))) (node (node (lf 13355835527) (lf 97318390276241) (lf 531472590289027094) (lf 17114816699)) (node (lf 14295408787) (lf 499757) (lf 15101321435) (lf 3293463)) (node (lf 15100813457) (lf 56630151012359) (lf 9076870067985174806694) (lf 3277179)) (node (lf 483373) (lf 6376005711) (lf 60480387940400) (lf 125356540198966))) (node (node (lf 11342520453) (lf 32988906012708) (lf 14967087323) (lf 9445872513900345131196)) (node (lf 1499287) (lf 4228309039) (lf 53332690051105) (lf 3195179)) (node (lf 55528894341157) (lf 13356277897) (lf 128108541542568) (lf 139647641436176)) (node (lf 4094042157) (lf 6510223439) (lf 2007251) (lf 876611))))) (node (node (node (node (node (lf 155655) (lf 17046683715) (lf 155655) (lf 155655)) (lf 11879686309) (lf 12396644407632502292496) (lf 2023603)) (node (lf 3020038157) (lf 12148056213) (lf 16846119067) (lf 2089087)) (node (lf 12282159251) (lf 11732696719070832541742) (lf 53332488618016) (lf 3227955)) (node (lf 125905692598437) (lf 114362498449544) (lf 1007723) (lf 12215148598))) (node (node (node (lf 4630585349) (lf 139652339056726) (lf 4630585349) (lf 4630585349)) (lf 7449468967) (lf 14430150867) (lf 974951)) (node (lf 7674638247921714299016) (lf 12282405033) (lf 6241820749) (lf 141304359002337)) (node (lf 14698111123) (lf 4026925088) (lf 57731139018789) (lf 3162443)) (node (lf 56628540137479) (lf 1794253) (lf 139104127590573) (lf 13087604776))) (node (node (node (lf 1543577607) (lf 16912449643) (lf 1543577607) (lf 1543577607)) (lf 401455) (lf 1098999269653364932) (lf 8523849851)) (node (lf 7748434236364146507923) (lf 9224227824150620029082) (lf 69825498701915) (lf 3326217)) (node (lf 999903581619568782) (lf 15369609413) (lf 61029808136231) (lf 3342691)) (node (lf 468400752277372964) (lf 14027432133) (lf 140203773255855) (lf 125356405981236))) (node (node (lf 1122313) (lf 3959857203) (lf 1108007568553951382) (lf 68727664902204)) (node (lf 117110136283269) (lf 8389107765) (lf 15101321423) (lf 3195173)) (node (lf 1351843) (lf 15503843527) (lf 860263) (lf 98965710602256)) (node (lf 1417379) (lf 14027448519) (lf 974899) (lf 139650191573046)))) (node (node (node (node (lf 1106053) (lf 125358553464916) (lf 1106053) (lf 1106053)) (lf 12684992677) (lf 15101206733) (lf 1859795)) (node (lf 9731956871) (lf 34638307680279) (lf 68725987057755) (lf 572024230805094462)) (node (lf 14429642887) (lf 12819292335) (lf 1153045214564942032) (lf 3277119)) (node (lf 125905692565637) (lf 127557309071496) (lf 2056427) (lf 14228414548))) (node (node (node (lf 9463472261) (lf 15772418144) (lf 9463472261) (lf 9463472261)) (lf 16040468655) (lf 14430134419) (lf 8523800663)) (node (lf 1543675923) (lf 12215287976) (lf 139103322218715) (lf 3162371)) (node (lf 6241624091) (lf 680003) (lf 468429893160960036) (lf 3293515)) (node (lf 96218610196615) (lf 1925327) (lf 1957999) (lf 125355600674856))) (node (node (node (lf 4764917767) (lf 139654889193596) (lf 4764917767) (lf 4764917767)) (lf 3288702993) (lf 9003002017000365523092) (lf 8523833403)) (node (lf 46732801122323) (lf 8389107771) (lf 69825364451415) (lf 3211535)) (node (lf 270353) (lf 15369543813) (lf 4353927054535982366758) (lf 3285391)) (node (lf 11879653543) (lf 15906480325) (lf 7449976913) (lf 138550545711156))) (node (node (lf 11342520455) (lf 92484965266054652776169490) (lf 1794139) (lf 141304224768221)) (node (lf 47832446984199) (lf 103916332548268) (lf 17114587355) (lf 3162407)) (node (lf 1351717) (lf 15503777927) (lf 7047258153) (lf 116557896908816)) (node (lf 1532079) (lf 14966972615) (lf 811091) (lf 14362894422)))) (node (node (node (node (lf 1204359) (lf 138552693194836) (lf 1204359) (lf 1204359)) (lf 15906349229) (lf 1008921229322190992) (lf 16980549861)) (node (lf 11745222791) (lf 531458844581576726) (lf 8389369947) (lf 141304358887647)) (node (lf 1237141) (lf 1144019321196298414) (lf 1153045214564843680) (lf 3293509)) (node (lf 8412526040113556504708) (lf 647235) (lf 7315693613) (lf 15436374118))) (node (node (node (lf 10000375941) (lf 15301697636) (lf 10000375941) (lf 10000375941)) (lf 12819226767) (lf 51132995510293) (lf 7986667575)) (node (lf 3025491222364862709779) (lf 4228341811) (lf 139103322218701) (lf 3252619)) (node (lf 6241624085) (lf 1728707) (lf 9003074085041039229092) (lf 3277139)) (node (lf 127005875364007) (lf 1679437) (lf 8523735119) (lf 138549740404776))) (node (node (lf 11208302727) (lf 3288670225) (lf 531476438915366982) (lf 16980599003)) (node (lf 46732801122309) (lf 4094074925) (lf 12913288357382577635406) (lf 3211543)) (node (lf 1319057) (lf 8412670172895966150788) (lf 8781695141208057757862) (lf 3187075)) (node (lf 15637815465) (lf 8707854109071898083468) (lf 7315529777) (lf 116560447045686))) (node (node (lf 9731907717) (lf 12282388627) (lf 6376087635) (lf 141304224522429)) (node (lf 12282159251) (lf 1564735) (lf 17114587343) (lf 3309863)) (node (lf 55528894308389) (lf 8486466157489704943750) (lf 128108608659625) (lf 126453501706256)) (node (lf 1053944579064430754) (lf 16040714383) (lf 2023669) (lf 15302418532)))) (node (node (node (node (lf 1597587) (lf 126458199326806) (lf 1597587) (lf 1597587)) (lf 3288719399) (lf 5704933395) (lf 16443547829)) (node (lf 44533509398541) (lf 12282290327) (lf 68725987057741) (lf 9445881521099733975230)) (node (lf 1220745) (lf 34088887386144) (lf 15504023779) (lf 3227975)) (node (lf 30239321546759) (lf 876635) (lf 68726792429645) (lf 17046986878))) (node (node (node (lf 13221666949) (lf 15435915366) (lf 13221666949) (lf 13221666949)) (lf 3288719401) (lf 50583239688212) (lf 16577781975)) (node (lf 10403111059) (lf 12685107355) (lf 1135030266232520908) (lf 3326211)) (node (lf 10805797015) (lf 55531042021381) (lf 9003074085041038983332) (lf 3318163)) (node (lf 8486285992611741450374) (lf 6241755205) (lf 110621361574202983892762670) (lf 13087703092))) (node (node (lf 11208417415) (lf 97318457409704) (lf 531476438915268630) (lf 2072701)) (node (lf 117110136283283) (lf 8389107757) (lf 123710025162959) (lf 3326231)) (node (lf 303139) (lf 56630687883271) (lf 1908841) (lf 3309947)) (node (lf 483375) (lf 7449747535) (lf 60480119504944) (lf 126456051843126))) (node (node (lf 11342585993) (lf 32988906012692) (lf 14832853203) (lf 9445872513900345000124)) (node (lf 1761431) (lf 8523341879) (lf 53332689952801) (lf 3244331)) (node (lf 55528894275589) (lf 15638077639) (lf 1925227) (lf 11274616867)) (node (lf 7315267629) (lf 53331750412305) (lf 2007219) (lf 1925187))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f7a329c5870ca5 0x191c34848518ace 0x215620d845a90a7 0x215e33285eb0871) (w 0x21662f285eb0d21 0x11621c4c5790711 0x1a0222cc45f0bca 0x118a22fc6850bf2)) (q (w 0xa62340c63b09e2 0x14fa342c54d0be2 0x1a3a29cc5390bf6 0x182c34d453f8b62) (w 0x17b414b485b8c0a 0x139c26e83b490bb 0x179c2f9845a90bf 0x11442fe844890c3))) (q (q (w 0x19ec305844a8893 0x99414b44518c32 0x186432a867a90c7 0x219e20d843a90cb) (w 0x3fc434c63b08cd 0x21b6323866890d7 0x21be07a80fb0041 0x1196232860508d5)) (q (w 0x1132235c4df06ca 0x1bd2438c0e7069a 0x146c2a446f58e9e 0x21d6072844a90e7) (w 0x19fa43bc75b0e51 0x56409048798caa 0x1954176867e90f7 0x159c2ef487d8d4e)))) (q (q (q (w 0x22062bd853490ff 0x11a2441c36b0ab1 0x191c346488586d6 0x22261328280910f) (w 0x1a32445c4e308cd 0x127421f488d8bd6 0x22461a28446911f 0x21d2449c6550cf9)) (q (w 0x20e40fb48758c42 0x6160b381850312 0x1a4244ac36d08c9 0x138444a489785fe) (w 0x21e635388789133 0x1a3a44dc5631051 0x1b5c078489d8c4a 0x22861a28448913f))) (q (q (w 0x1a0a451c2f70649 0x1e82452c48b0b22 0x1192453c7a901ca 0x1af436e48a989ea) (w 0x1b7630c87c08d7b 0x22ae3e880e51031 0x1a4236ec61b0db9 0x16c443f48ad8c4a)) (q (w 0x1c0c39f872e915f 0x1c12458c1e30742 0x112a382c1e30d82 0x216422b48b3884e) (w 0x22de20d843c916b 0x21aa45cc5f10a5d 0xab43e1486b89ea 0x1d4c36c48bb8f56))))) (q (q (q (q (w 0x1e8415587ba8db3 0xab415487a2917b 0xf1c1c648bd917a 0x1b0436f48bf8716) (w 0x1ecc15587e08dbf 0x230e17f83249183 0x11a2185c30b03ed 0x146c29748c58c26)) (q (w 0x23262c8845e918f 0x1192465c4d91129 0x193434848cd89c6 0x234632b8488919f) (w 0x78a469c5f30879 0x12d443c47038e06 0x13a428b48d58c32 0x16c434a48d782b2))) (q (q (w 0x236e2d8854891b3 0x216422d48dd8a36 0x1e443f7886e91bf 0x1e3c43748e181fe) (w 0xb9c334486f8fd6 0xa0a472c4a311c7 0x164c33648e782ee 0x23ae040812091d3)) (q (w 0x1132476c14d064d 0xbfc14a48ef86aa 0x96419348f18c62 0x23d63ab86fa91e7) (w 0x1b2247bc34b0a75 0x1b2604481e311ea 0x71a47ac5f304fd 0x195434d48f982de)))) (q (q (q (w 0x23f63a986b491f7 0x16b247fc00d0dfe 0x240629a853b0426 0xbb617582ed03ed) (w 0xe8400688fd0e55 0x240e170866891fb 0x1caa482c26504f9 0x17a429649078ea6)) (q (w 0x18bc26584569213 0x24362d285349217 0x243e13c86590c29 0x18c4488c2650529) (w 0x50c16083169227 0x1b0435f49158292 0x1b0613980c68d7f 0x245e21c85ef0a55))) (q (q (w 0x14d248cc2750c29 0x71a48dc4390676 0x115a48ec56f02ee 0x199248fc41b0c5e) (w 0xbfc48949218c8e 0x248e32b86149227 0x1274492c0d50875 0x24a631b8456924f)) (q (w 0x24a2495c5930fb9 0x19740fb49298836 0x24b616d83268cbb 0x199a497c59b0ccd) (w 0x101428249318ba2 0x1adc35a800c9267 0x1ade1e086648d6b 0x78a0d8c1b103ed)))))) (q (q (q (q (q (w 0x17b413f48ff91fe 0x238e47182db126b 0xa5237fc6ff03c5 0x17a429549378be2) (w 0x1cae39583a09273 0x10e449dc5eb0cd1 0x243e217890e927b 0x14da49fc2551239)) (q (w 0x17b434849418b4e 0x1ac4357800c9287 0x1ac624e843a8d5f 0x247a4a2c49d0a05) (w 0x3ac22c491f8996 0x19762c7865c928f 0x18524a4c4ef0d49 0x130c281494b8862))) (q (q (w 0x253e32a869c929b 0xa4e14d85e70525 0x122c225429b85ee 0xd5429d49518192) (w 0x25562c9866492a7 0x19a24abc3130d49 0x256e13f89598bda 0x11224aec4c310d1)) (q (w 0x132c3dc495f86aa 0x127443349618f56 0x225a4b2c0d512c7 0x18dc22e48978c62) (w 0xb9c06a827e92cf 0x25ae213846692d3 0xb0e16282c30c29 0xb162cd82e50ccd)))) (q (q (q (w 0x21de1d088770e71 0x8cc04e44d789ae 0x25be075845c92db 0xbd24b8c253064d) (w 0x1442178c2f103d2 0xcec22442f589c6 0x25d62c885da92e7 0xa044bbc5f10a59)) (q (w 0x25ee254886692f3 0x25f622e85ef0a91 0x10ea4bfc5b10d19 0x170c0fb49818952) (w 0x10b426c84629307 0x261e2178468930b 0x1a7a4c4c6430216 0x146c2a5498b89d2))) (q (q (w 0x263e1f885cc931b 0x26462dd85bd1161 0x15524c9c5ef0a99 0x17a42a449958a3e) (w 0x26662078518932f 0x1f3442f499b896e 0x138c28b485f8f7e 0x267e2c98666933b)) (q (w 0x11724d0c48b0891 0x122c43649939326 0x26961ac854c9347 0x6f24d3c62510a5) (w 0x8c611882a300be 0x2362151c5b11021 0x1642ac48d98c4a 0x215631488549353))))) (q (q (q (q (w 0x221a4d5c0e50899 0x18e42ac49ad8b62 0x26c631f855c935f 0x26ce31084271355) (w 0x324dac3cb0a31 0x136423246bf8d7e 0x26e62708464936f 0x115a185c3110615)) (q (w 0xdbc1c6431186b2 0x26f627088689377 0x1a924dfc5b10bb5 0x15324e0c2f70b5e) (w 0x2541fc49c38a36 0x271e12b877a938b 0x112a4e4c0bd0c29 0x3544c049cb896a))) (q (q (w 0x273e17087e4939b 0x1c524e8c2e11085 0x241e1a183a1120e 0x1a7a4e9c6090a79) (w 0x275632e81f7061a 0x1a8635086010d45 0x8c2351c05b12d9 0x162c2e4423182d2)) (q (w 0xdde19a83768b93 0x10ca2e5c58b0b95 0xccc1ab4433866e 0x6f60b481bc86af) (w 0x6fa0e0c1690381 0x162c2e641bf82d2 0x16ae2c485aa8b9b 0x64a2d6c5890b59)))) (q (q (q (w 0x59c0ca419382ce 0x65e0b38196832b 0x168a4b6c58b131d 0x5840d445a38b02) (w 0x6b60b081ac8353 0x9ba0d5c1610355 0xcbc212426f82c6 0xd0e1958342884b)) (q (w 0xd8a1b0c32d06c1 0xcac1a04363865a 0x16fe2c185be8683 0x60228ec5850a39) (w 0x57c0c1418182be 0x21f630d887c8307 0x250247bc61d11ed 0x18744a949418c2e))) (q (q (w 0x263e31089aa92a7 0x264229fc62d0a7d 0x1aec00649918b06 0x1ace359800c8d77) (w 0x78a006c6b90019 0x1bf40f146b98df6 0x78e38081e28df7 0x9ba37ec70704dd)) (q (w 0x1c2c13747018e12 0x1c1e39383a084df 0xe82384c7290741 0x1cbc1d0470b8e5a) (w 0xe8639883a08e4f 0x1472212c7370849 0x1d0c28e47298e8e 0x14763a2851c8e5b))))))) (q (q (q (q (q (q (w 0x194a397c75d0ca5 0x1d6432947318ec2 0x1d0e3af86528e6f 0x1c32329c7550ca5) (w 0x1d5c377470d8eae 0x1c6e3ab871a8ddf 0x1c1a35cc7570d71 0x1d5c32947078eae)) (q (w 0x1b9e3ad86e68ca7 0x1bea359c75b0d65 0x1d6c38446fb8eb6 0x1cb63ad872c8e13) (w 0x1ba239bc75b0e6d 0x1d4c37946e98ea6 0x1c563a987148de7 0x1bf238fc7530e3d))) (q (q (w 0x1d3c39046fd8ea6 0x363a7800c8e43 0x1c2a0f1c74f03c5 0x1cfc362470b8e9e) (w 0x1b2e39f86ca8d8b 0x1c5a369c73f0da5 0x1cfc39147178e7e 0x1cd639f87348e47)) (q (w 0x1aea39ec73f0e79 0x1cfc39346bb8e7e 0x1bb638886ec8e4f 0x1be2371c7110dc5) (w 0x1c4436346f98e22 0x1b5638886d48d8f 0x82366c7110d99 0xeac01047119002)))) (q (q (q (w 0xcde19b80208757 0x82199c3330041 0xcd401043298652 0xce619c8020866b) (w 0x821d2c3a50041 0x1e9c01043b18762 0x1d163fb80208e7f 0x823a3c7eb0041)) (q (w 0x2024010474f900a 0x1d563f780208ea7 0x823abc7d50041 0x1fcc01047598ff6) (w 0x1d763df80208eb7 0xed2010c76d0041 0x1e341da401f803e 0x5600a83b48ebf))) (q (q (w 0x1d7a00dc01b0769 0x1e6c38843b58f36 0xca63c583288e23 0x1ca219cc16d0671) (w 0x59428e472982ca 0x5960b2872c8a3b 0x1d12396c7810e7d 0x1e3c3a3473f8f2a)) (q (w 0x1d1e3ce874e8e8b 0x1d523a7c79f0ea5 0x1e1c3ab47538f22 0x1d5e3cb87588eab) (w 0x1d723acc7930eb5 0x1d8c010475b8f0a 0x1d760bb89788043 0x183c33685910a79))))) (q (q (q (q (w 0x1874224844d0916 0x1d860bb85308ebf 0x1d8e0bb88b904f9 0x1124215834d066d) (w 0x1db630c84b50896 0x1e36134826711fd 0x1e9e141827f02ea 0x15623dfc2d9064d)) (q (w 0x1fae0d987d58c82 0x16ac3f7c2170cfd 0x11241e7860b0fe7 0x12d422886190896) (w 0x1fde132827e88a3 0x10643fdc33b0899 0x201606a843c9003 0x202606e80e30e59))) (q (q (w 0x16040ff83c11161 0x1f2245cc52d0a5e 0x96419249798b62 0x275e2b687c69357) (w 0x1f724ecc56d1079 0x15b441d49db8ada 0x1fce3f9867a93bb 0x112443a842b0665)) (q (w 0x111c1e787f293bf 0x12d430c88650caa 0x40407b872c93c3 0x27960d9855493c7) (w 0x113a4f3c17704f9 0x17b44f349e98676 0xb2419349eb933e 0x8b411b80a293db)))) (q (q (q (w 0x14b42f4866493df 0x107c20e88fc93e3 0x27ce200850691fb 0x9fa4fac2130b55) (w 0x68c47f48d391a6 0x195434f49f7833a 0x27ee2d785da93f3 0x146c2d881a10a95)) (q (w 0x233e26388ce93fb 0x27fe1fe84010741 0x263223dc64d08f5 0x22942f04a018342) (w 0x95419348a58a0e 0x16042c185da9407 0x5840af81c6940b 0x1c9c3a485a282c3))) (q (q (w 0x281e13682968e93 0x140a504c48d0871 0x28362468a0b898e 0x1494507c1ad038d) (w 0x284e31d89f89423 0x201c29585911125 0x285619583310fea 0x19fa50bc4f50d49)) (q (w 0x2540544a198cb2 0x27ce24c89f29437 0xc9a505c4911415 0x6842a64a1d85ba) (w 0xca2510c51b143f 0xe1a511c0df01ce 0x18c44fe4a2586d2 0x289e1b2868093fb)))))) (q (q (q (q (q (w 0xa52514c4b91121 0x67c14c4a2b8bda 0x5400d874e945b 0x122c21d4a2f909a) (w 0x28ce2c885d89463 0x28d62c085830bb1 0x14aa51bc10f1129 0xcc43fa88030b26)) (q (w 0x191c4cf4a398656 0x28f631388729477 0x199251fc0c90895 0x175c2834a418b0e) (w 0x290e13585f48baf 0x19a2522c4f308c9 0x1a92523c2d50c96 0x18844384a498c76))) (q (q (w 0x16d40ce854a90e3 0x884111868e9497 0xcbc1958438949b 0x161c2c1868e949f) (w 0x87c5158a4c94a3 0xdac2314a2b8442 0x1afc38c4a538c7e 0xd06195802b0682)) (q (w 0x14b252ac31313f1 0x17c42a64a578b0a 0x88410f829294b3 0x29062c08a4094b7) (w 0x19b252ec51b0be9 0xcf448b4a5f83fa 0x24e43324a618b3e 0x1532531c59f0772)))) (q (q (q (w 0x87c4c64a65809e 0x146c2964a678446 0x10fc19e88fc94d3 0x152247eca4f0876) (w 0x2992535c3e107ca 0xbdc14a4a65809a 0x29be28d852a94db 0x190c538c1110549)) (q (w 0xa24306867e94e7 0x161c2c1868c94eb 0xbec32788ac94ef 0x29ee21b834094f3) (w 0x205a53ac61b14e9 0xdac2a94a7d8c42 0x2a0628d8a6494ff 0x189c4e14a838c4e))) (q (q (w 0xbdc16483229387 0x2a1e1668322950b 0x1a32544c5910cf5 0x2a2e266850507be) (w 0x199a52bc58114ad 0x17d2546c5a103fa 0x199a291c6610a46 0x13d43f346619272)) (q (w 0x2a3e02083329273 0x2a362d089091519 0x1cfa548c0290391 0x2a4e00a801f0036) (w 0x221252fc1ff14bd 0x186c53e4a95884e 0xa940cc81ca94fb 0x2a660b781cc952f))))) (q (q (q (q (w 0x1192547c167151d 0xb841934a9b8986 0x14c60b78530953b 0x245a54fc61308cd) (w 0x2a6a550c3b9077a 0x16142954a9b86b2 0x193c3474aa38b02 0x2a9e4b587e8954b)) (q (w 0x2aa622683cd097d 0xcd2555c1990549 0xef442b4aad803e 0xb7c47f4aaf8772) (w 0x2ace32486689563 0x2ad611f82490e05 0x1d4a55bc62b1401 0x208c00f80150036))) (q (q (w 0xc1a55dc4f71573 0x1824352470f8e1e 0xdb40898468957b 0x107421c4abf8c86) (w 0x1a542f186929583 0xa5c2f688968d27 0x28041f1854c8d2b 0x68431a851b0aca)) (q (w 0x294e2138a529403 0x12fa561c36b0719 0x128c2814ac5875a 0x2b262518902958f) (w 0x131e26684c70e55 0x28ba504c41d1411 0x1a3a517c84d003e 0x13d440c4acb8c62)))) (q (q (q (w 0x2b3e2d78692959b 0x287a568c4f5100d 0x164c2f04ad38c6a 0x11b4307855895ab) (w 0xd941b68aac95af 0x1a563188694955b 0x2b662088349071d 0x119256dc2df064d)) (q (w 0x13cc2314add86d6 0x1b41c64adf86ca 0x5ac49183b495c3 0x1a52491c339066a) (w 0x8d40de469585fe 0x2b62571c5590aa6 0xd41c24ad980ee 0xd5c1c24ae5871a))) (q (q (w 0x2b9e0d081c686af 0x2ba61e583c90d05 0x23ec575c2390b95 0x1541c34aed9426) (w 0x1194075829295df 0xd24208838695e3 0x44c232434980ee 0x10bc19b4af386da)) (q (w 0x28e10380a295eb 0xc9257bc4450511 0x293c3f44a6794ce 0x29ae535850495f3) (w 0xa5257dc05106c1 0x2bf631a82fd034a 0x152257fc1a70531 0x29ac580c3df07b6)))))))) (q (q (q (q (q (q (q (w 0xd740d3854c94d7 0x2c0e275846286bb 0x152a1aec63506b9 0x19142f486a50b5e) (w 0x199a582c6270cd2 0xe9c25e4b0785b6 0x1b6c07844bd8982 0xbc04544c1801a)) (q (w 0x2512017c0a90156 0xbfc1914b0982a6 0x2c3620485169617 0x8dc04e4b0f89ce) (w 0x137411bc1450286 0x1024207801f1623 0x2c461d68b109627 0x22a4d6c62d1359))) (q (q (w 0x2ac105803707a6 0x18f44a74b15814a 0x3d407d872c962f 0x22b626188ac9633) (w 0x112258dc4c308ad 0x164c3304b1d896a 0x222e07f888a963f 0x2c7a4d4c0571351)) (q (w 0x4142334b1f85b6 0x2c8e2b687ae9643 0xcda592c0eb08b5 0x10142834b2780e2) (w 0x2cae2618a369653 0x2cb635787130685 0x26fa597c3e306c5 0x2740a44b318ace)))) (q (q (q (w 0x2cd624d886c9667 0x1a3259bc42708d1 0x18b44bf4b398b6e 0x2cee213844692ff) (w 0x111a59ec12b0295 0x15842964b3f8696 0x297c1934b418a36 0x191c44e4a5f85be)) (q (w 0x11c423b843a913b 0x1fd42b68a3888ef 0x2d0e25484389473 0xa5a5a2c32b065e) (w 0x201a5a3c2650c56 0xb6c4f54b4985fe 0x2d3624d8a4e9697 0x1a3a5a7c0bb0651))) (q (q (w 0x9942fa49319262 0x5225a8c331065e 0x2d3a5a9c6a10476 0x242c4034b4f81c6) (w 0x2d5e5a7844a96ab 0x2d66195832f0879 0x2d763de8b5b81aa 0x186430d8b5f8fd2)) (q (w 0x2d8e32f8a3896c3 0x1fa25b2c0d5116d 0xb9c3fb4b67968a 0x1fa449387bc96d3) (w 0x200c19786190c36 0x2db624e8af896d7 0xb6413f4b6f8fd2 0x1ef45b9c26516e3))))) (q (q (q (q (w 0x288e0648a2316eb 0x7ec5bbc1e30e5d 0xc9c17e82ff05f2 0xb640a9832304fa) (w 0x9941ce87fd0f12 0x2d265a4832296f3 0x2dbc511ca230895 0x2dae240848516d6)) (q (w 0xcc4195856d0a55 0xb243538b4896f7 0x115a5a4c6830cf6 0x284c3a087ed09aa) (w 0xbe412888070e0a 0xc9c17b82fd05fe 0xcb416486750646 0x1ff43c4832f072e))) (q (q (w 0x56c2884675873a 0x9643b58741882a 0x21e440382ff064a 0x120c2438b490cea) (w 0x2dac3f8862b0902 0x105428846759006 0x120c0a7876b1427 0x2d5a5a4c14d0902)) (q (w 0x19d25bec481090a 0x2d845b587f11692 0x2dea33ac7d31006 0x25a43f44b498b26) (w 0x1f4c1328b630c3a 0x18845b34b618cea 0x2d8633a8b610f7a 0x2d8433a8b7d16cd)))) (q (q (q (w 0xc9c04f86c88ceb 0xb84283813d14be 0x1ff43c484a302a6 0x1daa04fc393000a) (w 0x48c04f46c98102 0x112a04fc2f905fa 0x186432a86a50c0a 0xcbc196896e96c3)) (q (w 0x21c16e813892df 0x1cbc36881e301b2 0xa3c2fa8b790ca6 0x1e24197832d08ba) (w 0xcc400580050ffa 0x18ac0918087873a 0x4e617c82ff05fa 0xbfc17e862b010d))) (q (q (w 0x1864511408785f2 0x17041b385528da3 0x27c09c4a238c72 0x7c25c86d08273) (w 0x4825b3c7ff018a 0x2d9c1948b6b80ea 0x1dac0ab8149012a 0x200c4b782f70272)) (q (w 0x18ac3f48b4f013e 0xcbc1968b1b02a6 0x10d45b6409f8c56 0x1fd204fc09f0273) (w 0xcdc2c88b7b12be 0x1e2c36886830856 0x14ba368c6550c32 0x36409d495f8ae2)))))) (q (q (q (q (q (w 0x1b2c369808901b3 0x1ff43c48ab504a6 0x161c9800b000a 0x1409dc2ad0f49) (w 0xb6416687bd000b 0xb240fe86d10916 0x10d40918323064a 0xcb44854393969e)) (q (w 0xe4c5b746cb865e 0x54c04f86cb100e 0xc8a1c9c7d30cea 0x1b4e16d86d182a6) (w 0x2c6e0a982e10645 0x19d404f83931006 0x95409d409f8fa6 0x17d410f8b768277))) (q (q (w 0x1ef413289110596 0x1e2419786870276 0x7f41ce83310ffa 0xe4e31583250646) (w 0xb2c07986d90dfd 0x243fe8789168e 0x109c5ab40098016 0x2e245849d0fd2)) (q (w 0xcbc00584390009 0x186c3f681230656 0x7f451580090f7a 0x200c3158323064a) (w 0x2615a8a42800b 0x12005c331065e 0x18ac191800b05c2 0x2e213886a800b)))) (q (q (q (w 0x201c1c98b4d0fd2 0x2a9a002c7ed000a 0x2b4431d80ff0272 0x54c00282ff100e) (w 0x1fc404f87ed0fe2 0xfec28840058fa6 0x14442078014813f 0xe4e07f84e308d6)) (q (w 0x1b6626f84090a21 0xe4e3ff83930651 0xbd23c4c63f14fd 0x1b641c9801f081e) (w 0x2dec3fa43938ffe 0xe4e0ac83928db3 0x1ff6197832d08b9 0x32407188b70fd1))) (q (q (w 0x290e195807b0242 0x2a9e22480350241 0x5643fe80eb1485 0x18ac00283930fda) (w 0x1d0a521c6750fa6 0xa3c26a85f50e7a 0x4cc19182ff05f2 0x22dc57c8b45026e)) (q (w 0xcc4195832f072e 0x115c3f4862b073a 0x18ac197832d072f 0x214157439d89f2) (w 0xe744ef8b458242 0x3ac52183290176 0x1fb4315878b0ffa 0x19d400281590726))))) (q (q (q (q (w 0x5419443938fa6 0x3545b8439d803e 0x293a5abc2651487 0x6441574b678916) (w 0x16b4307853d0316 0x4ac1aa81e9089a 0x19d630e86750652 0x3145b6c34b0899)) (q (w 0x2d243fa861d0cea 0x1fa425a84b31006 0x16002839316ce 0x1fa40708b570f79) (w 0x1405d8b4f0652 0x18ac4b740058fa6 0x19d603d81208727 0xcc4195817712bd))) (q (q (w 0x25be30e8b6c92bf 0x1d7a5a7c2130325 0x11743f64b678696 0xcbc19680eb01fe) (w 0x18fc4424b6d8c56 0xcc41968a1e910b 0x14ce299844e943f 0x1a825bbc57515c5)) (q (w 0x13dc3504b7d89d2 0xd5e572835696ff 0x525c0c6191395 0xe3c1c583e715d2) (w 0x17d4318880695d3 0xcc419786450caa 0x119c1f784689707 0xcbc1968966970b)))) (q (q (q (w 0x2e1e0ab88ea92cf 0x2e2622583cd0899 0xc92554caa90895 0x191c44b4b8b84a6) (w 0x13a45c7c807171b 0x122c2884b918986 0x12cc2244b9387f6 0x118c0308466972b)) (q (w 0x2e661e785aa972f 0x2e6e34d8aeb0d3d 0x1d7a5cec34b0a69 0x9f413f816f0192) (w 0xc941708086973f 0x21e3b58259064e 0x2dd606480e516e9 0x28a25d0c4f30035))) (q (q (w 0x2e8e2138a298c32 0x4aa42ec62b10b9 0x2e82243c659090e 0xdb45d184650906) (w 0x2d463158b509743 0x2e3a5d0c1031741 0x11a440184c30c76 0x1ffc1b68ba108ca)) (q (w 0xaba5c7c4270206 0x2e3c5b74ba180de 0x4825c7c7d3000a 0x21a5bac0fb16ea) (w 0x48c5ba814d02ae 0x1fb409c80710fd2 0x21e3e98005171e 0x2b22091c4f3146d))))))) (q (q (q (q (q (q (w 0x121443a4ac98c8e 0xafc10b812b05de 0x12d4243867f0cf6 0x53c19244878c32) (w 0x1dac5c7c25916eb 0x115c2618511082a 0xe2a5d2c32f065a 0x5645d24ba786de)) (q (w 0x121c353880705fe 0x1f4c3158005002e 0x121e04387f1096a 0x259a5d2c13315f1) (w 0x18ac197832d072e 0xe5e04387d3090e 0xdbc28f81b5135d 0x26be0648b72890f))) (q (q (w 0x2ea608184e31129 0x1fc400283970fda 0x96454e4397810e 0x11925d5c14f153b) (w 0x2e46081836d1722 0x1fa40728b690f79 0x1fb419580c9116e 0x3ec0904b919722)) (q (w 0x200c0ac80711722 0x1404387f1072e 0x259c3f640058fa6 0xe1a043c0eb0206) (w 0x22721cbc40f068e 0xd2c2244b918b62 0x14625d7c0e5175b 0x287c3d24bb182b2)))) (q (q (q (w 0x18ac50f4bb38ff2 0x9cc21780c6943f 0x6a5dac0f901b6 0xe3a465c46b1196) (w 0x6c1ce4bb7810a 0x1fe450f87a4873b 0x2ee60a78326943f 0x232a1cec7ff0739)) (q (w 0x1c4081836d072e 0x15d42bd8a1e872f 0x32409048cb8abe 0xcbc21e8159010e) (w 0x2892043c0710656 0x12cc1a5839d0812 0x21c3f48baf095a 0x8642d6408780e2))) (q (q (w 0x15d42bd8bb2943f 0x287c29c8bb38abe 0x232c1c74bbb8c56 0x232c3e94bbd8812) (w 0x18242578488977f 0x644021853b1776 0x10b426c832901c2 0xe7430f8005176a)) (q (w 0x2efc3e98087177a 0x10c426e84889777 0x64425786570652 0xddc28f853b1202) (w 0xe745df838b1776 0x2ef430f80050ffe 0xe3a218c7d3010e 0x18ac218840f1766))))) (q (q (q (q (w 0xe4c09044318fa6 0x36c5da87ed02b2 0x14218834f0652 0x25ba218c7d3010e) (w 0x2c4c2884bb38856 0x259c24584c301d6 0x1fa457c81591252 0x36c5da87ed1766)) (q (w 0x10c4040807b0652 0x143ff832d010e 0x147c29d40878fa6 0x2be627385108863) (w 0xd1400d840902b2 0x200c25a8b1d0eda 0x1ffc3c584291692 0x2d244014b138fea))) (q (q (w 0x1fd458989cb1777 0x136446849cb8c42 0x21c07289ca91a3 0x272c5ac87e89397) (w 0x2db40904b138192 0x22dc5d2832696b3 0x2ed414487ed0592 0x1dac194825704e6)) (q (w 0x204038807b0f4a 0x14bc0b78b59010a 0x15b400283310656 0x2d24401861b0fd2) (w 0x21c3fa81590fa6 0x2d7c043cb131396 0x136426f839c9397 0x2d2617f83209627)))) (q (q (q (w 0x1fb25accb5b0fd1 0x2d7e261845709c6 0x2e961f483eb0d41 0x2d7e197832d16bd) (w 0x14c1f680a1046d 0x14445b681430242 0x9fc064815916be 0x1ef4132800505b2)) (q (w 0x2863e9862b010e 0x3240b78b671471 0x200c173827f04fa 0x9944e580a1096a) (w 0x21e04387bd0fa6 0xe1a050c0c916d1 0xb7c49749cb80f6 0x99417f8296925f))) (q (q (w 0x2d7e12a85de9473 0x22125b6c2db04f9 0x18fc56f4bbd885e 0xcb42b688dd0ff2) (w 0x289c40387d30c56 0x1c4465838a95bf 0x25bc07180dd0756 0xd9456f87f50696)) (q (w 0x2b7e21387d30f16 0x1efa5dfc16f0a71 0x54c4614bc182a6 0x12c456f839c9187) (w 0xd9c1c64adf8972 0x2f1617b86d09787 0x55c04a8b15170d 0xfec202876b0102)))))) (q (q (q (q (q (w 0x259c07581530a0e 0x21c3f88adf0fda 0x12c41ce848b0fa6 0xfa41c34adf8972) (w 0x2f1e081846500e2 0xca25e4c0710755 0x2eea5e5c10301f2 0x38c4774bbb95be)) (q (w 0x109c31d84671796 0xbdc36948ef8c3a 0x1daa369c0870fe2 0x5340ab8507080a) (w 0x259c07586d3028a 0x1426188ef0fda 0x191c40380870fe2 0xe3a369c7d316a2))) (q (q (w 0x14041fd84050d92 0x1fd4465834b0da6 0x122c04387f11776 0x14063e98adf1006) (w 0xca2364c0ff0241 0x26cc364803500e2 0x140c3f6814d176a 0x14197832d08ae)) (q (w 0x1f4c31580870fe2 0x1c409046d381ca 0x2f2c44a83289197 0x142138bb510e2) (w 0x1daa44ac6d30986 0x23be0a68157153a 0x1ec194842b0d81 0x23bc0a1812100a6)))) (q (q (q (w 0x22543f6896701d6 0x1b4c26180e5000a 0x14043de80538fa6 0x140656f88030916) (w 0x122c28084390fd1 0x10e2280c32b065e 0x2d343f846d38936 0x14c3f44895810e)) (q (w 0x21c3f884a3112a 0x2843de40539006 0x14e40187d300a6 0x1404224834b16c5) (w 0x200c5a687e900a6 0x2d42029c0870fe2 0x14c32f87d316f2 0x1772050c0870fe2))) (q (q (w 0x1a0c09d8591080a 0x2d842d7823b05da 0x1fc43ff878b01ca 0x14c32a861b010e) (w 0x21c3f88b6f0a02 0x52c0a281570ed6 0x169c36c4005800a 0xbb40fb86830b22)) (q (w 0x130c0028315061a 0x1ffc3c5832d08ae 0x14043e9862b065e 0x195405087bd0c36) (w 0x2d543e9839300a6 0x21c3f8832f065a 0x2862c88b7a800b 0x1fa409dc6191165))))) (q (q (q (q (w 0xb243fb80c9124e 0x14c04387f1065e 0x1f4c28080050fda 0x1a0c30c8b588297) (w 0x9945c185010296 0x28605087d300a6 0x4e604381390fe1 0x2dbc0a5c0e51165)) (q (w 0x1fd405087bd0c36 0x14c28080870fe2 0x1fa2043c0050fda 0xd2c59d40a18272) (w 0x14c30b80a10273 0x140400287ed010e 0x26245e4838a800b 0x1ffc3c58aad073a))) (q (q (w 0x223c3f44053800a 0x9dc06380c901ba 0x120c58983290fe2 0x14c2168467157e) (w 0x1408286430656 0x21e17b82a480a7 0x5540f289ab037e 0x9dc15482ab0326)) (q (w 0x1dac3f885390652 0x103c1e5836d06d6 0x4141c7838b0822 0x14e02980050c86) (w 0x55419282f7152d 0x222c3f840a184a6 0x1fe42b580a10727 0xca413b842f110a)))) (q (q (q (w 0x20403887a50ed6 0x4140298067010a 0x119a029c0050c86 0xe7458980a1885a) (w 0x120e0028643081e 0x2b643b581551355 0x10b427684668a03 0x1b6600286430bbb)) (q (w 0x18342ff8ae91005 0xc9c15282c905b6 0x1dac12a82f702aa 0x1b641ce8ad90a02) (w 0x1e942b5854d0332 0xcb415482ab0f7a 0x189c32183310ffe 0x120c3f8836b0ff2))) (q (q (w 0x1ec1c7838b07ce 0x14e0298005020a 0x200c173886d15a1 0x1ef4223848b0972) (w 0x109c4d9861d08ce 0x120e00281050c86 0x183c29d8b4f0a69 0x2f043f845018bfa)) (q (w 0x15ac2a684b5038a 0x147c33587f91006 0x5bc29c853b0b22 0xcb413f82830bda) (w 0xb64245861d0662 0x18a422684470192 0x1e945ad87e90c3a 0x1415487bd0556))))))))) (q (q (q (q (q (q (q (q (w 0x19b22ffc0530fda 0x12d4401866b85b2 0x19cc25f46d98916 0x242c403830b0d3e) (w 0x115c26186d90fe2 0x63c2c8844907a2 0x140429d853501c6 0x1814305860f0852)) (q (w 0x2d6c3f4861d0bfe 0xaa415587bd0c52 0xcbc3ff878b065a 0x14e02987ed000a) (w 0x2eca2ffc2a90009 0xfbc1ce46d981ba 0x111c234846708fa 0x41432184270906))) (q (q (w 0xb641904483800a 0x117244ac2550fa7 0x3ac08287ed0c52 0xe4a459c32f065a) (w 0x187440187e9169a 0x1432185fd0c2e 0x141548b5c8727 0x23bc24187e891df)) (q (w 0x228c35243938726 0x1134090860b029a 0xca41bb80e307de 0xa92241c0050c7a) (w 0x1431e86130626 0x1dac0a787be92cf 0x1134223811d162a 0xdfc241805d12ce)))) (q (q (q (w 0x16bc2a681990702 0x18a415487bd0a92 0xcb42af80050fda 0x1fc2241c3310ff2) (w 0xe743df84ad02a6 0xfb44b384470792 0xe760388065070e 0x184c0a688a30549)) (q (w 0x1ec071844d0242 0x18f4241839d0652 0x15240cc85b1100e 0x1b643fc82550a9a) (w 0x157c198832d0aea 0x1ef415587a500a6 0xe4c3f686290552 0xc82029c61d000a))) (q (q (w 0x20143f4439385ee 0x1ef4195832f00a6 0x1ff2029c0050552 0x22cc029432f8c52) (w 0x18f44ab4053800a 0x120e4af87a4873b 0x1415482ab0f7a 0x120a029c0530fea)) (q (w 0x186422344838556 0x1a9c432476b896a 0x94c3df47fd896a 0x255e321896a9167) (w 0x141a584830fe9 0x14e2ff87bd00a6 0x1a6a241c48b0d05 0xaec19045ff89c2))))) (q (q (q (q (w 0x14c47787e892bf 0x23be37981ac80a7 0xc8a108c2110325 0x15e43f549678576) (w 0x2a5e16d83228fd7 0x1d1254ec8610531 0x205400d8015003e 0x36c070874495a3)) (q (w 0x119c1ba8af495b3 0x23fa56fc63f08ca 0x2bf414c82f9015e 0x106c22e48ff852a) (w 0xfc402c837695d3 0x154a57ac385071e 0x11c41d04b138c72 0x18fc54a4b3b878a))) (q (q (w 0x24663208918952b 0x2d3e18183051161 0x15242a682270351 0x271620589c496a3) (w 0x2d5606780d70d7d 0x234249ec49b1279 0x4aa468c4af085a 0x103c00d42c18582)) (q (w 0xc2c58b4b598812 0x85c15e81f6962f 0x9fa5adc67f0cf6 0x187409c478d8f1a) (w 0x18ec2168b028273 0x239632388e49607 0x13025aec2e50cd1 0xa0c1328269005a)))) (q (q (q (w 0x1192260c43704fe 0x12cc4484b61820a 0x3bc51681809123 0x1c0c37f86bb0dd2) (w 0x2d8e101866c945b 0x8ee11d83f70b95 0x2d8e1728b6304f9 0x3bc14c805108b9)) (q (w 0x2de61ed836296df 0x237e17f84cb11bd 0x4825bdc7270e85 0xd6422c4b83829a) (w 0x2ed60a98ac69767 0x2d820b0c25502c1 0x164c4f84bbb89c2 0x26560db89949793))) (q (q (w 0x582446c88d08b5 0x586156877f0ae6 0x25ba3bfc18d1281 0x175c1934bcb884e) (w 0x164416486828baf 0x141c2f083270916 0x9642028155179b 0x29fe28f8a7e979f)) (q (w 0x2f462d784c30d41 0x2f4e352860b08d9 0x2f5632384cb0d19 0x2bd25ebc3cb0a69) (w 0xb6413e4af587f6 0x232616488c897b3 0x1e0a4b9c0c912e5 0x144a5edc16105b2)))))) (q (q (q (q (q (w 0x9f25eec15909d2 0x5843c1815f17b6 0x214090415f82c6 0x58e265850282c3) (w 0x2a2c1ed85eb1215 0x265632089948f07 0x270a5edc3590715 0x3e45de49c38ac6)) (q (w 0x2f7e1e885ac977b 0x14725f0c0d51111 0xcc4394451d8662 0x59619881648e53) (w 0x2b62198c3d5143d 0x18840a543d581ca 0x287e2b18a828297 0x2cea541c61d167d))) (q (q (w 0x15a44fe4ad98b02 0x23762b088dc93fb 0x277a4f0c6a713c1 0x16043a449df81ca) (w 0x28ae3188a2a8e93 0x25f2576c63b15d9 0x18a4574497d8c66 0x2cee31b8b6e95d3)) (q (w 0x2b12546c1fb1519 0x94456d4ac58746 0x2a7631b8a9c95b7 0x237a446c62f1119) (w 0x180c2ad48df8c62 0x159455b45578aae 0x237631688dc8ab7 0x2a8255bc62f17a9)))) (q (q (q (w 0xeec5314aa18776 0x2abe2528aae94c7 0x22224c3c0b9130d 0x12641d04b6f82ee) (w 0x5dc2974bd5891a 0x182c2994be38a36 0x14ce33f845f14ea 0xa025f1c56317c5)) (q (w 0x57c5964be582fe 0x2f9e35388fa965b 0x29525f4c1a10531 0x24dc2a54a558c7a) (w 0x20ac2ad87ac97d7 0x20e45494bed8fb6 0x2fbe15487e49527 0xf2c2d54bf18f9e))) (q (q (w 0x40c07c874e97e7 0x2fde2b887b897eb 0x2fe600b800f01d1 0x2fee384873909a9) (w 0x2ff631d842d08d9 0x9b6076826d0531 0x1ade25286b70871 0x10e4334802b1561)) (q (w 0x60a558c15f0876 0x1b940c14bff83f6 0x300e0a885069803 0x3016312862b0fcd) (w 0x301e314862b0fb1 0x1a92604c5931681 0x24244cf4c0b8b86 0x15742c589829213))))) (q (q (q (q (w 0x89c2ef49838c72 0x179459c4c0d843e 0x7fc3a445e58bd6 0x3ca59cc5d90bbe) (w 0x3ce14b8295009a 0x303e02a805908c9 0x44271810915bd 0x165c4584011803a)) (q (w 0x57c297852d0782 0x18fc1b589848a5f 0x1934267868c930b 0x217642e868e9823) (w 0x1442609c72506c5 0x13444584a319462 0x5260ac15f099e 0x295260bc413081a))) (q (q (w 0xeec2814c198d4e 0x57c4c84c1b8a0a 0x1e9e0af87a69323 0x22e24fbc15f13ed) (w 0x57c35748b982be 0x360af800c8d5f 0x1afa359c15f0d65 0x57c35a46bf82be)) (q (w 0x1aee0af86ba8d6b 0x1c12381c15f0e05 0x57c37f470582be 0x1ae60af86b88dff) (w 0x78a37dc15f0df5 0x57c47e41e382be 0x22c60af88b091fb 0x29ea55ac15f1569)))) (q (q (q (w 0x57c1a04a7b82be 0x23fe0af88fe8683 0x13025a7c15f169d 0x57c3c644c182be) (w 0x2d560af8b548f1b 0x250a0afc15f1459 0x1bdc0d545e78bce 0xaac3f249438d76)) (q (w 0x29fe2ba8a7e945b 0x1b0a60ec6bb0e05 0x1aec37546c38d5e 0x1bcc0d44c1f8302) (w 0x13443494c218dfe 0x23f423a8b7a9847 0x132c34948fd8bea 0x5400d875896f7))) (q (q (w 0xe82612c82f003e 0xbe455a4c278d7e 0x152a614c323064e 0x119a615c2990be2) (w 0x30b621786430216 0x22c2617c1770501 0x19b432586490b3e 0x189c4224c318cd2)) (q (w 0x5a40d84c338c4a 0x314242812a8363 0x40c6078120986b 0x255e0828956986f) (w 0x9f413f8029183d 0x1a341ee85d8983f 0x1acc44f4c398b6e 0x7940f782ee913f))))))) (q (q (q (q (q (q (w 0x1c3e0f1870e83cb 0x156261dc17d04f9 0x30f631f81b506ea 0x30fe26484c50e55) (w 0x310625480d512b5 0x1442621c30b0d49 0x1122622c3d10796 0x1572623c34d01c6)) (q (w 0x15d45ce41b38366 0x16342c4861d173b 0x312e2b987b49893 0x25ea4f2c64113c9) (w 0x1c7c1b14c4d8192 0x186c33e4c4f8e56 0x394626881498a3 0x314e0d081ca989b))) (q (q (w 0x14d262ac0ef184d 0x16342c4834b0c3a 0x31662cd88b098af 0x205262dc0dd0e21) (w 0x15ec62b4c5d896a 0x317e42a881518af 0x304a630c6390d39 0xd644a34c138d7e)) (q (w 0x251e320855d054a 0x116a631c0c90fed 0x3843884c6581da 0x17459e4c6781b6) (w 0x6f259ec01700c2 0x12ec34141bd80be 0x15e412f4c698c36 0xc82635c1f103d6)))) (q (q (q (w 0x17448a4c6d85c2 0x2ec19a4c6f80c2 0x7ac12f40bb807e 0x227c22e4c7183e2) (w 0x1254253872a98e7 0x186433d4c758d6a 0x14da63bc5890b1e 0x7d40f88839030a)) (q (w 0x27920c2c58d0b12 0xc924f2c58d0b16 0x179c14a4c7982a6 0x31f617b8c7898f7) (w 0x31c263fc2f718d9 0xab463841cf839e 0x320e11e87d29903 0xbfc42686390d49))) (q (q (w 0x32162c5858f05ee 0x32146408c830f99 0x321e16c88d29903 0x32043f18c6b13c9) (w 0xbfc45a4c8198e2 0x1bea45ac639109a 0x6ac29786f10402 0x16dc2dc85e90c9a)) (q (w 0x29e43498897009a 0xbfc63d86951692 0x150411e87ff0afe 0x157c64084c30386) (w 0x31c42bb88390c56 0x213417f8c7a9913 0x162c32081b29917 0x322442641b38b1a))))) (q (q (q (q (w 0x162c0f585571306 0x1f8c2c681f50f36 0x322a644cc710366 0x7442a98b130c46) (w 0x6cc3f18c890332 0x130c638858d0b16 0x38c62d41b39902 0x73c45a855483a3)) (q (w 0x279441187e30c6e 0x6cc1ac8c6b06d6 0x162c6388c810986 0xb5c61d41b38b1a) (w 0x2c0457e88b0839f 0x17a432683bd040a 0x26fc2ef8aa50bda 0x15fc2b385b10a7e))) (q (q (w 0x2104313823d0ffe 0x8f45a482ff0366 0x22d615587e28c47 0x13f461846238c46) (w 0xd6c23c872f09aa 0x108c22e845b0bea 0x1ffc14c81a70d6a 0x78c37f851b0c4e)) (q (w 0x26fe2bf86fb0e72 0x26fc077829111fd 0x9fc17c817d02fe 0x15fc190832704fa) (w 0x2bf4313823d0ffe 0x6ce0d9884104ca 0x5bc5ec48ff85b2 0x99447f88390a6e)))) (q (q (q (w 0x208c3f182ad0f9a 0x188c426863b0c7a 0x188e2c685890bee 0x185c40a8c411091) (w 0xb640ea85370c3a 0x21320eac58d0b12 0x26fe17f88ff942e 0x162c2c782ab0fc6)) (q (w 0x13843524a1785ee 0xc82589c58b0b1e 0x188c11e82d9142e 0x285e17f88b48c47) (w 0x22d2618c4e90d49 0x320c50b82d90366 0x75441c86231046 0x7560a983268367))) (q (q (w 0x61641c861f0309 0x1f32311c4550525 0x26fa0d9c1b3055a 0x26fe2c5858f05ee) (w 0x285e10082050a59 0x213261dc07f0ef1 0x26fe4df82ff0c76 0x162c2c7863b0bfd)) (q (w 0x316e11488b08bff 0xe32635c2db1691 0x9a44fb4c718102 0x29644784c8184ce) (w 0x222a52cc62d0342 0x1c92641c4270c86 0x138c6164c898d7e 0x32360bb88389917)))))) (q (q (q (q (q (w 0x264a361c6c300d1 0x97a4c9c35f01de 0x6ce0f881eb0366 0x7c40f581d704bd) (w 0x1ba437f41b38366 0x1924249866483af 0x324617b8c30991f 0x2df62c582f716f9)) (q (w 0x23aa649c0ff08c9 0x1f4a64ac27f0192 0x33c44f4c9785ee 0x186417786829933) (w 0x188c63d4c9b896a 0x68417f862d14b2 0x1d4638287508c47 0x199a64ec5b51161))) (q (q (w 0x8944584c9f8c8e 0x328e17f86929943 0x15543f181991225 0x32962c6858b13ca) (w 0x2052653c16f0505 0x16544584ca98296 0xcec4d04cab8b2e 0x32be0b7853c995b)) (q (w 0x1ed2658c03d0325 0x99c13e4cb3830a 0x32de1358294996b 0x73265cca1f0d75) (w 0x270a65dc1730492 0x2a9265ec1a306be 0x14a40e34cbf85f6 0xf6c2f284569983)))) (q (q (q (w 0x330e2e7889c8bcb 0x1ad2662c63f14fd 0xc82663c6ff033e 0xc4c6184cc984aa) (w 0x2c4e31d8b129863 0x1992665c1a11081 0x199a666c64908e2 0x22c2667c64b05a6)) (q (w 0x1a9c5be449f893e 0x31de25a8c7696fb 0x334624582c908bd 0x17fa669c43b04fe) (w 0x7f445845ff8d4e 0x162c2c78c3099ab 0x9441904c318c7a 0x7fc2ec4cd785be))) (q (q (w 0xea42c78c6899b3 0xea627c85890766 0x16342c486170a79 0x1004250850698d3) (w 0x1ffc2bf8bfa99b7 0x337e37d86f099bb 0xc8a670c3bb0bc1 0xf944be4ce385ee)) (q (w 0x321466e884107c2 0xeec2ec497d8986 0x6aa66ec5990cca 0xbec3814cdf99be) (w 0x265c29f4ce58602 0x219c62e4ce78b62 0xb2409881350d06 0x16242c783250642))))) (q (q (q (q (w 0x33a615687b498bb 0x212430d8c5d04aa 0x317615487e305fe 0x31bc06d88eb0139) (w 0x24540a284650256 0xebc07f815909c6 0x7c40fa83170766 0x1a1c1548c5d1046)) (q (w 0x287e50f8ae88257 0x30542cc8ce10cc9 0x1ffc2bf8321059e 0x191c34785b9125e) (w 0x122c2894c5d8c4a 0x1aa462e85d10cca 0x191c347865f0d0e 0x1ada2e8c4c30c4a))) (q (q (w 0x5642e846b78836 0xaa43f182ff171a 0x1d456f45d18256 0x319c04e88410242) (w 0x1ed41ac8c6f14b2 0x56448a82ad08ca 0xebc0f8879b01fe 0x1f8c5c684c30d0e)) (q (w 0x1744411812b0552 0x48430b89c8813b 0x72c49f80671072 0x16342c782a50332) (w 0x120a095c27704aa 0x7ac064886705de 0xebe2c481f50b1e 0x72c0ba817113ed)))) (q (q (q (w 0x120e3ff857f039a 0x48406e83af1029 0x1904420848300ce 0x1f34056812b0bee) (w 0x239c41c412b84aa 0xf401f8c6905b2 0x31a464643af8192 0x19c0198035039a)) (q (w 0x4ac38883af0242 0xaac3da87cd04aa 0x20bc04e80e88257 0x7d42c781eb1936) (w 0x2124417809d0b12 0x4ac00b800f1196 0x27442482f705f6 0x1ed412a87d3105e))) (q (q (w 0x20bc04e87cd0556 0x30ec090412b81fa 0x1fdc5a480c904b2 0x189417f829701d6) (w 0x1f340ac82d904ca 0xabc41785d1813a 0x2740ac812b0fc6 0xebc33a412b905e)) (q (w 0x2d821d7c7b50e22 0x7d417b84e3167a 0x322c1d787d30766 0x1f3415587b504aa) (w 0xebe0ac8105013a 0x1ed412a82d91691 0x1f341d787e30ba2 0x21240958823013a)))))))) (q (q (q (q (q (q (q (w 0x310440a412b905e 0x190415243af81ba 0x120c0cc88410ba3 0xc8417b82fb0396) (w 0x94c5c387788907 0xebc09080670906 0xb6c38880ad04ee 0x2743e6815901fa)) (q (w 0x5c43d343af8f6a 0x1ffc2bf84838506 0xc9c19083010266 0x1ac0904675808a) (w 0x94c3d387790192 0x11433a8249149a 0x191c3ff857f075e 0x56407e82db10da))) (q (q (w 0x1ed4312809d0f9a 0x38c55343af8556 0x122c1d78c41102a 0x56407e82db10da) (w 0x20bc095809d0f9a 0x19d60998322875f 0xebc3f182ff0fee 0x1f3409582db10da)) (q (w 0x334a04ec82f013a 0x4ae13285890836 0x72a1d7c1990a9d 0x1ed40cc806704aa) (w 0x10545c787788e23 0x239e3538b7d11ae 0x21044c183810aa9 0x2043bc825318a6)))) (q (q (q (w 0x7d43cd858b03d6 0x21021c0c0670b1a 0x1de431c825318a6 0x19c38880810702) (w 0x313443d87b50fc6 0xe0615488e71092 0x8c4149855d1995 0x162c2c786a505ee)) (q (w 0x1c4607587b50b1a 0x2ac435b849312f9 0xa6417c82fd0bda 0x6841af826d0526) (w 0xd6438886391082 0x106c42a8ae90986 0x27442687ff0afe 0x1ade07587b50c52))) (q (q (w 0x122c388c2e10cd9 0xdec41c84490b26 0x162c2ae85551892 0x324414949158b1a) (w 0x163c48a88410342 0x256248ac0eb0b16 0x122c0d0829905c2 0x181431c844b1082)) (q (w 0x205431081bd122a 0x1ed41c080eb0d6e 0x239c4248c4d03e2 0x213415487e30c52) (w 0x6f6156882f013a 0x31dc40a80d50255 0x2e4c2f0412b8d4e 0xe061018b6303f6))))) (q (q (q (q (w 0x307c37f864b133d 0x9f43ff857f0702 0x239e16d8c408d6f 0x1f343f1812b1092) (w 0x27442681bd1862 0x1ad435b4915905e 0x244414b821f009a 0xa40ac87ff0642)) (q (w 0xb6c3fb826504fa 0x18143fd8b1e8d6f 0xbf4352815f0bee 0xe0435b82f705f2) (w 0x1ffc2bf858b0b1e 0x9f401481590192 0x212427482db0fee 0x32c13286290256))) (q (q (w 0xabc0e18915102a 0x4ac42482db0fee 0x21344178c310fc6 0x4ae0de87cd013a) (w 0xab43da825518d9 0x17fc4248b1305ee 0xe0616d8cc8837b 0xe043fdc2ab0f69)) (q (w 0x2c4c17b81bd0f9a 0x1ada48ac5ff1092 0x1f8c31587f7019e 0x1f3416d8381122a) (w 0x17fc42484e1037a 0x2c40a8b1305ee 0x274426812b1046 0x15cc659409d905e)))) (q (q (q (w 0x4ae04e855f0ada 0x2720dec5730139 0x7ec13e45ff8ace 0xb640768b49183e) (w 0x205420d8b3b052e 0x1ffc2b6883918ae 0x189409587cd04ca 0x21044f287e305fe)) (q (w 0x157c0de87b50bfe 0x18fc65246b7813a 0x17fc42086b71046 0x2742af81bd0f6a) (w 0x244235bc12b0f9a 0x1f3441784e9190a 0x27943f1862b0256 0x15540cc81bd0f6a))) (q (q (w 0x163435b884d0c72 0x157c2c585ff1082 0xb24628409d813a 0x163c5c68b491092) (w 0xaa43f1412b8b12 0x13e412a86ab0256 0x2134265809d109a 0x4ae15687b5013a)) (q (w 0x16242818cd1064d 0x6f604e8153013a 0x123c16285b7093d 0x191c16d8ab710da) (w 0x1f4c18081bd1092 0x1ffc2bf82550d56 0x29e409587cd09f2 0x1ed404e884d0996)))))) (q (q (q (q (q (w 0x123e0a9809c837b 0x25fc24fc5e90a95 0x5ec13e45ff8b62 0x1bc437d86b305ae) (w 0x242c11385470356 0x3b407788590d26 0x99434a891305fe 0x132c53c87ff0afe)) (q (w 0x6f40e188b5013a 0x4ae09587cd109a 0x2720bdc1330fed 0x1ed412a81bd9782) (w 0xaac15487cd0d6f 0x21041008ae68fa7 0x130c2628c851162 0x229424583fd0a06))) (q (q (w 0xc9c66d82c90d06 0x163c17c82fd091e 0x1f8c3ff85890afe 0x1f3430d809d0fa6) (w 0x27412a8c7904aa 0x20be0a985068b13 0x30a245ac3fb0916 0x1aec36182c902aa)) (q (w 0x71c0b780250512 0x6844c98c5304da 0x1a7442085f70c0e 0x15fc2c5858f18c2) (w 0x1f8c09586290ffe 0x95463f809d0fa6 0x212462684f90d5a 0x2ecc4c14915813a)))) (q (q (q (w 0x1e6c0f581990522 0x2722c6c58d03ea 0x1624674479b8da2 0x245467445898f9a) (w 0x1adc2c4c7cd0b12 0x245607786b48d6f 0x1c0a4bec26d153a 0x317c35d883902fa)) (q (w 0x1164420842306be 0x15fc148858d08b6 0x1adc09586290ffe 0x99413f827d0052) (w 0x16362c487d30fc6 0x25f437f82510379 0x15fc17c82fd0b1a 0x9f401486290ffe))) (q (q (w 0x1f4c3f1826504fe 0xb6404e86d10b12 0x29740c041bd8b12 0x1aec374872f0846) (w 0x15fc38186ff03c6 0x17820f1c6290ffe 0x944101832709fe 0x16360d389928aff)) (q (w 0x2104356865f03c6 0xbe417e8c850d42 0x18a427c858b05ee 0x1adc0e1812b0d0e) (w 0x9fc01484c50986 0x6f4132827d0afe 0x2743e987e30b12 0x162416c809d0da2))))) (q (q (q (q (w 0x894114854a8257 0x24fc53f8838837b 0xa944bf81991082 0x162c64a82630bda) (w 0x4ac4118643020a 0x5543bc814d05ee 0x1f3404e8255064e 0x98c55541e38552)) (q (w 0x163c0f188fe8aff 0x4ac41186430b16 0x78e3cd87fb05ee 0x4ac41189bf0f35) (w 0x9f20f1c1e30fc6 0x9941908911038a 0x3cc00686da8b13 0x205424789448b17))) (q (q (w 0x272247c09d01ca 0x23ac3bc458f928a 0x1ade04e814d02aa 0x140c2c7848b1951) (w 0x1f34247809d0d6e 0x208c07f812b1046 0xb640f1448f8256 0x10d41d441e3891e)) (q (w 0x21221d4c7cd013a 0x26fc04e83a91636 0x208c3e682a90fc6 0xb2436843a98256) (w 0x4ac41189bf013a 0x1f3415487e30752 0x123e0aa8b8a8753 0x163e52185f3124d)))) (q (q (q (w 0x1f8a1d4c09d0752 0x208c261895714b2 0x213442083590256 0x119c434863f03c6) (w 0xea440a842708ca 0x130c09588230f6a 0x1ade15683a983c6 0x27435b858f0f99)) (q (w 0xab40cb81d88d6f 0x21462b834d06f6 0x7ac0e881c1089a 0x65e21381b303e2) (w 0x18fc0cb83171679 0x119423388690bee 0x1adc40a842712ae 0xecc0fa81f10752))) (q (q (w 0x78c261812b1046 0x4ae095882301fe 0x15b40c241979896 0x4ac2af858f0f9a) (w 0x4aa04ec197013a 0x15b441c41858ae6 0x4ac04e881518ae 0x177a04ec1850f6a)) (q (w 0x5cc381412b87c6 0xc820cbc727030b 0x72a0d9c325026a 0x7061b1804b00a2) (w 0x177a0e8caab038d 0x33920f1c3e507ba 0x30520f5c32705ba 0x177c2ed8aa10b2e))))))) (q (q (q (q (q (q (w 0x281417d83010d16 0x17d42dc8a1083e3 0x1be405a864d1822 0x1c7439286b30e12) (w 0x7d6027832b0382 0x28140fa85e50255 0x13a460c41f588ae 0xea601681cc862f)) (q (w 0x1c940e08b790255 0x215422b804f0d7e 0xc821d9c41b0c52 0x954098c3250262) (w 0x1ade35389f88bcb 0xe841a184711581 0x11c57446f98e32 0x1cbe0d1835f0396))) (q (q (w 0x161c0f087010be9 0x1c061af8a1e83c3 0x309a3bcc4931565 0x6842ad826d0b06) (w 0xade15b826e8f37 0x7240e6821f0359 0x1f3602881c88f6b 0x9ba3e9c6291821)) (q (w 0x1a323f1c18303ba 0x199a3fdc6830c8a 0x76c0d647ff8c96 0x1ed45ff81830396) (w 0x804183831e902b 0x2ffc0c181dd03b6 0x7761958b2c83b7 0x1a3a183c3b90a0d)))) (q (q (q (w 0x304a411c64f0a8e 0xbfc3118293033e 0x18a422e83e1065e 0x2ffc0e4432f8836) (w 0x304c37581a118a6 0x2ffc0e548398d76 0x9c59648418392 0x147c31c8b769093)) (q (w 0xd7c26787b10f72 0x1e945968907008a 0xf841ac87af0f66 0x7ae0f58324909b) (w 0x249e53c88ff956a 0x1f3c3e283170fa1 0xb64141497d8f76 0x22c24dfc1771307))) (q (q (w 0xee459649c986b6 0xb5c0be828293cb 0xc8465d8ce49423 0x249c0a7813500d2) (w 0xe8439386c7156a 0x71a50fca7900a6 0x9540fa4a5d82e6 0x29fe15487da83eb)) (q (w 0xd6c61182ff03e9 0xefc24a8a1f07c6 0x18a422b804f0876 0x106c21e833f10aa) (w 0xb3415d8cc883eb 0xd8c28d85f511fa 0x1cac35f871f016a 0xefc02986290742))))) (q (q (q (q (w 0x10f419f804f0876 0x1a9c5ee42bb8836 0xf8c1ed8b5e91fb 0x7d421d84950576) (w 0x106c314845710aa 0x1c43a341f592f6 0x7843cd8c128577 0x16142fa80b5001a)) (q (w 0x7d42c3839b073e 0x10f41df8053067e 0x18a422b804f0876 0x17d20f0c8550836) (w 0x11d460883630a86 0x53c03441f58732 0x241c1ad8927102a 0x1c6c37686c703ea))) (q (q (w 0x1c4c38c87170dde 0x14c5968343016a 0x18a422b804f077e 0xe6c0768b2c8737) (w 0x115c02783bf00a6 0xe6e20d88550c52 0x27222a1cacf0aad 0x1bfc37e81ad03ea)) (q (w 0x1a4a0d6c6fb0de2 0x6b417f8623165e 0x29e41248ab50e46 0xb40e681c9043e) (w 0x14c1cd8003004e 0x18a422b804f077e 0x241a0d6c8550836 0x7d61df835b092a)))) (q (q (q (w 0x194c0ed81df141d 0x1a42fa8253029e 0xd8c40a851d0732 0x1c5c05a841b03ea) (w 0x14c0278b2d01da 0x1c4c38d86ef0e1a 0xd0c38c86c70dda 0x1af407841db877e)) (q (w 0xb412a81cc83bf 0x21540ed81f5804e 0x6b420d862908ae 0x2cb401681c8835b) (w 0x6b20edc8490342 0x106c21d843d12f6 0x1c5c1a141ad83c2 0x28121ccc6eb03c3))) (q (q (w 0x6b60d6839b84aa 0x1af61ad819d1161 0x1bfa377c8ef0dfd 0x1844152470d94ba) (w 0xad44af471985ee 0xc07848158e86 0x14c5ea89070dbe 0xea236fc48d077e)) (q (w 0x6ec2ac43a9804e 0x29d42c885309093 0x34c63a48ef88be 0x257e0118a90924f) (w 0x2bc02980d3113d 0x281622b804f1393 0x18a40d688550836 0x106c3148a04941f)))))) (q (q (q (q (q (w 0xa40e64a0590aa 0xf8c49340238046 0x2bc02982ff0d26 0x215420d8457009e) (w 0x283c50fc62914ee 0x77c55a4a0f835a 0x227c02780af0046 0x161c2c285f483bf)) (q (w 0x5cc1ad872894bb 0x71c2fa89270dfe 0xa3c148874314ba 0x106c18f82f905fa) (w 0x12a424a81370266 0x34c35d86b50d7e 0x95418fc04f015e 0x6b40298a0f140a))) (q (q (w 0x106c314845710aa 0x13c44f472984f6 0x14c507c62908ae 0xbfc55a813094eb) (w 0x1aec53a8a7714f2 0x1ca421c802b015e 0x106c22b804f00a6 0x18a413d81ad10aa)) (q (w 0x215420d8a0e8e53 0x90437f4a0f80a6 0x5c416b82828483 0x14c06b8c9894eb) (w 0x13c02981de9523 0x304a0efca79015e 0x10e41f18a9d8056 0xbfc3118a1f0d26)))) (q (q (q (w 0x6b43e580af03be 0x115c027872900a6 0x77e42a841b0c52 0x1ca60b881fd0505) (w 0x1a441f1864d0741 0x14c44f4a1f8d26 0x283c1348a429543 0x2a9e0bb8b2c941f)) (q (w 0x115c02780ed1112 0x10f41df88550c52 0x14c507841b0876 0x1bcc4bf87b4941f) (w 0x99c0fe821f0dfe 0xa0c0e681c90bda 0x5d401388890502 0x115c027843d141e))) (q (q (w 0x18a453b88550836 0x7f406a81de83fb 0x16e434941df83be 0x1ed424a86bc83fb) (w 0x87c39486ff0de6 0x283e04780648e53 0x193e32782b30d21 0xefc0298175154d)) (q (w 0x71c35e83b2954f 0x285c37f8243092a 0x10f41df86b5165a 0x18a422b804f0876) (w 0x17c414188550836 0x7321d9c28104ce 0xecc01381c90e52 0x14c553828104ce))))) (q (q (q (q (w 0x13c21d843d077e 0x215420d862908ae 0x194c28e85f48767 0x241c389871706b6) (w 0x273424a82d10686 0x9a4140827f02ee 0xefc02983b30006 0x18a422b843b087a)) (q (w 0x77c0d6839b0836 0x125631e82a48767 0x90e12682430dfd 0x722120c24b0481) (w 0x1bfc120821f0d86 0x32d2120c0530d6a 0x92450e424b85a6 0xb4e0578aa0849b))) (q (q (w 0x17d21d9ca050765 0x66c37f46518ca2 0xefc5964653838e 0x1cc2394c43b087a) (w 0x222215ac475056a 0x1ca223ac0d702ea 0x35423a841b16de 0x11d607780ed00a6)) (q (w 0x494361814f0279 0x2cb41c883951072 0x106c314831f0872 0x3bc07686b50dc2) (w 0x9ac32846e180a6 0x1dea328c5b50dfe 0x28160758839970e 0x1bfc1e182010dc1)))) (q (q (q (w 0xbe459681c714ba 0x10e4148828f05fa 0x106c314831f0262 0x14c07780ed0d6a) (w 0x215420d862908ae 0x215423a81ad04aa 0x19420efc1df0766 0x1e6c0e3858302e6)) (q (w 0x304c0d0855b0a36 0x14c07680ef0d6a 0x215420d862908ae 0xa3e0ef833d0766) (w 0xa4417e82f90e19 0xf6c095431f8262 0x18a422b828f0257 0x4ac493428f8836))) (q (q (w 0x77c14784391546 0x18a422b8475035a 0x215407680ef0836 0x34c12a80530766) (w 0xecc42a8475035a 0x6b61338ab48257 0x7220efc04b0f99 0x77c22e804d008e)) (q (w 0x290c0d6832083bf 0x13543938ce505b2 0x1c242f0873909f6 0x11dc53a83bf0e92) (w 0x78c1cd843b087a 0xf042f041ad84aa 0xece483828f8772 0x14f4108c0390421)))))))))) (q (q (q (w 0x106c06a81ac8787 0x144a0d6c12b00a6 0x9a435f43db82b2 0x1d74140833f15b2) (w 0x11d60bb843b087a 0xcfc13483e118e5 0x106c21e828108ea 0x77c06a817700a6)) (q (w 0x106c31481ad02ee 0x3b405b44758256 0x6b40bb8be0816f 0xf945af41ad88ea) (w 0xf04483847587ba 0x6b22adc7790cda 0x153a0d6c41b139a 0x208c22e46518342))) (q (q (w 0x1b5c31480f109aa 0x1bdc3da87090e72 0x1b860e480530e4e 0x13ec22e85471671) (w 0x7243da86e10dbe 0xb4013826f056e 0x1bdc38983430006 0x14c31487270e0e)) (w 0x10ec21e83bf08ee 0x26f8836 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1491011),(4,4353872999243007352887),(5,17114521813),(6,1805979735667294212),(8,127008694263955),(10,1053962173398220933),(13,1053962173398220935),(15,1053962173398220947),(16,657604719426961424),(17,468400752277233669),(23,62871669684270893737582734),(41,67),(67,9076622340864584368191),(78,235),(79,1013431976714305617),(80,1108007568822427798),(81,52292129844532700460974216),(91,26297162090371741957390355),(93,7342691439533838475398),(108,5598172856964450364400384191070212),(121,84024698282161779601981458),(145,14430101639),(149,468426044132204585),(152,4161142805),(156,125908847091925),(157,1139531666433941652),(165,120960709206197),(175,10779756650938334606390874889960962898313741484036),(176,92919471194260),(177,572010485164728352),(178,216060880781411),(189,418867754385711137),(192,10773348923201055662084),(193,10773348927599370608644),(194,122105418945716624359235621),(201,810742502202318980),(202,1026919682362613892),(203,17614319690372888063741565640026431525),(212,10846928735012546469894),(213,10847144907794660253702),(214,468422195707027497),(216,8634116660276118233255),(217,6241632304),(222,4353900032388126728239),(223,1035923583082487942),(224,98531291680769657035685929),(231,55528894382125),(232,4989943235028163332652132758528036),(234,6510051376),(235,1319612968828518444),(237,17282053281004062463399841271317151750),(238,3689691126247949647876),(239,35667148993257142550298631),(240,1824012829767278596),(241,57180980633648),(242,12685050031),(245,1819524075559976992),(248,2576123541720815721441772662415408),(250,57179235491845),(254,69825297104943),(264,98967322140813),(280,105014636109975),(283,67102983767830900373586054),(285,16040902799),(288,17614380458364770611592071022116913156),(289,1783483730447704105),(293,68723436593188),(294,3020234784),(310,531472588476825619),(311,92797499558986560759456650871527232286908006438961158),(327,57179772592176),(329,34088551759894),(333,105007051751446),(337,1035944471051493460),(346,15053110685878018875453),(347,14905252968024146075666),(349,1134987379641188476),(352,119859586490514),(353,9076897086833086128283),(354,68727664451629),(361,243207025671061508),(374,9335106447525834768546),(376,16912982196),(378,1013430876867526816),(387,436899746557763616),(389,9408893424920318804130),(392,896281203341713490),(395,140204712927415),(399,8032096677770187788509008531480597),(404,80273342496835),(407,21103604038919223993065111063061741572),(408,16913375373),(409,887298196832829572),(410,896305396087570564),(411,950348591616016516),(412,124804368744580),(416,3099395315889445421062),(417,1459221259950268420),(420,112713230590085),(427,8560316187478465282246),(430,3837386691974577709063),(432,1468220762757849094),(433,1468229558850871302),(443,1035945575865442438),(448,68723637919785),(452,8523332619641111781512),(457,12818284592),(459,1053968221987332231),(460,1319609671501783044),(461,7181500457),(462,1148555359906676919),(464,15053020595190753755202),(466,923326993851793540),(468,468412297619251205),(469,932334193106534532),(471,6161744005855139651654),(472,986377388634980484),(473,2150192939741714679653293256736772),(474,119860593524899),(481,604186074244249544311061151885),(490,99515802632276),(493,140752589668572),(530,14757800630218742456338),(536,9003056070092773687460),(537,981902380739747986),(548,120960574849172),(552,9445872501804441968788),(556,51682885550102),(559,1153060608667254972),(562,122060220711062),(565,123709488226454),(570,57180980633641),(571,52232909922324),(573,4685896383670841393178),(577,262463237818372264576912883718),(579,9408884439714383601799),(583,53330475032593),(586,9408695262138332397718),(591,4538430527368699109414),(606,138553499295956),(608,230282539526695494737429979142),(611,119688342092277903713206338),(619,311992929939422362203222278210),(640,70126147096801536703266948),(654,222108194734179),(657,309520677154868823049275588645),(663,17614380564842425028692158333682303012),(664,743153319124181060),(665,5192923329947630627136762545610900),(668,1062977070777794724),(671,69827176489022),(673,70126220825214540153864254),(683,1071984270166769830),(685,1393940871913730845655178271996626067293282308),(703,9076653868809680478247),(708,4353710857561391407145),(709,2393537278867217863065048172249092),(710,4353900032387388465159),(711,6510256181),(721,13429788191944442740780),(725,130307430383788),(726,138554371571884),(735,13503584176538181550126),(740,139654017630414),(741,131407076245678),(742,139654017433774),(744,8523251546600273920150),(747,490945691871838240),(750,135254628819094),(754,4161085461),(755,69825297104947),(767,4686004476659773456422),(785,4685941425714160394281),(807,572022030170824763),(808,35667370430758767548620841),(809,8032096677768601368518669711515684),(814,1148555905367113890),(816,4612172464368527114300),(821,68726725247029),(826,51131451932693),(832,1148536116574019782),(834,35667149065308140458000406),(841,69826371108926),(842,69825297047574),(848,1153061708313116862),(849,113260906021007),(855,1751936540138848260),(856,53332018872340),(857,1769950938648330244),(858,1787965337157812228),(859,9408979023552627589310),(860,1751958533056086060),(861,1823994134176776196),(862,144296839210555928168030771995941166981159),(863,1842008532686258180),(864,7748447747163028619411),(865,2435051291319650533380),(866,3318025),(867,3350793),(868,118208238616712),(869,69825498636355),(870,3350797),(872,6510067772),(873,563003285440184388),(874,3350805),(876,15369674899),(878,139104663273524),(881,3350811),(883,3219749),(884,3252517),(886,3350821),(887,262474118076966323544475885574),(889,3252519),(890,3285287),(892,8275485591804860788177345702281220),(893,1769972931565568044),(894,14646976032994075500562),(895,1783483730447679532),(896,463926292795531271),(897,1819512527466643500),(898,1842030525603495980),(899,14352044320389790793794),(900,14499618272979467206722),(901,14794766178158820032578),(903,38085074311363111413989420),(904,8389492828),(906,3252549),(907,3318085),(908,9076820501996967739455),(909,3187015),(911,3252551),(912,3285319),(913,3318087),(915,14942340130748496445506),(916,247613700556306142509884555268),(917,14610298737421724516418),(918,756685010740740136),(919,31435871731119442756968455),(920,15053110685878018850874),(922,3318097),(923,14499708363666732302394),(926,3318111),(927,1026900988382969956),(928,123709958094993),(929,14905536733288342437946),(930,954843394345042004),(931,1134987379439861884),(932,307042076661112988414421516332),(935,1143994578694602878),(936,1652879341253935148),(937,963850593599782998),(938,819735405523927094),(939,1035908187637710950),(940,1008886589873487968),(941,810728206269186100),(942,3984965149811403989012),(943,69218862368708617372147772),(944,3984965149812410720297),(945,3837377668281373466665),(949,1139534415078768836),(950,9335065928322052685958),(956,68725584339004),(959,9335097462319832539309),(961,38387748641262869798314016),(964,1071984270166999255),(966,2150098844208105591415719610859524),(973,1315884179831807271071589527514254725945016324),(979,2150098844208105591415721020260358),(986,727940178934492589958258294790),(991,3557163040),(1001,69826371084375),(1002,8560329705973257527462),(1009,8194816467083355486296141260275716),(1013,1040455772025577641),(1015,77380587633871627382128813),(1017,77380587633871626778149068),(1019,32989040254996),(1021,5132053815797784654234915712122974),(1022,1148557009039925461),(1023,68726724984891),(1024,1098995416999551045),(1026,46734747664437),(1028,959359089606967336),(1034,14905536733288342437936),(1047,6510313552),(1052,1134989579402575888),(1056,722988418703555085364703068164),(1060,74357498236005667501957255),(1062,247753478934830879904239760316446888050692),(1064,126456051867702),(1065,572025880072405054),(1066,51682885672982),(1067,563009333223923780),(1068,69825297276990),(1069,1153061708313116883),(1070,4686004479955556556822),(1071,1013432525396541492),(1072,51682885394454),(1073,531458844581601302),(1074,9445881522748330311893),(1075,50583374045204),(1076,1148539965200285846),(1077,17114521810),(1078,69827377725500),(1079,116558367064148),(1080,117112082702469),(1081,4353927054535982620742),(1082,120960574963893),(1083,12950091770787864870978),(1084,9408979022453115945148),(1085,123705125666952),(1086,9408979012007419617453),(1087,60480052396080),(1088,9003074083391570215081),(1089,9076843046387410722982),(1090,127008023134358),(1091,572025880072536158),(1092,30240126828564),(1093,135255031472338),(1094,572017632124526614),(1095,53332018757652),(1096,1099002018432434381),(1097,9445881522748867313852),(1098,4161183785),(1099,69827176415287),(1100,1148541614467235975),(1101,1026943867390058592),(1102,69827377872958),(1103,2435213424755130548228),(1104,120960574922900),(1105,12818186272),(1106,5132068673494926748087891515539488),(1107,756686656652083240),(1108,140202162569366),(1109,1143996227424780340),(1110,122604070322238),(1111,69825901232176),(1112,262470492037476332793191841836),(1113,29139809861649),(1114,14832771169),(1115,47834460618772),(1116,17282012711237326575327518455906025508),(1117,117653515960360),(1118,3624304680),(1119,127557107761288),(1120,7181090856),(1121,69825498374192),(1122,1108003719122149526),(1123,468430992873914404),(1124,1153060607592603709),(1125,87970997764231),(1126,123709488152726),(1127,572022030372397118),(1128,1139534415481462938),(1129,382843355748802580),(1130,1148557008301629628),(1131,140754602959056),(1132,69825901346878),(1133,4686004476659773489222),(1134,69825901404230),(1135,572010484828921878),(1136,10134519894),(1137,68725651185684),(1138,69827377766453),(1139,8389304373),(1140,68726255484988),(1141,87970997764241),(1142,10805018672),(1143,5192923322692562900758818080989252),(1144,69822679760934),(1145,4026794001),(1146,45633759518740),(1147,1044961022799683748),(1148,743151116342337574),(1149,9445881522749001547998),(1150,140204712927452),(1151,14905541226988002680864),(1152,623995532908949338447685451972),(1153,8389607516),(1154,32989040255012),(1155,262473514794756239832709087236),(1156,4612172464368527048740),(1157,572010484829143110),(1158,76473561146694288360972484),(1159,76473634987712128721838227),(1160,531458844581601318),(1161,69822679785510),(1162,119989097627488584571437060),(1163,3984965149814021595204),(1164,75566866777478066511241399),(1165,604186074354943536038968729682),(1166,454892702644117542),(1167,572010484829167686),(1168,69827377856604),(1169,42041825443638678169279933591151755396),(1170,50583239802933),(1172,423386199433461815),(1173,1026920778988101686),(1174,68723033899040),(1175,8389607469),(1176,38388007008286933571305521),(1177,53332622442513),(1178,67623992074260),(1179,531479186016493606),(1180,1004420926618452022),(1181,68725651431484),(1182,563003285440069692),(1183,55528894308390),(1184,9335097462319832473764),(1185,252559716987521837668862312452),(1186,53332622876704),(1187,4827785482278566801817606686490711),(1188,9408965512754617868478),(1189,75566940623001157109170323),(1190,122602056810528),(1191,9445881522749001547966),(1192,1098995421160382485),(1193,8560320698775009263749),(1194,68727664844892),(1195,122060220833975),(1196,68725651243059),(1197,563000534983155732),(1198,1148536116573552735),(1199,468396903785209861),(1200,9371909852130196578344),(1201,53332153114644),(1202,53332153114677),(1203,67623992123424),(1204,68725181423666),(1205,1108007568553975958),(1206,139654017376430),(1207,125908377288852),(1208,32988100558865),(1209,120960573808661),(1210,130299510718512),(1211,486445941139071012),(1212,1035926878865449012),(1213,68725315903508),(1214,6641395388264651079732),(1215,69827176489054),(1216,68725181661204),(1217,3557064724),(1218,127008694296791),(1219,1108003719121903763),(1220,118210789040275),(1221,9445881521099733999806),(1222,4353927054535982620710),(1223,117112082825397),(1224,314470321470415540720478142508),(1225,35667149065317486306836487),(1226,8781695141208258961583),(1227,4538430527368699109446),(1228,1153045214430601376),(1229,1153060607928934560),(1230,1153045214095081632),(1231,68727664844860),(1232,117111142907997),(1233,121504558719036),(1234,7342335623273948921894),(1235,69827377741886),(1236,9076843046387410083975),(1237,4161011729),(1238,69827377815646),(1239,9999671349),(1240,8781690634858913120422),(1241,118211795779765),(1242,9445800442560800989344),(1243,1013430327111630998),(1244,1148541614467629206),(1245,1044962121102721159),(1246,1148541614467727510),(1247,55528894308372),(1248,9408965512753543241791),(1249,56631627399206),(1250,1071978770998018193),(1251,1134986279256465449),(1252,382835656684118022),(1253,114362498449541),(1254,68725181661237),(1255,138550679412790),(1256,138553900974141),(1257,9261364533069014925476),(1258,633902378211967181993612247202),(1259,125356406022196),(1260,139653278580841),(1261,125356540239926),(1262,138553766936681),(1263,8117526758669507674244),(1264,9408979013657022865618),(1265,824251100920053800),(1266,30226134173690329695305732),(1267,454896551270432809),(1268,9003002017000365129797),(1269,563005482785480745),(1270,12683968544),(1271,7047444454062500708488),(1272,4612172464368527310884),(1273,53332018831392),(1274,130307430383781),(1275,2150190453584585897409895756611588),(1276,9445881522749001416894),(1277,131398888128560),(1278,572013784303329321),(1279,15053020599039849799746),(1280,463926292258414633),(1281,4026867744),(1282,1134988478279507984),(1283,531458844581347347),(1284,53332421550148),(1285,69825498669088),(1286,572010485097603104),(1287,7305658333200229924999),(1288,55528894341140),(1289,1013431976714305681),(1290,633901773675243358091503009859),(1291,468429893160902701),(1292,9445872510600199241915),(1293,7674777876553801015436),(1295,8275537590727082831315641160974398),(1296,35667149065325183895003177),(1297,1148545463832297679),(1298,936862535100989575),(1299,140202162667727),(1300,139102516822221),(1301,69822679752751),(1302,138549807513654),(1303,1144034165945630846),(1304,68010268644528307246350356),(1305,130299510718544),(1306,7181500496),(1307,14899929223),(1308,572022027553513494),(1309,69827377799228),(1310,495453140528439366),(1311,1098999269653364757),(1312,8389484636),(1313,5704687666),(1314,118211393142934),(1315,8389361723),(1316,9408965508355497582782),(1317,4353900032388126597161),(1318,572024230804594735),(1319,6174711875),(1320,69826908086334),(1321,127008492937429),(1322,1153061709319749815),(1323,58830852235300),(1324,4685941425713019543593),(1325,30239858483222),(1326,64878367359026),(1327,68725651120160),(1328,4612154448320146350157),(1329,563007134804615245),(1330,4353900032388126400519),(1331,35667149065325183358066720),(1332,486445941273698340),(1333,35667149065323536439697440),(1334,860252403705200678),(1335,486445941273698372),(1336,9076766462650871070886),(1337,968378385771675814),(1338,29140078370836),(1339,69826908086366),(1340,8523595835),(1341,3431436709216217350150),(1342,134702322122836),(1343,123157449801782),(1344,4353900032388327727111),(1345,125908847075538),(1346,12819341344),(1347,4161232928),(1348,9445872513900345000045),(1349,4686022498754461556768),(1350,563007134804353069),(1351,108312969494662),(1352,3136189716049103593478),(1353,1026940575633997924),(1354,127008023158934),(1355,68723637919776),(1356,743151116342337544),(1357,118207567093831),(1358,252563344687448504474666156038),(1359,1108007568553697430),(1361,58830852235332),(1362,572022031244574779),(1364,76171329655755785862004884),(1366,70730204196258027511496836),(1367,68725181653069),(1370,1819512527466668073),(1372,981902380337037398),(1373,9408843900169905340502),(1374,9408947493957323702462),(1375,118211594346631),(1376,50583642480708),(1377,1044962121573073032),(1378,138553499295951),(1379,68725987065888),(1380,8523849825),(1381,572024230267830327),(1382,1004420928631717972),(1384,981901280825409620),(1385,3837386691973973729321),(1386,563007134804607024),(1387,609136625549340423124380074134),(1389,8388976672),(1390,127008492937366),(1391,8523395679379461947524),(1392,1044949476047986823),(1393,609136625549358428175966994566),(1394,127557309087877),(1395,3837386668332997222436),(1396,47834460635158),(1397,131407076245695),(1398,77380661434351023514378446),(1399,936857587298787463),(1400,8191322751502737924134),(1401,122060220588167),(1402,8818588628804915724369),(1403,604181540181999570305777287332),(1404,1013430876397756576),(1405,1468220762757849127),(1406,56628540227631),(1407,4353895502396998729735),(1408,4353900032388126875727),(1409,140202431144134),(1410,42374132388109497791028127430919815206),(1411,68727664902197),(1412,6510329941),(1413,69823015346208),(1414,1153045214564835488),(1415,140752589545632),(1416,68010157747887788702957702),(1418,66800826099900788803485832),(1419,633902378470239620021729198242),(1420,92369111253032),(1422,1139534415078654100),(1423,563007134804508725),(1424,1108007568553951415),(1425,125355600715816),(1426,680108421227929682),(1427,950348591616041092),(1428,53332488224785),(1429,14429511775),(1430,30225949706249592599789572),(1432,69826236964912),(1433,549707644132965457773498335366),(1434,572025878663045180),(1435,1108003720128938134),(1436,2515291169097210980392989583048770),(1437,391858251249369095),(1439,1099004217925476562),(1440,59380540940324),(1441,68725181661252),(1442,819754098966577300),(1443,34088551882774),(1444,69823015346224),(1445,68726255165481),(1446,68725986992195),(1447,2576128490155799620174094440783916),(1448,5963320608758734235036160794886150),(1449,77380661294717441678770326),(1450,15089819494550180372486),(1451,5704704053),(1452,1053966022494265479),(1453,5192923331761572821935160869372066),(1454,563017029805056045),(1455,60480119504937),(1456,122060220711095),(1457,563000534513369133),(1458,47834460618805),(1459,8449568142649491169340),(1460,68723168157716),(1461,720658413684662405),(1462,68723033915428),(1464,3557179412),(1465,3691421716),(1466,4161142801),(1468,1468229559052197894),(1469,572017632325853246),(1471,1153061708312993982),(1472,1139534415078768788),(1473,82473305309217),(1474,1108003719927685270),(1475,10067542161),(1476,1098995421161300116),(1479,507921),(1480,69827377815614),(1482,1013427027905642644),(1483,1108007568553951367),(1484,130307430326444),(1485,77380661420849021262217422),(1486,9003074084491283415253),(1487,69218862368687170989236274),(1488,100067638845575),(1489,139102651064525),(1490,1153061706366836926),(1491,1044962120297414791),(1492,15101255815),(1493,1024017),(1494,125908847075476),(1495,125908847075509),(1496,140752589652176),(1498,8389402718),(1499,127557309071529),(1500,4026925073),(1501,1148541614467629239),(1502,15503909011),(1503,1062977070777794597),(1504,6509994032),(1505,1044962121103302792),(1506,12818587708),(1507,968387732627292295),(1508,563007134804705316),(1509,125908511531156),(1510,626473226744607869085566763040),(1511,9335178535351274446865),(1512,1153061705090981983),(1513,631423777755100336306609701014),(1514,123314344747336099095494722),(1515,73753035317191154398240964),(1516,3557179428),(1517,127556503273543),(1519,138554371711148),(1521,463926291520200745),(1522,454892702778163205),(1523,9408979023553500029150),(1524,4353895502396998885398),(1525,35667370430758767011749926),(1526,69521499588933697965695072),(1527,138550612820022),(1528,138546787041332),(1529,130307430424748),(1530,1144032512986611838),(1531,1144006672785416293),(1532,116560313360519),(1533,311992929976338370547801489474),(1534,9408839397120100843670),(1536,14315123789751604518916),(1537,53332488618001),(1538,17047142519),(1539,14362787959),(1540,68726389776420),(1541,77078245480481981489201327),(1542,57179973738535),(1543,122060220211335),(1546,2576128491667288936085707345477676),(1547,8634089656273022886021),(1549,53332622811168),(1550,262463237744553761983627837444),(1551,2028404386586195586886435954900998),(1552,262460819745340580137078677510),(1553,572017631654699070),(1554,1008926177124515936),(1555,262470492037476332790507159556),(1556,14905446626106859135008),(1557,35667370430758766541848598),(1558,122060220588179),(1559,454892702778335252),(1561,17047535735),(1562,14161494171),(1563,999917325514866823),(1564,4686022498755199959119),(1566,8560329705974398263431),(1567,119687567288493311217205314),(1568,68725181481013),(1569,5172633493308538258687149508755618),(1570,1067476821644779680),(1571,14765695109),(1575,262474119257666047147430658054),(1577,3837386668332997222408),(1578,17614096576439607659654618920056406020),(1580,2535571103424878000936832075251758),(1581,2251609936497372893390938420232236),(1585,81917643251765),(1586,4353854987594686193683),(1589,572025875844210736),(1590,8389115952),(1592,127557309087889),(1597,4686004471159463534630),(1598,12818587696),(1600,2150190453584401461496005454520324),(1601,123709488275639),(1603,46733808017428),(1604,1472713363241877508),(1607,68726725238869),(1609,14899929286),(1611,12818227248),(1614,2251609940426824538008949281472556),(1615,69827377856572),(1616,2150158270771006118244577152696359),(1617,69826371108919),(1619,90713736257556),(1621,269902968825080357342314709038),(1622,117107921231941),(1623,9003074083391570214949),(1624,810742502202318997),(1627,531458844850053158),(1628,122407539720160235898421252),(1629,468429889603969032),(1630,463926292795170823),(1631,69826908110907),(1632,32947065962167475334619174),(1633,572025879468318782),(1634,130857387729111),(1635,17613609726801645310645872814238875652),(1636,4161241129),(1638,68726725271643),(1639,68726724976693),(1642,2150158270771006118243477641109550),(1643,8389115949),(1644,495453138984509485),(1645,6510190624),(1646,563017031013433421),(1647,262474118076930293647676858374),(1649,12818284576),(1650,1819524075560099884),(1651,4686004476659773259838)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749055,get4 s2749055 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749055 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb401386f50f69 0x2d4078889f0db6 0xf841f2845d0a92 0x17c4029862904de) (w 0x1f8a05ac41b087a 0x40ef81e10dd6 0x10f41df80b5000e 0x2d620d86290876)) (q (w 0x4aa0f0c1010eb1 0x2d61cd81ad016a 0x14c23a83bf17f5 0x94c0a781ea84df) (w 0x151c6728aa483d7 0x72422e8249156a 0x9c07887b5039a 0x241c37b8003005a))) (q (q (w 0x134439387090dae 0x2d452e805304de 0xefc09584770c52 0xe20d843b087a) (w 0x11c02683991081 0x3c600083e108ba 0xc000c001120e 0x10ec21e8477077e)) (q (w 0x14c20d862914ba 0xe05a81ad0256 0xa05ac2551799 0x4cc193400392c6) (w 0xe6612a826f826e 0x18e43ef872f1659 0x33409882f71316 0x195453f86a7062e)))) (q (q (q (w 0x1f9a36dc02b00a6 0xa3c36d46df8552 0x10e44be82550dbe 0xa3e5f8841b0732) (w 0x8e01180530765 0x954011826f0871 0xe66029890684df 0xe6c13743b38056)) (q (w 0xa3c26884cf0836 0x9be00181ad0256 0x95427d80230871 0xc4c35285af16be) (w 0x1f2c3dd86550c7a 0x1324261841b0fa2 0x20ba011c4c50996 0x1f841d9828f8772))) (q (q (w 0x131426484370552 0x1b8624e84388db7 0x2fc4011841b0db6 0x6b4095800304de) (w 0x2d2409a83248007 0x11d41cd8bfa8047 0x1b6e0768a0684df 0x41d081f50d7d)) (q (w 0x1b6c52884d10c52 0x7d6314826f05fe 0x1afc01680270391 0x11dc0fa402784da) (w 0x106c21d843d077e 0x11d45fd41c980a6 0x2102137c84703eb 0x1bd60cf86eb8096))))) (q (q (q (q (w 0x3bc0cf86eb08b9 0x64a373c6e70d66 0x9542f046eb8b4e 0x1cbe0d083628e1b) (w 0x1c4c37a80270e36 0xe7c37c83430dda 0xac0298629072a 0x2bc0778b2c873f)) (q (w 0x18a41ca839f08ba 0x6b409580530836 0x1cbc22e439f8056 0x1c8400380ed04da) (w 0x135439c873b0dce 0x14c20d8629073e 0xe7e01581ad0256 0x3c422e80af1659))) (q (q (w 0xac1cf839107c2 0x724029841b0c52 0x3c609581ad0006 0x11c41cd84a717f5) (w 0x34c373439f87c2 0x2bc23884d50e72 0x14c21c839f08ba 0x11d40e4841b0c52)) (q (w 0x4ac0d6800301e2 0xbfc36d832e81e3 0xbfc2f2432f8c52 0x4de09b8674873f) (w 0x15620e4c39f0391 0x72407844758aea 0x3c609581ad0006 0x24020e4c09d03ed)))) (q (q (q (w 0x27418541f7813a 0xbb604e82ec8617 0x522f2c09d13a9 0x27400d4015813a) (w 0x7e04e801e8037 0xe5a33ac09d1559 0x2745ad4397813a 0x1be604e8b168ddb)) (q (w 0x305a38dc09d16b1 0x2746214721813a 0x27604e81b08e5f 0x90a0d8c72306c5) (w 0x1bd40e0826b0dd2 0x1b9c54e871d1676 0x3c2121c02b0836 0x88c2df46f58cbe))) (q (q (w 0xee41e085d90bc2 0x132c26486bf0742 0x1d3409586f5098a 0x197c001802b0dce) (w 0x18a420d8053035a 0x3bc121845c8447 0x6b4314841b0446 0x132432f800300a6)) (q (w 0xe82111c12b0dea 0x14c35f8153060e 0x1cdc2fa42438056 0x1c741b1416582ca) (w 0x1b6c22e82f902ca 0x88c00380ed0162 0x197c00186290836 0x1bd426284cb0992)))))) (q (q (q (q (q (w 0xa342fa41658256 0x2455a8743064a 0x106c0b286e08013 0x9a0b2c6f50736) (w 0x428e8c290012 0x13f424c8bd50e4e 0xe6c0b2843b087a 0x14c0d686290836)) (q (w 0x132c264865f0006 0x2637a812b098a 0x54c21c89e50a0d 0x9e029895f093a) (w 0x10ec21e849903b5 0x6841368993004e 0x197c00186f50012 0xe02986290836))) (q (q (w 0x60a004ca41108d 0x3dc0f040278406 0x1f2c15487e081ef 0x76e1b1845c82cb) (w 0x5220f0c0f50e8d 0xa3635082238476 0x1d6a183ca7f0f89 0xb842ad4499802a)) (q (w 0x126c004812b00a6 0x106c369802b0006 0xf040008b2c8a3b 0x59421c87790cda) (w 0x33406984a905c2 0x6b409586290836 0xa440e3416580a6 0x1b9455a80270262)))) (q (q (q (w 0xf8435786bb08ba 0x1ce42f684d51676 0x1b9c3bc86690cda 0x34c2548a4705c2) (w 0x4ac314841b019a 0x59428e8053035a 0x156e2548a408a3b 0xe7c0b2451d8a3a)) (q (w 0xbf438141658a3a 0x5960b2897a873f 0xee406680010485 0x1274283843b0872) (w 0x6b4314841b02a6 0x1314264884700a6 0xc0b280f10256 0xe0298bfa8003))) (q (q (w 0x4c40e382250dfd 0x16840ef82410d6a 0x19b406680d30a52 0xb84523897b0872) (w 0x14c314841b0952 0x2fea078c55b0002 0x9043294165969e 0x19b2120c0530d6a)) (q (w 0x1e6c0ed451d8952 0x1c0a0edc00701da 0xa4c0b981c10442 0x77c65e845d04d6) (w 0x1ad40778b3b033e 0x30fc393871f03b6 0x76e31484c9098a 0x313c28d88150be9))))) (q (q (q (q (w 0x90c22e80b104aa 0x14c393862905a6 0x1d0c16689668163 0x1bf415b8a8685a7) (w 0x14940a982d30bea 0x1c9c058800703be 0x10e419f833d187e 0x6b4314841b0876)) (q (w 0x1324078800100a6 0x127409584c50996 0xcfc19e81da8163 0x14c095841b0872) (w 0x2c624e80b10002 0x76e07881ad17e1 0x143c33d840f0b55 0x186c353865510fa))) (q (q (w 0x5400f8754856f 0x56446b8b0f0e36 0xadc25784b70552 0x6b418386df0d4e) (w 0x2c4290812b0986 0x6b44be81db0002 0x1c320d6c0b101e2 0x1ad420381df0a52)) (q (w 0xcfc31480cd03d6 0x1c1c39987270e56 0x133c21c833d09a2 0x106c21d81ad00a6) (w 0x76e09580b10002 0x4ac12a81f10365 0x6b40ed800100a6 0xcf40588002835b)))) (q (q (q (w 0xf84000841b0872 0x7c3a340038256 0x102438d80150367 0x2b464441db881e) (w 0x72c3a381c1033e 0x1ec04089c718a6 0x76c1c3806700e2 0xd641f0800308de)) (q (w 0xcec0d680530256 0x420d8439067e 0xe05880f11062 0x281435a8253063d) (w 0xc22e80ed01de 0x10ec21c80c9067e 0x402986290836 0x9ba001c0f1035a))) (q (q (w 0x4ac0018471094e 0xe05880f100a6 0x32f40e386bb0309 0x77c12040f18342) (w 0x16bc2ed85290b2e 0x3c441586390d4a 0x4c417b82fd05f2 0x334029862904aa)) (q (w 0x4ac26188330caa 0x10ec00181ad0162 0x420d8439067e 0x103c2048a2e830b) (w 0x7c00d8756833f 0x14c0fa41c1802a 0x10e419e80b10256 0x144a0f5c0010836))))))) (q (q (q (q (q (q (w 0x2bd45af41f18d4e 0x1a8431c85af0afa 0x95409882f71316 0x90632a86a70386) (w 0x19c65d8cc70395 0x12dc5178367070e 0x3c4422819f0a22 0x95409882fd05f2)) (q (w 0x7ac237824102b2 0x4ac261805308a6 0xcec00181ad0a42 0x6140008439067e) (w 0xe20d843b019a 0x14c23884a703e9 0x6161e587f281e3 0x4ac00180b101e1))) (q (q (w 0xcf462a832e8007 0x133c0008053067e 0xbfc36d812b09a2 0x631481ad0006) (w 0x421c81370879 0x106c0d6800305fe 0x15e41c240018736 0x2c61ac845c8007)) (q (w 0x1172078c2651675 0x3c45aa412b81de 0x7c00d8498833f 0x7ae06a87d0835b) (w 0x7d61c8839509a9 0x90600a801f0e59 0xc540e4426f8e36 0x67e20d819e85a7)))) (q (q (q (w 0xc9435a80ef14b5 0xc7e31482fd0db6 0xcbe5238a5f0e05 0xcfe3db87a3063e) (w 0x2d8c37485290301 0xf042f68c3f04fa 0x1e8416d866d0cd2 0x88419143958f6e)) (q (w 0xb6c2adc32f064e 0x1f3a329c7bb0fca 0x194c0cf831f065e 0x106c21c802b149e) (w 0x19ac3f2432f90ce 0x54c19f46538f76 0x13142648c3f0e4e 0xab4154828f0056))) (q (q (w 0xcfe20d8439149e 0xe843938153065d 0xaac26284c9187e 0x219c015833f072a) (w 0x420d8439149e 0x12c22e428f851e 0xcfe2f6827c865f 0xa3e20d828f0871)) (q (w 0xe565fd82e10ef1 0x106c21c83c10e21 0x53c5c387648da7 0x3bc17086bb0ab6) (w 0xf8422e80eb015e 0x10e401580c90002 0xe54433841b0c52 0xa3c00088bd055a))))) (q (q (q (q (w 0x1b86369827b000a 0x1eda218c5770861 0x1b8600086e1055a 0x6ce00a801b0365) (w 0x14e42a485770fbd 0x2fec3ee83e107ca 0x17a413e816f0a52 0x164433487790bda)) (q (w 0x1e8c3dd865305b6 0xcec002828f0002 0x106c31486e10872 0x9f42948c1e8ca7) (w 0x99433582db16c6 0x10e421d80cf01e2 0x1fc09046e78836 0x1aec2ad814f0ece))) (q (q (w 0x2bc077815905c2 0x106c1f0845d01d6 0x43d080c90c52 0x194c37387c5072a) (w 0xac002828f0002 0x1b8420d843b0872 0x7ec19043958da6 0x6aa2adc27d183e)) (q (w 0xb5c38146538a8a 0x3543e746d38596 0x106c370843b072a 0x19a2370c2a9072b) (w 0xb8447446e7867e 0x14e42ba87b08deb 0xf841f2816f0a92 0x17b42f48bfb04fa)))) (q (q (q (w 0x16441e086690ef2 0x1e843d7866b05b6 0x1b8437a833b149e 0xa3c314841b0872) (w 0xa3e1ca82ab0002 0xa3c37089250f9d 0x7ec45c428f8836 0x9ac4588a17064e)) (q (w 0xc7c1218b3b0be2 0x43d18153019a 0x131426488670056 0x106c21c833d187e) (w 0x241a135c2ad00a6 0xc7e0a985070772 0xac26284c900a6 0x9ac433841b0872))) (q (q (w 0x235c587826e84d7 0x9be25784b702b2 0x1ee43d686a7056e 0x9ac14784c30002) (w 0x22f215bc521055a 0x1b8613d83958002 0x4ae426812b1659 0x1d940ae84150a2d)) (q (w 0xee41e085e104b2 0x1a9c02984c30256 0x18e4186828c8257 0x2d4a146c5e50392) (w 0xc5435046f5862a 0x1eb4066812a8dfb 0x4314841b0f72 0x10ec21c82ad0056)))))) (q (q (q (q (q (w 0x106c13582b70dc2 0x1172095c2a9051e 0x302a135c0eb17b6 0x1eea15bc639062a) (w 0xd641c446e18b1e 0x1c041fd845d0f92 0x90c283808501de 0x67c0a980cd0f42)) (q (w 0x4314833d0742 0x10ec21c833b000a 0x1314264841b0256 0x67c2c787c6833f) (w 0xc7a0cfc12b0dc2 0x13140cf85210056 0x10ec21c80050992 0x3ec24c419f8836))) (q (q (w 0x5844cd84af01ea 0x1a9c0ac8b0f0a26 0x35426187a10f8a 0x10ec064828f0002) (w 0x67e0cf841b0256 0x7aa121c6f50519 0x4ac20d843b033e 0x67e14588bc8257)) (q (w 0x4ac000886701aa 0x19ea146c49d0257 0xab43d6428f9466 0x21f4121431f8002) (w 0xe263c087b70d4e 0x56422e80eb055a 0x129c5fd83e1063e 0x4314841b0952)))) (q (q (q (w 0x4ac238848b0986 0x12661548005051a 0x1f12253c4a90255 0x1b8624c812b093a) (w 0x1f3c1edc6a707b5 0x4ac24584c3094e 0x1f6a24cc4990dc2 0x1b863d684a78556)) (q (w 0x12645ab828d0002 0x1bd63728180851b 0xa32380ca130ec9 0xc5c3d1471182b2) (w 0x1f9239bc0010f6e 0x1c4439b82ab03e2 0x4ac24584c30952 0x194c2fa41f1851a))) (q (q (w 0x17d42928180851b 0x1afc35787310dca 0xb4409782e3016e 0x222413f843d005a) (w 0x99400280d50952 0x12640f8828b01e2 0x11c400086290836 0xc240e440b78256)) (q (w 0xaac3f3412b861e 0x40f8c7b9025f 0x1ee2171c0b705a3 0x2dc184c001055a) (w 0xc3c5ab87d0861f 0x17d205bc0b705c6 0x2f9435f8525056a 0xad621e828104fe))))) (q (q (q (q (w 0x6be0d7809700c9 0x2c22171c1551265 0x272421d430f816e 0x87c14a44998836) (w 0x1bfc24c82fd0262 0xf042f68b2d0b42 0xb8435a866d0cd2 0x10e452380af01a6)) (q (w 0x115c02780530876 0x12a442a841b0c52 0x13bc27b8c24815f 0x56413783888933) (w 0xab43db86a709d2 0x418f885501d6 0x9be05b830f015e 0x10ec0ac80c902c1))) (q (q (w 0x1e843e2885501d6 0xc3c000841b04de 0x15ec5f9431f816e 0xe26042838b070e) (w 0x9bc3e288fd0f9d 0x2dc057831f0916 0xb439440af861e 0x10f421d8281056a)) (q (w 0xad606a80ae84df 0xc3e02982d90981 0x106c21e843b009e 0x90600d8240863f) (w 0xc7c22b44ef9336 0xad405b88550c52 0xc24057c0af0836 0xbf41238324856b)))) (q (q (q (w 0x2bc15a81ea8613 0xb4605782d083d7 0x3b413f82db04dd 0x13c40382d104ca) (w 0x215420d862908ae 0x2dc05782b50fa2 0x1fac3ab40af83d6 0x1a24182828c816f)) (q (w 0x1bda0f5c2970532 0x1440d8c1ab0362 0x21741498547044e 0xbfc268841b08ba) (w 0x9be3148001015e 0x45c38b8f0ec9 0xad65c78700851b 0xa3406488670916))) (q (q (w 0x22f417f826f01d6 0x130c26587ad02b2 0x6c2146c001015e 0x31ec1f18547044e) (w 0x13c00082ff0d26 0x2154314841b08ae 0xa3445e81b1815e 0xce405b428d8002)) (q (w 0xb460fd8326816f 0xa3218fc5b90d1d 0x2e3c3b3428d855a 0x5840648a31082a) (w 0x9bc3e280eb02b2 0xbfc0d884c30996 0x106c14687a1072a 0x2d940d8c0af0002)))))))) (q (q (q (q (q (q (q (w 0x80e101827c84df 0x3054146ca4d0641 0x176a1caca1119ca 0xe541a145258b72) (w 0xa0c2f68267005a 0x6c431482d91486 0x1c1c3898727086e 0x2bc26784d1077e)) (q (w 0x106c13789250656 0x1bcc395426f8362 0x2a4421e41a98352 0x115c02781b1061e) (w 0x9bc42a841b0c52 0xc3c548843a861f 0x18a422b804f0362 0x9be13788550836))) (q (q (w 0x1c8c2fa854506c5 0xa6414b86f70d12 0x7ae268845503d6 0xa041df802d184d) (w 0x117407680d5087a 0x18a426784d103d6 0x106c07882650002 0x6c4057828b000a)) (q (w 0xc1450f41eb84de 0x80435f86b50dfe 0x1304140864f005a 0x3b44028437077e) (w 0x18a40f5892910aa 0x1420d80f104ca 0x9bc0d880af0516 0x2be0d8841b124a)))) (q (q (q (w 0x1ecc0d8c2ad0f95 0x23020f5c0af0002 0x18a42fa82650002 0x7ac2c2841b0b0e) (w 0x99452e4001815e 0x7ae4b68554815f 0x1f1a100c3310085 0x61c4a0426f8b26)) (q (w 0xc160938b10830f 0x1d52187c5b1132d 0xf2c5d8432b81ea 0x14921b1c7f30cf6) (w 0x6942a54395949a 0x166462c44c18b6a 0x16160ae87668a8b 0x176a2fac0f50eb5))) (q (q (w 0x2f9a327c5e107be 0x6a329c5c10c72 0x12dc0d6468986d2 0xc0414646af895e) (w 0x14961238524851b 0xdda0f0c0fb03c1 0x1ad61c5838f07ce 0x1a92379c5af0aad)) (q (w 0x234a37bc1490476 0x180c29d4701805a 0x3ec19547118bee 0x3ec07a874e8657) (w 0x1cc60cc82988e27 0x124e25284931161 0x1bca0d3c1a71839 0x10142ef44a586b2))))) (q (q (q (q (w 0x1ca4016843c8de7 0x15ec243443d8502 0x97412d81c8890f 0x9760eb818084b7) (w 0x224a1cfc2f9073d 0x173c43947298b4e 0x1a741fa89f88e6f 0x23243ae469d8caa)) (q (w 0x1ca42f247398506 0x17964fc831505da 0x14ea394c20f0325 0x1bae30b85350dd6) (w 0x1cee1a781910a75 0x2c8a3a1c05f0ab1 0x329c29d474d8ae6 0x1e6e45b87798676))) (q (q (w 0x20f23dac5730f61 0x15cc3dc47cd97ee 0x1fae2b987808fc7 0x1552402c56d1051) (w 0x15c43d045c38b86 0x15cc3d048158f8e 0xd3c0c584309047 0x21062b987b28863)) (q (w 0x1562426c5670001 0x17a44bf485583d6 0x222429388b690cf 0x159c41a45278002) (w 0x72404e85c2913f 0xd1c48645c38c72 0x23f62b28a689193 0x1a2480c0c9170d)))) (q (q (q (w 0x664252490782aa 0xb4e18682d2894b 0x1fca486c5cb129d 0x2952492c67b136a) (w 0x3ac5c144998932 0x243634e890c924f 0x19ea494c2bd05dd 0x16cc64e4185830a)) (q (w 0x3f4111839c9267 0x5c413e42238626 0x3142428432873b 0x31613a8919058e) (w 0x4ac14185a7195d 0x13ac5fe42758c2e 0xcae07e832a858f 0x9b21dfc3bf14f5))) (q (q (w 0x1894443426d8c6e 0x1b6e31b86da890b 0x28e21cdc5730735 0x187c39d49198c62) (w 0x25062b58c528e77 0x2b5a397c63d0e5d 0x14c361495f8c7e 0x194631a86508d87)) (q (w 0x1302182c0170609 0xc5c24c44c18c6a 0x258e3188c7a8933 0x2ba2c6c6370b19) (w 0x16042a240af8c56 0x259e2c08caa8a8b 0x24ca2ffc62d0bfd 0x189442e49338b06)))))) (q (q (q (q (q (w 0xcb619686bc92fb 0x14ba135c11b04d5 0x18dc0af452f94ae 0x179627485e482bf) (w 0x13ba35ec159161d 0x12bc1b144ef961e 0x56427743638cae 0x262e1e6867a89df)) (q (w 0x264e300860d0549 0xe342ab83ed0b99 0xdbc0da8065035e 0xfb6038838c835f) (w 0x265e20784090029 0x26d627b85c11389 0x16fa4e3c569038d 0x8b435045bf8ea2))) (q (q (w 0x1d462b987ac845b 0x242c4b184a50d25 0xb643cd44a58996 0x1e6e000855f01aa) (w 0x147c30b82a91046 0x43a685670f6a 0xee426283989393 0x141c4a2802b07ba)) (q (w 0x12740a984390876 0x21043a685210836 0x15cc3d143998002 0x1d4435385e49083) (w 0x1fac3f186390732 0x1d3430b85670f6a 0xe6600089c9055e 0x179625784dd0a25)))) (q (q (q (w 0x5642f2857309dd 0x122c339891a89df 0x102457c491b8c2e 0x90426e82b493ab) (w 0x13bc48d857313aa 0xbfc252875102b2 0x23244e488410732 0x159c30b87b50a3e)) (q (w 0x42af841b0e9a 0xe6617f84a4856b 0x13be28f86170f35 0x211248dc36f0669) (w 0x20aa4e4c83d0ac6 0xe643e2489b9136 0xaac15a43998f76 0xbb450c81c893cb))) (q (q (w 0x158c3cb4a058c36 0x15b444f4a078f2a 0x18242fd867e913f 0xe2c07680b09427) (w 0x149c078833b087a 0x157c314841b116e 0x2144eb82650002 0x27944ed8053056a)) (q (w 0xcec5ed40b18002 0x42af88b715d2 0xad415680b0887b 0x149e2b687948163) (w 0x2c400080d513ad 0xa92058c2b5055a 0x159c3e44a178256 0x28762b3882a9433))))) (q (q (q (q (w 0x1d6c13c894b003d 0x10c44648a23090e 0x1f4432a86390b86 0x185c20d87850732) (w 0xad428f818713ca 0x1e6c000855f0162 0x9e605886170a3e 0x9e450c89651439)) (q (w 0x13bc05842798002 0x7c0ac83048733 0xd9c07584150eb6 0xe2421e838f06de) (w 0x22dc19d8535010a 0x10c428f80010abe 0x58407d85f4860b 0x232418280c902b2))) (q (q (w 0x147c0c383990862 0x185c15a80010abe 0x2142058c2790162 0x40588a1916ae) (w 0xab415a40b193ca 0x5dc39c40b18162 0xa0c0bf878c84f3 0x11cc22b43059422)) (q (w 0xe26391872716f2 0x23dc375803d1639 0xe6628f85750696 0x90221ec40d0a21) (w 0x283a243c4b10972 0xf4224406d80da 0x19543f7886489df 0xdbc03645c38c32)))) (q (q (q (w 0x9543df406d8376 0x21641f18c5a8beb 0x116c22c888d0842 0x18a42658a791836) (w 0x16442e787fa87c7 0x1ce62b8875c8b9f 0x5223c6c301063d 0x2b423cdc4e7012a)) (q (w 0x23da3f7c4af096e 0x14f23fdc51f0aea 0x223630c85a506a2 0x254a4a5c25119c9) (w 0x1c0a4b2c51f0316 0xc9a4f2c2cd05ba 0x11ea4a5c3231296 0x9fa23dc4cf0842))) (q (q (w 0x10541c74a0f84ce 0xb441414a118696 0xedc45842d185ae 0x132c42c84a4943b) (w 0xa640288458894b 0xcca22cc63701de 0xd441da801b003e 0x5c40af4a1f86aa)) (q (w 0x10a450f4a3182ee 0x141328a30949f 0x8a44ba4a318516 0xd9c20583f892eb) (w 0x12e40d643f9812a 0xd40524a518962 0x91c4a1403b8076 0x2d2448980ef04aa))))))) (q (q (q (q (q (q (w 0x74c2a94a5b9232 0x7140d541d38aba 0xb64098827d1456 0x99402986b30de2) (w 0x3192098c91305fe 0x53445141c58846 0x228e12a8bc08847 0x1c32515c4a11161)) (q (w 0x19ec28c859107f6 0x29a62f6878c94bb 0x1eb453dc27f0906 0x1d6416c80450556) (w 0x18a4029882d1066 0x5dc1cc873e950f 0x1b43b24a918e5a 0xbdc190825504b2))) (q (q (w 0x2a4408081bb054a 0x1904141827f04c6 0x38c54382ab05b2 0x21a080c0c901ba) (w 0x9540b4832101fa 0xb64309872d066e 0x95412c8764810f 0x5340ae87bf150f)) (q (w 0x2a7606586ba9523 0x2a8601a8a910241 0x2a8404381591195 0x2c7432080fd0556) (w 0x21e0808b810856 0x1efc0a78b870ee5 0xaac3d68aa184aa 0x21e080808701fa)))) (q (q (q (w 0x53c4d587190ab9 0x275404b87670b9a 0x1c4032815900da 0x38c3ad81bb06de) (w 0x25e25a864101ba 0x10ac3ad803510f5 0x232a080cb1d1702 0xbdc12a8325029a)) (q (w 0x4040dd82a5117a 0xa2c04b8b810c26 0x3f404387c50c82 0x4065b98754812f) (w 0x4040d7c579035d 0x32406e80e3023e 0x5640b04719855e 0x1c6604b82af0e32))) (q (q (w 0x1d6c08f81af055d 0x25c38c80dd01c6 0xd45d0875a823f 0x2c7421581590242) (w 0x25c38c811f1702 0x38c07d8100806b 0x1d3a08fc0c901ba 0xaba0d7c7551472)) (q (w 0x6bc00a83eb03a6 0x130c1ac8511078e 0x564314845b08ba 0x181458e80eb096a) (w 0x10a4215860f0832 0x6a0d7c11f1702 0x14420e9c3c707d6 0x74c22d84c302b2))))) (q (q (q (q (w 0x6bc030805f0aba 0x181420c860f0852 0x18a408f8b81163a 0xd407584b5012e) (w 0x3ec623875a823f 0xd408f84b501ea 0x1fdc0688a5a806b 0x47e48c80ed05b2)) (q (w 0x1f6c41980530a82 0xd604b80350f8a 0x5dc04bc97713cd 0x1d8c06489e8835f) (w 0xa0a1e3c61904f2 0x1c660bb876312e6 0x1fdc13e80290261 0x1b6c07782d904ca))) (q (q (w 0x1aea098c2ff1232 0x2472465c0cb01a2 0xcba2bfc9e70afe 0xa940cc81cb008e) (w 0x9fc24182630be6 0x66413b82a4808f 0x1d403581cb0e8a 0x11c064812100ce)) (q (w 0x15cc193814f0ede 0x95419082f70602 0x14c16c82ab0f52 0x1f0407e86411026) (w 0x2c401a88190c5e 0x11c09887d6808f 0xd440c87c10a82 0xd440681590162)))) (q (q (q (w 0x37422540478162 0xcbe0688be48263 0x18be14182690681 0x18642588429088d) (w 0x25de1328be892e7 0x116c13f8419147d 0x2bdc29e486190c2 0xed4214861493d3)) (q (w 0x112251cc16b02da 0x186443287f3079e 0xcec3b04a5b8caa 0x2aae3058446954f) (w 0x2ab625884b91849 0x296a558c5af16fd 0x157252dc4b501ca 0x6e62e281b906e6))) (q (q (w 0x235a1a0c0cb0681 0x12d430c8655030a 0x17161da833686e7 0x170c49481e51219) (w 0x2ace25a861910f2 0x1aea329c4e50ca5 0x9a40158ab503be 0x1d8c14185f304ce)) (q (w 0x15c40bb8a5713ce 0x54c16c87bf0c52 0x2ade4f28c2894af 0x2adc17e823f0649) (w 0x282c39388fe959f 0x2b5e4f2832691ff 0x112c090842b164d 0xb242c8809695b3)))))) (q (q (q (q (q (w 0x5dc30c867f10ca 0x311c56c40978caa 0x3ec07a833295b3 0x2bd66238ad90892) (w 0x23fc3c1c6290f05 0x2b5a47fc5051836 0x8540174ad7956a 0xc441c340a98152)) (q (w 0xc4651480810832 0x195443287f3079e 0x18a430c87b9150e 0x2bde28283fb064e) (w 0x18f4393839f0f45 0x13143f9869f076e 0x94432a84c30992 0x1e943d987b915ee))) (q (q (w 0xbdc193861904aa 0x2bde0a982c90646 0x295445882f90f45 0x1ecc3dc82510802) (w 0x95457cc2210f4a 0x141c26184c9098a 0xb2419383230a06 0x2bde57b848b02a6)) (q (w 0x252c2e987d30e4d 0x141460d8783064e 0x132c3148a770d96 0x252e1648af702a6) (w 0xc94191824713c9 0x10043d18727073e 0x140c2838a55098a 0xf640fc815309ee)))) (q (q (q (w 0xf4424584870b56 0x186432a88930cfe 0x242a57bc7b30f4a 0x22c41c48421009e) (w 0x7240fc83e319ca 0x1ec43d18947036e 0x25fc44b82f70b5e 0x191432c86910d1a)) (q (w 0x19fc50985250c1a 0x306c24585cf0f06 0x1e9431485030a0a 0x54c53c87b30f02) (w 0x114c57b87b912c2 0x2792027c74d0c32 0x201c11484910e4e 0x19fc2c886550bb6))) (q (q (w 0x306c24583fd08be 0xe6c30c85030a0a 0xe2612a8325064e 0x1004114872715ad) (w 0x195438685db100e 0x186422f867f0b22 0x1eea1f1c2550736 0x1ef452a8727073e)) (q (w 0x224c36f44218fa2 0xe7c11485db0b22 0x186450a87271162 0x1004451842104aa) (w 0xe6c26184c9098a 0x173e11485da8843 0x1082348c7491162 0x122c28382b305ba))))) (q (q (q (q (w 0xe2426484c507c6 0x95419383250566 0xe260a9804f0e9a 0x29dc36588ff009d) (w 0xe242658a790c52 0x97a027c94b02a6 0x55c01742098412 0xe260408386805f)) (q (w 0x2a221f1c0490d85 0x106459244218c8a 0x1b7e555867e8d97 0xd2c30c85030916) (w 0x95c2f048078996 0x186436f4257880a 0x23fe0dc801a8dbf 0x1bf24a3c1a10bfd))) (q (q (w 0x9022e3c2ed0b8e 0x25cc396838706d2 0x1b6462380810622 0x141424583fb0696) (w 0x2192188c6290a06 0x1ec424585671466 0x2be431c85af0a0e 0x1324262869f0d42)) (q (w 0xc8c17b83110986 0x1ee432a8327150e 0x2a1a37ec2c9009e 0x132c50183270622) (w 0x13c50186fd0592 0x8b2188c1530592 0xfec017825f045e 0x54c27b80950a0e)))) (q (q (q (w 0x169424584870eca 0x224c33f8bcf0b4e 0xbe30c87b90caa 0x122c2ed8bd10a05) (w 0x1954449867f0b22 0x97e30c8532845b 0x132426284010d21 0x97c24585030a0e)) (q (w 0x228c16e87d11156 0xe6c29080b10cbe 0x95417b822d0566 0xc9450180530c32) (w 0x13c017815304aa 0x288c243402f8622 0x19543da867f0a3e 0x157c2b987e30ace))) (q (q (w 0xc440278619005e 0xbc0a98806805f 0x113a017c04f0622 0x16bc4a7860501ca) (w 0x1f141e785910bb6 0x186404b87f310ca 0x13e12a88290caa 0x18f431c8ab117d9)) (q (w 0xbdc0278aad0d3a 0x1eb441482550642 0x13e164802f0ea2 0xc8413e82fd1461) (w 0x1fdc15880cb01a2 0x20b43e282ef04ca 0x12643ed8baf0592 0x16942e187ad04aa))))))))) (q (q (q (q (q (q (q (q (w 0xbc419804f10ca 0x2a41c98ba4809f 0x95416481e50412 0x25427b85c70f5a) (w 0x12e4556814f0ee6 0x9544f6814d009e 0xbc3d687931066 0x25fc2108b30809f)) (q (w 0x3440d186be812f 0x5c453a81c70196 0x177c1de83a10e92 0x5c62d88b310fa6) (w 0x1f141e386050afd 0x1f6c17b80fd0552 0x9544148b490642 0x13440b8422d8f5a))) (q (q (w 0x20aa04bc65f012e 0x2d243ed8097010e 0x20b43f886190f8a 0x14843d682550d0e) (w 0x1d44164804f045a 0x1d441168baf005e 0x21e017804f0592 0x7941f482090151)) (q (w 0xbdc07e82a90292 0x2545a483210fb6 0xc9c0a6814f0ee6 0x2a63d682550592) (w 0x2ab2104c0351055 0x13c04384b90152 0xbdc5bf404f805e 0x176c19085af010f)))) (q (q (q (w 0x1d443d6825505b2 0x19fc55688930b22 0x13c30c88330caa 0x286c3b940a9805e) (w 0xa22158c14d029e 0xbdc34e860701ca 0x1c341fd82b1064a 0x834109821904aa)) (q (w 0x16443a887ad0b56 0x19fc556889307a2 0x1f1402786190caa 0x21c1904213805e) (w 0x1ba40128182810f 0x6844a086ff038e 0x13dc47d41838b6a 0xb340c1882b0c72))) (q (q (w 0x1be43ed808705ba 0x1e4c41685db0b5e 0x84c29085a704aa 0x16443a887ad0152) (w 0x195433f8aad1126 0xbc02786191066 0xac4fb8208810f 0xa0c2cb826704d2)) (q (w 0x1fc40d789e70ec6 0x5dc48e827b105a 0x18041b3855c8153 0xbc01a41838c12) (w 0x20aa0d7c0870d0e 0x30943ac81b91662 0x195c06f80e7140a 0x16442d385a50c02))))) (q (q (q (q (w 0x117c33f8a1304be 0x2a2073c7930c32 0x954043868705b2 0x2a601787510f5a) (w 0x305407283b911dd 0x186433f8645112e 0xb34292870d14fe 0x117c116859105ba)) (q (w 0x21c027882d0fe2 0x2a43e287510f5a 0xac2109c02f1052 0x1c34106821907f6) (w 0x60a106c5910b56 0x5bc2d781c70332 0x183432282890d1e 0x20ac072820d0cfa))) (q (q (w 0x186417f89fd064a 0x29fc41487ad04aa 0x1f1410984b9155a 0x1d4431488290152) (w 0x2a60178087009e 0x1a1c2c88b310411 0x9ec3d68255010e 0x5c44154183805e)) (q (w 0x117c55683d9035e 0x1fc432f827b0306 0x21c0278751105a 0x148401787ad04aa) (w 0xd9c1c441838152 0xc940a787730696 0x1c34598882b07f6 0x29fc2c882ff04aa)))) (q (q (q (w 0x26c07a8148835f 0x130c1d5877313de 0x6e40a6814f00ce 0x20ac19281cd112e) (w 0x26e17f87930c46 0x1f6c09580f703a1 0x6440e4808b0136 0x19644f4816f031a)) (q (w 0x1804304860d0c8a 0x12e455681af0cfa 0x18640c187c501ce 0x21c02787510f26) (w 0x2a401787ad04aa 0x13e0ab8af4805f 0xb643c087f70192 0x278c480827e810f))) (q (q (w 0xff44588c4704ce 0x306c28185050922 0xb640a987b30f4a 0x23c4048ad88137) (w 0x130c0ab80fd0292 0xbdc04387a30136 0x1efc191824704a2 0x54c3c087a105b2)) (q (w 0x195430c8bcf0eca 0xc8c128839e810f 0x1e04027409b864e 0x39430c8bcf0eca) (w 0x1ee432a874d010e 0x21e34386aa809f 0x13e27c802f009e 0xc943d182fd13c9)))))) (q (q (q (q (q (w 0x48411e80fd064e 0x20404a8b150156 0x10043b2872702ae 0x13141fd874d179e) (w 0x121c281850707b2 0x1864027848b0cde 0x1ecc3d284f9005e 0x1b2c56c404f82a6)) (q (w 0x18bc3b140a98896 0x21ca073c17713ce 0x141207bc5b306b6 0x25d4458412b8f06) (w 0xb3419286550d06 0xff435582c905ba 0x124450182550736 0x306c28185050916))) (q (q (w 0x13e4017861902a6 0x60e029804f0ae2 0x19540a985710169 0x1c09280d8816b) (w 0x72c0bc80690112 0xb344f28225038e 0x1b1c36a86cd05ba 0x280c19287270dc6)) (q (w 0x954202840113fe 0x1aac1cd80b509f6 0x1864058815314ae 0x13c2b884f9005e) (w 0x60c26284c900a6 0x2d6265812a800f 0xaa4393839f0fb9 0x1fd441b849101b3)))) (q (q (q (w 0x140c26280d8824b 0x54c3fa8837024a 0xb2416e88a507fa 0x228c50183250f8e) (w 0x1aac32a861902a6 0x1c12a84f9005e 0x20ba003c74d009e 0x1c200870d078a)) (q (w 0x1baa003c04f0e9a 0x13e1a58baf188e 0x36628f85350ce6 0x4966238501088d) (w 0x362095c689070d 0x157c30c87b50696 0x1044205824081b3 0x3662b380d882f3))) (q (q (w 0x60e26284910a05 0x820d7c7490b9d 0xe1c0408071080a 0x2cfc20c845706b2) (w 0x141424583fb188e 0x1b641a586290a06 0xb4411f87a68373 0x69411541d18f7e)) (q (w 0x27941cf8933048e 0x26c04682dd059a 0x88c3d887a30b1a 0x5e4367838f0aea) (w 0x1c9c384808102ae 0x23602987b30eca 0xc9416e81af13c9 0xe6c12a8a030e4e))))) (q (q (q (q (w 0x195466d8bcf011a 0x6e426184c90d56 0x197c0c1834b12e6 0x148427c802f0c32) (w 0x192046c053000e 0x66414d40658376 0x3640a9808c834b 0x1e27c802f000e)) (q (w 0x5ea046c3fb0bb1 0x2a8c38140d9826a 0x7ec17c86bb183e 0xc8c1df80290442) (w 0x9943fb827d064e 0x70c132845905b2 0x7142818053000e 0xab43c241358c52))) (q (q (w 0x2792054c6190152 0x5ee393809b0612 0xff405480e50f96 0xab43b340a980a6) (w 0x60c0548157080a 0x306c28280070c52 0x2a609a85030916 0x48415581570ed1)) (q (w 0x4d6042886101d6 0x9fc13388c11161 0x88412881350192 0x18a416c87bf0646) (w 0x101445e80530386 0x122c054818307fa 0x186428285031836 0x2a60a980070386)))) (q (q (q (w 0x4d616c80d10fed 0x2141a5857b071d 0x6e60768914835f 0x2f0a104c9e50135) (w 0x183c464420d8816 0xbe40fd87048427 0xc8c13e83a105fa 0x9943df82d90942)) (q (w 0x13142648053146a 0x2a8a115c5070152 0x22c441b80af1002 0xbf417c81fb0802) (w 0x1fdc191827d0192 0x99402987bf05b2 0x1c9c369809a815f 0xfec0d780ae845b))) (q (q (w 0x132400386190456 0x2be0a980a9098a 0x6c4115ccdb02f5 0x13142648053000e) (w 0x2be0a980af0152 0x2bd4044848b0279 0x9fc13e80c90052 0x55c36682670572)) (q (w 0x9443b483a11162 0x1f843c38bcf19b6 0xb6419182210556 0x195402986190f7e) (w 0x2a405784c50992 0x70c0a988bd000e 0x2bc09780af000e 0x22600380a90996))))))) (q (q (q (q (q (q (w 0xa2c00281830455 0x2be2bd88f68153 0xe2a09ec5670111 0x21436c834b1236) (w 0xedc11641b192ca 0x14140e084c9098a 0xfec1c5897307ce 0x2140d7834b0612)) (q (w 0x1f7c3e4883f113e 0x14044855f000e 0xccc2158130845b 0x311c1c6838f06de) (w 0x6bc2af8527010a 0x141428183fb0916 0x4c604480070c32 0x276c2b688370151))) (q (q (w 0x59c0d840a98112 0x132405481b18ff6 0x2242af80070262 0x2f62044c13d045a) (w 0xab400340a984ca 0x84c51440898112 0xe2c1f383770036 0x186404281af12e6)) (q (w 0x54c04441318696 0x4f600a83368113 0x1e04482ab000d 0x23f41e082d901cd) (w 0x84e07284508113 0x21e452e82c911d9 0x1ee2116c2550caa 0xcb212fc7af11ba)))) (q (q (q (w 0x18145594269997e 0xa6e35389e114b6 0xb641828a6904fd 0x56457a80c9114e) (w 0xa6c3dc825f06be 0x18a430c80b10f5e 0x12d43d987810f4a 0x236212fc0070f5a)) (q (w 0x1a9c15287b905ee 0x18403187a30986 0xe1c3fb85110a32 0x1c6c03882d91522) (w 0x181430983370192 0x2eb436c89730f42 0x97c1a58baf1506 0x1eb425a8781188e))) (q (q (w 0x56c4ea425f800e 0x5dc0448be28563 0x1aec0a78ab68113 0x9b40e380250d86) (w 0x1f6c0d089410982 0x95404487c50552 0x2c4414851b197a 0x97c41687f10ace)) (q (w 0x219c5804089800e 0x18a40b885df09a2 0x17c40de41718b62 0x9fc19084830573) (w 0x114182c25505b2 0x2eb43ac87c50192 0x1fc43148c47175e 0xc4636c8007105a))))) (q (q (q (q (w 0x53427b8223055d 0x27a21adc7c50f7e 0x684309860f11f2 0x1aac1ad8a7f131e) (w 0x19cc33b866f04aa 0x2241a58311155a 0xbc12f85670c32 0x1c6c1f64089800e)) (q (w 0x23743ad83590623 0x84c45580dd06c6 0x12d430c80b1188e 0x186413c822d08a2) (w 0x8b625a84510192 0xa6c3e380971079 0x95411688370426 0x15f425a85670c32))) (q (q (w 0x25e12f808900a6 0xe2c204871b06ed 0xcec0338973071e 0x84e0bb8be3039a) (w 0x1f4c2cb859504d1 0x25e459888dd131a 0xe6c12a86290fa2 0x9a63cf8af4845b)) (q (w 0xbec4c687d30659 0x53413485b111ba 0x1a0c16483270642 0x29bc2c885970b2a) (w 0x21d458e860b0676 0x1a9c25a861901ca 0xe6c109822d04aa 0x1a9c2b3862908a6)))) (q (q (q (w 0x84e12f82550112 0x5c641b825502e1 0xd141f683691525 0x277c58e84290e36) (w 0x5c43e380e510ea 0x84c3ca883d188e 0x197c02980970d4e 0x22425a825f0ace)) (q (w 0x1641c240978afa 0x23b452e4059871e 0x186436f82c904aa 0x2a0c305834b0ace) (w 0x97c0448097096a 0x9fc15c87a682e3 0x1d3c16c80450642 0x84e53a8053188e))) (q (q (w 0x14f4341820f1961 0xe6c1098b310b22 0xd2c2b3861904f6 0x1a0a107c2550192) (w 0x6c2d2888d0e52 0x1c438d838706d2 0x18646238baf0eb6 0x183c305834b12e6)) (q (w 0x84e25a8a830856 0x182c5d68629041e 0x12d4541842b0c1e 0x43608682a4841f) (w 0x25c0b886a7041d 0x702044c25f0112 0xd1438d83ed06d2 0x2e0458e876d0852)))))) (q (q (q (q (q (w 0x3943e440978f2e 0x20d404b80c9137e 0x22441587b10afa 0x9d41524097800e) (w 0x1fdc03080630fbe 0x1c438d82d9070e 0x1e5c6238213066e 0x184c302834b12e6)) (q (w 0x324541842b0c1e 0x20ac04b84b5175a 0x6a2044c089000e 0x25e2ec8c0d0b2a) (w 0xe7c04d8927052d 0x4d43fb80cb0d76 0x26bc13281cf05b2 0xab43e24171905a))) (q (q (w 0x224029808502e2 0x1c44d88290b1a 0x11544be41718c52 0x2240b884a68353) (w 0x6e457f4171800e 0xbe41cf86ff0d76 0x237422a88d88383 0x18644d78268841f)) (q (w 0xbfc1078918845b 0x83e25a8159045a 0x6a646e81a911b1 0xbfc116c2ad0fa1) (w 0xab44bc81a884bf 0xa6c107825f045a 0x15220d4c1710112 0x1a3c34985e908aa)))) (q (q (q (w 0x20f42d882ff12fa 0x5c431481a90536 0x22414d812e8353 0x2cc2107c1a902e2) (w 0x259c2978c2103f6 0x3dc4c687d306be 0x18a43f085b111ba 0xbec18082ab0a36)) (q (w 0x27c04b425f8386 0x26343e9835f0986 0x237446c80f702b2 0xaac31487e10b62) (w 0x25e25a81c304be 0x25e04b82ab0fb9 0x83a04fc2511661 0x14c04481a9012e))) (q (q (w 0x4c204bc89f02e2 0x22422981718af6 0x80c5984097812e 0xdca0d4c25105ae) (w 0x20ac42282038d4e 0x1f7a107c097000e 0x1fe4044811f0556 0x1f2208fc097041e)) (q (w 0x25c044811f055a 0x226229808902e2 0x25e303861115c5 0x1c41481770151) (w 0xc9c0a68af48153 0x47e30c82c90cee 0x184c19d85310511 0x1a0c43a84490b22))))) (q (q (q (q (w 0x1dca0b8c0e50c32 0x1a944e282f716ea 0x2ab42e0836709ee 0x18e43c9811f02e2) (w 0x1f1407282550112 0xbc41986550152 0x2a600387ad1052 0xc4c07e82d90afd)) (q (w 0xc1c3ed82551052 0x20cc04486390152 0xba054c0070f5a 0x2ab2043c0a9010e) (w 0x53c57a8773041a 0x2a63c98619029a 0x1aec0ec80ef0e61 0x2a43df809b047a))) (q (q (w 0x20b43f88579010a 0x4d404489af010e 0x9f40b787f70196 0x1f1416c862904ca) (w 0x1c04384a7000e 0x26c15680868137 0xc82043c007100a 0x80c01a409b8602)) (q (w 0x1e0438089000e 0x28e201ac36f0621 0xd44ef8ae306ce 0x10a4307860b0c0a) (w 0xa2201acc4710ea 0xbb2054c68313ea 0x144208fc76d11fe 0x9541fa8327029a)))) (q (q (q (w 0x5a43c08a390aba 0xe0c05482c9023e 0x10a41a2803506f6 0x181430586130c1e) (w 0x39443a82a9163a 0x1c25a80890c32 0x6ec0864035810e 0x2a623d88b0810f)) (q (w 0x1e00382ad0069 0xd60c883550a79 0xbe0278673005d 0x18641a585350732) (w 0x2242ba81b10a3e 0x84c017404f800e 0x147c30c834b0a6a 0x1c04485750362))) (q (q (w 0x1e8a003c04f04f6 0x9f2017c7b905fe 0x1bc40bf86fb0596 0x3bc0e781ab1286) (w 0x99448886db052e 0x15441f885ca809f 0x182c4c9846d046a 0x22631e869f0d42)) (q (w 0x118a086c1051109 0x15e42ac411f89c2 0x15ac2a4413586d6 0x6ae24d866882e3) (w 0x1f2a106c39b1181 0x17f4231420f960e 0x97e47a843a8427 0x71a0eac25503a9)))))))) (q (q (q (q (q (q (w 0xdac3e44269804a 0x9e60cd8cc684eb 0x10f214dc591160d 0x15bc2ed42b989ce) (w 0x1a9c57642ed8b26 0xcb64f6867e8623 0x96419687bf0db9 0x195c05880070ede)) (q (w 0x6441d8432d895e 0xdfc050871102ce 0xd6e5d4846506f2 0xd6c1afc8f30ee1) (w 0x56c0a6832d030a 0x4fc09382c90a1e 0x85c289812905de 0x195c257867f0cf6))) (q (q (w 0x4a4468835e8253 0xcb432b867f0592 0x12bc289815b029a 0x1f0c16c88f28253) (w 0x122409f84670ee2 0x4a42fb85fd0c36 0x53432b815b065a 0x321a094c4af0a26)) (q (w 0x53c459413f81aa 0xcb62fe86ec85df 0xd6e0b5816d0c29 0x1f0a1afc0630549) (w 0x1d121b1c7c10162 0x118a1b9c0070162 0x127c347438386ca 0xe4e31288268713)))) (q (q (q (w 0x2c321c1c4df0705 0x2c4568439989be 0x183c2ae43a19572 0xf1e31f8463077f) (w 0x4a2210c63b17cd 0x17dc109443d89b2 0x11661f38c928427 0x19d208fc63b023d)) (q (w 0x11ee4c3896b08fa 0x126652f8a470dfd 0x129e31d84e10d6d 0x117c34186550d55) (w 0x1306040876688bf 0x131650f84b3088d 0x119a1cec2e50739 0x18043058645115a))) (q (q (w 0xafe15f82f289a3 0x140619a833708c5 0xc9c47582530041 0x146607f82c902a6) (w 0x5340ab89710041 0x1cb43a982c90a32 0x1f6405887d68a33 0x1c143a585a28a63)) (q (w 0x192c32485448a67 0x17b414d85388aff 0xb6c141827f02de 0x2c4003880c8537) (w 0x183c65782828b47 0x16445d68b3f0192 0x187433486670916 0x5b42ac45a78696))))) (q (q (q (q (w 0x18fc1b585ab82d2 0x13ac0d645c38f22 0x1c1b145c789e2 0x7fc0e343638f86) (w 0x26c22e7c17311fa 0xc82303c16d02d2 0x18641ad460985b6 0xcac2e84623884e)) (q (w 0xcae17b82ff0eaa 0x134a2e8c00b0e9d 0x138421044d390ee 0xbfc53887548843) (w 0xbfc4be462f85ee 0x5ac00e862e8cdf 0x18be0b480190026 0x145c28983c90769))) (q (q (w 0x10f6353815d087a 0x1cfc396825505d9 0x4c00e85750af2 0x2edc3c046778032) (w 0x176419d825507f6 0x1cfc2c986610bb6 0x43a282e10ff6 0x4c00e86770b86)) (q (w 0x149a33bc1670032 0x4c00e87450ff6 0x149e33b81670032 0x4c0b5801d0655) (w 0x1d6a195c1690032 0x764156823d0c12 0x4c00e87eb010a 0x157c0b481670032)))) (q (q (q (w 0x2402344c7970cee 0xb6c132827f01d6 0x9843aa875b08ba 0x76415582ad06b2) (w 0x1fac31c80850ab2 0x106c344832b0e9e 0x157c2e186290a4e 0x5a40b381e70cee)) (q (w 0x4c00e81ed02da 0x22a2130c7970032 0x18bc3a7832b91c2 0x6400e80130ea6) (w 0x4c19587528a4f 0xdcc195c019003a 0x170e00c8013003a 0x3ac082885d0ea9))) (q (q (w 0x173431283f508ca 0xdac29385c30f3e 0x1e741b987530c7e 0x740f685af04c2) (w 0x7b63cb80190026 0x28ea130c36b0c0d 0x1e742ba873f05c2 0x4c00e801906e6)) (q (w 0x170e4cf873e8a4f 0x43a282e10ff6 0x1e74323879702ce 0x4c00e801906e6) (w 0x8f4635875a8c0f 0x59c04281d9055a 0x641b9879d02d2 0x21ea317c013003a)))))) (q (q (q (q (w 0x22dc3c980eb0192 0xcec1be891f15d2 0x1e543fd87110f1e 0x181c317872d0ae2) (w 0x5a40b385270aaa 0x64130879102da 0xd643cb8013003a 0x149e2af860686fb)) (q (w 0x19043aa837d0aad 0x4c00e85270aaa 0x1e440b681690032 0x19b21bec79704c2) (w 0xf54293c4490916 0xb845a585930f0a 0x439f872d0e8a 0x157c2ba857906f6))) (q (q (w 0x1d3c31c85550aba 0x1e441b9879d06fa 0x5a43cb81ed04c2 0x64009801d02da) (w 0x17b42d385c283db 0x324072875b04fe 0x98600c8013003a 0x79c31082f30511)) (q (w 0xdcc0f9816702d6 0xdee009801d0032 0x164c58f8cad0cd9 0xdec3ad8b670e7e) (w 0x43a282e104c2 0xdcc3ce81670abe 0x98600c8013003a 0x17b41bd89e70eb5)))) (q (q (q (w 0x214245872d0cd2 0xb8422986b50892 0x5b40b388f70e7e 0xdcc3ce81ed0a82) (w 0xdee009801d0032 0x1d52010c14f0041 0x5dc13287810556 0xdf600c8013003a)) (q (w 0xdec19d859314dd 0x59c47b873f140e 0x1e740f6854102da 0x64009801d06e6) (w 0x27343ad437b84c2 0x42b58781055a 0x7b41bd878f0836 0x4c00e83730f3a))) (w 0x37b8032 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,6980034645),(1,1040445876421034153),(2,1491011),(3,16980287575),(4,16912310364),(5,17114521813),(6,1805979735667294212),(8,127008694263955),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,657604719426961441),(17,572008284127944752),(19,10773389486384832880644),(23,1144014372185038888),(26,73753182891143744342892677),(29,7674732831760427630725),(35,9372085527155850346583),(39,160630891526682974647006646298823799193640),(41,67),(44,127557309071495),(50,69822771817639228533178503),(54,1040432129304043655),(67,9076838520244908998791),(68,77380661294731186580938902),(70,114906347962472),(75,70126220825223339737153670),(77,69823015288879),(78,1040433780048076967),(79,69826236964909),(80,1108007568822427798),(81,52292129844532700460974216),(84,172881056532977998254357296043803621556250),(87,1031448573777354916),(88,16979255381),(90,572010484829118496),(91,59848580340443732211957862),(93,7342691439533838475398),(98,41543324348218522390642658449754120375),(108,51130982113313),(115,257522056647699677509469937670),(120,391858251249393671),(121,84024698282161779601981458),(123,4353900032388328251471),(128,6715272442052010745876),(134,127008023134391),(143,1148541614467727558),(145,14430101639),(146,604184865318402917431044898984),(148,1153060607929073883),(149,8043717277023198052487),(151,139649319157814),(152,76473118415829319271751849),(154,9076838540038265708710),(155,6241632277),(156,125908847091925),(157,1139531666433941652),(158,65894242622850079749456006),(159,5704810549),(165,120960709206197),(175,1182075622925584638699248678375628351238979588),(176,92919471194260),(177,572010485164728352),(178,17614218290707897049534109230584750124),(184,4353927053985891008553),(188,981899629007347752),(189,32039854985043497655394336),(192,10773348923201055662084),(193,53332421566496),(194,77380587633871626778149073),(195,9335097462319832473769),(201,810742502202318980),(202,1026919682362613892),(203,17614319690372888063741565640026431525),(207,12281348136),(210,105014568083478),(211,17614360195764928077432756408097587204),(212,572013781082062893),(213,563017030140862524),(214,981897982156111924),(215,125908377272489),(216,1044962122512638121),(217,1135026966690889852),(220,14647106643980540108804),(222,4353900032388126728239),(223,1035923583082487942),(224,1315888263552456422052553204579383787871420420),(226,531476438915145747),(228,102266259734690),(231,55528894382125),(232,262463237818372261827529834502),(233,1076480171736342663),(234,6510051369),(235,1319612968828518444),(237,1135030815786934396),(238,3689691126247949647876),(239,35667148993257142550298631),(240,138548599619708),(241,57180980633648),(242,12685050031),(245,628947897455209185316324098214),(246,1335398),(248,139646432886824),(250,1576329145255452749),(251,76171329691790631067287748),(254,69825297104943),(256,76171071275208273185276037),(257,1148557008503054549),(260,1819512527265316896),(262,876598),(263,810716660591591531),(264,98967322140813),(265,134705074331846),(273,9408965503957450809504),(277,32040113293504824629190688),(278,139649319157812),(280,105014636109975),(283,67102983767830900373586054),(285,16040902799),(288,981897982156013608),(289,77380661294707545201705110),(293,68723436593188),(294,3020234784),(299,486445940870553617),(301,837766848812695697),(302,262473513614020486333089488900),(303,414377898989232148),(304,15637700695),(308,3837138962656239099909),(309,8560172038749244022866),(310,47832447107091),(311,1026919679476473908),(314,968383333372051508),(316,2150098843603716459575852614696964),(326,572024230804684847),(327,633901773896676362161167859792),(329,34088551759894),(333,8560320682276428357652),(337,1035944471051493460),(344,123709823770769),(346,139099495915605),(347,1148555359436914863),(348,1013430876330262673),(349,1134987379641188476),(351,138551150084251),(352,119859586490514),(353,9076897086833086128283),(354,68727664451629),(355,1148538315932745878),(360,29140078297108),(361,140200551743650),(369,6510329873),(374,563010433339228201),(375,3557105681),(376,16912982196),(378,1013430876867526816),(386,2393586807955097247170312192294918),(387,123151745204276),(388,3691372576),(389,1148522920622260386),(391,4686027002354558885958),(392,77078356088885531173904590),(395,140204712927415),(399,572024230804701231),(404,80273342496835),(405,140201021431894),(406,633901773896568270827745034402),(407,55528894382085),(408,16913375373),(409,887298196832829572),(410,896305396087570564),(411,950348591616016516),(412,124804368744580),(415,67623992074276),(416,3099395315891592929286),(417,1459221259950268420),(420,112713230590085),(427,8560316187478465282246),(429,1126035163149123747),(430,3837386691974577709063),(431,74356280566225577106915463),(432,1468220762757849094),(433,139102583685172),(441,1139490979067232343),(443,1035945575865442438),(445,10939957335),(446,734142268155781157),(448,68723637919785),(449,1108009217821393103),(452,38387748699819012279222310),(457,139652338999382),(458,4686022498755199959087),(459,125909182636167),(460,1153045214095073440),(461,876585),(462,562979093835259945),(463,1819512527802261548),(464,9335034403677772824780),(466,923326993851793540),(468,468412297619251205),(469,932334193106534532),(471,6161744005855139651654),(472,986377388634980484),(473,32040223973969267557703701),(474,119860593524899),(479,9076870067984168173734),(481,604186074244249544311061151885),(483,8781690632659889864870),(490,99515802632276),(493,1148557008301703388),(497,175650282145914884),(502,127557309087879),(508,1071983719807049873),(528,1148557009174143191),(529,12819111984),(530,14757800630218742456338),(536,1099005318040723589),(537,981902380739747986),(542,631425892895669315991753744529),(548,120960574849172),(552,9445872501804441968788),(556,122060220801231),(559,9335151509363517784252),(562,122060220711062),(565,123709488226454),(570,9076838541688271585446),(571,52232909922324),(573,40878243815287169830565004342834913412),(577,262463237818372264576912883718),(578,69827377872990),(579,9335047913926496157736),(583,53330475032593),(585,2535563671855448907461402672087084),(586,9408695262138332397718),(588,14610384314611676856352),(591,4538430527368699109414),(594,70126220505421030774784055),(595,1148557008301646014),(606,138553499295956),(608,98965240840208),(610,604183958476455246671172452557),(611,119688342092277903713206338),(616,1130521714037350462),(617,262472306053458114634320543810),(619,311992929939422362203222278210),(631,990909029164556421),(640,74357129229031411410845828),(652,467992115195191403376968212566),(654,68726725189692),(657,309520677154868823049275588645),(658,69826236973103),(659,7859195762299483553852),(663,2109620692289712716714784967737380),(664,1139528367697477686),(665,307042076882518952194490089516),(668,1062977070777794724),(671,69827176489022),(673,70126220825214540153864254),(674,37782953658532082238308398),(683,1071984270166769830),(685,2028404387190916764624879892971526),(703,4612240021110173220910),(706,1013408883009814544),(708,4353710857561391407145),(709,2393537278867217863065048172249092),(710,468430991934283783),(711,6510256181),(721,139103254085719),(723,8449568121207269064757),(725,1108013067185733795),(726,138554371571884),(735,311994441502579288907440308268),(738,65894242622850078675615876),(739,9408843898519966613556),(740,139654017630414),(741,131407076245678),(742,139654017433774),(743,3837386693621563334694),(744,7933059298689079607422),(747,490945691871838240),(750,135254628819094),(754,1153060607929049248),(755,69825297104947),(762,3557105696),(767,572014334193680422),(772,68723637919792),(785,9335178536458236108963),(807,59380607868976),(808,4058752127206894788649),(809,1148557008704381135),(814,1148555905367113890),(816,4612172464368527114300),(821,68726725247029),(823,69826370789398),(826,8043748802220791185540),(832,1148536116574019782),(834,35667149065308140458000406),(841,69826371108926),(842,69825297047574),(849,113260906021007),(855,9335065932723052249140),(856,53332018872340),(857,1769950938648330244),(858,8560325195776425787526),(860,1751958533056086060),(861,1823994134176776196),(862,17181712591),(864,7748447747163028619411),(866,3318025),(867,3350793),(868,118208238616712),(872,6510067772),(876,15369674899),(877,47832917008403),(880,123151745204264),(883,563000534983155748),(886,633901773896676362166604251298),(887,262474118076966323544475885574),(889,495453140125351953),(890,14315123785353289572356),(891,631424986976103888759909777558),(893,1769972931565568044),(895,1783483730447679532),(896,3136216737647807332357),(897,1819512527466643500),(898,1842030525603495980),(899,14352044320389790793794),(900,14499618272979467206722),(901,14794766178158820032578),(902,59380607877161),(903,38085074311363111413989420),(905,139648111247486),(906,3252549),(907,3318085),(908,66498778860209895488528425),(909,123709689569415),(911,3252551),(912,1013429776952729733),(913,3318087),(915,14942340130748496445506),(916,851279296895164548),(917,14610298737421724516418),(918,756685010740740136),(919,77078245444448234050519202),(922,3318097),(923,35667333537270622210105414),(924,486444288650321940),(925,1044961022799421573),(926,3318111),(927,1026900988382969956),(928,123709958094993),(929,74357498236005667501695111),(930,954843394345042004),(931,1134987379439861884),(932,307042076661112988414421516332),(934,15302197353),(935,1143994578694602878),(937,963850593599782998),(938,819735405523927094),(939,1035908187637710950),(941,810728206269186100),(942,3984965149811403989012),(943,69218862368708617372147772),(944,3984965149812410720297),(945,3837377668281373466665),(949,1139534415078768836),(950,9335065928322052685958),(956,604184865318429859854844076052),(959,9335097462319832539309),(964,1071984270166999255),(966,69827176611887),(973,8301967182756507205777),(979,2150098844208105591415721020260358),(986,126455112343654),(991,3557163040),(998,1144039660952993897),(1001,69826371084375),(1002,8560329705973257527462),(1015,9335065932723455115348),(1019,32989040254996),(1021,127008962683044),(1022,1148557009039925461),(1023,68726724984891),(1026,125359358812256),(1028,959359089606967336),(1034,1026919682362122292),(1041,98967321649204),(1047,6510313552),(1052,1134989579402575888),(1056,100066833276982),(1060,74357498236005667501957255),(1062,6912925781),(1064,126456051867702),(1065,572025880072405054),(1066,76775866388575340004229286),(1067,563009333223923780),(1068,69825297276990),(1069,1153061708313116883),(1070,4686004479955556556822),(1071,1013432525396541492),(1073,531458844581601302),(1076,1148539965200285846),(1077,17114521810),(1078,69827377725500),(1079,116558367064148),(1080,117112082702469),(1081,4353927054535982620742),(1082,120960574963893),(1084,9408979022453115945148),(1086,9408979012007419617453),(1087,60480052396080),(1088,9003074083391570215081),(1089,9076843046387410722982),(1090,127008023134358),(1091,572025880072536158),(1092,30240126828564),(1093,135255031472338),(1095,53332018757652),(1096,1099002018432434381),(1098,4161183785),(1099,69827176415287),(1100,1148541614467235975),(1102,69827377872958),(1103,15436906601),(1104,120960574922900),(1105,6509994025),(1109,1143996227424780340),(1111,69825901232176),(1112,262470492037476332793191841836),(1113,29139809861649),(1114,14832771169),(1115,47834460618772),(1116,17282012711237326575327518455906025508),(1117,117653515960360),(1118,3624304680),(1119,127557107761288),(1121,69825498374192),(1122,1108003719122149526),(1123,468430992873914404),(1124,9335151507164830122189),(1125,1823994136525709318),(1126,123709488152726),(1127,572022030372397118),(1129,382843355748802580),(1130,1148557008301629628),(1131,140754602959056),(1132,69825901346878),(1133,4686004476659773489222),(1134,69825901404230),(1135,572010484828921878),(1136,10134519894),(1137,68725651185684),(1138,69827377766453),(1139,8389304373),(1140,68726255484988),(1141,87970997764241),(1142,10805018672),(1144,69822679760934),(1147,1044961022799683748),(1149,9445881522749001547998),(1152,10067517461),(1153,8389607516),(1154,32989040255012),(1155,9740317738225044078596),(1156,4612172464368527048740),(1157,572010484829143110),(1158,77380661434359820144066734),(1159,76473634987712128721838227),(1160,531458844581601318),(1161,69822679785510),(1163,3984965149814021595204),(1164,69822679785494),(1166,454892702644117542),(1168,69827377856604),(1169,42041825443638678169279933591151755396),(1170,633901773896676366566932840608),(1172,105016045502636),(1173,1026920778988101686),(1174,68723033899040),(1175,8389607469),(1176,38388007008286933571305521),(1177,33551491928950896100589612),(1178,67623992074260),(1179,531479186016493606),(1180,1004420926618452022),(1181,68725651431484),(1182,563003285440069692),(1183,55528894308390),(1184,463901001410486280),(1186,53332622876704),(1187,4685941425714630156329),(1188,9408965512754617868478),(1190,122602056810528),(1192,1098995421160382485),(1193,8560320698775009263749),(1194,68727664844892),(1195,122060220833975),(1196,68725651243059),(1197,563000534983155732),(1198,1148536116573552735),(1199,70126220933327874010955926),(1201,572008833883758630),(1203,32946955232168386186657838),(1204,68725181423666),(1205,1108007568553975958),(1206,139654017376430),(1207,125908377288852),(1211,4353895502397200211990),(1212,1035926878865449012),(1213,68725315903508),(1215,69827176489054),(1216,68725181661204),(1217,3557064724),(1218,127008694296791),(1219,1108003719121903763),(1220,118210789040275),(1221,77380587633871627314897093),(1223,117112082825397),(1224,314470321470415540720478142508),(1225,1130507972356915350),(1226,8781695141208258961583),(1227,123709689569413),(1228,1153045214430601376),(1229,1153060607928934560),(1230,1153045214095081632),(1231,68727664844860),(1232,117111142907997),(1233,121504558719036),(1234,7342335623273948921894),(1235,69827377741886),(1236,9076843046387410083975),(1237,4161011729),(1238,69827377815646),(1239,9999671349),(1241,118211795779765),(1242,1148544912465641617),(1243,1013430327111630998),(1244,1148541614467629206),(1245,1044962121102721159),(1246,1148541614467727510),(1247,55528894308372),(1248,9408965512753543241791),(1249,56631627399206),(1250,1071978770998018193),(1251,463897152650002468),(1252,1144040764491153513),(1253,114362498449541),(1254,68725181661237),(1255,138550679412790),(1256,138553900974141),(1257,9261364533069014925476),(1258,123709823770784),(1259,125356406022196),(1260,139653278580841),(1261,125356540239926),(1262,138553766936681),(1263,8117526758669507674244),(1264,9408979013657022865618),(1267,454896551270432809),(1269,563005482785480745),(1272,4612172464368527310884),(1273,53332018831392),(1276,9445881522749001416894),(1277,131398888128560),(1279,15053020599039849799746),(1280,463926292258414633),(1281,4026867744),(1284,53332421550148),(1285,69825498669088),(1286,572010485097603104),(1287,32989308690452),(1288,8560320698225253294216),(1291,74355690216365974753656982),(1292,126455917649972),(1294,507587455961990950708201242668),(1295,1031444175731146949),(1296,35667149065325183895003177),(1297,1148545463832297679),(1298,936862535100989575),(1299,140202162667727),(1300,139102516822221),(1301,2150175606465544500002193808932908),(1302,138549807513654),(1303,1144034165945630846),(1304,17614035657403322253988199937570127876),(1306,7181500496),(1307,14899929223),(1310,495453140528439366),(1311,1098999269653364757),(1312,8389484636),(1313,5704687666),(1314,118211393142934),(1315,8389361723),(1316,9408965508355497582782),(1317,4353900032388126597161),(1318,572024230804594735),(1319,1031441426817859781),(1320,9335047913926496256052),(1321,127008492937429),(1324,4685941425713019543593),(1327,68725651120160),(1328,4612154448320146350157),(1329,563007134804615245),(1330,4353900032388126400519),(1331,35667149065325183358066720),(1333,35667149065323536439697440),(1334,860252403705200678),(1335,486445941273698372),(1336,9076766462650871070886),(1337,968378385771675814),(1338,29140078370836),(1340,8523595835),(1341,2576158205552002953836697349160966),(1342,134702322122836),(1344,4353900032388327727111),(1345,125908847075538),(1346,12819341344),(1347,11275468849),(1349,4686022498754461556768),(1350,563007134804353069),(1351,108312969494662),(1353,1026940575633997924),(1354,127008023158934),(1355,68723637919776),(1356,743151116342337544),(1357,118207567093831),(1358,14942159966418610733060),(1359,1108007568553697430),(1360,8264816966336288038953),(1362,572022031244574779),(1363,7268503610982702424105),(1364,76171329655755785862004884),(1367,68725181653069),(1370,1819512527466668073),(1372,981902380337037398),(1373,9408843900169905340502),(1374,9408947493957323702462),(1375,118211594346631),(1376,50583642480708),(1377,1044962121573073032),(1378,138553499295951),(1379,68725987065888),(1380,8523849825),(1381,572024230267830327),(1382,1004420928631717972),(1383,1819512527265275936),(1385,3837386691973973729321),(1386,563007134804607024),(1389,8388976672),(1390,127008492937366),(1391,8523395679379461947524),(1392,1044949476047986823),(1393,609136625549358428175966994566),(1394,127557309087877),(1395,3837386668332997222436),(1396,47834460635158),(1397,131407076245695),(1399,936857587298787463),(1400,8191322751502737924134),(1401,122060220588167),(1402,9003002016997144002708),(1405,1468220762757849127),(1406,56628540227631),(1407,4353895502396998729735),(1409,140202431144134),(1410,42374132388109497791028127430919815206),(1411,68727664902197),(1412,6510329941),(1413,69823015346208),(1415,140752589545632),(1418,66800826099900788803485832),(1420,92369111253032),(1422,1139534415078654100),(1424,1108007568553951415),(1427,950348591616041092),(1428,53332488224785),(1429,14429511775),(1432,69826236964912),(1433,549707644132965457773498335366),(1434,572025878663045180),(1435,1108003720128938134),(1436,2515291169097210980392989583048770),(1440,59380540940324),(1441,68725181661252),(1442,819754098966577300),(1443,34088551882774),(1444,69823015346224),(1445,68726255165481),(1446,68725986992195),(1448,5963320608758734235036160794886150),(1451,5704704053),(1454,563017029805056045),(1455,60480119504937),(1456,122060220711095),(1457,563000534513369133),(1460,68723168157716),(1461,720658413684662405),(1462,68723033915428),(1464,3557179412),(1466,4161142801),(1469,572017632325853246),(1472,1139534415078768788),(1474,1108003719927685270),(1475,10067542161),(1476,1098995421161300116),(1479,507921),(1480,69827377815614),(1482,1013427027905642644),(1483,1108007568553951367),(1484,130307430326444),(1485,77380661420849021262217422),(1486,9003074084491283415253),(1487,69218862368687170989236274),(1489,139102651064525),(1491,1044962120297414791),(1492,15101255815),(1493,1024017),(1494,125908847075476),(1495,125908847075509),(1498,8389402718),(1500,4026925073),(1501,1148541614467629239),(1502,15503909011),(1503,1062977070777794597),(1506,12818587708),(1507,968387732627292295),(1508,563007134804705316),(1509,125908511531156),(1511,9335178535351274446865),(1513,631423777755100336306609701014),(1514,123314344747336099095494722),(1515,73753035317191154398240964),(1519,138554371711148),(1521,463926291520200745),(1525,35667370430758767011749926),(1527,138550612820022),(1530,1144032512986611838),(1532,116560313360519),(1533,311992929976338370547801489474),(1536,14315123789751604518916),(1537,53332488618001),(1538,17047142519),(1539,14362787959),(1540,68726389776420),(1542,57179973738535),(1543,122060220211335),(1552,262460819745340580137078677510),(1553,572017631654699070),(1554,1008926177124515936),(1557,35667370430758766541848598),(1558,122060220588179),(1559,454892702778335252),(1561,17047535735),(1562,14161494171),(1563,999917325514866823),(1564,4686022498755199959119),(1566,8560329705974398263431),(1568,68725181481013),(1570,1067476821644779680),(1571,14765695109),(1585,81917643251765),(1590,8389115952),(1592,127557309087889),(1598,12818587696),(1600,2150190453584401461496005454520324),(1601,123709488275639),(1607,68726725238869),(1609,14899929286),(1611,12818227248),(1615,69827377856572),(1616,2150158270771006118244577152696359),(1617,69826371108919),(1627,531458844850053158),(1628,122407539720160235898421252),(1631,69826908110907),(1632,32947065962167475334619174),(1633,572025879468318782),(1634,130857387729111),(1636,4161241129),(1638,68726725271643),(1639,68726724976693),(1642,2150158270771006118243477641109550),(1643,8389115949),(1644,495453138984509485),(1645,6510190624),(1646,563017031013433421),(1647,262474118076930293647676858374),(1649,12818284576),(1650,1819524075560099884),(1651,4686004476659773259838)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749055 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcec3c080850d69 0x6400088b70ad6 0x170e06484530a82 0xdf613f837d0505) (w 0xf5447b875b0e7e 0x3242e1874505c2 0x5b40b3826106f6 0x741b9879d03da)) (q (w 0x149a130c0190026 0x1c2a1bdc33b0a52 0x2cc212800d06ba 0x1e643c5852308e6) (w 0x21b42e8400d8a36 0xdec330859f001a 0x1d14132890502fe 0x1d4c313856305c2))) (q (q (w 0x3600c801d0026 0x2a344e1802b1901 0xc841ac8be313ce 0xaac17b84690e5a) (w 0x1d543218a71020a 0x1e2c0b4816b001a 0xb843a284270f32 0x7400987530ac6)) (q (w 0xb841be80c90032 0xd944708a44801b 0x2e8c09d84b1076a 0x4c00e80190ea6) (w 0x190c3fb87548167 0x5fe00c8013003a 0x4c00e83651245 0x13cc1da435d8032)))) (q (q (q (w 0x195c1ae846306fb 0x2cc064817f0c46 0x1e745d1861905b2 0x1d1421381ed001a) (w 0x6400e80130ea6 0x19c451f8100801b 0x743228b070f3a 0x164421380190026)) (q (w 0xb64065855a8167 0x1d54132878b0202 0x68400e80190026 0x246447882ff009a) (w 0x2cc1ad863b0f3e 0x9943ca861d084e 0x7400c80130eaa 0x4060a98b0a8167))) (q (q (w 0x9543218c9714e1 0xd2c396853d0166 0x343ca861d015e 0x5b40b4816702d6) (w 0x743a9874503da 0xbca006c0190026 0xa2428c8793096a 0xf54310814b055a)) (q (w 0x79c3a2800d0f0a 0x1d4c0f9816702d6 0x3600c8013003a 0x8da057c56b14b1) (w 0x21ac1f88c35087a 0xd64057874f0842 0x3fc271815908ca 0x640f6875503e6))))) (q (q (q (q (w 0x1e4a059c013003a 0x79c17980b303aa 0xab439682c903e6 0x1d4c0b3816b0512) (w 0x64009878504c2 0x269419540b3803a 0x21b4334874f0bd2 0x4c31384a905c2)) (q (w 0x24da0bfc019003a 0xd640a2854d05ee 0x4c3a9832b09ea 0x1d543138019003a) (w 0x64009801d03da 0x18ec32a835b186a 0x5fc3ce875303e6 0x4c00e81ed001a))) (q (q (w 0x2a6c4b1417f8032 0x2be0d082ff015e 0x474057817f0e9d 0x1d4c0f681a1022e) (w 0x7400c80130eaa 0x45e1568780815f 0x45a057c785015e 0x21ac3a741178ad6)) (q (w 0x12a4170886d02ff 0x2bc2fe861b0f3a 0x1e1408b800d0ea6 0x7400c801303da) (w 0x5fc17f8b90815f 0x1e7400c8013003a 0x2cc2fe861b03da 0x743a98755015e)))) (q (q (q (w 0x1e1413080190026 0xe02057c7850552 0x5a43218a7105ee 0x4c155872d02d6) (w 0x120a059c01d0032 0x1e643c582d901aa 0x5fe2d2853c822f 0x185c0b68167068e)) (q (w 0xd7421683b482cf 0x5b60b3861706ca 0x11a4232842d06f9 0x29120b3c16702da) (w 0x73c4c8416d86ca 0x179c53c8693119e 0x1e2c3cf84e30f26 0xcac26182f70c4e))) (q (q (w 0x1e740b3873f08ca 0x29c408281ed0166 0x1d4c321816b02d2 0x79e00e80190026) (w 0x16f44e181a3022d 0xd64189879f02e2 0x1cb431383b703ce 0x59c39f851b0556)) (q (w 0x7b400680b30f3a 0x5a43218a71020a 0x74009875302d6 0x17741da40b38032) (w 0x414321816d0166 0x6400e80130ea6 0x45e16d8b348167 0x320b3c33b027d)))))) (q (q (q (q (q (w 0x4c059875516ae 0x162a006c01d0032 0x4e13280cf01ae 0x36130800d015d) (w 0x18ec1f983f717a5 0x107c21d40198292 0x8dc1f98142815f 0x12cc4cc40b388ca)) (q (w 0x5ae1818aa482d3 0x5b62a58afb0a91 0x26020b8c4ad0a25 0x2d220d1c4a91276) (w 0x79e32382ff1262 0x23320f6c41505e9 0xbfc3a741f381fe 0x986321863b0eaa))) (q (q (w 0xcd447084f508d9 0x3431d8453066e 0xbcc34a874e85e7 0x11a407581050eaa) (w 0x130c0068337066a 0x18fc46c87568607 0xbcc3a784c30606 0xa5c07584648607)) (q (w 0x3419a853f0bda 0xbcc3a786250606 0x190c31f87550eae 0xbce00683030a02) (w 0xbcc13088e108d1 0x114c0068337066a 0x154c11a85cc84c3 0x191c4aa42f38ab2)))) (q (q (q (w 0xcae38f816c8607 0x7dc549435b8e56 0x2a4a1aec55f0ada 0xd762b6835d0c3e) (w 0x32417389350b4d 0x26821bec74512de 0x5dc39c89f10192 0x1d141be873f0b26)) (q (w 0xcdc19985730002 0xe941d582611572 0xdcc3a3800d0762 0xe941d582611572) (w 0x7da1bec00d0762 0xce430e857b06e6 0xb940be833e876b 0x12ac49942c5858a))) (q (q (w 0x19b42ec817d0c92 0x164c5a08ccf133e 0x15e43ab82e585ce 0x2141c3838b07f6) (w 0x111c30c87470ada 0xccc19483b50e7e 0x98455c8337066a 0x341d283ab0762)) (q (w 0x12fa1dac37d0e5a 0xec41308ab906e6 0xed400683a50756 0x15ec172873e876b) (w 0xe1c1c583fb0abe 0xed43b58747010a 0xcdc19a83330652 0xb96006837d0e5a))))) (q (q (q (q (w 0x1d5c2bc80850715 0x3419a833305ca 0x25a2172c37d0e5a 0x159c05b875504ca) (w 0xdf439683350002 0xe843a38ab90e8a 0xe941d8826105ca 0x1d1205bc00d0756)) (q (w 0xdcc1ae8001131e 0x2ae419b83330672 0xe941d583b104c2 0x2de05b875b001a) (w 0x22c2172c5ad0a79 0x125c16a82e9072a 0x2e5a16ac99f0956 0x13645cb432989be))) (q (q (w 0x4a635381288673 0xd761c28bd703ed 0xdce0f185b70909 0x11321bec39f0649) (w 0x30e416a439581c6 0xb562c986471242 0xec606d80e10ea5 0x6f628d81bd14cd)) (q (w 0x28ba1dac95913cd 0x1c9a1fbc40d0826 0x104277441f8992 0x10f612a89c6884b) (w 0x2db2239c5ed133d 0x2afc3f3448384ca 0x22ac36c88890e9e 0xf4064842702de)))) (q (q (q (w 0x213a242c8191796 0x2e423d84b905ce 0x1f9c3218abf0e9e 0x109c3cf82831112) (w 0xfd4232447b8192 0x1d0c57143f587e2 0x122c17386e68957 0x213c30c844c89df)) (q (w 0x109c0b787d109de 0x26cc212803d0082 0x14665fa84ef8082 0xcec44288c71089) (w 0x109c0b781951366 0x121428c87cd107a 0x65640c84ef1032 0x221442289c9118d))) (q (q (w 0xcec41e842702de 0x2064242804117ea 0x18645e4884e8083 0x1094277c44d0916) (w 0x1466213816f007a 0x1d3c2fd89870899 0xe2c1f4807305e6 0xdac52985790006)) (q (w 0x1122001c4270c7e 0x3024427407389de 0x111c23d88aa89df 0x211403984ef0c32) (w 0x109c0b785190006 0x65402089d9107a 0xc9a001c819090a 0x19b2020c20503fe))))))) (q (q (q (q (q (q (w 0x1f42039c2e90b36 0x1043334195854e 0x2db413385ed0e1e 0x8840b7884b032a) (w 0x213c19187e7064e 0x20640018827000e 0x2064003884f05c2 0x8b20cac003104e)) (q (w 0x213c0b782058906 0x20640018827000e 0x280c3dc4195832a 0x654003884f05c2) (w 0x65640c8003104e 0x29410380390115 0x28bc1fb80950156 0x28a103c4b3095a))) (q (q (w 0x1d3c1088193011e 0x1c4c09080dd01ca 0x20cc0408207084a 0x20640a781530efa) (w 0x4ba051c195029a 0x1c427816f040a 0xc41388190146 0x28e1708bb88007)) (q (w 0x1364050412f84a6 0x6561a683948327 0x141a102c2e11615 0x52103c49b155e) (w 0x272108c67506ca 0x61c09a875b121e 0x147c2188c3d0c7e 0x275c4118a190c2e)))) (q (q (q (w 0xf240d6409d8abe 0x2e5209ac47d07d2 0x16dc249418786a2 0x131c326897e845b) (w 0xba638e871f0e12 0x6641ac88c50549 0xd6a1a8c54b0a92 0x1bfa1adc9f314d6)) (q (w 0x844234432b8656 0x109c5d1896b09da 0x42428043958222 0xc92087cadf021e) (w 0x1d6a212c69309fa 0x21ca089c1130216 0x268c28a447b86b2 0x2cc40fd8b40890b))) (q (q (w 0x4443dd44ef8b2e 0x146660783368a03 0xd641b588dd0f91 0x5b6174816c8a47) (w 0x6b2174c4f50fa1 0x21a2262c61d098a 0x190c23645278b8e 0x43e045298222)) (q (w 0x4d422c453f8f86 0x7cc3e2445986c6 0x169e1fd882e8a9b 0x116435788b50f89) (w 0x170e3218b2088b3 0x12f204ec09d06c5 0x2eac3b345d188b2 0x1f3c2e884150bcf))))) (q (q (q (q (w 0xf2425f45d188b2 0x187428f81f68bf7 0xf242af89d70696 0x174650c85d108b2) (w 0xf240d68409097d 0x20bc3e244bf88b2 0x122c1fd84bf095a 0x164429a826e897f)) (q (w 0x1f442fb86031242 0x11fc07f85270142 0x1e14108837906fe 0x1f3c1e481350916) (w 0x4d609a8c9308b2 0x30da137c08f0285 0x216c340437997f2 0x425f87c086ff))) (q (q (w 0x4d62e881350f86 0xdfe1f583e706fd 0xe1a22cc2ff1595 0x141c1fd84050982) (w 0x54c49d84390676 0x86a23fc4a905c2 0x72401b803d04b6 0x2d1462282af046e)) (q (w 0x84418a82c1061a 0x10b419b86f70446 0x21ac07f860b085e 0x1e1431d84e102b2) (w 0xdb41b2865f05e2 0x1f4201bc0010f86 0x12a4170803710da 0xde00087c303e6)))) (q (q (q (w 0xd9433486451735 0x130c3e8847f0c76 0x1ab40a9850310da 0x1f0c32f80370f8a) (w 0xde17084a90002 0x1f0c01b836b08fd 0xdc1b5854d0002 0x19b201bc0010f86)) (q (w 0x54c25182e10bae 0x1f2408687ba807b 0x324a10dc6270c56 0x299457f42378986) (w 0x13b427981ac84b7 0xc360a987c485e3 0xc562d78cc512f1 0xece21c83b30875))) (q (q (w 0xbdc321811106a1 0x25fc34987bb0bd2 0x189c04e8363128e 0xd8c528813888ff) (w 0x17bc27d83b2897f 0xece4f9835b1672 0x1a322a6c0ff170d 0xd6c2f48a8b0766)) (q (w 0x10c405b435b941a 0x17c06082a1012e 0x6b421682c70c2a 0x15d42ac85c11192) (w 0x185c1b58cc50a3e 0x25e32a83630c76 0x135a060c11106c5 0x141428389f3091a)))))) (q (q (q (q (q (w 0xc9409c85d30f82 0x1a9447d82f70ce6 0x1f2c3de85a50b8e 0x1f142d9863b08a6) (w 0xc543e886550842 0xd8c2d78cc50f92 0x1a9454286828543 0x141428384c30916)) (q (w 0x122c4a642c78caa 0xb2417b845f0d4a 0xb1c2e98327064a 0x195431d86170542) (w 0xc543e884210f8a 0x1f140a983630b5e 0x16bc18a87d10842 0x289c52842a186c6))) (q (q (w 0x4e61b184270272 0x251428383fd0765 0x1f2c3de846f02a6 0xa84290836308a6) (w 0x1f2431381390f82 0x122c04e865f012e 0x130c07f8466858f 0x1f0431d8153128a)) (q (w 0x1a9218ac3630272 0x251410a84c31252 0x104434183d702a6 0x18ec30b85a5068e) (w 0x4e43e0865506c6 0x6b410889c48767 0x2f3c3b387850b8e 0x10b404e86550c2e)))) (q (q (q (w 0xf8a218c363062a 0x7340e3802b019a 0x5bc358843904aa 0x220429e848b0f42) (w 0x10c42d283470766 0x1f0418a84190c1e 0x195430b8bcf0ece 0x29a1d9c09d0272)) (q (w 0xf4c2e5822f0982 0x25c11d87670746 0x1dc28c40a7826a 0x29c2e38211070e) (w 0x106421784390676 0x122c09a82c7062a 0x1d9c3e083630f0a 0x4e432a8617179e))) (q (q (w 0x130203bc3b3013a 0x27432a8617179e 0x5340208748814f 0x2ac2ed840107fa) (w 0x1e84117825516be 0x8442bd85cb08de 0x1ef41c3838f06ca 0x1d9c15085210f0a)) (q (w 0x27432a8617179e 0x29c04b83b30476 0xcec2d3865f06c6 0x29e09c87c10872) (w 0x17bc23183590a91 0x1274053422f8832 0x18ec15085c7045e 0x189c09c87c106c6))))) (q (q (q (q (w 0x29e04e80970f92 0x16942e581e50d05 0xecc03b80a70746 0x1de04b86550c2e) (w 0xe640a689ab0b09 0x129c35382f715d6 0xd8c03b87c50842 0x8d42ac4077812e)) (q (w 0x18fc1b5851f0aea 0x1e8204bc5c90b9a 0x15d42bd87c908fe 0x8dc171876718e2) (w 0x1dc3e882a106c6 0x17a427f897e814f 0x15241ad831d0bbe 0x12fc3e487c119ce))) (q (q (w 0x1ef41ac836506d6 0x2741b184530f96 0x1f4431282a10a42 0xa3a09cc65f00ee) (w 0x102c20881ad0cae 0xb8c1fd81350ece 0x2741b18237014e 0x1dc35582a10c2e)) (q (w 0x1192053c7c50272 0x190c088835104ea 0xbfc2f487bb09c6 0x4e6349868d05ee) (w 0x190c0888a9f14e1 0xbdc17f81990f76 0xdac3e48ce70a9e 0x19bc280422f86b2)))) (q (q (q (w 0x130c117846501d6 0x1f4431280a70272 0x2741b182a100ee 0x29e5b0836280ef) (w 0x29c3dd82ff10b9 0xd8c23280eb0c4a 0xd8c29184c3014f 0xd8a09cc0770f8e)) (q (w 0x8be03b87c70a46 0x6ec3b38349016d 0x1f243098a7105c6 0xd4423487c505e2) (w 0x190c0f980a71312 0x44434685e905ee 0x274312822f0d26 0x1eea053c3630272))) (q (q (w 0x29e09c80a71946 0x14ac3d0833d032d 0x14bc4b385790f82 0x17a43268557152a) (w 0x29e444b819901d6 0x1f2c3de89630d2a 0x16dc2dc85af0f8e 0xd8c053897906d6)) (q (w 0x1dc04e87bb05fe 0x29c56e89788273 0x8be09c84c306c6 0x3ac1498199078d) (w 0xbfc09c84c3045e 0x25e41b585af0f76 0x30409cc363014e 0x25e41b584c308ca)))))))) (q (q (q (q (q (q (q (w 0xd8a060c363014e 0x24043b3422f83e6 0x1f145ea82e30876 0x71c0b98705045e) (w 0x1e842ae82550332 0x43415584190c1e 0x1f2c3de8a950f82 0x16dc2dc85af0f8e)) (q (w 0x4e40608a790c7e 0xd8c053897906d6 0x4e40888077013a 0x3fc1b140a786c6) (w 0x109c5d185268183 0x1384188410d86c6 0x5ce51e87c88273 0x11841c383cf1315))) (q (q (w 0x11ec3e4422f8bfa 0x274442821b08d2 0xd8c31d80770f8e 0x86e05387d10182) (w 0x2c9a11bc1350309 0x8dc117427580f6 0x195403b83630d2e 0xdac0b9422f8bfa)) (q (w 0x9d4117846506b2 0x86c217842d035a 0x2743c285af07ea 0x3041b180770f8e) (w 0xc920b9c0a70fa2 0x21cc24e85070ba6 0xd641b587c90c4e 0x274352846505ee)))) (q (q (q (w 0x195431d80770f8e 0x30408687c106c6 0x1de0b980a70fa2 0xd8c03b80a705d1) (w 0x1abc11c832c80ef 0x129c353846b137a 0x1e1403b87c50842 0x29c3e8865506c6)) (q (w 0xc4418640778182 0x13d4232836506d6 0x29c3e880c100ee 0x324358407786c6) (w 0x29e2618b08813b 0x30628b81350a25 0x302086c0770f9d 0xf43e284e302b2))) (q (q (w 0x5ce32f800b0d52 0x43210dc63f08cd 0x12cc0d6417382e6 0x8be32d8b9a835b) (w 0x1a7c376823911f5 0x12b40d642378caa 0x16c424f8aca835b 0x1732147c63505fe)) (q (w 0xdbc03242a18472 0xf0c1eb406580e2 0xba63148392858f 0x184c1ac83af14e1) (w 0xbc6088846708ca 0xc3640180070fd1 0xc46320836f1091 0x14d40c68bdf089d))))) (q (q (q (q (w 0xd2c3fd842b01be 0xc4439d87470c3e 0x27ec3c440df8a3e 0x9542b988b7104a) (w 0xa2415380c90f6e 0x14dc19d8591042e 0x9c428f818d0a76 0x15d406f88170c3e)) (q (w 0xc2c150855481bf 0xc5632080c5053a 0xa9214fc29f0d81 0x19040db89950472) (w 0xfc415e83148473 0x147c32087d5054a 0x7a400e861f04e2 0x30c217842b0c16))) (q (q (w 0x14dc1e785ac8187 0xbac14282bd8a76 0x7a430f851f018a 0x316217842b0c16) (w 0x31414e80c30aa9 0x1f52061c51f0c82 0x30c30a865d03d6 0x187c320851f04e2)) (q (w 0x3160f481ef003a 0x31414f82870579 0x30c30a82c30cb2 0x9c428f864103d2) (w 0xb8433340c38c3e 0x2f406f86150c8a 0x14dc2c882170512 0x6dc0e4818d0efe)))) (q (q (q (w 0x187c138851f0c82 0xa82062c0c3003a 0x2f415286150d32 0xfc430f82710172) (w 0x147c06285550faa 0x85c14440b98c82 0x2f630f818d0a6e 0x2f40e481070471)) (q (w 0x147c00e80c30172 0x147c188401d84e2 0x1d1415a87528173 0x1cec153801d0172) (w 0x1cec19a40c38a3e 0x14dc1888a8e818b 0x10cc1d385ad03ee 0x147c320865d0c2a))) (q (q (w 0x30c00e861f04e2 0xfc18883328187 0x147c0c680bd0a76 0x37e00e861f04e2) (w 0x2e419a83ab05e5 0x30c00e851f0c82 0x2e628f873b01be 0x8e43ea80610189)) (q (w 0x9c428f80b9036e 0xcca05cc00d003a 0x644061c53b12a6 0x15542a981bb066a) (w 0x3400e861f0a3e 0x2da062c6410172 0x30e30f80c30322 0x63405e84430a75)))))) (q (q (q (q (q (w 0x25b434c830b0c2a 0x1f540308239054a 0x9c428f80c30376 0x2e4006801d0c3e) (w 0x212205cc0c50c82 0x16b205ec64106ea 0xd4c144853705d6 0x147c199803f151e)) (q (w 0x644130403f8c3e 0x37c0e4803f0a76 0x19042ac85ab036e 0x2f400e861f04e2) (w 0x2e41b5851f0172 0x541a9817e803b 0x14f201fc61f0322 0x2e630f819106a6))) (q (q (w 0x1a0a00ec5750039 0x190404340bd8972 0x1ea405887aa810f 0x147c32084748187) (w 0x31a062c0b70376 0x90421580dd024e 0x31e1a683450666 0x37e06e80e30755)) (q (w 0x41e25684b30481 0x58c334864b0e1d 0x91412781070f5a 0x1d940a780a30646) (w 0xa2c2248b870916 0x1c3db82e10f66 0xccc13b80c682c7 0x31e4048163069a)))) (q (q (q (w 0xb843b28a871771 0x1edc4048b8702c7 0x5fe54a87ab000e 0x1960bf809900c9) (w 0x164c3d082db0cc1 0xd2c3d7874d0552 0x2b543d740998676 0xe2c1fd855f0aea)) (q (w 0x1c45438099070e 0x1c3db836f00da 0x1940638a950f56 0x343d48a950f56) (w 0x9fc051876680cb 0xc8417b82a504c6 0x6ec320806d04aa 0x1c40a681210192))) (q (q (w 0x26fa036c2e11406 0x73418e83b5026e 0x1dd4260857102ee 0x20401086d9029e) (w 0x86154806700f6 0x26606e80e3016d 0x860a680210242 0xb8401082e11405)) (q (w 0x8607e82a900da 0x49429a83d103ed 0xaac032406d8696 0x8607e84350042) (w 0x19b411083bd1161 0x297c52383270646 0x31e2f688f080cb 0x1ed20bfc1930e41))))) (q (q (q (q (w 0x12d43f7418d8ace 0x4a626d8128836f 0x1e6a0ddc6171191 0x18dc0e241c982b6) (w 0x6c62bd81b0838b 0xce201ac61f0069 0x56c0f641e9885a 0x5ae318816a82b7)) (q (w 0x2f20f5c4f106fd 0x18cc07b40bd8c32 0x6627b801881ef 0x43a0f6c5810a65) (w 0x34121410f8c7e 0x4c60d8813083df 0x339a0d8c5650b9d 0x18d461541f78c5a))) (q (q (w 0x49630e81248443 0xb5211cc63504b5 0x18940f342438ada 0x916520849883cf) (w 0x13a009c0530025 0x54c115404f8c6e 0x70631981c08457 0x1f62032ca4100c9)) (q (w 0x1eda12dc8271692 0xcec5a142638ae6 0x2c4574835906ba 0x9de000855f0836) (w 0x10e433683c103b9 0x3bc17080d30952 0x98c20d827701da 0x147c30f85210162)))) (q (q (q (w 0x1d34411801d1082 0x106c4c08001031a 0x7600080b104c6 0x19ac3738591177d) (w 0x3b616d833b086e 0x106c13189cd0039 0x9aa00ec0b10002 0x32421c81610676)) (q (w 0x157c20d897b0952 0x58600e86290002 0x2c40b082ad0f9d 0x1fdc5164161803a) (w 0x58447382d901aa 0x760ac801d0162 0x83a0b0c16f1305 0x94c5ba41dd8b02))) (q (q (w 0x9ae00a80b6841f 0x9de32484710cd1 0x14ea142c0b1101d 0x220a143c575069e) (w 0xa7631f851f0aea 0xa7e05880071021 0x207a150c6430fbd 0x1c3d4429f853e)) (q (w 0x13740b842a78f6e 0x7ae0f5851682e3 0x15a4147c1a1051d 0xe141e68356856b) (w 0x15ac0d08684857b 0x12b454142c38c4e 0x3fc56e42d58852 0x1d1a179c4f505d7))))))) (q (q (q (q (q (q (w 0x1f3a185c0e101b6 0x98c51682ad16ae 0x2bf40e043118002 0xaee03d82ba8383) (w 0x13b423685290955 0xc5628f842d0c7e 0xaec1398a990511 0x18840a78a030592)) (q (w 0x564090806704aa 0xab43db826301ca 0xd2139c0e51072 0xd9c2be81910402) (w 0x6cc0ed8387071e 0x21c425984ad0c1e 0xab43ce8af5069a 0x7840ac862101ca))) (q (q (w 0x21d20edc2730236 0x2bc2100c429095a 0x20c2139ca5906b2 0x49c55441db83b6) (w 0xaec310842b0d82 0x76c27c80e50242 0x6cc1f5885a824f 0x130c1c383c90d5a)) (q (w 0x117422d884f06b2 0x209420c842911be 0x78407f834d10e2 0x2bd409380eb0236) (w 0x13e431080e50f3a 0x46e5f7862b03b6 0x128420f41198232 0x49e283850508e2)))) (q (q (q (w 0x100c1ff81831161 0x123c56782fd024e 0x211c19382dd059a 0x94c0a681db1006) (w 0x55c3bd82ad0f6e 0x296208dcbef0236 0x210c15687b704c6 0x119431f87e506b2)) (q (w 0x213c23e85dd12ae 0x52c213800b1552 0x39408c811b104a 0x4660ed84f90c42) (w 0x205c18880ff1049 0x2964421411b8232 0x18fc1b583be824f 0x6842d78843110a))) (q (q (w 0x52e4b186930332 0x11941ac836b024d 0x209408d814b0986 0xab43db82630622) (w 0x213c17f8119102e 0x2574584412797de 0xc44412809d0832 0x210a04ec119102e)) (q (w 0xaec1298bbd1282 0x23ac090877b00ce 0x20c45f7811b013a 0x205c3db8311104a) (w 0x27609382ad0232 0x52e07c842f1379 0xaec44c830b0241 0x2094093809d0296))))) (q (q (q (q (w 0x46c08c88170622 0x1dec24e8b28813b 0x5340ac81571062 0x27608c8817013a) (w 0xcaa08dc3690719 0x158c5374127997e 0x56427480c08367 0x177c114832083b7)) (q (w 0x91c39980a3080e 0x19242cc857f0e0e 0x1ef43e586690cda 0x122c0d683d90147) (w 0x7863e280370f82 0x94e5d587410ecd 0x192411481970a59 0x1ffc4cf83210bd2))) (q (q (w 0x298c12a82ed07be 0xb842b785930e1a 0x90a0cbc7bd0f96 0xdbc57042298c4a) (w 0x65e0cb810c84c7 0x1f61a7807d071d 0xda15dc3cb0a71 0x70c0b987c11046)) (q (w 0x302176c0770f9e 0x30603b81590d52 0x37430980870eb5 0x61c26282f701c6) (w 0x217c27384dd134e 0x1f3c3e880c10986 0x1f0c00e87c100ee 0x1f3a043c7c505da)))) (q (q (q (w 0x2b72060c0770042 0x30429f810509c6 0x70c3e28087102a 0x191c17081aa810f) (w 0x43404387d10f82 0x132c5da87ce8183 0x3040b987c306c6 0x1e82043c7d1010e)) (q (w 0x67a043c0870556 0x65c3d040c18386 0x187403641878182 0x15d41b188230a7e) (w 0x61c3e3851f0182 0x22142fe835c80db 0x15d428f836b020a 0x1dc0cb87c7069e))) (q (q (w 0x2220c3c0c10f42 0x61c03641ab8222 0xbb603b86ac830f 0xdac236842f0189) (w 0x19040cb87c709ea 0x44c06087a1010e 0xbc2036c06d030e 0x1f444bc81f705ee)) (q (w 0x7cc30583590446 0x189c44584e302b2 0x190c03687c90ace 0x184c26185c2810f) (w 0x6642f482a512fe 0x3f4313854f0a92 0x25e432187c90ace 0x29c3e240c180da)))))) (q (q (q (q (q (w 0x1f242b3853f010e 0x14fa062c43500da 0x1f2421a856716c2 0x302062c0c500da) (w 0x3141ac81f705ee 0x1b43e485670a7e 0xbb404440c1886a 0x3043e8831309ea)) (q (w 0x1f242b3853f010e 0x21e07e843500da 0x5cc1b1803d0f9d 0x2263e280870f82) (w 0x128c17080650a0d 0xf6417080a280cb 0x13e4051c48b035a 0x1f1c0cb88bc8183))) (q (q (w 0x21c3e0828b1506 0x13e40368a190146 0x5cc1b187cf0112 0x94a051c0870f82) (w 0x189c22b84c30182 0x1f3c3e184190f92 0x1f04051842706c6 0x3060368a19010e)) (q (w 0x311c1a68135070d 0xe1c1a5857c818b 0x67c38d83ed0386 0xd6413a80c50eb6) (w 0x10ac03687850182 0x21c3e080a30852 0xbf435c406d8112 0x2260158342810f)))) (q (q (q (w 0x1c544ff8ac108ee 0x141c56d82450e0a 0x28e18489f30a06 0x1dc3e7803d0f89) (w 0x1de0a98064807b 0x9ca060c7150685 0x31617f81a10ad6 0x2842089c4e90079)) (q (w 0x157c41189d70106 0x7841294083807a 0x13e408982e10106 0xf43e1801d0f82) (w 0x1f3a041c3630f9e 0x20c3b383631756 0x105401e40838fa2 0xeb411741138bce))) (q (q (w 0x208c03e89d6826b 0xde401b875b0abe 0xf43e8814b09c2 0x56404181730f82) (w 0x76a01bc113007a 0xf401b87cf0d4e 0xb840f340378fa2 0x1b43dd810d007b)) (q (w 0x5643644037806e 0x1f6584881a80db 0x20e4cd85e51571 0x43625784b71571) (w 0x44e26d84e51571 0xbfc0d080c71595 0x7a4194801a82e7 0x65e0d08220830f))))) (q (q (q (q (w 0x1fe090807f055d 0x22c20cfc0070509 0xc3c4bf41ad848e 0x3d607a80b683b7) (w 0x7864128311102d 0xed20f3cba9016d 0x2a9c22441e98916 0x69a110c48b0cc6)) (q (w 0x18ac4318299044a 0x13ac05041a784ca 0x12cc450422f8c76 0x11aa123c0e5048b) (w 0xf7428342538212 0x18c02b838684e7 0x18e1738c9e80af 0xa163148627103d))) (q (q (w 0x2062176c8e71015 0x842185c827003a 0x190c08589890326 0x207c00e88108217) (w 0xaa61548036861f 0x206a18ec0310755 0x190c1ca43298b46 0x67e0cf881c8657)) (q (w 0x206a196c5ed160d 0x32411043398162 0x8860bb89f10eba 0x144219ec32d04fd) (w 0x5fe271811102fe 0x279a0f4c1e90e31 0x24221a4c2670596 0x2abc45843518b26)))) (q (q (q (w 0x19613b806486a7 0x19b452385990359 0x74c1c641ad84a2 0x13a128c38b0aae) (w 0xa435d435b843e 0x9fc0e7839f01de 0x244414c826d04fa 0x18dc132828b000a)) (q (w 0x4e026801281df 0x18c448c89130502 0xa52136c26505fe 0x4e13282970026) (w 0x244c075819912bd 0xce440642819232 0xbfc17e85be852f 0x7c13083a08533))) (q (q (w 0x12dc25a80150036 0xce607f8a4484c3 0xd421aec3671369 0xd462c9866106f6) (w 0x2b921b1c9a91375 0x1c6c09e4375932e 0xe2a09ec40f0812 0x17121b7c36f1352)) (q (w 0xb843db4015802a 0x15402f825086f3 0x294105808a80ab 0x6c135405f8156) (w 0x6c00a408b803e 0x12c425c808a802b 0x337c10e88548417 0x22a10ec5410332))))))))) (q (q (q (q (q (q (q (q (w 0xee42f04251881e 0x4cc13f426b8ec2 0xb84132820510da 0x9fc21b866c840b) (w 0xeec499437b8cc2 0xdea1bfc5db0bc2 0x46a1bdc59308e6 0x2d0208dc08b0e36)) (q (w 0x10f20bec59702fa 0xbe404343938342 0xe5620a8162810f 0x4d21ccc34d0d69) (w 0x287c22341358c76 0xeae00e87a8874f 0x18a19cc3650671 0x42423243ad8b26))) (q (q (w 0xebe1b28bc68213 0x13521d9c001054d 0xd2c09243b584ee 0x187428f8b9c824b) (w 0xefe2c885930f5e 0x1eaa1e0c65f06f1 0x55c5b543c3803a 0xf5e279824087a7)) (q (w 0x177a1efc5f913a5 0x204a1f1c5b9149a 0x242a1f6c847000e 0xffe5bd88590a8e) (w 0xc9c58381fb067d 0x2a52020c2d70082 0x39401b433f8206 0xa26144803681cb)))) (q (q (q (w 0xda074c27b01d1 0x38401b40db81b6 0x100630d803681c3 0xda201c621006d) (w 0xab401b44118c3e 0x9c61388036855b 0xda0c4c189006d 0x9ec15741918322)) (q (w 0x106643e8036855f 0xda20dc98f006d 0x29f401b441f93be 0x10ce5d780368863) (w 0x2fe21eac3d5006d 0x9ec0f2443784f6 0x10f639d803683cb 0x11a221c27b1251))) (q (q (w 0xd401b404784f6 0x113e13d8b44806b 0x77222bc27b0e51 0x2e401b41dd84f6) (w 0xfe01f80368173 0xda163c27b058d 0x27401b42018402 0x46608c8036813b)) (q (w 0x1fa1d8c3b1006d 0x91c01b407f84f6 0x49613d8124806f 0x134a123c51f050d) (w 0x191c347885307ca 0x35c380828284f7 0xacc5268cd481af 0x327c61c85db199a))))) (q (q (q (q (w 0x189466e8887113a 0x102412842838c8e 0x124c53088b084a3 0x4d2143c593191e) (w 0x138428b8251130a 0x109c30e83a6826b 0xe9e2f1849e8567 0x15e41e382310d49)) (q (w 0x182c2328a230b82 0xdac31f84630c1e 0x8ec15f81468463 0xa2410a82d30d4a) (w 0xf7c29e86030c22 0x64412380430662 0x9a0a3c34f0822 0x9e2c9859b03ae))) (q (q (w 0x183c07184570a79 0x2cda0ebc4470892 0xe9210ac36d15de 0x85462380dd001a) (w 0xd1421388910bee 0x6a10ac245081e 0x6e1b6846b136e 0x8542138187016d)) (q (w 0x6a11dc0dd188e 0x17dc22383330206 0x311c06e800d0476 0xcca00dc215084e) (w 0x61c224834d001a 0x109c00d844b0bee 0x2fc24440dd842a 0x37400f84d90142)))) (q (q (q (w 0x112c2fb85f90706 0x6e21382150036 0x12cc2568253003d 0x303c18e401f8036) (w 0x79a050c445070e 0x84c050844d069a 0x22c128821109be 0x12cc2568427001a)) (q (w 0x84200dc01f0036 0x328200fc4af096e 0x3dc53c88d90fa6 0x2862b0817d0bfe) (w 0x144417a84c31016 0x204c0458251076e 0xa8c0ac89d50fd2 0x96443f40bf8a82))) (q (q (w 0x14443a083fb0ede 0x3762a082a302b2 0x16540d983b90bb1 0x204c19c880b0142) (w 0x15842a082a30fd2 0x2fc26e80dc8143 0x26b440b80a1036e 0x15f415585308143)) (q (w 0xd6422a82bd1232 0x102419c880b10e6 0xa8c31680dd036e 0x28426185610a82) (w 0x23428840bf901e 0x205c2c983030916 0x158405084c3017e 0x15041518159101e)))))) (q (q (q (q (q (w 0xa542f88ad2811b 0x209464187e48143 0x1f6205fc8171062 0xc4206ec7d70036) (w 0x13840f540f78162 0x68431a80a082fb 0x61e04386f48143 0x238c16d80ed1279)) (q (w 0x164c12e40ed8936 0x19a45b1866d0c96 0x79e33c85ac8367 0x7ae1d1840d00bd) (w 0x63c29e82190085 0x63e39782ae8087 0x1ee41d982db10d9 0x17c446d42138f56))) (q (q (w 0x5bc373827d1086 0x187400385ad0a7a 0xef40d481ec842b 0x32fc2f88b310602) (w 0x954664886d16be 0x85440f85b10a92 0x122c16c82850a42 0xc00382e4842b)) (q (w 0x10d41098215104e 0xd642af848b0c3a 0x10c0c78bad0746 0x37c19a861d0c1e) (w 0x15d41f8836907de 0x6bc1a58387071e 0x182c21386d904ea 0x79c1444003801a)))) (q (q (q (w 0x10c0018191006a 0xda406f8335175a 0x183c309861d0746 0x1b640068275070e) (w 0x273c50140038696 0x132403240358726 0x1eac3d683790a06 0xd44e88a028087)) (q (w 0x14f40a6816f0086 0x12e41e881210232 0x10cc07280370916 0x183c029861d0552) (w 0x1842148015035e 0x15d4213800306ee 0x9d41a58387071e 0xa9201ac6d9001a))) (q (q (w 0x53416c82af19c6 0x184c30284410242 0x109c1bb806100ae 0xd2c1c3838f0aea) (w 0xc01a800d04ea 0xaba032c1af0db2 0x16a43098605142e 0x18401a8065058e)) (q (w 0xc00a837700ae 0x6bc1c783870aea 0x10a4307834b0c3a 0x1b640068275084e) (w 0xc09e85fa8007 0xd636c8429001a 0x9fc3d385f11495 0x20ac41682e714ea))))) (q (q (q (q (w 0x128c4ad40578f5a 0xa1402b806585ce 0x63e2488a2a8233 0x211c3db83051085) (w 0x15d402282850232 0x49419b80c90abe 0x14c01a8c47175a 0x34001813d084e)) (q (w 0x5201ac6d90852 0x22041c583cb07ce 0x183c1a5861d0af6 0x1b6400682750852) (w 0x75c05e41198006 0x187400a820b0796 0x22ca092c4290c16 0xca43d5877102a2))) (q (q (w 0x4942058427000e 0xc09e834b006a 0x46436c8429001a 0x49600385fa806b) (w 0xaa42d881730fb1 0x4943d5881f104e 0x1eac2478770824b 0xbdc35680070652)) (q (w 0x15d4092869b0d4a 0x102c1f383e90716 0x10cc1e4801507d6 0xc09e8119006a) (w 0x182c214842704ea 0x1b641a5800d0c0a 0xa7c18287aa8007 0x28d420b8ac5000e)))) (q (q (q (w 0x5614283fb0792 0x1943bd84051805 0xd402b8830806b 0x541c383690416) (w 0x5614280450916 0xb54259871b0255 0x2dc0388a830696 0x187400181950db2)) (q (w 0x15e2058a24806b 0x1961c3805d1629 0x11f424080fb04dd 0x82c0ab80650bf6) (w 0x324029801500ae 0x15d45d3401580e2 0x82c23e85fa80af 0xdb41d78465070e))) (q (q (w 0x52032c0710206 0x50a00ac065031a 0x17423e8481023a 0x6bc1c585fb00c2) (w 0x106c00a857b0262 0x194038805712de 0x65436c80b7006a 0xd2c0018a830c3a)) (q (w 0x5625a83288007 0x2af201ac06106bd 0x1eda02bc4f70c06 0x1eb40a987a50086) (w 0x10e27c87b70946 0x17a02ec0f7054d 0x574071806b0122 0x10341d1878101be))))))) (q (q (q (q (q (q (w 0x16842cf816480bf 0xc843d7864908b6 0x1d7c334893b0cda 0x1ecc07e87a306f2) (w 0xf6400384f90f4a 0x6c3d5862900ba 0x1124245823d01d6 0x2ac01d803900be)) (q (w 0x103409081eb014a 0x6b201cc15d00be 0xde419086690c92 0xae40e4848b05ee) (w 0x1ecc01c80751632 0x1741ec80070f4a 0x2540ae801b0f56 0x1eac5d5805c8073))) (q (q (w 0xe601c87650036 0x41c274874102c5 0x6c3d5805d0072 0x130c4d687b080bf) (w 0x1aa464f850f077e 0x41c003805f0f72 0x1eac02e80390782 0x1eac02e83950036)) (q (w 0x114c02140398036 0x17601c87ad000e 0x1ee202fc4ed07ad 0x197c1bc886d0016) (w 0x1eac01c87ad0946 0xf745da403980ba 0x19a4324850700ee 0xce424340618946)))) (q (q (q (w 0x1743d580390f6e 0x17c51b880880cb 0x1edc51480650276 0x1743d584270072) (w 0x17636d855a8073 0x29cc61081a904e1 0xbdc01782ff00a2 0x76c0cc82250bda)) (q (w 0x17fc53c897f0d26 0x18b434387b30ace 0x144610405f8b62 0x3dc02f87aa80a3) (w 0x19601c87a9135a 0x1ae01c8b090f51 0x1a9c31d84e1046d 0xe43c080c30c2e))) (q (q (w 0x1de254890280e3 0x2eac3b284e10e81 0x1ee403880918f6e 0xf0c03587ad00ca) (w 0xe43d4806b0f5a 0x1ae18081fc80cb 0x1eb2038c1fb1209 0x10c3d640a59612)) (q (w 0x10e3d580c3003a 0x37e01c80ab8f52 0x29601c80a50f51 0x1cb457183470215) (w 0x9441ba8363070a 0x15d428f8781130a 0x2b8a071c36b0c7e 0x5e31f80171312))))) (q (q (q (q (w 0xfac01982bb082d 0xd3c572838b02f2 0xdbc0e983628067 0x147c00b80330e5a) (w 0xdac662863f0aea 0x38c052401781c6 0xce03287b101be 0x5c1b585750629)) (q (w 0xbdc178802e802f 0x16c4316868703ee 0xf8c60683a680cb 0x97a052c5b10c5a) (w 0x190c17840df81aa 0xbdc26180e3805e 0x18b434385b11722 0x3242a687648207))) (q (q (w 0x1ec40818032820f 0xd640324103802e 0x1a0c300860b08c6 0x1c7457d83a680cb) (w 0x42e37d868f03ee 0x149404f831907ba 0x1942c88b310bb2 0x114c26187b3197e)) (q (w 0x1962d882c90c5a 0x42e3168aa50215 0x18b4526821f074d 0x1ec403280328233) (w 0x40c3db8617002e 0x42c17b80e280cb 0x1a1c22984c30f66 0x2a1a071c5b10c5a)))) (q (q (q (w 0x13340f187ad02b6 0x33640f140e381c6 0x22421d410b87ba 0x5b438a85ef0872) (w 0x16c431684fb098e 0x1eb447682f48113 0x7fc43f83fb0112 0x114c3d287b30b3a)) (q (w 0xe43d485b10216 0xc043474089813e 0x2cc41de874908f2 0x38c052811907ba) (w 0x18b43d285b10112 0x1ec4019852100ca 0x5c0c68103002e 0x21fc4e0832480cb))) (q (q (w 0x1d9454387ad02aa 0x2261fd817904a2 0xfe2d282c7007d 0x2e6c01f80910d59) (w 0xd3c30783650422 0x10b42fe87810112 0x1943dc863b0c16 0xcc26180170f62)) (q (w 0x130c1a780891396 0x182c3dc863b0066 0x5c3d88065085a 0x5c51b8336802f) (w 0xcc2618781085e 0x10c03287b910d6 0xeaa00bc0390f52 0x13443140338072)))))) (q (q (q (q (q (w 0x17b45b1403f9222 0x35416c825e8087 0x1ecc11587a2809b 0x25142668a0b0f4a) (w 0x1960a980390f52 0xe43d4858f0552 0x14f406a81608113 0x1cb41e883cd0172)) (q (w 0x2bcc616860f0976 0x1ea408285c3045e 0x5c25e86170186 0x1ee44a284c30072) (w 0xe427c87a90112 0x41c23b408982a6 0xf743d1822b080a 0x30c4a285070112))) (q (q (w 0x1e943d984bd02a6 0x1ea427c80170916 0xcc3d640898072 0x268c00b40338112) (w 0x1ec07081468123 0x2443dc814b0e5a 0x1eac1cb8781055e 0x14241bc87b70066)) (q (w 0x5c04487ad0a1a 0x1ec47382a880f7 0x1ee3db80390f52 0x2443dc81590269) (w 0xcc3d580890f5a 0x1ee03d83790f6e 0x3e4396834f1395 0x7c120840908d6)))) (q (q (q (w 0x5c3c084b7095e 0x1eac04487ad072e 0xa2200bc07b0066 0x15f41ab40338192) (w 0xe8c00b80390462 0x5c3a6407b86ca 0xe422980aa8113 0xd6439b89168123)) (q (w 0x189c1c78c710676 0xe43d487b10afa 0x2241fd80170f5e 0x414032409f8102) (w 0xdac17984650f72 0x1d9458484c3013e 0x12740a98507080a 0x2443d580390f52))) (q (q (w 0x16c41f0812680cb 0x17c27781bd11ba 0x5c3d787b30a36 0x189404480910f56) (w 0x2261b581f280bf 0x1943d6805f0f62 0x56a04fc0910f56 0x53c3b281f3003e)) (q (w 0x2443d58781013e 0x90c3db80650f5a 0x1ecc3d280170f5e 0xde4474409f8c4a) (w 0x5e00b87af0f6e 0x2443d583eb00f5 0x944130850e80f7 0x1084353812900f6))))) (q (q (q (q (w 0x27c3dc84e1002e 0x2443d580650f5a 0x1ee27083da802f 0x26140a7805f0f61) (w 0x1ee420a82510eca 0x1ea425487b700f6 0x1eb400b848b0072 0x27e04887ab00ca)) (q (w 0x1d944d58111005d 0x11940ae80910f56 0x53402f87b106d6 0x1edc03d87b90a22) (w 0x122c01c87a90952 0x1eac03287ad002e 0x1eac271809f0122 0x5e03287ad0122))) (q (q (w 0x2dc2017c4af04c1 0x79433f40398192 0xdea02fc655121a 0x2544334406585b6) (w 0x206405888268123 0x1f5c00e87d8813f 0xdac08f40a58fb6 0x1dbc05887708157)) (q (w 0x1954353867a8173 0x252455d86a48187 0x3e615487d881c7 0x40e1e783cb070d) (w 0x1aec52380730e05 0x62400b4107819a 0x4662b980008217 0x5a08ec0031019)))) (q (q (q (w 0x2443fb406f80de 0x49600187dc8123 0x2442093cbbd016d 0x13b4612412b86b6) (w 0x743b7413189e6 0x330c490413d8ee2 0x1454242848b0636 0x14c20a1c14d07f6)) (q (w 0xc320a3c7d9000e 0x3dc1f6415181ee 0x44e270811282ab 0x772098c4e30261) (w 0x13c4118415d8b0e 0x43e006810e82c3 0xa6201fc62b007d 0xb6c19e41638b06))) (q (q (w 0x9e2c0802682db 0xa32041cb0f0105 0x190c0bf41798c8e 0x5d60ba8a3082ff) (w 0x7a20c4c59504d5 0x15dc00b418d8442 0x6562bd80168323 0x5a0d4c579002d)) (q (w 0x1e400b4085810a 0x6b6155801680f3 0x5a0d7c1b5002d 0xab400b418b8316) (w 0x5e0ec8016836b 0x15f20dec1c3037d 0x70c15741bf8386 0xce0b780328387)))))))) (q (q (q (q (q (q (w 0x2db20e9c0850715 0x17cc0ef41d7865a 0x2d820ecc27d01ce 0x76e32086a50aa2) (w 0x1bfa0eec00f0731 0x30653a89bf0182 0x15120efc08f0379 0x164c0c641e5892e)) (q (w 0xd8c57280b6831b 0x15d428f809707d6 0x25e1b5863f198a 0x63207ac0fb01e9) (w 0x3fc0f740fb8ae2 0x954193814d09ea 0x79e07d8828831b 0x17d40a684f50445))) (q (q (w 0xc1c47388310caa 0x29b452441ef8fb6 0x194456985af0be2 0x3920fec1a10c6a) (w 0xd444cf80c9126a 0x1fdc064835083ff 0x147c0c589528427 0x2ef404b418b8322)) (q (w 0x38210cc82b042b 0x258a10fc1210386 0x3160d080c50986 0x2032110c3bb17f5) (w 0x20c4154800311ce 0x762115c4530652 0xf142b881770002 0x191c16d8669160e)))) (q (q (q (w 0x8ac414422f8c52 0x20c40d682a9045e 0x1f6a115c4530652 0xca4418822b007a) (w 0x8fc0da422b88a6 0x1f6c17e82e10642 0x114c19488310552 0x2bf4095855a845f)) (q (w 0x162401f83210db6 0x4ae31482fd04ca 0x15cc08ec0010239 0x89448e88290463) (w 0x1f6c0d6823f0642 0x1fc411782db0256 0x114c1948831105a 0xb40158888845f))) (q (q (w 0x203400181e68057 0xe7c65b402d8232 0x20c20f3c249156a 0xb62298329005a) (w 0x92c241870f0c11 0x47211dc1d70b36 0x20b40eb823b0baa 0xca4418822f0456)) (q (w 0xfc02e411d88a6 0xa40c086e5010e 0x7ec370826516d2 0x20c416d882d0fe2) (w 0xb408e84530652 0x4cc0d9405d9052 0x20b41328b690052 0xb408e82db045e))))) (q (q (q (q (w 0x20c402e892d1052 0xb437084530652 0xb64148231036a 0x15b400081ff1019) (w 0x114c1948831005a 0x114c194883105c2 0x1760d08bea805b 0x1ec00f81411371)) (q (w 0x1ee09a84a7001a 0x22a049c09303bd 0x94208ec17109ce 0x4ce28b8513095a) (w 0x2da09ac58f0fad 0x1bda037c06f00f2 0x1e631e84f50626 0x1f620a0c02d1035))) (q (q (w 0x6aa0b8c7d70002 0x211a0c0c4f50626 0x32e40d3415d82ba 0x6ae17c839f030e) (w 0x41a0ebc1ad0fc9 0x17b42f48afd0472 0x323c1bf40d381a6 0x1fdc064806c820f)) (q (w 0x52c03781ad0fae 0x77e017823680db 0x1f6a115c5af1491 0x8be5ab81ad0b1e) (w 0x1bca118c0eb034d 0x1a9c03d423784b2 0x1ec47381d680f7 0x205a117c22f16ae)))) (q (q (q (w 0x7ec0d5423b85b6 0x54c3df86d10196 0xb643fb89050052 0x1fa440981ad0fae) (w 0x6ae1178811101a 0x6ac03d823b00d9 0x163c40d41ab845e 0x8ee2c78140845f)) (q (w 0x59c1c742418356 0x7820b3c12904a2 0x2140b3824391ce 0x59e00e881d032a) (w 0x1a9c094825111ad 0x59c03281e1032b 0x6ac120830f0ace 0x8244658b7080cb))) (q (q (w 0x99457e858d02a6 0x1fa440981ad0fae 0x2a741cf41679022 0xb643688b71065e) (w 0x202c0b3880c8413 0x15120b3c0650356 0x9642ef85e10b66 0xfec128813d08de)) (q (w 0x122c17c85110e82 0x113c07581b3168e 0xa4064815909d2 0x9942418b6915fa) (w 0x205c16d81ad0fae 0x20443f48813032a 0x159c0b381ab00ca 0x28a032c0651022)))))) (q (q (q (q (q (w 0x197c004828b000a 0x68a004c49b148e 0x12a403b82e101a6 0x193c1a985e080ef) (w 0xb8428e40a3991e 0x59e0a9818281a7 0x5c2032c0650369 0x213440d417190a2)) (q (w 0xd3c09341839056 0x6bc1b581a903a6 0x22fc04541ab853a 0x6a40428b0302c2) (w 0x8ec0b0c06506d6 0x10bc02a83368483 0xdac05589b906ea 0x2d5c0524055930a))) (q (q (w 0x90402a84f9035a 0x90600680650352 0x14ec2c8833b10ad 0x147c08584110a6e) (w 0x2c24139817a8217 0x27cc1458005093a 0x42e0c8810a848b 0x77a120c2410369)) (q (w 0x77a123c4e10d4e 0x18e435384010ca6 0x132428241df89c2 0x59c66d817b07fa) (w 0x9263eb817b82a6 0x202c3f48813035a 0x586120880d02c2 0xb6c036424b832a)))) (q (q (q (w 0x337a036c1610482 0x3bc66785eb01e2 0xb6c2c982c5133e 0x364020818681df) (w 0x2da401481b3026e 0x202c40982db0256 0x99440b8b6d0fd2 0x150416d812b01de)) (q (w 0x202c40b87e91026 0x6b43eb806500da 0x106120824b102e 0x6d2036c81302f5) (w 0x163c0f740418082 0x2c6058822f0082 0x163c3ed81810305 0x2c65ab80b10d5a))) (q (q (w 0x5244c980930d45 0x6608880790032 0x1194305835903f9 0x2ba03cc63b08ce) (w 0xc4c00c4093819e 0x1ec27087e502b2 0x6f200cc0b10082 0xd43528495046a)) (q (w 0x664738018806b 0x644bb80eb00f1 0x15ac31380b109c2 0xbdc44a40198082) (w 0x182c309803500f7 0x18ec5dd85c3020a 0x2d5c3ef40af89c2 0x10400c80af019f))))) (q (q (q (w 0x1ec4fc40198162 0x8cc0de407b8d4e 0x2c418b8242815f 0x2d5c00c81710032) (w 0x1a9c0be81388033 0x13d417580188163 0x3c60ed8a7281df 0x44628f85750375)) (q (w 0x10408c80ef045d 0x18e4274807a826f 0x4dc00c82430082 0x31f437b401981de) (w 0x1da449c80ff02ae 0x18ec34387db179e 0x6404e84010caa 0x1ee020857304aa))) (q (w 0x33240a682f70ded 0x3841e940ef9406 0x1e421783370eee 0x13d407f886b146e) (w 0x100432a800d179e 0x15cc154807b013a 0x9bc0410032 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,6980034645),(1,1876181),(2,1491011),(3,16980287575),(4,4612136431722143604768),(5,17114521813),(6,163),(8,127008694263955),(9,35666484901452295575085077),(10,1139532216122646624),(11,8560081975006121230376),(12,140201960316981),(13,15101255893),(14,15100207189),(15,9335065932723656384674),(16,127007888695421),(17,572008284127944752),(19,37782953514402599168942084),(21,37936842579973),(22,15033172055),(23,139103322218702),(25,9002857882560231677973),(26,347129557624267793372778191306316808634409),(27,123709353992244),(28,9999654962),(29,7674732831760427630725),(30,8523849783),(31,34088551882759),(32,17114497064),(33,563017579560869933),(35,9372085527150213128245),(38,6174711861),(39,17614340000019892293831591029203386408),(40,262464748901864310168371920935),(41,67),(42,9408884439714115543202),(43,1148548762098589886),(44,127557309071495),(46,35667370430758767011749929),(47,5192928284428498160185022963236917),(48,563003284164935712),(49,69827377856565),(50,140203169316904),(53,8523595823),(54,7821856384251098316855),(55,9799016488),(56,270246217769164845),(57,8389361709),(59,37782843041131779934666807),(60,631416523351308100938479624233),(61,5172583969057026186267116448686134),(62,1008923970584100949),(63,6715335501243961450549),(65,9445872500154435895382),(66,1122344),(67,1751958533391704108),(68,15503990999),(69,14631420108),(70,68917073707699979160289333),(72,604179122219355581139994992693),(73,50583239565331),(75,1144041314314805394),(76,14295408774),(77,69823015288879),(78,16912449588),(79,1144053407936053374),(80,3837386676580274069545),(81,20771378196851228430582132252265005100),(82,963886880704430134),(83,14966071381),(84,172881056532977998254357296043803621556250),(85,1148544913673740498),(87,1035919733113798697),(88,9408979014756534509728),(89,67103315809224227145515142),(90,572010484829118496),(91,9798992004),(92,1139528367697166352),(93,7342691439533838475398),(94,9335178530960543686844),(95,9297717512285738139702),(96,2150123605729158892121168644571140),(97,9408979022453854183644),(98,7932671965476793278505),(99,69827243204646),(103,1035927976699142197),(105,8389492821),(107,46733271146501),(108,51130982113313),(109,10000425012),(110,1013409977488539702),(111,50583239622709),(112,10000310324),(113,631424986976139913159822000214),(114,14295408692),(115,257522056647699677509469937670),(116,954845044417790005),(118,8560320643241886785589),(119,631424986976103888757224603689),(120,631424986422665533903313756338),(121,84024698282161779601981458),(122,1237124),(123,8322211925),(124,117653515976756),(125,959335446885081129),(128,69825498415159),(129,130305886830728),(131,20771378191899166337219185466365313068),(132,122060220711059),(133,69823915254531130474790952),(134,9335065932723589333078),(135,127008492937348),(136,139103724937421),(137,1148541615004549206),(139,572025878663045173),(140,5839167529),(141,8560302679977849061511),(142,9445746398265291145376),(143,1148541614467727558),(145,14430101639),(146,117110202990646),(147,127008022511748),(148,140204712927451),(149,32039744250527063038402607),(151,8388943889),(152,122609976574048),(153,1153045214564884640),(154,954863183070674997),(155,631418941535281516874417578069),(157,1139531666433941652),(158,1013427578130792464),(159,5704810549),(160,15034138720),(161,77379554490038381133307937),(163,139102583701558),(165,140202833797267),(168,8322211907),(170,8322375767),(173,123709823836305),(174,16912310325),(175,1182075622925584638699248678375628351238979588),(177,33551454981412405790564396),(178,17614218290707897049534109230584750124),(179,6510305367),(180,1153045213960839328),(181,69826370822199),(182,68726724927508),(185,572017632728244265),(186,2150150837085366486082543937691666),(188,572025880072126511),(189,477434892654231607),(191,68010194889089859217137797),(193,1035951073959608405),(194,77380587633871626778149073),(195,262473513798528459466831339524),(196,3837377673228705988649),(197,1040457422299242536),(198,9445881501853313105961),(199,262472608211071987804788867116),(200,128108608659496),(201,1108009218089869462),(202,17114833121),(203,4058752127205888040982),(207,139103523487844),(209,68725181480980),(210,105014568083478),(211,17614360195764928077464281604348329988),(212,15638257704),(213,127008962699304),(214,1499176),(215,127004801294376),(216,463926289976598566),(218,426024),(219,1139534415615606868),(220,14647106643980540108804),(223,128108541542441),(224,17614360247760827874246398087079804932),(225,12214247465),(226,51682885427219),(228,1013423728363749521),(231,55528894382125),(232,262463237818372261827529834502),(233,127556637982760),(234,6510051369),(235,138546787041320),(236,19608222558516474070673989311232548900),(238,8560325195777566638213),(239,77078356093389130331078708),(240,138552828133500),(241,57180980633648),(242,37782953672042881120419886),(243,122105861690090742459211814),(244,64379912048927321551708201),(245,68009715026025071334457476),(246,37480722248663321169739820),(248,139646432886824),(249,15101255878),(250,1576329145255452749),(251,572014334193483838),(255,959335447086800956),(256,123709756710964),(257,1148557008503054549),(258,69827377422389),(259,563003285440143392),(260,2150185511193899055353545326166022),(261,139103053717710),(262,876598),(263,4161085457),(264,981902929958592674),(265,64379912048927321551724597),(266,139653480751319),(268,9371977436918851616864),(269,1040453574143393942),(270,345767763258634889695437556463690940997638),(271,6715335501243156045865),(272,2555846082366163945044986089291842),(273,9408965503957450809504),(276,572025879267156034),(277,9408965499558934593647),(278,21104030009140724628202379155176013868),(280,25091328610893871687006314351854501892),(283,60480119644177),(284,3837386691972967055367),(285,123159664304181),(290,3911146642274007834656),(291,631425893670531651777519534242),(292,64079783531853069190594626),(294,3020234784),(296,15101280465),(299,486445940870553617),(301,9371909859826039488560),(303,414377898989232148),(305,1044962121102794887),(308,3837138962656239099909),(310,4685860351023115575332),(314,116009349562505),(315,68725852823612),(316,2150098843603716459575852614696964),(317,21104030026471885288900696440482316350),(320,574474001885821943895132921909),(321,38388006954238243437871170),(322,15436791927),(323,20771337627079354275789099880530952236),(327,572014334193360937),(329,34088551759894),(331,1139533865390080096),(333,8560320682276428357652),(335,139103657705574),(336,1112515566226948150),(337,1035944471051493460),(340,1499188),(344,123709823770769),(345,8449599697538193727694),(346,69825901027369),(347,1148555359436914863),(352,119859586490514),(353,463909248217456662),(360,29140078297108),(369,6510329873),(372,17047404663),(373,15503966423),(374,963886876879142965),(375,3557105681),(377,17114652887),(378,1013430876867526816),(388,3691372576),(389,1144038014773264510),(391,1035951623716372582),(395,140204712927415),(399,572024230804701231),(404,139103255052384),(405,1139528917520408738),(407,55528894382085),(412,1761487),(415,127008023158919),(416,3099395315891592929286),(417,1459221259950268420),(420,55529297059881),(424,7858979576871576707132),(430,140203236384913),(432,1468220762757849094),(441,572025879132758064),(446,14905446623357610328096),(448,68723637919785),(452,38387748699819012279222310),(457,56628540153892),(459,125909182636167),(461,876585),(462,562979093835259945),(463,1819512527802261548),(464,9335034403677772824780),(468,468412297619251205),(470,69827377799221),(472,963852242866847796),(474,105785658358789363949223996),(489,82473305383045),(490,81922609545268),(506,131406069620886),(507,9371959419221404950654),(508,1071983719807049873),(511,38387195238944507204976679),(512,16980549684),(513,16443416628),(520,16443547700),(524,9408979012007419551796),(527,8117526748222268145716),(528,1148557009174143191),(529,12819111984),(530,4685968444013792444464),(536,134698496589876),(539,116558232870965),(542,1044961022799028276),(545,105016045436981),(551,819743103179194421),(552,9445872501804441968788),(556,69827176546359),(562,122060220711062),(571,52232909922324),(577,68723168157732),(583,53330475032593),(586,9408695262138332397718),(594,70126220505421030774784055),(595,1148557008301646014),(616,1130521714037350462),(619,311992929939422362203222278210),(664,1139528367697477686),(673,70126220825214540153864254),(674,37782953658532082238308398),(678,14429618321),(709,2393537278867217863065048172249092),(737,122060220809399),(740,139654017630414),(750,135254628819094),(762,3557105696),(807,59380607868976),(823,69826370789398),(841,69826371108926),(849,113260906021007),(857,1769950938648330244),(861,1823994134176776196),(862,17181712591),(866,3318025),(867,3350793),(872,6510067772),(887,262474118076966323544475885574),(891,631424986976103888759909777558),(893,1769972931565568044),(895,1783483730447679532),(897,1819512527466643500),(902,59380607877161),(903,38085074311363111413989420),(907,3318085),(908,66498778860209895488528425),(913,3318087),(917,14610298737421724516418),(922,3318097),(926,3318111),(928,123709958094993),(945,3837377668281373466665),(950,9335065928322052685958),(956,604184865318429859854844076052),(966,69827176611887),(991,3557163040),(1019,32989040254996),(1022,1148557009039925461),(1026,125359358812256),(1062,6912925781),(1064,126456051867702),(1078,69827377725500),(1079,116558367064148),(1084,9408979022453115945148),(1090,127008023134358),(1093,135255031472338),(1095,53332018757652),(1096,1099002018432434381),(1099,69827176415287),(1102,69827377872958),(1103,15436906601),(1105,6509994025),(1109,1143996227424780340),(1111,69825901232176),(1116,17282012711237326575327518455906025508),(1117,117653515960360),(1119,127557107761288),(1121,69825498374192),(1127,572022030372397118),(1129,382843355748802580),(1130,1148557008301629628),(1132,69825901346878),(1134,69825901404230),(1136,10134519894),(1138,69827377766453),(1139,8389304373),(1141,87970997764241),(1144,69822679760934),(1154,32989040255012),(1155,9740317738225044078596),(1161,69822679785510),(1164,69822679785494),(1170,633901773896676366566932840608),(1173,1026920778988101686),(1174,68723033899040),(1175,8389607469),(1181,68725651431484),(1183,55528894308390),(1184,463901001410486280),(1186,53332622876704),(1194,68727664844892),(1195,122060220833975),(1197,563000534983155732),(1201,572008833883758630),(1218,127008694296791),(1225,1130507972356915350),(1230,1153045214095081632),(1235,69827377741886),(1239,9999671349),(1244,1148541614467629206),(1246,1148541614467727510),(1247,55528894308372),(1249,56631627399206),(1250,1071978770998018193),(1252,1144040764491153513),(1255,138550679412790),(1256,138553900974141),(1258,123709823770784),(1260,139653278580841),(1261,125356540239926),(1262,138553766936681),(1264,9408979013657022865618),(1267,454896551270432809),(1269,563005482785480745),(1277,131398888128560),(1280,463926292258414633),(1281,4026867744),(1284,53332421550148),(1287,32989308690452),(1294,507587455961990950708201242668),(1296,35667149065325183895003177),(1297,1148545463832297679),(1300,139102516822221),(1312,8389484636),(1313,5704687666),(1315,8389361723),(1316,9408965508355497582782),(1319,1031441426817859781),(1324,4685941425713019543593),(1327,68725651120160),(1337,968378385771675814),(1338,29140078370836),(1340,8523595835),(1341,2576158205552002953836697349160966),(1344,4353900032388327727111),(1355,68723637919776),(1360,8264816966336288038953),(1377,1044962121573073032),(1379,68725987065888),(1380,8523849825),(1382,1004420928631717972),(1383,1819512527265275936),(1389,8388976672),(1390,127008492937366),(1395,3837386668332997222436),(1402,9003002016997144002708),(1406,56628540227631),(1410,42374132388109497791028127430919815206),(1418,66800826099900788803485832),(1422,1139534415078654100),(1429,14429511775),(1433,549707644132965457773498335366),(1443,34088551882774),(1444,69823015346224),(1445,68726255165481),(1446,68725986992195),(1448,5963320608758734235036160794886150),(1451,5704704053),(1454,563017029805056045),(1455,60480119504937),(1460,68723168157716),(1464,3557179412),(1472,1139534415078768788),(1474,1108003719927685270),(1475,10067542161),(1476,1098995421161300116),(1479,507921),(1484,130307430326444),(1487,69218862368687170989236274),(1489,139102651064525),(1493,1024017),(1498,8389402718),(1502,15503909011),(1506,12818587708),(1511,9335178535351274446865),(1536,14315123789751604518916),(1538,17047142519),(1539,14362787959),(1542,57179973738535),(1553,572017631654699070),(1558,122060220588179),(1559,454892702778335252),(1561,17047535735),(1563,999917325514866823),(1568,68725181481013),(1571,14765695109),(1585,81917643251765),(1590,8389115952),(1601,123709488275639),(1615,69827377856572),(1632,32947065962167475334619174),(1634,130857387729111),(1636,4161241129),(1643,8389115949),(1645,6510190624),(1647,262474118076930293647676858374),(1650,1819524075560099884)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2749055 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x20ac27a80ff00f1 0x15cc154807b026e 0x176a03dc0190082 0x1ea09bc2791982) (w 0xbdc115407b85e6 0x4e60d08293032e 0x11da0b0c64f080d 0x1c3c11281c70066)) (q (w 0x19144aa800909ae 0xf7434f85f90c1a 0x141c16482f70986 0x81c50183250a06) (w 0x18ec229868715b6 0x291c5208b4d04aa 0x28a004c49b0ae6 0x16d40128033804e))) (q (q (w 0x95402e83931282 0x22051c57319ae 0x1ec32f86ad02a6 0x10e2004c0410032) (w 0xb3c01941718676 0x15cc501830905be 0xb3c051403384aa 0x2c12051c6271992)) (q (w 0x63401381f9020e 0xbdc18d82f905fa 0x250401280330146 0xaa43ed81a10726) (w 0x197c31d86ad04aa 0x20ac2b9882d0fe2 0x2403d80410032 0x6942ae400985d6)))) (q (q (q (w 0x183c305863b1492 0x2627a800880f7 0x77c25384230161 0x1d43b44107813a) (w 0x30dc090812f016e 0x3fc4e781a30192 0x954083865f02b2 0x52c2708041001a)) (q (w 0x1d600c80090552 0x47a058c1df0161 0xb0c09c83590c16 0x138403c80eb09c2) (w 0x274430580ee820f 0x138431d8079137a 0x2cca03cc57301fe 0x182c21682c1056e))) (q (q (w 0x3fc1e980b306e2 0x3c07081f31116 0x18ec0208079021e 0x2c403a814b09c2) (w 0x56400c800d0012 0x182c01a40098012 0x138431d89bd1372 0x10408c80f8801f)) (q (w 0x19b201ac0090032 0x291c18d82fd004e 0x9424d80330146 0x9e1c982551282) (w 0x1a41a1804b1385 0x2b3c50486c50e2e 0x6840a98cdb048a 0xe4c12a8941004a))))) (q (q (q (q (w 0x15cc32a8bcf1042 0x78420081191036 0x20843f68019004e 0xd408c80091036) (w 0x464004881f0082 0x23845c340278082 0x46428f8575087a 0x33409b83428067)) (q (w 0x1c5c16681630752 0x280c1928a0908ee 0x336c122824d159e 0x1fb403e81e302a6) (w 0x15cc08c881b1042 0x10401a800904aa 0x20a013c0270a82 0x9c0ac81e10d4e))) (q (q (w 0x1a602080090232 0x4f406480331039 0x2eac0d1881f0b26 0x1a4170807701a6) (w 0xd441087ed0032 0x46400480270ae6 0x75440640098082 0xaa416c80410012)) (q (w 0x9e00487d70033 0x18ec21083f5048d 0xbdc078800e8067 0x184c01988170702) (w 0x4142e1860b0bfa 0x9c270800d0552 0x3e00480410fae 0x9e0a985f50081)))) (q (q (q (w 0xc9417b8add0ded 0x3fc3438acd0c76 0x19545e7876f02ae 0x2402082550ae6) (w 0x9c218881702a6 0x752013c009101a 0x2034020802705c2 0xa2c0e140278012)) (q (w 0x2042019c00f0082 0x77c2d782f700ba 0x3440b8421094e 0x3c31580090ae6) (w 0xce01980270082 0x1ec2c9825513f5 0x26e42ba80eb101e 0x20441b580550156))) (q (q (w 0x13842b9800d020e 0x240078033004e 0x64124400f8082 0x203440587e91026) (w 0x65400cc009001e 0x2ba013c009102e 0x524111899300b6 0x2ec1c6403381fa)) (q (w 0x15d45c38081071e 0x5140a4808f082a 0x1dbc27480fd0066 0x53440782f71756) (w 0x344968b4b0702 0x1f5c0208019004e 0x78c0b240358012 0x1cf40e281f504ee)))))) (q (q (q (q (q (w 0x4ac17c839f02ea 0x15cc16d83810906 0x1a1c01a8265073a 0x9c27c87e91026) (w 0x24007880b0032 0xaa402082550082 0x19b4110845a806b 0x17ac324870d0c9e)) (q (w 0x95416f892f0b36 0x104097802680ab 0x6e413481ca80b7 0x78c1da405d8522) (w 0x24ec245874080d3 0x174170806908b6 0x204c1cf86ff0e7a 0x95431484f90ae6))) (q (q (w 0x3c405802709d2 0x6434380410fd2 0xbf417c805b0ede 0x16e00480350fae) (w 0x19b402e83bb0e55 0x154324870d0c9e 0x16c16f892f0b36 0x18a427c85731026)) (q (w 0x9c01a87d704aa 0x1fa4007880b0032 0x31b434380410012 0x26020802704aa) (w 0x3002007c33b0535 0x79c1be4019810e 0xd60bb81d8804f 0x182005c00b0011)))) (q (q (q (w 0x5b2020c15305c2 0x3945c440558192 0x206202dc403084e 0x1164106405d893a) (w 0x1aca030c5870b06 0x4c36b843f0056 0x994029803f01e6 0x1a2c11b402b8126)) (q (w 0x22a034c2e3091e 0xaca03ac40d0826 0x8b203bc4d909be 0x177404540798b72) (w 0x1f6285838e80f7 0x842041c00d0ed9 0x3457a4087801a 0x24e0068274811f))) (q (q (w 0x107a051c00d0655 0x3400f40ab801a 0x32c068858a801b 0x1aa44ce401f84ca) (w 0x1dc259808a815f 0x354447407789be 0x2ee16c81008163 0x20ea066cc831051)) (q (w 0x70436840d18006 0x3c46940d38196 0xfc66f400f85b6 0x3be14f884281c3) (w 0x152a078c63f0541 0x207a028c54900a2 0x1f9a079c8450016 0x2092080c7d90016))))) (q (q (q (q (w 0x20ca083c84f0016 0x283a08fc81b0016 0x2c425412f8596 0x51c3f241379042) (w 0xb5c0388b488273 0x1ddc662877480e3 0x5842f041458ee2 0x10bc037414783da)) (q (w 0x9442718463071a 0xdac0d4863f130a 0xbfc07089128297 0x26141288ac281c3) (w 0x20f4005881c82c3 0x664261854282c7 0x59617f89130502 0x15e51185c100ad))) (q (q (w 0x27a0b6c1551041 0xc041c441758012 0x15ac31385bd033a 0x2d442dd836082fb) (w 0x1bc4381872300a2 0x6c40c40518df6 0x17a00dc00b1066 0x44c44886050886)) (q (w 0x1a9c10b82510a1e 0x209c06188790252 0xca40038619002a 0x47202fc01b02ea) (w 0x2062061c13302d2 0x10c5ae41138012 0x25e00880968087 0x13cc0918109016d)))) (q (q (q (w 0x12c4105834d010e 0x1864213813b089a 0x164c02a8350810f 0x2e8c043405585b6) (w 0x4403781208213 0x1da008c0ff02b2 0x1de0c5810f09b2 0x8742aa85af02d5)) (q (w 0x1c4489803f0332 0x2140b0410f85fe 0x15b42af8805103a 0x48e5ab880a823b) (w 0x4a60d687d90006 0x47608e81ab023a 0xc40881ad019d 0x33e08e856d106a))) (q (q (w 0x994029801f16e1 0x4200fc2ff007e 0x7c3ef40118192 0x2c61980f3035a) (w 0x6b400f87d8807f 0x1254080411d8c4a 0x1fdc22181af022a 0x85c0648099124a)) (q (w 0x5430c86130592 0x19544f088d508a2 0x15441287fd0d4e 0x4744138009103a) (w 0x56067881f0282 0x33e00a814b007d 0x59208acb571031 0x6b43ed836b0352))))))) (q (q (q (q (q (q (w 0x33c08f882b002a 0x33e0d687d8802b 0x3a08ec1290029 0x4fa007c1910022) (w 0x185c16c80d50ef2 0x6443eb800f0fca 0x43c03b851f035a 0x18fc0c8800b00c2)) (q (w 0xfc00a811d0a3e 0x2d5c080400f823a 0x1dc40c81ad0023 0x474005800f01e6) (w 0x6ac415400f802a 0x3e00a800f0282 0x81400ac04703c1 0x327c0d6892a807f))) (q (q (w 0x3c00381d705b6 0x130c0ac8516808f 0x244c606806b07f6 0x277441d8155009e) (w 0x1aa402382ff040a 0xb4003868700a6 0xeb400a4047801e 0x203c007868708a6)) (q (w 0x3c016801d008e 0x311c1a6807c802b 0x1f744ed8054808f 0x482027c4530272) (w 0x11c07a82d918c6 0x56404281a90186 0x5408981ad009e 0xc007802d003a)))) (q (q (q (w 0x11e0d680a4802b 0x11c004803f1031 0x114c016801d002a 0x227c1094015801e) (w 0xb418781ad0fbe 0x3c22980ef05b6 0x57a01fc015106a 0x122c325814f14be)) (q (w 0x2b4215844b0122 0x48403f806f0eee 0x3241aa815901ea 0x4ac5b48b9f0052) (w 0x6b43ef82650906 0xb6c01f85210c3a 0xc3c077883f00a6 0x3c0168453002a))) (q (q (w 0x74c1a68126802b 0xfe0d4836b067e 0x55c03f4047819e 0x10409c406b8ed2) (w 0x54023805308a6 0x86a023c1ad0a82 0x2ec00a406f884e 0x1dc203bc0470a82)) (q (w 0x1fdc12c80c9170e 0x82c62388e10f7e 0x2f1416c882700ae 0x150400a82d902a6) (w 0x15e01f81a9008e 0x209416d856d0425 0xfc001881d00ae 0x14c0bd403f808e))))) (q (q (q (q (w 0x150402bc01502ba 0x1dc01f8007008e 0x407689d8807f 0x8140048819104e) (w 0x8f41138424808f 0x5bc097801701c2 0x202c13680130056 0x1c447884a50332)) (q (w 0x7840b6809f05fe 0x5404281a9008e 0x99401f80090a82 0x2c440c40138c56) (w 0xdac0e9833b0012 0x5401f80130352 0xdac0b240178a82 0x4e00981a9002e))) (q (q (w 0x4c0d681170fad 0x562a08015007e 0xfc009800903e1 0xfc00a81e0802f) (w 0x6b42984015802e 0x5601f8013002a 0x5e07f833900f5 0x2140d4836b117e)) (q (w 0x1504009801501e2 0x10c52382308027 0x14c0a680d9089e 0xb6c3fb80cb0516) (w 0x2a5c0fd81c0802b 0xa40658015064e 0x26bc3fb890502ba 0x15c16d826500a6)))) (q (q (q (w 0xcbc0694015800e 0x73c02982d916e2 0x7045a3402b84ca 0x1fdc075832f0196) (w 0x5040ac82d9089e 0x3444d781cf0056 0x14c02b801502da 0x5600382650516)) (q (w 0xc0b1856300a9 0xfe009801501e6 0x9940e780530411 0x10d401f882500be) (w 0x158c28d82391042 0x3cc132800302c6 0x13c00ac013002a 0x4e201fc1ad0006))) (q (q (w 0xfc0674043835a 0x1aa40614015802a 0x504003868702b2 0x113a01fc01511ca) (w 0xac075814102b2 0x3440b689af1232 0xfc07780070272 0xae0d680150026)) (q (w 0xf1423884fd04f5 0xc8c64f886d134e 0xbfc16d882100a6 0x4c1428015019e) (w 0xa1400f403f8056 0x10c009802b002a 0x21344224015807e 0x4c00a80651032)))))) (q (q (q (q (q (w 0x29201fc8e50057 0xac00a803f040a 0x132c1ff8962807f 0x11540fb404785fe) (w 0xe4227404f91b2 0x564132891901d6 0x3bc09c80470652 0x54009803f03c2)) (q (w 0xbb2015c1ad0056 0x48a01cc02b002a 0xe402180150056 0x61c54086ba802b) (w 0xbe40fd8703034e 0x54c36880cb064e 0x99457e884b00a6 0x24143fb8029108a))) (q (q (w 0x4c0058c3305b2 0x6c00a84530202 0x2394014c015086a 0x2c619801e8057) (w 0x114c014801f8026 0x3240354039802a 0x14201fc2d1049e 0x21c28d8099008a)) (q (w 0xbec01f81251452 0x54c36883270602 0x1f7c3f280ff05b2 0x114c030802b0072) (w 0x109c009800b1866 0x1f6a015c029002a 0x114c00f403981ba 0xac01c801f802a)))) (q (q (q (w 0xa421a801508a6 0xa400f81348053 0x4600888188057 0x5400584530056) (w 0x964457402b8052 0x1d04288876907f6 0x7cc0ac84e3001a 0x543ed8453001e)) (q (w 0x44015801f0fca 0x5422980290016 0x81447387d6803f 0xa4008801f0052) (w 0x4600a800b08a6 0x542298567001d 0x4c42880110176 0xc08a400f8022))) (q (q (w 0x4400781011392 0x5400584530026 0x460e1800f835a 0x2fa009c8a3001d) (w 0xc05180cd01f6 0xa2c229800f086a 0x414550800e802b 0x4440be882a803f)) (q (w 0x20c406b88290182 0x239c16c813f137e 0x203400f80c9025e 0x190c00b83b7002a) (w 0x3c008828b041a 0x8fc04d40158026 0x2b1c083401f801e 0x17406f40298c32))))) (q (q (q (q (w 0x17412f402b9032 0xa45c440399032 0x255c5c284c30116 0x4143218453084e) (w 0x20cc0a982d90056 0x41400a85dd0016 0x742014c0110c86 0x3c0298099008a)) (q (w 0xb64064828b041a 0x3240a982d90072 0x2c00a88330052 0x1aa428940158022) (w 0x3a014c4e30016 0x13440b402b85de 0x320c014848b10da 0x540ac82d90022))) (q (q (w 0x56404981208053 0x138c2e180ff185a 0x29cc1f986a28073 0x30b405982c10292) (w 0x2c5404a802e807f 0xc401f817f00ea 0x184c01c843701d2 0x320c61685c30326)) (q (w 0x7cc01480110c86 0x54271815901fe 0xbc4ad81068053 0xfdc58a848b012a) (w 0x3a401f803102fe 0x64c30980c9086e 0x320c61685c30072 0xa416c80110c86)))) (q (q (q (w 0x7cc07f815909c6 0x5600a800b08a6 0x20f2014c573001d 0x4c0a040318006) (w 0x293c5c04013802a 0x11453d4039963a 0x67c01c80c90132 0xac3b882b10e32)) (q (w 0x208400780530c4a 0xb644058825096a 0x209a01cc0150026 0x440098039062e) (w 0x8ec009c015104a 0xedc1d04039802a 0x13e43a0814709ba 0x43401fc0150172))) (q (q (w 0x339407e81c90e6a 0x332400f80b905ee 0xac13389bf14ea 0x95452180d505b2) (w 0x4c21a81750072 0x2084008800f104a 0xc40e4013802a 0xb9c00a800f13d6)) (q (w 0x310440540398026 0x5400982e70072 0x17c413388b88027 0x5dc01a89e70722) (w 0x1043df80d1047e 0x14c0b382d902a6 0x1c00786290002 0xd600a81410026)))))))) (q (q (q (q (q (q (q (w 0x6240e680490681 0x95449f89bf0ec6 0x5dc009800105b2 0x4c00380d1001e) (w 0xdcc17d81e48073 0x14c031886d02f2 0x4c314838105ce 0xca021c00f04aa)) (q (w 0x10c01884e90042 0xe0450182f7029a 0xb9c01a81e90022 0x140a010c00f0072) (w 0x7c12680b5031e 0x204c02982d902a6 0x540a084cb14f2 0x840048819001e))) (q (q (w 0xfa018c0130002 0xbc53a87030e6a 0x3f45c381c90192 0x7c66482f705f6) (w 0x5401582d90172 0x204c00488190022 0x4c0008021102e 0x1484018800f04aa)) (q (w 0x1e342f68c2e802b 0x23409086ef0192 0x18a4008828b01fa 0x204c0048819001e) (w 0x840098001101e 0xd240c480e705ae 0x5dc0e6804900ce 0x54407893f04aa)))) (q (q (q (w 0x40108159001e 0x206402180310026 0x4c00080210012 0xbfc062400f8052) (w 0x4e12a88c28023 0x3e200ac00f0369 0x3c154401f801e 0xa62a2870c8043)) (q (w 0xc92015c56b15cd 0x940a9824d0032 0x3cc12a83931282 0x148410a839b0026) (w 0x5400780030012 0xbc0098826805f 0xbe0018009002a 0x2dc0a98b2b1289))) (q (q (w 0x23ac040821f01b6 0x1da4007815701fe 0x7c2b9803180d2 0xc01787d70202) (w 0x4643eb402f802a 0x4c08c88188067 0x2401780150066 0x3c06d402f8006)) (q (w 0xd600784028067 0x106201cc00f0821 0x3c45d403f801e 0x116007843c8087) (w 0x272023c00f1155 0x3c1d84049801e 0xde0078036809b 0xf52028c00f0401))))) (q (q (q (q (w 0x3c0554055801e 0x17600780e480af 0x6202fc00f0215 0x3c02d4019801e) (w 0x8e17f8022801f 0x17a02dc011023d 0x16c10c405f8952 0x1a1c00a8453005e)) (q (w 0x203402f818280b7 0xc02d829703c2 0x16c40d8119005e 0x16e0178003101a) (w 0x17e40882a302e5 0x1724107815b0289 0x440f98339001a 0x114c343852105fe))) (q (q (w 0x4602d8049002a 0x18c40cd80c7063d 0x25c008406385fe 0x4601e805b0d0e) (w 0x10545c3826300a9 0x154107813c80ab 0x147c2ba804510de 0x5402d82ff00be)) (q (w 0x2e1a02ac0030022 0x2e420a8263009a 0x11417f88e1041e 0x147c2ba800303c2) (w 0x542b9828f103e 0x4402d8055003a 0x14d420e8170808b 0x1e433285910a8a)))) (q (q (q (w 0x22741b98cd7059e 0x147c2ba80450c8e 0xa3c0318cc9103e 0x7441082ff04aa) (w 0x1401c857300aa 0x4600a801100b6 0x209a01cc4e707f1 0x7441940458012)) (q (w 0xb408f404d8012 0x48401980b680ab 0x3fc0338159043e 0x25c1cb80f31282) (w 0x95400180110012 0xbc0088055002a 0xcc004830a8067 0xc008802f00aa))) (q (q (w 0x44089802f009a 0x3405740118006 0xfec0f9815905ea 0x25c3ef85b116be) (w 0xc00481010ae6 0x443ed801508a6 0xbc00880a5005e 0x122001c0210006)) (q (w 0x17408440119592 0x20aa008c011005f 0x1bc1ac857114b2 0x3fc0988465002a) (w 0x3e0018829001e 0x52019c0410091 0x443eb80418026 0x1f6400980428023)))))) (q (q (q (q (q (w 0x3c40d40118022 0x8400887db101a 0x276c0188014801f 0x46001800f0082) (w 0x40c114867d0091 0x5c26885fd0126 0x20a45de836b110a 0xb2400180ff0c7e)) (q (w 0x541478cc91056 0x443ed880505fe 0x1a1c355800500c2 0x912008c0210006) (w 0xbfc467882102a6 0x206c007868705d2 0x3e008801f0022 0x1b400780070091))) (q (q (w 0x3c07b828b000a 0xc0cf883a8023 0x5e01081388027 0x4600784530022) (w 0x4400784cb1769 0x20a007c00f005a 0x2e3c3bb40118132 0x7cc044800d02b6)) (q (w 0x16dc50e400d801e 0x225c349808b0c9a 0x14444ea84c309ba 0x7aa00fc2ff001e) (w 0xd9c04a83870076 0x20420a801f021a 0x83c16e82cd0ee2 0x208440f806304b6)))) (q (q (q (w 0x5412a82b5001a 0x124029868702b2 0x1f7a006c00f05fe 0x7cc1ac88dd0112) (w 0x3c00687dd0fb2 0xb601e800d8006 0x16dc16782df050d 0x15b41418c9f0b72)) (q (w 0x8343ee892b01ba 0x14c0168003001e 0x13a006c021001a 0x15b4006866f05fe) (w 0x3422980130b62 0xb60068453002e 0x2e400f8039036d 0x16bc10782dd059a))) (q (q (w 0x54438685db07f6 0x1c01680ef02aa 0x54664806304aa 0x3c0248159003a) (w 0x3422980130ada 0x16dc611401d85fe 0x4b4054401f801a 0x165c2ca8023059a)) (q (w 0x18c6648325003a 0xbfc00f801504aa 0x114c009815502a2 0x342298017001a) (w 0xb3c0a180288027 0x130c2678cc9064a 0x22744d383730b72 0xbfc00a857304aa))))) (q (q (q (q (w 0x197c354800d001e 0x327a006c6870026 0x14006892b139e 0x8400180130cbe) (w 0xca007c113001b 0x2eac3be4013800e 0x34017854d0092 0x5c0bd8826802f)) (q (w 0x1f9c006884b008e 0x5e00680051066 0x1c8c3638907004d 0x9402583610e4a) (w 0x6c44a08a211402 0x58c09b81a10056 0x76001800d002a 0x16442d780bd01c5))) (q (q (w 0x5432a8257046e 0x55c105808e803f 0xbdc00f877106ba 0x54c19383250592) (w 0x15cc01a82550092 0x5431c800b00ba 0x8e17081fe803f 0x58c00e80f3003e)) (q (w 0x301c2b982550202 0xc00680150016 0x5c00280550026 0x15cc00a4005801a) (w 0x44c01080048017 0x1aa435e4005801a 0x14401b80070116 0x1427c801b104e)))) (q (q (q (w 0x2e6402c4007801a 0x4432a803f030a 0xd435384b50ffa 0x1cc00c40118006) (w 0x15c4e180a10916 0x7741c6811b06b2 0x25041c98067004a 0x6fc12a800b0342)) (q (w 0x94401b839b0a82 0x4e001801500a2 0x4c3ee89cf06a1 0x6fc008800b00ba) (w 0x12400a80030a82 0x542a081bf0022 0x6c00380210006 0x46006800509f2))) (q (q (w 0x1dd2009c0030405 0xd9c2e08bab138a 0x13940118003106a 0x2c02880370116) (w 0x4400280130092 0x10d4002c00f000e 0x3fc0538adc800f 0x301412a801d01e6)) (q (w 0x20f42b880010202 0xc00a800d000a 0x4022811f0042 0x1c002883d0ae2) (w 0x2e0018015001a 0x2241ac8a211089 0x3400a883d03e6 0x408080450006))))))) (w 0x3441e8571180a 0x1c0028003002a 0x1c004800b0042 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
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
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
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
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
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
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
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
  have u96 := (R u32 Z1606 32)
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
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2749055 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4094,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1081 21),(R u56 Z2025 56),(R u121 Z2935 121)⟩,⟨(R u100 (R u76 Z185 76) 100),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u101 Z2311 101),Z3208⟩,⟨(R u76 Z546 76),(R u32 Z1562 32),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3522⟩,⟨Z906,(R u100 Z1854 100),(R u37 (R u21 Z2710 21) 37),Z3982⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4127,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1131 21),(R u57 Z2076 57),(R u121 Z2982 121)⟩,⟨Z386,Z1381,(R u14 Z2344 14),Z3261⟩,⟨(R (R u76 Z613 76) u108 108),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2541,Z3647⟩,⟨Z945,(R u37 (R Z1888 u5 5) 37),Z2771,Z4017⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4149,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1188,Z2150,(R u121 Z3040 121)⟩,⟨(R u65 Z446 65),(R u85 Z1487 85),(R Z2381 u78 78),Z3328⟩,⟨(R u79 Z756 79),(R Z1734 u36 36),Z2594,Z3757⟩,⟨Z988,(R u37 Z1911 37),Z2849,Z4039⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1232 u96 96) u120 120),Z2207,Z3166⟩,⟨(R u76 Z499 76),(R u32 (R u14 Z1516 14) 32),Z2414,Z3445⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1787 u36 36),(R u56 Z2648 56),Z3872⟩,⟨(R u21 Z1057 21),(R u37 Z1969 37),(R (R (R u56 Z2885 56) u64 64) u184 184),Z4059⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4102,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u85 Z1104 85),(R u100 Z2042 100),(R u121 Z2939 121)⟩,⟨(R Z270 u5 5),Z1339,Z2325,Z3227⟩,⟨(R u79 Z551 79),(R u79 Z1591 79),Z2464,Z3559⟩,⟨Z924,(R u100 Z1867 100),(R u101 (R u85 Z2736 85) 101),Z3989⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4133,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1144 21),(R u121 Z2096 121),(R u60 (R u57 Z3002 57) 60)⟩,⟨Z403,(R u92 (R u76 Z1423 76) 92),(R u14 Z2348 14),(R (R (R Z3312 u96 96) u120 120) u124 124)⟩,⟨(R u79 Z660 79),Z1659,Z2560,Z3663⟩,⟨Z957,(R u101 Z1892 101),Z2798,Z4023⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4159,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u32 Z1193 32),(R Z2165 u108 108),(R u57 Z3111 57)⟩,⟨Z459,Z1500,Z2387,Z3372⟩,⟨(R u79 Z775 79),(R u100 Z1751 100),(R Z2615 u179 179),Z3816⟩,⟨(R (R Z1013 u28 28) u148 148),(R u101 Z1933 101),(R Z2853 u120 120),Z4043⟩⟩,⟨⟨(R (R Z163 u12 12) u36 36),(R u57 Z1245 57),(R Z2220 u108 108),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R Z510 u78 78),(R u14 Z1520 14),(R u79 Z2418 79),Z3491⟩,⟨(R u85 (R u65 Z868 65) 85),(R u100 Z1798 100),(R u56 Z2654 56),Z3902⟩,⟨(R u85 Z1062 85),(R u101 Z1986 101),(R u57 Z2923 57),Z4081⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4117,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1108 85),(R u100 Z2050 100),(R u121 Z2943 121)⟩,⟨Z333,Z1358,(R u14 Z2333 14),(R (R Z3234 u64 64) u191 191)⟩,⟨(R u79 Z557 79),Z1597,(R Z2483 u108 108),Z3613⟩,⟨Z929,(R u37 Z1873 37),Z2753,Z3998⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4139,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1166 85),(R u121 Z2109 121),(R u57 Z3012 57)⟩,⟨(R u1 Z414 1),Z1447,Z2361,Z3318⟩,⟨(R u14 Z683 14),(R u37 (R u1 Z1678 1) 37),(R (R Z2567 u58 58) u178 178),Z3670⟩,⟨Z969,(R u101 Z1898 101),(R u56 Z2811 56),Z4027⟩⟩,⟨⟨(R u1 Z104 1),(R u56 (R u32 Z1197 32) 56),(R Z2169 u108 108),(R u57 Z3124 57)⟩,⟨(R u14 Z476 14),(R u14 Z1506 14),Z2399,Z3412⟩,⟨(R u14 Z792 14),Z1755,Z2639,Z3825⟩,⟨Z1022,(R u101 Z1939 101),(R u56 Z2863 56),Z4049⟩⟩,⟨⟨(R u100 (R u76 Z176 76) 100),(R u121 Z1265 121),(R u37 Z2278 37),Z3192⟩,⟨(R (R Z533 u12 12) u15 15),(R (R Z1549 u78 78) u96 96),Z2425,Z3500⟩,⟨Z894,Z1808,(R u60 Z2662 60),Z3908⟩,⟨(R u85 Z1068 85),(R u101 Z1996 101),(R u57 Z2927 57),Z4085⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4123,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1112 85),Z2064,(R u121 Z2978 121)⟩,⟨(R u79 Z344 79),(R (R Z1365 u28 28) u155 155),Z2340,Z3252⟩,⟨(R u92 (R u76 Z597 76) 92),(R u32 Z1608 32),(R Z2487 u108 108),Z3641⟩,⟨Z936,(R u37 Z1879 37),(R u56 Z2767 56),Z4007⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4143,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1170 85),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z3036 121)⟩,⟨(R u65 Z434 65),(R u21 Z1461 21),Z2372,Z3323⟩,⟨(R (R u14 Z692 14) u142 142),(R u101 (R u65 Z1704 65) 101),Z2590,Z3752⟩,⟨Z981,(R u37 Z1906 37),(R u56 Z2815 56),Z4033⟩⟩,⟨⟨(R u65 Z118 65),(R u56 (R u32 Z1202 32) 56),(R (R Z2192 u44 44) u171 171),(R u121 Z3138 121)⟩,⟨(R Z483 u12 12),(R u32 (R u14 Z1512 14) 32),Z2409,Z3425⟩,⟨(R u79 (R u76 Z810 76) 79),Z1765,Z2644,Z3867⟩,⟨Z1038,Z1958,(R (R (R u56 Z2880 56) u64 64) u184 184),Z4055⟩⟩,⟨⟨(R u76 Z181 76),(R u121 Z1280 121),(R u37 Z2290 37),Z3204⟩,⟨(R u76 Z542 76),(R u32 Z1554 32),Z2435,Z3506⟩,⟨Z899,(R u100 Z1845 100),(R u100 Z2683 100),Z3913⟩,⟨Z1076,Z2009,(R u121 Z2931 121),Z4089⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4099,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1083 21),Z2026,(R u121 Z2936 121)⟩,⟨(R u100 Z186 100),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u101 Z2317 101),Z3209⟩,⟨(R u76 Z547 76),Z1566,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3524⟩,⟨Z908,(R u100 Z1856 100),(R u37 (R u21 Z2716 21) 37),Z3983⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4128,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1133 21),(R u57 Z2080 57),Z2999⟩,⟨Z400,Z1384,(R u14 Z2345 14),Z3262⟩,⟨Z618,(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),Z2548,Z3649⟩,⟨Z946,(R u101 Z1889 101),Z2778,Z4018⟩⟩,⟨⟨⟨Z87,Z4152,Z87,Z87⟩,(R u56 Z1189 56),Z2152,(R u121 Z3041 121)⟩,⟨(R u65 Z447 65),(R u85 Z1490 85),Z2382,Z3351⟩,⟨(R u79 Z772 79),(R Z1735 u36 36),Z2606,Z3767⟩,⟨Z989,(R u37 Z1912 37),Z2850,Z4040⟩⟩,⟨⟨(R u65 Z130 65),Z1235,(R Z2217 u108 108),Z3178⟩,⟨(R u76 Z500 76),(R u14 Z1517 14),(R u79 Z2415 79),Z3449⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z1788 u36 36),(R u60 Z2649 60),Z3899⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1970 37),(R u57 Z2919 57),Z4060⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4114,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u85 Z1105 85),(R u100 Z2044 100),(R u121 Z2940 121)⟩,⟨(R (R Z298 u69 69) u78 78),Z1341,Z2329,Z3231⟩,⟨Z554,Z1592,Z2475,Z3560⟩,⟨Z925,(R (R u100 Z1868 100) u108 108),(R u101 (R u85 Z2742 85) 101),Z3991⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4134,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1154 u151 151),(R u121 Z2100 121),(R u60 (R u57 Z3003 57) 60)⟩,⟨Z404,(R u92 (R u76 Z1428 76) 92),(R u14 Z2349 14),(R (R (R Z3315 u96 96) u120 120) u124 124)⟩,⟨(R (R Z669 u69 69) u78 78),(R u37 (R u1 Z1666 1) 37),(R (R Z2562 u58 58) u178 178),Z3665⟩,⟨Z959,(R u101 Z1894 101),(R Z2802 u120 120),Z4024⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4160,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1194,(R Z2166 u108 108),(R u57 Z3112 57)⟩,⟨(R u14 Z465 14),(R u32 Z1501 32),Z2388,Z3378⟩,⟨(R u79 Z776 79),(R u100 Z1752 100),(R Z2616 u179 179),Z3817⟩,⟨(R (R Z1014 u28 28) u148 148),(R u101 Z1934 101),(R Z2855 u120 120),Z4044⟩⟩,⟨⟨(R u76 Z172 76),(R u57 Z1248 57),(R Z2221 u108 108),(R (R Z3183 u58 58) u190 190)⟩,⟨Z512,Z1533,Z2420,Z3495⟩,⟨(R u85 (R u65 Z873 65) 85),(R u100 Z1799 100),(R u60 Z2656 60),Z3904⟩,⟨(R u85 Z1064 85),(R u101 Z1987 101),(R u57 Z2924 57),Z4082⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4118,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1109 85),Z2052,(R u121 Z2944 121)⟩,⟨(R u79 Z334 79),(R (R Z1362 u28 28) u155 155),Z2335,(R (R Z3235 u64 64) u191 191)⟩,⟨Z558,(R u79 Z1598 79),(R Z2484 u108 108),Z3632⟩,⟨Z930,(R u37 Z1874 37),(R u56 Z2764 56),Z4000⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4140,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1167 85),Z2112,(R u57 Z3013 57)⟩,⟨(R u1 Z415 1),(R u21 Z1449 21),Z2366,Z3319⟩,⟨(R u14 Z684 14),(R u101 (R u65 Z1692 65) 101),Z2586,Z3689⟩,⟨Z971,(R u101 Z1901 101),(R u56 Z2812 56),Z4028⟩⟩,⟨⟨(R u65 Z115 65),(R u32 Z1199 32),Z2170,Z3129⟩,⟨(R u14 Z477 14),Z1507,(R Z2404 u15 15),Z3418⟩,⟨(R u32 (R u14 Z793 14) 32),Z1757,Z2641,Z3854⟩,⟨(R u92 Z1024 92),(R u101 Z1940 101),(R u56 Z2869 56),Z4051⟩⟩,⟨⟨(R u100 Z177 100),(R u121 Z1271 121),(R u37 Z2281 37),Z3198⟩,⟨(R (R Z534 u12 12) u15 15),(R (R Z1550 u78 78) u96 96),(R u79 Z2426 79),Z3501⟩,⟨Z896,Z1810,(R u60 (R u56 Z2665 56) 60),Z3909⟩,⟨(R u85 Z1069 85),(R u101 Z1997 101),(R u57 Z2928 57),Z4086⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4124,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1128,(R u57 Z2067 57),(R u121 Z2979 121)⟩,⟨(R u79 Z346 79),(R (R Z1366 u28 28) u155 155),Z2341,Z3258⟩,⟨(R u92 (R u76 Z599 76) 92),(R u32 Z1609 32),(R u57 Z2490 57),Z3642⟩,⟨Z941,(R u37 Z1880 37),(R u56 Z2768 56),Z4008⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4146,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1171 85),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z3037 121)⟩,⟨(R u65 Z437 65),(R u21 Z1462 21),(R Z2377 u78 78),Z3325⟩,⟨(R (R u14 Z693 14) u142 142),Z1712,Z2591,Z3754⟩,⟨Z982,(R u37 Z1907 37),Z2823,Z4034⟩⟩,⟨⟨(R u65 Z126 65),Z1214,(R (R Z2193 u44 44) u171 171),(R u121 Z3143 121)⟩,⟨(R u76 Z488 76),(R u32 Z1513 32),Z2411,Z3427⟩,⟨(R u79 Z812 79),Z1782,Z2645,Z3868⟩,⟨(R u21 Z1044 21),(R u37 Z1959 37),(R (R (R u56 Z2881 56) u64 64) u184 184),Z4056⟩⟩,⟨⟨(R u100 (R u76 Z182 76) 100),Z1288,(R Z2299 u173 173),Z3205⟩,⟨(R u79 (R u76 Z543 76) 79),(R u32 Z1557 32),Z2437,Z3517⟩,⟨Z900,(R u100 Z1847 100),(R u100 Z2689 100),Z3916⟩,⟨(R u21 Z1077 21),Z2011,(R u121 Z2932 121),Z4090⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4100,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u21 Z1085 21),(R u56 Z2031 56),(R u121 Z2937 121)⟩,⟨(R u100 (R u76 Z187 76) 100),(R u92 Z1325 92),(R u101 Z2320 101),Z3210⟩,⟨(R u76 Z548 76),Z1571,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3525⟩,⟨Z920,(R (R u100 Z1865 100) u108 108),(R u37 (R u21 Z2719 21) 37),Z3984⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4131,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1140 21),Z2086,(R u60 (R u57 Z3000 57) 60)⟩,⟨Z401,Z1393,Z2346,Z3263⟩,⟨(R (R Z644 u5 5) u15 15),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),Z2551,Z3651⟩,⟨Z954,(R u101 Z1890 101),Z2796,Z4020⟩⟩,⟨⟨⟨Z88,Z4153,Z88,Z88⟩,(R u32 Z1190 32),Z2161,Z3105⟩,⟨(R u65 Z450 65),(R u85 Z1493 85),Z2383,Z3357⟩,⟨(R u79 Z773 79),(R u100 Z1749 100),Z2610,Z3773⟩,⟨Z990,(R u37 Z1913 37),Z2851,Z4041⟩⟩,⟨⟨Z139,(R u57 Z1239 57),(R Z2218 u108 108),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u76 Z501 76),Z1518,Z2416,Z3488⟩,⟨(R u21 (R u1 Z849 1) 21),(R u100 Z1796 100),Z2651,Z3900⟩,⟨(R u85 Z1060 85),(R u37 Z1972 37),(R u57 Z2921 57),Z4063⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4115,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1106 85),Z2046,(R u121 Z2941 121)⟩,⟨(R (R Z322 u5 5) u15 15),Z1352,Z2330,(R (R Z3232 u64 64) u191 191)⟩,⟨(R u79 Z555 79),(R u79 Z1595 79),Z2477,Z3606⟩,⟨Z927,(R (R u100 Z1869 100) u108 108),(R u101 (R u85 Z2745 85) 101),Z3992⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4135,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1157 85),(R u121 Z2102 121),(R u57 Z3010 57)⟩,⟨Z406,(R u92 (R u76 Z1434 76) 92),Z2356,(R (R (R Z3316 u96 96) u120 120) u124 124)⟩,⟨(R u14 Z674 14),(R u37 (R u1 Z1672 1) 37),(R (R Z2563 u58 58) u178 178),Z3666⟩,⟨Z962,(R u101 Z1895 101),(R Z2803 u120 120),Z4025⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4161,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u56 Z1195 56),(R Z2167 u108 108),(R u57 Z3117 57)⟩,⟨(R u14 Z466 14),(R u32 (R u14 Z1503 14) 32),Z2390,Z3380⟩,⟨Z777,(R u100 Z1753 100),(R Z2618 u179 179),Z3820⟩,⟨(R (R Z1015 u28 28) u148 148),(R u101 Z1936 101),(R Z2856 u120 120),Z4045⟩⟩,⟨⟨(R u100 Z174 100),(R u57 Z1251 57),Z2222,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z528,Z1544,(R u79 Z2421 79),Z3496⟩,⟨(R u85 (R u65 Z875 65) 85),(R u100 Z1800 100),(R u60 (R u56 Z2658 56) 60),Z3905⟩,⟨(R u85 Z1065 85),(R u101 Z1988 101),(R u57 Z2925 57),Z4083⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4119,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1110 85),(R u100 Z2055 100),(R u121 Z2945 121)⟩,⟨(R u79 Z335 79),(R (R Z1363 u28 28) u155 155),(R u14 Z2336 14),(R (R Z3236 u64 64) u191 191)⟩,⟨(R u76 Z592 76),(R u79 Z1599 79),Z2485,Z3635⟩,⟨Z933,(R u37 Z1875 37),(R u56 Z2765 56),Z4002⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4141,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1168 85),Z2117,(R u57 Z3014 57)⟩,⟨(R u1 Z420 1),(R u21 Z1456 21),Z2367,Z3321⟩,⟨(R u14 Z687 14),(R u101 (R u65 Z1698 65) 101),Z2588,Z3694⟩,⟨Z972,(R u101 (R Z1904 u69 69) 101),(R u56 Z2813 56),Z4029⟩⟩,⟨⟨(R u65 Z116 65),(R u56 (R u32 Z1200 32) 56),Z2188,(R u121 Z3132 121)⟩,⟨(R u14 Z478 14),(R u14 Z1510 14),(R Z2406 u15 15),Z3420⟩,⟨(R u32 Z797 32),Z1758,Z2642,Z3865⟩,⟨(R u92 Z1026 92),(R u101 Z1941 101),(R u56 Z2872 56),Z4052⟩⟩,⟨⟨(R u76 Z178 76),(R u121 Z1274 121),(R u37 Z2284 37),Z3199⟩,⟨(R u79 (R u76 Z539 76) 79),(R (R Z1552 u78 78) u96 96),(R u79 Z2427 79),Z3503⟩,⟨Z897,Z1811,(R u100 Z2676 100),Z3910⟩,⟨(R u85 Z1073 85),(R u101 Z1998 101),(R (R (R u57 Z2929 57) u58 58) u185 185),Z4087⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4125,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1129,(R u57 Z2070 57),(R u121 Z2980 121)⟩,⟨(R Z349 u69 69),(R u92 Z1372 92),(R u14 Z2342 14),Z3259⟩,⟨(R u92 (R u76 Z603 76) 92),(R u32 Z1614 32),Z2511,Z3644⟩,⟨Z943,(R u37 Z1882 37),(R u56 Z2769 56),Z4014⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4147,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1182,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z3038 121)⟩,⟨(R u65 Z441 65),(R u85 Z1475 85),(R Z2378 u78 78),Z3326⟩,⟨(R (R u14 Z695 14) u142 142),Z1729,Z2592,Z3755⟩,⟨Z983,(R u37 Z1908 37),Z2824,Z4036⟩⟩,⟨⟨(R u65 Z127 65),Z1220,(R (R Z2194 u44 44) u171 171),(R u121 Z3144 121)⟩,⟨(R u76 Z489 76),(R u32 (R u14 Z1514 14) 32),(R u79 Z2412 79),Z3428⟩,⟨(R u76 Z821 76),Z1784,Z2646,Z3870⟩,⟨(R u21 Z1046 21),(R u37 Z1960 37),(R (R (R u56 Z2883 56) u64 64) u184 184),Z4057⟩⟩,⟨⟨(R u100 Z183 100),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u101 Z2304 101),Z3206⟩,⟨(R u79 (R u76 Z544 76) 79),(R u32 Z1558 32),Z2439,Z3519⟩,⟨Z901,(R u100 Z1848 100),(R (R Z2695 u120 120) u124 124),Z3917⟩,⟨(R u21 Z1078 21),(R u56 Z2019 56),(R u121 Z2933 121),Z4091⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4101,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1103 85),(R Z2033 u36 36),(R u121 Z2938 121)⟩,⟨(R u14 Z261 14),(R u92 Z1328 92),(R u101 Z2322 101),Z3211⟩,⟨(R u79 Z550 79),(R Z1579 u15 15),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3557⟩,⟨Z922,(R (R u100 Z1866 100) u108 108),(R u37 (R u21 Z2720 21) 37),Z3986⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4132,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1142 21),(R u121 Z2093 121),(R u60 (R u57 Z3001 57) 60)⟩,⟨Z402,(R u92 Z1422 92),(R u14 Z2347 14),Z3293⟩,⟨(R u79 Z657 79),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),Z2557,Z3661⟩,⟨Z956,(R u101 Z1891 101),Z2797,Z4021⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4158,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u56 (R u32 Z1191 32) 56),(R Z2164 u108 108),(R u57 Z3106 57)⟩,⟨Z455,Z1496,Z2385,Z3359⟩,⟨(R u79 Z774 79),(R u100 Z1750 100),Z2613,Z3774⟩,⟨(R (R Z1011 u28 28) u148 148),(R u101 Z1932 101),Z2852,Z4042⟩⟩,⟨⟨Z141,(R u57 Z1242 57),(R Z2219 u108 108),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z505,(R u14 Z1519 14),(R u79 Z2417 79),Z3489⟩,⟨(R u85 (R u65 Z862 65) 85),(R u100 Z1797 100),(R u60 (R u56 Z2652 56) 60),Z3901⟩,⟨(R u85 Z1061 85),(R u101 Z1985 101),(R u57 Z2922 57),Z4064⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4116,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1107 85),(R u100 Z2048 100),(R u121 Z2942 121)⟩,⟨(R u79 Z331 79),Z1353,Z2332,(R (R Z3233 u64 64) u191 191)⟩,⟨(R u79 Z556 79),(R u79 Z1596 79),(R Z2482 u108 108),Z3610⟩,⟨Z928,(R (R u100 Z1870 100) u108 108),(R u101 (R u85 Z2746 85) 101),Z3996⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4136,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1159 85),(R u121 Z2106 121),(R u57 Z3011 57)⟩,⟨(R u1 Z408 1),(R (R (R u92 Z1442 92) u96 96) u124 124),Z2358,Z3317⟩,⟨(R u14 Z681 14),(R u37 (R u1 Z1677 1) 37),(R (R Z2565 u58 58) u178 178),Z3668⟩,⟨Z968,(R u101 Z1896 101),Z2806,Z4026⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4167,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u32 Z1196 32),Z2168,(R u57 Z3118 57)⟩,⟨Z469,(R u32 Z1504 32),Z2394,Z3384⟩,⟨(R u32 (R u14 Z791 14) 32),(R u100 Z1754 100),(R Z2619 u179 179),Z3823⟩,⟨(R u92 Z1020 92),(R u101 Z1937 101),(R u56 Z2862 56),Z4048⟩⟩,⟨⟨(R u76 Z175 76),Z1256,Z2276,Z3187⟩,⟨Z532,(R (R Z1547 u78 78) u96 96),(R u79 Z2424 79),Z3498⟩,⟨Z883,(R u100 Z1801 100),(R u56 Z2660 56),Z3907⟩,⟨(R u85 Z1066 85),(R u101 Z1995 101),(R u57 Z2926 57),Z4084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4122,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1111 85),(R Z2061 u120 120),(R u121 Z2977 121)⟩,⟨(R u79 Z343 79),(R (R Z1364 u28 28) u155 155),(R u14 Z2339 14),Z3245⟩,⟨(R u92 (R u76 Z594 76) 92),(R Z1601 u96 96),(R Z2486 u108 108),Z3639⟩,⟨Z934,(R u37 Z1878 37),(R u56 Z2766 56),Z4004⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4142,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1169 85),Z2135,(R u57 Z3015 57)⟩,⟨(R Z429 u137 137),(R u21 Z1458 21),Z2369,Z3322⟩,⟨(R u14 Z690 14),(R u101 (R u65 Z1703 65) 101),Z2589,Z3703⟩,⟨Z980,Z1905,(R u56 Z2814 56),Z4032⟩⟩,⟨⟨(R u65 Z117 65),(R u56 Z1201 56),(R (R Z2191 u44 44) u171 171),(R u121 Z3137 121)⟩,⟨Z479,(R u32 Z1511 32),(R Z2408 u15 15),Z3424⟩,⟨(R u79 (R u76 Z808 76) 79),Z1763,Z2643,Z3866⟩,⟨(R u92 Z1033 92),Z1957,(R u56 Z2875 56),Z4054⟩⟩,⟨⟨(R u100 Z180 100),(R u121 Z1277 121),(R u37 Z2287 37),Z3200⟩,⟨(R u76 Z541 76),Z1553,(R u79 Z2428 79),Z3505⟩,⟨Z898,Z1817,Z2677,Z3911⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 Z2000 101),(R u121 Z2930 121),Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4126,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1130 21),(R u57 Z2074 57),(R u121 Z2981 121)⟩,⟨Z369,(R u92 Z1375 92),Z2343,Z3260⟩,⟨(R u92 (R u76 Z605 76) 92),(R (R u32 (R Z1627 u28 28) 32) u160 160),(R u121 Z2516 121),Z3645⟩,⟨Z944,(R u37 Z1885 37),Z2770,Z4016⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4148,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u32 Z1187 32),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z3039 121)⟩,⟨(R u65 Z443 65),(R u85 Z1481 85),(R Z2379 u78 78),Z3327⟩,⟨(R u79 Z751 79),Z1732,Z2593,Z3756⟩,⟨Z985,(R u37 Z1910 37),Z2832,Z4037⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1230 u96 96) u120 120),(R (R Z2195 u44 44) u171 171),Z3158⟩,⟨Z495,(R u32 Z1515 32),Z2413,Z3430⟩,⟨(R u21 (R u1 Z836 1) 21),Z1785,Z2647,Z3871⟩,⟨(R u21 Z1050 21),(R u37 Z1961 37),(R (R (R u56 Z2884 56) u64 64) u184 184),Z4058⟩⟩,⟨⟨(R u76 Z184 76),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u101 Z2307 101),Z3207⟩,⟨(R u79 (R u76 Z545 76) 79),(R u32 Z1560 32),Z2444,Z3521⟩,⟨Z903,(R u100 Z1850 100),Z2700,Z3981⟩,⟨(R u21 Z1080 21),Z2020,(R u121 Z2934 121),Z4092⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
