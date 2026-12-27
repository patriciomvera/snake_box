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
private def s2601695 : Store4 := (node (node (node (node (node (lf 57349) (lf 1679555) (lf 3211543) (lf 57349)) (node (lf 1368227) (lf 6510321741) (lf 3342703) (lf 1368227)) (node (lf 1450033) (lf 15638257893) (lf 138550679928886) (lf 1450033)) (node (lf 8389140541) (lf 974951) (lf 8389140541) (lf 8389140541))) (node (node (lf 4630683653) (lf 1695823) (lf 3260711) (lf 4630683653)) (node (lf 125905424130181) (lf 17114587343) (lf 12886237248) (lf 125905424130181)) (node (lf 3959857203) (lf 8389501005) (lf 1597526) (lf 3959857203)) (node (lf 69823216705591) (lf 8523833403) (lf 69823216705591) (lf 69823216705591))) (node (node (lf 5704425491) (lf 5839167571) (lf 3326271) (lf 5704425491)) (node (lf 26940786663461) (lf 486445941139456068) (lf 13087604776) (lf 26940786663461)) (node (lf 34638307581975) (lf 140203773452463) (lf 15301640278) (lf 34638307581975)) (node (lf 35738289143856) (lf 9335178535360133824700) (lf 35738289143856) (lf 35738289143856))) (node (node (lf 4093812749) (lf 6376104027) (lf 3293515) (lf 4093812749)) (node (lf 3288703013) (lf 4353927054535982366758) (lf 12080382004) (lf 3288703013)) (node (lf 8254890043) (lf 811091) (lf 138553901154406) (lf 8254890043)) (node (lf 15369609413) (lf 141304359002305) (lf 15369609413) (lf 15369609413)))) (node (node (node (lf 1335429) (lf 1925339) (lf 3244315) (lf 1335429)) (node (lf 29140078370853) (lf 8389369941) (lf 3195259) (lf 29140078370853)) (node (lf 4362477615) (lf 1925227) (lf 12885590080) (lf 4362477615)) (node (lf 8389107757) (lf 8523800663) (lf 8389107757) (lf 8389107757))) (node (node (lf 2617434119) (lf 6375989319) (lf 3195179) (lf 2617434119)) (node (lf 56628003282983) (lf 53332622934096) (lf 1335382) (lf 56628003282983)) (node (lf 92484965266054652776169490) (lf 68726792429613) (lf 1925187) (lf 92484965266054652776169490)) (node (lf 140200686117051) (lf 17114816731) (lf 140200686117051) (lf 140200686117051))) (node (node (lf 5704687637) (lf 14698569875) (lf 3293509) (lf 5704687637)) (node (lf 468400752277372936) (lf 9003074085041039229092) (lf 125355600674856) (lf 468400752277372936)) (node (lf 531454995955236886) (lf 7315726385) (lf 16912449622) (lf 531454995955236886)) (node (lf 1153027620231151792) (lf 69827243532351) (lf 1153027620231151792) (lf 1153027620231151792))) (node (node (lf 14899724442) (lf 8255135771) (lf 3277151) (lf 14899724442)) (node (lf 7315234853) (lf 9076843046387410583718) (lf 15772057652) (lf 7315234853)) (node (lf 1548349) (lf 2023669) (lf 1548349) (lf 1548349)) (node (lf 56630687883271) (lf 3187075) (lf 56630687883271) (lf 56630687883271)))) (node (node (node (lf 1335443) (lf 6241787981) (lf 3195173) (lf 1335443)) (node (lf 29140078338053) (lf 69825498701915) (lf 3342715) (lf 29140078338053)) (node (lf 4362477613) (lf 1007723) (lf 126456722931776) (lf 4362477613)) (node (lf 139101174472877) (lf 17114783975) (lf 139101174472877) (lf 139101174472877))) (node (node (lf 13892722831) (lf 16040845519) (lf 3326251) (lf 13892722831)) (node (lf 56628540203047) (lf 53332488618016) (lf 1335403) (lf 56628540203047)) (node (lf 32988906012692) (lf 1135037413930401964) (lf 786516) (lf 32988906012692)) (node (lf 17114341567) (lf 68727664902204) (lf 17114341567) (lf 17114341567))) (node (node (lf 1252030384766599174) (lf 46734747664404) (lf 3227975) (lf 1252030384766599174)) (node (lf 483373) (lf 9003074085041038983332) (lf 138549740404776) (lf 483373)) (node (lf 1499317) (lf 60480119504944) (lf 876640) (lf 1499317)) (node (lf 811075) (lf 572024230804963390) (lf 811075) (lf 811075))) (node (node (lf 6510092321) (lf 68725987057755) (lf 3195235) (lf 6510092321)) (node (lf 3288719399) (lf 7047274597) (lf 13087719478) (lf 3288719399)) (node (lf 4094124085) (lf 2023651) (lf 4094124085) (lf 4094124085)) (node (lf 127557309087940) (lf 3260675) (lf 127557309087940) (lf 127557309087940)))) (node (node (node (lf 2483101701) (lf 5167947789) (lf 3326245) (lf 2483101701)) (node (lf 88255274414894044026257412) (lf 69825364451415) (lf 12080021539) (lf 88255274414894044026257412)) (node (lf 4362477585) (lf 2056427) (lf 139650862661696) (lf 4362477585)) (node (lf 69823350956091) (lf 8523849851) (lf 69823350956091) (lf 69823350956091))) (node (node (lf 3422724115) (lf 6510223437) (lf 3162431) (lf 3422724115)) (node (lf 127005338443943) (lf 1876069) (lf 98967321215016) (lf 127005338443943)) (node (lf 1499191) (lf 8523735119) (lf 1925204) (lf 1499191)) (node (lf 1581121) (lf 9445872513900345131228) (lf 1581121) (lf 1581121))) (node (node (lf 6241624091) (lf 423386199232135190) (lf 3162443) (lf 6241624091)) (node (lf 1925293) (lf 61029808136231) (lf 12080144436) (lf 1925293)) (node (lf 1482921) (lf 974899) (lf 15772450916) (lf 1482921)) (node (lf 1613893) (lf 9445881521099733975230) (lf 1613893) (lf 1613893))) (node (node (lf 319523) (lf 53332555767885) (lf 3309933) (lf 319523)) (node (lf 7449468967) (lf 7047274537) (lf 125356540198966) (lf 7449468967)) (node (lf 4362575925) (lf 16980549861) (lf 4362575925) (lf 4362575925)) (node (lf 745551) (lf 3350935) (lf 745551) (lf 745551))))) (node (node (node (node (lf 155653) (lf 1925325) (lf 3277079) (lf 155653)) (node (lf 1466531) (lf 8389402717) (lf 3252619) (lf 1466531)) (node (lf 35737416622121) (lf 128108608659625) (lf 139650191573046) (lf 35737416622121)) (node (lf 4094074925) (lf 974935) (lf 4094074925) (lf 4094074925))) (node (node (lf 4630814725) (lf 5436465223) (lf 3309863) (lf 4630814725)) (node (lf 6641602578041397330052) (lf 53332690051153) (lf 1335363) (lf 6641602578041397330052)) (node (lf 3557187603) (lf 8389500973) (lf 786499) (lf 3557187603)) (node (lf 69823216672815) (lf 8255135803) (lf 69823216672815) (lf 69823216672815))) (node (node (lf 46732801122323) (lf 6107603027) (lf 3350935) (lf 46732801122323)) (node (lf 22542605918217) (lf 486445941139456036) (lf 11274977320) (lf 22542605918217)) (node (lf 279253416822489110) (lf 1076488969238724782) (lf 15435874390) (lf 279253416822489110)) (node (lf 35738289143840) (lf 9445872510601273245884) (lf 35738289143840) (lf 35738289143840))) (node (node (lf 6241624085) (lf 8255152219) (lf 3342667) (lf 6241624085)) (node (lf 4094042157) (lf 9076870068535266394310) (lf 125356405981236) (lf 4094042157)) (node (lf 4228341811) (lf 811059) (lf 16912449643) (lf 4228341811)) (node (lf 15369543813) (lf 17249059008) (lf 15369543813) (lf 15369543813)))) (node (node (node (lf 1597573) (lf 1053962173398220994) (lf 3277083) (lf 1597573)) (node (lf 55528357437477) (lf 14832845004) (lf 3219847) (lf 55528357437477)) (node (lf 35737416605737) (lf 893035) (lf 12885606464) (lf 35737416605737)) (node (lf 139101174472891) (lf 8523800631) (lf 139101174472891) (lf 139101174472891))) (node (node (lf 4764917767) (lf 7449731143) (lf 3244331) (lf 4764917767)) (node (lf 30239321546759) (lf 436900847076114464) (lf 1335392) (lf 30239321546759)) (node (lf 12550824083) (lf 110016824868412175078228012) (lf 16913031292) (lf 12550824083)) (node (lf 12953575607) (lf 17114816699) (lf 12953575607) (lf 12953575607))) (node (node (lf 46732801122309) (lf 51132995510293) (lf 3342661) (lf 46732801122309)) (node (lf 468400752277356552) (lf 8707908163813707907236) (lf 126455112319016) (lf 468400752277356552)) (node (lf 531458844581478422) (lf 60480388137040) (lf 17046683734) (lf 531458844581478422)) (node (lf 565315) (lf 69826438225983) (lf 565315) (lf 565315))) (node (node (lf 14899724430) (lf 14967087323) (lf 3318163) (lf 14899724430)) (node (lf 7315365933) (lf 9076870068535266164902) (lf 138550545711156) (lf 7315365933)) (node (lf 35738222026805) (lf 2056437) (lf 35738222026805) (lf 35738222026805)) (node (lf 12027736546106338197510) (lf 3195139) (lf 12027736546106338197510) (lf 12027736546106338197510)))) (node (node (node (lf 1597587) (lf 7315529805) (lf 3227941) (lf 1597587)) (node (lf 55528894341157) (lf 53332690001999) (lf 9664364560) (lf 55528894341157)) (node (lf 35737416572945) (lf 1941739) (lf 12885778496) (lf 35737416572945)) (node (lf 139100905971885) (lf 17114783927) (lf 139100905971885) (lf 139100905971885))) (node (node (lf 2951695242168969052172) (lf 16040714383) (lf 3227955) (lf 2951695242168969052172)) (node (lf 56628540137479) (lf 6913040483) (lf 1925283) (lf 56628540137479)) (node (lf 29140413874196) (lf 1957999) (lf 15301640276) (lf 29140413874196)) (node (lf 17114325179) (lf 68727664771132) (lf 17114325179) (lf 17114325179))) (node (node (lf 1252047976952643590) (lf 50583239688212) (lf 3260743) (lf 1252047976952643590)) (node (lf 483375) (lf 1892455) (lf 139649252048936) (lf 483375)) (node (lf 1581239) (lf 59380607877168) (lf 1925216) (lf 1581239)) (node (lf 1614019) (lf 572024230268092478) (lf 1614019) (lf 1614019))) (node (node (lf 53330676293649) (lf 6510321755) (lf 3228003) (lf 53330676293649)) (node (lf 4228259887) (lf 7047274597) (lf 12214501430) (lf 4228259887)) (node (lf 68723570860085) (lf 2023603) (lf 68723570860085) (lf 68723570860085)) (node (lf 647245) (lf 3293443) (lf 647245) (lf 647245)))) (node (node (node (lf 4630585349) (lf 7315628109) (lf 3162407) (lf 4630585349)) (node (lf 99517413531813) (lf 69825364418639) (lf 12080930868) (lf 99517413531813)) (node (lf 106114751783057) (lf 1941613) (lf 688195) (lf 106114751783057)) (node (lf 35738356211759) (lf 8389615707) (lf 35738356211759) (lf 35738356211759))) (node (node (lf 3422740499) (lf 6510223377) (lf 3211583) (lf 3422740499)) (node (lf 127005875314855) (lf 59930162520133) (lf 100066832859176) (lf 127005875314855)) (node (lf 34638307680295) (lf 8523735087) (lf 16912449620) (lf 34638307680295)) (node (lf 35738356260913) (lf 9445872513900345131196) (lf 35738356260913) (lf 35738356260913))) (node (node (lf 4093911061) (lf 531476438915366934) (lf 3195211) (lf 4093911061)) (node (lf 1925295) (lf 4353927054535982596166) (lf 13087703092) (lf 1925295)) (node (lf 1581225) (lf 1007715) (lf 138553766936676) (lf 1581225)) (node (lf 55531042086981) (lf 9445881521099197104318) (lf 55531042086981) (lf 55531042086981))) (node (node (lf 417827) (lf 68725987057749) (lf 3342701) (lf 417827)) (node (lf 7449600047) (lf 7047274537) (lf 126456051843126) (lf 7449600047)) (node (lf 68723839311925) (lf 16980549813) (lf 68723839311925) (lf 68723839311925)) (node (lf 876623) (lf 3178761) (lf 876623) (lf 876623))))) (node (node (node (node (lf 155655) (lf 1695939) (lf 3293463) (lf 155655)) (node (lf 1859747) (lf 68725718556749) (lf 3162491) (lf 1859747)) (node (lf 26941189333009) (lf 15638257833) (lf 12885450816) (lf 26941189333009)) (node (lf 68723570810925) (lf 974903) (lf 68723570810925) (lf 68723570810925))) (node (node (lf 1543577607) (lf 6376005711) (lf 3326247) (lf 1543577607)) (node (lf 1368103) (lf 53332690051105) (lf 688163) (lf 1368103)) (node (lf 3959873587) (lf 7315497005) (lf 15302418532) (lf 3959873587)) (node (lf 11732696719620923932718) (lf 114248139091603012690067514) (lf 11732696719620923932718) (lf 11732696719620923932718))) (node (node (lf 3556941829) (lf 5704933395) (lf 3178821) (lf 3556941829)) (node (lf 468400752277372964) (lf 468429893160960036) (lf 11274993704) (lf 468400752277372964)) (node (lf 531458844581576742) (lf 1144045712696787118) (lf 876630) (lf 531458844581576742)) (node (lf 35738289045536) (lf 2089087) (lf 35738289045536) (lf 35738289045536))) (node (node (lf 270233571573268492) (lf 6376087635) (lf 3211601) (lf 270233571573268492)) (node (lf 7315267629) (lf 9076870068535266394278) (lf 126455917625396) (lf 7315267629)) (node (lf 8254906427) (lf 679987) (lf 16913358972) (lf 8254906427)) (node (lf 1630279) (lf 17249042624) (lf 1630279) (lf 1630279)))) (node (node (node (lf 1335431) (lf 1679437) (lf 3211553) (lf 1335431)) (node (lf 29139809902597) (lf 1826911) (lf 3277179) (lf 29139809902597)) (node (lf 26941055115281) (lf 909419) (lf 12885688384) (lf 26941055115281)) (node (lf 139100906021045) (lf 7986798647) (lf 139100906021045) (lf 139100906021045))) (node (node (lf 4765048839) (lf 7449862223) (lf 3260715) (lf 4765048839)) (node (lf 56628540153895) (lf 53332622934048) (lf 15302156388) (lf 56628540153895)) (node (lf 1482805) (lf 139104127590605) (lf 17047249022) (lf 1482805)) (node (lf 140200686117047) (lf 2072701) (lf 140200686117047) (lf 140200686117047))) (node (node (lf 47832446984211) (lf 50583239802948) (lf 3162439) (lf 47832446984211)) (node (lf 1044931881915957412) (lf 9003056068993060733092) (lf 11275165736) (lf 1044931881915957412)) (node (lf 1107989974220161190) (lf 60480388137008) (lf 15301640288) (lf 1107989974220161190)) (node (lf 581699) (lf 572024230805094494) (lf 581699) (lf 581699))) (node (node (lf 4362346513) (lf 1810525) (lf 3342687) (lf 4362346513)) (node (lf 15906218149) (lf 9076870067985174806694) (lf 139650057355316) (lf 15906218149)) (node (lf 4362575931) (lf 2007267) (lf 4362575931) (lf 4362575931)) (node (lf 15503843527) (lf 3227907) (lf 15503843527) (lf 15503843527)))) (node (node (node (lf 873787397950718084) (lf 6241755205) (lf 3260709) (lf 873787397950718084)) (node (lf 55528894275589) (lf 69825498701911) (lf 11274616867) (lf 55528894275589)) (node (lf 4362477609) (lf 1958123) (lf 15772155968) (lf 4362477609)) (node (lf 1564735) (lf 16577781943) (lf 1564735) (lf 1564735))) (node (node (lf 114361021636748) (lf 1712209) (lf 3277107) (lf 114361021636748)) (node (lf 88859811084653856798556166) (lf 106993846205060452603936802) (lf 16912769148) (lf 88859811084653856798556166)) (node (lf 32988905898004) (lf 8523735143) (lf 15435874388) (lf 32988905898004)) (node (lf 17114325175) (lf 563017030879117372) (lf 17114325175) (lf 17114325175))) (node (node (lf 1269787) (lf 52232641372183) (lf 3293511) (lf 1269787)) (node (lf 876603) (lf 61029808365639) (lf 100067638165556) (lf 876603)) (node (lf 1499305) (lf 1007735) (lf 16912449632) (lf 1499305)) (node (lf 1630403) (lf 572022031244836926) (lf 1630403) (lf 1630403))) (node (node (lf 1297089473536073744) (lf 68725718605909) (lf 3309923) (lf 1297089473536073744)) (node (lf 7449485359) (lf 57731273498665) (lf 12214517814) (lf 7449485359)) (node (lf 8389107771) (lf 2056419) (lf 8389107771) (lf 8389107771)) (node (lf 745549) (lf 3318163) (lf 745549) (lf 745549)))) (node (node (node (lf 4630618117) (lf 15906611405) (lf 3211559) (lf 4630618117)) (node (lf 125905692598437) (lf 12913288357932669026382) (lf 12215148598) (lf 125905692598437)) (node (lf 106114751766673) (lf 8389501029) (lf 1597524) (lf 106114751766673)) (node (lf 69823350956087) (lf 8389615675) (lf 69823350956087) (lf 69823350956087))) (node (node (lf 3025491222364862709779) (lf 12396644407632502292496) (lf 3244351) (lf 3025491222364862709779)) (node (lf 127004935774343) (lf 55531981545509) (lf 105564391079976) (lf 127004935774343)) (node (lf 34638307680279) (lf 110621361574202983892762670) (lf 17046683732) (lf 34638307680279)) (node (lf 35738356260897) (lf 9445872513900345000124) (lf 35738356260897) (lf 35738356260897))) (node (node (lf 6241394709) (lf 531472590289027094) (lf 3244363) (lf 6241394709)) (node (lf 1925307) (lf 4353927054535982596134) (lf 12080283700) (lf 1925307)) (node (lf 4228358203) (lf 1007699) (lf 139653278580836) (lf 4228358203)) (node (lf 55531042021381) (lf 9445881518900173848766) (lf 55531042021381) (lf 55531042021381))) (node (node (lf 811043) (lf 6510321749) (lf 3211631) (lf 811043)) (node (lf 16040468655) (lf 860261) (lf 12214689846) (lf 16040468655)) (node (lf 4362575917) (lf 16443547829) (lf 4362575917) (lf 4362575917)) (node (lf 876635) (lf 3293449) (lf 876635) (lf 876635))))) (node (node (node (node (lf 9518817198302440767492) (lf 1794243) (lf 3326231) (lf 9518817198302440767492)) (node (lf 1351717) (lf 6241820749) (lf 3187075) (lf 1351717)) (node (lf 3288719401) (lf 15638241449) (lf 13087801408) (lf 3288719401)) (node (lf 8389107765) (lf 8523800679) (lf 8389107765) (lf 8389107765))) (node (node (lf 4764803079) (lf 7449747535) (lf 3162411) (lf 4764803079)) (node (lf 30239724216359) (lf 53332689952801) (lf 1335380) (lf 30239724216359)) (node (lf 3691405331) (lf 68726792429645) (lf 15436636262) (lf 3691405331)) (node (lf 11732696719070832541742) (lf 17114833147) (lf 11732696719070832541742) (lf 11732696719070832541742))) (node (node (lf 5704425477) (lf 5839151123) (lf 3227973) (lf 5704425477)) (node (lf 468396903785332744) (lf 9003074085041039229124) (lf 11275075624) (lf 468396903785332744)) (node (lf 531458844581576726) (lf 7449976881) (lf 1925206) (lf 531458844581576726)) (node (lf 35738154827808) (lf 69827243663455) (lf 35738154827808) (lf 35738154827808))) (node (node (lf 414364153214615564) (lf 8255168603) (lf 3211615) (lf 414364153214615564)) (node (lf 4094009381) (lf 8781695141208057757862) (lf 12080472116) (lf 4094009381)) (node (lf 8254873627) (lf 549504032302579762) (lf 17047576702) (lf 8254873627)) (node (lf 56630687948871) (lf 3162371) (lf 56630687948871) (lf 56630687948871)))) (node (node (node (lf 1597575) (lf 5436448837) (lf 3178789) (lf 1597575)) (node (lf 55528894308389) (lf 53332690034775) (lf 3309947) (lf 55528894308389)) (node (lf 3288703017) (lf 876643) (lf 125357211287616) (lf 3288703017)) (node (lf 139101174472885) (lf 7986667575) (lf 139101174472885) (lf 139101174472885))) (node (node (lf 1188959098322862084) (lf 6375989263) (lf 3309867) (lf 1188959098322862084)) (node (lf 56627600613383) (lf 53332622835744) (lf 15436374118) (lf 56627600613383)) (node (lf 32988906012708) (lf 139104127590573) (lf 704596) (lf 32988906012708)) (node (lf 140200686117039) (lf 68727664902236) (lf 140200686117039) (lf 140200686117039))) (node (node (lf 47832446984199) (lf 50583239802900) (lf 3211591) (lf 47832446984199)) (node (lf 385069) (lf 9003074083391570215076) (lf 15771959336) (lf 385069)) (node (lf 12953510069) (lf 60480387940400) (lf 15435874400) (lf 12953510069)) (node (lf 680003) (lf 572024230805094462) (lf 680003) (lf 680003))) (node (node (lf 6509830161) (lf 53332555817045) (lf 3162467) (lf 6509830161)) (node (lf 1433647) (lf 1908841) (lf 105565330604086) (lf 1433647)) (node (lf 68723839311931) (lf 2056439) (lf 68723839311931) (lf 68723839311931)) (node (lf 15503777927) (lf 3252619) (lf 15503777927) (lf 15503777927)))) (node (node (node (lf 1409359877) (lf 7315497029) (lf 3309861) (lf 1409359877)) (node (lf 88255274378863047984037892) (lf 69825498701903) (lf 11275624488) (lf 88255274378863047984037892)) (node (lf 3288670225) (lf 1925347) (lf 138551351017536) (lf 3288670225)) (node (lf 35738356244535) (lf 2056315) (lf 35738356244535) (lf 35738356244535))) (node (node (lf 1543675923) (lf 6510223439) (lf 3309875) (lf 1543675923)) (node (lf 88859811120685952352403462) (lf 15504023779) (lf 17046986878) (lf 88859811120685952352403462)) (node (lf 1098981675319574692) (lf 7449927727) (lf 876628) (lf 1098981675319574692)) (node (lf 17114325167) (lf 68726725247036) (lf 17114325167) (lf 17114325167))) (node (node (lf 1270064576834265106) (lf 531476438915366982) (lf 3342663) (lf 1270064576834265106)) (node (lf 10994736881380318609442) (lf 56631493189671) (lf 105565196386356) (lf 10994736881380318609442)) (node (lf 1581237) (lf 974931) (lf 17046683744) (lf 1581237)) (node (lf 1859779) (lf 9445881521099734106302) (lf 1859779) (lf 1859779))) (node (node (lf 303139) (lf 6241869909) (lf 3342691) (lf 303139)) (node (lf 4228243495) (lf 860263) (lf 12214599734) (lf 4228243495)) (node (lf 35738221977645) (lf 9224480056518695862450) (lf 35738221977645) (lf 35738221977645)) (node (lf 876621) (lf 3326211) (lf 876621) (lf 876621)))) (node (node (node (lf 2483200005) (lf 14832738445) (lf 3227943) (lf 2483200005)) (node (lf 125906229469349) (lf 17114587355) (lf 12885426211) (lf 125906229469349)) (node (lf 3691421747) (lf 7315693613) (lf 704579) (lf 3691421747)) (node (lf 69823350956079) (lf 8523833435) (lf 69823350956079) (lf 69823350956079))) (node (node (lf 3556941843) (lf 14027432081) (lf 3277119) (lf 3556941843)) (node (lf 1384489) (lf 59930162274341) (lf 11274838056) (lf 1384489)) (node (lf 30239992635415) (lf 140203773452495) (lf 786518) (lf 30239992635415)) (node (lf 292768064666468384) (lf 9445872513899808129212) (lf 292768064666468384) (lf 292768064666468384))) (node (node (lf 6241624097) (lf 531476438915268630) (lf 3260747) (lf 6241624097)) (node (lf 1053944579064430754) (lf 4353900032388126785574) (lf 12080300084) (lf 1053944579064430754)) (node (lf 4094124083) (lf 1007667) (lf 15772467302) (lf 4094124083)) (node (lf 11953940561512599404548) (lf 9408965512754617893054) (lf 11953940561512599404548) (lf 11953940561512599404548))) (node (node (lf 1351843) (lf 68725987057741) (lf 3285391) (lf 1351843)) (node (lf 16040452239) (lf 860201) (lf 15772074038) (lf 16040452239)) (node (lf 68723839311917) (lf 1040503) (lf 68723839311917) (lf 68723839311917)) (node (lf 12175328519692063703106) (lf 3326217) (lf 12175328519692063703106) (lf 12175328519692063703106))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf421d2c3110749 0x90412d45698732 0xebc1ae824c8ad7 0x6a40d780de8adb) (w 0xd5c1ae83d08353 0x7c618281f0835f 0x96612f835704b1 0x97e1e1836b077d)) (q (w 0xb2e165836d05a1 0x96a168c0a70289 0x51a1b5c35906ca 0x90412743bf823e) (w 0x15be1cc83b28787 0x12f2210c47f0841 0x135a2b8c15902ae 0xef22b9c4b902b6))) (q (q (w 0xdec2bac3a707c2 0x5542774577831e 0x56c25d4579897a 0x15e62bc857b82a6) (w 0x59e134816700ad 0x4ca134c3990799 0xe9c1dd457d823e 0x27c2ac80de8aff)) (q (w 0xf4204dc07f0136 0x1004028409f833a 0x9b418d83c08b03 0xfd61fa84048b07) (w 0xf42202c5710ae5 0x11ac230457386fe 0x161606b81ff085e 0x10c606b83f90861)))) (q (q (q (w 0x13522c3c24104a1 0x12ea2c4c4b902aa 0x16262c4815902a2 0x13f2203c3f9080d) (w 0x7122c5c4cd02aa 0xe7c1e8458d833a 0x10be21780d68b1f 0x164614181870765)) (q (w 0x164e1c5819d0289 0xfb22cac3650261 0x1c21585978906 0xb3407683308b33) (w 0x64c06f40ed858e 0x165c22e418d831a 0x4ba0c9c1ff000e 0x120c22e4331823e))) (q (q (w 0xe2414a82568b2f 0x167619682c68b37 0xe2c2cfc11f0289 0xfde1fc83f68b43) (w 0xfe612683610581 0x168e120838904ad 0x16822d2c399075d 0x12412745a1833a)) (q (w 0x95a2d4c27d0b4f 0x37a2d5c241071e 0x5ec0e343ab8756 0x16be1a383b08b5b) (w 0xfb61f783ed000d 0xfbe0998365049d 0xeba2d8c17b0765 0x2e406f45b3842e))))) (q (q (q (q (w 0x16662cc80d68173 0x16c40bd835f0261 0x10ae21580d68b63 0x7fa2dac3630289) (w 0xd741d9445d88ba 0xcbc16445b7849a 0x16ee1af83d08b73 0xf9e1f483e7000d)) (q (w 0xab21f4c27d049d 0xa542d145bd84fa 0xeae18c83aa8b47 0xf5a124c24906ed) (w 0xd640a14377874e 0xd7c1d941438296 0x9f41e1414b8262 0x27a2e0c0490b7f))) (q (q (w 0x124098409f8716 0x6141d845c3830e 0xd8c16145c58646 0xa241e145c78266) (w 0xf322e5c0490b93 0xa2412745cd866a 0x17461a080de8b9f 0xb7a2e9c2b305b9)) (q (w 0xc741d845d586c2 0x17562ea825c8baf 0x15aa2b4c37f0ad1 0xe44174456b8706) (w 0xfde1fb80068bb3 0xf022edc2b305bd 0x124a2eec31b072e 0x62c06f45df822e)))) (q (q (q (w 0x1242e745e18322 0x7fc2cb84468bc7 0xdd4167444783be 0x6cc1ec42cf8772) (w 0xf721bac3ab01be 0xd0a1b7c3db06de 0xc541a24343862a 0x28e03f80a2868b)) (q (w 0x2da195c30b0655 0x1e405a40b780f2 0x4a603d8128816b 0x7aa0efc1cb03bd) (w 0xc3419e41eb839a 0xad618782b4867b 0x26204bc077012d 0xde42dc409980ee))) (q (q (w 0xb3e1bc82ce8757 0x1a1edc3f3000d 0xfc400343dd87d6 0xfae21380d6800f) (w 0x35a1f8c42901ad 0x10cc09440d7885a 0x109e21a812887e7 0x7fa094c4370251)) (q (w 0x116c0ff442988b2 0x10ce22f81fe885b 0x7fa21ac46103fd 0x11cc15a41ff88c6) (w 0x116623b82b4886f 0xad222dc4710569 0x11bc15a445f88ea 0x118624683a4856b)))))) (q (q (q (q (q (w 0xe92231c4910749 0x123c1d2446f8912 0xe9624283a488e3 0x106a21cc4870871) (w 0x121c226441b890e 0xfae24383ea889b 0xad2214c4870851 0x121c1d242b5890e)) (q (w 0x10462458410874b 0xfc21eec48b07b9 0x122c21643f18916 0x116e245845a885b) (w 0x104a237c48b08dd 0x120c20f44138906 0x11462418450883f 0x10da1f9c48307e5))) (q (q (w 0x11fc20a44378906 0x114e23f8452882b 0x35a003c47f000d 0x11fc21940d788fe) (w 0xff623583fc8867 0x1152224c46b0891 0x11ac1ed445588d6 0x10d6235843487b7)) (q (w 0x1062220c4430881 0x110c21244198886 0xffe22183fe884b 0x52102c2050029) (w 0x75400a41d383a6 0x75e0eb801483ab 0x52100c2010029 0x130400a4207840e)))) (q (q (q (w 0x11ae29280148887 0x52239c51d0029 0x14ac00a44758a0e 0x11fe296801488ef) (w 0x52241c5210029 0x149c00a448589e2 0x5626d8014890f 0x82a009c0130415)) (q (w 0x3c105400b8016 0x75e04281d6801f 0x117a105c07d08b1 0x1f415a445980fa) (w 0x116e03e845a856b 0x110a03ec07d086d 0x12b42354437892e 0x117e25384728887))) (q (q (w 0x11da235c4a108e9 0x12dc23f4473896a 0x11de254848288eb 0x121a23fc49d0909) (w 0x126c00a4483895e 0x121604785c6802b 0x23409181210b31 0x71a243c1350262)) (q (w 0xe54174448982f2 0x47c09840bb8176 0x123602482508917 0xc2c07282170b09) (w 0x138a247c2c3058a 0xbf42ae449185fa 0x12b6047812e893b 0x64a25bc5d706be))))) (q (q (q (q (w 0xac20c9c2450486 0x2bc2cc44c18472 0xe9c1ec44db8152 0x47408d80de89e3) (w 0xcd405682dc8237 0xa442c7411d8566 0x8dc11c81fe8a0f 0x148605685d28a3b)) (q (w 0x1496158858306a5 0xd32293c115038d 0x312295c30b061a 0xcaa03cc07900ee) (w 0x51a23cc43508f2 0x9bc126452d824e 0x160e14882ac8abb 0xaf42c7c0b70189))) (q (q (w 0x6ac0d885028b2f 0x130613c84c08357 0x160e28e82730b05 0xdba2ccc17d038d) (w 0xe2c08e45b98362 0x171e10e83bc823b 0x175e1a585dd0799 0x13c22eec0ab0291)) (q (w 0xe6c28e45e587c2 0x69406b843e8bcf 0xc441d745e982ba 0x17b609283668bd7) (w 0x5d42f7c39d0765 0x3cc07a83ce8be3 0x73c0e5824c8be7 0x3cc07a83d48beb)))) (q (q (q (w 0x17e61f0857e8bef 0x17ee188830d079d 0x50a2fec36305bd 0x5122ffc0f301e2) (w 0xc2c2f5460181e6 0x180e15983668bd7 0xfe2302c0e3076d 0x17ba1fcc32703b6)) (q (w 0xac16f45ef82de 0x3d407885d28c0f 0x94c0ed81928ba7 0x181a0c9c5f5049e) (w 0x5940d246078052 0xc4418683cc8c13 0x6641d085728c17 0xe0415986068c1b))) (q (q (w 0x176e1c085da8c0f 0xf32307c16d0385 0x184614b82af044e 0x110a309c01f018d) (w 0x110e0058013001e 0xb02302c0e50c09 0xf3a160c30b061e 0x84c2b646158742)) (q (w 0xe6c1d9456d841e 0x40c085842e8c2f 0x14861c285208c33 0x4c005800f08ed) (w 0x10fc0d3461b8a8e 0x1876121824c887f 0xd561ea835507a5 0xf4e0a3835f013d))))))) (q (q (q (q (q (q (w 0xab21eac0e50585 0x90c2ae461f8506 0x188604582c48abb 0xf4a311c33306a9) (w 0x3121e9c19d0716 0x17d428d4625815a 0x66c05881448beb 0x5ec1d840b1871a)) (q (w 0x1c2018050871b 0x18a603885bc8c4f 0x1322315c19d0385 0xf841bb44c985fa) (w 0x18be11d83528c5b 0x18c61f3844503bd 0xf42319c22b03d5 0x9ec2b746358742))) (q (q (w 0x18e619c83cc8c6f 0xb0a2e6c3870b99 0x71a178c2b305e2 0x93a302c17f0c0a) (w 0x932132c26104ca 0x16bc1e7463b8512 0x18f608f83668b5f 0x18fe1b780ff00d5)) (q (w 0x17d628d827d0be9 0x148a320c1790261 0x7b417145f58bea 0x70a0f6c391067e) (w 0x5842f6433f80e2 0x73c0e6825c8c87 0x19160248640839f 0xde41d381910775)))) (q (q (q (w 0xe6404f4647865e 0xadc05e85d88c93 0x60424540bd83de 0x176615b82cc83df) (w 0x51a325c19d0381 0xd42326c11f033a 0x5ec097464f822a 0xb2e04382ca8ca3)) (q (w 0x1632244c0710911 0x9ec126458d80e2 0x19560bc83b68ca7 0x73a32bc1790381) (w 0x5940e041cf8706 0x196e0b281c28cb3 0x52205dc3050175 0x4c22f436b86d6))) (q (q (w 0x197629c800f0016 0x97207ec0fd0689 0x9840ff43458482 0x68c2c2421b8436) (w 0x12c1fb465f8342 0x9ec2db46618086 0x7c1fb821a8b6f 0x4bc1d981310762)) (q (w 0x16461cc85908cc7 0x47c09180230c4d 0x189e1258131026a 0x104c02785dd012d) (w 0x1996217842b07b6 0xd0a333c0e9076d 0x4ba07fc0ff0466 0x972119c1850cce))))) (q (q (q (q (w 0xd0e0278149005a 0x11c2333c22303d5 0x79412c4669886a 0x187e038861e84b3) (w 0x127c17f811500f1 0x1e60ac8157092a 0x9b418d81690781 0x1cc1588353038e)) (q (w 0xaa208cc1190476 0xa541e6449584da 0xe441ec449f8732 0x1ec02481328cd7) (w 0x129403c849900ee 0x88c1ae859a80ef 0x6b431640798c22 0xbcc2ed407b8726))) (q (q (w 0x1296024857c8933 0x1f222cc1d108b1 0x744105407d83a2 0xad60e882b48417) (w 0x191a0e8c1d108b5 0xbcc303445b87c2 0x86e185821a85e7 0x11e208ec2f90239)) (q (w 0xe0c1a244798616 0xd0e1c78342868b 0xbaa1b5c38f06d5 0x1482173c2e706e2) (w 0xe2424f42eb85ea 0xdc614283f885eb 0x15f21fcc2850ad9 0x9e40ff449f811e)))) (q (q (q (w 0x254099452184de 0x176e03b86308adb 0x19aa2dac5b505b9 0x110a303c3a707c2) (w 0x54428044438ab2 0x119c14e461189d6 0x9d41264631885a 0x1dc1fb85db03fe)) (q (w 0x13409381488c8f 0xa142d9824c8cd7 0x16ce07c833c850b 0xac2336c0e10131) (w 0xe1427a466f80de 0xc542e846718706 0x18e2176c39105da 0x11e22e8c35d06ae))) (q (q (w 0x18e61a5835101ca 0x51c0a2802900a5 0x85c18f858480a7 0xb1603b82c50586) (w 0x19ce1cf82990799 0x161233ac45703d5 0x19de03b82990536 0x84615782110559)) (q (w 0x136a243c077090d 0x1dc24744db80ee 0xf9e03b83e6891f 0xf72003c077000d) (w 0x1dc1fb43dd80ee 0xfb603b83ec87ef 0x10ba1edc07707b5 0x1dc218442f80ee)))))) (q (q (q (q (q (w 0x10ae03b842a8863 0xfc21f5c07707d5 0x1dc06b43f180ee 0x64e03b819281af) (w 0x18622c2c0770b09 0x1dc2f4461980ee 0x197e03b865e8bd3 0x198a313c0770c4d)) (q (w 0x1dc330466380ee 0x1de03b86648cc3 0x2d21acc3590b75 0x14022ddc3db0846) (w 0x23c262466582aa 0xf9c1fd45418a82 0x25c1ed841687f7 0x19ee14d83548cf3))) (q (q (w 0xd9c0c982630cd1 0x19a61fb81fe8327 0x70c0e381970c31 0x19fe04781328cfb) (w 0xe9c1bb83690771 0x2e604080b886ef 0x4bc098801f0cf1 0x16061ee85808773)) (q (w 0x4ba21fc0d7087d 0xa3c22e40938126 0xe2428346818526 0xa24024814a8a0f) (w 0x1a1617f84ce8d07 0x1a1e22e845103d5 0x5121ddc37b0775 0x2b40644689815a)))) (q (q (q (w 0x1a2608f86888d17 0x14e2346c04f0cd1 0xe441eb468f8ad6 0x19d61fb86748d23) (w 0xb942ac83690591 0x32c0528087011e 0xc5c18983150192 0x1a560ad84ce8d27)) (q (w 0xd9a34bc0430a71 0x15403446998792 0x91c12d803d051a 0x96a02ac38b009a) (w 0xe443164069809a 0x18b60c081c084b7 0x117234dc58104b9 0x1a761f68277050e))) (q (q (w 0x36c2ac809b0591 0x26e18b831301ba 0x51206dc0710389 0x65431642c986b2) (w 0x159c1c883de8c5b 0xc5418c8195033a 0x24e0bb80928d3f 0x71a350c15509fd)) (q (w 0xdf404d46a380e2 0x9540a1409b8ab2 0xb0a353c4990d4b 0x164a075c0e701d6) (w 0x17f61c380ad0bfa 0xba354c3f708ad 0x13c2ea43fb87f6 0x104c21545d583d2))))) (q (q (q (q (w 0xe6c13a83ae8d57 0x1abe02185808d5b 0xe1c2fe86a50591 0x12021c3c0ad033a) (w 0xe641d845fd8862 0x1ac604381348d4b 0x32a359c121025d 0x126235ac08b0216)) (q (w 0x31235bc0af03d2 0x174412b46b9857e 0x2ac1f645d18446 0x4540e046bb8856) (w 0xe6c13083ae8d7b 0x9fe13f85848d7f 0x97e136816904bd 0x1b060bf81110381))) (q (q (w 0x8e611c82810561 0x1b0e05a83f10839 0x6660cf8199085d 0xd12362c159099d) (w 0x90414242f385e6 0x5361ca814c850b 0xd1609a8089090d 0x7fa1cac05d0385)) (q (w 0x5a41dd44878456 0xc64324864b0aca 0x54427f43bb8626 0x6e408a83e30776) (w 0x55c28a43bb8ace 0x154c2b382950776 0x71a1ddc159099e 0x154c18982ad04be)))) (q (q (q (w 0x9fa12fc55300e2 0x15bc13885c50672 0x15941cc817b05ea 0xf8c32b819f04be) (w 0x13a42948309022a 0xa5430681b90776 0x97e26785530ace 0x4ba13fc0710aa5)) (q (w 0xfc41ee81770122 0x3e416c80b5083a 0x13c0d783550b36 0xf4c2d0819d009a) (w 0x18342948309023e 0x2fc3508553052a 0xeec274856704be 0x22434b80768123))) (q (q (w 0x122c097801f011e 0x47c1c185290612 0x154046807684bf 0xc2402d857d093e) (w 0x65408f83830a52 0xaba02ac1a30342 0x60c21880550b06 0x154c14a85290612)) (q (w 0x68c0d083bb09d2 0x68412f40558ace 0x13a42b380550346 0x23c16240558776) (w 0x14a418483010ab2 0x157c0f2822b05ce 0x29c2cd835b0742 0x141c1e88689014a)))))))) (q (q (q (q (q (q (q (w 0x1542cf81af06aa 0xe0c18a815309fe 0x13a42a98567052a 0x133c04885150776) (w 0x156048851502b6 0x454048c4890aa5 0x13a428a825f899e 0xb160a9815502a2)) (q (w 0x16142af80e70c49 0xab4146828f0d3e 0xf04292826d046e 0x9fc0e3823902d2) (w 0xc2418c81970336 0xb1427f85290626 0x454274837b0aa6 0x36e2a9811501b6))) (q (q (w 0x19f213fc0710561 0xf6c1fd816900e6 0x3140438019026e 0x2b42ea868b0cd6) (w 0xf5c2af836906e6 0xc2418a83190d22 0x13fc02a83830a52 0x4543168553058a)) (q (w 0x1ce28a856507ca 0x2940a0825905d9 0xc5c06e84b301b2 0x13a406d86c481b3) (w 0x36c03986c481b7 0x13a40ab851509d2 0x2b406c855e80e7 0x145412f807281b3)))) (q (q (q (w 0xf84145837681b7 0xc4c1048203062a 0xdac02783ec81bb 0x8ec1fd41378cd6) (w 0x80e2a9852906a2 0xeca104c2830aa5 0xfdc10482a90bce 0xc24335836b009e)) (q (w 0x8262a983830a52 0x3042af83010d25 0x156410480ad0186 0x47c09784b7011a) (w 0x30e03982c509fe 0x324062808d0405 0xdac08380fb009e 0xc2406c85e90cd6))) (q (q (w 0x13fc03983c50706 0x30a06cc055058a 0x198a101c073030e 0xd6c07d82098bd2) (w 0x52412a82df05c2 0x1a2405685d50cd6 0xf7c11983910abe 0x80c1468293054a)) (q (w 0x14a418483150632 0x1cc08f83c50706 0x154c02a82c509fe 0x36416884308407) (w 0x8dc0ff8173030a 0xabc10880c304e2 0xe0c2948309055a 0x1cc16284ff023e))))) (q (q (q (q (w 0x171410440c38aa6 0xb7c170835b01f6 0x1754335814904aa 0xe442af8689015a) (w 0x30c146829307be 0x6c406e85650406 0xc5418c80db0372 0xf141c185290612)) (q (w 0x154c03984cf023e 0x30e02a82c509fe 0xb1427f81410d1d 0x10ac088809081b3) (w 0x65c0cd80d9026e 0x7c1c185290612 0x13fc08f8131025e 0x154c19f8073058a))) (q (q (w 0x1452048c07302f2 0x246061809102b6 0x11841238603012d 0x10ac06b83db0826) (w 0xe0c2948309085e 0x71c153835281af 0x175206cc11101d2 0xeb406b80b38166)) (q (w 0x1a7c1b7855f07ca 0xc540ca81970336 0x2fc02a83c50706 0x7c147828d0186) (w 0x47c09780d90262 0x13fc03980910a2a 0x145419f8553058a 0x1cc28a81790aa6)))) (q (q (q (w 0x4ba02ac0c302b6 0x47c0e0859f0182 0x14c003840280e7 0x19141b285a88123) (w 0x15602a85468187 0xbf404d40d78d0a 0x15417780c309d2 0x15204dc0d70aa6)) (q (w 0x26c28a869505fe 0x8ac1a840558a72 0x35e045842e8137 0x7ac013802d0191) (w 0x8b4112835081b3 0x71c0be819881b7 0xd9c19d859681bb 0x109401d839f0ce6))) (q (q (w 0x113c22b83dd085a 0x4de01581cb01b2 0x14ac09b85d10135 0x8c065413784ae) (w 0x364333809a8373 0x95c01583f708ae 0x80e12083830ad6 0x8260e2805b0381)) (q (w 0x199a108c22904b9 0x45410442598d52 0x77c130861c84bf 0xd9a138c44b03fe) (w 0x35618880d5084e 0xa6c12b822b04d1 0x7a60f482f2854f 0x185a162c66704ad)))))) (q (q (q (q (q (w 0xc3433442d184ea 0xbb605682eb0cd6 0x63c2ba814f0a05 0x4a20a7c37b0a1a) (w 0x3c405b416382c6 0x53a0c7c0c70196 0xb4063414f8536 0xbce0d88606805b)) (q (w 0xbd604c80d10251 0x26406480cf016d 0x6fa184c18f0cda 0x34406780e7034e) (w 0x176a067c66d0132 0x83c15840d18396 0xe8416c83ce834f 0x50c05586748397))) (q (q (w 0x8a40e7819d070e 0x73e120838304ba 0x2b4345866d018d 0xc4e1ed8675082e) (w 0xc56063866d0191 0x176a18bc0fb0349 0x3740e243198036 0x63a06ec60d0c32)) (q (w 0x8ac2c2433b85b2 0xcfe0e682690c16 0x7fa1b5c1e70b09 0xa6414d8399050a) (w 0x18e4212833a86e7 0xcee06381cd03fe 0x176a1ddc22b0bad 0x98c24343c1841e)))) (q (q (q (w 0xf6c0cc857306aa 0x15a407d833e87a7 0x1ad40cc433f84d2 0x1b402f802f0382) (w 0x10d41ff861901ba 0x17e30685f503fe 0x1341f1c15109dd 0x22c1ea80c487cb)) (q (w 0xe840a081a3085e 0xf8c1e6867b06b6 0xf6c1fb81ff0456 0x95c01585f507ca) (w 0xf560ee82410706 0x13da09bc115026d 0x67409b442582a2 0x17c11581e70cf6))) (q (q (w 0xac10a83d500bf 0x15ac120838304ae 0x17c26b413783ba 0x93c10a8277026e) (w 0x15ac1c182570056 0x17e120825103ba 0x64c0b681650d79 0x7ac159850d06ce)) (q (w 0x11741fb84510076 0x8542fa838303fe 0x9440ee802b049e 0x193c28641378482) (w 0x15ac09b82230456 0x17c13b838304ae 0x17e2e48241049e 0x17c09bc15709c1))))) (q (q (q (q (w 0x354176867480bf 0xc3c1b3803b000e 0x17c18881fb03fa 0x94410a85f503ba) (w 0xe0c12b802b049e 0xd9a003c56b0482 0x98c33981eb05aa 0x1b4017405f83f2)) (q (w 0x111c0f380dd0612 0x113420c83ff00be 0x111422584490836 0x17d42ed81df0076) (w 0xe0c12b802b042a 0x35402685da81ab 0x135c1f285da81ab 0x35206ec02b042a))) (q (q (w 0x95c01582150bea 0x15ac2fa80dd0706 0x356120838304ae 0x1444180862305cd) (w 0x5442778141015a 0x95c0f284d70a1e 0x64e05282410706 0xfcc05b805f06d5)) (q (w 0x17e1f8841d0856 0x6741c3863306a9 0x42c30c845500be 0x31c07881930c1a) (w 0xc00d80230196 0xac10a85f501aa 0x15ac120838304ae 0x79c13b844680bf)))) (q (q (q (w 0x34c2c740b7842a 0x44c03683a5019e 0x11640fc802f06ce 0x90405b81eb0612) (w 0x176c02684490076 0x106c21c85f50056 0xffc20c8445089a 0x37410a81df0896)) (q (w 0xfd402840b78bea 0x32c08a850c819f 0x15ac05b801b0046 0x17c120838304ae) (w 0x176c01180c680bf 0x17a05bc319015a 0x90412782510b92 0x45c11e4007800e))) (q (q (w 0xd2a02fc0cb0676 0x77a069c10f0656 0x37620b80d58892 0x14aa003c137000d) (w 0x55c2894113822a 0x7e62738113022f 0xfdc1e94007800e 0x79c054858483f7)) (q (w 0x11c40b086588153 0x101c0018050847b 0x8542fa8521088e 0x6c0dc42d584de) (w 0x93c13e80068373 0x11c34e40078482 0xc2411183ba8613 0x1c01b826d0bea))))))) (q (q (q (q (q (q (w 0x9041c182570056 0x10aa18cc37b0ad6 0xf340d0835b0c42 0x3bc1f6822b0cf6) (w 0xc640c680470612 0x1c01b824b0bea 0x15ac12082570056 0x15425083830c16)) (q (w 0x7c0c980c6831b 0xd420c9c56b002e 0x11ec111822b01a6 0x64c1fb82870612) (w 0x95c01580370bea 0xe0c305856b0482 0x34e00383ad031a 0x145a0c6c0170c25))) (q (q (w 0x13bc06981938512 0x11c2c040d382a2 0x95c01580370bea 0x1c2b582410633) (w 0xe0c18c432b8706 0x32a18cc56b0482 0xc2219dc017003e 0x17d40ce83550456)) (q (w 0x90412b802b006e 0xdae1c1860b0ad6 0x34e00380d30656 0xdc19d80cf0c31) (w 0xd9a067c5810056 0x82a195c311061e 0xc24215808b03ce 0x11c419580c506ce)))) (q (q (q (w 0x65c0cd813d0282 0x18c02e8241037e 0xfb41fb828904ee 0xac01b804707b6) (w 0x143418c8115037f 0x15ac00385f501a6 0x55c120838304ae 0xac2c040d3825a)) (q (w 0x17d41ddc38304ae 0x67430c820887a7 0xf4c286860b0c1a 0x934010803707b6) (w 0x95c01585f501a6 0x4b4003856b0482 0x9041dd40d38706 0x10aa1ddc5f50ad6))) (q (q (w 0x55c0694105820a 0x2240bb813481a7 0x32c0dd835887a7 0x6c0118133026a) (w 0xd6602586ae8377 0x6ec0fd43d58bea 0x6ee12883d3042a 0xdc01585f5019d)) (q (w 0x8433a40cf8c1a 0xd54126822b03f7 0x33c0ce838706d6 0x1c27384d7006e) (w 0x95c01580d30bea 0x33e2b582410706 0xdae04480e30269 0xf44115839f03fd))))) (q (q (q (q (w 0x17d42c0438786aa 0xadc18082cc873f 0x111a1f2c37903b2 0xfd60f383350ce6) (w 0x143c1fa83e50a21 0x21c04786450706 0x17d41dd81230266 0x8541c1860b04ae)) (q (w 0xf96120824f04a2 0x15f41fac08f0bb5 0xe0c12b802b009a 0x93c12882150ad6) (w 0x17d41f283ff8482 0x107c2e6818e87cb 0x48407180f10856 0x4d406580c706be))) (q (q (w 0x23400d857d0266 0x95c015825107ca 0xe0c305856b0482 0xf9402480ce87cb) (w 0x34c27040cf819e 0x15f404683fe81a7 0xce01983fa87cb 0x13da1ffc1a10c69)) (q (w 0x17d41f2841b82a6 0x33e06780d30092 0xcfa21cc6450a2d 0x10e4225c27502e6) (w 0x2241dd81230262 0x94410a8257011a 0x11861c18241049e 0x145c13a8185067d)))) (q (q (q (w 0x4d409181210376 0x17d430584610266 0x15ac1c182570056 0x9041278251042a) (w 0x9d60a985008377 0x95c09181310896 0x93c12882150706 0x158a0ddc1bb0482)) (q (w 0x2a2134c30d04d2 0x10ac20f818f04ee 0x48419fc0f106d6 0x6c09980c70196) (w 0xe0c12b802b011a 0x93c12882150ad6 0x2240dd436b8482 0xdac1dd81230266))) (q (q (w 0xd641c182690bea 0x90412b802b0bea 0xf920ddc3830ad6 0x33c06981bb0092) (w 0x47433340cf8bea 0x934154820f0bb6 0x17d41fb827d08ae 0x9041c182570056)) (q (w 0x34e18c856b006e 0xe1c1d0810f0861 0x17dc0a0827907a2 0x7c19d80c7049a) (w 0xc6406980170042 0x95c2b585f5000e 0x33c1c1860b0482 0xe840ae83d0802f)))))) (q (q (q (q (q (w 0x9042d4801681a7 0x2341fa4017819e 0x80a067c2150bea 0x41c13b80c50152) (w 0xfb42ed80eb0856 0xac1278251042a 0x15ac120838304ae 0x4cc0908363026a)) (q (w 0x31c19f80ca8153 0x4cc09080a90036 0x94410a85f5019e 0xe0c12b802b049e) (w 0x1162054c56b0482 0x11641b340cf886a 0x11240f383a5023b 0x5c40ef8447088a))) (q (q (w 0x4c404785e304ee 0x2a400181230266 0x93c12882150bea 0x2a6120838304ae) (w 0x13f40a981130a25 0x2a600b80070152 0x41e08781070855 0x31a082c10d0209)) (q (w 0x10ac08280f107f6 0x1aca082c5f507da 0x5d41da415d82e6 0xcc0644175873a) (w 0x32627383088067 0xe7a0ddc10b0b31 0xc6405441e7806e 0xce2fa80328153)))) (q (q (q (w 0x10aa101c3a306cd 0x176a134c0c5014e 0x9de1278251042a 0x586131816108c5) (w 0x98e025808d0af9 0x98c120849f04ed 0x13c02685f50092 0xd6608b84e6867f)) (q (w 0x15c1fd806d00cd 0x176c0f981f50626 0x9041c181bf049a 0x13c02683ed0812) (w 0x4dc28640578bea 0x10ac092820280cf 0x5941b3406d866e 0x30415e8165828a))) (q (q (w 0xcfc03340c1824a 0x15a101c0a90ad6 0xcac215821901ce 0x66c0cb85db018a) (w 0x8241268141027a 0xfb41208383037e 0x19c2fa804f009a 0x15ac120838304ae)) (q (w 0x15ac19f8007022a 0xcfc03380170152 0x1b200bc0a90ad6 0xbb4062830d0116) (w 0x19d405682eb0566 0x17d4026804f07da 0x15ac120838304ae 0x15e00b81db0152))))) (q (q (q (q (w 0x15c033c2230135 0x15e120838304ae 0x93416080670611 0xcfc003801700ae) (w 0x13c120838304ae 0x17d4054856b009a 0x10ac06082f0802f 0x174c087830d068e)) (q (w 0x15e1f6867505d6 0x5e00b81150405 0x514033c35f075d 0x1c023801680db) (w 0x5e054856b067e 0x9f400b409b8b82 0xac01081e68153 0xaac03783fa8183))) (q (q (w 0x176c0f9820f0626 0x8401580c10bea 0x15ac01b824d04ae 0x1c00b82410706) (w 0x1a2a060c0a90136 0x88c33383fb00ae 0xc6415682a900de 0x9340ee83f708ae)) (q (w 0x30400b85f50152 0xac04d8007006e 0x15ac120838304ae 0x5e0908618800f) (w 0x31a016c0270059 0xb412e8029004a 0x191400b81c0805b 0xa7421a819902f2)))) (q (q (q (w 0x10b41a984670546 0x9941e9821508f2 0x36c089824f04a2 0x85c1a94017822a) (w 0x5a02bc447041e 0x1c2fa82410092 0xe4c0d685e4802f 0x26e27c850f00df)) (q (w 0xe9c04d83790779 0x48426d82dc8137 0x23404483630246 0xccc09a813109f6) (w 0xdbc0b483930722 0x140a04dc09b0bca 0x14340d5809b02a6 0x145a04dc28d0bea))) (q (q (w 0x26e136809b04ea 0x2a6289815309f9 0x155428683e10aad 0x2a4120824f0136) (w 0x9041c185a90092 0x143204dc017000e 0x2a614a841b052a 0x30604481830269)) (q (w 0x26c00380170151 0x86c09183f6802f 0x944242813303ba 0x1a6a04dc08f049e) (w 0x26c0ee81230452 0x17d412082510266 0x23c0168049011e 0x1c1208383002e))))))))) (q (q (q (q (q (q (q (q (w 0xf6026803c802f 0xd0c131805904ee 0x904127811f0262 0x26e00b85f50092) (w 0x5c04d808f0949 0x894116864e802f 0xedc10b84470137 0x178c00b40a985a2)) (q (w 0x2b417040178482 0xa740e5825c8247 0x119c200838300a2 0x10d4211818f085a) (w 0x18e209ac0c70bea 0xb54151825d05b2 0x58c063818f026a 0xc011801b0252))) (q (q (w 0x10a4211844503be 0x9942fa8383086a 0x9041278251042a 0x6c210818e8253) (w 0x1442c084030046 0x8b412e82db0076 0x17d41c181290452 0xee120825106c6)) (q (w 0xb406a841705e9 0x85401d80050002 0x9041c1824f04a2 0x154201dc017000e) (w 0xec120824f04fa 0x26c10a86308077 0x66430a40d58bea 0x974085861905b2)))) (q (q (q (w 0x1440c780cb018e 0x108c00180230036 0xf1c19a811c8217 0x10040858446823b) (w 0x35414d8435085a 0xe0c01d832b0bea 0x94410a800704ca 0xc5206ac241049e)) (q (w 0x974012802901ba 0x111c06ec0010452 0x854223410b8002 0x93c1c185f50656) (w 0x4a6120825104ca 0x6c028805f04b9 0x100409480030046 0x854085842d08ca))) (q (q (w 0x93c1c185f50656 0xec120825104ca 0x1842001c007002e 0x35400184e1029e) (w 0x99413682150216 0xe0c195824f04a2 0x5c00385f50482 0x1382001c5bf0076)) (q (w 0x55c1f1403b884a 0xcec2fa805680a3 0x17e2fa844680af 0x10418440d58042) (w 0x13540a984d68253 0x5c01d413580a2 0xa8c02b824c8077 0x135c199864f022a))))) (q (q (q (q (w 0xe4c0da85e507be 0x13b427384d5074e 0xa54149828d0482 0x83c13f4057851e) (w 0x92c0a884fd01aa 0x93209ec28f0526 0x90409e814f84fa 0x184402b805100ae)) (q (w 0x5c00380030076 0x26c08986308007 0x4f6026852c80af 0x8c00d81150195) (w 0xe0c08581ff07ee 0x4f42fd818f8536 0x15e1c18057033a 0x6662ab85770a19))) (q (q (w 0x49e09386990279 0x31c0f5813f04b9 0xd9c1fb80230036 0xa6c1208459024e) (w 0x8c00d80c6827f 0x32a063c66b07ee 0x19dc011801b021e 0x4fc09383a107ee)) (q (w 0x31c05380ad08b2 0x10d421681ff089e 0xa6c2fa82410216 0x138402b8199022e) (w 0x85413682650706 0x17d4120824f04a2 0x6660ab851680af 0x18c4112822d0c9e)))) (q (q (q (w 0x1d403241ab8ac6 0x7406580e3021a 0xfdc33b80230036 0x49c1d08167031e) (w 0x29c0568459027e 0x1034227840b018e 0x10d4216843303fe 0x13ac08581ab0536)) (q (w 0x99410a80570ac6 0x9041c1824f04a2 0x55c28c401b8bea 0x15e0138314803b) (w 0x15c12e40658156 0x10441ee804f0156 0x1d619780a280af 0x1134051c0ad03d5))) (q (q (w 0x10642228065018e 0x7d40fe827103be 0x842fa83830197 0xdc02785da81c7) (w 0xe0c0fa80e304ba 0x5c00385f50482 0x28c12e40e38042 0x114c002804d0cd6)) (q (w 0xa74233846900ae 0x17d4120838301c6 0x28e0108017000e 0x37412e80370bb5) (w 0x28e05181f30452 0x17d412083830042 0x1c00b80030036 0x44c143863081c7)))))) (q (q (q (q (q (w 0x15a086c22904c2 0x98414e8467008e 0x934086825d006e 0x6c12083830bea) (w 0x5c00180e30136 0x4f40e740e3800e 0x97a086c383033a 0x18c1ca413f833a)) (q (w 0x59e09f801a80c7 0x38a0c7c0cb0539 0x1c00b800302ce 0x7600e84ec81c7) (w 0x842fa82410145 0x59e02a81a88147 0x3b206fc05501bd 0x1542f040ed80aa))) (q (q (w 0x6b602a83748353 0x46a005c0550015 0x154007411b80aa 0x4e02a8012801f) (w 0x41a02ac0550171 0x19406c81250826 0x7ec032c44f0686 0x2e6010824100ae)) (q (w 0x6d614d84e70082 0x41c21a83250699 0x68422c807d0856 0x4f409380a70796) (w 0x6d408b80b90cd6 0xa6c14c85f50482 0x49e1c1801b0146 0x74286857709c1)))) (q (q (q (w 0x38c051824d04da 0xe0c00380170036 0x7612083ad0006 0x13c01b85f50191) (w 0x28c08b83088147 0xe0c12e8037009e 0x5c00d80e30bea 0x934003801d0536)) (q (w 0x28e12083ad0006 0x10bc0e883a10bd9 0x17fc087844f08aa 0x6000833b03d6) (w 0x402b80650ce9 0x7414d85f50706 0x45c05182550482 0xeb4001801b01c6))) (q (q (w 0x6c0208007002e 0x1c1d68003002e 0x41a000c01709c2 0xd2c1a9811d024a) (w 0x1960ff820f042e 0xfb41fb80a3822e 0x17d4010803707b6 0x19627380648193)) (q (w 0xfdc1f683db0192 0x49c12e8037009e 0xe0c12080010042 0x5c001801b0bea) (w 0xa6c14c83ad01c6 0x28a000c007003a 0xa6c14c80e30482 0xf6c1f680c7003a))))) (q (q (q (q (w 0xe0c33585f50baa 0x6c0108001015a 0xeb40018007002e 0x31c1f683db00ca) (w 0x6c2fa82410042 0x7414d8299002e 0x2b42ea866b000e 0xe0c1d680030002)) (q (w 0x9341ac812880cb 0x405685d500ca 0x6c071801d0536 0x5c00383830482) (w 0x61d680030bea 0xcf200ec12502c9 0x85c1a5835301ea 0xa4c1fb81ff041e))) (q (q (w 0x1c000828f052a 0xc010805708fa 0x9042fa8017075a 0x2e412e40658706) (w 0xe0c1208065009e 0xeb400185f5002e 0x19600380010526 0xbcc27240a3822e)) (q (w 0xd9a05cc4d709da 0x74422080c98c12 0x29c0f5844f08ae 0xe4335813d04ba) (w 0x2e40518005009a 0xa3400b83830482 0xa5414983ad0006 0xfea051c0070002)))) (q (q (q (w 0xa4c0ff820f0cde 0x92c0038001051e 0xf9c2078315018e 0x17d41c1866b0baa) (w 0xc01080ad002e 0x7dc05b40f5875a 0x2b433585d501ea 0xc2fa83830146)) (q (w 0x4120814f075a 0x28e000824107d2 0xfdc03881a703fd 0xd9a07ac0210bea) (w 0x7aa083c1d108de 0x9740cb8107089e 0x140268039027a 0xc1c1824100ca))) (q (q (w 0xa3c14a8293075a 0x19605180070002 0x11c40e2813b06cd 0x53a083c6430c32) (w 0x28c089824100ca 0x41c06340658002 0x10d408584590cfa 0x94415282790a42)) (q (w 0x9040898065049e 0xc2fa80170706 0xa3c14a8293075a 0x19600080a3000e) (w 0x1c412683c10561 0x41e2fa818d04fa 0x93c1288279016d 0x2b433585d5020e))))))) (q (q (q (q (q (q (w 0xc00080a300ca 0x17d41c18241075a 0x83418080ec8003 0x19615b837d03b2) (w 0x29c01c80c90279 0x110401080c707ee 0x1a0403e810b0147 0xa3c14a829303fe)) (q (w 0x156c032856080fb 0x16c158406589d6 0x85c03280b7876e 0x92c0008017041e) (w 0x31e2f5856280cb 0xe0c120806500f9 0x31c2fa8017000e 0x2da032c0010496))) (q (q (w 0x35403ec20f042e 0x406380650006 0x92c003828f0526 0x266074809880cb) (w 0x1961208065029d 0xad41b3815f084d 0xb4404c840f082a 0x17ac06a82670d7e)) (q (w 0x14010824b0006 0x1c00b80dd005a 0xd9a05bc3830482 0x77c01c8445056a) (w 0x90406a82670c8e 0xc2fa80070706 0x13f2064c0b70042 0x84206ac4e702a2)))) (q (q (q (w 0x1c05b80c903ce 0xe0c00b802101aa 0x9418a40b78482 0x19b406c825d0052) (w 0x7ac12e4025805a 0x114c01281e70193 0xa7423384690822 0x7cc0fa82170b4a)) (q (w 0x1c1c18241016e 0x841258003002e 0x904001863b00ca 0x42c065825c816f) (w 0x1c1c18241009e 0x17d42ed85f5002e 0x32c06e85da8197 0x5c1c182410082))) (q (q (w 0x8405b80070bea 0x13aa065c24b0bd6 0x5c06580dd8332 0x9405140cb8002) (w 0x11b420881d108a6 0x8414e846708d2 0x28c2d280dc8147 0x32c0f981f5042e)) (q (w 0x5c00383830482 0x2dc03280010bea 0x9409440a38496 0x117420c8451008e) (w 0x17d400b838303fe 0x1c120824d04c2 0x904051824d050e 0x904051863a804b))))) (q (q (q (q (w 0x2dc0d584ea816f 0x5c01281f30536 0x98403280010bea 0x1c12080a3049a) (w 0x1961ce85ec804b 0x93401282890ac5 0x9600082410146 0xa4c2fa807d088d)) (q (w 0x8413d8007051e 0x5c1ac82410ca6 0x1f6000801701ba 0x28e1b780ff00d5) (w 0x1f400b805109c1 0x51419b81a480a3 0x48c16f83630be2 0x8a40c740b7815a))) (q (q (w 0x119c21d807d016e 0x1c1fb837300ae 0x17d40c68289049a 0x2b433585d5002e) (w 0x9041c18051004a 0x5c06e801706b2 0x1462e480258002 0x14400183e90035)) (q (w 0x9400b80070482 0x17d40c080a88007 0xc13d80c7000e 0x90432980210002) (w 0x85c08585da8037 0x35412682d1076e 0x10402382890302 0x5c00383830482)))) (q (q (q (w 0x312012c0030bea 0x186404c82090282 0xf9c1ed825d081e 0xd7c14e83430452) (w 0xb441d983b708ce 0xa242f8818100ae 0xe0c1208041008e 0xc2fa8017000e)) (q (w 0x17aa00dc0250036 0x6e00d80518512 0xc00d813f0049 0x960cd842e8037) (w 0x3d200dc01b0b91 0x93410780410216 0x1c413e82b1049e 0x17d400b83830482))) (q (q (w 0x1c14782930ac6 0x4001801b01c6 0xe00b81348003 0x82406280f70855) (w 0xca4016810507da 0xedc0208047057e 0x6042f885c9049a 0x17d41c182410512)) (q (w 0x6e02880030002 0x19402bc10504d1 0x17d41f682bb0652 0x17d41f6805680fb) (w 0xd6c0c483b480af 0x1f40ba82c300ae 0x117203ec383005a 0x1c1b882bf0d7e)))))) (q (q (q (q (q (w 0x11c03e85f507da 0xa2412685cf0082 0x2a600d80010482 0x1b205bc289076d) (w 0x16c030803301e6 0x2a4112822f016e 0x17d41f6842b014e 0xaf4032808b000e)) (q (w 0x11c03e82bf0706 0x90412685cf0082 0xce000801b0512 0xafc01980670685) (w 0x934020804700fa 0x6c12082890b9e 0x32200dc0510002 0xce002804d05da))) (q (q (w 0x22c06c80f3085d 0x1adc12e81250286 0x13c1a180ab005a 0x10d4228803307da) (w 0xe0c149828f0d02 0x14605c84ea8067 0x2b400e83170d4d 0x761c182b305d6)) (q (w 0x74286815700a1 0x10f400ec28d0482 0xfc421d801c80a3 0x22c11480d901e6) (w 0x1adc12e81250286 0x13c1a180ab005a 0xe0c028845107da 0x17d40ee80330082)))) (q (q (q (w 0x904127824d03b6 0x5c00d80030002 0x68c33b401d800e 0xb409281430116) (w 0xfb402783430156 0x7414c829b08ba 0x9340ee81db0082 0xe0c1208003049e)) (q (w 0x9f400085f5000e 0xc00b81368007 0xd9a001c0030a1a 0x45434382b3047a) (w 0x79c07a825d0072 0x762fa84350706 0xe6238816d0cb5 0xd9c1f981630c1d))) (q (q (w 0xb415e80710072 0x1a0421a801d000a 0x93c12681dd03b6 0x17d400b83830482) (w 0xa54149801b0002 0x9f40018007051e 0x7740ed8032800b 0x17d40038241049a)) (q (w 0x1613e80050002 0x6c2aa401d8076 0x26c318401b800a 0x3141ed80d68067) (w 0x15a01cc0ad0d6e 0xd3415f831f005a 0x153c1c883df0666 0x6540cd81970072))))) (q (q (q (q (w 0x17d41c181150412 0xa342ab83a70082 0x6c00e8005000e 0xc12681dd049e) (w 0xca00dc0010482 0x142fa8261050e 0x1600380030036 0x7740ed868d0219)) (q (w 0xa6c14c80010bea 0x140ce813d000e 0x61c1801d0006 0x4126806304a1) (w 0xc00e8005033a 0x5c0fc40018482 0x47c1a140018002 0x1012002c6610007))) (q (q (w 0x169c20240078b52 0x1200bc0010482 0x13c2ff40058482 0x66c09e81c507da) (w 0xd7c097401b8706 0xb6218820a803b 0xce0008159098d 0x70201cc3030bb1)) (q (w 0xee09783b901c2 0xeca028c2d70169 0x384247401d803a 0x4942c280eb038e) (w 0x6c07a834306c6 0x425d80710082 0xa3c14983c30042 0x5c12681db0d02)))) (q (q (q (w 0x6e0ac85f50482 0x1c4158820f088d 0xa3c14985f500af 0xf0c120824d0042) (w 0x131a00dc01b002e 0x6e0ac801b0002 0x37c1c881b30145 0x6dc31f405b835a)) (q (w 0x6e0a8801a80c3 0x7c2031c0c309a9 0x8d412e84e503ca 0x3d4158804f03d2) (w 0x1403880410972 0x41c181db03fe 0x93c12681d90bea 0xa3c14982410036))) (q (q (w 0x30c2714005802e 0x5c00d8063000a 0xae40108056800b 0x17d4149828f000a) (w 0x90400b824f049a 0x93c02484e0800b 0x1600282410036 0x162200bc06100b5)) (q (w 0x41e180490272 0x6e13e8005800a 0x9f427040578066 0x13da002c057000a) (w 0x402bc4c702aa 0x56c286405b8036 0x131c02d811f0c8a 0x1600280010036)))))))) (q (q (q (q (q (q (q (w 0xd9a00dc0010af1 0x554281405180a2 0x904003406189a6 0x5841b340078002) (w 0x4c42b683f7057a 0x1a031c2510266 0xcc003c0050c52 0x172c003c00709c2)) (q (w 0x19602480068067 0x8c07380630cf1 0x15f4098824f04a2 0x47c001856b009a) (w 0x90403280330036 0x1c00280010706 0x66c2cf401b8bea 0x189a019c33d0b66))) (q (q (w 0xac031c5f502f2 0x95c1208251049e 0x194002856b0706 0x16003801b0482) (w 0x6e0cd81090389 0x142032c0bb0905 0x51c0a483c90346 0x1960eb806480a3)) (q (w 0x942036c5f30381 0xac003806307aa 0x15ac120838304ae 0x18e000857900b6) (w 0x1c03183d5049d 0x9041c182570056 0x7aa02dc05b0ad6 0xf2422a836705ae)))) (q (q (q (w 0x1440a481470846 0x19a2028c29b04aa 0x94409982150046 0x14412e804d0092) (w 0x41c182990536 0x17d41208003023e 0x14602d8007000a 0xfb421581a3070d)) (q (w 0x34c01180e707ee 0x92c10a86270266 0x16ac2b5804d091a 0xc08f838300a2) (w 0x1c00285f50482 0x1c12085a700b6 0x13340ac84e6800b 0x162a003c0050002))) (q (q (w 0xe0c1b3811f0002 0x1c18782410622 0x2741d54001800a 0x1e07e82e2800b) (w 0x1461a982270699 0x1b202dc26b0515 0xccc1734063833e 0x1f616282a880db)) (q (w 0x942036c1e500d9 0x22e09982770046 0x25a04dc3070179 0x65c012409d8d56) (w 0x28e22d8166804b 0xe9c1eb823109e1 0xb1c03a82cc8153 0x198422b407586f2))))) (q (q (q (q (w 0xe0c120824f00fa 0xda41b6800680fb 0x6541cb83bd0392 0x884115867b079a) (w 0x9b413c826f0d0e 0x15ac0f2802b00fa 0xe0c12082950b36 0xbfc2644007878a)) (q (w 0x2ae17f84c680fb 0x417785f5000e 0x76435882cc800f 0x5a402480b78b0e) (w 0x1f41bc82b7000e 0x1e0ad800105de 0x56c05cc2ff0995 0x1e00080070177))) (q (q (w 0x125a05ec2ff09a5 0x74c03a40c785fe 0x9ac00780130016 0x31c05184f10152) (w 0xe442ba857f043a 0x1f41bc82b7017a 0xd0412d407585de 0x31c05181a90153)) (q (w 0x1d603a807d017a 0xb92064c2fd0a99 0x56c03a40cb8682 0x400380bb025a) (w 0x1d617f84b8800f 0x56c003800102ae 0x11c0158258800f 0x166c2b582a9006e)))) (q (q (q (w 0x9f414a8241049e 0xf8405e82ff098e 0x1e00380010bea 0xae0f180a10071) (w 0x22c09880590079 0x47c1208049049e 0xde120811f0686 0x1332003c15b000d)) (q (w 0x1c00082ff02b6 0xe617f84cc800f 0x1e00382f70001 0x6a40c881670151) (w 0x16617e8000807b 0x135c2bc8505006d 0x1c02c800105fe 0x37c02a80ca800f))) (q (q (w 0x7842ce40378722 0x1c17f857080ab 0x29403640078002 0x1b61c7813c80b3) (w 0x1a2a045c38b0c99 0x73433a40a185f6 0x2ee1c582c88153 0x1da059c38f0165)) (q (w 0x61c3414077871e 0x32e2e3857e817b 0xcf2069c2f90189 0x1641aa40d58bfa) (w 0x16614a859b0176 0xbbc0248179016d 0xa3c02f40b78002 0x16f40108225041e)))))) (q (q (q (q (q (w 0x1c4126824f0562 0xae4003824104fa 0x2ac000803900fa 0x67402c40398002) (w 0xe202fc4d509c2 0x170406440ab82aa 0xe40ac80010922 0x32617b84e48177)) (q (w 0x4a06bc2f70a9d 0x26c00a812b0492 0xdc015805503da 0x17c27683a70722) (w 0x2ac1bc82410936 0xe415b8005000e 0x2dc00082ef0176 0x1c05d8379056e))) (q (q (w 0x3242e080d6800b 0xe2002c001000a 0x1aa002c00502b2 0x5f421740078062) (w 0x60c217402b82da 0x484098403182e2 0xcc28e834e806f 0x17d41c78293051e)) (q (w 0x6bc02c40338902 0x22403b4039852a 0x1562fa811f011e 0x167a02cc24700d1) (w 0x122202fc1a3014e 0xa042c24069822a 0x1de02785dc80d7 0x22601f804507b5)))) (q (q (q (w 0xac33e40318062 0x66c08181c48137 0xe0c03c409b8136 0x70c088802480f3) (w 0x1e41574025838e 0x9cc1564079852a 0x6c01540ab851e 0x9205bc435004a)) (q (w 0xf842dc40258056 0x2ee0cf81c08057 0x32633f80310959 0x2541f8816b025d) (w 0x24c05a85bb083a 0x167c0368147009e 0x1654127404f823e 0x25608a86a28127))) (q (q (w 0x137a05ac0a70d75 0x117a06bc4dd000a 0x1432e40d9800a 0xc741dc40dd8c36) (w 0x1427940df8646 0x428540e389ea 0x3d6002853081d7 0x11fa07bc17b0381)) (q (w 0x3f60ca819d029a 0x12a407fc00108bd 0x41600680090022 0x34004801108bd) (w 0x20c00880fc820f 0x20e040800d0012 0x56408080f70029 0x2400880c7019a))))) (q (q (q (q (w 0xbbc040807f001a 0xcc25540fd820a 0xc026866101be 0x95c0bd811f0262) (w 0x40423f801504ba 0x3340aa815903ca 0x31c1c880bf05d2 0x90407e808308ea)) (q (w 0xbbc2548383020e 0x214040807f020a 0x4423584b10946 0xce257800d0012) (w 0xcc25a80d908ed 0xce00680090022 0x125c0ac85e30029 0x129c120800105f6))) (q (q (w 0x4406c84b50066 0x11da019c00d0012 0xcc00680090022 0x1360bd86368067) (w 0x47c021804b0121 0x206122824e80ff 0x192a041c283076d 0x2161cc819d0b5e)) (q (w 0x129c000815b018d 0x4400484770066 0x3b42214009801a 0x110a006c2ef05fa) (w 0x3617e800d06fa 0x81430d82ff01fd 0x4600482070402 0x19423f811f0b85)))) (q (q (q (w 0x10dc0ea800105ee 0x11cc30d845f0022 0x814100820701ba 0x3407f40118012) (w 0x186c0e981d701b2 0x241008205040e 0x34a006c011002a 0x47c3284011822a)) (q (w 0xce0c3801c802b 0x712032c1810c55 0x1372048c355054a 0x1312063c4df0002) (w 0x1612069c4c3000a 0x70c1db80f30426 0x36630285ef038e 0x5fc0e080e50761))) (q (q (w 0x2e617b80b881bb 0xffa02cc38f00b1 0xe3c03b40df8716 0x5e004801680ef) (w 0x1fa042c37f0109 0xe3c027407f8bea 0x3662f580d8809f 0xb2a072c2ff09a1)) (q (w 0x92c32a801d0636 0x3200ec17b03b2 0x33c1b3400b8016 0x3a4198400d8656) (w 0xeca067c1850d4a 0x312074c39b04c2 0x1429a40c58c02 0x87c01a40f38a86))))))) (q (q (q (q (q (w 0x47c0ad8438806b 0x394332815909d6 0xc42be40e58002 0x3942a440fd8662) (w 0x55c28540ff8a76 0x197c2038052820b 0xd94121824503fe 0x4261c482a6820f)) (q (w 0xac203ac075018d 0x31e141818101b2 0xaa206cc19b07d5 0x1384085c2370526) (w 0x138406b84eb0506 0x187c14780c6821b 0x35c27584d900e2 0x2fc202810d09c2))) (q (q (w 0x21203ac4df00ea 0x89c32f40858302 0x122c0d783cd0306 0x94c1ae8243041e) (w 0xaa41bf80490b52 0x18a408240d784fa 0x29c06241058a7e 0xe441d483d8814f)) (q (w 0x4360ab8074818b 0x2087c2250561 0x61c35240b98172 0xe0c1c085428223) (w 0x45e0a880748227 0xe3207ac0f50a7d 0xfe42c2411d86be 0x31e07480c68247)))) (q (q (q (w 0x1fa027c0f1009d 0x1684099807f8052 0x47c0ce838b0116 0x51c03f81448117) (w 0x66c06a407f823e 0x1dc06440d5833a 0x23c08f85f5014e 0x604268408f871e)) (q (w 0x3c00540c9897a 0x14285400b8026 0x174098400f8a12 0x60408f80650ade) (w 0x4605680108027 0x1172032c19701b1 0xd0c1f683b9064e 0xd741cd803f008a))) (q (q (w 0x8cc1d9848b076e 0x116085811f030e 0x34206cc0bd0219 0xc6c10680670686) (w 0xadc1be82c701da 0x1f4020804705fa 0x1d40ec85bf0172 0x39417780bd049a)) (q (w 0x131406980010482 0x1a023c4c304fa 0x11c2bd40078542 0xc740884047898e) (w 0x1f61bd807480cf 0x1d205cc15900e9 0xc440224075820a 0x61c2fa82830766))))) (q (q (q (q (w 0xc8c3558098808b 0x140724099863a 0x94c10b810681a3 0x43428540e5849e) (w 0x5ec00e85b681d3 0x167a00ec27b0b62 0x3b61c280f901f6 0xedc1ce831d0139)) (q (w 0x31a04ec3b30466 0x131c06482ad0526 0xa0c0a540c7898a 0x9cc03540c9830e) (w 0x12fc06384d080d7 0xa0c26384bd00e2 0x3b41e740c789a2 0x3c628e834a81db))) (q (q (w 0xcc207dc06d0075 0x31c263410581c2 0xefa023c04701a6 0x11a014c59f0052) (w 0xe2c07640c782b6 0x142a540d38346 0xccc03d40058a7a 0xd8c27a80af05ba)) (q (w 0x1514098848b068a 0x6a407781690a3e 0x12a401e811301e6 0x124297403d85fe) (w 0x2d416e403d807a 0x31419984f501e6 0x16c145836f00de 0x28c2fc8575043a)))) (q (q (w 0x2342a0817106f2 0x24c1ab8361048a 0x9f41f480c107de 0x2fc254851f0a8a) (w 0x14bc01e853f07c2 0xf6297804905fe 0x125202dc11709e9 0xbfc000406f851a)) (q (w 0x20e0c3808280f7 0x167a049c0a701f9 0xe9c065404f809e 0x29e06885368147) (w 0x34202fc38b00bd 0xe1401440af850a 0x2fe18680d48053 0x4cc30b0131))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,6980034645),(1,391858251249393671),(2,17047724158),(3,140201625632913),(4,163),(5,14631420108),(6,20273120512623192439384296576933969970),(7,16980115520),(8,463906499438387236),(9,572025876515315765),(10,562985691240636452),(11,140754602934444),(13,35737819275296),(14,70126146709437536547643445),(18,14905446628855638245408),(20,34088551882759),(21,1148557009174118593),(22,32040297805993102333558828),(24,32038969464754120205443078),(25,68725651185700),(26,995409880616927377),(27,32989308690452),(28,70126220505421030774784055),(29,16616688747296235092697038377055305734),(30,9408978994406239936553),(34,4612122915423690072104),(35,1376296),(38,4686035998007666155573),(39,1315888263386586928308278557191955302624665640),(40,59380607868976),(41,84024698282161779601981458),(42,17614035657403322253988199937570127876),(43,6442893352),(44,51682885427219),(45,5771804724),(47,571987392802971689),(48,139646432886824),(49,4686022498752313917487),(50,14352044306644888641580),(51,69827377799221),(52,53330676457513),(53,262472608211071987804788867116),(54,47832917008403),(55,122610378350672),(57,35665710034617308832768041),(58,51682818564148),(59,391843407506776071),(60,572010484829118496),(61,5839167529),(62,16980549684),(63,35666484901452295575085077),(64,50583239294995),(65,68726725287989),(66,69827377504311),(68,1823994136525709318),(69,38386567995586860485615652),(71,32040371597466399528099881),(72,38387453493360987906490416),(73,19608263130756973679159397487015657478),(74,53330676514857),(75,10773348923201055662084),(76,37782953514402599168942084),(77,14905446628855638204448),(78,20771337597356400662571190830609244164),(79,572024229194113079),(80,463901001410486280),(81,9445881522748867059900),(83,8322375767),(84,3763487110841554223108),(85,53332421566496),(87,67076048461901),(88,463906499438460975),(89,468430991934283783),(90,2150098843603716459575852614696964),(91,262470492037476332793661677600),(92,1384500),(93,571992890830880815),(94,8389304373),(95,274853519207739438184538759212),(97,53332018733109),(99,1581096),(100,68725986730004),(103,572025875844210733),(105,572024226576769071),(107,314468810091798112895806922805),(108,12953034837),(109,57180980633648),(110,563017027993190445),(111,69825297080375),(113,16980033590),(114,1416257951496762858236700938436683053010354196),(116,5771886644),(117,105560096284736),(120,1010192321501883865282869149762),(122,2072672),(123,562985691710398512),(125,136127403461629531132149080333460577779718),(127,2064508),(130,270246217769164845),(132,572025877991931983),(133,53332488675407),(134,1581108),(135,436901396831920160),(139,1499188),(140,76473782561597640269111313),(141,869296994543485073),(142,563009331411722291),(145,20771337592412197324946041076980236332),(174,68723436593188),(201,1135012665455452224),(220,468412297619251205),(221,35737148137504),(239,1459221259950268420),(247,562985691240636436),(255,15053020595190753755202),(284,6510190624),(306,52232909922324),(359,77380587570812985120686244),(443,77380661434355422500454590),(494,1769950938648330244),(510,3318025),(514,4295393320),(536,1842030525603495980),(543,38085074311363111413989420),(548,3318085),(557,1148557008569901229),(581,32989040254996),(588,56631627399206),(590,139653278580841),(608,53332018831392),(659,35738154770464),(686,53332421550148),(702,30240126828564),(710,572010483352526896),(712,69827377766453),(713,571992890495352870),(720,571992890495377446),(721,572010484829167686),(726,562985691106377760),(730,35667370430758767011749926),(735,53332153114644),(751,79170474745897),(759,68725651284027),(762,67),(774,69825297129531),(788,53332622876737),(791,486445940870610961),(798,4501537032622733451317),(800,35737685082132),(805,571992890830938160),(808,562985691106394148),(817,170161456337575601869779096912309474443270),(820,262470492037476332790507159556),(824,1491063),(854,68726725238869),(860,32947065962167475334619174),(862,35738289143849),(864,68723839320109),(865,262474118076930293647676858374)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2601695,get4 s2601695 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2601695 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (w 0x152031c39900c5 0xc140234055811a 0x3060aa8046811b 0x11a05cc0b9008d) (w 0x4743284047819a 0x32e0008530818b 0x2f429840cd85ee 0x34607a8555022e)) (q (w 0x6840b9806d0cc5 0x35608f839901be 0x494218818100c5 0x37414c800d03fe) (w 0x434286819d013e 0x33415c85510a46 0x9040848399015e 0xe0c06884f70a62))) (q (q (w 0xb2006c0f50aaa 0x34c001863d01aa 0x904084800d019e 0x154429182b90a62) (w 0x34427b80cd0732 0x3607a85550706 0x155400680670a99 0x214286400d81ea)) (q (w 0x34427b800d021a 0x2e2006c0f50aaa 0x66c0c081c10206 0x3d42aa811709ee) (w 0x2c4027803a805b 0x1cc01481c100da 0xee1c1819b023e 0x304027c2ff0195)))) (q (q (q (w 0xb40bd803b09ee 0x15542a885230a1a 0x3642aa402d81ea 0xb6298802d01ea) (w 0x8601180210af9 0x3da011c04f018d 0xc8c0ae8015087e 0xd240654015818a)) (q (w 0x342a880c5002a 0x143407a8555005a 0xa407d400d8046 0x7c04b840f00ca) (w 0x38402b811f03de 0x15540bd85510a46 0x34011850d01ea 0x17404e4015809e))) (q (q (w 0x154408f81ef003e 0x13c006817b005a 0x3d42aa80150b5a 0x13c02b80230a1a) (w 0x32a006c04f0172 0x16d2006c00d05fa 0x3ac2844015815a 0x36006853e8047)) (q (w 0xb6279800109e9 0x3fa01dc0c30019 0xec007804f817a 0x94044864080af) (w 0x47c05880b300e2 0x146c29b80c109e6 0x142429785310a6a 0x15c29a82f700ae))))) (q (q (q (q (w 0x1440918352804b 0x1c405540518d5a 0x31c01280b880af 0x2e14f800a804b) (w 0x145c060804509dd 0xec286800f0a16 0x43c05b403b818e 0x13042fa827d0c52)) (q (w 0xee01d80b8808b 0x2dc11b8293055d 0x13cc03880570472 0x146c29b80c100af) (w 0xec28485310a5e 0xf4285403b818e 0x10e0218080807b 0x1ec29f80c30079))) (q (q (w 0xd3201ec04f0076 0x142027c0b50d72 0xcdc00c80518132 0x45400a80110142) (w 0x14200ac2ff0d82 0x149c00d817f02de 0x5200dc11505fe 0x561c086bd02de)) (q (w 0xf401d807b00b5 0x66c04c83b680a3 0x6c00a85ef037a 0x454050801904f6) (w 0x9c24c40158022 0xff4224802f03be 0x8e4022809b0aba 0x28400c80ad00e2)))) (q (q (q (w 0x4642a28011022a 0x1ec29f82ff074e 0xf400a80ff00fa 0x1ec29f85450a3e) (w 0x150c074803b00a2 0x4601d807b007a 0x6e4020804f03bd 0x994224816d017e)) (q (w 0x26c29381c50aba 0x1c411c80450376 0x151428f807501b6 0x45417f807b0a7e) (w 0xb4c01d8051007a 0x1ec01e80e90022 0x25429840118076 0x560bc803b0022))) (q (q (w 0x24a00cc1530a11 0x6200dc385023e 0x6600884f3002a 0x6c41bb806f0055) (w 0x18bc1a8831b0666 0xbfc24985df0476 0xf84008803b0a62 0xb3c08d8034804f)) (q (w 0x28c19681e10316 0xae1bc83e1047e 0xac003800b002d 0x23c043853308b6) (w 0xf8401381b10036 0x2429d80150a12 0x1dc17f851b0a6e 0x14bc01d8019023e)))))) (q (q (q (q (q (w 0xe6c33440078022 0xecc00f803f0642 0x32404180330216 0x14dc00381870506) (w 0x47c03b85310a36 0x44297803b0032 0x14dc02b8117000f 0x1424298852f0a36)) (q (w 0x1e0088007021a 0x1004129802107b9 0x17d4014805300fe 0x1422004c043023e) (w 0xc4099400b8326 0xa43614011825e 0xce414b83cc802b 0x660b58036802f))) (q (q (w 0x6e24580e70af9 0x7e0bb81050c95 0x8609081710261 0x560ce80150b41) (w 0x1272013c0a70a89 0x14642a58001003a 0x2a200ec0070a7a 0x16fc02180030096)) (q (w 0x2c28582410b46 0xe6400980170a12 0xe1c283ad003a 0x5408080f90121) (w 0x240438019008e 0x294297808b00fe 0x67400f85930072 0x3fc013800f000a)))) (q (q (q (w 0xb4c006808d0006 0x31c1c2811f000e 0x13bc02684f28007 0x1600680030182) (w 0x2e001800700c1 0x16005800501fd 0xc00280c101c5 0x54c2854003818e)) (q (w 0xe0018024800b 0x2e00181030175 0x3c2007c2ff0005 0x2421880e50796) (w 0x6c01082970522 0x17d402480d704fa 0x42004c00300be 0xa5406f805900aa))) (q (q (w 0x47c01385f500ee 0x22008c00300be 0x1514006802d0ce2 0x26003854b0a5e) (w 0x1ec29e85910021 0x1c001800d0012 0x1a40024009805a 0x1600680090006)) (q (w 0x6ec03c806b0559 0x17d40bc80710016 0x3414a860d0a6e 0x4003853d0006) (w 0x54c0114001800a 0x600780090002 0x45a001c1150b19 0xc2a540058002))))) (q (q (w 0x2627a80070076 0x26004800101d1 0x14f2005c07b09e5 0xec005800300f6) (w 0x1012001c0070012 0x4086850900f6 0x1400680030012 0x0)) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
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
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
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
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  intro h14 h15 h28 h44 h56 h58 h60 h64 h76 h79 h92 h100 h108 h120 h188
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u75 := (R u108 (R u92 (R u76 Z601 76) 92) 108)
  have u74 := (R u108 (R u92 (R u76 Z607 76) 92) 108)
  have u80 := (R u108 (R u92 (R u76 Z610 76) 92) 108)
  have u68 := (R u108 (R u92 (R u76 Z611 76) 92) 108)
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u107 := (R u108 (R u100 (R u76 Z2258 76) 100) 108)
  have u106 := (R u108 (R u100 (R u76 Z2264 76) 100) 108)
  have u112 := (R u108 (R u100 (R u76 Z2267 76) 100) 108)
  have u124 := (R u108 (R u100 (R u76 Z2269 76) 100) 108)
  have u57 := Z2912
  have u121 := Z2913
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
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2601695 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u101 Z1890 101),Z3424,(R u1 Z3 1)⟩,⟨(R u85 (R u65 Z868 65) 85),(R u14 Z2344 14),Z3825,(R u85 (R u65 Z868 65) 85)⟩,⟨Z1182,(R u100 Z2676 100),Z4063,Z1182⟩,⟨(R u14 Z1516 14),(R u60 (R u57 Z3001 57) 60),(R u14 Z1516 14),(R u14 Z1516 14)⟩⟩,⟨⟨(R u1 Z44 1),Z1958,Z3503,(R u1 Z44 1)⟩,⟨Z925,(R u79 Z2428 79),Z3988,Z925⟩,⟨(R u57 Z1242 57),(R u56 Z2767 56),(R Z4084 u107 107),(R u57 Z1242 57)⟩,⟨Z1566,(R u57 Z3118 57),Z1566,Z1566⟩⟩,⟨⟨(R u14 Z466 14),(R u57 Z2067 57),Z3612,(R u14 Z466 14)⟩,⟨Z990,(R (R Z2562 u58 58) u178 178),Z4021,Z990⟩,⟨Z1358,Z2850,(R Z4125 u107 107),Z1358⟩,⟨(R (R (R Z1628 u28 28) u64 64) u160 160),Z3209,(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R (R Z1628 u28 28) u64 64) u160 160)⟩⟩,⟨⟨(R u14 Z688 14),(R u37 Z2278 37),Z3668,(R u14 Z688 14)⟩,⟨(R u21 Z1077 21),(R Z2619 u179 179),(R Z4041 u112 112),(R u21 Z1077 21)⟩,⟨(R u21 Z1456 21),(R u57 Z2926 57),Z4152,(R u21 Z1456 21)⟩,⟨(R u100 Z1750 100),Z3294,(R u100 Z1750 100),(R u100 Z1750 100)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u101 Z1901 101),Z3445,(R u65 Z22 65)⟩,⟨Z894,(R u14 Z2348 14),Z3867,Z894⟩,⟨(R u56 Z1191 56),Z2700,(R Z4068 u106 106),(R u56 Z1191 56)⟩,⟨(R u14 Z1520 14),(R u57 Z3011 57),(R u14 Z1520 14),(R u14 Z1520 14)⟩⟩,⟨⟨(R u1 Z102 1),(R u37 Z1969 37),Z3519,(R u1 Z102 1)⟩,⟨Z943,(R (R (R Z2456 u44 44) u64 64) u176 176),(R Z3998 u107 107),Z943⟩,⟨Z1256,Z2771,Z4092,Z1256⟩,⟨Z1583,(R u121 Z3143 121),Z1583,Z1583⟩⟩,⟨⟨(R u14 Z478 14),(R u121 Z2109 121),Z3639,(R u14 Z478 14)⟩,⟨(R (R Z1014 u28 28) u148 148),Z2589,Z4026,(R (R Z1014 u28 28) u148 148)⟩,⟨(R (R Z1365 u28 28) u155 155),(R u56 Z2872 56),(R Z4131 u107 107),(R (R Z1365 u28 28) u155 155)⟩,⟨(R Z1656 u80 80),Z3227,(R Z1656 u80 80),(R Z1656 u80 80)⟩⟩,⟨⟨(R (R u79 (R Z773 u75 75) 79) u80 80),(R u37 Z2296 37),Z3754,(R (R u79 (R Z773 u75 75) 79) u80 80)⟩,⟨(R u21 Z1083 21),Z2644,Z4045,(R u21 Z1083 21)⟩,⟨Z1500,(R u121 Z2930 121),Z1500,Z1500⟩,⟨Z1785,Z3318,Z1785,Z1785⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u37 Z1907 37),Z3489,(R u65 Z31 65)⟩,⟨Z900,Z2385,Z3872,Z900⟩,⟨(R u56 Z1197 56),(R u37 (R u21 Z2720 21) 37),Z4072,(R u56 Z1197 56)⟩,⟨Z1541,(R u121 Z3036 121),Z1541,Z1541⟩⟩,⟨⟨(R u79 Z335 79),(R u101 Z1998 101),Z3525,(R u79 Z335 79)⟩,⟨Z954,(R (R (R Z2461 u44 44) u64 64) u176 176),Z4007,Z954⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),(R Z2803 u120 120),(R (R Z4115 u106 106) u112 112),(R (R (R Z1311 u28 28) u58 58) u154 154)⟩,⟨(R u79 Z1589 79),(R (R (R Z3180 u58 58) u64 64) u190 190),(R u79 Z1589 79),(R u79 Z1589 79)⟩⟩,⟨⟨(R (R Z533 u12 12) u15 15),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3645,(R (R Z533 u12 12) u15 15)⟩,⟨(R u21 Z1046 21),Z2593,Z4032,(R u21 Z1046 21)⟩,⟨(R u92 (R u76 Z1423 76) 92),(R (R (R u56 Z2884 56) u64 64) u184 184),(R Z4135 u112 112),(R u92 (R u76 Z1423 76) 92)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R (R Z3234 u64 64) u191 191),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩⟩,⟨⟨(R u14 Z793 14),Z2332,Z3767,(R u14 Z793 14)⟩,⟨(R u21 Z1130 21),(R u56 Z2648 56),Z4052,(R u21 Z1130 21)⟩,⟨(R u14 Z1506 14),(R u121 Z2936 121),(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨(R u100 (R Z1867 u68 68) 100),Z3323,(R u100 (R Z1867 u68 68) 100),(R u100 (R Z1867 u68 68) 100)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u37 Z1912 37),Z3496,(R u1 Z38 1)⟩,⟨Z908,Z2394,Z3983,Z908⟩,⟨(R u56 Z1202 56),(R u101 (R u85 Z2746 85) 101),Z4078,(R u56 Z1202 56)⟩,⟨Z1557,(R u57 Z3106 57),Z1557,Z1557⟩⟩,⟨⟨(R u1 Z414 1),(R u56 Z2025 56),Z3606,(R u1 Z414 1)⟩,⟨Z969,Z2541,Z4017,Z969⟩,⟨Z1341,(R u56 Z2814 56),(R Z4119 u106 106),Z1341⟩,⟨Z1606,Z3205,Z1606,Z1606⟩⟩,⟨⟨(R u14 Z681 14),(R (R Z2192 u44 44) u171 171),Z3661,(R u14 Z681 14)⟩,⟨(R u85 Z1064 85),Z2613,Z4036,(R u85 Z1064 85)⟩,⟨(R u92 (R u76 Z1434 76) 92),(R u57 Z2922 57),Z4143,(R u92 (R u76 Z1434 76) 92)⟩,⟨Z1712,Z3260,Z1712,Z1712⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z2340,Z3816,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u21 Z1142 21),(R u56 Z2654 56),Z4057,(R u21 Z1142 21)⟩,⟨(R u14 Z1512 14),(R u121 Z2977 121),(R u14 Z1512 14),(R u14 Z1512 14)⟩,⟨(R u37 Z1879 37),Z3328,(R u37 Z1879 37),(R u37 Z1879 37)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u101 Z1892 101),Z3427,(R u1 Z5 1)⟩,⟨(R u85 (R u65 Z873 65) 85),(R u14 Z2345 14),Z3854,(R u85 (R u65 Z873 65) 85)⟩,⟨Z1187,Z2677,Z4064,Z1187⟩,⟨(R u14 Z1517 14),(R u60 (R u57 Z3002 57) 60),(R u14 Z1517 14),(R u14 Z1517 14)⟩⟩,⟨⟨(R u1 Z45 1),(R u37 Z1959 37),Z3505,(R u1 Z45 1)⟩,⟨Z930,Z2437,Z3991,Z930⟩,⟨(R u57 Z1245 57),(R u56 Z2768 56),(R Z4085 u112 112),(R u57 Z1245 57)⟩,⟨Z1571,(R u57 Z3124 57),Z1571,Z1571⟩⟩,⟨⟨Z469,(R u57 Z2070 57),Z3613,Z469⟩,⟨Z992,(R (R Z2563 u58 58) u178 178),(R Z4023 u106 106),Z992⟩,⟨(R (R Z1362 u28 28) u155 155),(R Z2855 u120 120),(R Z4126 u107 107),(R (R Z1362 u28 28) u155 155)⟩,⟨(R (R (R Z1629 u28 28) u64 64) u160 160),Z3210,(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R (R Z1629 u28 28) u64 64) u160 160)⟩⟩,⟨⟨(R u14 Z690 14),(R u37 Z2284 37),Z3670,(R u14 Z690 14)⟩,⟨(R u21 Z1078 21),Z2641,Z4042,(R u21 Z1078 21)⟩,⟨(R u21 Z1458 21),(R u57 Z2927 57),Z4158,(R u21 Z1458 21)⟩,⟨(R u100 Z1754 100),(R (R (R Z3315 u112 112) u120 120) u124 124),(R u100 Z1754 100),(R u100 Z1754 100)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u101 (R Z1904 u69 69) 101),Z3446,(R u65 Z23 65)⟩,⟨Z896,(R (R (R Z2377 u78 78) u106 106) u112 112),Z3868,Z896⟩,⟨Z1193,(R u37 (R u21 Z2710 21) 37),(R Z4069 u107 107),Z1193⟩,⟨Z1530,(R u57 Z3012 57),Z1530,Z1530⟩⟩,⟨⟨(R u1 Z103 1),(R u37 Z1970 37),Z3521,(R u1 Z103 1)⟩,⟨Z944,(R (R Z2457 u44 44) u176 176),(R Z4000 u112 112),Z944⟩,⟨(R u121 Z1280 121),Z2778,Z4100,(R u121 Z1280 121)⟩,⟨(R u79 Z1585 79),(R u121 Z3144 121),(R u79 Z1585 79),(R u79 Z1585 79)⟩⟩,⟨⟨Z479,Z2135,Z3641,Z479⟩,⟨(R (R Z1015 u28 28) u148 148),Z2590,Z4027,(R (R Z1015 u28 28) u148 148)⟩,⟨(R (R Z1366 u28 28) u155 155),(R (R (R u56 Z2880 56) u64 64) u184 184),(R Z4132 u107 107),(R (R Z1366 u28 28) u155 155)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z3231,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩⟩,⟨⟨(R (R u79 (R Z775 u75 75) 79) u80 80),(R u101 Z2304 101),Z3756,(R (R u79 (R Z775 u75 75) 79) u80 80)⟩,⟨(R u21 Z1085 21),Z2645,Z4048,(R u21 Z1085 21)⟩,⟨Z1501,(R u121 Z2931 121),Z1501,Z1501⟩,⟨(R Z1788 u36 36),Z3319,(R Z1788 u36 36),(R Z1788 u36 36)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u37 Z1908 37),Z3491,(R u65 Z32 65)⟩,⟨Z901,Z2387,(R Z3907 u106 106),Z901⟩,⟨Z1199,(R u101 (R u85 Z2736 85) 101),Z4073,Z1199⟩,⟨Z1544,(R u121 Z3038 121),Z1544,Z1544⟩⟩,⟨⟨(R Z377 u136 136),(R u101 Z2000 101),Z3557,(R Z377 u136 136)⟩,⟨Z956,(R u57 Z2490 57),Z4008,Z956⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z2806,(R Z4116 u106 106),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R u79 Z1595 79),(R (R (R Z3181 u58 58) u64 64) u190 190),(R u79 Z1595 79),(R u79 Z1595 79)⟩⟩,⟨⟨(R (R Z534 u12 12) u15 15),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3647,(R (R Z534 u12 12) u15 15)⟩,⟨(R u21 Z1050 21),Z2594,Z4033,(R u21 Z1050 21)⟩,⟨(R u92 (R u76 Z1426 76) 92),(R (R (R u56 Z2885 56) u64 64) u184 184),(R Z4136 u112 112),(R u92 (R u76 Z1426 76) 92)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z3235 u64 64) u191 191),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩⟩,⟨⟨Z797,(R u14 Z2333 14),Z3769,Z797⟩,⟨(R u21 Z1131 21),(R u60 Z2649 60),(R Z4054 u106 106),(R u21 Z1131 21)⟩,⟨Z1507,(R u121 Z2938 121),Z1507,Z1507⟩,⟨(R u37 Z1873 37),Z3325,(R u37 Z1873 37),(R u37 Z1873 37)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u37 Z1913 37),Z3498,(R u1 Z39 1)⟩,⟨Z920,Z2399,Z3984,Z920⟩,⟨Z1216,Z2753,(R Z4081 u106 106),Z1216⟩,⟨Z1558,(R u57 Z3111 57),Z1558,Z1558⟩⟩,⟨⟨(R u1 Z420 1),(R u56 Z2031 56),Z3608,(R u1 Z420 1)⟩,⟨Z971,Z2547,Z4018,Z971⟩,⟨Z1352,(R u56 Z2815 56),(R Z4122 u106 106),Z1352⟩,⟨Z1608,Z3206,Z1608,Z1608⟩⟩,⟨⟨(R u14 Z683 14),(R (R Z2193 u44 44) u171 171),Z3663,(R u14 Z683 14)⟩,⟨(R u85 Z1068 85),(R Z2615 u179 179),Z4037,(R u85 Z1068 85)⟩,⟨(R u92 (R u76 Z1437 76) 92),(R u57 Z2923 57),Z4146,(R u92 (R u76 Z1437 76) 92)⟩,⟨Z1729,Z3261,Z1729,Z1729⟩⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z2341,Z3817,(R u21 (R u1 Z847 1) 21)⟩,⟨(R u21 Z1144 21),(R u60 Z2656 60),Z4058,(R u21 Z1144 21)⟩,⟨Z1513,(R u121 Z2979 121),Z1513,Z1513⟩,⟨(R u37 Z1880 37),Z3351,(R u37 Z1880 37),(R u37 Z1880 37)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u101 Z1894 101),Z3428,(R u1 Z9 1)⟩,⟨(R u85 (R u65 Z875 65) 85),Z2346,Z3865,(R u85 (R u65 Z875 65) 85)⟩,⟨Z1188,(R u100 Z2683 100),Z4065,Z1188⟩,⟨Z1518,(R u60 (R u57 Z3003 57) 60),Z1518,Z1518⟩⟩,⟨⟨(R u1 Z90 1),(R u37 Z1960 37),Z3506,(R u1 Z90 1)⟩,⟨Z936,Z2439,(R Z3995 u106 106),Z936⟩,⟨(R u57 Z1248 57),(R u56 Z2769 56),Z4088,(R u57 Z1248 57)⟩,⟨(R Z1577 u15 15),Z3129,(R Z1577 u15 15),(R Z1577 u15 15)⟩⟩,⟨⟨(R u14 Z476 14),(R u57 Z2074 57),Z3632,(R u14 Z476 14)⟩,⟨(R (R Z1011 u28 28) u148 148),(R (R Z2565 u58 58) u178 178),(R Z4024 u107 107),(R (R Z1011 u28 28) u148 148)⟩,⟨(R (R Z1363 u28 28) u155 155),(R Z2856 u120 120),(R Z4127 u107 107),(R (R Z1363 u28 28) u155 155)⟩,⟨(R (R (R Z1631 u28 28) u64 64) u160 160),Z3211,(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z1631 u28 28) u64 64) u160 160)⟩⟩,⟨⟨(R (R u14 Z692 14) u142 142),(R u37 Z2287 37),Z3690,(R (R u14 Z692 14) u142 142)⟩,⟨(R u21 Z1080 21),Z2642,Z4043,(R u21 Z1080 21)⟩,⟨(R u21 Z1462 21),(R u57 Z2928 57),Z4159,(R u21 Z1462 21)⟩,⟨Z1765,(R (R (R Z3316 u112 112) u120 120) u124 124),Z1765,Z1765⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1905,Z3470,(R u65 Z26 65)⟩,⟨Z897,Z2382,Z3870,Z897⟩,⟨Z1194,(R u37 (R u21 Z2716 21) 37),(R Z4070 u112 112),Z1194⟩,⟨Z1533,(R u57 Z3014 57),Z1533,Z1533⟩⟩,⟨⟨(R u1 Z104 1),(R u37 Z1972 37),Z3522,(R u1 Z104 1)⟩,⟨Z945,(R (R (R Z2458 u44 44) u64 64) u176 176),Z4002,Z945⟩,⟨Z1288,Z2796,Z4102,Z1288⟩,⟨Z1586,Z3158,Z1586,Z1586⟩⟩,⟨⟨Z528,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3642,Z528⟩,⟨(R Z1038 u68 68),Z2591,Z4028,(R Z1038 u68 68)⟩,⟨(R Z1393 u75 75),(R (R (R u56 Z2881 56) u64 64) u184 184),(R Z4133 u112 112),(R Z1393 u75 75)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z3232 u64 64) u191 191),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩⟩,⟨⟨(R u14 Z791 14),Z2329,Z3757,(R u14 Z791 14)⟩,⟨(R u85 Z1109 85),Z2646,Z4049,(R u85 Z1109 85)⟩,⟨(R u14 Z1503 14),(R u121 Z2932 121),(R u14 Z1503 14),(R u14 Z1503 14)⟩,⟨(R u100 Z1797 100),Z3321,(R u100 Z1797 100),(R u100 Z1797 100)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u37 Z1910 37),Z3493,(R (R u65 Z34 65) u69 69)⟩,⟨Z903,Z2388,Z3981,Z903⟩,⟨(R u56 Z1200 56),(R u101 (R u85 Z2742 85) 101),Z4074,(R u56 Z1200 56)⟩,⟨Z1553,(R u121 Z3040 121),Z1553,Z1553⟩⟩,⟨⟨(R (R Z405 u68 68) u80 80),Z2011,Z3559,(R (R Z405 u68 68) u80 80)⟩,⟨Z959,Z2511,Z4014,Z959⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),(R u56 Z2811 56),(R Z4117 u106 106),(R (R (R Z1314 u28 28) u58 58) u154 154)⟩,⟨(R u79 Z1598 79),(R (R Z3183 u58 58) u190 190),(R u79 Z1598 79),(R u79 Z1598 79)⟩⟩,⟨⟨Z618,Z2188,Z3649,Z618⟩,⟨(R u21 Z1057 21),Z2606,Z4034,(R u21 Z1057 21)⟩,⟨(R u92 (R u76 Z1428 76) 92),(R u57 Z2919 57),(R Z4139 u112 112),(R u92 (R u76 Z1428 76) 92)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z3236 u64 64) u191 191),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩⟩,⟨⟨(R (R Z802 u12 12) u15 15),Z2335,Z3773,(R (R Z802 u12 12) u15 15)⟩,⟨(R u21 Z1133 21),Z2651,(R Z4055 u107 107),(R u21 Z1133 21)⟩,⟨(R u14 Z1510 14),(R u121 Z2939 121),(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨(R u37 Z1875 37),Z3326,(R u37 Z1875 37),(R u37 Z1875 37)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u101 Z1939 101),Z3500,(R u1 Z42 1)⟩,⟨Z922,(R Z2406 u15 15),Z3986,Z922⟩,⟨Z1222,(R u56 Z2764 56),(R Z4082 u106 106),Z1222⟩,⟨Z1560,(R u57 Z3112 57),Z1560,Z1560⟩⟩,⟨⟨(R Z429 u137 137),(R Z2033 u36 36),Z3609,(R Z429 u137 137)⟩,⟨Z972,Z2551,Z4019,Z972⟩,⟨Z1353,Z2832,(R Z4123 u106 106),Z1353⟩,⟨Z1609,Z3207,Z1609,Z1609⟩⟩,⟨⟨(R u14 Z684 14),(R (R Z2194 u44 44) u171 171),Z3665,(R u14 Z684 14)⟩,⟨(R u85 Z1073 85),(R Z2616 u179 179),(R Z4039 u106 106),(R u85 Z1073 85)⟩,⟨(R u21 Z1449 21),(R u57 Z2924 57),Z4147,(R u21 Z1449 21)⟩,⟨Z1732,Z3262,Z1732,Z1732⟩⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R u14 Z2342 14),Z3820,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u85 Z1159 85),(R u60 (R u56 Z2658 56) 60),Z4059,(R u85 Z1159 85)⟩,⟨(R u14 Z1514 14),(R u121 Z2981 121),(R u14 Z1514 14),(R u14 Z1514 14)⟩,⟨(R u37 Z1885 37),Z3357,(R u37 Z1885 37),(R u37 Z1885 37)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u101 Z1898 101),Z3430,(R (R u1 Z18 1) u5 5)⟩,⟨Z883,(R u14 Z2347 14),Z3866,Z883⟩,⟨(R u56 Z1189 56),(R u100 Z2689 100),Z4066,(R u56 Z1189 56)⟩,⟨(R u14 Z1519 14),(R u57 Z3010 57),(R u14 Z1519 14),(R u14 Z1519 14)⟩⟩,⟨⟨(R u1 Z92 1),(R u37 Z1961 37),Z3517,(R u1 Z92 1)⟩,⟨Z941,Z2444,(R Z3996 u106 106),Z941⟩,⟨(R u57 Z1251 57),Z2770,Z4090,(R u57 Z1251 57)⟩,⟨(R Z1579 u15 15),(R u121 Z3132 121),(R Z1579 u15 15),(R Z1579 u15 15)⟩⟩,⟨⟨(R u14 Z477 14),(R u57 Z2080 57),Z3635,(R u14 Z477 14)⟩,⟨(R (R Z1013 u28 28) u148 148),Z2588,(R Z4025 u112 112),(R (R Z1013 u28 28) u148 148)⟩,⟨(R (R Z1364 u28 28) u155 155),(R u56 Z2863 56),(R Z4128 u107 107),(R (R Z1364 u28 28) u155 155)⟩,⟨(R (R (R Z1632 u28 28) u64 64) u160 160),Z3225,(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R (R Z1632 u28 28) u64 64) u160 160)⟩⟩,⟨⟨(R (R u14 Z695 14) u142 142),(R u37 Z2290 37),Z3752,(R (R u14 Z695 14) u142 142)⟩,⟨(R u21 Z1081 21),Z2643,Z4044,(R u21 Z1081 21)⟩,⟨(R u21 Z1467 21),(R (R (R u57 Z2929 57) u58 58) u185 185),Z4161,(R u21 Z1467 21)⟩,⟨Z1782,Z3317,Z1782,Z1782⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u37 Z1906 37),Z3488,(R u65 Z27 65)⟩,⟨Z898,Z2383,Z3871,Z898⟩,⟨(R u56 Z1195 56),(R u37 (R u21 Z2719 21) 37),Z4071,(R u56 Z1195 56)⟩,⟨Z1539,(R u57 Z3015 57),Z1539,Z1539⟩⟩,⟨⟨(R (R Z163 u12 12) u36 36),(R u37 Z1973 37),Z3524,(R (R Z163 u12 12) u36 36)⟩,⟨Z946,(R (R (R Z2460 u44 44) u64 64) u176 176),Z4004,Z946⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),Z2797,(R (R Z4114 u106 106) u107 107),(R (R (R Z1310 u28 28) u58 58) u154 154)⟩,⟨Z1588,(R (R (R Z3179 u58 58) u64 64) u190 190),Z1588,Z1588⟩⟩,⟨⟨Z532,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3644,Z532⟩,⟨(R u21 Z1044 21),Z2592,Z4029,(R u21 Z1044 21)⟩,⟨(R u92 Z1421 92),(R (R (R u56 Z2883 56) u64 64) u184 184),(R Z4134 u112 112),(R u92 Z1421 92)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R Z3233 u64 64) u191 191),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩⟩,⟨⟨(R u14 Z792 14),Z2330,Z3765,(R u14 Z792 14)⟩,⟨Z1129,Z2647,Z4050,Z1129⟩,⟨Z1504,(R u121 Z2935 121),Z1504,Z1504⟩,⟨(R u100 Z1801 100),Z3322,(R u100 Z1801 100),(R u100 Z1801 100)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u37 Z1911 37),Z3495,(R u1 Z37 1)⟩,⟨Z906,Z2390,Z3982,Z906⟩,⟨(R u56 Z1201 56),(R u101 (R u85 Z2745 85) 101),Z4077,(R u56 Z1201 56)⟩,⟨Z1554,Z3105,Z1554,Z1554⟩⟩,⟨⟨(R u1 Z408 1),(R u56 Z2019 56),Z3560,(R u1 Z408 1)⟩,⟨Z962,(R u121 Z2516 121),Z4016,Z962⟩,⟨(R Z1339 u74 74),(R u56 Z2813 56),(R Z4118 u106 106),(R Z1339 u74 74)⟩,⟨(R u79 Z1599 79),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u79 Z1599 79),(R u79 Z1599 79)⟩⟩,⟨⟨(R (R Z644 u5 5) u15 15),(R (R Z2191 u44 44) u171 171),Z3651,(R (R Z644 u5 5) u15 15)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2610,Z4035,(R u21 (R Z1059 u5 5) 21)⟩,⟨(R u92 (R u76 Z1432 76) 92),(R u57 Z2921 57),(R Z4140 u112 112),(R u92 (R u76 Z1432 76) 92)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z3259,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R u14 Z2336 14),Z3774,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u21 Z1140 21),(R u60 (R u56 Z2652 56) 60),(R Z4056 u112 112),(R u21 Z1140 21)⟩,⟨Z1511,(R u121 Z2945 121),Z1511,Z1511⟩,⟨(R u37 Z1876 37),Z3327,(R u37 Z1876 37),(R u37 Z1876 37)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u101 Z1940 101),Z3501,(R u1 Z43 1)⟩,⟨Z924,(R u79 Z2424 79),Z3987,Z924⟩,⟨(R u57 Z1239 57),(R u56 Z2766 56),(R Z4083 u107 107),(R u57 Z1239 57)⟩,⟨Z1562,(R u57 Z3117 57),Z1562,Z1562⟩⟩,⟨⟨(R u14 Z465 14),(R u100 Z2050 100),Z3610,(R u14 Z465 14)⟩,⟨Z989,Z2560,Z4020,Z989⟩,⟨Z1355,Z2849,(R (R Z4124 u107 107) u112 112),Z1355⟩,⟨(R (R Z1627 u28 28) u160 160),Z3208,(R (R Z1627 u28 28) u160 160),(R (R Z1627 u28 28) u160 160)⟩⟩,⟨⟨(R u14 Z687 14),(R (R Z2195 u44 44) u171 171),Z3666,(R u14 Z687 14)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R Z2618 u179 179),(R Z4040 u107 107),(R u85 (R Z1075 u69 69) 85)⟩,⟨(R u21 Z1452 21),(R u57 Z2925 57),Z4149,(R u21 Z1452 21)⟩,⟨(R Z1735 u36 36),Z3263,(R Z1735 u36 36),(R Z1735 u36 36)⟩⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z2343,Z3823,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u85 Z1171 85),(R u60 (R u56 Z2665 56) 60),Z4060,(R u85 Z1171 85)⟩,⟨Z1515,(R u60 (R u57 Z3000 57) 60),Z1515,Z1515⟩,⟨(R u37 (R Z1888 u5 5) 37),Z3359,(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
