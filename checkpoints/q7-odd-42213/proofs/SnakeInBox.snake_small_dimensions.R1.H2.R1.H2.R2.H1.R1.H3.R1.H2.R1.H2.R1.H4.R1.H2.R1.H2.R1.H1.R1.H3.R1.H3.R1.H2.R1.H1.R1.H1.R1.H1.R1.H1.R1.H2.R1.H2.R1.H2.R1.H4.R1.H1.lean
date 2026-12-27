import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1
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
private def s2613987 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 131955623329876) (lf 57349) (lf 57349)) (lf 106114751783081) (lf 1728595) (lf 2007251)) (node (lf 13892968591) (lf 1116998273120764072) (lf 1810525) (lf 141304358887615)) (node (lf 14966595735) (lf 35738356162593) (lf 9445746397716005126304) (lf 3162407)) (node (lf 8560081976655523119240) (lf 647245) (lf 16980517101) (lf 3211625))) (node (node (node (lf 9463472261) (lf 138553901154406) (lf 9463472261) (lf 9463472261)) (lf 8855234388183685070992) (lf 50583239802900) (lf 2007253)) (node (lf 12013707411) (lf 35738222026805) (lf 139103322218701) (lf 141304358772929)) (node (lf 1351717) (lf 9445602264933595545776) (lf 61029808365607) (lf 3309875)) (node (lf 4094009381) (lf 14832771277) (lf 69826572574767) (lf 105562780467216))) (node (node (lf 9597689991) (lf 32988905898004) (lf 51682885648406) (lf 17114833147)) (node (lf 117110136283269) (lf 139100905971885) (lf 12913288357382577635406) (lf 9482761497348356702400)) (node (lf 56628003282983) (lf 14295867589) (lf 66528037642343) (lf 3342661)) (node (lf 3288719399) (lf 7449731087) (lf 1144045712428351662) (lf 2031736))) (node (node (lf 2751602697) (lf 12819161239) (lf 16711885013) (lf 141304224653501)) (node (lf 2214780949) (lf 12953575599) (lf 17114587343) (lf 3277079)) (node (lf 57727649128485) (lf 14027382981) (lf 1974505) (lf 3195229)) (node (lf 1450033) (lf 53331750395921) (lf 132507057660081) (lf 126455917625396)))) (node (node (node (node (lf 1204357) (lf 123159664394326) (lf 1204357) (lf 1204357)) (lf 132504104607919) (lf 6107619411) (lf 2056371)) (node (lf 7674638247921714299016) (lf 4094124059) (lf 53332555767885) (lf 1153061709118423230)) (node (lf 999903581216882830) (lf 35738289143840) (lf 23757373539) (lf 3326247)) (node (lf 385069) (lf 1695949) (lf 139104396091565) (lf 3309933))) (node (node (node (lf 10000375941) (lf 139654083887216) (lf 10000375941) (lf 10000375941)) (lf 1378133375302656018) (lf 119311307530389) (lf 141303956054201)) (node (lf 14161240211) (lf 68723839311925) (lf 1135030266232520908) (lf 141304224686305)) (node (lf 1315075283132653572) (lf 9445602263833815416992) (lf 495453140528414758) (lf 3309885)) (node (lf 3984766962290204639244) (lf 14832738445) (lf 140203907735783) (lf 126453501706256))) (node (node (lf 11208351879) (lf 103915996881045) (lf 999917878962176150) (lf 17114816699)) (node (lf 116560313360516) (lf 1135012671898681516) (lf 123710025162959) (lf 3227907)) (node (lf 1324114368627269638) (lf 56630687948871) (lf 1621357445551800360) (lf 3342663)) (node (lf 7449468967) (lf 16040730831) (lf 62129856716849) (lf 105564391079976))) (node (node (lf 9731907717) (lf 104465954029718) (lf 6376104027) (lf 9445872513900345000124)) (node (lf 2147663892) (lf 140200686117039) (lf 53332689952801) (lf 3277083)) (node (lf 468400752277372936) (lf 14027382921) (lf 1908905) (lf 3342685)) (node (lf 62125695688721) (lf 15101206735) (lf 9445818464107209818288) (lf 139650057355316)))) (node (node (node (node (lf 1409359877) (lf 138552827412566) (lf 1409359877) (lf 1409359877)) (lf 106114751766673) (lf 14295916691) (lf 1126034062429536434)) (node (lf 1543675923) (lf 12819341499) (lf 12839366271999406669900) (lf 141304359002353)) (node (lf 6510092321) (lf 106115691421857) (lf 1099008067021586596) (lf 3260715)) (node (lf 1433773) (lf 1679437) (lf 15906480301) (lf 3285391))) (node (node (lf 13221798021) (lf 1532083) (lf 9003002018649834406036) (lf 1121530463204868280)) (node (lf 5704425491) (lf 11658900736126696767532) (lf 69825498701915) (lf 141303956250817)) (node (lf 99517145063557) (lf 1459212463857246212) (lf 127008828350631) (lf 3309887)) (node (lf 15906250925) (lf 5436465223) (lf 140203907735727) (lf 1376296))) (node (node (lf 13356032135) (lf 9002839869819446395028) (lf 123709622509781) (lf 68727731888189)) (node (lf 1252047976952643590) (lf 1432179870104240174) (lf 15101321423) (lf 3318163)) (node (lf 11342766215) (lf 14430101703) (lf 15638257833) (lf 3260747)) (node (lf 12819243183) (lf 13893165199) (lf 508967238012370992) (lf 126455112319016))) (node (node (lf 95117487743109) (lf 16711622837) (lf 4501428942933745877018) (lf 2089087)) (node (lf 155035032051730) (lf 17114325179) (lf 53332622835744) (lf 3293473)) (node (lf 92919941079177) (lf 14564237449) (lf 16712016041) (lf 3318163)) (node (lf 62126769446957) (lf 15101206733) (lf 1007699) (lf 126456722931776)))) (node (node (node (node (lf 2483200005) (lf 136354475212896) (lf 2483200005) (lf 2483200005)) (lf 132504104607913) (lf 981902380739747986) (lf 16712114357)) (node (lf 5570224147) (lf 12550824091) (lf 139103322218715) (lf 141304358969569)) (node (lf 15100813457) (lf 141300197728441) (lf 1099008067021340836) (lf 3211569)) (node (lf 1417261) (lf 6241755205) (lf 69826572574823) (lf 3219847))) (node (node (lf 4764803079) (lf 33538661720085) (lf 1761367) (lf 8389615707)) (node (lf 5704687637) (lf 139100906021045) (lf 69825364451415) (lf 9482770506747171700928)) (node (lf 12148121765) (lf 13758931077) (lf 1044962122311188646) (lf 3195205)) (node (lf 12684992653) (lf 7449731143) (lf 131407143362735) (lf 1753174))) (node (node (lf 22541129293831) (lf 12819308711) (lf 136904298930391) (lf 68727664771132)) (node (lf 1237127) (lf 1432213954964701230) (lf 17114587355) (lf 3227913)) (node (lf 15503515783) (lf 14430036103) (lf 16712016103) (lf 3211601)) (node (lf 16040452263) (lf 1712209) (lf 141303419363505) (lf 139649252048936))) (node (node (lf 113809185431687) (lf 106115288703145) (lf 16846151899) (lf 69827176415294)) (node (lf 14698373275) (lf 17114325167) (lf 141302345474209) (lf 3227941)) (node (lf 97318121808009) (lf 1044949476048404616) (lf 62129722466349) (lf 3228003)) (node (lf 62126769446929) (lf 16175079633) (lf 679987) (lf 139650862661696))))) (node (node (node (node (node (lf 155653) (lf 136353669906516) (lf 155653) (lf 155653)) (lf 97318524493969) (lf 5839167571) (lf 2007219)) (node (lf 927837190414786694) (lf 1531963) (lf 53332555817045) (lf 140204578824383)) (node (lf 999887088542466190) (lf 35738221944865) (lf 9445746397715736690848) (lf 3211559)) (node (lf 8560118005452542083208) (lf 745549) (lf 16175177933) (lf 3178861))) (node (node (node (lf 10000343173) (lf 139653412798566) (lf 10000343173) (lf 10000343173)) (lf 1466419) (lf 46734747664404) (lf 2007221)) (node (lf 14161191059) (lf 68723839311931) (lf 139103053717709) (lf 141304224751857)) (node (lf 29140078370853) (lf 9445602264933595545760) (lf 56631493189671) (lf 3326259)) (node (lf 7315234853) (lf 15906513101) (lf 69826438291535) (lf 116557896908816))) (node (node (lf 10134560903) (lf 99517816152213) (lf 47834259308566) (lf 16980599003)) (node (lf 98966046916740) (lf 864795044787683500) (lf 123710025195735) (lf 3162371)) (node (lf 56627600613383) (lf 13758931077) (lf 62129454243881) (lf 3211591)) (node (lf 4228259887) (lf 4058707078566841466894) (lf 1974385) (lf 2064508))) (node (node (lf 9740061023700435124228) (lf 104465954128038) (lf 16711950553) (lf 139104127525053)) (node (lf 1543675913) (lf 1581247) (lf 1843297) (lf 3293463)) (node (lf 216195324652584968) (lf 14564253893) (lf 16175145129) (lf 3244381)) (node (lf 35737416622121) (lf 62128917192721) (lf 9445818464107210014928) (lf 131953475846196)))) (node (node (node (node (lf 1204359) (lf 126458199326806) (lf 1204359) (lf 1204359)) (lf 106114751766697) (lf 5839151123) (lf 1859795)) (node (lf 7674638256168252850316) (lf 4228341811) (lf 68725987057749) (lf 1153061708313116862)) (node (lf 1318945) (lf 35738289045536) (lf 1892579) (lf 3162411)) (node (lf 483373) (lf 1794253) (lf 132507057627309) (lf 3342701))) (node (node (node (lf 11074117765) (lf 138555109113976) (lf 11074117765) (lf 11074117765)) (lf 1482931) (lf 121510599237781) (lf 1153058410180968664)) (node (lf 7748434236364146507923) (lf 68723839311917) (lf 1135030266232471756) (lf 141304224686273)) (node (lf 1315079681447600132) (lf 1613893) (lf 468430992672604198) (lf 3326269)) (node (lf 11879686309) (lf 15906480269) (lf 132507192058063) (lf 131951059927056))) (node (node (lf 13355835527) (lf 6936804533563976614036) (lf 972895731106496662) (lf 16846119099)) (node (lf 1237015) (lf 1564735) (lf 140202833862871) (lf 3252619)) (node (lf 11745435815) (lf 56630687883271) (lf 16175145191) (lf 3162443)) (node (lf 7449600047) (lf 14027448463) (lf 508967238281003088) (lf 116559507521576))) (node (node (lf 11342520453) (lf 104465551376534) (lf 6241869907) (lf 9445872513899808129212)) (node (lf 1476558856) (lf 17114341567) (lf 53332555735073) (lf 3293467)) (node (lf 468400752277356552) (lf 14564253833) (lf 16712081641) (lf 3211615)) (node (lf 35737416605737) (lf 16174948559) (lf 9445818464106941382832) (lf 116561118134336)))) (node (node (node (node (lf 2483101701) (lf 139652339056726) (lf 2483101701) (lf 2483101701)) (lf 132504104607917) (lf 14698602707) (lf 16980582645)) (node (lf 3422724115) (lf 16845873339) (lf 12839492374438441861196) (lf 141304359002337)) (node (lf 53330676293649) (lf 106115691323553) (lf 1062977070576468132) (lf 3309867)) (node (lf 1532077) (lf 5436448837) (lf 139104127393965) (lf 3342703))) (node (node (lf 7231862348606289805445) (lf 1466515) (lf 9002984002601856041108) (lf 1153058409375531192)) (node (lf 46732801122323) (lf 11658900734477227950124) (lf 53332690001999) (lf 141303956119745)) (node (lf 12148088997) (lf 178125984538628) (lf 131407143297191) (lf 3326271)) (node (lf 12684992677) (lf 6376005711) (lf 132507191861423) (lf 1474612))) (node (node (lf 7305658333200028598407) (lf 9002857884217955877012) (lf 14564384981) (lf 68726792364093)) (node (lf 1237139) (lf 11732696719620923932718) (lf 17114603743) (lf 3326211)) (node (lf 15503532199) (lf 15503843527) (lf 136905372803303) (lf 3293515)) (node (lf 16040468655) (lf 16040845519) (lf 508966138500743216) (lf 131952670539816))) (node (node (lf 112711552868493) (lf 12953526441) (lf 14967087323) (lf 69827243532351)) (node (lf 155037179535378) (lf 1564847) (lf 53332488618016) (lf 3326241)) (node (lf 128104984289447) (lf 14564335753) (lf 1941613) (lf 3342687)) (node (lf 35737416572945) (lf 16174948557) (lf 1007667) (lf 131954281152576)))) (node (node (node (node (lf 4630683653) (lf 138553498501216) (lf 4630683653) (lf 4630683653)) (lf 132503030800529) (lf 1744981) (lf 2072821)) (node (lf 3025491222364862709779) (lf 16845856923) (lf 139103053766869) (lf 141304358969537)) (node (lf 15101075617) (lf 141300197728433) (lf 1892455) (lf 3162419)) (node (lf 3288703013) (lf 7315497029) (lf 62129856897103) (lf 1179664))) (node (node (lf 2617434119) (lf 32988906012708) (lf 52232641470535) (lf 8389615675)) (node (lf 46732801122309) (lf 106115557138605) (lf 69825364418639) (lf 9482770506747171569856)) (node (lf 12148056197) (lf 1745093) (lf 1071984270166769830) (lf 3227973)) (node (lf 15906349229) (lf 5302181903) (lf 1144046262788341966) (lf 1835104))) (node (node (lf 2751537159) (lf 12819308695) (lf 16711885015) (lf 68726725247036)) (node (lf 14429642887) (lf 12953575611) (lf 140202699579599) (lf 3293449)) (node (lf 1035923583082487942) (lf 15503777927) (lf 136904835915945) (lf 3260753)) (node (lf 16040583343) (lf 62128917192783) (lf 132507191877809) (lf 105565196386356))) (node (node (lf 11745239183) (lf 136902151184565) (lf 14698569883) (lf 69826371108926)) (node (lf 119859250946194) (lf 1581121) (lf 9445746397716005191888) (lf 3260709)) (node (lf 101716168319113) (lf 1044953874094915720) (lf 1639378441600868428) (lf 3309923)) (node (lf 91880723694654925561987088) (lf 15101206673) (lf 67076786634802) (lf 117661971955796))))) (node (node (node (node (node (lf 141838207991812) (lf 138552693194836) (lf 141838207991812) (lf 141838207991812)) (lf 132503030849705) (lf 6107603027) (lf 2056419)) (node (lf 2951695233922430500872) (lf 4228358203) (lf 68725987057755) (lf 1153061709118554334)) (node (lf 999903581619568782) (lf 292768064666468384) (lf 9445746396616225063072) (lf 3227943)) (node (lf 8560118009301034123400) (lf 745551) (lf 16175177901) (lf 3195245))) (node (node (node (lf 11074084997) (lf 136355548954736) (lf 11074084997) (lf 11074084997)) (lf 3959857203) (lf 50583239688212) (lf 16443416757)) (node (lf 12013723795) (lf 68723570860085) (lf 1008927827197329612) (lf 141304224751841)) (node (lf 29139809902597) (lf 9445602264933595480224) (lf 61029808136231) (lf 3178813)) (node (lf 4094009357) (lf 15906480325) (lf 69826438291503) (lf 117657408552976))) (node (node (lf 11208302727) (lf 103916265447589) (lf 51682885550102) (lf 16980598971)) (node (lf 116558232961156) (lf 1135012671898730676) (lf 140202833862875) (lf 3187075)) (node (lf 1324083581899038726) (lf 14295801989) (lf 66527500754985) (lf 3227975)) (node (lf 7449485359) (lf 14027448519) (lf 62129856946257) (lf 2080894))) (node (node (lf 9731907719) (lf 104465954128022) (lf 1117015867454570708) (lf 9445872513900345131228)) (node (lf 2214780937) (lf 17114341567) (lf 53332690051153) (lf 3326231)) (node (lf 468400752277372964) (lf 13356277897) (lf 2040041) (lf 3277149)) (node (lf 62125695688745) (lf 12396644407632502292496) (lf 9445818464107210014896) (lf 136351522422836)))) (node (node (node (node (lf 9798992004) (lf 131955757547606) (lf 9798992004) (lf 9798992004)) (lf 97318390276241) (lf 14430150867) (lf 1859763)) (node (lf 7674638256168252850312) (lf 8254906427) (lf 68725987057741) (lf 1148555359906676926)) (node (lf 4362346513) (lf 35738154827808) (lf 15906660517) (lf 3195179)) (node (lf 483375) (lf 1794255) (lf 16980484301) (lf 3211631))) (node (node (node (lf 11074183301) (lf 139654620758136) (lf 11074183301) (lf 11074183301)) (lf 12550840499) (lf 9003002018649834406084) (lf 1153058410180968632)) (node (lf 1220629) (lf 68723570810925) (lf 1826911) (lf 141304224555201)) (node (lf 99517413531813) (lf 46734412128261) (lf 495453140528185382) (lf 3211583)) (node (lf 12685025453) (lf 8707854109071898083468) (lf 132507192058031) (lf 138548129792016))) (node (node (lf 11208417415) (lf 9002857885867424759972) (lf 999917878962077846) (lf 1144052860663316666)) (node (lf 5838659603) (lf 69823350956091) (lf 15101321431) (lf 3260675)) (node (lf 96218610196615) (lf 1468220762757849094) (lf 16712016103) (lf 3195211)) (node (lf 4058562945784431820814) (lf 14966972615) (lf 508967238281003056) (lf 117659019165736))) (node (node (lf 11342585993) (lf 12953526453) (lf 8255152219) (lf 9335178535360133824700)) (node (lf 2147663880) (lf 1564859) (lf 53332622934096) (lf 3326235)) (node (lf 97318121824421) (lf 15637995657) (lf 136905372803241) (lf 3244383)) (node (lf 62125695672361) (lf 14027448465) (lf 9445818463007429755056) (lf 117660629778496)))) (node (node (node (node (lf 4630585349) (lf 126458870415456) (lf 4630585349) (lf 4630585349)) (lf 132503030833297) (lf 14430134419) (lf 2040053)) (node (lf 1812127763) (lf 12819325083) (lf 12839492372788973043788) (lf 141304359002305)) (node (lf 1297089473536073744) (lf 141300197744817) (lf 1099005867595432100) (lf 3326251)) (node (lf 1532079) (lf 6241787981) (lf 1135039063399170220) (lf 3252619))) (node (node (lf 1543577607) (lf 12550824083) (lf 9003002017000365523092) (lf 2056315)) (node (lf 3556941829) (lf 106115557187765) (lf 69825498701911) (lf 141303419248833)) (node (lf 11342749829) (lf 14295867589) (lf 1071984270166999238) (lf 3350935)) (node (lf 11611185293) (lf 7449747535) (lf 140203773452495) (lf 1572928))) (node (node (lf 1122313) (lf 9002857885867424645268) (lf 136903762043093) (lf 68727664902236)) (node (lf 14429642899) (lf 1432213955031851066) (lf 140202699612375) (lf 3350935)) (node (lf 127004935774343) (lf 13893165191) (lf 16175145191) (lf 3342667)) (node (lf 12819226791) (lf 16040714383) (lf 141303419363565) (lf 136350717116456))) (node (node (lf 112161729912964) (lf 16711688377) (lf 16846135515) (lf 69827176546398)) (node (lf 155037179789339) (lf 17114325167) (lf 141302345490653) (lf 3178789)) (node (lf 128105521160359) (lf 1044953874766020804) (lf 68727060930637) (lf 3162467)) (node (lf 62126769446953) (lf 14027432081) (lf 811091) (lf 136352327729216)))) (node (node (node (node (lf 4630814725) (lf 139653010145376) (lf 4630814725) (lf 4630814725)) (lf 132504104607889) (lf 51132995510293) (lf 16980549845)) (node (lf 10134659219) (lf 9224227824150620029082) (lf 123709890928845) (lf 141304358904033)) (node (lf 123708011454609) (lf 141300197695665) (lf 61029942616135) (lf 3227955)) (node (lf 4094042157) (lf 7315628109) (lf 62129856897071) (lf 92368640737296))) (node (node (lf 4764917767) (lf 32988906012692) (lf 52232641372183) (lf 8523833435)) (node (lf 10182981059645083369476) (lf 139101174472885) (lf 12913153249393756520526) (lf 9482770506746634698944)) (node (lf 810742502202318980) (lf 14295801989) (lf 1071983720075411622) (lf 3260741)) (node (lf 15906218125) (lf 7449862223) (lf 1080995317645164718) (lf 1884262))) (node (node (lf 1140924421) (lf 12416508055) (lf 15101272277) (lf 141304224768221)) (node (lf 1761431) (lf 12953575611) (lf 14967038159) (lf 3277077)) (node (lf 1384489) (lf 127008023044231) (lf 15638257833) (lf 3293521)) (node (lf 16040452239) (lf 53331750412305) (lf 141303419347153) (lf 116560312827956))) (node (node (lf 13892722831) (lf 136901614280873) (lf 16846119067) (lf 141304358985967)) (node (lf 10805797015) (lf 35738356260913) (lf 8302034753247350751392) (lf 3309861)) (node (lf 6789194545579406164104) (lf 1044953874766020744) (lf 1639371844329504812) (lf 3342691)) (node (lf 91882494582086001678942224) (lf 16174948497) (lf 2056437) (lf 123159530176596))))) (node (node (node (node (node (lf 1106053) (lf 139652204838996) (lf 1106053) (lf 1106053)) (lf 106114751783057) (lf 5704933395) (lf 2056403)) (node (lf 7674566190327676371080) (lf 4094124083) (lf 68725718605909) (lf 1153061709118554302)) (node (lf 999903581619536014) (lf 35738289143856) (lf 1859683) (lf 3309863)) (node (lf 8560118009301034107016) (lf 181425459019852) (lf 139104396091597) (lf 3244397))) (node (node (node (lf 13221568645) (lf 138554572243056) (lf 13221568645) (lf 13221568645)) (lf 3557187603) (lf 121510599237843) (lf 2039929)) (node (lf 14161207443) (lf 35738221977645) (lf 1135030266232520916) (lf 141304224751809)) (node (lf 29140078338053) (lf 9445602264933327044768) (lf 495453140528414790) (lf 3277117)) (node (lf 7315365933) (lf 15906611405) (lf 13503521126143398363182) (lf 123154966773776))) (node (node (lf 13355786375) (lf 101716973625493) (lf 999917878962176198) (lf 17114816731)) (node (lf 116560313360530) (lf 1135012671898730668) (lf 15101321435) (lf 3195139)) (node (lf 1324114368224616454) (lf 1630279) (lf 66528037642281) (lf 3293511)) (node (lf 4228243495) (lf 14966989007) (lf 62129856946225) (lf 98967321215016))) (node (node (lf 11342520455) (lf 101167016493206) (lf 1794139) (lf 9445872513900345131196)) (node (lf 2214764553) (lf 12953575599) (lf 53332690051105) (lf 3162395)) (node (lf 468396903785332744) (lf 14564335815) (lf 16712016041) (lf 3293533)) (node (lf 62126769446959) (lf 12396716465226540220432) (lf 8892402629997261095088) (lf 138550545711156)))) (node (node (node (node (lf 1089541) (lf 136353804124246) (lf 1089541) (lf 1089541)) (lf 132503030833321) (lf 14698586323) (lf 1728691)) (node (lf 7674638256168252833928) (lf 4501284810151336230938) (lf 68725718556749) (lf 141304359002361)) (node (lf 6509830161) (lf 106115691421873) (lf 1099008067021586628) (lf 3244331)) (node (lf 163831125229612) (lf 14631420108) (lf 16980484269) (lf 3244399))) (node (node (node (lf 13221666949) (lf 139654889193596) (lf 13221666949) (lf 13221666949)) (lf 12148170899) (lf 8117540287063797563540) (lf 1153058410180837560)) (node (lf 3556941843) (lf 11658630518499585720364) (lf 53332690034775) (lf 141303956250849)) (node (lf 11611218085) (lf 178126521466949) (lf 128108608413863) (lf 3277119)) (node (lf 11879686285) (lf 1695823) (lf 140203907735759) (lf 139647641436176))) (node (node (lf 13355901063) (lf 9002857885867424759956) (lf 999917328870719638) (lf 2072701)) (node (lf 5838659591) (lf 69823350956079) (lf 140202833862863) (lf 3293443)) (node (lf 127005338443943) (lf 1468229558850871302) (lf 1908967) (lf 3244363)) (node (lf 11879702695) (lf 16040714439) (lf 4169459615997977296944) (lf 123156577386536))) (node (node (lf 756683911430455428) (lf 12416622761) (lf 6376087635) (lf 9445872510601273245884)) (node (lf 2147647496) (lf 17114325179) (lf 53332622934048) (lf 3178785)) (node (lf 101716168335525) (lf 14564335813) (lf 16175145129) (lf 3293535)) (node (lf 35737416605713) (lf 132506252353743) (lf 1007715) (lf 123158187999296)))) (node (node (node (node (lf 4630618117) (lf 131956428636256) (lf 4630618117) (lf 4630618117)) (lf 106114751733905) (lf 14698569875) (lf 16712114389)) (node (lf 3422740499) (lf 16845889723) (lf 123709890978005) (lf 141304358969585)) (node (lf 12953329809) (lf 106115557171377) (lf 1099008066618687652) (lf 3178801)) (node (lf 12483674284) (lf 7315529805) (lf 1957999) (lf 3187075))) (node (node (lf 2617319431) (lf 1482805) (lf 9003002018649834291348) (lf 8523849851)) (node (lf 5704425477) (lf 139101174472891) (lf 69825498701903) (lf 9482770506747171700960)) (node (lf 99517413499013) (lf 1679557) (lf 1071984270166999206) (lf 3178821)) (node (lf 15906218149) (lf 6375989319) (lf 140203773452463) (lf 1736788))) (node (node (lf 1140924423) (lf 12416606375) (lf 15101272279) (lf 68727664902204)) (node (lf 14429642899) (lf 1432213955031851054) (lf 14967070935) (lf 3178761)) (node (lf 15503581351) (lf 15503909063) (lf 132506789404841) (lf 3178833)) (node (lf 11745419407) (lf 8781650092566125265038) (lf 132507192107217) (lf 138549740404776))) (node (node (lf 9731956871) (lf 16711622825) (lf 14832853147) (lf 69827176546366)) (node (lf 12550627475) (lf 2089151) (lf 141302345474257) (lf 3195173)) (node (lf 101716705222821) (lf 972891882010476680) (lf 68727060930605) (lf 3195235)) (node (lf 62125695639569) (lf 132506252353741) (lf 811059) (lf 138551351017536)))) (node (node (node (node (lf 2508919334607006007301) (lf 131956831289446) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 8855301943827497320616) (lf 50583239802948) (lf 16980549813)) (node (lf 10403094675) (lf 1548349) (lf 139103322218709) (lf 141304358904001)) (node (lf 123158188531856) (lf 7121298999747529801888) (lf 61029808365639) (lf 3277107)) (node (lf 7315267629) (lf 14027432133) (lf 69826572574799) (lf 98965710602256))) (node (node (lf 4765048839) (lf 29140413874196) (lf 51682885648454) (lf 8523833403)) (node (lf 117110136283283) (lf 139101174472877) (lf 12913288357932669026382) (lf 9482770504547611443392)) (node (lf 1368103) (lf 1613957) (lf 1908841) (lf 3293509)) (node (lf 1433647) (lf 6375989263) (lf 1144046262788145326) (lf 1966192))) (node (node (lf 2751537157) (lf 12013854871) (lf 136904298930389) (lf 141304224653533)) (node (lf 14429642887) (lf 140200686117051) (lf 17114587351) (lf 3227927)) (node (lf 26940786647049) (lf 1035945575865442438) (lf 16712081641) (lf 3178845)) (node (lf 8781505959783715618958) (lf 62128917192781) (lf 141303419347121) (lf 123157382692916))) (node (node (lf 11745222791) (lf 136902151184553) (lf 9224371956933029675162) (lf 141304358887647)) (node (lf 10805764239) (lf 35738356260897) (lf 9445746397716005191840) (lf 3326245)) (node (lf 8560118009301034123428) (lf 1044953874766004360) (lf 1639378441399271468) (lf 3178857)) (node (lf 91882494649641645491191824) (lf 132506252353681) (lf 2007267) (lf 126458065109076))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x20c61a484b3087d 0x92e125860304a9 0x19e212ac22b04c9 0x100c22048338c6e) (w 0x19542f8841e906b 0xb7c1748196906f 0x20e62f8867885bf 0x19ae33785fd0cd5)) (q (w 0x1462337c0b90479 0x14da289c5130bfe 0x166433b45198c1a 0x1d403c80889077) (w 0x17e42204079871e 0x10dc300842e907b 0x10de3208664885f 0x100c210483f8c3a))) (q (q (w 0x13241a8844c9083 0x30419e84329087 0x184c3478436908b 0x20042c08804886f) (w 0x1a9c35287ee908f 0x206c35987f69093 0x46c3fb48499092 0xb9c0cb484b9036)) (q (w 0x11843ee42e785ba 0x11843f5484d8fca 0x19a2428c7f5109f 0x1d32429c6410d2a) (w 0x190433448558f32 0xaf430f885290af 0x216e309862a90b3 0x174242ec68f0c55)))) (q (q (q (w 0xbdc134485f8a82 0x218e17b826490c3 0x14e2432c5690f91 0xd5c29c486782a6) (w 0x21ae43187f890d3 0x18ba436c3570895 0x17c433a486f8c26 0x10b2439c43f10e3)) (q (w 0x19043334335866a 0x21de115886290eb 0x215a43cc3590899 0x82c0cb487b8d26) (w 0x21fe1fc850490fb 0x220624085730cd9 0x1b8a441c5810cd5 0x187440146d18da2))) (q (q (w 0x1dc43a946e38c26 0x22160c783870e26 0x21ca443c5b1032d 0xc821ddc3bb0782) (w 0xd6400643c18432 0x22262d885e490e7 0x19a2445c2cb04c9 0x19a2446c61f057a)) (q (w 0x1c52447c481053e 0x9a238ac18f0daa 0x41a448c2e302a2 0x19140cb489385d6) (w 0x1b7e3ca86de912b 0x65a372c6d50dc9 0xd6422548978356 0x2266119800c86b3))))) (q (q (q (q (w 0x65a44dc14b04d1 0x1a3c316489d85de 0x2286307844a913f 0x19e2451c4030845) (w 0x183c13348a58c7a 0x22a6321847e914f 0x1792455c4a109f5 0x17e421148ad8b02)) (q (w 0x1c4e389818e915f 0x99a458c3cf0b81 0x22ce0a9835b1132 0x22d62c4820f0bd9) (w 0x224e08d84d31125 0x22de2b782190309 0x10bc20783a7071d 0x6dc09e802d0866))) (q (q (w 0xcec287851502de 0x18c413886170c62 0xcec21948b98c2e 0x22f62b985109177) (w 0x22fe1ec805506fd 0x1962460c4750951 0x160c2f348c38c6e 0x185431848c587b2)) (q (w 0x1fac34d8806918f 0x232e15488c29193 0xe3a466c33b0a29 0x192c30848cf881e) (w 0x234e056824091a3 0x18c246ac5f30cb1 0x17e411e48d784e2 0x236e25a843e91b3)))) (q (q (q (w 0x3246ec2590211 0x21543c648df813a 0x238e2d388e1870e 0x190434248e5859e) (w 0x23a63ca86c891cf 0x143a475c0050e1e 0x1652476c5730656 0x23be2878515036e)) (q (w 0x23c615c82c1032d 0xe1c00288e90e9d 0x23ce2b9865691d3 0x3247ac34511dd) (w 0x8ac12848f781a6 0x23ee2b9850e91f3 0x23b620f88ed0ca9 0x143a47ec40311b5))) (q (q (w 0x4e412648ff8b1a 0x1b4e36a86d29203 0x109236ac22f0155 0x22f432a4903815a) (w 0xbb40d98196917b 0x8ac12a8251049e 0x241e1188610920b 0xdfa484c2e304c9)) (q (w 0x1cdc199490b80d2 0xe1c3a5890d8d8a 0x24461188196921f 0x1952489c6370ca9) (w 0x7d418648fb91f6 0x245e0f0830c922b 0x18aa48cc11109dd 0x17e411f491b8c2a)))))) (q (q (q (q (q (w 0x196248ec4210172 0x162c1c7491f8552 0x24862f585e5078a 0x18ac1b1848b11f5) (w 0x96434385fd0c6a 0x17ac0d885e291f7 0x249630a862c9247 0x14c4299852f11f6)) (q (w 0x249e2fe862a91f7 0x24a630b84550c55 0xaa4495c1110611 0x24be230862a925b) (w 0x24c60fa82a90619 0x214442689338222 0x54c13a82710f96 0x189c315862d08c2))) (q (q (w 0xbdc34349358a5e 0x24d629989350bfa 0x11841b385eb1001 0x24864908196926f) (w 0x24dc31586171002 0xd9c2f188009273 0x18ac49c81b108c2 0x13642fe8649032e)) (q (w 0x248a49cc68b0d0e 0x185c400819706ce 0x964177862d0c66 0x14cc29781571272) (w 0x65a177c8fb126a 0x11843e546338c92 0x2134154830d03ea 0x15dc32b48fb8c4e)))) (q (q (q (w 0x214408888fa926b 0x213c31548518c4e 0xaa448b8936909f 0x14cc2978627109a) (w 0x9c4428884f0222 0x54c297862b04ea 0xf8c278484d8c2a 0x21342978924909f)) (q (w 0x21461ec84f2909b 0x1b2636586c90009 0x1b2e09086151179 0xaa411e82410be6) (w 0x9d449248bd8916 0x245e30a850e91f7 0x14bc45e88fb0ff1 0x213405c82ef0a62))) (q (q (w 0x7540e7832085df 0x7540e78324917b 0x2e4245891c91f7 0x14c429786cb109a) (w 0xbbc31b884d0916 0x1b2e08880ee85df 0x1eca426c06101d9 0x1854316893784e2)) (q (w 0xbbe29782ef1273 0x1e4a49dc41311a1 0x32c074493d8e2a 0x25061cd8654927f) (w 0x15f20b6c16d0a25 0xe1c3a586c50f06 0x55c48882649287 0x251e115824c928b))))) (q (q (q (q (w 0x251411882970c21 0x65a4a4c157032e 0xb2c33b414f829e 0x23ae475818e9297) (w 0x23e24a6c139128d 0x43c27948f984e2 0x254605c891c929f 0x2e44a9c5f30479)) (q (w 0x13ca48fc91f0552 0x1c3c0c749558916 0x10842f886548e1f 0x256608580ee92af) (w 0x65a3a7c74f070d 0x17c432c495b856a 0x209a4afc41f12bb 0x20a24b0c68f0d2e))) (q (q (w 0x25864b0882f0d46 0x3ba4b1c8af047d 0xb412749658172 0x25a60d9824e92cf) (w 0x1ed24b5c0b9047d 0x2e43d9496d8222 0x25c6138894692df 0x3ba4b9c58f0cd9)) (q (w 0x9c412a497580c2 0x25e62c7851092ef 0x19e24bdc32b0845 0x1b0c002497d8be6) (w 0x243436146c58d8a 0x32c22246c3800a 0x25fe05c8840921b 0x12b427749818916)))) (q (q (q (w 0x261624584ee9307 0x12b4346863511d9 0x14cc29782f7130a 0x122c20186150a62) (w 0x1ed2476c7c50222 0x236c47687c50d36 0x1a32476c403068e 0x23b43dc498789b2)) (q (w 0xbbe3e1835705de 0x1f12476c72d05a1 0x100c46d89898d1e 0x8c414e498b868e) (w 0x262e4c587b8931b 0xbba4c7c4030885 0x1a1a4c5c3571316 0x23f43e249918c82))) (q (q (w 0x9644c883470f72 0x184c4c5862d0a66 0xbbe1ab852f05de 0x24f247ec2750c59) (w 0x19e40e585a7059a 0x2d4077493d8cea 0xbbe17787b69317 0x14c429783531171)) (q (w 0x264e23082ee9173 0x22e24cac335071d 0x18c2177c2ef1326 0xd1428a48b988c2) (w 0x265e088830c9327 0x1a324ccc4b509dd 0x2676256899b85ee 0x8f2479c2a911e5))))))) (q (q (q (q (q (q (w 0x88c11e48d591aa 0x1b9e3cb86e6933f 0x236a486c3471219 0xcec1bf49a18bf2) (w 0x269619d842c9347 0x1f624d3c09f0211 0x18424d4c7cd096a 0x1a324d5c4110466)) (q (w 0x54c3e449ad85e2 0x26c604f8102935f 0x18424d9c40d0891 0x195a14cc29b0532) (w 0xc3214dc577055a 0x21543b549b583e6 0x13062608855870e 0x20a4d6c6491359))) (q (q (w 0x7e4186408383ae 0x26e61f184f2936f 0xb1a4adc2bb12b5 0x4ec12849bb8366) (w 0x6440ca82c6937b 0xb140c982c8937f 0xb26231891a858b 0xe3c1b18591122d)) (q (w 0x191c31983cd0c56 0x964343868b0bfa 0x14cc298852f02ae 0x18b24e0c52f124a) (w 0x9024e1c61904e2 0x118c31549c58242 0x2704164881c938f 0x13f2164c2ef0a5e)))) (q (q (q (w 0x164409e49c1899a 0xdfc48b8515004a 0x118c30a83f1066e 0x272e05c88a29393) (w 0x23bc195833b100e 0x18541ab88131392 0x8dc35785310a5e 0xb24177881d0d4a)) (q (w 0x15cc2e6453182a6 0x235e30c88d69393 0x118c29785310fd2 0x1eea297c2ef103a) (w 0xb2429785318d32 0x3dc08442c985de 0x22e2297c2ed01a6 0xe8c2f248b98c2e))) (q (q (w 0x159431849cd8bd6 0x17d429349cf88c6 0x256a4e9c44313a3 0x27561938323040e) (w 0x2324ebc6190c5d 0x166433a49d980f6 0x185c22f862e93b7 0x277e285853893bb)) (q (w 0x259c4b849e18a9a 0x130c22349678456 0x105422549e38826 0x132c34449e581ae) (w 0x153431649e785ca 0x27ae269868893d3 0x21aa39cc7990e71 0x14413349ed8196))))) (q (q (q (q (w 0xf3c2df49ef809e 0x168c2d2888493e3 0x27d6285853693e7 0x3ea4fbc13f0a51) (w 0x82419349f988ee 0x27f61f8850493f7 0x145a4ffc6370ce9 0x13342814a018492)) (q (w 0x165c1a3853c9407 0x281e0658266940b 0x231a504c481085d 0xa444dd4a0b8a9a) (w 0xc9a4ddc251049e 0xaec4ad82e7039e 0xca410882e6941b 0x1ec0ef4a0f8646))) (q (q (w 0x2834173820703bf 0x283650782bb12b6 0x65a508c0cb04c9 0xca416d82e10426) (w 0x55c1314a138646 0x285e1728262942b 0x14d24d9c4511365 0x1a844f34a198b2e)) (q (w 0x286e2b9851693cf 0x1ffa50ec5810ccd 0x225a50fc8010b32 0x11c29c489783a2) (w 0x288e2cc89fe9443 0x28962ff860d0499 0x289e2ff860d04a1 0x1132369c6d30009)))) (q (q (q (w 0x8244ad4a298996 0x28b60ac82669457 0xca419382e112b5 0x26f631189bc945f) (w 0x98a44ec2f51139 0xbd43438a3183b2 0x7541334a338c82 0x9420eac22b04aa)) (q (w 0xb2c134496992d2 0x16642e64a35827e 0x2806500866c946f 0x28e60fa81f30f55) (w 0x28ee2b986350cd9 0x952482c1d51209 0x28cc4784a3d85ca 0x18cc3434a3f8456))) (q (q (w 0x46c17383269483 0x29162af862c9487 0x2c523c0070189 0x292e02682629493) (w 0x143a526c49f0861 0x18ca527c583066e 0xadc0cb4a5183a6 0xd1c50c4a53857e)) (q (w 0x294c0e989909433 0x295e285853494ab 0x1fca52cc2e304d1 0x19da52dc7a103ee) (w 0xd1c1bb4a5d8c6e 0x1a242d8863294bf 0x28ac5094a618d16 0x84c1944a2b945e)))))) (q (q (q (q (q (w 0x181428b4a2f8576 0xbc43444a638cca 0x20a178c633032e 0x115c42140838092) (w 0x25c630c89709087 0x28f247cc61911f1 0x3644484a3d84da 0x233631088cc9123)) (q (w 0x259a4bcc61b12f1 0x18844c9496784e2 0x298e30d8a629327 0xeea532c117141d) (w 0x188447a43bb8976 0xc6e18d8a5491eb 0x12506c1171419 0x1b1c00246cf8d9e))) (q (q (w 0x1636680048d8f 0x63a366c70b031d 0x1c440c7470b8e1a 0x1c3638e8228831f) (w 0x8a2388c71f0451 0x1c6c114471d8e42 0x8a639182288e37 0xe1a38fc74b070d)) (q (w 0x1d441c347218e9a 0x1d2e3a983868e47 0x14221c3c755070d 0x1df4284474d8ef2) (w 0x1d4e3bb85088ea3 0x14223aac77b0a11 0x1e5c38045098eea 0x1b363cb86cc8e03)))) (q (q (q (w 0x1c7a38dc7970e35 0x1e5c284471f8f2e 0x1bde3cc86f68a13 0x1e123b0c7990ec1) (w 0x1e6436347758f32 0x1c2e3cc870a8d8f 0x1d4a390c7990e41 0x1e5436c47538f32)) (q (w 0x1be63ca86f88db3 0x1cea382c7950e09 0x1e543a2473b8f2a 0x1c363ca870c8e8b) (w 0x1bea3a6c7950e99 0x1e4439e46fb8f22 0x1d6e3c8875a8e7b 0x63a002c7910009))) (q (q (w 0x1e44391418f8f22 0x1b6e3b886da8e47 0x1bc2375c7710dd5 0x1dc439f46f18ee2) (w 0x1d1e3b887468e7f 0x1d9a3aec7710eb9 0x1dc43b747678ee2 0x1b3e3b886ce8edf)) (q (w 0x1cca3a5c7710e95 0x1cd437f47338e6a 0x1bb639a86ec8dff 0x1caa384c7350e11) (w 0x1cd4379472b8e6a 0x8a639a82288de7 0x259a39ac2731121 0x251413447718c32))))) (q (q (q (q (w 0xc3e187831a8eef 0x8fa03cc00700f1 0xcf4006431b8bee 0x127c218842f0822) (w 0xaa43e147798c3a 0x89c11288ea8ef7 0x90411e81250efb 0xfe42b089a28f0b)) (q (w 0xfe419f837e8f23 0x6ec33447958ac2 0x4cc11782508f2f 0x224644e82648f33) (w 0x8ac4a2c13104a1 0xfbc27d49678c3e 0x16a40a985369347 0x5aa52ac5630a16))) (q (q (w 0x6b45284a6780c2 0x299e0fb8a6694a3 0x294c18782e9064d 0x29a61708326861f) (w 0x29ae5078a53040e 0xc8a536c6030cd1 0xa7c186430f861e 0x29c6016824c94df)) (q (w 0x29ce203840511d1 0x225253ac8af0479 0x225633586690362 0x29de0a0814311d5) (w 0x173253cc6410d11 0x4fc0b24a7b8b2e 0x81c0cb4a7d8242 0x12c445242118422)))) (q (q (q (w 0xf6c1ef8386914b 0x25604a80f294ff 0x3ce53f863d0ce9 0x174a540c6070895) (w 0x1b82440c4f31102 0x15fa370c0d1000a 0x2422541c74b0f12 0x8ac1368a8581ba)) (q (w 0x2a26085893e950f 0x13ba545c483083d 0x592546c4830962 0x137c53c4a8f8292) (w 0xb540c682d69523 0xb5e136894685ab 0x1c9a549c6450cd1 0x2a5e1598a95831e))) (q (q (w 0x1a5426f82eb14f1 0x1600286dc9533 0xe3a19ac4a30669 0x37422484dd09ae) (w 0x1b762068453066a 0x28ee2e58a3b0ce9 0x108254dc69514f1 0x18fc1684a9d8902)) (q (w 0x9b41324a9f8e66 0x2a8e1ef84f29543 0x21e2552c0df0019 0x1c94157487981b6) (w 0xc7c17286b6954f 0x114c2184aa98652 0xd6606d83589557 0x2112556c63b0cb1)))))))) (q (q (q (q (q (q (q (w 0x35455248458c4a 0x70c0e2867681ab 0x2abe05680ee954b 0x1a44558c2f714f1) (w 0x7fc36687169567 0x1d5e38f875683ff 0xd5c2234ab587ce 0x8ac136824e956f)) (q (w 0x103422984489573 0x77e17981de9577 0x29e255ec69111cd 0x1c343874abf8d22) (w 0xaec530470d8516 0x1a7c13682e50642 0x2b0e0ce865a9583 0x2f2562c2a31559))) (q (q (w 0x137c3fc4005800a 0x2b1e01e852a817b 0x2b2602f80b701dd 0x2b2e1db83bd0a4d) (w 0x2ae2566c2bd0f85 0x2b1a567c61f057a 0x137c3444ac78076 0x20ba568c64105ee)) (q (w 0x16a42f54ad389be 0x187c15e894695ab 0xe0c1f34ad784da 0x2c424a4ad9870a) (w 0x1d3c39186c90eca 0x2aae2068aaa95b7 0x19a256ec58905cd 0x18fc33c4adf8c12)))) (q (q (q (w 0x1a543f94ae1859a 0x1aac4144ae38d22 0x20ba572cae30ff2 0x2b9441387f70d3e) (w 0x2b9e2d4868a95cb 0x1554574c3570a69 0x1a445484aeb8b52 0x2bb62b986649523)) (q (w 0x12dc27883b50ce9 0x2bc6166830895df 0x32550c22b1541 0x67c5614af38062) (w 0x1a342d486c09587 0x114c4364af58d12 0x304006486d881a 0x2be6165867895ef))) (q (q (w 0x19da57dc0dd04d5 0x162443a4afd8c7e 0x252a57fc61f0582 0xe5c41b494b8b2e) (w 0x1e4c2d348378726 0x2c0e15588ea9603 0x2b761928add0bd9 0x14da582c6390cb1)) (q (w 0x2bc2583c5550b52 0x7ac3894af18546 0xb3c1854b0983c6 0x16b40ab85369617) (w 0x2b041098a60961b 0xb62560c69f05ca 0x18143464b0f8e5e 0x2c4e44e86889623))))) (q (q (q (q (w 0x2bfe320869115fe 0x298258ac405083d 0x290258bc69f05be 0x1a7c109820905be) (w 0xff408b8adc9483 0x2ada56ec6ab043a 0x19d255bc453081a 0x3fc0444b198b2e)) (q (w 0x16ac1c740ff811e 0x2c761c684a89637 0xbc258fc6450ccd 0x2c8653c88e703b6) (w 0x2c8e25b84b10e95 0x2c9625b84b10e9d 0x10c2545c4051515 0x218a593c40d08aa))) (q (q (w 0x76c4ad4b2981ba 0x45c5328a0d13aa 0xf861f084f293ab 0x28361098209032d) (w 0x32595c351071d 0x10344224b2d817e 0x2cc619c837e965f 0xaac1864b3387ea)) (q (w 0x2cde1f6837c966b 0x2cca57bc0bf15ed 0x9c1ba4b3380d2 0x2fc219402786fa) (w 0x2cee14f865a9673 0x16f2538ca71049d 0x29e44738b3d83b6 0xce41fa8376967f)))) (q (q (q (w 0x105400643f580d2 0x2d0e1158b289683 0x2d162c384a3107d 0x2d1e2d882f90d0d) (w 0x18aa5a4c2f31429 0xf242df4b4b8d2e 0x2b2e56584f0969b 0x1e225a7c03f0699)) (q (w 0x15f45a8c3330e7e 0x10840d3801b16a7 0x2d5e02a818096ab 0x2d661da83b10a4d) (w 0x840454acb9596 0x7bc1864b5b811a 0x2d760a5826283df 0x17bc34685970a51))) (q (q (w 0x14da5afc6590c6a 0xb2633885350592 0x129a5b0c2a90cad 0x19b2253c4ab0716) (w 0x8403a44ab8b02 0x9a2010c08b011a 0xfa42814b638196 0x21be352886e96cb)) (q (w 0x6bc01483a900e9 0xd7a014c087011a 0xd5c4f243a9879a 0x2da624f842e96cf) (w 0x29a2187c2e5061d 0x284c15b8a53141a 0x29062d48a409427 0x17b2510c0451441)))))) (q (q (q (q (q (w 0x163c3334b6b8b06 0xc3e34a830e96db 0x284a5b7c6951321 0x1a9c3174a138d56) (w 0x166433d4b718c26 0x28bc16f832296e7 0x289e513851496eb 0xee42d0863f1109)) (q (w 0x2dde21f867b0cf2 0xbbe29a82ef0a6d 0x29125bcc50b0a21 0x142c48b4a458d2e) (w 0x76c5184b7b8a9a 0x2df606c800c9463 0x3044de4b7f81a6 0x2e0e19d842e9703))) (q (q (w 0x5644f04b8588c2 0x8ac5258976970f 0x2e26026815a9497 0x98c04e804d0019) (w 0x142c1774b8b84ca 0x2e42104b8d8a9a 0x2e462cf8674971f 0x18b21ddc3bb0785)) (q (w 0x159445c43c38aca 0x2e56206842c9727 0x15945cbc45b0c61 0x1a2451886329733) (w 0x24025cdc89d0d16 0x84418f49018576 0x1a6c3444b9d822e 0x2e8622e89a4973f)))) (q (q (q (w 0x17b25c1c45d1705 0x4745354ba387f2 0xaac561830c94d7 0x115c1fc8502974b) (w 0x11a42378420974f 0x2ea6285861088df 0xbc2184bab8c2a 0x2eb630b8431885a)) (q (w 0x18aa5d7c11101d1 0x165c5c64bb18aca 0x2ece2d8868a971b 0x2ed61fc845709f5) (w 0x14d25dbc3ff0a01 0x2eee2da8bb986a6 0x2ba25dec5a90d09 0x186c3324bbf8a16))) (q (q (w 0x133c3454bc18b02 0x188c3cc4bc38b5e 0x2f160db813c8f33 0x2f1e09982790495) (w 0x1a2a5e4c35706f5 0x199a5e5c5af09c2 0x163c30d8641057e 0x2f3e37c8128979b)) (q (w 0x11225e8c33b0a25 0x15ac5a54bd388aa 0x2f5e13d824e97ab 0xc2a5ecc68f14f1) (w 0x18545224bdb83e6 0x2d2e30a8b4a948b 0x18aa5eec5970a4d 0x15343154bdf8aa6))))) (q (q (q (q (w 0x2f8e24e842e97c3 0x2f96223804f0891 0x18aa5f3c40d08aa 0x14425f4c4590d5e) (w 0x18545f04beb8b02 0x1c00580c297c3 0x1a1459e868897db 0x2f5e30c8bd6967b)) (q (w 0x17aa13dc27b13ad 0x188445d49d78436 0xcd630e83349177 0x2f1a5f7c40d08a6) (w 0x133443c4bf1857a 0x2fd62cc8a5c97e7 0x2c7a5fbc2190bd9 0x7442f44b1f8b02))) (q (q (w 0x6f60de859497f3 0x14525fdc4111175 0x134427e4bfd8a16 0x22a626188a897ff) (w 0xdd250ec61b1439 0x181c3324c018676 0x24d615589349807 0x1742602c1ab12f1)) (q (w 0xaa411d4c0783ea 0x302e24084f29813 0x1792606c3eb0bd5 0x178a607c5ed0792) (w 0xa7c1844c118ac2 0xcec285850e9827 0x3bc45f84f2982b 0xfac2b08c00917f)))) (q (q (q (w 0x16cc2f24c1786a2 0x23c44b981969833 0x2e5619d8b9492e7 0x306e20984d70891) (w 0x143a60ec4130891 0x2f142874c1f8c16 0x2f16300860b0a2a 0x60a610c3f906fd)) (q (w 0xbdc1354c2382a6 0x309e111826a984b 0x1a443324c298bf6 0x30ae30d86410b02) (w 0x30b624f861d0859 0x30be24f8693107d 0x99a618c15304cd 0x18544e74c338c1a))) (q (q (w 0x30d6240866c939f 0x30de115862304a1 0x4f261cc7050291 0x3dc14e41b5836a) (w 0x30ee137824e81ef 0x30f61378133186d 0x2baa54dc2e31535 0xd745a04aeb8a16)) (q (w 0x16fa5a0c44d0892 0x8b41264c3f83a6 0x80443e422d8266 0xf3c023835e90fb) (w 0xe1a620c37506fe 0x4f2621c39d08d2 0x245c0d98c458062 0x220c33286050a22))))))) (q (q (q (q (q (q (w 0x512623c6a30b02 0x3126293852b0392 0x1b4a625c50b10cd 0x257a626c0b30176) (w 0x2744d84c4f8916 0x126420988a89363 0xbcc17689729153 0xa5614a80fa92e7)) (q (w 0x3146303869313d5 0x314e1f483f1071d 0x182c30086071401 0x280644e89908c03) (w 0x19940dd8291032d 0x8c0be4c558cd2 0x1df411e417d805a 0x2e563108b948efb))) (q (q (w 0x312a62bc2ad0cb1 0x68c32d4c4b8aa2 0x7741ea85bc98b3 0xab462c823a98b7) (w 0x31761d8834e98b3 0x179a62fc4b51069 0x6b40be4c61873e 0x18be231862e98c7)) (q (w 0x276a632c32b0a25 0x12044614c67896a 0x1894060894498d3 0x2cbe2298b2e928b) (w 0x13c2635c13315ad 0x7440bf4c6d821e 0x27d60ab89f498df 0x1102638c0dd089d)))) (q (q (q (w 0x159c316487190e2 0x31d609c897898e7 0x31de20684531175 0x264263cc60b1199) (w 0xa7c3364c7b8b52 0x174c18684810ae6 0x7e41f1811309e6 0x165c256868a98fb)) (q (w 0x1a34303844e98ff 0x320e25689da9903 0x319a642c6990c59 0x12d433a4c678c6e) (w 0x122c4204c878c6e 0x322e2be86569913 0x9e431182b50459 0x260e0858982991b))) (q (q (w 0x28bc4ad82df13f5 0x165c2e549fb96ea 0xcec3108434945f 0x30362d78c0c96eb) (w 0x3102647c135030d 0xe8c1bf4c918676 0x32562d482c89927 0x18c264bc23104c5)) (q (w 0x1aa45e04c9984ee 0x120430d84aa9937 0x122455144ab883e 0x327e3488a1c993b) (w 0x234a639c27718e5 0x16c452948d3853e 0x80e10189d89943 0x1252651c3c70a09))))) (q (q (q (q (w 0x12d448c4ca5872a 0xfe422e8504994f 0xec42f888da9953 0x28144384cab95de) (w 0x98c065860d088a 0x3252502c4b504d2 0x122c46a45538aa6 0x187424f8ba0992b)) (q (w 0x18742288a4c995b 0xeac0de4a4d881a 0xeae30b8b26837b 0x2f4a525c2711495) (w 0x115c5f94b27881a 0x2f3634a8bcc97a7 0x2e525f9c69118f5 0x11743c84b9588a6))) (q (q (w 0x259e13789668f23 0x2c7a5d0c6211741 0x114c60b4b1f8c36 0x8b6311822c982f) (w 0x28aa3bcc45d0ef1 0x187436e4a2b84da 0x27ee34f89fa8dbb 0x311a535c6ad14d5)) (q (w 0xe2458e4c478c2a 0x31c00480c8963b 0x3262af8c46818f 0x3241bc48f106d) (w 0x12241c34c4780ce 0x16c0b34c7b8906 0x1a745db41438286 0x32be13b862c976f)))) (q (q (q (w 0x162410ac2150bd9 0x32ce54e86649963 0x140265ac56d195d 0x74c5a64cb787f2) (w 0x32e60668440969b 0x33465dc34911d1 0x12fa65ec835087e 0x113a65fc7210ed6)) (q (w 0x121c20f4cc18826 0x1b4c3618cc3870e 0x123c4a0841e998b 0x196400d8b02998f) (w 0x4aa581c421083e 0x328c27f4cc98336 0xb8c13982689947 0x7040e485d09997))) (q (q (w 0x2e462f88b90999b 0x7ba61dc22b1875 0xd5c4f141ef821a 0x18f425c867493c7) (w 0x33463a4834e999f 0x334e25c84bb1109 0x2ac2337c2250cdd 0x163c3324cd58d26)) (q (w 0x17fc305843499af 0x13c41ca84ee99b3 0x216e351885a99b7 0x200266ec5671931) (w 0x32d266fc8050d46 0x1c8c3b24cb58d46 0x2efa671cca519c3 0x159442d4ce58a9e)))))) (q (q (q (q (q (w 0x339e28c826690b7 0x54c674c5510a6d 0x17042f34ceb8a16 0x6dc0d585e699db) (w 0x18c36286d699df 0x4a436786fc8daf 0x1c3c382814499e3 0x32d63098cb499e7)) (q (w 0x33d6257848309dd 0x178a67bc4b50cf5 0x14a267cc58707e6 0x35c2244cfb8bee) (w 0x32845b74cfd882a 0x18343018a1a9943 0x614012817e9437 0x340605c87b699ff))) (q (q (w 0x1242674c60d19d1 0x33c2681c71f0ebe 0x33c611d823d0032 0x34160c881950585) (w 0x251a587c18f161d 0x12bc3a74d0784de 0x7142d34d098966 0x24460a589109a17)) (q (w 0x343613b826904ca 0x244613489111121 0xdda687c89d0d19 0x344619e842f0046) (w 0x10824a2c26f1289 0x12d44194d138916 0x1d3c3a2834e9a2b 0x34663a6874e9a2f)))) (q (q (q (w 0xf9268dc5610a1d 0x18545cc47578eae 0x15de2bb88849733 0x2e261318b8904c9) (w 0x319268ec3e30ba1 0x1840b44c658242 0x33463698cd09a3f 0x14f4486c90d04d5)) (q (w 0x1444622850e8a7b 0x348620585fa988b 0xc1a691c481083d 0x72c4424d258552) (w 0xa8415387149a4f 0x34ae30182629a53 0x2c92696c48b123d 0x4441854d2f8d92))) (q (q (w 0x34ce06e844c9a63 0x178a69ac12502d5 0x6841864d378d3a 0x34ee37c870e9a73) (w 0x34f631c84870ca9 0xa0269fc2f713d5 0xb2c5b14d418456 0x5b60b9816c9a87)) (q (w 0x22120b9c1210475 0x18dc32b4d458b3a 0x352620084209a8f 0x27ca6a5c403083d) (w 0x12d42764d4d890a 0x354605c8a749a9f 0x4f26a9c1f5060d 0x122c5c74d55805a))))) (q (q (q (q (w 0x3566112823a9aaf 0x12dc6adc5a30ce9 0x8fc05a83309abb 0x121c58a433192d6) (w 0x358636687829abf 0x2bf2555c61d1555 0x115c4e04d63859a 0xec45c8843e9383)) (q (w 0x23b638588ec9723 0x13f26b2c06107c9 0x71c0b44d6787f6 0x5ac01b81649ad3) (w 0x20d407088409ad7 0x13c42428a7e9adb 0x33c3694d6f89de 0xa9432b4d71819a))) (q (q (w 0xe5c2bf4d738c76 0x88c50880e89aeb 0x35de13782549423 0x228a6bcca7f09e1) (w 0xb8c1934d7b8656 0x2b461e4d7d84e6 0x36061ca85d29aff 0x172a6c1c2cb0611)) (q (w 0xe562ba8655072a 0x267a4d9c0dd1365 0x15d42e5499f853e 0xb343894d8594fe) (w 0x100c6634d87859e 0x90409187849b13 0xdb41b285129b17 0xdb609f852c86cb)))) (q (q (q (w 0x276c6c6c5ef0a51 0x12341f04d8f8b32 0x36465e7870e87c3 0x364e0e381cb0a51) (w 0xdda6cac48b0cb1 0x44c5ed4d9787b2 0x12e025810297b7 0x1b226ccc5630bcd)) (q (w 0x33c0754d9b8176 0xfc0b44d9d80b6 0xd3c6d0c0391b3f 0xef41d985d09b47) (w 0x369e2698cd49b4b 0x29e26d4c01d02d5 0x6843894dab8d26 0x5ac36781c7050a))) (q (q (w 0x33c185830d02d2 0x4aa6d6c0e101c6 0x5a40b280e71a72 0x310c361841e9a73) (w 0x149442f85cd072e 0x1b3c36986fd1a72 0x20d42218da50696 0x2c405b84031b5a)) (q (w 0xd2c2214daf83ea 0x174a6d8cd710da6 0x11a458a4db38aea 0x36d63a083870666) (w 0x1c741458287060d 0x36e661287c49b6f 0x330e3a083331985 0x27fa6ddc46d0bf5))))))))) (q (q (q (q (q (q (q (q (w 0x12ec21f8dbd8772 0x1c8c3b284929b7f 0x11bc3b484929b83 0xe64221843f1ae2) (w 0x370e20184210846 0xdec1bc83f908c9 0x371e1c284929b8b 0x10fa6e4c1c702c9)) (q (w 0x134c5db4dcb98ba 0x1b4c6d08442976f 0xbdc5f94da19ae2 0x1c3c6858afc9b9b) (w 0x121c5824dcf8f1e 0x374633c87f8960b 0x1ed26e9c2bd0f69 0x1fe26eac7c5147a))) (q (q (w 0x1c726ebc7ef1b4e 0xb8c5504dd98516 0x5ac0e081489543 0xedc38f4ddb82ce) (w 0x11bc2498dc30ebe 0x100c21084230732 0x3a46b88c7a9b87 0x100c21084e70966)) (q (w 0x110c01f81669bbb 0x124a6efc0cf00b6 0x333c6e04de18ebe 0x2a7c33d4de38c9e) (w 0x1fe46f18c7b0cea 0x4fc0a08525184a 0x1b0c00a801d02ce 0x33c06680cb0692)))) (q (q (q (w 0x10842118399087e 0x1b0a6f1c8350806 0x379e0678de5819a 0x4fc29c4de98732) (w 0x5400e81670a9e 0xd1c3f8850b1bd2 0x378a6f5c403087e 0x10842118deb0456)) (q (w 0x19d26f1c8350806 0x1fda6f6c66d0c6a 0x30943fc8de313fe 0x740b3813f0a4a) (w 0x8ac6f586c3002a 0x20d406780cd0196 0x10842118399087e 0x8ac6dc4de38806))) (q (q (w 0x1494180867b1bd7 0x2b240b3816b027e 0x37be3618015003a 0x70438281eb0e1d) (w 0x740b38ddb02d6 0x33c5708de9002a 0x1d1c6e3834e9be3 0x44438187070ec2)) (q (w 0x5400e8ac91bb6 0x10fc3278def1bd2 0x33c06680cb0806 0x18ec6454def8732) (w 0x22146fac7831be7 0x30926fbc4870e3e 0x37ee4178df98456 0x7ac180867b1bee))))) (q (q (q (q (w 0x4fc0a0852503ea 0x2b240b3816b0606 0xd243618015003a 0x18ec32b4dfd8732) (w 0x1c2c1c284931bff 0x1dd43a3857d069e 0x1c1c0fa81eb0ec2 0x44418181c10e06)) (q (w 0x2b240b38ddb02d6 0x37f46f48015003a 0x108c1cc8de31bde 0x32c201843f0842) (w 0x1d8641a80cf019a 0x4ac0b481890291 0x36b23bacddb1992 0x33c3678ae11612))) (q (q (w 0xb641824de3819a 0x4ac0c581890342 0x4fc6f543059992 0x1ed46f1830502ce) (w 0x1b1c367872d0dfa 0x1d8405b80e101c6 0x33c06680cb046e 0x9b452c4305906a)) (q (w 0x743b0c167027e 0x10842118de9002a 0x296620188350196 0x107c1cd89131ba9) (w 0x2b3c3e18cc5091e 0x1c0c37e87750692 0x2dc07186c70d9e 0xc1417d8a59015a)))) (q (q (q (w 0x10fc06580cd019e 0xc1611b8403106a 0x1d7c6f584bb0e3d 0x2966273864f0926) (w 0xa1c57e85210bf5 0x1c7c6fb8de08a43 0x1b3404a828e9bc3 0x195c2be87830dce)) (q (w 0x149c6fd85f70bde 0xc046f083bd0976 0x1ed418181f503d6 0x139c21e80cb14b2) (w 0x5ac0b381c1027e 0x37945648015003a 0x108c2378d9d0732 0x25618284030842))) (q (q (w 0x37aa147cdf90ff1 0x376c38187210976 0x59c09f80cb012a 0xe646f28015003a) (w 0xc142378d9d0842 0x743b084030846 0x36740658de5002a 0x100c21084230732)) (q (w 0xedc02f890e812b 0xe6404a844301d6 0x100c210842308de 0xa8c6f94095860a) (w 0x36bc6d68b0903d6 0x12ec296813f051e 0x34246da8493077a 0x1e2436486d30196)))))) (q (q (q (q (q (w 0x1bf43ba86c50ebe 0x2c436387030d9e 0x11a411b80cf016e 0xc223b0c43d01c6) (w 0x59c166863f0a42 0x1ed46d68cc91612 0xe042448521897e 0x38418284690ec2)) (q (w 0x1bf43ba84030ed6 0x2c436387030d9e 0x33c04a80b701c6 0x3842904761846e) (w 0x1b3c37e87750ed6 0x33c07186c70e06 0x2ac43fc4521846e 0xe4c27985208eeb))) (q (q (w 0x107c6f383810706 0x2dc18284030ec2 0x148604a80e10162 0x11a41c384bb1ba9) (w 0x379420f476185f6 0x33c06584030ec2 0x296656787c28ec3 0x123c489839b083d)) (q (w 0xe0420184bf14b2 0xe4c2794daf8706 0xe046d78c7b083e 0x1b4c3b585210ec2) (w 0x2b418284030d8e 0x38406780b1016e 0x33246ef4521812a 0x1d8637f8da10da6)))) (q (q (q (w 0x59c31f85250ced 0x1bf46648b090602 0x68433983068ed7 0x36dc291812b0bf6) (w 0x1bf43b5816902d6 0x1dae1db86cf19a2 0xc040fa86f91b9d 0x368c0cd81e31992)) (q (w 0x3b43b5834b1bbe 0x1d843a48443076e 0x147c14385fa8ed7 0x361c31f8afd0612) (w 0x17ea6d0c1eb1612 0x34e46db86730a46 0x334437e8da10616 0x1dac02d80e70d9e))) (q (q (w 0x1dcc25f87b50a47 0x8dc05b80b10ec2 0x100c2908443076e 0x31ec04a830508d2) (w 0x1d841828443076e 0x25405b80b10a42 0x1f123b5c403046e 0xe0c6da4d398c82)) (q (w 0xedc2914da1897e 0x100c05b80b10886 0x1dcc22183b71b42 0x100c05b80b10ec2) (w 0x25429083050f6a 0x28bc3464523846e 0x28be57f86410fe6 0xabc0d0819d02d5))))) (q (q (q (q (w 0x331c32d82af8c76 0x12b411b8a2f0fee 0x28be20f839b0726 0x368a57fc0e709e5) (w 0x1bec1a58ddf1992 0x1d2439287270d8a 0xbdc51746fb8ec2 0xe1c1c98aff0df6)) (q (w 0x1d8422183b70ff2 0x25405b80b10a42 0x100c3b5841f046e 0x148c18284af096a) (w 0x13cc1c983328e4b 0x1d0429187250222 0x25405b80b10ec2 0x100c3b5841f046e))) (q (q (w 0xe1c2478a588a47 0x11a420182370ec2 0x2b42018443076e 0x2962392c0b70162) (w 0xe0c1cd84bf1226 0x1d0422183b70666 0x107c11b87610ee6 0x2c405687250806)) (q (w 0x33240b44725816e 0x39c157472782ce 0x296427986550cb6 0xccc37d83930736) (w 0x1d843a08443015a 0x31ec20f82fb046e 0xedc3b085230e4a 0x2dc05885210886)))) (q (q (q (w 0x8dc2018305012a 0x5436140958f62 0xedc00a890e855f 0x3ba182c44301d6) (w 0x37742738521802a 0x148e20184230842 0xe6441a846f0609 0x1bee20184210846)) (q (w 0x1c9637d80cb1541 0x3b419984e7083d 0x342439d86c90072 0x218c3f447618806) (w 0x1f7c6d387e88ed7 0x37a441a47e78fce 0x28be20184210846 0x67454aca950561))) (q (q (w 0x1f6c4b58241044a 0x37c4292867a9543 0xc0418182410fce 0x108441a8aa1087e) (w 0x14960e084030846 0x21842f982cb1ba1 0x2a863ed896b04d2 0x1f7c3cf8bb70fc5)) (q (w 0xc0c41982410fd2 0x2a8408681f50602 0x5ac085813f0a4a 0x5400e8ac902ce) (w 0x10842118481145e 0x149641a80cb0806 0x36b434e81f50fc5 0x1fa430482f713d6))))))) (q (q (q (q (q (q (w 0x1f6c3ef8de30ed6 0xa0429280b9016e 0x25441a80cd0196 0x72c16845258c4e) (w 0x28be4b78a2e93d7 0x88c550c2e304d5 0x59c09f87b312d6 0x2dc02f8423003a)) (q (w 0x20d40658525145e 0xc12292c0950806 0xe642378d9d1bca 0x149420184210846) (w 0x1c76367871c945f 0x12ec31b8d89070d 0x25bc5174aff8972 0x2543d94a2f812a))) (q (q (w 0xa0466989ec976f 0x894181819d1542 0x2edc4b582410446 0x59c0b5813f0382) (w 0x3ac1cc801d0196 0x17c56484210846 0x100c2928a2f016e 0x2a52292c627012a)) (q (w 0x5ac112819d0382 0x744b5824102ce 0xabc07781111bce 0x108421184890916) (w 0x33406787b30172 0x13ca517c403106a 0x25bc2914aa18222 0x2562928095145e)))) (q (q (q (w 0xc9444a88fb04d5 0x1ec2292c61b0d5a 0x1a7465b48fb812a 0x15541fc8374945f) (w 0xd3c28f85fa976f 0x32de1c2846d199e 0x37fa664c12b02c9 0x30e43874da18546)) (q (w 0x368e00a8da89873 0x2dca6d4c3b91a2d 0x14e251acd8f146a 0x2be41324dad82b2) (w 0xb9c1324af98c6a 0x4400c816a9b5f 0x373e3818dda9b6b 0x374609182a70481))) (q (q (w 0xe1a6eec41b018d 0x19e41dc8ddf8c7a 0x67c0b54de18cf6 0x18f41dc8dc09bc7) (w 0xdd26f2c6790cf6 0x2b7a6f3c3f90ac2 0x1d2a292c5250c36 0x25f433a8dd90772)) (q (w 0xa1433c4adf8be6 0xec42784de98c7e 0x5a40e485ce9bd7 0x16a452b45cf83ca) (w 0x1cf41994def8a96 0x1cf61cc84930eca 0x243c39b83490a11 0x1cf432885fb0666))))) (q (q (q (q (w 0x79438745098732 0xe742bf465183da 0x123c243874e8e7b 0x16042b085128ecb) (w 0x35661528d589be3 0x1b0a6e3c3811b8d 0x37ce21084230732 0x1eca6fbc5f30ca9)) (q (w 0x163c5904dd59baa 0x186c590c6410cca 0x1a4c34888169bf3 0x1240ad4df99bf2) (w 0xa7c4e28a628093 0x37f614f89c49bf7 0x37ee2c08dfb1105 0x29844738291110d))) (q (q (w 0x190450e8df10366 0x1aa435587ee9bff 0x37041ce8d809c03 0x380e558881c9b03) (w 0x36020dac02b0369 0x20726c0cda508d2 0x1a4c3f74e058d5a 0x38143fc4e078d2a)) (q (w 0x16a43434e059c0e 0x38260a0852c9c0f 0x1a22583c50b160d 0x38147014e0b85ca) (w 0x12b425984bb1036 0x383639f86fc9c07 0x18142874e0f8666 0x384e2a5850e9c23)))) (q (q (q (w 0x174a70ac58f0279 0x142c7094e1783ea 0x2a3e0d08a8e9c27 0x9a270cc6b51455) (w 0x57404a4e1b81b2 0x7240e38a5c812b 0x2a9e3668aa68393 0x77a70eca311a1d)) (q (w 0xfa41c741df8b5a 0x1ed408b879a9c3f 0x1a8434f88169c43 0x38961a384429c47) (w 0x1fa2713cb8f0fb5 0x286c32d4e29971e 0x4cc311829f04a2 0x289a50dc279178e))) (q (q (w 0x2b345e34a278c46 0x2f1e08d87ba959b 0x100c20f832b1435 0x2b456680ad11f6) (w 0xb7a50dc84111f6 0x82c16f4acd8b0a 0x25ba715c3230652 0x16142884a1b9436)) (q (w 0x2102716c563025e 0x158c0bf4a1b9436 0x4bc2c285129c5f 0x2cec1294e318ac6) (w 0x1454289860d0ae6 0x2b420f832b10ca 0x2543e481330fee 0x286c2018e270c46)))))) (q (q (q (q (q (w 0xbdc4884a1b9082 0x298644e8a609677 0x389e1c08383097d 0x38ce171811b0645) (w 0x23ec0568bf112dd 0x21f250dca1b1082 0x21f41934bf1856e 0x38ac15f82b705be)) (q (w 0xb6c43e4e2b8d2a 0x29a271ac3290646 0x38d415b8a5310fa 0x286e50d87b494d3) (w 0xa725a3cb4705e1 0x24440cb823101fa 0x1f840588db09223 0x1d842214e358806))) (q (q (w 0x6c20180b11ae2 0x12cc2578393070e 0x21045508403083e 0x17cc0b985128ec3) (w 0x31220b9c6590ae6 0xaa432d4aa1958e 0x38e63b08a1a9c6f 0x3b436980390885)) (q (w 0x100c08880b11ae2 0x4cc2b48a269c77 0x38f62f9823a944f 0x2ff271fc26f11f5) (w 0xa9c3894bfd8aa2 0x30f447d4e418542 0x2104722c0ad1c87 0x392605c87de9c8f)))) (q (q (q (w 0xedc22180cf0d85 0x6c71c80b1197e 0x392e4208403083e 0x38d4713c7731c4d) (w 0x389a726c3471896 0x38dc72684431ae2 0x6c71c8e4b0736 0x286c4208403083e)) (q (w 0x330a713c8fb1c8e 0x100c1a38c4b1c6a 0x110c6b88cc29c6b 0xe141c180b91c6a) (w 0x107c00d88fb1c4e 0x330e72388410806 0x1f0a713ce3d0cb1 0x4343cd4cc39986))) (q (q (w 0x158c2c085129c6b 0x37fe3488dfe9c73 0x1eec3e286931735 0x1d8421080ad12d2) (w 0x12b4201822b1c7e 0x1d86661861f1436 0x1f8a50dc6411c39 0x25bc2104cc38172)) (q (w 0x22123b0c4030ec2 0x2dc71d4e1d854e 0x216642c87b49c77 0x30ec4b48a1b11e1) (w 0x341a50dc61f0456 0x2b42914d078266 0x12b447d87c31436 0x286e71f87610916))))) (q (q (q (q (w 0x1f0a723c6530b99 0x286c3dd485990b2 0xedc065898e9c97 0x8ac2348cbf10c6) (w 0x286c3b0848f1c7e 0x1a4c51f887a9437 0x286c71f87c30c3e 0x1ecc3b084811c96)) (q (w 0x392e0a98c5a9437 0x65a726cc4b1029 0x1eea727c205041e 0x394e3b08e518916) (w 0x148e29180b91435 0x9046fc83031b01 0x5400e8e0301de 0x12042568dc31b82))) (q (q (w 0x108c1cc881b08d2 0x1d842918e490806 0x148e7298a1b046e 0xe643b98c4d0845) (w 0x12fe2348cbf097e 0x1a8443186091c15 0x110c06587b504e6 0xedc47d84ad0806)) (q (w 0x1d84234848f197e 0x4a23b9c52309c6 0x195c36281a30dea 0x8f412085f3003a) (w 0x2e406780cd1aa2 0xaa44c78c4d812a 0x11a465f83b70ee6 0x123c29184e31436)))) (q (q (q (w 0x67415847738ec2 0x1bcc08a8225010a 0x3bc11f82410e56 0x5400e80170ed2) (w 0x108c1d983bf1b8e 0x2e46e18001097e 0x138c50d87610806 0x51c0e640858a46)) (q (w 0xbfc15387010d9a 0x1d7c11285270606 0x9041db83bf077a 0x124c077823f0636) (w 0x5400e80011b82 0x108c0428dc30732 0x25420187730172 0x138c50d876108d2))) (q (q (w 0x46c6eb40858a46 0x1a2a0a3c4e31096 0x1a8466588931c96 0x375a0e6c7f705ee) (w 0x51c51781cd1536 0x312c3f8414789c6 0x1f5c54d87c8839b 0x12fe3118d06877f)) (q (w 0x148e17982ed032d 0x35f2042c0850f89 0x1bce719811b17e2 0x21623b0cd6d09dd) (w 0x1d843d9848b0902 0x38fc13987da8ee7 0x35c4290842290b3 0x31ea449c4031c76)))))))) (q (q (q (q (q (q (q (w 0x286e44984f10762 0x1dcc41a843f0222 0x1d8604284030ec2 0xc84100820b1221) (w 0x3174278477385ca 0x546b88cbd0e92 0x10fc067810b01de 0x38ac3e149118806)) (q (w 0x1fc400e8cbc945f 0x2184111815312d6 0x108c4888a2f13da 0x2e441a80cb019e) (w 0x122c24188fb0806 0x2143b0897f0912 0x28be15780ee9223 0x3bc27880551b2d))) (q (q (w 0x3bc08787a097e3 0x21941bd805500da 0x10fc195834704e6 0x100c48880b90846) (w 0x119447d8085012a 0x138c20d86270872 0x286c5c749118ec2 0x244441a843f0222)) (q (w 0x1d8604284030ec2 0x23c2488c01d1be5 0x33e433385ed03a6 0x286e30f858707e6) (w 0x32fe26c84e1071d 0x1fe0a6807f00a5 0xcca0a6c1b30cd5 0x16341c743818702)))) (q (q (q (w 0x21de065887699f3 0x20d2683cda70f85 0x362243bc08510ee 0xd242948cc50bde) (w 0x343f08597001e 0x4fc0a881530d1a 0x8cc269886105ee 0x1f9c3b5843f0c12)) (q (w 0x20d406580cf019a 0x21420188770fbe 0x1eca43bc8fb0ec2 0x17aa43bc8771c7e) (w 0x212a662c3f90ade 0x214c18f86c90eca 0x8fc1a4829f003a 0x88c3018815047a))) (q (q (w 0x2cec43181530416 0x1f3c3f782731996 0x108c5c78481012a 0x3132425c2f70806) (w 0x4343d34d6d8552 0xdec02a806d01de 0x212c211832b0ad2 0x33c066843f068e)) (q (w 0x119472488350196 0x189c20184390836 0x1f3c43b8237010a 0x8fa425c761012a) (w 0x27b26bec4231222 0x14224f6c0cb1212 0x142611e823f003a 0x27b46c0c2730f69))))) (q (q (q (q (w 0x1d8424385090446 0x21441a84230842 0x21dc47d80b90806 0x32c26981468a13) (w 0x100c21084810a12 0x23ec05c8085106a 0x100c21f88771096 0x35b46834147810a)) (q (w 0x21dc4258147106a 0x83c2f24085810a 0x9020a3c5570b52 0x2143e245099222) (w 0x13bc4498c7a810b 0x8ac61847618222 0x30c430688669097 0xe1a449c55d10ef))) (q (q (w 0x2a3466d8d710762 0x12d407080b709e2 0x27b62ae88669223 0x237a6b6cd7115fd) (w 0x21f40a58ccb02fa 0x1cd425f82b512b6 0x1ecc3da88fb1c86 0x98a0bec8fb10b2)) (q (w 0x256c170814b0456 0xbcc5bf8268856b 0x259c61d88f10296 0x54470d48598c3e) (w 0x1bce35686f292cf 0xa2c2fd851f0ea9 0x612145c6370cea 0x21f40c34d979c9e)))) (q (q (q (w 0x370e0998c8d0ad2 0x144a4f6c9ed0f79 0xa7c32b85730ad2 0xcac31b8133097e) (w 0x21420180ad0846 0x21041cc84b51b82 0x2b421184bb0972 0x23ec72180850806)) (q (w 0x380e2d086769bf3 0x386e41088f1097d 0x38ae2018e450845 0x246048841d1605) (w 0x147c2fd809715bd 0x24442084871a2e 0x27fc6c482cf0772 0xf457086371066))) (q (q (w 0x5f441a8403087e 0x25cc44d4091810a 0x212c4108e1b0c46 0x1e0c2bd81a8812f) (w 0x147c2fd871b0e1a 0xc0431e8ccf13b6 0x37946e082cf05fe 0x5c04b834901de)) (q (w 0x2b842018015003a 0x8ac57c83990902 0x1da465b8492802f 0x2b84369871d0e92) (w 0x25e201843f007a 0x100c21f801711f5 0x21041cc80970196 0x37e441a80911c8a)))))) (q (q (q (q (q (w 0x5e715808502fa 0xd244ed863d1b81 0x33471f80168123 0x37ca00bcdf9106a) (w 0x5436540978806 0x391400b80cd012e 0x100c21f803d1c56 0x5e0be8df9106a)) (q (w 0x25e62589f119d5 0x370200bc0170f65 0x4446f5417d8732 0x6a6201843f0ec2) (w 0x365a180c9cb002d 0x224c618836b0462 0x8ea249c56f02a6 0x171c183457b8346))) (q (q (w 0x195c14d8d870cee 0x2972386c6370552 0x342c183471b9b0e 0x30c43de471d8cee) (w 0x1d863aa85fb0446 0xc124b9caa5060d 0x18dc6c484030196 0x2b7e042841d0972)) (q (w 0x9040d1801d0251 0x1732581c2a90cae 0x31243b04cb78b42 0x7421e83310bee) (w 0x2b7c19986fb0002 0x1cdc384874b0806 0x12e425d8d890e3e 0xc0431b8aff083a)))) (q (q (q (w 0x2e3c04a8085002e 0x148a3b0c403002e 0x54c04b826b1c62 0x17dc0df8c490fe2) (w 0xa941988cd30446 0x3134067801d055a 0x1bec065843d1ada 0x5c33880951606)) (q (w 0x2bfc38486ff0656 0x18dc6c4871f0e6e 0xc0404284b90976 0x5c05c876104e6) (w 0x12e425a817c8663 0xcc418080850976 0xcc647d801712fe 0x2cc05d86c90ec9))) (q (q (w 0xb4239bc423083e 0x1be4396828b1606 0x121c3b287210e96 0x72c31b8d89083a) (w 0xf44ff83b90e6e 0x23aa145c403087e 0x315c6f480b30176 0x72c14588c30842)) (q (w 0x20d421f89ff007a 0x25420186371066 0xa2e1988017010a 0x21da39bc1530f79) (w 0x284c3df47618aae 0x160430d8e108ecb 0x90243bcbc10ac6 0x37cc077801d05fe))))) (q (q (q (q (w 0x107420180cd055e 0xe646f2803d0732 0x5c04284e311d7 0xcc441a8403087e) (w 0x1f0c5e3876495bf 0x2bfe27187b504e6 0x100c21f83470399 0x18fc0cc8714839b)) (q (w 0x19e46f081970b42 0xb2c16d82e10cf6 0x1cdc0e6827304d2 0xe640428aff0122) (w 0x10fc41a80cb09c6 0x71c54f40918806 0x363c4ed83870e6f 0x2140e68b730692))) (q (q (w 0x100c21f83010732 0x2b7c04841cd8662 0x246180828b0662 0x8fa459c8b31125) (w 0x13c440a4a9f8252 0x1d8650987610216 0x100c21f81a911d5 0x1aac19041a9906a)) (q (w 0x28d452988170432 0x224c17188151136 0x32c40d87ef04e6 0x207c1d8876091d7) (w 0xd1c68b87f11042 0x43c03687a08ec3 0x1fcc4328bf11b8a 0xcac31384390836)))) (q (q (q (w 0x2196201843f068e 0x8944be8d9305a1 0x32f400e896b0bee 0x1d841a48c7b0e66) (w 0x120c01e80cb1126 0x100c21f834711d6 0x21414581a9106a 0xcc418083990122)) (q (w 0x2544328273002e 0x189c21c8465083a 0xc040d488eb0836 0x20d4201843f068e) (w 0xcc41458091002e 0x294c35b4095810a 0x78444d8327063e 0x19ec2e8810b0596))) (q (q (w 0x345c1d883b909e2 0x170c0e68273146a 0x6a44758483012a 0xe6414586710c4e) (w 0x10fc01e83470196 0x24400b88350806 0x25fc04283310602 0x4a200bc8fb002e)) (q (w 0x18c2042c23d0342 0x14da048c57108c6 0x30f44b7409593e2 0x6f401941a9815a) (w 0x73606786ce8067 0x33a413481db13e1 0xa2e0a988931862 0x100c41a8911087d))))))) (q (q (q (q (q (q (w 0x72c0d38aa68603 0x119600b87c08663 0x148a3b0c48b1331 0x1efa130c26118c6) (w 0x984062486597ea 0x1dc40064261813a 0x8ac13182611127 0x344c3dd4261813a)) (q (w 0x1f0c04888eb8806 0x9840a5861911e2 0x106c23281a9187a 0x119461e809d1126) (w 0x24404e8a468123 0x26ea048c41b187a 0x61a0d4c24f11e2 0x159c289863106e2))) (q (q (w 0x65c0d681bb0c32 0x7540d482490522 0x8ac17d861912ee 0x2462328091097e) (w 0x25a44ad82e716b9 0x98630c822b17ae 0x27415a87710189 0x119420d87b504c2)) (q (w 0x36bc096897084c3 0x119413087b5056a 0x215a048c22b0122 0x124c4f842618d1e) (w 0x1464433863103b6 0x99c30682690ab6 0x24604887b2856b 0xde2249c61518e5)))) (q (q (q (w 0x4bc4bc485786be 0x9dc13787e49127 0x14da048c0170122 0x13441c748fb8b5a) (w 0x16ce2d985e89223 0x65a4b4c4811081 0x25e40cb497f8b1e 0x73c478822d144a)) (q (w 0x3422116c183030e 0x165c29b4a138d92 0x8b6099822c944b 0x15da523c1bf032d) (w 0x1e6400645778aea 0x2b7e087879a954f 0x227a57fc48b1a95 0x13c025489f8c26))) (q (q (w 0x174c1da85cc8097 0x2d7600a84229607 0x2f5e6e083991145 0x144a315c6990c55) (w 0xe3a5f8c583066e 0x25ca626c4990942 0x254c5b04973859e 0x79c65b4c578552)) (q (w 0xdfc1e2835e98c7 0x54c15a43c586f6 0xad43018c30856b 0x41c62d868c856b) (w 0x4d419f8512997b 0x4d419f80330ad2 0x33a600e8a748067 0x18542b384631931))))) (q (q (q (q (w 0x35b62918d0c9a97 0x14aa6cbcd4b08c9 0x365c3dd4dc1806e 0x365e3e180911a5a) (w 0x11943dd86b30f69 0x15446114d979b2e 0xce03580329847 0x371624784871109)) (q (w 0x15f2463c567118d 0x26043e14d619ac2 0x325a6cbc0911b2e 0x13b218ac87d062a) (w 0x4344db4dcb9b96 0x3796179826a9bc3 0x17b26f5c153012e 0x118c43f4df987e6))) (q (q (w 0x386e1958d5090ff 0x124a715c10b01d1 0x6126cbc4651b2e 0x38ce0a9886706d6) (w 0x276a65dc34b1975 0x38fe25c8e3b8c7a 0x1b9e07a86e70de9 0x8f411f82a70251)) (q (w 0x1c5467a8d789c87 0x10826bcc2a705fe 0x361a0bec42302fa 0xf540834e458d9e) (w 0x17602e898a9c97 0x183411888fb032d 0x29d247dc52304d6 0x384433245098a12)))) (q (q (q (w 0x394e30d858d066e 0x2a52379c2730de5 0xc8272ac2850342 0x9cc10c858905ce) (w 0x29a432087729caf 0x12ec5eb477384e6 0x207411b8e490972 0x193c23286a50d1e)) (q (w 0x100c21080911b2e 0x1a9404882371c92 0x99a5ebc4651b2e 0x25e4306850713ee) (w 0x35b440a812f0b32 0x159c41a80cb056a 0x2074351881704ee 0x11946cb86a50d1e))) (q (q (w 0x14846f942b597ae 0x33406784030846 0x2e4290c11101d2 0x1ed2048c091056a) (w 0x11940488d970d4e 0x11943098c728123 0x274a048c0911b2e 0x8f215ac0cf0696)) (q (w 0x32c51a4465911e 0x2f3416f488f8882 0x1a1c1e98a7885bf 0x43c42649f78c82) (w 0x25d60878974909b 0x1a9c30982750785 0x5ac38286508787 0x15644e34a359bb6)))))) (q (q (q (q (q (w 0x2ec62318bb0938f 0x283c19382b70421 0x18ba507c2e3022e 0x18be353861304ea) (w 0xe3a5e6c1d904d1 0xf0c3da4bd788e6 0x32ce2c68cb29adb 0x75429188f11299)) (q (w 0x25b4074494d92ee 0x365e08d84fe92ef 0x23ea724c5ab0a75 0x1b41014e5982ae) (w 0x2fcc2c4889c9cb7 0x397e2d585ea9cbb 0xc8c1948c0505cd 0x143c70a8514980b))) (q (q (w 0x4ec28a4e158c36 0x8041904e61867e 0xcdc607838e9cc7 0x303e2878643141a) (w 0x22b652985ad1159 0x2faa732cb1f1419 0x151c3df4beb8c36 0x21f40c24e678f62)) (q (w 0x2c7c3028c0e9cd3 0x2c7e2c0861b143a 0x151c4144c0f8a7e 0x27dc5eb4e6b8fb2) (w 0x21d41d382df14f2 0x303c30d8e6b10a6 0x14fc50688ac94f3 0x2dba5ebc2b7115b)))) (q (q (q (w 0xb7e16f8a530b6e 0x29e653c8bd71cd6 0x22225b7c5b70a6d 0x287415b8a53141a) (w 0x14fc2a3881f0b02 0x151c3e348898c82 0x53c0bf4bd78fc6 0x3234099889310fa)) (q (w 0x2c7c40f4e6d8a16 0x1f42737c53f0a8e 0x207a444c8231112 0x2ff23e8c7d10a8e) (w 0x16f2738c33f026a 0x2b44bd4e7383a6 0x39de3028e149ceb 0x27d273ccb1f0fa5))) (q (q (w 0x9747254e7b83a6 0x14e273ec5390a6a 0xd4c29d4095812a 0x35b66b687c09cff) (w 0x2c7a740c58d10e9 0x17bc4ed4b1f8ac2 0x29a4544889a9d07 0x3a1e1138df29d0b)) (q (w 0xcb42418da90ce9 0x37cc21085f311b6 0xcb620188a31afa 0x14d26d4cb1f102d) (w 0xe3c1a984d11c96 0xb8c29284a10932 0x14fc737850b0236 0x29e41968da90a8a))))) (q (q (q (q (w 0x32c06780cd1cde 0x151c0ae80b9106a 0x1f8a292c0170a8a 0x2b3a725c547163e) (w 0x5c2928e4b015a 0x18241368af89d13 0x20d424080cb111a 0x149472584030842)) (q (w 0x303c7354e8b802e 0x20d40658a3d1d16 0x5742928e4b1d12 0xd4c73e4525802e) (w 0x22542508499071e 0xb8c60283251cf6 0x36a430d850b0236 0x14fc7378a79096a))) (q (q (w 0x5c2a2854702ba 0x1ef2292c525095a 0x22b615b87bf115a 0x1492444ca791111) (w 0x5c2a38545115a 0x14fc72b8e788a4b 0x120433587bf002e 0x22b618084030842)) (q (w 0x29e63e986f3102d 0x14944568525163e 0x33400786c2915b 0x20d470a8399019e) (w 0x142c451832b0842 0x100c3e387d10172 0x398a361c0170a7e 0x1f84139809705c2)))) (q (q (q (w 0x28bc4514c058172 0x122471580cf019a 0x9cc534810b09de 0x170c00b8541180a) (w 0x2f1c5344a2f8ce2 0x1b0c5178c0f84e6 0x28be00b85410b86 0x398463a82e71715)) (q (w 0x142c1368acf0456 0x2e2e30f853f0fa2 0x170c5178e2b897e 0x149445680170a82) (w 0x1f4c3b98828915b 0x2a241454a2f963e 0x9cc5348823180a 0x15042e188890ee6))) (q (q (w 0x208a444c017145e 0x301613c853f1cda 0x170c4448b8b0ee6 0x22b400b8a2f0a82) (w 0xfe445a48898a4a 0x86408d832505ce 0x5c29f8e791b52 0x29e444484b50a4a)) (q (w 0x22b644484b50a4a 0xc9473d8a9d1129 0x1f3c30d811b05c6 0x25bc607853f0fa2) (w 0x222425a85250806 0x22b400b85410b86 0x22b42e185411c56 0xefc3ec48ad802e)))))))))) (q (q (q (q (q (w 0x222425685250c9e 0xc821dfcd6d115a 0x25a444c21904e6 0x9cc41183210402) (w 0x20a2444c8890ee6 0x208a517c773163e 0x22243b982e1012e 0x5c51785c30a82)) (q (w 0xefe1df8d6d115a 0x222641485411809 0x1ec413982e71d09 0xaf44b782bf14a6) (w 0xefe6b683bf0a4a 0x20d46ce80cd0659 0x2f5c40b8cc3096a 0x5c0ae85470a8a))) (q (q (w 0x150425a86c28a4b 0x149400b87d30f9e 0x3411982628a4b 0x312c0a982e106b6) (w 0x9cc3f08e71012e 0x330c361c5410c36 0xcb472648ad8172 0x35f42f986750a3a)) (q (w 0x10fc06780cd068e 0xcb600b8403106a 0x1504065828b1029 0x12e440b830504e6) (w 0x10841cc832d096a 0xc1600b84031146 0x22b418286c30fc5 0x1aac6b68525002e)))) (q (q (q (w 0xc161df86950d5a 0x205c25a83010e49 0x2e2a196c0170a8e 0xcb425f87d30a82) (w 0x1aac6b68017060a 0x1bea196c3bf0d5a 0x2e4139828b0196 0x150444488230fd2)) (q (w 0x5c3278ae51cd6 0xefc34a86ab1ada 0xc1415e832c877f 0xd4c7244305877e) (w 0x51e2c48146865b 0x53e0cb814f16dd 0xe3c1dfc33711fd 0x1b0e1f58e5e8a4b))) (q (q (w 0x65a182c3050f69 0x1914586866b0b12 0x1792392c6690c0a 0x2ee2444c589035a) (w 0x73c2f248ad8b56 0x6ac2f648ff83b2 0xdbe622851106de 0x245a064c9690191)) (q (w 0x3221b7c55f06de 0x65a064c7c112de 0x25a63028645161a 0x2de2517c481171d) (w 0x16f44c84a798a96 0x2b962568ab0953b 0x2dbe1f484d109f5 0x3ba5bcc5230eed))))) (q (q (q (q (w 0x39025c5c061021a 0x32fc5584b8f8d9e 0x30163208cb317af 0x330e30984031052) (w 0x65c1d781bf1109 0x190c322858f071e 0xa9c15086690cd6 0xc141868d6d853e)) (q (w 0x122430985651ca6 0x44467a89190902 0x19144bf4da9860a 0x3904334866b037e) (w 0x12243a5830d053e 0x33d40fa88410902 0x184c25983050222 0x330c18281f51b52))) (q (q (w 0x30145d8881c92ff 0x3244bf86130806 0xe3a4bfc96f1312 0x2f644fb8c0589b2) (w 0x184c2408cd7113a 0x24625ecc68f0c82 0x2e46598bd915ca 0x19043478bb10f9e)) (q (w 0x184c201897f0fb2 0x150c51b497f860a 0x394c6b6850897b3 0x120424480cf019a) (w 0x44448c80e919ea 0x159418284b50806 0x2b247224cb38c26 0x19a2661c1f50616)))) (q (q (w 0x1204195800f1cee 0x100c21084231be6 0x33c41a4d6d853e 0x15943098d6c9b53) (w 0x33441a4d6d9b52 0x100c2844d6d9ada 0x37cc113823c9be7 0x5f26b6cda91ada)) (q (w 0x100c6b684bb0972 0x2e44bf8cb30c9e 0x3341538cc282fb 0x4446d480e9061a) (w 0x659c1f5096a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,3099287203109908037636),(11,66527433515093),(16,62871669684270893737582734),(19,1044953874766020741),(20,66800826099900788803485832),(25,1135039058835308677),(36,1035923583082487951),(37,999908529421893767),(46,29139205758981),(60,539804728798110070748749037703),(63,7305698876042572267655),(65,113260906021007),(66,88253540411941717050294276),(72,92915712581717),(74,76775645027646455489609894),(75,1144046262251012265),(94,1004420927289540672),(99,14228553877),(100,76473450232009123261243477),(106,14429642884),(121,123315119582654135588864081),(123,9224227824150620029075),(127,7674638251220450508936),(161,468430988847120391),(163,77380661434357071431966889),(166,9445872506202152607909),(167,77077581330138582339649705),(182,1062957276078612647),(185,70124929224335269256724533),(190,5192923331456979886497510785196085),(199,220455974060076),(212,604172774658092074357392523412),(218,98967322140813),(222,138554573168781),(228,69827377356839),(230,1824005679384510468),(234,101167217893526),(239,8892371071810695118993),(247,35738154803217),(255,33852284393686771224117264),(257,7674633757517434462344),(264,106115355779217),(266,77380144848956864553394321),(276,1842004136921817106),(278,9335097437577800917128),(293,846777897163456660),(298,104465954152598),(304,9408979025203170083004),(317,1153058408301600949),(325,9372026980360963563670),(327,7084364967106554347584),(330,119859586490514),(332,1099002567986733211),(333,563017031214342189),(343,342311506039349254),(346,495453140528324615),(354,138551351550132),(356,9408961004756541432034),(362,174830805057599),(363,1098984424568430756),(367,1148557008704118973),(371,12953575596),(375,9187550532977523703905),(376,1153061707238981804),(384,4685909895568966721557),(386,139094060081216),(391,1148557006153908384),(394,9482495749781741445286),(397,54429382639636),(406,1085495069048955046),(408,33551713172779043142451252),(410,1139529467276443853),(428,118761685926023),(434,129755728085129),(438,752161617890566214),(439,5192913426427759138017075191513256),(448,178126185865220),(451,224306412503116),(458,4612235519711716900941),(468,1035950524204638342),(469,1121517267924459668),(477,38387453479846891496267846),(479,1139544861714432205),(480,77380144655278989490192553),(481,16980582593),(482,70126184012817578937352326),(496,563003284902903825),(506,972890232742617221),(535,990910679573102740),(536,9003002018649834406021),(539,1148557009912430812),(562,633901773896676292338353848340),(567,52232909922324),(585,17181909161),(595,138553499295956),(597,76473782548133020070199364),(607,12617949353),(608,4649007398023202455628),(644,25692699203084074371661830),(649,129757942939812),(652,1071984270166614182),(656,436896998315532308),(657,1564844),(658,9335151507164628730062),(663,122058341245070),(664,141304358969440),(670,589329282504707858800415850583),(681,1148554810352263394),(699,37783101318059662709833774),(701,490925348289396781),(729,77380144848943670346776751),(743,34156139369251540314693640),(768,76473265944736015861588117),(789,9408961008055076266200),(791,139104932864193),(793,140204578291884),(808,1783487578738401321),(821,1153060608667254972),(823,46733271195701),(865,9445818460808339382448),(866,213856219611140),(867,216055242866692),(868,218254266122244),(869,53330676187144),(870,213858904293420),(871,222652312633348),(872,3318039),(873,224851335888900),(874,7748447747163028619411),(875,1475820599486753849348),(876,3252489),(877,3318025),(878,16980304085),(879,3252503),(880,387322213545590788),(881,139104663568468),(882,3350807),(883,161084493742107),(885,3318043),(886,3350811),(888,3318049),(889,139103321989289),(891,3219749),(892,3252517),(893,47834460241940),(895,3350821),(896,3186983),(898,3252519),(900,3350823),(901,216057927548972),(902,14905541237437054328885),(903,217707194990636),(904,1801471740275482642),(905,222105241501740),(906,224854020571180),(909,14905541237436853002284),(910,7423676388582859890083266424193084),(911,213861052039244),(912,216060075294796),(913,220458121805900),(914,633901773675301929082962018492),(915,88255421988844984502124548),(917,3350845),(921,3350847),(922,12953395335),(923,15090008677071349866535),(924,3219781),(925,3252549),(926,1639378441399410732),(927,3318085),(930,3252551),(931,3318087),(933,222657145061452),(934,26643054691),(935,217709342736460),(936,27381252195),(937,26374619235),(938,27112816739),(939,3542180230654153293840),(941,3285329),(942,3318097),(944,4686035998007800537120),(946,1139516820946157680),(947,3318109),(949,6789212564924643917876),(951,3318111),(952,136901815607429),(953,9445881522745444368553),(954,9445872498503691780160),(955,1040435979876663446),(956,1139534415078260870),(957,138542827675701),(958,18135842856281024290144260),(962,18135842856281025699545094),(968,132506252386440),(970,1085491219751043205),(971,77380587633871627382128813),(972,828761848581095571),(1000,8855473075661977755750),(1011,810717210481524788),(1048,463924093772251215),(1049,69827377741886),(1050,51682885672982),(1051,68725181653069),(1052,69825297276990),(1053,572024230469492798),(1054,51682885394454),(1055,9445881522748330311893),(1056,50583374045204),(1057,123709488226454),(1058,972894631594729605),(1059,1067469668241768532),(1060,1157562001754161216),(1061,1040432681140428950),(1062,53329065590801),(1063,508960090515308561),(1064,114905475416096),(1065,9408979022452780179644),(1066,192970331111500),(1067,574473699359187614263772512390),(1068,1139511872942579860),(1069,139104932995288),(1070,9408979025203170181336),(1071,4464621033075656753200),(1072,140200081932438),(1073,140200082030742),(1074,1080933737946734654),(1075,1044962122311188649),(1076,1044962122311327910),(1077,7084378484502506225728),(1078,127008023158934),(1079,1139547610023657656),(1080,572017632124526614),(1081,118210855846020),(1082,9445881522748867313852),(1083,9445872508950931865769),(1084,122060287959175),(1085,9408979022453115945148),(1086,106115355779241),(1087,9445854494552758124704),(1088,42041906573270440252408935167459459104),(1089,1153060609002799292),(1090,3320765255823988736044),(1091,1148550412171165868),(1092,77380587593335931865112749),(1093,101167016362047),(1094,9445872513898734166197),(1095,455600322021225297289937608786),(1096,1148519071996018838),(1097,1139538264241578153),(1098,77380587606836832189685934),(1099,105015844151461),(1100,12013584516),(1101,855785096015585430),(1102,17114325164),(1103,1148557009912398008),(1104,972895730301034646),(1105,47834460618772),(1106,69825498669118),(1107,116010826121366),(1108,1139534415481462938),(1109,77380587521269540660576461),(1110,1085495069049110735),(1111,46733808001044),(1112,1144045712428294318),(1113,1040432680334966916),(1114,77380587593332631719485609),(1115,8892199939422498898056),(1116,136904768659640),(1117,118761551708308),(1118,9445602263833815408807),(1119,70125667413847194112098324),(1120,1135045109840847052),(1121,69827377725500),(1122,8892402627796425637969),(1123,136903694680233),(1124,9482747966750613733440),(1125,572025878327337013),(1126,127558517170340),(1127,117112150016204),(1128,9003029041896664555698),(1129,103913848479780),(1130,563000534983155732),(1131,136904768684213),(1132,45633759518740),(1133,572010484829143110),(1134,8191187626477661372558),(1135,83023128215684),(1136,201766424133708),(1137,33854018585810625662386222),(1138,2576143351784017104486727181410367),(1139,1153061709319880926),(1140,3320765255821304053764),(1141,1008875041846894612),(1142,288265014660677676),(1143,76171329727821077353693380),(1144,139100905971886),(1145,1067421839351357493),(1146,76171182117836391251017861),(1147,10134536324),(1148,136901345706132),(1149,8892375605646690926742),(1150,1153058410180968641),(1151,9445818463007429484711),(1152,9002880403865561612461),(1153,81919790981188),(1154,1098979476296089748),(1155,1126034062429536443),(1156,106115221569686),(1157,8560262142083107790981),(1158,7342659923133277651031),(1159,405366852517666820),(1160,123710025187532),(1161,69827377856604),(1162,508942496047636512),(1163,1121526065158439108),(1164,53332622934081),(1165,140754200363224),(1166,414377898519330836),(1167,563000536660975669),(1168,5192893617573409720037767491485870),(1169,9445818464106941382829),(1170,140754200363192),(1171,1153059510028140760),(1172,1153058409375523029),(1173,53330676531260),(1174,563003284097843253),(1175,1153058410180968661),(1176,4612194960922965778464),(1177,4612194978515957227561),(1178,563017031214440493),(1179,16711622708),(1180,140754200363060),(1181,9003029041897000100018),(1182,314473646348514927369418973228),(1183,10133700628),(1184,563017029805252677),(1185,4132561614353581309996),(1186,959366238378991749),(1187,1098981675520925860),(1188,604184562976222497390690885782),(1189,131404458352762),(1190,9335174031757016473750),(1191,53332488618001),(1192,50583239565348),(1193,67623992074260),(1194,563003285440167968),(1195,563009333223923732),(1196,10804690952),(1197,106115557138606),(1198,68725651431484),(1199,563000536661000252),(1200,1157562001888608368),(1201,382843355278901268),(1202,46732801212424),(1203,104465954054279),(1204,9335183037310225408172),(1205,46732801359908),(1206,12885696545),(1207,12080291861),(1208,136901815607460),(1209,572024227247915055),(1210,53329065574417),(1211,105559626006548),(1212,1139538264241578148),(1213,108307600261140),(1214,69825297104947),(1215,5132066178271297292822163195863093),(1216,563003285574426677),(1217,122606351818844),(1218,563003286044188704),(1219,1148555359906652350),(1220,141304224751742),(1221,29139205685253),(1222,1126004373065261210),(1223,47834460635158),(1224,1153061709319880894),(1225,1044959372659425413),(1226,73752592545788292178264270),(1227,53330676514864),(1228,572010485164728352),(1229,140204511707358),(1230,140204511707231),(1231,103915861745684),(1232,572010484829044787),(1233,77380144799411771899838671),(1234,1098999269854716114),(1235,8191210135129613820046),(1236,9371909852130196578344),(1237,1126034062429560979),(1238,140203706269883),(1239,1040437078246555688),(1240,999887088206897294),(1241,123709958054101),(1242,292766963879641105),(1243,508942496047562769),(1244,508960090381090833),(1245,623995531359238163929329189012),(1246,828761849185075333),(1247,138551351550127),(1248,1013430876867526816),(1249,140754200363189),(1250,90713736257556),(1251,1153058410180960481),(1252,1067415241476603952),(1253,47834460618805),(1254,9445818464106941358256),(1255,16711950520),(1256,495453140528291910),(1257,4058752127208035762198),(1258,1153027619828441233),(1259,77380144857964063808102545),(1260,7674638264415596716168),(1261,572024230469492830),(1262,1153058408905744568),(1263,127558852591782),(1264,136904701427878),(1265,1040455223679320279),(1266,118761685827731),(1267,1148555359034204353),(1268,1153058410180960440),(1269,1432205708694642746),(1270,124258102878310),(1271,109413756452999),(1272,1144046262788087982),(1273,38387490413869084560539692),(1274,130857454854319),(1275,1153061709319626942),(1276,121508518387858),(1277,9408924951217289207968),(1278,9445746396616225038496),(1279,69827377872990),(1280,1153061709319880876),(1281,9445746394417134698656),(1282,69822476674246443893792855),(1283,101167016493079),(1284,972894630654935133),(1285,136904701575352),(1286,132504104681649),(1287,1153060605781278865),(1288,855785087692963860),(1289,29319956398883712532529156),(1290,1040435979876712623),(1291,1148524020201046182),(1292,1044962122310475847),(1293,77380587633869977779019957),(1294,1153060609606951100),(1295,8855473099851636269140),(1296,1044962122310688903),(1297,572025879736934494),(1298,1044962122310926447),(1299,882806694182461588),(1300,9408852906269715513494),(1301,1153054008711487648),(1302,1040432680938946695),(1303,121501739794485),(1304,131403989008559),(1305,9445881522744840306863),(1306,279805884713202944843284807686),(1307,4685981960860727042096),(1308,1080943079768596521),(1309,42041784819391696973237511897744130128),(1310,140200686035094),(1311,9445881522745175900341),(1312,1148550411634352305),(1313,9445746381770670342316),(1314,140204444623032),(1315,12483657775),(1316,14228299911),(1317,136901949825159),(1318,1139534415213011092),(1319,1099010815800656077),(1320,1148555909729329329),(1321,139101174472878),(1322,140203907670185),(1323,130857454854342),(1324,106115019997308),(1325,8855301925678172479529),(1326,69827377872958),(1327,972891881875767367),(1328,1153061708514443436),(1329,9445872506202152796324),(1330,1153027620096901265),(1331,508963935249268753),(1332,9445872482560236658848),(1333,1139534413736378513),(1334,9445872513898734125235),(1335,103908211294240),(1336,9002857885867424759941),(1337,3136320334185749331972),(1338,382843355748802580),(1339,31131979875570177766735876),(1340,1099010816069132452),(1341,1076422440597127216),(1342,752191854459879465),(1343,1837530776884428881),(1344,1130522268155822230),(1345,4575283472122610548780),(1346,118210453504178),(1347,14429986997),(1348,10805764116),(1349,53332421550148),(1350,572010485097603104),(1351,5963285945831621582885781317689350),(1352,1148557009375387838),(1353,9445872510600199241915),(1354,4575080794195117850668),(1355,4575067281746565644332),(1356,140204712845505),(1357,140204712902849),(1358,633902378470248625023504335022),(1359,88253540411943916274876420),(1360,88859885128367218314510359),(1361,508960090381459488),(1362,69827176046639),(1363,6789217063576334811268),(1364,5111781310923520682971924176175264),(1365,1139531666433941652),(1366,68725651243067),(1367,9999482888),(1368,140754603188446),(1369,140204713058526),(1370,4132476041012858945552),(1371,127008492937429),(1372,1098984424568430740),(1373,122060220833942),(1374,1148557009375576286),(1375,1148557009375445182),(1376,1148550411030372533),(1377,68725651152941),(1378,68725651284027),(1379,468430992672219143),(1380,46731995906053),(1381,3837386691975785865248),(1382,1148550412037005503),(1383,139101174407316),(1384,140754603188439),(1385,1135029716073300092),(1386,77380661380308928101482672),(1387,139101174407332),(1388,1513271053555212304),(1389,307037240588845604124800106500),(1390,9335137996363531780241),(1391,9664471073),(1392,69825297129531),(1393,1157565308946219072),(1394,140754603188319),(1395,9445881516150925017278),(1396,1071984270166999255),(1397,140203907670231),(1398,9445872513900345000045),(1399,572024229395554336),(1400,572025876515348512),(1401,108312969494662),(1402,5172638446277990141194655717916862),(1403,117110136283270),(1404,9261094285200233324638),(1405,118210252128422),(1406,69826370846779),(1407,563003285574426692),(1408,15053047628335000698926),(1409,508966138500735024),(1410,68725584339004),(1411,140203907670182),(1412,1819489987478298665),(1413,571992890025566240),(1414,1085495069049110703),(1415,567488191557648428),(1416,1148548762098712766),(1417,1153061709118423212),(1418,50583642480708),(1419,1148550411030372524),(1420,131400163344478),(1421,1085498917339742412),(1422,138553499295951),(1423,1153060609002578108),(1424,9445881522748867199196),(1425,1824027674583752780),(1426,1783495277937418316),(1427,1121518367436087446),(1428,140202162454706),(1429,119861197504711),(1430,959366236432547972),(1431,118211795656837),(1432,8560262142083711697029),(1433,1044953874564259973),(1434,562985690770808864),(1435,8560262141533486194824),(1436,73752444949314404689027219),(1437,1148519071593341078),(1438,77380661420845722727334094),(1439,77380661434356521609445582),(1440,8523395679932774531204),(1441,140202162454709),(1442,9445881522748665798861),(1443,9445881521099398430892),(1444,127005942497455),(1445,1148554810352271576),(1446,1144046262788169905),(1447,1468220762757849127),(1448,200665972908036),(1449,4132561606656395673604),(1450,277331515423093440838376136765),(1451,8560081976655523119113),(1452,468430992672694351),(1453,7674638256168252850309),(1454,382851049645481989),(1455,5172564151737207253092909745405990),(1456,563017030878896181),(1457,104465954029591),(1458,9445746397715736682656),(1459,127008090284179),(1460,9335065929974743072916),(1461,9445818460806795862192),(1462,9445872513900344737965),(1463,1153045214430691535),(1464,1139547609419489464),(1465,572019281996005438),(1466,120960574963860),(1467,2576145822525718206518734099038252),(1468,127005942448278),(1469,136905037242564),(1470,10134634628),(1471,1237124),(1472,959367887847833733),(1473,123709823819924),(1474,136903963353236),(1475,136904701427847),(1476,8486358059002610696360),(1477,35736879530001),(1478,136904700715105),(1479,19647295310230786880356356),(1480,4685981953163004616783),(1481,16711852216),(1482,14765711573),(1483,1121530463204860088),(1484,16711868600),(1485,9445881505702410076332),(1486,7121298999747664085137),(1487,9408965514402811355326),(1488,123709823819986),(1489,9445818463007429894320),(1490,563000535318634528),(1491,9445818456959444770976),(1492,1126034062765080754),(1493,1126036811544150194),(1494,9187469459386929922181),(1495,53330676203540),(1496,140754200461537),(1497,9445881516150320775343),(1498,9445818456959444811991),(1499,8892371098751481725124),(1500,1071984270166999247),(1501,1148545463832297679),(1502,9445881521099398504670),(1503,130857454854359),(1504,1153060609606951132),(1505,9445881516150522241214),(1506,8560239617486827618436),(1507,12953329760),(1508,8560329700476840345736),(1509,1153061708514320574),(1510,1076464776895651990),(1511,1787953244006555652),(1512,129757943079076),(1513,15101255815),(1514,1148554810553671896),(1515,140754603188428),(1516,4685981960860659482665),(1517,436884902143926289),(1518,1076417492459208774),(1519,9445854496203099398360),(1520,140754200355032),(1521,8302007727800557535380),(1522,999917878962176135),(1523,1121518367436087431),(1524,9187577559523157352663),(1525,1139543212446990500),(1526,12080816263),(1527,139102651064525),(1528,132506722082980),(1529,1148557009375518910),(1530,572025879736934462),(1531,77380144848956864553558185),(1532,77380144857966262831538351),(1533,118761551200403),(1534,1099005315826131108),(1535,8302025743848535875744),(1536,1044953875101647046),(1537,9445872510601273245907),(1538,140202699505868),(1539,4169459613797343305769),(1540,562985691106394148),(1541,121502545084448),(1542,9445881516150992003248),(1543,1153060605781155936),(1544,1153054011731837136),(1545,103908211408928),(1546,1099008067021627605),(1547,132505581297871),(1548,77380144848956864486310063),(1549,120411020517526),(1550,999919528296767638),(1551,1099008067021463748),(1552,8892375602351109079176),(1553,1040432680335081608),(1554,140199679279254),(1555,104464745938995),(1556,7010510428019333283922),(1557,140204713058524),(1558,9335065929974743187652),(1559,1148557009039925461),(1560,1040432680939102358),(1561,124806919143574),(1562,9335178535360133562461),(1563,101167217803412),(1564,3763397025106856566790),(1565,1098981675319500948),(1566,12148088980),(1567,1144046262788145329),(1568,72241878047170970334658756),(1569,1837528577726980174),(1570,73753182904654541010337960),(1571,92918531563652),(1572,88859885128367218314510342),(1573,15503769769),(1574,139103322218702),(1575,563003285440069692),(1576,1148557008301613246),(1577,15101280465),(1578,77380587633871626241040558),(1579,563009331411722260),(1580,563000534513369133),(1581,131957436235919),(1582,1468229559052197894),(1583,572010484829167638),(1584,72846562344937562689806512),(1585,4685981960860726730799),(1586,129757941899301),(1587,4686036006804967399511),(1588,121504558719036),(1589,139101174407337),(1590,53332622835729),(1591,70124745022643199228035236),(1592,122060220809414),(1593,140754200461481),(1594,1139538264241643693),(1595,14430150804),(1596,127557644738724),(1597,1837521980522930254),(1598,626473226744648405331644784657),(1599,1153061705090981983),(1600,77077802650529023699435670),(1601,1004372544080191591),(1602,9408961008055076266168),(1603,572025879535558743),(1604,563003285574426644),(1605,110016861820450414577287212),(1606,106115422920873),(1607,8560118009301033877637),(1608,72241878047170970334699728),(1609,8744801644812892143752),(1610,4612122914324513988628),(1611,104466155503782),(1612,1121530463204868265),(1613,1139548160853287132),(1614,508960089911697440),(1615,1148557009979580604),(1616,9408979020801700774077),(1617,9445746396616225054880),(1618,12839492372788973043793),(1619,572010485164728385),(1620,9445818456959310536864),(1621,4685909891720273322016),(1622,139103322153170),(1623,1153058410180968617),(1624,77380587593332631719485585),(1625,2576145823432301881748717075505172),(1626,139104932995241),(1627,4685981960860726591535),(1628,51682885648403),(1629,31133160660864922755940356),(1630,631424986754742959875395158166),(1631,17114587340),(1632,999919528229519510),(1634,9445818464106471358633),(1635,563017029335531597),(1636,722988416932649641539545645060),(1637,106114214838422),(1638,508963937866604583),(1639,69826371084375),(1640,3763487110841554223108),(1641,38386900045993434027507756),(1642,140204712927454),(1643,9445872513900345000109),(1644,1022438075987951764),(1645,53332622811168),(1646,136905573990569),(1647,9482747966750479745108),(1648,191870819483724),(1649,37480131907821365780660300),(1650,15973802199),(1651,8781695141205238923414),(1652,3136216737647807332357),(1653,15973802153),(1654,5152328797761643523430703074508974),(1655,8892402627796626940069),(1656,18135842874295424141901830),(1657,2140029502325107515398),(1658,436899197473169440),(1659,572017632325853246),(1660,139104127500494),(1661,495453140528029734),(1662,122060287959187),(1663,8560118009301034123397),(1664,14227513365),(1665,3542193746401240399948),(1666,105565801316527),(1667,17114603644),(1668,1783478785128718412),(1669,13503521126143398363185),(1670,1121500772364001430),(1671,1148555359906676908),(1672,8117540287063663362181),(1673,563003285440184340),(1674,572025878663061566),(1675,3763541157889266212870),(1676,459421593857802316),(1677,1099010816069091524),(1678,4169459613798484017169),(1679,468400752277372945),(1680,549493036447842323),(1681,121501739794500),(1682,562985691710398512),(1683,33551012259561783922475052),(1684,1842007985816510510),(1685,134702926594214),(1686,563003285440045109),(1687,38386973868998523199995908),(1688,53330676531248),(1689,122060287959238),(1690,3837161484502867968005),(1691,77077913403062607148753104),(1692,16980598910),(1693,161082346160172),(1694,68726725238869),(1695,140754603163873),(1696,1116998273120755880),(1697,101166210342935),(1698,279808000370424894123485380652),(1699,69827377856572),(1700,116004651442196),(1701,16711950505),(1702,2576175538225075449395465706487852),(1703,572010485164728400),(1704,46733808074805),(1705,508942496182009897),(1706,810742502202318997),(1707,563003285440184373),(1708,68723436593188),(1709,572024229798330447),(1710,572024229798355023),(1711,68725584339012),(1712,4132561606655657492524),(1713,69826370871355),(1714,101553310987325458780332041),(1715,8302034753247350358161),(1716,3837206520499544596488),(1717,468400752277356551),(1719,15053106176229332729888),(1720,224855966539780),(1721,68726724976693),(1722,1639378441399312428),(1723,104465752727702),(1724,153823748644475007592568984539406925209646),(1725,108307734503444),(1726,25692699171557227712626694),(1727,12148088853),(1728,12416524352),(1729,105007723020320),(1730,1010196855158192875277879296077),(1731,1819524072808636460),(1732,563017029469773901),(1733,2213848004916915896326),(1734,554003234286264358),(1735,4685981958661636603942),(1736,2140029502325107499012),(1737,468430992672546863),(1738,563017030140862524),(1739,9445746397716005191873),(1740,8892402629995650220201),(1741,14647097629632178044934),(1742,47831507435527),(1743,3837242549296160636935),(1744,68726725025851),(1745,468412297619251205),(1746,508963938873499696),(1747,17114833121),(1749,1148557008301703358),(1750,1044962122311188615),(1751,869295895099048086),(1752,15089900570890291265540),(1753,4612194982365254754352),(1754,468400752277233669),(1755,14905261974123822055442),(1756,97867676172414),(1757,441403896880578610),(1758,572025878461669447),(1759,572025877991931983),(1760,3837386691973973352455),(1761,869295895300350088),(1762,37782363340203724858834988),(1763,1567320846489067599),(1764,3837206520499544596516),(1765,807167736801559851526183862278),(1766,140204713058535),(1767,118478567704390695104086022),(1768,292763115857453076),(1769,139100905971776),(1770,82471828324404),(1771,1139516267297505344),(1772,1819488887564034066),(1773,88859885123832280323784710),(1774,12080816213),(1775,1837538475210555468),(1776,62126769537041),(1777,4021858607171692167176),(1778,97868280283286),(1779,1085491219751551172),(1780,69825297096763),(1781,9372026980360560910486),(1782,626471413061253009550160543838),(1783,140203907670214),(1784,139104395755684),(1786,117270416693082401068769324),(1787,68726725247027),(1788,9445818463007429730480),(1789,77380587593326033843429396),(1790,103914922221588),(1791,1148557009375445188),(1792,1157564208629153856),(1793,572024230469156911),(1794,1157564200911634496),(1795,9445881521099398504638),(1796,4058752127206894723113),(1797,1153061709118423233),(1798,2662693),(1799,161083554308100),(1800,1130537662728175812),(1801,1099010816069132484),(1802,76473118397796776538341508),(1803,4169450606598088564777),(1804,1085491218207908000),(1805,108307600080949),(1806,222852783929048801469377454126),(1807,123709689569484),(1808,10805051408),(1809,1157565304919687264),(1810,109407246106646),(1811,563000534983155748),(1812,9371756706652786171986),(1814,1099010815397568681),(1815,8892159402627806052516),(1816,132504305901737),(1817,70126220951343371092623529),(1818,9664208929),(1819,563009333223759925),(1820,1139543210030604452),(1821,572019281996005467),(1822,67623992074276),(1823,572019281995980887),(1824,1819489987679658030),(1825,88253983147315782721110020),(1827,37783101322570959925256240),(1831,132503634845865),(1832,123153691680853),(1834,4575080795294830805029),(1836,8892375605646892302486),(1837,936844941103202449),(1838,1148557009375568103),(1840,1099005867595309189),(1842,9445872508949119860913),(1843,131952670613609),(1844,70124818818631641123307656),(1845,9372026945722454581353),(1848,134155922120837),(1849,1080995317645164721),(1850,108311895253074),(1853,127558852419759),(1855,1071984270166843558),(1856,9445881522748867059900),(1857,572019281996046430),(1859,25692699171557777468342276)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2613987,get4 s2613987 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2613987 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa8425a82cf1af1 0x32cc3df4cc3860a 0xa9c11e4cb3860a 0x14225bbcb7712fa) (w 0x33c0668b771986 0x246467a80e90912 0x12d418284030222 0x2dde65987b09233)) (q (w 0x1eea659c3971505 0x5f44b786a516ee 0x3b2064c0c912fe 0x3243d9417d80b6) (w 0x65c2dc89f48193 0x19142c6858f071e 0x16e6334866b0c86 0xb0a4bfc9f71539))) (q (q (w 0x55c6f242c38522 0x163c0a68978953b 0x25e60f38e40829b 0x35125bbc5b713e9) (w 0x48c11d4cc38b36 0x351606487c099eb 0x11ee054847b0831 0x35b61188907053a)) (q (w 0x354c6bccdd11b0d 0x278e22b89e29b53 0x2512660c4d51981 0x9bc42549458456) (w 0x2fc62b08bf09097 0x2ec2196c5550659 0x188c7304bb18c2a 0x22b62aa88ac9bcb)))) (q (q (q (w 0x370a51bc541146d 0x9cc5344dc384f2 0xc5618e831494d3 0x2be218ec55d1c65) (w 0x1a543b94af98c12 0x2e461d98b908ee7 0x27721b7c61506dd 0xe41574df38d4a)) (q (w 0x21661378858855f 0x271a4f7c9ef170d 0x21ba4e3c6130d4a 0xbdc5c4486f88c6) (w 0x8ac138868f1466 0x270e2ac89c29c57 0x44407480cb1299 0x253618282710c26))) (q (q (w 0x2534138886f0f75 0x32cc2e8494d8192 0x184c4c48c729967 0x24629f80909313) (w 0x1efa4c4c9891299 0x24663dd8cb51232 0x31ce30986a5195d 0x15c463989190f65)) (q (w 0x144a48cc989129a 0x8b4099866106e2 0x184c6578c99097e 0x253448c857104fa) (w 0x246662085e286e3 0x9aa1b8c3710f81 0xf2c2df494d8c12 0x14c03f837d0a76))))) (q (q (q (q (w 0x19b2029c35b02aa 0x1fe240832b1c22 0x5562cf859919a1 0x8fa1e5c1a70b99) (w 0x317c3e24989824a 0x9c448280cb0f76 0xdc40648613015a 0x1541bc4c418f82)) (q (w 0x270c7154c7381da 0x1f046208d450d1e 0x1b2468484ee9387 0x744239868a9883) (w 0x158450d85e5094a 0x23c42d88bc10b02 0x12963488641143a 0x142c2a685b50591))) (q (q (w 0x270c138886e8593 0x1a2a064c7c10192 0xff472d427183a2 0x270e3518bde90df) (w 0xdc242ec61310b9 0xcfc6234a1b92de 0x9f45138799045a 0x286c2b88371015a)) (q (w 0x1082064c7c10192 0x14fc20188a300fe 0x1ef203fc0c9002e 0xdc63d8827d8a8a) (w 0x15c62a085450fa5 0x142c30d88ad0a49 0x1e66456838e8a4b 0xfe447885b10bc5)))) (q (q (q (w 0x190434884a5143a 0x131c27f44a58b02 0xfa45ff4a1b8932 0x23c44b484aa944f) (w 0x186c287832b18ea 0x2ffe2858b0d0b02 0x1492623c6910f89 0x29e40d984ab0c86)) (q (w 0x186c285850f0656 0x100c00b853f0b02 0x2ffc62244ab8192 0x160430d850b0956) (w 0x100c06480170a7e 0x149630682648957 0xdc25ffc5450f61 0xdc606480170956))) (q (q (w 0xdc4255ce67002d 0xd6c00643718192 0x2fcc0a3889c9a8b 0xb2c33d41478d22) (w 0x14ec306859704d6 0x11041a380cb0a72 0x17b25f9c4b511b6 0x214618681e110a2)) (q (w 0x33c066829f0a11 0x100c05c86fb00fe 0x147421f407f8c36 0x1ecc2c0807e8a3b) (w 0x3bc15788da9c23 0x3a427780cd0912 0x12d420181111146 0x31404e81d49c57)))))) (q (q (q (q (q (w 0x12fc61e88f1005e 0x106c0998e3904de 0x65a017ce1106e2 0x2a4e30f88f11526) (w 0x17fe30285ff0cd1 0x98c3068231029d 0x25a708c153113a 0x1484182409783b6)) (q (w 0x88c291826a860b 0x163c0658d7d02a6 0x1bec06780cd102a 0x1f7c40b854100fe) (w 0xdc400b8403060a 0x1fe4b780c9005e 0xc163f185410fc1 0x33c2290c5410f79))) (q (q (w 0x9aa37dc18b0542 0xa7c111887b012e 0x2ff40908241047e 0x228c210832b0902) (w 0x33ac30d802f0806 0xd1c4c780cb02a6 0x1fc4b783711896 0x19c444c8dea8fc3)) (q (w 0x1f843f38e7106b6 0x312c1a3898f0196 0x186c01783710c9e 0x1efa03fc07f09c6) (w 0x5c03f85218a42 0xe3a017c02f0192 0x31bc131407f898a 0x19843318a930296)))) (q (q (q (w 0x9bc11581330a26 0x100c4bd84bf0582 0x5c01783710a7e 0xdc40178d7f0192) (w 0x19d457788e4805f 0x89c11f40c99072 0x34c43678d7886e3 0x198602f805b06e2)) (q (w 0x3a2331cd870615 0x1b3c33147e1819a 0x16c02f86610246 0x198608887e103ea) (w 0x10fa472c2a70cc5 0x1d1c3a58c5d08d6 0x23964bc88e492f7 0x11ac549c0cf0881))) (q (q (w 0xf6c5fec74b12f6 0x31be205815498bb 0x271e40189c70ff9 0x270c351858106dd) (w 0xb45c24d798a16 0x24bc48b8e150cbe 0x2ac25c2c33b119a 0xb24347838f09b2)) (q (w 0x38ce285854d077e 0x201c330c66101dd 0x35e45c288011c66 0x4442a6850b005e) (w 0x198608886609c67 0x142c3718b85138d 0xbc3718e330a9a 0x65c4678906938f))))) (q (q (q (q (w 0x20b43208b771776 0x6dc2c088250cc2 0xefc19d88cd0a1e 0x200c28586e30a9e) (w 0xb45b44661805e 0xcec466845d1c2a 0x20645b4c50b0a9e 0x271c01788030cc2)) (q (w 0x126c251838e8cc3 0x38562a68b84938f 0x1b8c33087d50f96 0x1f72330c50b005e) (w 0x1b8c33087e51c2a 0x23f2330c50b005e 0x2dc23eac7eb0d4e 0xb944fb47e584ea))) (q (q (w 0x27de507879a91fb 0x26a62568a9b1351 0x1dd625684b50ee9 0x142c2a68b850fa9) (w 0x1986330802f0dc6 0x17aa3eac2df10a5 0x2b7410e8a530b5a 0x198633087c08b5b)) (q (w 0x264c429c02d085d 0x81c44a4a0f868a 0x2b7614f8207864a 0x2dc64008dcd100d) (w 0x2c6c2aa892316f1 0x2e1657288289637 0x2dc424d84a31636 0x329c27784f307b2)))) (q (q (q (w 0x198a58dc02f0902 0x1b3c25a8ae11612 0x902331c02f16e2 0x1c9270ac30d02be) (w 0x12d457c4e338aaa 0x2be4719882895f3 0x385414f86690c82 0x33458d86630c3a)) (q (w 0x3a46e8805f0196 0x2de258dcd9d01de 0x1e7c06583fd1962 0x1f8c2aa897501d2) (w 0x180c5b64b1b9636 0x32c3bb82650c12 0xa7c69880e90596 0x2c6e58d81f5061a))) (q (q (w 0x329c2778ae50fb1 0x19043cb883e95cb 0x2be466b47978c3a 0x2b9424087970fb2) (w 0x187407480cb16f2 0xbec1408b1b0f96 0x2b963308627005e 0x16b23bac77509dd)) (q (w 0x2e143d785ad8aaa 0x12b425a83d91536 0x2c6e4ba84ef09e6 0x17c06683df1881) (w 0x367407780e909e6 0x5323bac7751636 0x32c5bc850b0a9e 0x536313828101d2))))))) (q (q (q (q (q (q (w 0x1ebc41483fd0b59 0x2c6e5b8861d0faa 0x1e8c10e88470bd9 0x2c62423c5550c9e) (w 0xc5c11e85eb0be6 0x211c30e8e33053e 0x276452948478aaa 0x187408b8207062e)) (q (w 0xb8c42388010f56 0x2be415f8a6c8f57 0xb8c3d5877704ca 0x294a3d5c4b5005e) (w 0x16b43cf484780f6 0x13c41ec87ab0fc6 0x1540658b1b096a 0xbc4ba80ef01d2))) (q (q (w 0x1eae3698a7e8b5b 0x334421f89d98812 0x41a536c4f107b6 0x45c2a785b9108e) (w 0x2a6c40387af0c3a 0x146c0178a6d095a 0x276446d45b985c6 0x12d427883db19a2)) (q (w 0x32c06685b9108f 0x367407780e900be 0x53428d85ad12ea 0x198457287750902) (w 0xafc72c8a52829b 0x9022d6c5551c66 0x1e74009811715ba 0x16b43e983e3108e)))) (q (q (q (w 0x32c24087d50fb2 0x3a427784f1006a 0x26a417187e101de 0x1f2c3e387c90c3a) (w 0x146c0178439029a 0x55c0ef414d95ca 0x1efc10e832514a6 0xdd20efc2e30f36)) (q (w 0x153c3228907084e 0xc94108850b0676 0xc5c01042118c3a 0xd4c1f68211057e) (w 0x1e6c1c7807d0946 0x1edc4fb84a30936 0x14f2108c02f05c6 0x74c0ab8609096a))) (q (q (w 0xc9444a86690f5e 0xc5e3ea85ff040e 0x294c3d981bf1b15 0x18746ce8317053e) (w 0x84401782e30f6e 0x1ec4087810b12da 0x12bc3d5414d829a 0x13cc02f80cd16e2)) (q (w 0x3bc0748ca709de 0xc5e01787eb1b3a 0x12b417b85b50d19 0xe3c65384ef0f8a) (w 0x128c24d83ed8f6a 0x14f6240865d062e 0x72c2598c430b99 0x79c2a3830b14da))))) (q (q (q (q (w 0x38546e88e410cc6 0x1fac18b86d30d9e 0x3bc02f8d9d0fba 0xbc28d80e9019a) (w 0x1b3c1508b08862f 0x21ac3b583091a62 0x16b6165860915f2 0x8f43ed89150fc5)) (q (w 0x19b414f81b314f2 0x99411186090b1e 0x6cc53c45b98c3a 0x16b435f85890cda) (w 0x14f45bc85b905ee 0x17c6ce814d09c6 0xc5c30e80cd01de 0x189c14080e90196))) (q (q (w 0x13c20d9c7b10cc2 0x211c3e243179956 0x3a402f80cd0f7e 0x1aac28d8d9d01de) (w 0x27ac33a453d8d2a 0x8fc6f485f312fa 0x25ec00987310482 0x13c401a83db108e)) (q (w 0x3bc07484ef19b6 0x26a43e987d90fc2 0x1aac34a853d0f8e 0x146c21c81b305f6) (w 0x37a451a41b3829a 0x102453f453d8482 0x1e122d6c4ed1b96 0x174c2e786511bd2)))) (q (q (q (w 0x1e0c2d684eb0e7a 0x1b1436986c90e86 0x20f22d6c4b50d8e 0x55443845b99a12) (w 0x16b20aac4b5088a 0x39429e8123024a 0x14f625a864f019a 0x1114438805f18dd)) (q (w 0x12d429e80eb0882 0x1efc3e28e670f66 0x25b435586951b3a 0x6cc0a686610a36) (w 0xee4693414d8f62 0x111443884091072 0x12d45708cdb0882 0xb9c0ab8c268367))) (q (q (w 0xa7c15f8a53047a 0x15cc2e28dec8a7b 0x17160f18b0a8b5b 0xc2a2e7cb690d7d) (w 0x361c32ec30912f2 0x1eec6d387c48cc3 0x1cf60928dda8cc7 0x1eea3b5c02f0f6d)) (q (w 0x5343b5877596d2 0x1eae03e8106829b 0x1ebe285854f1199 0xa2a435c03919a1) (w 0x9dc088889f127e 0x1ff43f5855b196a 0x32ba44fc02f1006 0x9dc45c49798ab6)))))) (q (q (q (q (q (w 0x53444f87c10ab6 0x227e6c1826a8ab7 0x65a4becc3f0301 0x1a944bc41d183a2) (w 0x219c54e89f09353 0x19a42ff86090a6e 0x26a43e049d982a6 0x3512371c02f0dc6)) (q (w 0x183c11988670862 0x1b8c2ad44318c1a 0x157467f455b829a 0x98c5bf823110fa) (w 0x54c13982e31996 0x199c0db817e8dc7 0x9a4304831305ce 0x29a40a982731862))) (q (q (w 0x534371855a8627 0x2bbc1678e1c8ab7 0x17c42048839047a 0x2fcc5708cdb0bf2) (w 0x11942774667896a 0x2ac461284ad0446 0x32c33388070c82 0x1ff43f5811101d2)) (q (w 0x271a232c02f0fba 0x1f12196ce33065a 0x1b8e24087bb194e 0x54c23281530659) (w 0x3bc0f08b568fbb 0x4443dd49a9861a 0x90409089a913d7 0x2f0251ac15313ef)))) (q (q (q (w 0x12041ec88b512d2 0x44425a8ca709e2 0x51c51a87df0fd2 0x1fe446c8bf2916b) (w 0xa7c45a87db0fde 0x51e0a981470fba 0x44417f86771039 0x76c4a680cb01d2)) (q (w 0x14dc433859713e2 0x1b8c33485ff0c6a 0x25b41f647dd82a6 0xe9c240849b0f76) (w 0x1f7432088750cd2 0x54c4fb815308ca 0xfb414f89f687db 0x24fc4ec43ed82a6))) (q (q (w 0x4443f48ca70902 0x19a41d38cbe8fbb 0x1f7432088751562 0x22d60f88d868fbb) (w 0xf6c186830917fa 0x12d465384f119b6 0x20fa49fc1110a36 0x13641c784a30b1a)) (q (w 0x1fa44b4cab109c2 0x1f8c3ee829f127e 0x54c23283ed0fbe 0x1f120a3c7b5028e) (w 0xfb60a981110cce 0x1eea232c9c51351 0x3221f6c69107da 0x336c5f985f10812))))) (q (q (q (q (w 0x1f7c3f48111096a 0x146c2e1869107da 0x224c0a740c982a6 0x53e612860d0462) (w 0x44407480cb02a6 0x4d44c943ed8f76 0x364069800d0a16 0x3241f686be8ccf)) (q (w 0x5342ad81470c4e 0x14ec28c890c8193 0x20e433a82cb0b2e 0x51e25a8bf30be2) (w 0x1fe407480cb029d 0x1fbc4b68153028e 0x32630d814d0192 0x53e0a9832d0f6d))) (q (q (w 0x27c2196c49f0f6d 0x14dc43381db029e 0x54c33485ff129a 0xf3c4be414f865a) (w 0x146411f88670242 0xfb60a982230c1a 0x53c35480551bd6 0x3bc0658465053e)) (q (w 0x11960a9802f01d2 0x12b427f83670a01 0x32c4338347088a 0xbc196814f0bfe) (w 0x156e3028c54829f 0x27c433b8ca9100d 0x156c29b88670b2e 0x54c1358a9d0596)))) (q (q (q (w 0x14ec2ed8b4c8ab7 0x12b41a381810a02 0x3ac41e844300aa 0x32c2ad41818bf2) (w 0x88c2f981210302 0x53c14f823d0482 0x53e0178153065a 0x2884196c06b0019)) (q (w 0xfb6306823307da 0x199c3db455b9bd6 0x33aa2edc02f0ab6 0x1aa42ed4097812e) (w 0x369c232810b029e 0x252c444414f8f66 0x602232c8fb04d6 0x119406580e90216))) (q (q (w 0x90411185f30242 0x1aa4392829f047a 0x127c2ad8da702a6 0x199c6d3802f0fd6) (w 0xbc3f584e31bae 0x3240a6814f0fb6 0x22d418640c98c36 0x1544064414f8612)) (q (w 0x180c18940c9829a 0x3a40658c310a7a 0x606534810b04e6 0x1541f68a0701d5) (w 0x1aac34a8315030a 0x60613981530302 0x1fa216fc2df0ee5 0x54c0c087df028e)))))))) (q (q (q (q (q (q (q (w 0x3242a882df0de6 0x62472040c9829a 0x1b3c0a6c661029e 0x5341ed897a829f) (w 0x19c0294181896a 0x51a029c55d01b2 0x8f216fc1530aa2 0xfec1bf4313844a)) (q (w 0x30a18ac45d0676 0x127c5d0842f0822 0xc321f6c33b08ba 0x119615382410336) (w 0x24ba22fc45f17c1 0x1a9422f453d8ab2 0x2b424f8b8288bf 0xd8c21a45598192))) (q (q (w 0x15643dd455b90ce 0x176e1a0838e8ab3 0x156601785590f6d 0x13c466d8c5d0299) (w 0x1ed44b687bf194e 0x54c0a34661896a 0xb7c2ac46678aae 0x198628d86608e4b)) (q (w 0x7ac58481cd0365 0x2b84719829f061a 0x1ec43da896d0dc6 0x12d430e84e30ce2) (w 0x2bc05a87250cc2 0xbc3db85590192 0x117402987788367 0x33c070814e80a7)))) (q (q (q (w 0x14a0a7c0af016a 0x19c435f8671015a 0x173a029c0c90366 0x1dac02981b30ce2) (w 0x14c35487ba80a7 0xee443540538366 0x2d4071844510e2 0x1afa071c4b5015e)) (q (w 0x73633884e30cce 0x6645848d871a61 0x32c0678b790d9e 0x1ed44b68ae101da) (w 0x146c07184b50f62 0xa040e680af016a 0x3240d98053039a 0x14c607877480a7))) (q (q (w 0x7363638dce8367 0x2dd21dcc2e31409 0x173e25a84410802 0x2d406780e1108d) (w 0x42c1084661815e 0x1984076884d0b9e 0x146c3d887bf01c6 0x14c0d982df015a)) (q (w 0x55c52942118192 0x18742aa8e33028e 0x42c08781de85bf 0x12d416f848109de) (w 0x14c0d982110b86 0x1eea0d9c02f0f6e 0x77e02981b30d5a 0x8460a982730771))))) (q (q (q (q (w 0x12040b485c909d9 0x111443885cf007e 0x399c33080e302aa 0x146c3df82110f62) (w 0x12d405780b5015a 0xbc0ef87b70d56 0x1f0402981b30192 0x38e067817c80a7)) (q (w 0x1eea029c0530f65 0x270a0aac05308be 0x2e34438417d88c2 0x53c3da41b3896a) (w 0x14c06481b30f7e 0x14c309817d02aa 0x184c13a89e8829f 0x1edc029814f0d4e))) (q (q (w 0xb345844053805e 0x1eca0a7c30d0612 0x156c218405380a6 0x1574612860d0c1e) (w 0x14c3e2415582a6 0x100471289ec82fb 0x3419e843519b2 0x55406580d301b2)) (q (w 0x71c5c741558a36 0x8e40b5816500b6 0x399c0fa8d31061a 0x1efc05780b50f62) (w 0x1f540aa896d0f6a 0x5563e0861d015a 0xe3c2da84e11335 0x19040aa849b0946)))) (q (q (q (w 0x1edc2ac80c902fa 0x37343e240c9805e 0x14f2029c0c900a6 0x14c0be868f0c26) (w 0x1ecc029c02f0f6e 0x55620484408193 0x7e43ce417d8972 0xf241c741b383ea)) (q (w 0x1c5458041df873e 0xb7e2b2885c8423 0xcec2b08c1f1175 0x10b21cfc61d0b02) (w 0xee630e849b081e 0x19045a28cbf0d11 0x117e1758ca08863 0x10c224dc49b071d))) (q (q (w 0x183c131443185ee 0x15662518bd68a7b 0x156e13c812d0499 0xf1c2c481ad0bd1) (w 0x190417c8c548b13 0x19862b5892e8b9f 0x2f0443b86430bb5 0x145c6aa84348ccf)) (q (w 0x294c50685b28e4b 0x162447345b3856e 0x2ef22c4c5af1402 0x30640cb476b898a) (w 0x181432288931c9e 0x323b9c5630b02 0x1dcc333477592ce 0x9323b9c49f1782)))))) (q (q (q (q (q (w 0x9e444681330c12 0xfa427d424d857a 0x30a3cec45d0ef3 0x52c52947d5813a) (w 0x30bc2678cf88fbb 0x33e46018c2c8fbf 0x20e624f861d0bb6 0x1f142708ab10f89)) (q (w 0x15543614847938e 0xaf419d87248d87 0x220c3028607057e 0x1c962c0861d1782) (w 0x3042218c4310f89 0x1c944b684f107b2 0x2f0431a86750b2e 0x1c9621884b50b02))) (q (q (w 0x17a22d9c5b3138d 0x18d433a85971cca 0x12d42c085b3143a 0x13bc27683d912da) (w 0x10c425a87250902 0x16244e344318f76 0x16643df458990ea 0x17322d9c0c90f7a)) (q (w 0x1c9654188850396 0x25ec54b8707151d 0x2c4a0c0c03d0302 0x374c3d9485d997e) (w 0x1e5c320885c90cf 0x1e5e3e2883f0b1a 0x1e5a41fc07d0209 0x45c1034797908e)))) (q (q (q (w 0x276c14682d090bb 0x276c3de428d96e6 0x193c671863d0192 0x336c27782bd005e) (w 0x21ae25a84f11956 0x2dcc6c7873713b5 0x21ac3df4737870e 0x17cc070823c90d7)) (q (w 0x12d42d9867510e2 0x2bb243bc2bd053e 0x21dc43348898c6a 0x21ae218879710d6) (w 0x21de4ed85f1111d 0x8dc06482810fe2 0x1fcc25a85470c4e 0x10c43cb87b110d6))) (q (q (w 0x564006486790ce 0x21ae17380bf04c6 0x1ea2446c4310f7d 0x225242ec61d10ba) (w 0x32413683211692 0x276c33c82cb10ba 0x120433486090c6a 0x187444684ef109e)) (q (w 0x21764338797096a 0x1ea2447c15904c5 0x19e4165810f040e 0x42c334863513b6) (w 0x29fc399828c840f 0x363c5b98ccf038e 0x120427687bd0b66 0x12d430e80c9040e))))) (q (q (q (q (w 0x2b7c1368a64840f 0x1efc3d88547040e 0x217443387970862 0x165c2a78bb8840f) (w 0x276c33a838f0fe2 0x17fc2c686350c86 0x13bc240866b0cd2 0x1fcc25a861d12da)) (q (w 0x10c43cb8867040e 0x81c48a87b0840f 0x17422d9c88d053e 0x17fe2cc8a371aea) (w 0x16ce10381110b65 0x9c610f81d304e1 0x1f6432085590cd1 0x31fc27745598c3a))) (q (q (w 0x19a42b984810b9a 0x1cba3cbc64110ea 0x1e5c3e2485d831e 0x7d430e830b0596) (w 0x187469c86688f2f 0x385c1ec802090cf 0x13842b9858f04e2 0x1e6c3e2807d10ea)) (q (w 0xbec30e84a3138e 0x1e5c085811310ce 0x16cc10384310ab2 0x2eec4e34021911a) (w 0x19043e886690a16 0x8429f8e6b0ae2 0x862d984310c3a 0x10242208181087d)))) (q (q (q (w 0xf6c2d68ce3146e 0x13bc66d84f10902 0xbc32789150b8a 0x12d42a38ae103ea) (w 0x843d8861d0222 0x8610385b3111a 0x44e4ed8889146d 0x2b62010c0210f75)) (q (w 0x338424a405d80ba 0x81e02f8d708303 0xc5a138c05f1315 0x71c1464431896a) (w 0x1ed2146cd8f16e6 0x125627180210d56 0x128e33a81cb0b4d 0x10fc220803d1a2d))) (q (q (w 0x163e34a87c48ab3 0x17c0b445a78f6a 0x1c1c3a48d710292 0x276c2e4897b069e) (w 0x11040e5803d0f7e 0x18f44528ccf087e 0x169c18b8ce30812 0xbc32784ef09e2)) (q (w 0x138c01087b1092a 0x1ed425a858e8293 0x138c0108149092b 0x52424a8cda8293) (w 0x1fc20a4c4e30042 0x18743558581182a 0x8ac136886a892b 0xaf46f28c751572))))))) (q (q (q (q (q (q (w 0x1fcc3e8850b0192 0x14fc2a38545092a 0x8430e87b10292 0x12d43e2414989c6) (w 0x20c466787368b4f 0x12d44ed85f10b32 0x16b41ef8a3a8b5b 0x1efa2d9c4b50b32)) (q (w 0x172627180210d56 0x163e271858f0041 0x4fc165831916c5 0x363c5b985b310e2) (w 0x91c44743198b32 0x29641738af70486 0x1ef43d780c90272 0x163c30e864f0632))) (q (q (w 0xc6627180210b92 0x1ef4285854f0a1d 0x197c27683df0b5a 0x18742c783190902) (w 0x138c01085c90676 0x138c01086950b4e 0x399a0a4c14912da 0xc6627180210d56)) (q (w 0x151c2a284950fe5 0x52429f83190f92 0x31ca0a4c4e30042 0x376a18cc347087a) (w 0x35c40908acb00be 0xcec6f885f5019e 0xec4380843f088a 0x32940c0875f0ed2)))) (q (q (q (w 0x336c278802f0c9e 0x336402a8aae892b 0xcec2b0850f06f2 0x1254204843f068e) (w 0x13bc240861d0b02 0x1ec43df84f107b2 0x17c6da801e892b 0x1b1c19781a50342)) (q (w 0xb6439687390e16 0xf42e681cb019a 0x19b4220843f0ae6 0x338c14f82850812) (w 0x1ec40fa89150616 0xf6c35f86710c82 0x336c24084950b86 0xbc32784ef09e2))) (q (q (w 0x138c01086270c3a 0x311a00fc14905f6 0xb620d2c7bf096a 0x1c9453f81890e66) (w 0x190444083df050a 0x245435f830b053e 0x1ec40d285c303ea 0x7c25a84b3095e)) (q (w 0x84313861d0c9e 0x4440a482fb09c6 0x142c3de401f8292 0x151429f833b0a1e) (w 0x160400f861d0f62 0x18441218b74834b 0x143c5dd865f119e 0x142c3d780c9077e))))) (q (q (q (q (w 0x1afc3e8833b0c82 0x189c30e81a50ae2 0x52417d84e30042 0x2fda00fc01f0a7e) (w 0x302c33340218d56 0x842f283d90792 0x16042b186ab0432 0x120414f88508043)) (q (w 0x640944149943a 0x6961018a528033 0x6062e5839d0301 0x80e05a80af0da5) (w 0xde20c0c18109e5 0x8b2121c5690676 0x149a116c06d0ad2 0x25a216cc5f50876))) (q (q (w 0x2d436b432f95c6 0x110407480ed0816 0xc3a24ac4450696 0x3884187c7b504e6) (w 0x7c278832f07c6 0x102405a8ada865f 0x336c277844101d2 0x1b1c3ad805c8ac7)) (q (w 0x894168872d0e5e 0x147c06780cd0bf6 0x333c220843f0396 0x338c204846d114a) (w 0x13bc66d87c5062e 0xcbc327802f09e2 0x1cb4667872080bb 0x1f1418bc28d0b32)))) (q (q (q (w 0x13c466d805d07b6 0x8400f405d865e 0x147c43b87e28a3f 0x1743f487db04e6) (w 0x1fc202ec01f065e 0x174064801f0042 0x45c0d2831e8043 0x1ea410b806d05c6)) (q (w 0xf64010881f109e 0x1743f8827309e2 0x158a010c0c9003e 0x3b422283dd0072) (w 0xcb202ec4f1092a 0x2b2c67141a580ce 0x1efa196c5f50812 0xcbe27784811856))) (q (q (w 0xf7621f840919c5 0xd1c121806d0f35 0x190463e83d9003e 0xf6c66d83dd0c3a) (w 0x193c01784f109de 0x12010c021065e 0x111400880390816 0x1607680e90882)) (q (w 0x143c0bd81711865 0x160419d82430a26 0x32c1ec861d0ade 0x7c0ae805d068e) (w 0x1763df864f09e2 0x338c23689db0f89 0xcb4418843f00ba 0x13c466d802f0c9e)))))) (q (q (q (q (q (w 0x1ef401087b309de 0xc6c55040218192 0x3bc21e8d710026 0x12cc0c0405d81d2) (w 0x1c2402e4181895e 0x2d40578db080bb 0x29fc0c0405d80ba 0x17616c805d095e)) (q (w 0x12d434888471855 0x820c0c7bf0042 0x26720c0c1810b4e 0x60402e85970c82) (w 0xbc00f815d0042 0x1ecc01085a70c9e 0x370a010c0c90f7a 0x4cc717405d80ce))) (q (q (w 0xae44788e4f0296 0x7c01084bf04de 0x60463587f28303 0x820c0c021003e) (w 0x1e8216cc01f18d6 0x13c41f182d9045a 0x8400f826f0302 0xb2c44d88f08303)) (q (w 0x12fc137829f1256 0x60400280cb045b 0x8411b801f005e 0xbdc05f8774800b) (w 0x606137894510b2 0x251442c87351659 0x23320c0c1810ff2 0x2dfc11642d98ad2)))) (q (q (q (w 0x1425a8181128a 0x7a002c021003e 0x14088810b061e 0x9cc08587648043) (w 0x14088801f0f6a 0x9cc43b87c48303 0x7c01081810f6a 0xc3a010c0050222)) (q (w 0x60625a87c50216 0x3240c080210f79 0x860028111003e 0x30ec4b6873515ed) (w 0x1408880211ba6 0x30aa002c01f0c3a 0x8632085810292 0xb9c13187dd163d))) (q (q (w 0x18343da82730d56 0x160419d8e310a1e 0x1429f801f0c3a 0x1a442c48c2a8293) (w 0x9aa0c0c5810c3a 0x5be306852502de 0x187466c88d30cd9 0x138c371822d8c0a)) (q (w 0x143c09081810f66 0x14fc30e833b1be2 0x5262c08149000a 0x23c4727814b02fd) (w 0x9bc09984bf0572 0x1429f801f0292 0x1fcc2a087f08293 0x65c1188dae8303))))) (q (q (q (q (w 0x140a48520861f 0x526090822c800b 0x8b673482db192d 0x143d781330191) (w 0x7e3dd8005803e 0x160419d85611231 0x7c354845d07f2 0x7b442e42db8872)) (q (w 0x44c14681410c7e 0x4f2089cd8f13b6 0x2dbc41c41ed8056 0x1f24356833b0772) (w 0x143e7845d093e 0x1a4c2e78c50851b 0x19b46fe87c68637 0x182c30386010a2e))) (q (q (w 0x464513432d815a 0x163451b838f0366 0xc6c3ec832d0ae6 0xcec5d08b830772) (w 0x1f4c24f845d051a 0xb6c002861d0f9e 0xa362fb8d928367 0x68c3ac8d6502d5)) (q (w 0xe5c5c88a830e42 0x16646678a370ba2 0xdfc02383748637 0x13ec2568112808f) (w 0x44e2cc85cb07b2 0xee43ef879d071d 0x19942c6845d0676 0x127c5d086070c3a)))) (q (q (q (w 0xcb408987c4865b 0x187433285730f7e 0x2e84303845d0ae2 0xd2418b4113893e) (w 0x12b41c7843f0722 0xfec08c84fd144e 0x1fcc18d81f70f42 0x193c08986ad1c0a)) (q (w 0xcec1dc8571000a 0x127c5d0840108ba 0xc5e06c826a8227 0xc6c196c0050cc5) (w 0x7c08987bf03ea 0x1432785710366 0x1f82089c7bd05b6 0xd2c22241b3815e))) (q (q (w 0x102c65c42db819e 0xcbe35487728637 0x7c43908579146d 0x5160a28cf30e06) (w 0xb62126c6ad0499 0x4d416ccba10c16 0x8dc24f83dd87da 0x4cc16c43ed803e)) (q (w 0xf72220c7db05b3 0x18741f68441049a 0x936089801f093e 0x1bea03fc4cf00fd) (w 0x5ec1bf43dd844a 0x1e0c17e85fe87db 0x11061ee86cd19e2 0x7c4153857b146d))))))))) (q (q (q (q (q (q (q (q (w 0x17dc2f7883b0882 0x16641ee81450a52 0x390c14486e683e3 0x89c057809b047a) (w 0x32cc63142898006 0x7c40c4c18903ce 0xd2421d828903e3 0xad40ae89d310e2)) (q (w 0x7c2144c599199e 0x7c62cc8ccf0692 0x12ec21dc2cf0289 0x149c2f78e831076) (w 0x3341ee81f10a5a 0x166415a8ccf0512 0x574327832d0f7e 0x934089801f065e))) (q (q (w 0x193c16c87e683e3 0x1600f849f000a 0xb643cf83fb0485 0x3a41a38055021a) (w 0xa2605689d301d6 0x6246c78ae10289 0x16646678349087a 0x12ec166843a828b)) (q (w 0x149c2f78e831076 0x2e0c14481450a5a 0x1efc2cc82b5199e 0x57432781f1000a) (w 0x44c00f832f093e 0x314c1bf4005849a 0xee420881a5028b 0x14fc22e833b1742)))) (q (q (q (w 0x44c00f849f000a 0x56418b40058f7a 0x62606480048227 0x34629835b06e9) (w 0x11745c183b9017e 0x62409d801f093e 0x143d7833b0a9e 0x7e1e785bc800b)) (q (w 0x253422781d90a66 0x626344868b0c0e 0x6962658457088d 0x192458689210a69) (w 0x290434386050c8e 0x7c6172869f0b52 0x9364f386070349 0x149a144c54b03e1))) (q (q (w 0x158401342d98a8a 0xcb63528bb0862f 0x2422197c5ab14ad 0x236421043dd84ea) (w 0x1106240829f0877 0xe241f985c119dd 0x125c27e446d8322 0xe6c2be4495898e)) (q (w 0x13f630a8cdc899f 0x2e8228fc693167d 0x3f460e45258932 0x158e24c84ff1152) (w 0x1496401840f0a49 0x14940178563101d 0x143db45259762 0x20322b8c02f0ac7))))) (q (q (q (q (w 0x1fb43d28579936e 0x14942b883f9183a 0xa7c27d81190216 0x19a427f811b01fa) (w 0x15e207ec6430932 0x22a43f687a51936 0x190c334829f01fa 0x42c08d85250ae2)) (q (w 0x186c24c84ff0232 0x1fac00287ec81fb 0x15e6139889a8a4b 0x158c07e845d0ff5) (w 0x14222bdc0fd08ae 0x9aa284c5f9044e 0x115c07e458980a2 0x382a2c7c4c30d5a))) (q (q (w 0x131c2bd45ad898a 0x163e2c787b88af7 0x1174017862f1005 0x1ab408d8a1b0b1e) (w 0x1ab42c7802f0af6 0x33e422e8ca28af7 0x186c3db849f0cca 0x32b22c7c6ad0af6)) (q (w 0x46c2c787b70c0e 0x88445e82628b1f 0x4e417383211cca 0x2b5c11582bd0d5a) (w 0x111a110c26d14d6 0xafc0f645b386a2 0x16341d6866b14c6 0x7b635683f1066e)))) (q (q (q (w 0x294a1f8c4c90ef1 0xc4613983111136 0x1ee22e4cd8d0ced 0x17fe2c785cf805e) (w 0x16ce26484570b65 0x32300ca7702d1 0xd4443c8cfd004e 0xfa6264845707d2)) (q (w 0x35220f6c4a103d9 0x115c1f885b30902 0x8844b781ed071e 0x17fc379857b0d5a) (w 0x13245b241ed8b1e 0x130c07e422188ae 0x884544884287e3 0x12dc2cf867a8443))) (q (q (w 0x3b400880e88af7 0x163e0f58b348023 0x17fe15582a319a5 0x3da317c4cb1b55) (w 0xcba07bc645056e 0xab467a432f86a6 0x190e0d081648c7f 0x29ca324c485070d)) (q (w 0x10942108035002a 0x1fb232fc0e901de 0x1e2c2bf4663802e 0x153428a46678e2a) (w 0x1ddc0ed8ce68cd7 0x201a35fc19102ae 0x330c2e546c7948a 0x1b9e08689b48dc7)))))) (q (q (q (q (q (w 0x4842f988f30a25 0x1bce1548241047a 0x1bee01780050ff9 0x136c380c4d5071d) (w 0x1c963578bde8e0f 0x340a397c55f1249 0x215425e4737873a 0x1d663208c9e8e73)) (q (w 0x41c1e883d51901 0x1d7e0598d9a8eb7 0x2cc3b2c4070841 0x1dce24e89fc8167) (w 0x274a3bac6b10e5d 0x1dde2cc8bf51a86 0x1de62948b4f0a4d 0x280a3cbc2cb1259))) (q (q (w 0x18ac4f8479d8236 0x18542a689e10a6e 0x1f3e24b84fe8f8f 0x2a4a3e8c0dd1849) (w 0x124436784090972 0x1d9c05a80b9015e 0xde01b80ea8fa7 0xd323eec3fb1381)) (q (w 0x2dc36747df876e 0x7642df47e38162 0x1de23f3c5390a6a 0x10b241cc74f0e8a) (w 0x2944191483b8c4a 0x2822191c68b064e 0x18544774847815a 0x1184216484f8aca)))) (q (q (q (w 0x110e2f8844290a3 0xa440c882e9058d 0x3f634980fc858f 0x27fa42ac02506f1) (w 0x285a42ccda50b3e 0x8ac1368a3d009a 0x21ae2308a0a90cf 0x214a440c48d09e5)) (q (w 0xcec5e248538062 0x185c4d285651113 0x9d43ba485390a6 0x222644488ba8eeb) (w 0x1132446c1f51a49 0x2ce2447c3cf07a6 0x67c18648938c4a 0x10444494895834e))) (q (q (w 0x13bc1d983e69127 0x130c60e43e789e6 0xfbc35784fa9137 0x14fc19586f287df) (w 0x20b4454c0171146 0x142c33548b58172 0x135c2ed466b8c2a 0x176e22d885a89af)) (q (w 0x216e0ce819b0481 0x28601680a10019 0x13ca45ec69d15a9 0x37e2469c48b106e) (w 0x159460048d98b16 0xd061a08be291cf 0x1d143908b251c75 0x228413548f38e86))))) (q (q (q (q (w 0x14a4293813f068e 0x327456588389143 0x24261fb838e9073 0x2ec2058c0b10dc1) (w 0x39cc190490d8d66 0x11ec14c49198d0e 0x198630b86609243 0x135a492c1f71a3d)) (q (w 0x3741ee44d789ba 0x24be30a89e89257 0x24fe4ff8a19087d 0x252e2b083f316d5) (w 0x179a4b3c5831c25 0x125c70f496983c2 0xe84254497b8742 0x1154206844692fb))) (q (q (w 0x26762c28e129317 0x22ec19d860b109d 0x294c58f49a588c2 0x29f428849a98d56) (w 0x6e00d890e936b 0x2fbc19d8b2b06e9 0x6c21049b788a6 0x1a5447e401b883e)) (q (w 0x183c12f844e91fb 0x270e67e800c9383 0x17d422383470a4d 0x76429c44478802) (w 0x16fc1ab850b0a9e 0x132c28f45bb8b76 0x20e654688388a3f 0x27161fe856f13ad)))) (q (q (q (w 0x136e2d784db1579 0x19e2197c54b065d 0xcc44ff44a38946 0x20cc46182850caa) (w 0xd7422543318c6e 0x19c1aa824293af 0x62c6f48c8a8487 0x237c59349d98c6e)) (q (w 0xaac16848df97ce 0x27fc0e58de9110a 0x1d2c39886370cf2 0x27b60ce830a93d3) (w 0x2b9a4fbc6471679 0x185c42849fd8d3e 0x28063488b4490a3 0x11545d688df0755))) (q (q (w 0x221c68743ab881a 0x237e0ed85be910f 0x74614881ad03a1 0x280e49a85f30c7d) (w 0x5a42e6813f1449 0xd1c1b68afa940b 0x374224844d0c1e 0x281e1ad8dac86db)) (q (w 0xe9c2ca84750f31 0x26ac2878139086a 0xcec3d78411017e 0x281c6f2800d0c46) (w 0x29ec57444358a16 0x7d42a388a31022 0x1fdc05687d71056 0x94c25f8971104e))))))) (q (q (q (q (q (q (w 0x15cc0dd858505ae 0x4e428a85110656 0x2014311822b0a16 0x234221ac54f086a) (w 0x237c29b48d1882e 0x35b41278259113a 0x97436a4a098456 0x9aa36ac22b049e)) (q (w 0x76e0ab89f503b6 0xa441c78a4f1411 0x142c29c826b079e 0x181c0c986230456) (w 0x29c05184150822 0x96412749f5882e 0x1652148c22b0522 0x145428883a50f32))) (q (q (w 0x95415c82451413 0x64c311850b1ada 0x29c20a84110c0e 0x27d429b4245882e) (w 0x142c05182450522 0x293c1c742458c46 0x14e429b83cf13e2 0x91430886330c96)) (q (w 0x654311850b0456 0x91c50442918326 0xa4436a809d04aa 0x1914149864b052e) (w 0x64c12286110532 0x916311822b0a16 0xa461c68bbb0c99 0x13ec32a8e510f6d)))) (q (q (q (w 0x1ae43f3836306c2 0xe3c23a84790c8e 0x10d430886350522 0xb5c4b880bf0146) (w 0x15cc0dd858504a6 0x31d428a8511074a 0x142c0ab81970272 0xa4612286230456)) (q (w 0x1a0c288858511bd 0x99c3088197048e 0x27405181db04d6 0xf3c12286230456) (w 0x142c14885370a72 0x14440dd82528147 0x76a148c6230272 0x28c148819701a6))) (q (q (w 0x28e115850b048a 0x32122c50b140d 0x28c2858a071bca 0x12d41808e2a8147) (w 0xa4e1ae8dac8523 0x188c09d83430a2d 0x28e2a780a2852f 0x188c09c82c104a5)) (q (w 0x19341c685be8533 0x256c09c82d68573 0x296a16bc62305ce 0x6d41d643019472) (w 0x103c5f684328687 0x27c40ca864c86bb 0x9ac6a0826886c3 0xef423488e28867))))) (q (q (q (q (w 0x19e433b81c50b8e 0x18dc5b0839d060e 0x225a21ac2a91186 0xcec4ce46458462) (w 0xe5c44246838c42 0xc34184865b0386 0x238235ccba5158a 0x230c32b871d073a)) (q (w 0x18dc32c84690c6e 0x1b5652e8833077a 0x1a3246fc6211751 0x238631a85ef17ba) (w 0x25c641981cb13fd 0x3f24cec4cd1365 0xb842bc40fd898a 0xefe30d83be8af3))) (q (q (w 0x16b22adc2bb0ab5 0xb7407b45ad8c8e 0xb7608c87dc81ef 0xb5a3eec46111cd) (w 0x1aac58f42d785c2 0x1d6e270875a91cf 0x1292429c46110a5 0x184c6bc44a58ac2)) (q (w 0x1f1e28587c69367 0x22f21b8c0af06e1 0x17400648bd87f2 0x2c13c8aa680bb) (w 0x150441049f580ba 0x156c2bc81969413 0x27d404e8623191a 0x370a02ec05d045e)))) (q (q (q (w 0x263a02ec05d00d6 0x10841cc80eb055e 0x37722adc8a30806 0xedc487405d80ba) (w 0x263c2ad88350006 0x3405282628ab7 0xa2c0a98097140e 0x148400b428b8a16)) (q (w 0x340528a1693eb 0x22cc0a9828b140e 0x14fc4fa82730a16 0x1740178033002e) (w 0x35ec37940338956 0x17600b853f0172 0xcac20e81731c6d 0x282441340a58552))) (q (q (w 0xa2e6128dea82e7 0x1f0a20ecd7d0446 0x26bc20e49f5805e 0x156c06580cf019a) (w 0x10844548399090e 0x25bc0ae84031146 0xcc11b84ab13ea 0x107402e8180883b)) (q (w 0xce01989f5002e 0x12ac4c783471895 0x11bc1cc855a883b 0xc146bf88a30842) (w 0x100c00b8835083a 0xa2a019c0330956 0x39c4006428b82a6 0xa2c30183058466)))))) (q (q (q (q (q (w 0x32c290850b140e 0x12ac00b853f0066 0x263c06588fa8067 0x5c29f8c4b068e) (w 0xa2e019812f02a6 0x1fe410c827302fd 0x54c3f4882f116a 0x14fc313802f14aa)) (q (w 0xcc14580a3002e 0xb2c0658c288517 0x100c31b8a5d131e 0xd1c2cb87c3083b) (w 0xa2c625815319d6 0x5742a487810ea6 0xcc2e18017005e 0x362468c428b8a36))) (q (q (w 0x12ec6678637083a 0x2e8a20ec403087e 0x10743e144ab8b0a 0x277c1a3851b005e) (w 0x14fc28585370b2e 0xd0c5f8441d802e 0x2f1c28043438b06 0x29722adc4e30d6a)) (q (w 0x263c68580cb1116 0x17ec68b81630446 0x400e80150a92 0x243c3bf874d0f1a) (w 0x5c38f874f0e42 0x7631b8d890806 0x1c446db8d0b1ac5 0x17ec04980b90fb6)))) (q (q (q (w 0x743a6878d1146 0x1c8c3a787210e96 0x6c240855b0502 0x24fc25684b90976) (w 0x4fc4fa86371b12 0x100c31380a3083a 0xfe42e180170a7e 0xa2c285851b0066)) (q (w 0x6c240855a803b 0x58e20184ad0972 0x228a20ec33712cd 0x24e0018093121e) (w 0xa1e6ec82870e39 0x1e342fd80930e22 0x1c8c390874b0e9a 0x2d5458a45498e9e))) (q (q (w 0xe0c2438b051a7a 0x16a469b455b8806 0x160c1a184811c52 0x28c456838f066e) (w 0xfe400b853f0806 0x74145850b0066 0x1a74323876a8517 0x74019828b0f8a)) (q (w 0x42c6918500803b 0x15143e4428b8616 0xcac14585018fe2 0x78410781ab0a26) (w 0xa2e44e85851746 0x17404982870451 0x1d343c687f10bf6 0x1d3c390874b02c6))))) (q (q (q (q (w 0x36246df8559070e 0x170c20188230c6e 0x119c00e803307f2 0x27cc2ff8df48127) (w 0x1d2c38d85a50e3e 0x30f473a85128453 0x21bc67642878266 0x1ec4143879f0436)) (q (w 0x351c2b988950216 0x17411482ab03de 0x5c2a285c30a7e 0x100c6df86371b12) (w 0xa7c2b98d4683df 0x1ed210dc4bf050e 0xcc1fc816303de 0x36fc049838d003a))) (q (q (w 0x100c23386371b12 0x8a628e89fe83df 0x24c201801703de 0x24e01787c30f8a) (w 0x131434482cb0515 0x24c34e85ad0c8e 0xfe400b853f0806 0x325a049c01d0066)) (q (w 0x2fc41c741ef913a 0x248c5d185af0356 0x14fc53083f90b0a 0x24c01987c509a6) (w 0x1a743e24093802e 0x1eca049c0330126 0x24c29f821b00ba 0x1ed400b840313ea)))) (q (q (q (w 0x156c02e85488437 0x100c6df86371b12 0x5c10d850117fe 0xcc2e18093003a) (w 0x8a42ac401d93ea 0x36246df801d02c6 0x5c04986370ab6 0xcc1fc85c30806)) (q (w 0x362400d401d93ea 0x18cc0e785368037 0x34642fd40338c0a 0xe1c25c84a280bb) (w 0x1962049cddf0f26 0x98a0b1c63908d2 0x1fb210dc26d05ce 0x8a63fa87eb003a))) (q (q (w 0xa1e2a7833f0a29 0xa2e285854f10d1 0x1ffa233c55f17d1 0x1ce2234c02f000a) (w 0xedc6de450188de 0xed41d989fe8a3b 0x8c47168196876b 0x1cac1c345498c1a)) (q (w 0x71c0e5852c8ab3 0x131e26387ce8397 0x2dea2afc6991761 0x1a6469f43a7874e) (w 0x241c584188b5b 0x15943058bc5109e 0x103c24b8ba08013 0x17fe08787ac8833)))))))) (q (q (q (q (q (q (q (w 0x8c464c887d0639 0x1c4613b86030c1a 0x363a38dc2750fed 0x1364344471d896a) (w 0x494369471f8c8e 0x1c8e05187b28e43 0x99a3a6c05b02d1 0x54c11647538456)) (q (w 0x3a410380ee845b 0xe1c53f8880840f 0x1dae6b784b3095e 0x25c22a4c6030a91) (w 0x4444aa4603896a 0x16740a085288eff 0x1e363578bb08f03 0x1952233c61508cd))) (q (q (w 0x1ac59847939b8a 0x1f2619f800c8f3f 0x1f3e428885318f1 0x182c5e280251199) (w 0x1fa62b2891a8fb7 0x34f210ac5850429 0x20d63c583870afa 0x213e35a811b1951)) (q (w 0x5fc61181b106c9 0x312c2a88e11025e 0x18cc48341b182a6 0x3740c44365832e) (w 0x113c299868c8313 0x15262a482648a67 0x2aea428c5851b31 0x13ca429c0dd09be)))) (q (q (q (w 0x71429646b98d72 0x72c18588698382 0x13b41cb865490fb 0x15e42a44881891a) (w 0x222e0358c8e8a93 0x1e72451c4ad1445 0x46c28148a988ae 0x241e1c689f6916b)) (q (w 0x1eca48dc95b0f65 0xe644a0493f857a 0x22ae35488aa9283 0xef44428e031285) (w 0x25a4adc8330cee 0x25e0a982630362 0x241a0d8c9d70019 0x32243e1498f89aa))) (q (q (w 0x32524d7c0b9005e 0x2b342f649d78172 0x87610e83fd064a 0x1efa192c4cf0849) (w 0xa9455649df8eea 0x27de1cd8b5293e7 0xf9a504c35506e9 0x9543d943e791a6)) (q (w 0x4944a08b5284ab 0x316432a891d084a 0x344c24585f90be2 0x286e13687b29433) (w 0xdda510c2271a41 0x8b2028c051008a 0x2982116c2730aba 0xfe445443778996))))) (q (q (q (q (w 0x25bc3db455d8d6a 0x22a448e87b69153 0x84c46c48a9846e 0xd0c24088a891b3) (w 0xce4090823707f2 0x8b442b48a997e2 0xe24003856f00d6 0x15741fc88a90672)) (q (w 0x1ecc08d8e18845b 0x1274427422d845a 0x1554610422d845a 0x3444217835f0046) (w 0x1c1fc838f092e 0x2eda19cc33d08ba 0xea445a484f86a6 0x213c00383f90d6a))) (q (q (w 0xc5c22e833d0672 0x1eda18bc3f908ba 0xc5c19cc7b9003a 0x8b63df855d045a) (w 0x1eca18bc57318c9 0x11746f3433d9456 0x1ad428183cd0676 0x9a2427c45d07f2)) (q (w 0x1ba42bc0450086 0xcec3c8837506aa 0x4742b0845d07f2 0x33143618c9080df) (w 0x1ad42b0806f0432 0x213c1c7845d07f2 0xce420c8339071e 0xe3a037c22d0f7e)))) (q (q (q (w 0xfa406a811d9136 0x2ed21aac56108ae 0xd5403746c38986 0x2fc2037c22d0f7e) (w 0x1ad42b088d9027a 0xd0622e834086ab 0x213e405801d0ffd 0x22da44dcac10f65)) (q (w 0x2cec2e048a984e6 0x22cc2bc8cc511b2 0x1ad413982190ade 0x28ac1aa45798712) (w 0x2dfc35a85790236 0x1be3df822d00de 0x10944a084051285 0xd5654387b2845b))) (q (q (w 0x351c2bcc1a30481 0x2e450c48b3855a 0x2b040808a3c916b 0x1ee2080c26d13f6) (w 0xcc2136c4b5150e 0x9b63d9826d05f6 0x1cc43c489d905a1 0x20cc3018d5d0e96)) (q (w 0xbec05187b90f7a 0x2a1c242848d0c6e 0x1ee2136c7b304da 0x2a1c1368331896a) (w 0x1eda136c7c30f66 0x12045ba47318916 0x1bc13687ba916f 0x9b408087c484db)))))) (q (q (q (q (q (w 0x239a080c7b30f7e 0x1efc3d98101057a 0x1efc17089a88203 0xaf6234880a84db) (w 0x1efa234c6fb1011 0x15c43dc48d991ce 0x311447f860d15f6 0x8dc2b0861b0b02)) (q (w 0xafc13686ab0202 0x9b63df88d914a6 0x39a467f806711ed 0x15bc53483110296) (w 0xadc104826d04e6 0x1efc35588d914a6 0xade2468d4c84db 0xafe358869b0b7d))) (q (q (w 0x19ba188c63716c1 0x39040a745718542 0x1aae367814f8b8a 0xc72358c45b16cd) (w 0x142c13b84930bb2 0x1ecc1118c08863b 0x992249c1210146 0x27bc00680d30f2e)) (q (w 0x245c28880310926 0xbbc30a85d50c52 0x28c3d9854d0a16 0x28c18e836e8927) (w 0xdbe2a6850b05de 0x65c3e488d1071d 0x18541b785850b06 0x142c17785ab161a)))) (q (q (q (w 0x13c44f436f8a9a 0xaa41b78159170e 0x124c05187b30222 0x15cc18887c486df) (w 0x142c2a9836f16f6 0x1ee2188c0a30f66 0x2bcc3e28293190e 0x65c2c289170a22)) (q (w 0x165c18882330462 0x142c1778b0d0aa6 0xc463e186150a9a 0x19321b7c33b0ff5) (w 0x2eac224847988f2 0x3545798233082a 0x1f14643836f0526 0x311401881931a5a))) (q (q (w 0x2f842ea89170a22 0x154c3e1831109fa 0x165c05187b30c2a 0xc462a6850b05de) (w 0xdbe3e589151001 0x124e67e89ab0ff5 0xe9a122c54d0489 0x142c50788f5068a)) (q (w 0x341b783458a9a 0x13f430a8493048a 0x142c177867d0cfe 0xc445f086bd0a9a) (w 0xaa408882fb09c6 0x91605187b31a5a 0x245bd81b706c9 0x18541a2833f050e))))) (q (q (q (q (w 0x1af45bb84fd0a16 0xbec271831117c2 0x91421c80a30a9a 0xaa4088836e848b) (w 0xdbe05187b31a5a 0xe9e11e80af19e1 0x26ac0068d45170d 0x13f430a824506de)) (q (w 0x153428582ef0cfa 0x138c1888be10d7a 0xd14006424585f6 0xd1628586151356) (w 0x257a122c2450f85 0x105c5d540a5814a 0x29c686436f8c8e 0x164444e8365027a))) (q (q (w 0xe3c19b8b7b0cd6 0x18541648b7706de 0x8cc051854d0a16 0xdbe2ca8c448593) (w 0x14e41e983d511b9 0x240ed83630b7e 0x142c17780a70152 0x91423082330a9a)) (q (w 0xc4435e8979125e 0x28c30a82fb09c6 0x1f9c1c4836e8013 0x184432683610326) (w 0x142c17780a30012 0x1af44bc82330a9a 0x185417d84e30622 0x1f9c1b188ee8013)))) (q (q (q (w 0xb24004838d0716 0x142c30a8a07001a 0x116c12283110a9a 0x34b44004009848a) (w 0x34b43d940a9904e 0x76c49987ca83b7 0x118473880a90f86 0x185418882450012)) (q (w 0x2f22004c0a30f66 0x15343dc81db88b6 0x185419f8287004a 0x28c28580090192) (w 0x28c06487b8848b 0x24122800d0d62 0x26285854d140e 0x2bcc11984151755))) (q (q (w 0x9162a6850b0526 0x13f2149cc870fd9 0x9742254311863a 0x2e6414583570826) (w 0x1fdc1c7829308b6 0x1fe418889b3083a 0x18542a987750b56 0x142c17785970146)) (q (w 0x1ed2149c0090a9a 0x9d443540098012 0x1f2c42687a2863b 0xdac090808912d6) (w 0xe941d181bd0cd6 0xdbc4f082230196 0x77451886bf188a 0x18540c88e7b02ae))))))) (q (q (q (w 0x9d449786a71416 0xbbc18e80a30f66 0xf72044c54d0a16 0x341198611014e) (w 0xae42858615067e 0x2e1c1b788ef0326 0x22415f89f10712 0x142c17780a30c2a)) (q (w 0x1a6c35382930a9a 0x2260048275125e 0x9d42a68711012d 0x2614980090112) (w 0x9d449786b30f75 0xaa405c82408113 0x4f401281da814f 0x19ac0518b7b036e))) (q (q (w 0x11641f841578a9a 0x6441b741bd8d4a 0x7762a68bbe83b7 0x644540867d13e1) (w 0x18542888c45048a 0x2f84051854d0a16 0xe9460d838e8527 0x77422d888f0526)) (w 0xabc15701ba 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,139102516093015),(4,16711999585),(8,2147663877),(11,66527433515093),(12,1315075283132653589),(13,309521885453449596278091169870),(14,123703179010133),(15,1080995317645107374),(16,633902378470253129715327442976),(19,1044953874766020741),(20,66800826099900788803485832),(23,16979255381),(25,77078282337941882249027756),(27,21441953300487),(35,1044953874766004359),(36,1035923583082487951),(37,999908529421893767),(40,972891881876021383),(41,1139537711398051893),(46,36876001039406278252265522),(55,123708011126896),(60,539804728798110070748749037703),(63,140202833862860),(65,113260906021007),(66,88253540411941717050294276),(68,136904701386848),(72,128104446746709),(73,123315119578146137243762764),(74,76775645027646455489609894),(75,1080990916511416489),(80,98417364869254),(81,1892533),(82,574441960554863155983942066197),(83,562996687028002852),(84,76171182027701718755057717),(88,3173222799292162424836),(89,50583239565331),(94,1004420927289540672),(99,14228553877),(100,139103724535895),(106,14429642884),(113,47831507533831),(121,123315119582654135588864081),(123,1139516821147631763),(126,1148557008301678808),(127,7674638251220450508936),(128,106110993170484),(137,127006345150599),(142,8302007728900136337558),(161,468430988847120391),(162,8560302679978654859400),(163,8560329672983143260247),(164,626468994877572400713565511733),(166,14905541230836763238432),(167,14905541204447678767136),(170,51683154124822),(171,1121528264114495656),(177,68725852823612),(182,1062957276078612647),(183,1022421580360491158),(185,9298240003512342618217),(190,69825095983126),(192,8855473088856117289024),(196,9445881515600565166270),(199,220455974060076),(210,1148541614467727558),(212,604172774658092074357392523412),(216,69823436044574056038678660),(217,47832312840211),(218,98967322140813),(222,1139547610023682263),(228,69827377356839),(229,468430990793498671),(230,257522357292554423749882986500),(232,12819341489),(234,101167217893526),(237,5111771407403501696462487863812264),(239,131406270963909),(246,16980385985),(247,1148520721666113702),(248,1148550411701772481),(255,33852284393686771224117264),(257,224853684822022),(259,1842020079102066708),(264,33854018585804027250196524),(266,9445818460806795600017),(269,869294245831606438),(270,633902378027490718115282813073),(272,1153045214095073300),(276,9150598488138068787264),(278,20771662165442471441007148269803241492),(289,959381083732123783),(290,9224493560170014089381),(293,846777897163456660),(294,1148541614467629249),(298,104465953898548),(304,9408979025203170083004),(310,139101173915760),(312,29139809861637),(317,1153058408301600949),(318,126451958226985),(323,1099005317839356037),(324,140203907670209),(325,15503909030),(326,468430990323638319),(327,7084364967106554347584),(328,572010484829167681),(330,119859586490514),(331,1062973770632175749),(332,1139510223473844372),(333,563017031214342189),(343,342312608973602825),(346,495453140528324615),(347,314474553005990655443782287404),(348,76776087835077566113726638),(350,1139537163924217958),(353,864796144500637868),(354,138551351550132),(355,1148556456263917743),(356,1148554809680486532),(362,174830805057599),(363,12953575605),(364,4464607518428148318249),(365,56631157776391),(366,123709823836305),(367,140204713124056),(371,12953575596),(376,1153061707238981804),(384,1080969473349263401),(386,1099005314685280390),(391,869295894830612630),(392,1121528814407311529),(393,32989308690452),(394,1044958822903455880),(395,127550664253477),(396,70125372265940914912419872),(397,6308945939),(401,633902378396380563593334554784),(402,110016382146546708460699668),(406,16980582625),(407,16175128783),(408,117656267792479),(410,1139529467276443853),(412,123709421158521),(414,1153054008711315508),(416,123709353992340),(417,72845898136035275568480424),(418,623997346851117112498593636486),(426,14429986868),(428,118761685926023),(430,73752555643291295095881863),(434,9408938480159857950892),(438,67103352950430142594613351),(439,5111771407403501696462487863787688),(440,3557064723),(443,9445881516150522306732),(448,178126185865220),(451,224306412503116),(458,4612235519711716900941),(463,1139543211373142164),(467,2213848007116140642310),(468,1035950524204638342),(469,1121518367771648213),(474,69827377635407),(476,1139531116745236676),(477,38387453479846891496267846),(479,139103792021709),(480,77380144655278989490192553),(481,16980582593),(482,70126184012817578937352326),(485,4169459613796068098093),(496,563003284902903825),(499,831933489464146074151954939920),(500,127558450077903),(502,70125667467944821708365989),(503,75264524615086170844102863),(504,9445872500154771898583),(506,972890232742617221),(524,15101288661),(526,134156593717453),(535,990910679573102740),(536,572010484829118496),(537,9150449856153273024662),(538,4686036000755103023157),(539,1148557009912430812),(541,414377898989232148),(544,995399427202392084),(545,67625804152854),(547,67103352950386161726840915),(559,1148557009375207613),(562,292763115857379348),(563,136905372737751),(564,1139533865389334624),(566,76775681921134051743604901),(567,52232909922324),(572,1144052860663357626),(573,117661972979867),(586,8302021240249244057760),(589,1139532216055480524),(593,110621398517234025747955790),(594,1148557009375363253),(595,138553499295956),(597,9445818460807936475309),(607,12617949353),(608,4649007398023202455628),(611,9445746396066469290144),(615,1639371844329447468),(619,122609976647877),(621,1148557009375387855),(638,16711876777),(640,29017724939481407440912404),(644,3136216737648746856454),(649,129757942939812),(652,1071984270166614182),(654,69827377619015),(655,77078356133924276428005582),(656,131956831363177),(657,1564844),(658,9335016377178527531072),(663,122058341245070),(664,141304358969440),(665,5172633488774476053746941877870742),(670,116011228922022),(676,8892199942722040438934),(681,1148554810352263394),(684,174278633439308),(685,563011532180086869),(686,132506252402881),(687,17114800353),(689,139096341798996),(696,46733606740021),(699,37783101318059662709833774),(700,490925348289355796),(701,572019281593229374),(708,896320791397974151),(711,562985690569449504),(723,139644487065687),(726,140204511797473),(729,123709488251087),(732,14610258203375676317718),(733,1144046262788219086),(738,571992889958408224),(740,4685968447862754230310),(743,16980295765),(749,139104932995287),(767,1134986279256858657),(768,2109625631959061982451267304226820),(769,572025878663061551),(789,9408961008055076266200),(791,1148557008301646014),(793,140204578291884),(799,562979093835259945),(801,3837197513300155637798),(802,105015374389413),(804,15053106167432971141196),(808,1783487578738401321),(814,14905478154053499658272),(815,3394583758416938008596),(816,140754200436949),(817,7896071221203576725568),(819,4575283464424686731308),(821,136904701411492),(823,46733271195701),(833,132506655039661),(853,314456416978594864539795243012),(860,309514329667076999896604573728),(865,9445818456959310586071),(866,213856219611140),(867,9187564032778134601812),(868,218254266122244),(869,53330676187144),(870,213858904293420),(871,222652312633348),(872,3318039),(873,224851335888900),(874,38388006963242141405921340),(875,1475820599486753849348),(876,3252489),(877,3318025),(878,16980304085),(879,3252503),(880,387322213545590788),(881,2292179711696996144672912345350188),(882,3350807),(883,35738154770449),(885,3318043),(886,3350811),(888,3318049),(889,8560172024452035813396),(891,3219749),(892,3252517),(893,1139533859148005463),(895,3350821),(896,1148540514956067020),(898,3252519),(899,140202699579596),(900,3350823),(901,216057927548972),(902,14905541237437054328885),(903,217707194990636),(905,222105241501740),(906,224854020571180),(909,1135044007711178816),(910,38387564205356127261220902),(911,140754602909886),(912,15089675365617135403014),(913,1892404),(914,9187577559523090243800),(915,88255421988844984502124548),(917,3350845),(919,140754200436920),(920,116556621946973),(921,3350847),(922,12953395335),(923,4021822604766240997454),(924,3542202753600629358668),(925,3252549),(926,727940178934488086356751859717),(927,3318085),(930,3252551),(931,3318087),(933,222657145061452),(934,468400752277372935),(935,217709342736460),(936,27381252195),(937,101167217819798),(938,27112816739),(939,3542180230654153293840),(940,140204713058492),(941,9408807865323961450646),(942,3318097),(943,1787975784867209222),(944,4686035998007800537120),(946,50583239294995),(947,3318109),(949,15053106176229332672544),(951,3318111),(952,136901815607429),(953,9445746394417000456352),(954,16712081601),(955,3732374401552957072004403841130566),(956,98531513050719486512644174),(957,138542827675701),(958,18135842856281024290144260),(959,563003285440168001),(960,4169432591651031081001),(962,18135842856281025699545094),(966,16712081633),(968,132506252386440),(969,309521886043722883689045409836),(970,1085491219751043205),(972,1085494518957686988),(974,9445746394417134698689),(975,8560262142083711967365),(981,8191286718314249896081),(983,15503892644),(995,75264487748621270187884710),(999,75264192551169896522088616),(1000,140202162405542),(1001,1002769818758124531896023425045),(1002,98966181159044),(1005,70125556800991177997615241),(1006,136903493550278),(1007,1468225711097044998),(1008,47830903455763),(1009,222656809050118),(1010,139104932790465),(1012,17181909208),(1048,463924093772251215),(1049,69827377741886),(1050,123315045791160495952724012),(1051,68725181653069),(1052,21103786617748996635670169237431427104),(1053,8117540287063797563573),(1054,51682885394454),(1055,8191286718314249928849),(1056,50583374045204),(1057,123709488226454),(1058,972894631594729605),(1059,972894630654484501),(1060,1157562001754161216),(1061,127005741097110),(1062,53329065590801),(1063,8486515701484524347494),(1064,8892402614600339923113),(1065,17114521813),(1066,8560226107788530851973),(1067,104465953792135),(1068,4686036006805034360880),(1069,29140346839060),(1070,175375997321260),(1071,4464621033075656753200),(1072,140200081932438),(1073,140200082030742),(1074,1080933737946734654),(1075,140200686035079),(1076,468430990793383983),(1078,127008023158934),(1079,1085463728806428817),(1080,572017632124526614),(1081,118210855846020),(1082,9445881522748867313852),(1083,55615273684231603673088087),(1084,122060287959175),(1085,9408979022453115945148),(1086,3837386676580475330592),(1087,9445854494552758124704),(1088,563017030140936269),(1089,1153060609002799292),(1090,3320765255823988736044),(1091,9408965510004764786860),(1092,70125667490454022611173508),(1093,1044936280432255109),(1094,4612194960923569856553),(1096,1148519071996018838),(1097,972894630655205523),(1098,59927746158624),(1099,105015844151461),(1100,12013584516),(1101,1148550411030372404),(1102,17114325164),(1104,534855083744526913508417003618),(1105,1004372544281518183),(1106,69825498669118),(1107,116010826121366),(1108,1085473624411127944),(1109,76473450434700799750308045),(1110,132506655146191),(1111,46733808001044),(1112,1144045712428294318),(1113,572025875709927444),(1114,4612190474917672034345),(1115,117112082432093),(1116,136904768659640),(1117,118761551708308),(1118,9408924972660920426672),(1119,70125667413847194112098324),(1120,1135045109840847052),(1121,69827377725500),(1122,8892402627796425637969),(1123,136903694680233),(1124,9482747966750613733440),(1125,572025878327337013),(1126,127558517170340),(1127,117112150016204),(1129,563003285440143392),(1130,563000534983155732),(1131,136904768684213),(1133,572010484829143110),(1135,1126026914731540658),(1136,77077212210552893074104390),(1137,33854018585810625662386222),(1138,122106193763014764986277920),(1140,3320765255821304053764),(1141,1008875041846894612),(1142,288265014660677676),(1143,76171329727821077353693380),(1144,139100905971886),(1145,98834371735454046510235724),(1147,10134536324),(1148,136901345706132),(1149,8892375605646690926742),(1150,140204712779969),(1152,9002880403865561612461),(1153,81919790981188),(1154,1098979476296089748),(1155,9445881515601102094555),(1156,1085491219885859022),(1157,8560262142083107790981),(1158,16711950529),(1159,405366852517666820),(1160,123710025187532),(1161,69827377856604),(1162,508942496047636512),(1163,1121526065158439108),(1164,42540468498608802787177069223349813432),(1165,106115557081140),(1166,414377898519330836),(1167,563000536660975669),(1168,9003029039148019703963),(1169,9445818464106941382829),(1170,508963935249285137),(1171,1153059510028140760),(1172,1153058409375523029),(1173,136903627645106),(1174,563003284097843253),(1176,4612194960922965778464),(1178,563017031214440493),(1179,16711622708),(1180,140754200363060),(1181,9003029041897000100018),(1182,314473646348514927369418973228),(1183,139101174472756),(1184,68727664648261),(1185,4132561614353581309996),(1186,117110136447109),(1187,1098981675520925860),(1188,604184562976222497390690885782),(1189,140753663271088),(1190,138001461330070),(1191,53332488618001),(1192,50583239565348),(1193,67623992074260),(1194,563003285440167968),(1195,563009333223923732),(1196,10804690952),(1197,2576175541549842782730036271595564),(1198,68725651431484),(1200,1157562001888608368),(1201,382843355278901268),(1202,46732801212424),(1203,1099010815733375172),(1204,8892402629997261094961),(1205,46732801359908),(1206,12885696545),(1208,69827377741871),(1209,572024227247915055),(1210,53329065574417),(1211,105559626006548),(1213,123709890928849),(1214,1135030266232520913),(1215,77380661434356521609183406),(1216,563003285574426677),(1217,122606351818844),(1218,563003286044188704),(1219,1148555359906652350),(1220,238718270792957957),(1221,1121518367436087494),(1222,1126004373065261210),(1223,9445881515601102069975),(1224,1153061709319880894),(1225,1044959372659425413),(1226,73752592545788292178264270),(1227,53330676514864),(1228,572010485164728352),(1229,140204511707358),(1230,15101255893),(1231,103915861745684),(1232,572010484829044787),(1233,77380144799411771899838671),(1234,9298280541412520460436),(1235,8191210135129613820046),(1238,140203706269883),(1239,53332153114677),(1240,999887088206897294),(1241,9335174030110903140520),(1242,604186074354929992805298602025),(1243,9335097456271780651216),(1244,508960090381090833),(1245,623995531359238163929329189012),(1246,828761849185075333),(1247,138551351550127),(1248,999917328065257639),(1249,999917878961553540),(1250,1153054011731288209),(1251,139103053717710),(1252,1067415241476603952),(1253,47834460618805),(1254,9445818464106941358256),(1255,16711950520),(1256,495453140528291910),(1257,4058752127208035762198),(1258,1153027619828441233),(1259,563003285440004149),(1261,572024230469492830),(1262,1153058408905744568),(1263,16711688304),(1264,136904701427878),(1265,127008694296791),(1266,118761685827731),(1267,1148555359034204353),(1268,38388006882170751916015677),(1269,15032918049),(1270,292768064733552672),(1272,1144046262788087982),(1273,68725651234869),(1274,8322211925),(1275,504463086280081412),(1276,121508518387858),(1278,9408924972110560370878),(1279,69827377872990),(1280,1148557009375371469),(1281,4612194960922965811241),(1282,4706091024653815642875910005530632),(1283,127558852821127),(1284,8560262142083846406279),(1285,136904701575352),(1286,132504104681649),(1287,8560307184677793996933),(1288,855785087692963860),(1289,29319956398883712532529156),(1290,1040435979876712623),(1291,1148524020201046182),(1293,12953526324),(1294,1153060609606951100),(1295,8855473099851636269140),(1296,549493036447866899),(1297,572025879736934494),(1300,9408852906269715513494),(1302,1040432680938946695),(1303,121501739794485),(1304,131403989008559),(1305,9445881522744840306863),(1307,4686017992406793510960),(1311,9445881522745175900341),(1313,9445746381770670342316),(1314,140204444623032),(1315,12483657775),(1316,14228299911),(1317,136901949825159),(1318,1139534415213011092),(1322,140203907670185),(1326,69827377872958),(1327,972891881875767367),(1328,1153061708514443436),(1331,508963935249268753),(1335,103908211294240),(1336,9002857885867424759941),(1338,382843355748802580),(1339,31131979875570177766735876),(1343,1837530776884428881),(1345,4575283472122610548780),(1346,118210453504178),(1349,53332421550148),(1352,1148557009375387838),(1354,4575080794195117850668),(1355,4575067281746565644332),(1356,140204712845505),(1359,88253540411943916274876420),(1361,508960090381459488),(1362,69827176046639),(1364,5111781310923520682971924176175264),(1365,1139531666433941652),(1369,140204713058526),(1370,4132476041012858945552),(1371,127008492937429),(1375,1148557009375445182),(1377,68725651152941),(1378,68725651284027),(1379,468430992672219143),(1380,46731995906053),(1383,139101174407316),(1384,140754603188439),(1385,1135029716073300092),(1387,139101174407332),(1391,9664471073),(1392,69825297129531),(1397,140203907670231),(1399,572024229395554336),(1400,572025876515348512),(1402,5172638446277990141194655717916862),(1403,117110136283270),(1405,118210252128422),(1406,69826370846779),(1407,563003285574426692),(1409,508966138500735024),(1410,68725584339004),(1411,140203907670182),(1412,1819489987478298665),(1414,1085495069049110703),(1415,567488191557648428),(1416,1148548762098712766),(1419,1148550411030372524),(1422,138553499295951),(1424,9445881522748867199196),(1425,1824027674583752780),(1426,1783495277937418316),(1428,140202162454706),(1429,119861197504711),(1431,118211795656837),(1433,1044953874564259973),(1435,8560262141533486194824),(1440,8523395679932774531204),(1441,140202162454709),(1443,9445881521099398430892),(1445,1148554810352271576),(1448,200665972908036),(1452,468430992672694351),(1453,7674638256168252850309),(1454,382851049645481989),(1455,5172564151737207253092909745405990),(1456,563017030878896181),(1462,9445872513900344737965),(1466,120960574963860),(1467,140203303690415),(1469,136905037242564),(1470,10134634628),(1471,1237124),(1472,959367887847833733),(1473,123709823819924),(1475,136904701427847),(1476,8486358059002610696360),(1477,35736879530001),(1481,16711852216),(1482,14765711573),(1483,1121530463204860088),(1484,16711868600),(1485,9445881505702410076332),(1486,7121298999747664085137),(1487,9408965514402811355326),(1488,123709823819986),(1490,563000535318634528),(1491,9445818456959444770976),(1493,1126036811544150194),(1495,53330676203540),(1496,17181909217),(1497,9445881516150320775343),(1498,9445818456959444811991),(1501,1148545463832297679),(1504,1153060609606951132),(1505,9445881516150522241214),(1506,8560239617486827618436),(1507,12953329760),(1509,1153061708514320574),(1510,1076464776895651990),(1511,1787953244006555652),(1512,129757943079076),(1513,15101255815),(1514,1148554810553671896),(1516,4685981960860659482665),(1517,436884902143926289),(1520,140754200355032),(1522,999917878962176135),(1525,1139543212446990500),(1526,12080816263),(1527,139102651064525),(1528,16174915748),(1530,572025879736934462),(1532,77380144857966262831538351),(1533,118761551200403),(1538,140202699505868),(1539,4169459613797343305769),(1542,9445881516150992003248),(1545,103908211408928),(1547,132505581297871),(1549,120411020517526),(1550,999919528296767638),(1557,140204713058524),(1562,9335178535360133562461),(1563,101167217803412),(1564,3763397025106856566790),(1566,12148088980),(1570,73753182904654541010337960),(1572,88859885128367218314510342),(1573,15503769769),(1574,139103322218702),(1575,563003285440069692),(1577,15101280465),(1579,563009331411722260),(1581,131957436235919),(1583,572010484829167638),(1584,72846562344937562689806512),(1586,129757941899301),(1587,4686036006804967399511),(1588,121504558719036),(1590,53332622835729),(1592,122060220809414),(1595,14430150804),(1597,1837521980522930254),(1601,1004372544080191591),(1602,9408961008055076266168),(1603,572025879535558743),(1609,8744801644812892143752),(1614,508960089911697440),(1618,12839492372788973043793),(1619,572010485164728385),(1627,4685981960860726591535),(1629,31133160660864922755940356),(1630,631424986754742959875395158166),(1631,17114587340),(1632,1148538315932745878),(1633,34156250045217882449068076),(1635,563017029335531597),(1636,722988416932649641539545645060),(1638,508963937866604583),(1641,38386900045993434027507756),(1642,140204712927454),(1644,1022438075987951764),(1645,53332622811168),(1647,9482747966750479745108),(1650,15973802199),(1652,3136216737647807332357),(1653,15973802153),(1655,8892402627796626940069),(1657,2140029502325107515398),(1659,572017632325853246),(1661,495453140528029734),(1662,122060287959187),(1664,14227513365),(1666,105565801316527),(1667,17114603644),(1671,1148555359906676908),(1673,563003285440184340),(1674,572025878663061566),(1677,1099010816069091524),(1678,4169459613798484017169),(1684,1842007985816510510),(1685,134702926594214),(1686,563003285440045109),(1687,38386973868998523199995908),(1688,53330676531248),(1689,122060287959238),(1690,3837161484502867968005),(1693,161082346160172),(1694,68726725238869),(1699,69827377856572),(1700,116004651442196),(1701,16711950505),(1703,572010485164728400),(1704,46733808074805),(1705,508942496182009897),(1707,563003285440184373),(1708,68723436593188),(1709,572024229798330447),(1710,572024229798355023),(1711,68725584339012),(1712,4132561606655657492524),(1713,69826370871355),(1715,8302034753247350358161),(1716,3837206520499544596488),(1717,468400752277356551),(1720,224855966539780),(1721,68726724976693),(1723,104465752727702),(1728,12416524352),(1729,105007723020320),(1730,1010196855158192875277879296077),(1731,1819524072808636460),(1734,554003234286264358),(1736,2140029502325107499012),(1737,468430992672546863),(1738,563017030140862524),(1739,9445746397716005191873),(1742,47831507435527),(1743,3837242549296160636935),(1744,68726725025851),(1745,468412297619251205),(1747,17114833121),(1748,1000293939306616954217832980500),(1752,15089900570890291265540),(1753,4612194982365254754352),(1754,468400752277233669),(1756,97867676172414),(1757,441403896880578610),(1759,572025877991931983),(1760,3837386691973973352455),(1762,37782363340203724858834988),(1763,1567320846489067599),(1764,3837206520499544596516),(1768,292763115857453076),(1770,82471828324404),(1776,62126769537041),(1777,4021858607171692167176),(1778,127558516908165),(1780,69825297096763),(1783,140203907670214),(1784,139104395755684),(1785,1139547610023633080),(1787,68726725247027),(1789,77380587593326033843429396),(1791,1148557009375445188),(1792,1157564208629153856),(1793,572024230469156911),(1795,9445881521099398504638),(1796,4058752127206894723113),(1798,2662693),(1799,161083554308100),(1801,1099010816069132484),(1805,108307600080949),(1808,10805051408),(1809,1157565304919687264),(1811,563000534983155748),(1816,132504305901737),(1818,9664208929),(1819,563009333223759925),(1822,67623992074276),(1823,572019281995980887),(1825,88253983147315782721110020),(1827,37783101322570959925256240),(1834,4575080795294830805029),(1838,1148557009375568103),(1855,1071984270166843558),(1856,9445881522748867059900),(1859,25692699171557777468342276)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2613987 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd14308847b0211 0x95c12c83d307aa 0x1f1c2df82b9170e 0x7760c8819313e2) (w 0x142c30a86a506de 0x2f84051854d1416 0x202406486bc84b3 0x9661d282588527)) (q (w 0x1a9412c81dd1889 0x2f8428586150526 0x28c044854d1416 0x76a0eecbe10a62) (w 0xb2414989f10d4a 0x13c19b833f001a 0x18540ee825d13c2 0x153404480a30a16))) (q (q (w 0x23ba0edca0b17c2 0x153428586151926 0x2dec0db813d004a 0x20220eec66b0146) (w 0x2aa064c0c90d4a 0x105c5d5847d018e 0xcfc1a9800d071e 0x97412b833b066e)) (q (w 0x76c29b853502b2 0x2f8450580c903ba 0x2ae051854d0a16 0x2ac063c4630f75) (w 0x26ca055c00902ae 0x11e45a040c98146 0x1444018824501aa 0x18540c98585122e)))) (q (q (q (w 0xc628585530a9a 0x160c118893b071d 0xcbc0188c45032e 0x142c2a68b0d0146) (w 0xc630a80c70192 0x3e432582c50539 0x24820abc2310a46 0x14bc084800d141e)) (q (w 0x55c1c783cd07a2 0x14dc29a811304ba 0x148c2c185d50462 0x142c5868c45032e) (w 0xcec3fe41098146 0x161448b832b1396 0x20245f08a0b0212 0x1534064850b0062))) (q (q (w 0x1c9405187b30112 0x2072018c615018e 0xc43e182a918d2 0x32406387250fde) (w 0x185404480ab0aa6 0x2405187b30a16 0x25c50383048013 0x2413b8ceb0622)) (q (w 0x2630a850b0a9a 0x1eda018cb230299 0x3540d840898b9e 0x340ac88a6812f) (w 0x12bc0aa4097812e 0x103422a842c8147 0x77c1be40ab8c2e 0x2352063c37b0a76))))) (q (q (q (q (w 0x29624582a9014a 0x412064c68f1641 0x9a082c07b05f2 0x134063402798a6) (w 0x6bc03a40c78086 0x1fb203ac08d010e 0x15da043c7eb005e 0x10640a2408d8b3e)) (q (w 0x359c71a41098676 0xfb45f841138216 0x17020a2c3f3066e 0x43c3d089c510de) (w 0x12c1af414d8216 0x2426289068097 0x55e55285d082ab 0xeaa0acc69b0fd1))) (q (q (w 0x100c00d41af89ae 0x6c653887b28037 0x22aa0edc5551179 0x2fe434341dd87ee) (w 0x137c53041df8b62 0x96615488d4848b 0x1eca12ec2b7190d 0x1214277422f845e)) (q (w 0xa7634b8bca8527 0x1c7a15cc7710f65 0xe541c342bf85ee 0x55e2d081568593) (w 0xa6c1528225074d 0x68c51b42ef8c6e 0x2d840cd8e3c85f3 0x66e1538895061a)))) (q (q (q (w 0x1eca09bc1370f65 0x9443d9412d825a 0x93e12787b284a3 0x1eca15dc2bb0f65) (w 0x92c3d9425384a6 0x30e11b80c28497 0x1eca182c6230f65 0x3043d940bf817e)) (q (w 0x91e12387b28183 0x1eca188c6190f65 0x18943d9431d8c3e 0x9e613c87b2868b) (w 0x1eca098c1310f65 0x8ac3d9426f84de 0x4ce09987b28457 0x1eca09cc1390f65))) (q (q (w 0x8dc140413b8276 0x4f611b813c8503 0x1eca162c2370589 0xb043d942498492) (w 0xd4e4a387b28583 0x1eca1b0c9050f65 0x26ec3d9436f91f2 0xe8e47887b286fb)) (q (w 0x1eca1d2ca3f0f65 0x26f43d941d583aa 0xeae56787b2874f 0x1eca1eacad70f65) (w 0x2bdc3d943dd908a 0x104e4ea87b287db 0x1eca20bca4b0f65 0x8dc5e2444b9686)))))) (q (q (q (q (q (w 0x11e659787b288ab 0x1eca23dcc3d0f65 0x25143d9447d986e 0x131611b8d048927) (w 0x1eca26bcd770f65 0x212c3d9428f851e 0x6a60d487b28a5f 0x1eca25fc4bf0f65)) (q (w 0x9ec3d945319bca 0x14e11b805284f7 0xb0a252c4a50f65 0x8dc3ea42c3846e) (w 0x14ee41d87b28a6b 0x6d22a6c8930f65 0x219c3d941b5846e 0xb5e16b87b28aa7))) (q (q (w 0x1eca1a1c2370685 0xa643d94297852e 0xd7611b835c8533 0x1eca2c8c23717d9) (w 0x86c3d945959702 0x16ae3a987b28437 0x1f6a2dfc2370f9d 0x235c3d945cf846e)) (q (w 0x8de11b88888bb3 0x258a30cc9010f65 0x1ffa00ac0150026 0xa1a30fc8030012) (w 0xef439c42878a16 0x188e31b86771066 0x189605d8ce90481 0x952314c1230481)))) (q (q (q (w 0x2622325ca1b05c6 0x58c2bb464d816a 0x147c12d88428cd7 0xbc405425b8c5e) (w 0x28c42de461f8c3e 0x103431089948cfb 0x8c006467f88a2 0x4245c184110b22)) (q (w 0x2fc408e41099742 0x1ac622b8795004a 0x3843648cdb0e9d 0x7b429246bf816a) (w 0x204237dc4390df6 0x1c46402881b133a 0x7b43f5899d0a49 0x202436e87fc8e4b))) (q (q (w 0x1f0a388c7110e4a 0x1eea37dc7110df6 0x1e7a388c7c303da 0x9ac132815b02ea) (w 0x314c1c783570c1e 0x30742268449001a 0x115c5e9884319fa 0x21c3f784cd01ba)) (q (w 0x1bec20d87c30e22 0x5d616581bf059e 0x34ca0dfc5bb19c9 0x16ee266835708ae) (w 0x378a37dc3390f81 0x160c68d47118246 0x1cac3c54725866e 0x98630982608e73))))) (q (q (q (q (w 0x2d842bec39d0af9 0x22123a9c2a90cb2 0x4cc289477195de 0x824190478b8ad2) (w 0x122c71b42098d3e 0x26440e885e48f2b 0x1e5e29182688bcb 0x62e0c5857d1ae5)) (q (w 0x17ac3d283d918d9 0x195a2bec56f138a 0x42c025479f8be6 0x253c3cd404b89e6) (w 0xfe41fe87bb0f47 0x158419d837507b2 0x28446f43758902 0x12a420784751176))) (q (q (w 0x2c741af87af083a 0xdd43108439000a 0x11b409e40a189c6 0x306c54284a904e6) (w 0x144c306802d0a6a 0x19c448985730a1e 0x1ed427184810c42 0x158463b80ad0de6)) (q (w 0xcec60b89c70f86 0x43c10e879a8f67 0x1f1434f88bf0216 0x23543da829f0f66) (w 0xcec4e387c30de6 0x2b460b84810ac2 0xee41c7421d98ee 0x1ece60b833b17de)))) (q (q (q (w 0x2843dc83570439 0x127c23440a186ea 0x1f1e05087ba843b 0x1e623e4c4f90205) (w 0x256428147998a16 0x2b402a83f90f92 0x345fd809f013a 0x1e641af83d10752)) (q (w 0x1f1c3c88419093a 0x173c45d479986ea 0x1e6419d806b0046 0x173e2b087c70f22) (w 0x173c3ccc99d0f75 0x24a43e040a18142 0xb41bf85130bba 0x31dc2b0833b0046))) (q (q (w 0x173c29a84488b9f 0x4f229ac40d18ee 0x2f54318846d028a 0x943e08bf10ac2) (w 0x12a44be8bf106fe 0xd5c3d9853508e6 0x158419d8621133a 0xd7a0a2c0a106ea)) (q (w 0x1f0220ec389083a 0x1abc33040a18142 0x160435185e288db 0xda41e7846d163a) (w 0x28400483c506be 0x158419d8375028a 0x1c943c884a88143 0xe7c11b860b00ce))))))) (q (q (q (q (q (q (w 0x1c2c8835d1176 0x158419d86210142 0x104450780c28143 0x284216842f0c16) (w 0x2862b0833b0c42 0x115400683eb0485 0x158419d8411071e 0xe3c1f58a08828b)) (q (w 0x2842a6800c846f 0xfcc02342438676 0x182c1ee4237846e 0x8dc121435d8a62) (w 0x1584050835d0676 0xf6402587ba846f 0x11dc2408419071a 0x345f2850b008e))) (q (q (w 0x11cc2a6856106ba 0x103c19d80a10a76 0x42c081404b846e 0x154021804101de) (w 0x22ec056804b06f6 0x103c29d847708e6 0x15341ae8237001a 0x10619d85610142)) (q (w 0x13cc085832912d9 0x9242f085dd0f76 0x104466850f048e 0x14ec240804707b2) (w 0x1064207800d1176 0x2842a6835d046e 0x1062b0833b0c42 0x1e6a023c3fd15bd)))) (q (q (q (w 0x2b43d880ef00c2 0x11c240840f16ea 0xe3c1ec83fd0f46 0x312a023c3eb07e6) (w 0x12e023804106ce 0x13c408583290299 0x19c41f583d90662 0x18dc5b085dd0bc2)) (q (w 0x2862b98d47053e 0x8de2be8dbf13d1 0x8dc25a82730fd9 0x2b4050823f0bf2) (w 0x1204246848516ea 0x12c4898d4716c2 0x4cc090804108a6 0x17842b98637008e))) (q (q (w 0xada050c5dd0bae 0x43c05687a91166 0x321c24084f119b2 0x35643dc8d4f096a) (w 0x158431080a10a1e 0xcec1fe83d908a6 0x4cc09080410096 0x2b445b40a1808e)) (q (w 0xaa437982379c4e 0xcec2b08d810487 0x91e02381330242 0x902121c33b0485) (w 0xbac1e04237846e 0x8dc14f87b50d3e 0x4cc09085610486 0x91c05087c5008e))))) (q (q (q (q (w 0x12b456f84f08143 0x12043d142378d0a 0x9262d387b8848f 0x1bcc27882730299) (w 0x91c5ba80ad0492 0x17740c3823704de 0x144c30285e10bae 0xf642b080a1119a)) (q (w 0x11c1b983eb07fa 0x104229804b0676 0x1408787a48097 0x52428740a18bfe) (w 0x18842c08df10f16 0x12043e185610676 0x28402383d909e6 0x10422983fd0096))) (q (q (w 0xfcc1f588cf0f76 0x1eea023c04108ba 0x343a025c04108ba 0x2862d78379079a) (w 0x52638f85d5130d 0xde4022804304d5 0x26b404081968087 0x2062d784e107ae)) (q (w 0x144a027c04f0b11 0x1a320a6c5850272 0x22745a382378baa 0x126a123c7d9197e) (w 0x1a4461585e307a6 0xcec2c08a011bfe 0x103c0a243298ac2 0x221c162898c828b)))) (q (q (q (w 0x191c2398477162e 0x2dfc2a442c5913a 0x158417382731116 0xb9e10c833b1c62) (w 0x114c198c0050f71 0x22c41bc435d8082 0x17b42f18179040a 0x5dc13141798d76)) (q (w 0x15c509416d82da 0x4427783b3156a 0x28c1b884f301da 0xe3c1c887b912da) (w 0x5bc2f380cb0b5e 0x5e444e82c502da 0x384c289860d0242 0x15842e186210a1e))) (q (q (w 0x1204023845d08a6 0x12c1ae833b1c62 0x46020846105ce 0x88c11d877b0f69) (w 0x230428686210c22 0x442c184270242 0x10422e835d05ce 0x204465387f680af)) (q (w 0x2841b5808082db 0x28630282c5071e 0x2844b6824909dd 0x15c466848108a6) (w 0xb9c1ae80110b06 0x1042b0833b1c62 0x343a008c04b008e 0xb141c785af09c2)))))) (q (q (q (q (q (w 0x120448987c50c0a 0x144c2b985850f86 0xcec5f88df1119a 0x117458e40578ac2) (w 0x97c4a440a18082 0x142c0a388df04ae 0xe3c1af84750f72 0x109c02587c50142)) (q (w 0xcec0128379083a 0x10422980470ac2 0x4402b813d000e 0x21343d640a18c42) (w 0x32c07f86550fae 0x143c13285730bbe 0x2c4414086090c6a 0xf3458b8a610d1a))) (q (q (w 0x2274162838f079e 0x941bc841d0142 0xcec310813d000e 0x12c02384530ac2) (w 0x6d402084610902 0x2e22050c01100ae 0x3fe34f86810502 0x3fc0a3cb1d0b81)) (q (w 0x33bc28785ed0c1a 0x64434185850356 0x158419d86210142 0x104230804708ba) (w 0x114c198801100ae 0x74c0a340118082 0x244c2b985ed0bc6 0x1f14240816d0902)))) (q (q (q (w 0x165c4b440578d76 0x10cc09f852902ca 0x141c2a28b7f0a46 0x143c090813b0f9a) (w 0x16046f88005057a 0x1c8c080847b00ae 0x118422985c30c42 0x10ac025804708ba)) (q (w 0x1584008814d0082 0xc6447040578676 0x1ec42778545095a 0x120432a896d0f7a) (w 0xe5c25789428143 0x13cc2778ba50766 0x2843da84810222 0x22743dc87c30b86))) (q (q (w 0x1c8c19d8561029a 0x404215847b08a6 0xca402580110b86 0x46020804700ae) (w 0x269a02bc7350f69 0x341d483d101a6 0xbdc52a805706be 0xf4471089b080af)) (q (w 0xe3c4ba800d0752 0x18340a48247009e 0x1ebc46685130c0a 0xcec3798057027a) (w 0x2b402584530ac2 0x15e17b86710082 0x15c02383290f85 0x11fc07c888680af))))) (q (q (q (q (w 0xe3a050c64709b2 0x28402380570102 0x15e00880410852 0xd0c0b7809d16f9) (w 0x188402b872517e2 0xbdc00880470676 0xea42d78b1080af 0x2fc44668379071e)) (q (w 0x1c01680230f5e 0x158419d80a100ae 0x10a4008804708a6 0x17b202bc2f70082) (w 0x18340d58cef01fe 0x1a0c2c2850f0a26 0xcec31081911c62 0x11c02084610ac2))) (q (q (w 0x13c021405780ae 0x2064d0823e8087 0x1e5a050c7b9068e 0x2841bc817b02e2) (w 0x114c0568047013a 0x15c3e281210082 0x143c2c2813d0096 0x1584466802d0676)) (q (w 0x2334016800d0c42 0x22a43f6409d8ac2 0xd1c04088110486 0x2740a8806706f2) (w 0x1f142c08585027a 0x23342878121005a 0x11c2b0833b0c42 0x15c21480ad0096)))) (q (q (q (w 0x1ee2040c04108a6 0x4f204ec04108a6 0xb2c0658cef02de 0x19d433c883d0b2e) (w 0x8fc2f9809d096a 0x20405680470ac2 0x15c3e2802d0242 0x22cc12e402d8096)) (q (w 0x35cc3e287bd1226 0x342918042813b 0x1f0c04e87b88087 0xb46f885130ae6) (w 0x2b402b80810a16 0x10422985610676 0x382438a402d8096 0x12341568387056e))) (q (q (w 0x244c6a38545090a 0x204440587cd1ae6 0xf3c68787c511b6 0x941bc83470752) (w 0x16141d788ad000e 0x51409a85730b02 0x1c943038401119e 0x33645ba88cd0a1e)) (q (w 0x158419d8621005a 0x12c023804108a6 0x1044021402d8022 0x11c66c8b750a62) (w 0xcec2b0814d0022 0x10a008c02d0456 0x8ac00880bf0182 0xcec023802d029a)))))))) (q (q (q (q (q (q (q (w 0x227434340118ac2 0x4423087c0805b 0x2fc00640118082 0x114c1ac8c7708f2) (w 0x38c1014041881a 0x10fa021c76b040e 0x12cc2cd834913a2 0x12d42cc8870808f)) (q (w 0x1f4011802880af 0x20634e8bc28053 0x24e049873305a1 0x12140cf8af10ee1) (w 0x4444b9830d091a 0x18dc15488c316c2 0x28662984fa813b 0xc4a060c03f19e5))) (q (q (w 0x132c59040f98542 0x258a07fc61b0d26 0x143c288832b0242 0x2b412741458172) (w 0x55c6668d8c828f 0x27b418441498b32 0x17bc3a1877882db 0x5be57e86770e16)) (q (w 0x5c655281c11b19 0x1c4c0bbc5a514b9 0x35c22741799b0e 0xe4c32f40d7882a) (w 0x240c129417b884a 0x6e00d89f4833f 0x1e720dac5991071 0x1ab422b83f118a6)))) (q (q (q (w 0x159419d85be83a7 0x11744168d4b04f6 0xbc403849f000a 0x74e0e986ad1026) (w 0x312102c06f101d 0x19a2014c09f0052 0x27e320897f098a 0x334a103c2710d55)) (q (w 0x288c1ca8d63059e 0x18dc49a859917ea 0x168c25d83ba8447 0x36843c94243876a) (w 0x92625f87b0848f 0x1f0a127c48b12ad 0xbc40942538e62 0x2a43f94257900e))) (q (q (w 0x6961ab81a48153 0x81a12ec1111825 0x4cc3d8425f8286 0x361c47286288267) (w 0x301c1ed874b0616 0x7d42a184890906 0x9ee05c85990222 0x1992150cdf30111)) (q (w 0x1ec215bc6410d26 0x2bfc4fa4187830e 0xb4646387b0858b 0x5a173c547002d) (w 0x150400b43198a8a 0x1a6c1918b9e8653 0xd0e2b387b08647 0x2bf20c1c1830f61))))) (q (q (q (q (w 0x7ac38a4359850a 0x34a4184830d059a 0xef4108435d8b8a 0xd7e0ba8e028423) (w 0x2e221b3c3970ccd 0xda611581b1137e 0x135c024c07b0091 0x36e426982f7020e)) (q (w 0x19c4085822b1c6a 0x87a1b9c1110f76 0x316c37d8b5b0926 0x26b434e869909ee) (w 0xbc6269819705e2 0x125c1c780fb107d 0x4dc1b786fb093a 0x27e408240fb8326))) (q (q (w 0x21043db4105832a 0xbc407d80ad07da 0xbdc2698481020a 0xda207dc00d0f72) (w 0xc4449b8c850122 0x1ee417d87b70df6 0x41622e81128123 0x34c00680fb0122)) (q (w 0xbdc6d380dd01b2 0xdcc3dd8e3509a6 0x1c8c08582fb0222 0x3ee18883608123) (w 0xd4a089c72302b5 0x1cc1a2808b112e 0x1344266838f0672 0x36400582950206)))) (q (q (q (w 0x2e03b82ed0a46 0xe2c03a804504cd 0x364003822b0016 0x6e4045400b80ee) (w 0x1dc1fd800b035a 0x148c4f5810b1c6a 0x1f1443287bc8017 0x27746f986af0f86)) (q (w 0x2c3e080fb1492 0x28b44f580910596 0x36412a80d90456 0x341f683a68017) (w 0x95406e80d30672 0x1ce00589eb0456 0x1d63dc80050671 0xc741d1813906a5))) (q (q (w 0x2fd442887be8117 0x14bc10687bd07f6 0x1f0c52e85970226 0xbcc16585ab0116) (w 0xfb41be408b8a46 0x3ee19c8075068a 0x1cc07d80dd0115 0xbec1158e350f8a)) (q (w 0x1ce00589eb0122 0x8c04783ff0f7d 0x6a40e88bf500e2 0xda44df82cb0a46) (w 0x1ef417d822b0362 0x99c0ea815a80e3 0x1c43e1408b8456 0x22c47b83110012)))))) (q (q (q (q (q (w 0x1c61508d4b0012 0x37422c84fd0115 0x2471a87c500e2 0x27ac00580730f82) (w 0x19aa005c0910216 0x28dc6b182cf05fe 0x1ef42cc8bf513b6 0x151c0fa88590e46)) (q (w 0x1f1431b826f0f62 0x2c49b87c10122 0x230c24082dc80e3 0xe0c25e40739c6a) (w 0x16942d182471ac2 0x5e433b88330ede 0x1cc15182ab05fe 0x1ef2039c4390c6e))) (q (q (w 0x1c4039808b8e46 0x27ac088899d0f6e 0x1efa038c0910f8a 0x22c2a282230096) (w 0x1ec403887b90672 0x1f144f5811104de 0x2c49b87c10122 0x9ac02481068097)) (q (w 0xa4081404981ba 0x128424c838f00fa 0x267406e829905ba 0x9bc26680490a46) (w 0x42c28d83fb0456 0x12c3e180751c6a 0x2c49b87c113d6 0x1c8c40a400b8116)))) (q (q (q (w 0x12623784bc8053 0xe9443a81b706a5 0xc74349862f113a 0x313c14f819e8097) (w 0x15bc3d840718916 0x1f611a80f680e7 0x187a045c69902a9 0x1d844fa408f857a)) (q (w 0x3de22e87728123 0x32207dc3050c31 0xba410440c98c26 0x44e4c289f48207) (w 0x269209bc0110949 0x8ac10d41558022 0x64e2a1878082f3 0x2bd20cac69d06ed))) (q (q (w 0x156c4fa41a98012 0x5c60e28170835b 0x25a046c5a10119 0x18dc4b9409781aa) (w 0x6e634885e48363 0x21da104c3490485 0x2dc00a420d8a82 0x42622e8108802b)) (q (w 0x1ec210dc56d0f61 0x83c3d8420b8416 0x4b609687b0841f 0x1ec2100c2010f61) (w 0x8643d84217842e 0x8d62a887b08433 0x1ec2121c5690f61 0x9dc3d842478aae))))) (q (q (q (q (w 0x9de13f87b084ab 0x1ec2139c2730f61 0x1b43d8427984f2 0x19e03387b080db) (w 0x1ec2098c1310f61 0x52c3d8426f84de 0x54e0a987b08297 0x1ec2097c12f0f61)) (q (w 0x1ac3d84135826a 0x5460a887b080d7 0x1ec20bfc17f0f61 0x5740ad4185830a) (w 0x4f60ae813c82b7 0xa0210fc15d043d 0x1c446a3415d82ba 0x4cc28a427f855a))) (q (q (w 0x6dc09e4281860a 0x14e20dbc5150a1e 0x9cc134429582a6 0xb7617182a182a6) (w 0xba610c8273064d 0x15cc176c6210a2d 0x22cc47642f18242 0xecc0b186b885e7)) (q (w 0x4c11f416389e6 0x3a1a17fc0b501d6 0xe6419943118bf2 0x1d9436743458846) (w 0xd8c22443498fc6 0x176c3f64363889e 0xda63df89df0fee 0x221213cc2790641)))) (q (q (q (w 0x123425b84e502ae 0x9cc50b436f8c6e 0x1dc0ad437382a6 0xbb666c82ec80ef) (w 0x10e40298005011d 0x356400c823c86eb 0x1c2c00cc2a5044a 0xf407543778dee)) (q (w 0x443fe43798072 0x2e463b87fc86f7 0x56c131437d815a 0x4d44c94383937e) (w 0x205a1c5c2350a16 0x954318438d8022 0x21243f443938686 0xe9630581b6873f))) (q (q (w 0x9a413386450309 0xed60a581968753 0x11f21ddc3430c59 0xa9418943bd8266) (w 0x356439083868627 0x60a1e0c5770aea 0x19e0a880670752 0x5fe13181d102fd)) (q (w 0xe4a0bbc2cf02ed 0x34d20c1c61708c2 0x1b3c6d4439380be 0xea60fa85430726) (w 0xe3216dc4b505b5 0x9e21c6c8150a82 0x56a13cc21905d6 0x84c0f7830f009a))))))) (q (q (q (q (q (q (w 0xc840818219141a 0x52c0bc404d85ca 0x77a081c2bb1236 0x3a0433283a30742) (w 0x5e618e86410b0e 0x77e3ac845f0f69 0x268a026c2730099 0x7b43f542138992)) (q (w 0x37ec14f8e1a8577 0x17b2175c0b91106 0xc3e0398585041e 0xc8603981330a25) (w 0x17a2019c9230065 0x1da1d0c3f70b16 0x40c124407780f6 0xf162ca80d480f7))) (q (q (w 0x13fa1e6c4c71221 0xf3e22e850312f6 0x182433e43d789a6 0x9cc4f3868b06ae) (w 0xf7626582e5049a 0x1efa1f5c5610955 0x4b41a943ed8022 0x137c17b8cbc86a7)) (q (w 0x54406f85aa87ef 0xb041a940df84de 0x1faa160c31d04de 0xbdc0c443538cc6) (w 0x9bc225418989be 0x4a437c878687ff 0x1a440398020881f 0x34f405b89f68043)))) (q (q (q (w 0x227411b40b79abe 0xc840a68605048a 0x53603984df0502 0x109211bc46b1b75) (w 0x2e44a8824f062e 0x217416943178916 0xc866c1826485a7 0x1d4a208c587071d)) (q (w 0x194c371440f881e 0x62220ec485091a 0x77c3fb44278d42 0x17441d8890e8853) (w 0xec658782fd10fa 0x6220fcc1f91a39 0xec432e442b8d82 0x8f421184830db6))) (q (q (w 0x89c203876500c6 0xd42cb86e103f2 0x15c44cd8c9d002a 0x27ac3de80ef08ca) (w 0x190405c89770f7e 0x19c431384df0856 0x7e63dd87b50872 0x108c2448e0f1c85)) (q (w 0x1b8411384070eca 0x1f0a1d8c015006a 0x10b626f8d2d1566 0x10b4214c3170851) (w 0x7e60fc87bb00e6 0x2e407783b101d1 0x10b621c83b18222 0x14fc21684290301))))) (q (q (q (q (w 0x35220c0c1f90f76 0x3fc2d984810172 0x383409440ff8a3e 0x29d424781a30666) (w 0x247c62b86250482 0x1f0c0d1c0b90552 0x313207fc0ff03f3 0x1a745da81f909b6)) (q (w 0x1ed40c080ff0996 0x103c6ac40ff8f6e 0x315a0c0cb0f0c76 0x602207c3131ac2) (w 0x7f41f0840f016a 0xc240e183770e32 0xaa4088819b132e 0x1a7418782448303))) (q (q (w 0x5c3dc41fd87f2 0x203405289f4848b 0x294410430f902e 0x150440a808f811e) (w 0x916122853f061e 0x1f0a010c0210f85 0xc3e14f82a90eb2 0x1e54418839b121d)) (q (w 0x27d420181ad058a 0xc3c31285c30f72 0x11a40d1881a858b 0xc3c162808e861f) (w 0x23e07f824500e6 0x1ed404781a31a0d 0x8f41468b0e811f 0x23c3db40ff8626)))) (q (q (q (w 0x197a0d1c3ff011f 0xa7c096824b015a 0x2dc260412d9736 0xecc41b8ba502f6) (w 0x36c1b140b7930a 0x8bc1408531001a 0x36e121860d0c1e 0x1c205bc0b70efd)) (q (w 0xc140a680db0656 0x51a038c0bd0266 0x32c0a580e90746 0xb0444e889104c6) (w 0x36e137822b063a 0xf6c256812d02c5 0x1b04245877f130a 0x2c64e80db0f86))) (q (q (w 0x23c313822b04de 0x68c00b83531012 0x8440640db8b86 0x2da010c111002e) (w 0x36c08880210916 0x19c40d183531012 0x16f45884021802e 0x132c121853107d2)) (q (w 0x8ac13782630296 0x2dc0e88186816f 0x1ac13782430492 0x37c67e800d0262) (w 0x2de2e184570996 0x1444195860d033d 0x8206dc3050a26 0x1efa05bc08f016e)))))) (q (q (q (q (q (w 0x1bec01080b703fa 0x61a010c6270042 0xc3407781e100aa 0x9241de829f015a) (w 0x14fc02ac26f0266 0x2de047802113d6 0x344a038c67100e1 0x1fda06fc48b12ba)) (q (w 0x4dc05b87ef00e2 0x1c6010808f0a42 0x1c401081fd0a41 0xaf42a0880c80e3) (w 0x2c02a40b7805e 0x86010853f011e 0xef414f80ad01bd 0x1fbc3fb826f0492))) (q (q (w 0x1c40478021010e 0x1edc31380710df6 0x263c740838e8043 0x15634a88fd0c36) (w 0x2dc0b989811015 0xca440440718a82 0x7bc523408f902a 0x144c09f80c1025e)) (q (w 0x330c2b985290a4e 0x17d420289410caa 0xa94156832b0be2 0x122c06f84251a26) (w 0x15cc12787c2816f 0x484212832b0a26 0x2a643dd8253123a 0x37e01082430172)))) (q (q (q (w 0x25fc48c899f1465 0xb9434a864111fa 0x9341a883dc825b 0x37e01080df0d42) (w 0x2e405b812d0f85 0x1efc04782730486 0x37c00b880b0042 0x37c3df808f00e2)) (q (w 0x152038c0df0672 0x1c403d4055927e 0x284411e40718042 0x1c603887b680f7) (w 0xa7c08580b900f5 0xb94139804d064e 0x84038869f0432 0x1a7c13c404d8f6e))) (q (q (w 0x2ecc4e68c0480f7 0x303448d82c70b62 0x86403d893f0d3e 0x84038804d00e6) (w 0x2944fa87b88043 0x1c60a9828a809b 0x8d402640738042 0x136039830f0042)) (q (w 0x1fbc04383170fed 0x8411a8073009a 0x1054063800c809b 0xd5c0d28a29004e) (w 0x2c82013c45713c6 0x186c62683bf00fe 0x142c5dd81f90d26 0x8a40268021046a))))) (q (q (q (q (w 0x189c11a804d004e 0x6e443a404d8042 0x1ce2d486911cba 0xb403f820f0741) (w 0x54c29b86050d0a 0xb634e82470b52 0x1ee1b9860d0529 0x612043c4011aad)) (q (w 0x341b2806b0416 0x8cc28c835b0b6e 0x1ec695853d0c1a 0xb94139815306e6) (w 0x1360268021046a 0x8203dc0b9049d 0x863db804d0e46 0x79c37f80190e29))) (q (q (w 0x4444cb876b0336 0x2f3468740198552 0x2702026c19105ea 0x9a4132868d003e) (w 0xbdc06e84df009a 0x84313801f82ba 0xbc3dc864105f6 0x2de313842a809b)) (q (w 0x364c58740c785f6 0x151c173888d1016 0x207c18c880c81bf 0x48c2f7863b01be) (w 0x122c1548e270cb2 0x8433880c70f86 0x62404740c7809a 0x13436080c7102e)))) (q (q (q (w 0x1092026c2fb0c4e 0x7a047c23f18ca 0x8432086271532 0x1fb200fc02f0f72) (w 0x7c02686270856 0x33f2063c02105ce 0x19400680d706d6 0x1dc041406580d2)) (q (w 0xfdc3ad8107129a 0x26e4710406981ba 0x1f0c24580690216 0x13426f802105c6) (w 0xb9c3dc80c7003e 0x1363dd87bf0042 0x56a03bc2f700d1 0x13c346826b03b2))) (q (q (w 0x1f0c2658cd4809f 0x2e407f4083809a 0x19c41548a03111a 0x842a280830f6a) (w 0x111c51784fa8107 0x1a2c2cb845718a6 0x263c2a284cb05ca 0x84041804d0d42)) (q (w 0x42c03440838f7e 0xaa444689150596 0x207c265801f1042 0x7e0418021009a) (w 0x13400f84270fe1 0xce4026401f8106 0x18ec6ca401f803e 0x183c299404d854a))))))))) (q (q (q (q (q (q (q (q (w 0x37417b8b2910c2 0x137c3208a9902ba 0x8400f86270f86 0xd5c0438c7080d3) (w 0x1eec00f806909be 0x9e2a7802680d3 0xb9c3dc8069003e 0xb9c3dc401f8042)) (q (w 0x7e00f87be80d3 0x69c2bf87390565 0xa1434685970b9a 0x245464e830b0596) (w 0x842a389eb03ea 0x20e3dd8641003e 0x20a043cb0307c9 0x2d44545408389be))) (q (q (w 0xf6c0d38a830afe 0x1a2a063c85f0b9a 0xb2c063859715a6 0x265c6988ac9193a) (w 0x206c41086c10222 0x189c17d81f50106 0x20e01085470ce2 0x20c00f80550f69)) (q (w 0x1541aa87f680ab 0x1c8a02ac01f0106 0x2da02ac055003e 0x286c22540838c9e) (w 0xedc16c40838106 0x7c0418054816f 0x132c03b802080ab 0x9e02a802700aa)))) (q (q (q (w 0x1f0a025c25b0095 0x7d418582cb0c5e 0x20c02587f68107 0x7c02a80270216) (w 0x16741b6404b8042 0xaac3de82cb161e 0x7d448a830b0546 0x19c402587b50a8e)) (q (w 0x115c013810b0996 0x1542dd802100aa 0x1efc02a80270236 0x12e0108069004f) (w 0x5c2a28723103d 0x7c013804b101a 0x2a8a00fc7b70042 0x2c48a4027891a))) (q (q (w 0xc2a025ca030556 0x108a02ac88d0016 0x20e20380698666 0x49405d8da312c5) (w 0x1ee454887c281bf 0x4b63488ad081ff 0xb2c07fc0ff003d 0x77c3e1413193ea)) (q (w 0x34b40984137803e 0x1bfc66441478f76 0xecc5878835038e 0x25544c282ab11a6) (w 0x2b144cb81111592 0x7c2e186710916 0x9f4010414b8042 0x4c40a58723029b))))) (q (q (q (q (w 0x15140144147828e 0x51e0a387ba8053 0x17bc0918d9305a5 0x344a0a5c6591c4e) (w 0x364c0b285f50472 0x52c15682d314ee 0x122c05980df009a 0x226c4c1833c8297)) (q (w 0x1fc20b1c01f0d3e 0x5ce2a2810115d6 0x52c3de82890f69 0x843388147003e) (w 0x2bac3de414b8262 0x840a5854502f7 0x17c095414b803e 0x5940b48b5f0342))) (q (q (w 0x1c8c14787f1027e 0x19c40b180dd017a 0x52c0b981858042 0x19c416a872d0dee) (w 0xb2c00f85c30042 0x4c6098848b028e 0x26bc08087230fe1 0x4c43dc80170a8a)) (q (w 0x51c00f85c30042 0x5e438041318f76 0x51e3488abf09b6 0x196a0a5c39b1ac1) (w 0x5ce2458c4f099e 0x5e62458325049d 0x6266d18db50849 0x196432b848f1ac1)))) (q (q (q (w 0x18142fe87248323 0x132c3448647071e 0x20600f80810d3a 0x743dc81310596) (w 0x155401941318262 0x1a742d48e0703b6 0x1514040884f07f2 0x2a019c01f0042)) (q (w 0xc1c07f80818552 0x3fe00b81310616 0x17d44a082af0a55 0x8e421084250be2) (w 0x29dc0b2816916be 0x122c05980df009a 0x4fc3a68348809b 0x3740c2828f0dfa))) (q (q (w 0x84338804d0312 0x15cc4da40df8916 0x8432a854b160e 0x17f431a848b003e) (w 0x1fc42d481a91622 0x193c00f87ef01be 0x1ef206fc0ff026e 0x7c4fe8021009a)) (q (w 0x37c3dd848b02c6 0xbdc26f80ff026e 0xc2c0408306809b 0x5c02687b88103) (w 0x4c469887ba809b 0x122c1568e2681bf 0x3fe0108123026e 0x4fc0b281a116bd)))))) (q (q (q (q (q (w 0x37405e87f1051e 0x8433881630e46 0x1eec09b80ff0916 0x13406f80170f72) (w 0x2afc3e1404d85ee 0x13417b84cb003e 0x4c404080170f72 0x2f603787b48103)) (q (w 0x134040801f0b86 0x206575801e809b 0x842a2817b003d 0x6a431a801a81ff) (w 0xd1c21f84ad0966 0x7c43f7848b1bde 0xbc20189f50a7e 0x3fc3dc81ad05ee))) (q (q (w 0x6e0a6801f0b86 0xca06fc04d01be 0xce06f804d05ee 0x13600f812d0f85) (w 0x1e546278ac50295 0x170c3dd82a90916 0x7c02681eb03c6 0x1f0a026c0210066)) (q (w 0xbdc00f804d028e 0x5cc18183e6809b 0x1c4c366875d0f06 0x7ac3dd848b158a) (w 0x7cc00f85c303c6 0x13602680330042 0x1ef453b805902cd 0x5cc05d82390ebe)))) (q (q (q (w 0x1b340ff878302f2 0x2cc00f85c30e1e 0x844f980331586 0x36343de40598916) (w 0x59a05dc48b0cb2 0x331c20f8239055e 0x363443485f51a26 0x70424580b30a52)) (q (w 0x71405d87bd038a 0x8401980590382 0x1640b187b480b3 0x1eec02681370916) (w 0x1360a680170f72 0x186c03940598102 0x13400f854b0f86 0x191c4b3838e80e7))) (q (q (w 0x23141c740818bfa 0x2ee25684d509da 0x2041c7858518c1 0x2ddc0d486470c66) (w 0xcbc05d864f03e2 0x1342d4848b0a96 0xbdc00f803303c2 0x20600b80730f72)) (q (w 0x5c04080591011 0x134052872280b3 0x6c03980590a7e 0x29c4fa401b80b2) (w 0x2bac3f788090052 0x1640b0801b0512 0xcc00f8021009a 0x65434e83ea8037))))) (q (q (q (q (w 0x7c01981e10036 0x6e3db801b0672 0x1ac1218135030d 0x86008801a803f) (w 0x1ed2019c8530035 0x37a4337404d8552 0x1ae1ac8a9480b3 0x8f411f81230561)) (q (w 0x20631f8d6080e7 0x29611e8e55047d 0x9a40cc82310769 0x9545cb40a784ca) (w 0xe3a05dc3430c26 0x104206fcb2b166e 0x136c21b80c909aa 0x27c2c982c281ff))) (q (q (w 0x324130868f0e0e 0x3263098009086e 0x32205dc0bb0f81 0x8d428840c981fe) (w 0x2ae0d780aa81ff 0x1f0412981238902 0x18541dd40bb8176 0x4d612a8b988263)) (q (w 0x361a06fcb3301bd 0x94a053c2cb014e 0x120432787c10156 0x4de00487bc8157) (w 0x48c3db41478f82 0x9ec3e2414b8f82 0x106c12987bf0192 0x2ec17d84810296)))) (q (q (q (w 0x201205dc1470f82 0x1f0405585db0022 0x176c12940ab8176 0x1f0405d80ab0836) (w 0x242435786c28157 0x22c26580a08177 0x137c03b408b8d32 0x22e22c808a80ef)) (q (w 0x282064c25505a1 0x6f43528459099a 0x2863dd84810f86 0x166416584cd06d9) (w 0x119c3df854317ea 0x52e00487bd08b2 0x22c27d83ef0175 0x22e22c86990996))) (q (q (w 0x22c050814b0f89 0x116406484810f76 0xe3a045c0ab0f76 0x1aa40ee83f10426) (w 0x22e04587c08143 0x1e82055c2530f75 0x116c3f240bb92ea 0x18a20a5c08b0f6a)) (q (w 0x7a42e8414d855a 0x52c09180aa82c3 0x48e34d81308157 0x19fa055c0ab0f81) (w 0x365a0a5c4c30992 0x1f0424086b308b2 0x2ae05584cd0156 0xdfc01289c90a25))))))) (q (q (q (q (q (q (w 0xf642e84025867e 0x58e22c8565004a 0x22e04580ab0f69 0x2ae15282ad0e1d) (w 0x47622b88430239 0x114424f814b0141 0x5040b881688143 0x48e13b81228297)) (q (w 0x262a0b9c91f0ff9 0x271c4db8b2b078e 0xcd419d8b950772 0x1f0a0bcc45b081a) (w 0x4d43e0417b9196 0x15940bc871a826b 0x37c00641799732 0x12b443c8cfd00ca))) (q (q (w 0x37460d896d09de 0x116c3f486a70176 0x2e43f540658aca 0x1fa438d86a700ca) (w 0x1960bc845b1732 0x2e643f482750d79 0x19432784e308b6 0x19422d839e80cb)) (q (w 0x205448687f08177 0xfec48540df8012 0x116c19f81630602 0x11220b1c5650a86) (w 0xcdc0db860b1146 0x1fbc0b180d5023a 0x2e642b2861504ea 0x37c3df859908b6)))) (q (q (q (w 0x207448687f881ab 0x22c03280bb01aa 0xdb2032c1350f82 0x19dc16585991906) (w 0x228205dc5990a86 0xc2c16585990bde 0x27ac05d81f50a86 0x138c22d813701ba)) (q (w 0x1943e081350f7e 0x1a943dd40bb8f8a 0x22c0bd845b0fd2 0x1f1403280bb0f82) (w 0x25d4710807680cb 0x1fa442988c90172 0x2ee338845b0012 0x116c2af81590fdd))) (q (q (w 0x24c43e140bb8176 0x1fa434788530152 0x2ec08882fb08b6 0x2a42af87ba8153) (w 0x1963e0813500ca 0x2082054c4670fdd 0x275a05dc7ff1a5a 0x277c00887eb009a)) (q (w 0x10e403285c306d2 0x170c4ef80a90f82 0x201a054c7c100ca 0x1f0a06acd2d1196) (w 0x35600880d50bb6 0x1f0c008846702e5 0x176c04580a901aa 0x116c5a587c100ca))))) (q (q (q (q (w 0x19603287c10ad6 0x2262045c7d30ea9 0xb841008a15003e 0x8d42858a07012a) (w 0x12ec4ff401f82a6 0x36743c240958b3e 0x20cc4b888ec8153 0x188407f40d58972)) (q (w 0x1cdc32b40df8a16 0x35c207fc6371186 0x2e44b280e916ba 0x247c24783870806) (w 0x4de1058196826b 0x39fa0acc6a107ad 0x95409841638b6a 0x5e648a81828263))) (q (q (w 0x1f0c3db84610fc9 0x48c3e2417b93ea 0x5ec0c187311332 0x61613a8b928247) (w 0x12b41718e210645 0x266408989750f8a 0x61439887b71a02 0x1ed413a817b0246)) (q (w 0x1b3c02f86ca8227 0x1f8406783a911ca 0x941d2412381d2 0x2b42b2833b1176) (w 0x166427883d90246 0x11843e18613096a 0x60c2a1811303ea 0x243de89f50f6e)))) (q (q (q (w 0x9416f87c4804b 0x27d43e187b708c2 0x5e43db40258f7e 0x44c01282a91a5a) (w 0x1943dc87c10f7e 0x6144d787b6804b 0x1943dc802512da 0x1f0a012c7bb0f82)) (q (w 0x44e01287c1065a 0x943e084630191 0x8c4d880c28193 0xdfc0aa838f07a2) (w 0x13d427c849d0fba 0xcec5d8810918a6 0x193c23185650832 0x30e48687c08047))) (q (q (w 0x1f0408980230049 0x36740a6877c8047 0x2fd41678d010726 0x118c2b2862b0f8a) (w 0x7d42a186150046 0x1ed408982a90192 0x1ee43df87bd0186 0x1f040048065004a)) (q (w 0x9624289f28047 0x110c32680cf0d91 0x1c3c2bb86551bee 0x12bc02184e713e6) (w 0x32607084448187 0x2052084c495071d 0xc6c65d40bb8176 0x1ee2089c48d09ce)))))) (q (q (q (q (q (w 0x443f5406580ca 0x8c3ba87c08247 0x44011414d8f6a 0x4c609887c082ab) (w 0x8c09886a30f85 0x60c05d41798f82 0x32ec22240098012 0xa4c5d780b5015e)) (q (w 0x2ee25a8999091a 0x1b3c119800f0019 0x33c03380a704ca 0xb2c05d80cb019a) (w 0x19412a821b125a 0x1a8c357800902f2 0x1f040a680230262 0x121c104813480cf))) (q (q (w 0x19c0c187fd02e6 0x1abc351814d0012 0x19401187c10262 0x1abc0a689eb02f2) (w 0x263e080230262 0x20746968183100d 0x1a5c357800912c2 0x170c3e0814d0262)) (q (w 0x26bc09140098046 0x8c2e187c113be 0x6c43c2406780ca 0x38c0d98206814f) (w 0x2403380bb8222 0x1e343f7406780ca 0x1f0401185c313be 0x5543db412380ce)))) (q (q (q (w 0x55625d8d5a8263 0x42c3dd86af10fd 0x19c01187c1026a 0xaa446a84870902) (w 0x48c0a381550172 0x19409889f50c6e 0x8c3c6881c80cf 0x27d469680670f82)) (q (w 0x19e098814d00ca 0x48e23189270b59 0x6ac09e802b0759 0x252c5f88337094e) (w 0x15ac1f981230b06 0xbdc15f829d071e 0x194017841b0012 0x8c03386970262))) (q (q (w 0x6741e540098f82 0x167c25b86748047 0x19606e82dc8057 0x19e0f28d691c05) (w 0x1f0a091c2bd1041 0x211c4f941318662 0x7b43f641358626 0x19603287bc827b)) (q (w 0x2c3c378888d0229 0xbe412041478e26 0x20120a6c00910b6 0x364412041558576) (w 0x30429441738cde 0x29343db40c18a4e 0x17dc11280c082f3 0x20420bdc06b047a))))) (q (q (q (q (w 0x8c0a6413d827a 0xab44a9829a829b 0x61603587848307 0x1b220a6c5990299) (w 0x4da0c3c7050e7a 0x98c18f82310402 0x98a09bc27305c6 0x9cc1718137133e)) (q (w 0x6263fc81530236 0x2fd445981cb11d9 0x33c17741958626 0x18dc14d817d01aa) (w 0x15cc06f87bc833b 0x9042f981210cae 0x8f206fc04d047a 0x37843da419f8f3e))) (q (q (w 0x29720d1c04d0f36 0x69647688330422 0x62c1ce87d30f11 0xe743e9418b9ae6) (w 0x230c13f8d471b0e 0x202a0d3c2a9086a 0x20420d4c8230066 0x128a0d5c82f0066)) (q (w 0x5a20d6c78f164a 0x6be31b8aa50392 0x69645983130349 0x27ca0d9c6030f75) (w 0x2dfa0dccd730e6e 0x54c0cc88fb0716 0x20543fe8d87048e 0xe7421a809d0fa6)))) (q (q (q (w 0x18dc5b082a91186 0x1fe401987ec8333 0x2024019881c837b 0x1dbc2d18048838b) (w 0x23b43898a5d1066 0x72601987c48093 0x15e40cf41d18f72 0x21c2e9419f855a)) (q (w 0x34417f40878cce 0x77653f85d283b7 0x77e074803501dd 0x1ff209ec13d1011) (w 0xf8c0b041e382aa 0x79e00180d082c3 0x17cc39482b10479 0x15ec70188a50e96))) (q (q (w 0x77c031418d831a 0x2c9427486d901de 0xcc0e9881c80c7 0x172a0e9c1ab027a) (w 0x1c54333803101e6 0xc0ed40319ac6 0x2b42408aaa81e7 0x32c25680e909de)) (q (w 0x2e9a0edc86d156e 0x72400441e9899a 0x20020f8c7b903db 0x9b43f541f9933a) (w 0x2962f980a483fb 0x1eda038c0710f79 0x1c43dc41ff8762 0x1c41ba87c280e3)))))))) (q (q (q (q (q (q (w 0x1943da40718012 0x8062918afa80cb 0x65a029c0530f71 0x8d413981ef16ee) (w 0x13743d541ef82a6 0x3741718117037e 0x25d42e180330f36 0xac2ac41178012)) (q (w 0x45a105c4830562 0x1ed4004826d1a02 0xcfc42a8286822f 0xf241e980d7001a) (w 0x33942a781bf140e 0x9b42e1850b0c36 0x6fe1ab80090066 0x45c0df85bb0fdd))) (q (q (w 0x4440ed41178dba 0x32920dfc99d0f76 0x13c466d84ef00d2 0x34c42fd863d0ce6) (w 0xdc404c815f0ea2 0x3bc01a8207044e 0x1cfc1ae827101d2 0x3404088814f0ece)) (q (w 0x1ef40388117037e 0x47606e811c806b 0x115c4f2809707ea 0x2e2c3dd879b06ae) (w 0x5740df80351a02 0x189c3de811705f6 0x1f0c0f6800900e2 0x240298122806b)))) (q (q (q (w 0xe641054035806a 0x258c12085f3044a 0x14e05c823f12a2 0x5ea01ac0350f85) (w 0x16640048541029a 0x72c1bc834c80e3 0xf7c1ed818d11e6 0x15040a680710292)) (q (w 0x25e01a8d010012 0x30d208bc26d0011 0x2e411e808f053e 0x23e30d81450c0a) (w 0x243c336829f0c49 0x10841cc84810906 0x17cc2fc8d5d0846 0x16040a28605011e))) (q (q (w 0x48e05c87bf0c36 0x1b7404b81170f69 0x1ee400480330f8a 0x7f4139820c812f) (w 0x149400d8257096a 0x25c21c89f5000a 0x1ee204bc009006a 0x45e00480050dba)) (q (w 0x31c11e415d8f6e 0x327407785f702be 0x16640048545036a 0x31a0bdc1250172) (w 0x1ac0f2814907be 0x276a0c6c5990a8a 0x8f421d85f309ce 0x14c092817b031a))))) (q (q (q (q (w 0x574029c0b9029a 0x25c21c80090a8a 0x1584091415d806a 0x240ae81fd0f7e) (w 0x1fea091c035022e 0x14e004854500a6 0x1afc4ed81410149 0x11c71f8cf70636)) (q (w 0x12d416d871d00ae 0x1664004854500a6 0x6c09187c480a7 0x9b2052c009022e) (w 0x2941a9825700a6 0x25c2a281170036 0x7fa029c0350012 0x25e02984390dba))) (q (q (w 0x25c04483310011 0x29600d8256812f 0x217c15383df0061 0x15140fa8599122a) (w 0xdc412f40318012 0x23a08bc0090a8a 0x15842c081df0622 0x1b743db8d010f7e)) (q (w 0x4442e282710062 0x48e04b8053006a 0xcac04780b9115d 0x37c42b085810ff6) (w 0x45c40681210022 0x4442e280bb0062 0x25c02980350246 0x7b409880a48063)))) (q (q (q (w 0x25aa018c0310012 0x14e05c8311010a 0x9b470081e90fdd 0x11045e040858f7e) (w 0x16040a28605143a 0x15043df8e010c36 0x23e00480b90a7e 0x1cfc1a480990689)) (q (w 0x14c37a86fd0d8a 0x3bc0ef80150172 0x140200ac0b901d2 0x19ec2f78b59072e) (w 0x5d41af8149196e 0x2142cc807102e2 0x5408584390012 0x1e640f180b9011e))) (q (q (w 0x74002815480a7 0x14c038c469027a 0xe040b740538012 0x23e38988ed0e7e) (w 0x25e0a08d8d06bd 0x1cc6e3850100b1 0x1d0439d872b0ec6 0x2cc21183990666)) (q (w 0x2e418886e10132 0x2e407481df04e2 0x17c0a5818480b3 0x15140a685990002) (w 0x23c6a840738012 0x151404b408f80d6 0x19bc04740978b32 0x534039809700d6)))))) (q (q (q (q (q (w 0x151405c80850b32 0x1b740f180590216 0x24038843900a6 0x5040ba85c880a7) (w 0x6f202cc5450b4a 0x1c421c805303a6 0x168c1a640538012 0xbfc2fb80c11892)) (q (w 0x1b44001800101a2 0x1c2c38187130e8e 0xdc295400181f2 0x1b3c001c379158e) (w 0x472185f7044e 0x3e438986cd0dea 0x1b8436b80ea8003 0x17dc11381270006))) (q (q (w 0xa9c086823d0482 0x10e4000c00108ca 0x5e41be400380a6 0xd40188003015a) (w 0x12f43a2876c8007 0x18f429383b70ef2 0xb3c33b867b0bde 0x2e400040378b4a)) (q (w 0x14c21c80370006 0x1ee2001c0350062 0x2035c0090ac6 0x1ac00e80b9006e) (w 0x14c004800308d2 0x1ff2000c0350062 0x2843db4003871a 0xc428d800303f2)))) (q (q (q (w 0xd400480010a82 0x88462685048007 0x115c3df86a907f2 0x2e400a810b0f76) (w 0x42a080310006 0x11a2000c0350012 0x24000800380ea 0x26743db40018062)) (q (w 0xe5c04340378f76 0x7d42cc8bd910be 0x3134175406b8a8a 0x1ac3df86a90442) (w 0x37443dd87130eba 0xdc05c8b8b0ae2 0xc004805300b2 0xd401880010012))) (q (q (w 0x20744ce88068003 0xb0c04f40038066 0x314c27d807f1402 0x21ec07e86930376) (w 0x87422e8813056e 0x29423480050c3a 0x1f12001c0090006 0xc20d80378036)) (q (w 0xc402982fb0002 0x1f0c00480350a36 0xf3c07b83cc8003 0xdbc489400388ba) (w 0x297441988a5011a 0x3a436f81e68063 0x13a4592806303be 0x55c1ca89ff02c2))))) (q (q (q (q (w 0x18dc01888ed0b42 0x1ee201ac8b30626 0xc4c179405380ca 0x1d3c5e78d5880b3) (w 0xa6c015819d11da 0x16405a86371102 0x18e30184b51066 0x12d428e80c90861)) (q (w 0x238c012809280cb 0x220402c806300ca 0x12d43018c871066 0x274000863700a6) (w 0x18e0f880258002 0x1ae0f7812f0f5d 0x943de87c50f6a 0x1ce00d880680e3))) (q (q (w 0x9403189af00e2 0x640c040718012 0x9403180710033 0x90c5e840258002) (w 0xd2038c57300c7 0xfb401ac0090a82 0x3b203ac001004a 0x72c274803d0072)) (q (w 0x4a46ac88ed0292 0x2c8c59286fd0d92 0x2fd44ed829b072a 0x18dc00485410b32) (w 0x1d405a80af07da 0x1ea01cc001004a 0x1edc3988d13045a 0x357468088b3006a)))) (q (q (q (w 0x9401c80010c6e 0x1c201ac00903a2 0x35646b980398242 0x274587800900e6) (w 0x24b44cb819b0386 0xd415481111a5a 0x121446140358002 0x80c36483870156)) (q (w 0x20cc4408059016a 0x180c25a809d0636 0xf631b82db1aba 0x14a427781c11c8d) (w 0x1c54624859d087a 0x90411f82ad0bee 0x77c3848d710026 0x15043b580e901de))) (q (q (w 0x1922038c0090626 0xc6c0784075891a 0x12bc204863908e2 0x1ec2bb81dc80f7) (w 0x1bac38b81fb00ea 0x1fe38a87130d9a 0x10746668cfb0479 0x24189854109d6)) (q (w 0x85c55440858b3a 0x189c3da879b04e6 0x235414f864f0012 0x170c271807f010a) (w 0x241898541008e 0xd4038810f0216 0x40c18001004a 0xe3)))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1015861),(1,140752589594784),(2,139102516093015),(4,983093),(5,4362502177),(8,1974485),(10,46732801277984),(11,66527433515093),(12,38085775440776243364405288),(13,17114497145),(14,123703179010133),(15,9372026980361567666216),(16,17114734713),(17,508967238012215341),(18,56081603010600),(19,563012082338471968),(20,8264686338307594289193),(21,572024230469443663),(22,1148550411634614312),(23,16979255381),(24,314474553079782135336167489580),(25,17114521721),(26,53332085743656),(27,14228111481),(28,117105303552037),(30,4686036001307006525493),(32,14430150708),(33,37783101264014816236085280),(35,4169432591650964299855),(36,172884213672596778408614625709325602357268),(37,563012080190726185),(38,105561505374261),(39,5172633488472244526774694624542761),(40,972891881876021383),(41,56080864903208),(42,4612194960923569815593),(43,4685981958111478079510),(44,38388006747047918009958420),(46,36876001039406278252265522),(49,129756667609128),(50,4686035998007800487957),(51,38387896287282397079478280),(52,11953873010817193115652),(53,1148544912868253736),(54,9731907624),(55,123708011126896),(56,4169401045010142789652),(57,116556689252436),(58,1837537373954220110),(59,9408920467960707153961),(60,539804728798110070748749037703),(61,85233882405749531702124602),(62,139101174456467),(63,1393950399819943764892071647726825026659614736),(64,2535578531971291479010751478612009),(65,11953873007514900127748),(66,20771479601469491128126997074685468692),(68,16980295892),(69,2576118589356232590624203844526101),(70,38388006967750691788636218),(72,572010484829167648),(74,572025879736803407),(78,572025878662881333),(81,53332421566486),(83,2576175524320841905651567187623942),(84,26296350424623101667254292),(88,3173222799292162424836),(91,36574064790963392701128745),(93,4685909891719199367209),(94,123703179214912),(95,117107988783156),(97,1393950398656828703761063176933556840789516306),(99,1382810917752065132032530784992476247068377092),(106,38388006868658302826790956),(107,122060220711059),(109,71335183493280218613456948),(111,64382384007209340092350484),(113,47831507533831),(121,10256777043690878189573),(124,35738087759892),(125,869295895099056180),(127,38388006891177951573426236),(128,106110993170484),(129,106115556081704),(130,8302034753247148253217),(132,68010047306143817268822176),(137,2535556245424434216754303077720068),(142,15101255884),(150,140204713058519),(152,117662039375993),(153,11073388584),(154,7969952814323684827189),(155,869298093316898856),(156,11611185204),(157,11074052148),(161,468430988847120391),(163,171523084407737112127616421523459198427152),(167,14905541204447678767136),(168,11208286248),(169,15503515688),(171,4686022496006152257583),(172,1148541614333370528),(173,1035923583015108649),(177,1148545463832141990),(182,35738289020960),(183,2576138397908276654113774499119148),(185,210467942521370927758483554308),(187,572025879065534511),(190,69825095983126),(191,70124671235668553455927336),(195,982955827027276422986642554886),(196,628943363724658246393870483476),(197,2576175538527048631864392881184789),(199,220455974060076),(200,309521886191296826383117172780),(201,508963389318750249),(202,2576175538829575279699880288100372),(204,328069422671842191927536429051913900982293),(207,68723033874452),(209,864770301681868853),(210,314474553042879621846947708948),(211,172884213692894046315126061210289930674184),(212,1035897191648772182),(213,1134976383652405334),(214,980486899010303955421402611788),(215,4686036001853406519304),(216,572025876515356719),(217,1008876143908675631),(219,73753035303663857673084969),(220,37782474043189465130164277),(222,864760405808562240),(226,1008875593884500054),(228,14429438073),(230,257522357292554423749882986500),(232,8456708182),(234,101166815035444),(256,118209446772902),(257,224853684822022),(258,9150598488136793063510),(260,572025879065714767),(264,33854018585813373099032620),(266,9445818460806795600017),(271,8855301943827497320489),(273,38388006967746843095261249),(277,1466420),(279,12013690932),(282,15638257704),(283,53882311630898),(289,1908776),(292,12616892456),(296,9002839868169239298100),(300,563000535318700052),(302,103910358917182),(311,12415565864),(313,12953526312),(318,126451958226985),(328,572010484829167681),(331,1062973770631782452),(332,1139508573870653492),(333,563017031214342189),(336,1040437629546577960),(346,495453140528324615),(348,136901815214132),(356,1010196855490247782702537982030),(363,12953575476),(371,544997683157966889),(372,9445818439365110792232),(374,8707854111820072910996),(375,38388006967722100727808006),(376,1017930626928320549),(383,29140413759493),(386,2007092),(393,68723436593172),(394,1044958822903455880),(396,544992185599828009),(397,6308945939),(400,6789203542326521593888),(404,544997684231725141),(412,123709421158521),(416,123709353992340),(420,1824008432324231172),(425,7896161332229927927872),(426,14429986868),(432,1098979474215698484),(435,4575283467173465800748),(440,3557064723),(444,4764893191),(445,132506184319060),(446,1008924520473862165),(449,5111736730573742177292867525984297),(451,224306412503116),(458,4612235519711716900941),(465,139100905914420),(467,828760197904244788),(469,139101174136884),(478,101165002293288),(480,20771479616322655425964912011175411718),(481,16980582593),(482,7933059319582753480756),(490,139101174267956),(500,127558450077903),(502,1745008),(519,309518862548492140661449261076),(521,1153027619828146228),(523,136901949448244),(524,15101288661),(538,4686036000755103023157),(644,3136216737648746856454),(654,69827377619015),(657,1564844),(678,972894630654926900),(681,140200685658164),(686,132506252402881),(699,37783101318059662709833774),(711,562985690569449504),(714,959367887646138420),(732,14610258203375676317718),(738,571992889958408224),(748,136904768684084),(768,2109625631959061982451267304226820),(769,572025878663061551),(785,38388006891177951707627582),(786,46733271146501),(791,1148557008301646014),(799,562979093835259945),(801,3837197513300155637798),(805,12953239604),(806,29140413915141),(808,1783487578738401321),(856,8892344071655487881349),(867,9187564032778134601812),(868,218254266122244),(870,213858904293420),(871,222652312633348),(873,224851335888900),(874,38388006963242141405921340),(878,16980304085),(882,3350807),(883,35738154770449),(886,3350811),(891,3219749),(892,3252517),(902,14905541237437054328885),(903,217707194990636),(905,222105241501740),(906,224854020571180),(913,1892404),(915,88255421988844984502124548),(919,140754200436920),(920,116556621946973),(925,3252549),(927,3318085),(930,3252551),(931,3318087),(935,217709342736460),(936,27381252195),(939,3542180230654153293840),(947,3318109),(949,15053106176229332672544),(954,16712081601),(955,3732374401552957072004403841130566),(972,14430150752),(983,15503892644),(1000,140202162405542),(1001,1002769818758124531896023425045),(1007,1468225711097044998),(1009,222656809050118),(1049,69827377741886),(1054,51682885394454),(1062,53329065590801),(1067,104465953792135),(1068,4686036006805034360880),(1071,4464621033075656753200),(1073,140200082030742),(1081,118210855846020),(1088,563017030140936269),(1102,17114325164),(1114,4612190474917672034345),(1116,136904768659640),(1121,69827377725500),(1130,563000534983155732),(1137,33854018585810625662386222),(1140,3320765255821304053764),(1141,1008875041846894612),(1142,288265014660677676),(1143,76171329727821077353693380),(1147,10134536324),(1161,69827377856604),(1162,508942496047636512),(1170,508963935249285137),(1173,136903627645106),(1179,16711622708),(1180,140754200363060),(1182,314473646348514927369418973228),(1183,139101174472756),(1185,4132561614353581309996),(1197,2576175541549842782730036271595564),(1208,69827377741871),(1210,53329065574417),(1228,572010485164728352),(1229,140204511707358),(1230,15101255893),(1239,53332153114677),(1249,999917878961553540),(1255,16711950520),(1257,4058752127208035762198),(1273,68725651234869),(1274,8322211925),(1275,504463086280081412),(1279,69827377872990),(1282,4706091024653815642875910005530632),(1293,12953526324),(1295,8855473099851636269140),(1296,549493036447866899),(1297,572025879736934494),(1313,9445746381770670342316),(1314,140204444623032),(1316,14228299911),(1326,69827377872958),(1327,972891881875767367),(1331,508963935249268753),(1335,103908211294240),(1338,382843355748802580),(1339,31131979875570177766735876),(1343,1837530776884428881),(1355,4575067281746565644332),(1359,88253540411943916274876420),(1380,46731995906053),(1392,69825297129531),(1399,572024229395554336),(1400,572025876515348512),(1405,118210252128422),(1410,68725584339004),(1412,1819489987478298665),(1415,567488191557648428),(1425,1824027674583752780),(1426,1783495277937418316),(1456,563017030878896181),(1462,9445872513900344737965),(1473,123709823819924),(1484,16711868600),(1486,7121298999747664085137),(1491,9445818456959444770976),(1507,12953329760),(1513,15101255815),(1516,4685981960860659482665),(1517,436884902143926289),(1525,1139543212446990500),(1530,572025879736934462),(1562,9335178535360133562461),(1564,3763397025106856566790),(1577,15101280465),(1579,563009331411722260),(1583,572010484829167638),(1587,4686036006804967399511),(1595,14430150804),(1597,1837521980522930254),(1603,572025879535558743),(1614,508960089911697440),(1629,31133160660864922755940356),(1632,1148538315932745878),(1641,38386900045993434027507756),(1647,9482747966750479745108),(1662,122060287959187),(1664,14227513365),(1674,572025878663061566),(1687,38386973868998523199995908),(1688,53330676531248),(1693,161082346160172),(1699,69827377856572),(1705,508942496182009897),(1708,68723436593188),(1710,572024229798355023),(1712,4132561606655657492524),(1713,69826370871355),(1717,468400752277356551),(1720,224855966539780),(1721,68726724976693),(1730,1010196855158192875277879296077),(1731,1819524072808636460),(1734,554003234286264358),(1737,468430992672546863),(1742,47831507435527),(1743,3837242549296160636935),(1752,15089900570890291265540),(1753,4612194982365254754352),(1759,572025877991931983),(1760,3837386691973973352455),(1762,37782363340203724858834988),(1764,3837206520499544596516),(1770,82471828324404),(1793,572024230469156911),(1809,1157565304919687264),(1811,563000534983155748),(1823,572019281995980887)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2613987 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x3b41a585f51b81 0x1dac6b882031b62 0x2bc05a80090a82 0x139c0898444810f) (w 0x361465d408f8146 0x150415a89d30406 0x38405180af016a 0x196a049c009010e)) (q (w 0x167403f8577055a 0x28c04789f30126 0x2d4043810f01c2 0x1504023800100e2) (w 0x1c60048025006a 0xf403fc01100e5 0x1c43df8009135e 0x6401280350002))) (q (q (w 0x40128035007a 0x1a8408d80028033 0x202410287ec804b 0x7e139801e806b) (w 0x4a2038c55d0fd5 0x8fc37b86e501e6 0xd342fb87430e92 0x16428e83791b26)) (q (w 0x15045fa819f032a 0x21e00481d10012 0x1c63dd899d00e1 0x1eec5d386b50f69) (w 0x27fc25680150216 0xc4c03880490b4a 0x243138035033e 0x207200ac0870f7e)))) (q (q (q (w 0x5401981bd0aba 0x189c04387bf006a 0x26741be40158012 0x6400a8d010f72) (w 0x1fba00ac0530002 0x1ffa019c815003e 0x3ac06580630542 0xb2c37c81290026)) (q (w 0x48431b895b0e9e 0x17e42ba8dbf0ae6 0x67c11e82411a8e 0x54c09b40138626) (w 0x2f1c00e8013053e 0xc4c06a80090f7a 0x19c401987b5033e 0x1ac00d40138b86))) (q (q (w 0x2440a87ef103a 0x1ef40ac81888067 0x7403980df178e 0x4e00480130066) (w 0x240d280bd0365 0x7403f40358026 0x4c3df80350066 0x7c3de40138012)) (q (w 0xd62e187b50ce2 0x1ef400186a1003d 0x1cc01987b5178e 0x2e400485c3006a) (w 0x400c80150026 0xc1f687b68007 0x6400080130172 0xbfc54f4003802a))))) (q (q (q (q (w 0x6546c9843d0bee 0xbbc37c82030e2a 0xe5415a874f070e 0x38fc2cc8a230536) (w 0x82431b854117ea 0x1bc3f540138012 0xce00e8011003f 0x4c3df80090f76)) (q (w 0x2f1c0ac87c48027 0xca403987bb0f6a 0xba201ac0130012 0x20741718bc71c46) (w 0xd43df80330fde 0x5400180130012 0xb22001c0190002 0x33c1a740138406))) (q (q (w 0x12e4204817d087e 0x18940b94015870a 0x1d9c00a84910172 0x1c3414d85750e8e) (w 0x18dc0d888c31a8e 0x46408440338552 0x8d40a9816307f6 0x11743e287bd0346)) (q (w 0x90201ac2fb0682 0xd40568c570072 0x2400e80730552 0x88a019c0330f76) (w 0xc5201ac0090a82 0x1eec0d1806d0486 0xcc194803500e6 0x2e0a019c00905f6)))) (q (q (q (w 0x2b415488c30902 0x2400e87b70073 0x1da400a84908093 0x3e40cf87150e92) (w 0xe740d8801d0092 0x2415488c31a8e 0x18e05c819880a7 0x334c2fc8dbf1279)) (q (w 0xb34031819f047a 0x6c431b8817086a 0xaa44618d47073a 0x1efa029c03300a6) (w 0xb63e287bd005a 0x8640e8021102d 0xcc0048053005a 0xb600080190006))) (q (q (w 0x5dc07c819f1ac1 0xaa44618d47073a 0x14c02487ba80a7 0xfb403940498066) (w 0x84029c009003a 0x24019802d0092 0x8600080030032 0x1edc016c99d0f71)) (q (w 0x12601080b90067 0x64024837d1011 0x6c40b940498042 0xcc1548625033e) (w 0x400180490042 0x840e880190f76 0x7d442c40038012 0x6c42078dc50a8e)))))) (q (q (q (q (q (w 0x964247819f01f2 0x1edc15480090172 0x23b42a381ae8033 0x142431189f700b6) (w 0x189453a8b05091e 0x67c46a823d1a8e 0x8600480b90626 0x4004806f0099)) (q (w 0xd5c0ca87bc8067 0x133406e844d068e 0x84019854708ae 0x2e400c833909c6) (w 0x4001802d0f6e 0x2743dd40198012 0x2640ca805c8043 0x1b24074834d044e))) (q (q (w 0x12c459284e90e8a 0x17c02d89ff072a 0x23b40d785a102ae 0x151c189819f0062) (w 0xae00486370056 0xb601083ed0f76 0xbb2018c8ed0061 0x35cc24081210ae6)) (q (w 0x34ba019c9f31ab2 0x168402d89ff072a 0xcec0198031035e 0x2414d85471012) (w 0x2bc1f68c770c6e 0x8401680ad016a 0xb645a87b68043 0x2740168d010055)))) (q (q (q (w 0x400180210f76 0xaa405340198032 0x1b3c02f81868043 0x1c3c5fa87511442) (w 0x151c02c87130e2a 0xa6c6ce80210626 0x1d5a015c0090c6e 0x55c25d8061072a)) (q (w 0xac4b880670b42 0x3674189802101aa 0x18dc004829b0a8e 0x7946e48e028057) (w 0x230c48985770472 0xe3c24080d5075e 0xcec20c8b830066 0xac05683410072))) (q (q (w 0x18dc1f685470536 0x82016c4e30012 0x3fa010cd9d033e 0x3842fc817d1b7e) (w 0x1f4c0c5814f0102 0x2d840d8839d0042 0x18dc00f82a91186 0x7e004801d09c6)) (q (w 0xd448a80e7034d 0xd600485470552 0x153c08a81f71409 0x23402d80e30a16) (w 0x297437786c9143e 0x35447686cd0e1e 0x151c2e1801d09c6 0x38fc04582368073))))) (q (q (q (q (w 0x27cc6b981b90aea 0x25400e84e3044a 0xe5447440498012 0xe403385a100b6) (w 0x2bc01a804901aa 0x151c271802b016a 0x7c04a86370536 0x45200fc009005a)) (q (w 0x351c071823914ce 0x1c3c2bb86ef0d92 0x18dc14d85470d9a 0x2bc05a8009012a) (w 0x16c009402d806a 0x35401680670b42 0xc00f80188027 0xf40d2401f8002))) (q (q (w 0x8601087bb0c06 0xb605c837b102d 0x6b447187450029 0x12d401e80651102) (w 0xb431b8603190e 0xcc00940158042 0x18dc14d85470676 0x2b417387fd012a)) (q (w 0x540158009006a 0xf042e38d9e8027 0x39c6b980a3088a 0x164018831b01c2) (w 0x321c25a80bb1a2a 0x151c00980430c06 0x5404a86370536 0x400c801f0012)))) (q (q (q (w 0x240e880138006 0x18fc2f9829a802b 0x4c02980148033 0x12040738258803f) (w 0x134c0e3810502d2 0x24546a981470f8a 0x138c15481f50dce 0x151c19d81350032)) (q (w 0x1174000801f0006 0x4c00a801d00e6 0x943da401f8012 0x2400e80730f8a) (w 0x7e0098015003e 0xfb4010c0370011 0x139c41e40258026 0x90411d8e2701c2))) (q (q (w 0x23c2e3865a8057 0x79405480e10126 0x10c01581250032 0x235404280a8805b) (w 0x1802018c0430032 0x2b405780e70066 0x1ebc3de802d0062 0x10c0158121024a)) (q (w 0x2400c85470676 0x7c01280210f76 0x40018013002a 0x1b2407285b88057) (w 0x3c1b881cd047e 0x23bc0db81210722 0x1ef42a7850b0f5e 0x3e6ce86210676))))))) (q (q (q (q (q (q (w 0x1ba432a807b0aed 0x64c38a818f00ea 0x11c00c85f30bee 0x5a2016c0090a8e) (w 0x3343648a770ca2 0x246ce854701d6 0xe1c53f8db28063 0x3d4205809a8067)) (q (w 0x28c01986ed0da6 0x8fc018815f01ca 0x3c023802d0c9a 0x151c2e1864f1b3a) (w 0x3e00480430032 0xfc22284b30185 0x59c0f28a771872 0x8e407080e702d6))) (q (q (w 0x10c00780b5015e 0xa9400480190a8e 0x7c01087bb0056 0xc01280150026) (w 0x10440840018002 0x10e409840038002 0x286c1e240038006 0x5fa004c22b0c96)) (q (w 0x9bc11581330486 0xa007c0010492 0xc00287b90dba 0x59417885cc8007) (w 0x64c0e3859d0a0e 0xc3e04005961e 0x4e2b285d88007 0x159400089371171)))) (q (q (q (w 0x4e2308012802b 0x942001c0150005 0x56000822f017e 0x3a00cc3971285) (w 0xc1400a800d02a2 0x4cc115826f0b2a 0x1e643dc400f8002 0x4020880c802b)) (q (w 0x288c0138b22803f 0x7443de80151b0e 0x7c0fa804b00aa 0x439180030016) (w 0x1ee400487b4802b 0x3c00880150002 0x88c19d80048013 0x245402a87bd0546))) (q (q (w 0x2c2c783ed03ea 0x4001800f0e46 0x16542a988f6800b 0x319c50d87c51baa) (w 0x1c8c00187bd0f6a 0x400887bf0456 0x297c3bb4015800a 0x154c02888570f8a)) (q (w 0x15346298595001a 0x117420c82d71436 0x1ef43dd87b50676 0x411587230006) (w 0x1400887bf002a 0x4440f40038012 0x3c00185470a8a 0xe3e080010e46))))) (q (q (q (q (w 0x218c06984170019 0x449b822b05ee 0x40098002800b 0xc1461a80da8007) (w 0x2fac302825d0002 0x12c400c40098b02 0x3e57784ef09e6 0x2134564803b0161)) (q (w 0x46087892512ea 0xc12009c0011435 0x411540158002 0x7e000812a8033) (w 0x4ea010c0010271 0x449f40258002 0xae0008360804f 0x24e2016c0010571))) (q (q (w 0x41d140318002 0xd600081d48067 0xd5201bc001074d 0x41d540398002) (w 0xf600083d48077 0x105a01fc001152d 0x439340418002 0x11e00082d68087)) (q (w 0xa62024c001052d 0x4391404b8002 0x1460008100809b 0x24da029c00101f5) (w 0x420940558002 0x176000864a80b3 0x9ba005c0010015 0x4124405f8002)))) (q (q (q (w 0x18e00083bc80c3 0xa2032c0010205 0xaac10840018002 0x1b544198a5d0546) (w 0x19e03988028053 0x204a035c1c51031 0xc82036c80f0036 0xa7c00c80e90196)) (q (w 0x17c03180ad00c2 0x1cc44cc405f8016 0x18403287b480c7 0x8c1b3405f80be) (w 0x17146b1885f17b2 0x150c0fa800b122a 0x2e62011c59900be 0xc3db406180aa))) (q (q (w 0x19dc09f8d8c80cb 0x17ac10a85970402 0x2f6c0f087ad07fa 0x17c2a280191a62) (w 0x357463d406f8ac2 0x16c2cb83491b1a 0x1be41fe80430bd6 0x2c2438a870f0f5a)) (q (w 0x17c0f081eb03e6 0x7a038c56100ca 0xc340b281a11a76 0x2bec09f807100e7) (w 0x6403782cb059a 0x2c0328ac90b8a 0x206c35d805f0a8a 0x1be33882fb104e)))))) (q (q (q (q (q (w 0x179c08383fd023d 0x65c2cb84ad03ae 0xbec1418d6315c2 0x148c00c820101ba) (w 0x240f08021007e 0x1714698830902da 0x160402f800b00ca 0x122404140098ac2)) (q (w 0x1cfc3f183490d9e 0x1be402d80428043 0x7ac584870f0042 0x361a038c06500be) (w 0x59402d81a10042 0x4fc038830d02d2 0x6416582cd15f6 0x2c0328ac90b8a))) (q (q (w 0x1efa010c05f0a8a 0x2603780210012 0x5bc33d85ef016d 0xff42f385970cee) (w 0x5b40f081f30f4e 0x862a285c50616 0x363429687df0ce9 0x10c2f3805b0b2e)) (q (w 0x1e9c3a386f907fa 0x7ac0f98b090e1e 0x1cc2b0805f03c2 0xb2c1668afb027e) (w 0x10e400c85610042 0x2c0328ac90b8a 0x205c2c0805f0a8a 0x1ef2004c06f0012)))) (q (q (q (w 0xb3401f4021809a 0x1f040048020807f 0x20b2010c1c90013 0x84412882b025a) (w 0x1ac44e140098012 0xfa406e84cd17a6 0x21ca010c4570ac2 0x33f42c6860b0092)) (q (w 0x115c08e8449089a 0x209c021c4cd01ba 0xfa004c0090042 0x2bec09f81650342) (w 0xc342e2830b0596 0x7d400580190a8e 0x8600487c100be 0x167409f8643161d))) (q (q (w 0x6464e80c715f6 0x151c21c804d0352 0xfe165828500be 0x2b2401f804300d5) (w 0x2c0d5830d0616 0x240fa80650872 0x1e201fc02100be 0x31408f804b043e)) (q (w 0x1c02283890792 0x330406b815b0b7a 0x1dc4cd804f03b2 0x37417b87d109be) (w 0x17c02680190006 0x190400485c305f6 0xfc4158021105a 0x22740198b6c8013))))) (q (q (q (q (w 0x24349862f05ea 0xfc415882d0c82 0x244a004c0150042 0x3e31b848b001e) (w 0xd24203848f00d1 0x50c010c7e30d9e 0x35ac17e80288067 0x1cec38980210286)) (q (w 0x2b2438786f9003e 0x2bc42c786370322 0x17c00580650b8a 0xa602f804d04fa) (w 0x7d42a38d6b0041 0x1be439d801f0052 0x1714564870f0e26 0x194005858f15e2))) (q (q (w 0x1f0400481c900be 0x29240ad400980c2 0xc644164021806a 0x19c02f804d1046) (w 0x1b1c40040298006 0x1ee201ac0550006 0xc044403f8012 0xca021c7c30012)) (q (w 0x1c4c37c873b003e 0x10c2c78af10e1e 0x1b42a285c51592 0xc3fd800b101e) (w 0x17c004804d1016 0x99c010802a8013 0x13400c8003002a 0x200ac05500be)))) (q (q (q (w 0x2c00b858f001e 0xfc03289f500be 0x414888188003 0x1f02000c03f00ca) (w 0xfc0328001003a 0xa400d87c08003 0x601f80030002 0x337c35780630ff9)) (q (w 0xc40080350e5e 0x402a803f0016 0x1abc04887ba801f 0x402a800b0e5e) (w 0x205a00bc03f001e 0x2c00b8091139e 0xfc007800100aa 0x15452287c4802f))) (q (q (w 0xb200ec0170002 0x1417b80070706 0xbc00b801d1052 0xfc0008055001e) (w 0xbec02f804d0032 0x150c11180228003 0x200c033805f0002 0x2402680030ffe)) (q (w 0x1417387c0800b 0x16000805f0012 0x34c0068a6f0059 0x7d4005801501b2) (w 0x6000800500be 0x1fc43fa854506a5 0x1fac01c87fa800b 0x1ed2003c0010006)))))))) (q (q (q (q (w 0x1f406240098002 0x9c01d8025173a 0x1e9402c86b7007a 0x202402885c30022) (w 0xe440583390a8a 0xc00480470026 0x19c4003805f009a 0x1fd401c880e800f)) (q (w 0xe4409400b8002 0x2c00d80070ff2 0x12003c0010006 0x402f804d0006) (w 0x142000c0070872 0x1c02f806505ce 0xc2000c7c10002 0x24ac3dc40058aca))) (q (q (w 0x1e00c80010012 0xc4008c5f102d 0x17400380cb0eea 0x1ff2005c0010012) (w 0x32c02687ff00ae 0xc004800b00ba 0xf0c3e188eb000e 0x3401b80ad000e)) (q (w 0x11c020805d01a6 0x402a80190012 0xc3598a428007 0x98c0ad81cf00a6) (w 0x17c026801900aa 0x400480470082 0x1600280008007 0x4002869b0f89)))) (w 0x30012 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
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
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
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
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h14 h15 h28 h44 h58 h59 h64 h76 h78 h79 h91 h100 h114 h123 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u36 := (R u100 Z1818 100)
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
  have u53 := (R (R Z3955 u14 14) u78 78)
  have u117 := (R (R Z3956 u14 14) u78 78)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2613987 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4120,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1213,Z2064,(R u121 Z2933 121)⟩,⟨(R u79 Z346 79),(R Z1446 u76 76),Z2329,Z3246⟩,⟨(R u79 Z757 79),Z1614,Z2485,Z3498⟩,⟨Z1038,(R u37 Z1873 37),(R u114 Z2790 114),Z3794⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4152,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1231,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 (R u114 Z2980 114) 121)⟩,⟨(R u65 Z440 65),Z1501,Z2369,Z3300⟩,⟨Z883,Z1654,Z2607,Z3560⟩,⟨(R u21 Z1081 21),(R u101 Z1933 101),Z2815,Z3903⟩⟩,⟨⟨(R u65 Z115 65),(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z3132 121)⟩,⟨Z505,Z1544,(R Z2408 u15 15),Z3316⟩,⟨Z943,(R u114 Z1755 114),Z2652,Z3641⟩,⟨(R u21 Z1130 21),(R u37 Z1974 37),(R Z2858 u117 117),(R (R Z3958 u14 14) u78 78)⟩⟩,⟨⟨(R u12 Z158 12),(R u91 Z1384 91),(R u100 Z2263 100),Z3199⟩,⟨(R u12 Z566 12),(R u91 Z1584 91),(R u79 Z2428 79),Z3427⟩,⟨Z1002,(R u100 Z1845 100),(R u114 (R u100 Z2685 100) 114),Z3743⟩,⟨Z1182,Z2026,Z2901,Z4043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4124,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1217,(R u57 Z2076 57),(R u121 Z2941 121)⟩,⟨Z402,(R u21 Z1455 21),Z2340,(R Z3260 u123 123)⟩,⟨(R u79 Z776 79),(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3506⟩,⟨(R u21 Z1044 21),(R u101 Z1889 101),Z2794,Z3816⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4164,(R u65 Z66 65),(R u65 Z66 65)⟩,(R (R Z1256 u17 17) u27 27),Z2147,Z3097⟩,⟨(R u65 Z450 65),Z1513,(R Z2379 u78 78),Z3304⟩,⟨(R (R Z906 u17 17) u50 50),Z1658,(R (R Z2616 u59 59) u179 179),Z3603⟩,⟨(R Z1102 u150 150),(R u101 Z1940 101),Z2837,Z3911⟩⟩,⟨⟨(R u65 Z126 65),Z1331,(R Z2219 u123 123),(R u121 Z3144 121)⟩,⟨(R (R Z511 u76 76) u78 78),(R Z1552 u78 78),Z2413,Z3321⟩,⟨(R (R Z962 u17 17) u27 27),Z1782,(R (R Z2670 u36 36) u50 50),Z3651⟩,⟨(R u21 Z1142 21),(R u101 Z1987 101),Z2869,Z4019⟩⟩,⟨⟨(R u100 Z180 100),(R (R u91 Z1392 91) u123 123),(R u37 Z2278 37),Z3207⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),Z1588,Z2444,Z3446⟩,⟨(R (R Z1014 u28 28) u148 148),(R u100 Z1851 100),(R u114 (R u100 Z2689 100) 114),Z3749⟩,⟨Z1192,(R u100 Z2042 100),Z2909,Z4049⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4131,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1222,(R u121 Z2100 121),(R (R u121 Z2945 121) u123 123)⟩,⟨(R u1 Z408 1),(R u85 Z1475 85),(R Z2351 u14 14),Z3292⟩,⟨(R u12 Z796 12),Z1635,(R u114 Z2589 114),Z3522⟩,⟨(R u85 Z1060 85),Z1905,(R u114 Z2798 114),Z3823⟩⟩,⟨⟨(R u65 Z71 65),(R u121 (R u91 Z1274 91) 121),Z2166,(R Z3102 u123 123)⟩,⟨(R u12 Z463 12),(R Z1524 u14 14),Z2385,Z3308⟩,⟨Z923,(R (R Z1734 u33 33) u36 36),Z2636,Z3611⟩,⟨(R u85 Z1106 85),(R u37 Z1959 37),Z2841,(R (R Z3943 u14 14) u78 78)⟩⟩,⟨⟨(R u65 Z130 65),Z1338,Z2250,Z3168⟩,⟨(R (R Z538 u15 15) u27 27),(R (R Z1574 u15 15) u27 27),(R u79 Z2417 79),Z3326⟩,⟨(R u91 Z970 91),(R u100 Z1796 100),(R u114 Z2677 114),Z3666⟩,⟨(R u85 Z1157 85),(R u101 Z1997 101),(R (R Z2884 u64 64) u184 184),Z4027⟩⟩,⟨⟨Z285,(R u91 Z1424 91),(R Z2299 u173 173),Z3211⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u79 Z1595 79),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3473⟩,⟨Z1018,(R u100 Z1859 100),(R u100 Z2693 100),Z3756⟩,⟨Z1197,(R u100 Z2048 100),(R u57 Z2924 57),Z4072⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4138,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1226,(R Z2112 u97 97),(R u121 Z2976 121)⟩,⟨(R u1 Z421 1),(R u85 Z1490 85),Z2358,Z3296⟩,⟨(R u79 Z812 79),Z1645,(R u114 Z2593 114),Z3546⟩,⟨Z1076,(R u37 Z1910 37),Z2811,Z3868⟩⟩,⟨⟨(R u1 Z92 1),Z1305,Z2170,(R u57 Z3111 57)⟩,⟨(R u12 Z475 12),Z1533,Z2394,Z3312⟩,⟨(R u114 Z927 114),(R u100 Z1751 100),(R Z2644 u123 123),Z3633⟩,⟨(R u85 Z1110 85),(R u37 Z1970 37),Z2851,(R (R Z3951 u14 14) u78 78)⟩⟩,⟨⟨Z147,(R u91 Z1372 91),Z2255,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u91 (R u79 Z555 79) 91),(R (R Z1579 u15 15) u27 27),(R u79 Z2424 79),Z3353⟩,⟨(R u91 Z982 91),(R u100 Z1800 100),(R u100 Z2681 100),Z3690⟩,⟨(R u85 Z1168 85),Z2011,Z2894,Z4033⟩⟩,⟨⟨Z333,Z1431,(R u101 Z2316 101),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z660 79),(R u79 Z1599 79),Z2477,Z3491⟩,⟨Z1027,(R u100 Z1867 100),Z2769,Z3769⟩,⟨Z1202,(R u100 Z2054 100),(R u57 Z2928 57),Z4078⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4121,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1214,(R u57 Z2067 57),(R u121 Z2934 121)⟩,⟨(R Z349 u69 69),Z1447,Z2330,Z3252⟩,⟨(R u79 Z772 79),Z1620,Z2486,Z3500⟩,⟨Z1039,(R u37 Z1875 37),(R u114 Z2791 114),Z3810⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4153,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1235,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 (R u114 Z2981 114) 121)⟩,⟨(R u65 Z441 65),Z1504,Z2372,Z3301⟩,⟨Z894,Z1655,Z2610,Z3561⟩,⟨(R u21 Z1083 21),(R u101 Z1934 101),Z2823,Z3907⟩⟩,⟨⟨(R u65 Z116 65),Z1322,(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z3137 121)⟩,⟨(R (R Z506 u76 76) u78 78),(R Z1547 u78 78),Z2409,Z3317⟩,⟨Z946,(R u114 Z1757 114),Z2654,Z3644⟩,⟨(R u21 Z1131 21),(R Z1983 u167 167),Z2859,(R (R Z3959 u14 14) u78 78)⟩⟩,⟨⟨(R Z164 u36 36),(R (R u91 Z1389 91) u123 123),(R u100 Z2266 100),Z3204⟩,⟨(R u12 Z567 12),(R u91 (R u79 Z1585 79) 91),Z2435,Z3428⟩,⟨(R (R Z1010 u28 28) u148 148),(R u100 Z1846 100),(R u114 Z2686 114),Z3745⟩,⟨Z1187,Z2031,Z2906,Z4046⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4126,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1219,(R u57 Z2080 57),(R u121 Z2942 121)⟩,⟨Z403,(R u21 Z1458 21),Z2341,(R Z3262 u123 123)⟩,⟨Z777,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u121 (R u114 Z2516 114) 121),Z3517⟩,⟨(R u21 Z1046 21),(R u101 Z1891 101),Z2795,Z3817⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4165,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u121 (R u91 Z1265 91) 121),Z2156,(R Z3099 u123 123)⟩,⟨Z455,Z1515,(R Z2381 u78 78),Z3305⟩,⟨(R (R Z908 u17 17) u50 50),Z1712,(R (R Z2618 u59 59) u179 179),Z3604⟩,⟨(R u85 Z1103 85),(R u101 Z1941 101),Z2838,Z3914⟩⟩,⟨⟨(R u65 Z127 65),Z1335,(R Z2220 u123 123),(R u121 Z3150 121)⟩,⟨Z512,Z1553,Z2414,Z3322⟩,⟨(R u91 Z967 91),Z1785,(R u114 Z2674 114),Z3661⟩,⟨(R u21 Z1144 21),(R u101 Z1988 101),(R (R Z2880 u64 64) u184 184),Z4023⟩⟩,⟨⟨(R u100 Z183 100),(R (R u91 Z1393 91) u123 123),(R u37 Z2281 37),Z3208⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R u79 Z1589 79),Z2450,Z3447⟩,⟨(R (R Z1015 u28 28) u148 148),(R u100 Z1853 100),(R u100 Z2690 100),Z3752⟩,⟨Z1193,(R u100 Z2043 100),Z2910,Z4068⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4132,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1223,(R u121 Z2102 121),(R u121 Z2973 121)⟩,⟨(R u1 Z414 1),(R u85 Z1482 85),(R Z2353 u14 14),Z3293⟩,⟨Z797,Z1640,(R u114 Z2590 114),Z3524⟩,⟨(R u85 Z1062 85),(R u37 Z1906 37),Z2799,Z3825⟩⟩,⟨⟨Z87,(R u121 (R u91 Z1277 91) 121),Z2167,(R Z3103 u123 123)⟩,⟨Z469,(R Z1525 u14 14),Z2387,Z3309⟩,⟨(R u114 Z924 114),(R (R (R Z1735 u33 33) u36 36) u50 50),Z2639,Z3612⟩,⟨(R u85 Z1107 85),(R u37 Z1960 37),Z2842,(R (R Z3944 u14 14) u78 78)⟩⟩,⟨⟨Z139,Z1339,(R u100 Z2251 100),Z3178⟩,⟨(R u91 (R u79 Z550 79) 91),(R Z1575 u27 27),(R u79 Z2418 79),Z3327⟩,⟨(R u91 Z971 91),(R u100 Z1797 100),Z2678,Z3668⟩,⟨(R u85 Z1159 85),(R u101 Z1998 101),(R (R Z2885 u64 64) u184 184),Z4030⟩⟩,⟨⟨Z289,(R u91 Z1425 91),(R u101 Z2304 101),Z3227⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u91 (R u79 Z1596 79) 91),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3475⟩,⟨Z1022,(R u100 Z1862 100),Z2753,Z3757⟩,⟨Z1199,(R u100 Z2049 100),(R u57 Z2925 57),Z4075⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4139,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1227,Z2117,(R u121 (R u114 Z2977 114) 121)⟩,⟨(R Z429 u137 137),(R u85 Z1493 85),Z2361,Z3297⟩,⟨(R u79 Z813 79),Z1647,Z2594,Z3553⟩,⟨(R u21 Z1077 21),(R u37 Z1911 37),Z2812,(R (R Z3896 u14 14) u78 78)⟩⟩,⟨⟨(R u1 Z102 1),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2181,(R u57 Z3112 57)⟩,⟨Z479,Z1537,Z2399,Z3313⟩,⟨(R u114 Z929 114),(R u114 (R u100 Z1752 100) 114),(R Z2645 u123 123),Z3635⟩,⟨(R u85 Z1111 85),(R u37 Z1971 37),(R Z2853 u117 117),(R (R Z3952 u14 14) u78 78)⟩⟩,⟨⟨(R u12 Z149 12),(R u91 Z1373 91),(R u100 Z2257 100),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z556 79),(R u91 Z1580 91),Z2425,Z3357⟩,⟨(R Z985 u81 81),(R u100 Z1801 100),Z2682,Z3692⟩,⟨(R u85 Z1170 85),Z2019,Z2895,Z4035⟩⟩,⟨⟨(R u79 Z334 79),Z1433,(R u101 Z2320 101),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R (R Z669 u69 69) u78 78),Z1606,Z2482,Z3493⟩,⟨Z1029,(R u100 Z1868 100),(R (R Z2774 u50 50) u53 53),Z3773⟩,⟨Z1203,(R u100 Z2055 100),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4114⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z4122,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z1215,(R u57 Z2070 57),(R u121 Z2939 121)⟩,⟨(R Z376 u136 136),(R u21 Z1449 21),Z2332,(R Z3258 u123 123)⟩,⟨(R u79 Z774 79),(R (R Z1627 u28 28) u160 160),Z2487,Z3501⟩,⟨Z1040,(R u37 Z1879 37),(R u114 Z2792 114),Z3811⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4162,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u57 Z1242 57),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z2982 121)⟩,⟨(R u65 Z446 65),Z1507,(R Z2377 u78 78),Z3302⟩,⟨Z897,Z1656,Z2613,Z3598⟩,⟨(R u21 Z1084 21),(R u101 Z1937 101),Z2824,Z3908⟩⟩,⟨⟨(R u65 Z117 65),Z1325,(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z3138 121)⟩,⟨(R (R Z507 u76 76) u78 78),(R Z1549 u78 78),Z2411,Z3318⟩,⟨(R (R Z957 u17 17) u27 27),(R u114 Z1758 114),Z2656,Z3645⟩,⟨(R u21 Z1133 21),(R u101 Z1985 101),Z2862,(R (R Z3960 u14 14) u78 78)⟩⟩,⟨⟨(R u100 Z174 100),(R (R u91 Z1390 91) u123 123),(R Z2272 u76 76),Z3205⟩,⟨(R u12 Z570 12),(R u91 Z1586 91),Z2437,Z3430⟩,⟨(R (R Z1011 u28 28) u148 148),(R u100 Z1848 100),(R u114 (R u100 Z2687 100) 114),Z3746⟩,⟨Z1189,(R Z2033 u36 36),Z2907,Z4047⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4129,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z1220,(R u121 Z2093 121),(R u121 Z2943 121)⟩,⟨Z404,(R u21 Z1462 21),Z2343,(R Z3263 u123 123)⟩,⟨(R u12 Z794 12),(R (R (R Z1632 u28 28) u64 64) u160 160),(R u114 Z2574 114),Z3519⟩,⟨(R u21 Z1050 21),(R u101 Z1895 101),(R u114 Z2796 114),Z3820⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4166,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u121 Z1268 121),Z2164,(R Z3100 u123 123)⟩,⟨Z459,Z1518,Z2382,Z3306⟩,⟨Z920,Z1730,(R (R Z2619 u59 59) u179 179),Z3608⟩,⟨(R u85 Z1104 85),Z1957,Z2839,Z3916⟩⟩,⟨⟨(R u65 Z128 65),Z1336,(R Z2221 u123 123),(R Z3155 u117 117)⟩,⟨(R u12 Z516 12),Z1557,(R u79 Z2415 79),Z3323⟩,⟨Z968,(R (R Z1787 u33 33) u36 36),(R u114 Z2675 114),Z3663⟩,⟨(R Z1154 u151 151),(R u101 Z1995 101),(R (R Z2881 u64 64) u184 184),Z4024⟩⟩,⟨⟨(R u100 Z186 100),(R u91 Z1421 91),(R u37 Z2284 37),Z3209⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R u91 (R u79 Z1591 79) 91),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3449⟩,⟨Z1016,(R u100 Z1854 100),Z2691,Z3753⟩,⟨Z1195,(R u100 Z2044 100),Z2911,Z4069⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4134,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1224,(R u121 Z2106 121),(R u121 (R u114 Z2974 114) 121)⟩,⟨(R u1 Z417 1),(R u85 Z1487 85),(R Z2354 u14 14),Z3294⟩,⟨(R (R Z801 u14 14) u15 15),Z1641,(R u114 Z2591 114),Z3525⟩,⟨(R u85 Z1066 85),(R u37 Z1907 37),(R Z2803 u117 117),Z3854⟩⟩,⟨⟨(R u1 Z90 1),(R u121 Z1280 121),Z2168,Z3105⟩,⟨(R u12 Z473 12),Z1527,Z2388,Z3310⟩,⟨(R u114 Z925 114),(R u100 Z1749 100),(R Z2641 u123 123),Z3613⟩,⟨(R u85 Z1108 85),(R u37 Z1961 37),Z2849,(R (R Z3946 u14 14) u78 78)⟩⟩,⟨⟨Z141,Z1340,Z2252,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z551 79),(R (R Z1576 u15 15) u27 27),Z2420,Z3328⟩,⟨Z972,(R u100 Z1798 100),(R u100 Z2679 100),Z3670⟩,⟨(R u85 Z1166 85),(R u101 Z2000 101),Z2887,Z4031⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R u91 Z1427 91),(R u101 Z2310 101),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u91 Z1597 91),Z2464,Z3488⟩,⟨Z1024,(R u100 Z1865 100),Z2767,Z3765⟩,⟨Z1200,(R u100 Z2050 100),(R u57 Z2926 57),Z4076⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4140,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1228,Z2135,(R u121 Z2978 121)⟩,⟨(R u65 Z434 65),Z1496,Z2366,Z3298⟩,⟨Z823,Z1650,Z2600,Z3557⟩,⟨(R u21 Z1078 21),(R u37 Z1913 37),Z2813,Z3900⟩⟩,⟨⟨(R u1 Z103 1),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2188,(R u57 Z3117 57)⟩,⟨(R Z484 u14 14),Z1539,(R Z2404 u15 15),Z3314⟩,⟨(R Z930 u81 81),(R u100 Z1753 100),(R Z2646 u123 123),Z3637⟩,⟨(R u85 Z1112 85),(R u37 Z1972 37),(R Z2855 u117 117),(R (R Z3954 u14 14) u78 78)⟩⟩,⟨⟨(R u12 Z152 12),(R u91 Z1375 91),(R u100 Z2260 100),Z3187⟩,⟨(R u91 (R u79 Z557 79) 91),(R u79 Z1582 79),(R u79 Z2426 79),Z3417⟩,⟨Z989,Z1811,(R u100 Z2683 100),Z3694⟩,⟨(R u85 Z1171 85),Z2020,Z2899,Z4039⟩⟩,⟨⟨(R u79 Z335 79),Z1435,(R u101 Z2322 101),Z3239⟩,⟨(R u79 Z751 79),Z1608,Z2483,Z3495⟩,⟨Z1036,(R u100 Z1869 100),(R (R Z2776 u50 50) u53 53),Z3774⟩,⟨Z1205,(R u100 Z2056 100),(R u121 Z2931 121),Z4115⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4123,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1216,(R u57 Z2074 57),(R u121 Z2940 121)⟩,⟨Z401,(R u21 Z1452 21),Z2335,(R Z3259 u123 123)⟩,⟨(R u79 Z775 79),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2488,Z3505⟩,⟨Z1041,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2793,Z3813⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4163,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u57 Z1245 57),Z2144,Z3052⟩,⟨(R u65 Z447 65),Z1511,(R Z2378 u78 78),Z3303⟩,⟨Z900,Z1657,(R (R Z2615 u59 59) u179 179),Z3602⟩,⟨(R u21 Z1085 21),(R u101 Z1939 101),(R Z2829 u53 53),Z3909⟩⟩,⟨⟨(R u65 Z118 65),Z1328,(R Z2217 u123 123),(R u121 Z3143 121)⟩,⟨(R (R Z508 u76 76) u78 78),(R Z1550 u78 78),(R u79 Z2412 79),Z3319⟩,⟨(R (R Z960 u17 17) u27 27),Z1765,Z2665,Z3649⟩,⟨(R u21 Z1140 21),(R u101 Z1986 101),Z2863,Z4017⟩⟩,⟨⟨(R u100 Z177 100),(R (R u91 Z1391 91) u123 123),Z2276,Z3206⟩,⟨(R u12 Z576 12),(R u79 Z1587 79),Z2439,Z3441⟩,⟨(R (R Z1013 u28 28) u148 148),(R u100 Z1849 100),(R u114 Z2688 114),Z3747⟩,⟨Z1191,(R Z2034 u36 36),Z2908,Z4048⟩⟩⟩,⟨⟨⟨⟨Z35,Z4130,Z35,Z35⟩,Z1221,(R u121 Z2096 121),(R u121 Z2944 121)⟩,⟨Z405,(R Z1470 u157 157),Z2346,Z3291⟩,⟨(R u12 Z795 12),Z1634,(R u114 Z2588 114),Z3521⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u114 Z2797 114),Z3821⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4167,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u121 Z1271 121),Z2165,(R Z3101 u123 123)⟩,⟨(R u12 Z462 12),(R Z1521 u14 14),Z2383,Z3307⟩,⟨(R u114 Z922 114),(R (R (R Z1733 u33 33) u36 36) u50 50),Z2630,Z3610⟩,⟨(R u85 Z1105 85),Z1958,Z2840,Z3917⟩⟩,⟨⟨(R u65 Z129 65),Z1337,(R Z2222 u123 123),Z3158⟩,⟨(R u12 Z521 12),Z1562,Z2416,Z3325⟩,⟨Z969,(R (R Z1788 u33 33) u36 36),(R u114 (R u100 Z2676 100) 114),Z3665⟩,⟨(R u85 Z1156 85),(R u101 Z1996 101),(R Z2882 u184 184),Z4025⟩⟩,⟨⟨(R Z188 u76 76),(R u91 Z1422 91),(R u37 Z2287 37),Z3210⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R u91 Z1592 91),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3469⟩,⟨Z1017,(R u100 Z1855 100),(R u100 Z2692 100),Z3755⟩,⟨Z1196,Z2045,(R u57 Z2923 57),Z4070⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4137,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1225,(R u121 Z2109 121),(R u121 Z2975 121)⟩,⟨(R u1 Z420 1),(R u85 Z1488 85),Z2356,Z3295⟩,⟨(R u79 Z811 79),Z1643,(R u114 Z2592 114),Z3545⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u37 Z1908 37),Z2806,Z3866⟩⟩,⟨⟨(R u1 Z91 1),Z1288,Z2169,(R u57 Z3106 57)⟩,⟨(R u12 Z474 12),Z1530,Z2390,Z3311⟩,⟨Z926,(R u114 (R u100 Z1750 100) 114),(R Z2642 u123 123),Z3632⟩,⟨(R u85 Z1109 85),(R u37 Z1969 37),Z2850,(R (R Z3950 u14 14) u78 78)⟩⟩,⟨⟨(R u12 Z146 12),(R u91 Z1369 91),(R u100 Z2254 100),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u91 Z554 91),(R (R Z1578 u15 15) u27 27),(R u79 Z2421 79),Z3351⟩,⟨(R u91 Z980 91),(R u100 Z1799 100),Z2680,Z3689⟩,⟨(R u85 Z1167 85),Z2009,Z2888,Z4032⟩⟩,⟨⟨(R u79 Z331 79),(R u91 Z1429 91),(R u101 Z2311 101),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z656 79),(R u91 (R u79 Z1598 79) 91),Z2475,Z3489⟩,⟨Z1026,(R u100 Z1866 100),Z2768,Z3767⟩,⟨Z1201,Z2051,(R u57 Z2927 57),Z4077⟩⟩⟩,⟨⟨⟨⟨(R Z61 u130 130),Z4150,(R Z61 u130 130),(R Z61 u130 130)⟩,Z1230,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z2979 121)⟩,⟨(R u65 Z437 65),Z1500,Z2367,Z3299⟩,⟨(R (R Z829 u76 76) u78 78),Z1653,Z2606,Z3559⟩,⟨(R u21 Z1080 21),(R u101 Z1932 101),Z2814,Z3901⟩⟩,⟨⟨(R u1 Z104 1),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u57 Z3118 57)⟩,⟨Z495,Z1541,(R Z2406 u15 15),Z3315⟩,⟨Z936,(R u114 (R u100 Z1754 100) 114),Z2647,Z3639⟩,⟨Z1129,(R u37 Z1973 37),(R Z2856 u117 117),(R (R Z3957 u14 14) u78 78)⟩⟩,⟨⟨(R u12 Z155 12),(R u91 Z1381 91),Z2261,Z3198⟩,⟨(R u91 Z558 91),Z1583,(R u79 Z2427 79),Z3425⟩,⟨Z1001,(R Z1817 u97 97),(R u114 Z2684 114),Z3742⟩,⟨Z1180,Z2025,Z2900,Z4041⟩⟩,⟨⟨(R u79 Z343 79),Z1438,Z2325,Z3245⟩,⟨(R u79 Z755 79),Z1609,Z2484,Z3496⟩,⟨Z1037,(R u100 Z1870 100),(R (R Z2778 u50 50) u53 53),Z3793⟩,⟨Z1206,Z2057,(R u121 Z2932 121),Z4117⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
