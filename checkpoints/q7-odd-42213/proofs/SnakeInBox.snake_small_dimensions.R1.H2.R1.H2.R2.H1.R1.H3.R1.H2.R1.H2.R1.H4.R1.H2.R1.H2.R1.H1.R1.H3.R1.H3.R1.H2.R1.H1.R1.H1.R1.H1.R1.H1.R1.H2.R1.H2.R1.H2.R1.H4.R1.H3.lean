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
private def s2612747 : Store4 := (node (node (node (node (node (lf 57349) (lf 62125695672361) (lf 6376104027) (lf 3293515)) (node (lf 112161729912964) (lf 33539064504349) (lf 9445746397716005191888) (lf 983068)) (node (lf 1270046982634954770) (lf 1614019) (lf 132507191861423) (lf 123158187999296)) (node (lf 26940786647049) (lf 7449862223) (lf 3252619) (lf 1032299))) (node (node (lf 1409359877) (lf 132503030833321) (lf 68725987057749) (lf 3342687)) (node (lf 7674638256168252850312) (lf 106115557187765) (lf 61029808365607) (lf 1335382)) (node (lf 1318945) (lf 56630687883271) (lf 9445818464107210014928) (lf 876611)) (node (lf 483373) (lf 53331750412305) (lf 3178785) (lf 483373))) (node (node (lf 1105927) (lf 32988906012708) (lf 139103322218709) (lf 3219847)) (node (lf 5704425491) (lf 12953575599) (lf 1925227) (lf 1335422)) (node (lf 1335331) (lf 745551) (lf 8523833435) (lf 15772319828)) (node (lf 7315234853) (lf 132506252353741) (lf 3244331) (lf 7315234853))) (node (node (lf 1122313) (lf 12953526441) (lf 15101321435) (lf 138548129792016)) (node (lf 116558232961156) (lf 141300197728441) (lf 16175177901) (lf 12080144436)) (node (lf 11342749829) (lf 7315497029) (lf 69827176546398) (lf 131956428636256)) (node (lf 7449468967) (lf 50583239688212) (lf 3277119) (lf 7449468967)))) (node (node (node (lf 9518817198302440767492) (lf 62126769446953) (lf 6376087579) (lf 3244369)) (node (lf 113811198713999) (lf 35738221977629) (lf 9445746397715736690848) (lf 11275624488)) (node (lf 51129505521685) (lf 11953868503918561476612) (lf 62129856946257) (lf 131954281152576)) (node (lf 468400752277356552) (lf 14966989007) (lf 3326211) (lf 16107159664))) (node (node (lf 4630618117) (lf 106114751733905) (lf 68725987057693) (lf 3178861)) (node (lf 3422724115) (lf 139101174472885) (lf 495453140528414758) (lf 1335398)) (node (lf 35736342732817) (lf 113263053914246) (lf 9445818464106941382832) (lf 16107044931)) (node (lf 10994736881380318609442) (lf 62127843418129) (lf 3195173) (lf 10994736881380318609442))) (node (node (lf 2617368583) (lf 101716973625493) (lf 1135030266232520908) (lf 92368640737296)) (node (lf 3557007381) (lf 1564847) (lf 1007723) (lf 13087604776)) (node (lf 811043) (lf 1679555) (lf 68727664902236) (lf 14228111444)) (node (lf 12685025453) (lf 16174948497) (lf 3178801) (lf 12685025453))) (node (node (lf 2751537157) (lf 4094124083) (lf 53332690051153) (lf 11274616860)) (node (lf 1252047976952643590) (lf 141300197695665) (lf 16980484269) (lf 123157382692916)) (node (lf 1368103) (lf 15906513101) (lf 141304224686305) (lf 876646)) (node (lf 16040468655) (lf 118761551593620) (lf 3178821) (lf 16040468655)))) (node (node (node (lf 1204359) (lf 91882494582086001678942224) (lf 1810525) (lf 3178845)) (node (lf 1187857) (lf 68723839311901) (lf 15906414757) (lf 12886237248)) (node (lf 3394471143134332141588) (lf 13758931077) (lf 508967238281003088) (lf 14227767363)) (node (lf 97318121808009) (lf 16040714439) (lf 3326217) (lf 97318121808009))) (node (node (lf 9463472261) (lf 7084346957107568115856) (lf 68725718491165) (lf 3342701)) (node (lf 3025491222364862709779) (lf 1135011022429913260) (lf 66528037642343) (lf 1925283)) (node (lf 6509830161) (lf 972891882010476680) (lf 1007667) (lf 16912449603)) (node (lf 1532079) (lf 15101206735) (lf 3326245) (lf 1532079))) (node (node (lf 10134560903) (lf 103366442524820) (lf 69825498701915) (lf 116557896908816)) (node (lf 5704687637) (lf 35738356162593) (lf 68727060930637) (lf 11275124776)) (node (lf 29140078370853) (lf 1925327) (lf 141304224653533) (lf 1925206)) (node (lf 11611185293) (lf 5704933395) (lf 3227955) (lf 11611185293))) (node (node (lf 11342520455) (lf 4501284810151336230938) (lf 53332622934096) (lf 1597468)) (node (lf 1543675913) (lf 9445602264933595480224) (lf 62129856897103) (lf 131953475846196)) (node (lf 10847144907794593103878) (lf 8707854109071898083468) (lf 141304157569248) (lf 16912449638)) (node (lf 16040583343) (lf 52232641372183) (lf 3211591) (lf 16040583343)))) (node (node (node (lf 1597587) (lf 106114751783057) (lf 68725718605909) (lf 3342685)) (node (lf 2951695242168969035784) (lf 68723570745373) (lf 15570862244) (lf 1597603)) (node (lf 999887088542466190) (lf 14295867589) (lf 132507192107217) (lf 15033172035)) (node (lf 8560118005452542083208) (lf 16040714383) (lf 3293463) (lf 8560118005452542083208))) (node (node (lf 10000375941) (lf 3557187603) (lf 123709890978005) (lf 3309935)) (node (lf 84672462880915) (lf 1432179870104240174) (lf 1974505) (lf 1335416)) (node (lf 12953329809) (lf 1044953874766004360) (lf 67076786634802) (lf 14227783764)) (node (lf 3288703013) (lf 123709085573265) (lf 3309863) (lf 3288703013))) (node (node (lf 11208351879) (lf 1368215) (lf 69825364451415) (lf 9664552976)) (node (lf 83418980840616371454885892) (lf 35738289045536) (lf 13429734148749316948012) (lf 11275272232)) (node (lf 10773132750418740527108) (lf 5436448837) (lf 139104060407996) (lf 1032278)) (node (lf 3288719399) (lf 51132995510293) (lf 3277117) (lf 3288719399))) (node (node (lf 756683911430455428) (lf 1548349) (lf 53332488618016) (lf 835612)) (node (lf 2147663892) (lf 565315) (lf 69826438291535) (lf 12885450816)) (node (lf 783718705347707014) (lf 7449747535) (lf 3162371) (lf 983147)) (node (lf 62125695688745) (lf 51682885550102) (lf 3162443) (lf 62125695688745))))) (node (node (node (node (lf 155653) (lf 35737416605713) (lf 6241869907) (lf 3342667)) (node (lf 9731956871) (lf 68723570860085) (lf 8302034753247350751392) (lf 16912449564)) (node (lf 1270064574820999186) (lf 1630403) (lf 131957436268718) (lf 12885737536)) (node (lf 468400752277372964) (lf 7449731087) (lf 3260675) (lf 1925246))) (node (node (lf 2483101701) (lf 106114751766673) (lf 53332555767837) (lf 3228003)) (node (lf 7674638256168252833928) (lf 139101174472891) (lf 56631493189671) (lf 15033172003)) (node (lf 2214830097) (lf 12027664488512300269574) (lf 9445818464107210014896) (lf 1925187)) (node (lf 876589) (lf 62127843434513) (lf 3293473) (lf 876589))) (node (node (lf 1543577607) (lf 32988906012692) (lf 139103322218701) (lf 9663905808)) (node (lf 29139004465171) (lf 1581247) (lf 893035) (lf 98967321215016)) (node (lf 303139) (lf 876635) (lf 8523833403) (lf 131955623329876)) (node (lf 7315365933) (lf 123709085556881) (lf 3260715) (lf 7315365933))) (node (node (lf 1140924423) (lf 106115288703145) (lf 15101321423) (lf 9664708624)) (node (lf 1237015) (lf 141300197728433) (lf 139104396091565) (lf 13087703092)) (node (lf 12148121765) (lf 7315628109) (lf 69827176546366) (lf 15033368672)) (node (lf 7449600047) (lf 121510599237781) (lf 3309887) (lf 7449600047)))) (node (node (node (lf 1106053) (lf 62125695639569) (lf 4501428942933745877018) (lf 3260753)) (node (lf 11745222791) (lf 68723839311925) (lf 9445746396616225063072) (lf 12080021539)) (node (lf 51131384602653) (lf 1459208065340948484) (lf 62129856946225) (lf 12885884992)) (node (lf 97318121824421) (lf 16040730831) (lf 3350935) (lf 16912449656))) (node (node (lf 2483200005) (lf 132504104607913) (lf 68725718556749) (lf 3195245)) (node (lf 1812127763) (lf 139101174472877) (lf 468430992672604198) (lf 876579)) (node (lf 53328528777233) (lf 15638143175) (lf 9445818463007429755056) (lf 16107724912)) (node (lf 1433773) (lf 62128917192721) (lf 3227941) (lf 1433773))) (node (node (lf 2617434119) (lf 103915996881045) (lf 1135028616763703500) (lf 98965710602256)) (node (lf 5704491029) (lf 1581121) (lf 1941739) (lf 116559507521576)) (node (lf 1351843) (lf 1925325) (lf 68727664902204) (lf 15033172054)) (node (lf 11879686285) (lf 132506252353681) (lf 3211569) (lf 11879686285))) (node (node (lf 2751602697) (lf 4228341811) (lf 53332690051105) (lf 12080021532)) (node (lf 1237139) (lf 7121298999747529801888) (lf 9298240007368015970476) (lf 12080431156)) (node (lf 56628003282983) (lf 15906480325) (lf 141304224686273) (lf 1925222)) (node (lf 12819226791) (lf 120960574849172) (lf 3227973) (lf 12819226791)))) (node (node (node (lf 1335431) (lf 106114751783081) (lf 53332555817045) (lf 3195229)) (node (lf 44533509398537) (lf 33538661785629) (lf 15839592644) (lf 548899)) (node (lf 3394471143134332092428) (lf 1745093) (lf 508967238281003056) (lf 14228676692)) (node (lf 101716168319113) (lf 13893165199) (lf 3244301) (lf 101716168319113))) (node (node (lf 10000343173) (lf 8855301943827497320616) (lf 105180088500219139439820828) (lf 3211631)) (node (lf 10134659219) (lf 1564735) (lf 62129454243881) (lf 16107044899)) (node (lf 6510092321) (lf 1044949476048404616) (lf 811091) (lf 16913031292)) (node (lf 1925295) (lf 16174948559) (lf 3211559) (lf 1925295))) (node (node (lf 11208302727) (lf 101167217803412) (lf 53332690001999) (lf 9664380944)) (node (lf 29139004465157) (lf 35738221944865) (lf 68727060930605) (lf 11275165736)) (node (lf 29139809902597) (lf 1794243) (lf 140754468831452) (lf 16107044950)) (node (lf 15906218149) (lf 6107619411) (lf 3277107) (lf 15906218149))) (node (node (lf 9731907717) (lf 12819341499) (lf 436900847076114464) (lf 14227767324)) (node (lf 2214780937) (lf 9445602264933327044768) (lf 62129856897071) (lf 12080578612)) (node (lf 11745435815) (lf 1695823) (lf 141304157569216) (lf 1032294)) (node (lf 8781505959783715618958) (lf 51682885648454) (lf 3227975) (lf 8781505959783715618958)))) (node (node (node (lf 873787397950718084) (lf 132504104607919) (lf 51133398294557) (lf 3211615)) (node (lf 6493974569610265067656) (lf 95507501207548606221221916) (lf 15839297700) (lf 14227767331)) (node (lf 999903581619568790) (lf 14295801989) (lf 141303419347153) (lf 15033983072)) (node (lf 8560118009301034123400) (lf 8781650092566125265038) (lf 3326231) (lf 8560118009301034123400))) (node (node (lf 11074117765) (lf 11289668610479358230546) (lf 139103322218715) (lf 3342703)) (node (lf 1220629) (lf 1432213954964701230) (lf 16175145129) (lf 16912449571)) (node (lf 15100813457) (lf 647245) (lf 8523849851) (lf 123159530176596)) (node (lf 4094042157) (lf 132505178595473) (lf 3326247) (lf 4094042157))) (node (node (lf 13355901063) (lf 104465954029718) (lf 69825364418639) (lf 15771762704)) (node (lf 117110136283283) (lf 35738154827808) (lf 13429788191944845393964) (lf 138549740404776)) (node (lf 99517413531813) (lf 6241787981) (lf 1153060608667254972) (lf 15033221216)) (node (lf 4228259887) (lf 50583239802948) (lf 3309885) (lf 4228259887))) (node (node (lf 15944059559941) (lf 35738222026805) (lf 141302345490653) (lf 876572)) (node (lf 1476558856) (lf 581699) (lf 69826438291503) (lf 13087801408)) (node (lf 1384489) (lf 6375989319) (lf 3187075) (lf 1925240)) (node (lf 35737416622097) (lf 15101272277) (lf 3195211) (lf 35737416622097))))) (node (node (node (node (lf 548869) (lf 62126769446957) (lf 8255152219) (lf 3178833)) (node (lf 11745239183) (lf 68723570860061) (lf 9445746397716005191840) (lf 1032220)) (node (lf 1270064576834265106) (lf 1613893) (lf 131407344681134) (lf 12885778496)) (node (lf 468396903785332744) (lf 4058707078566841466894) (lf 3293443) (lf 16107110512))) (node (node (lf 4630585349) (lf 132504104607917) (lf 68725987057741) (lf 3309923)) (node (lf 1204243) (lf 139100906021045) (lf 61029808136231) (lf 15033720928)) (node (lf 4362346525) (lf 12027736546106338197510) (lf 8892402629997261095088) (lf 1597547)) (node (lf 876591) (lf 62128917192781) (lf 3326241) (lf 876591))) (node (node (lf 2617319431) (lf 29140413874196) (lf 139103053717709) (lf 9663963152)) (node (lf 46732801122323) (lf 12953575599) (lf 909419) (lf 105564391079976)) (node (lf 319523) (lf 12175328519692063703106) (lf 2072701) (lf 14228062292)) (node (lf 3984766962290204639244) (lf 16175079633) (lf 3309867) (lf 3984766962290204639244))) (node (node (lf 2751537159) (lf 105565532881064) (lf 123160269373646) (lf 286748)) (node (lf 5838659603) (lf 141300197728417) (lf 132507057627309) (lf 116560312827956)) (node (lf 12148056197) (lf 6241755149) (lf 69827176415294) (lf 138553498501216)) (node (lf 11879702695) (lf 120960776315076) (lf 3326271) (lf 11879702695)))) (node (node (node (lf 1335429) (lf 62126769446929) (lf 14967070875) (lf 3293521)) (node (lf 13892968591) (lf 35738221912093) (lf 13060772241828601151522) (lf 12080930868)) (node (lf 51131384569877) (lf 14295867589) (lf 62129856716849) (lf 138551351017536)) (node (lf 92919941079177) (lf 14027448463) (lf 3178761) (lf 1032312))) (node (node (lf 4630683653) (lf 132503030800529) (lf 51132995575837) (lf 3244397)) (node (lf 3422740499) (lf 139100905971885) (lf 495453140528185382) (lf 1925155)) (node (lf 53330676293661) (lf 14564335753) (lf 1007715) (lf 983107)) (node (lf 1417379) (lf 12396644407632502292496) (lf 3260709) (lf 1417379))) (node (node (lf 4764917767) (lf 846777897163456660) (lf 1826911) (lf 105562780467216)) (node (lf 3556941829) (lf 35738356260913) (lf 1958123) (lf 11274993704)) (node (lf 1368227) (lf 1695939) (lf 68727664771132) (lf 835670)) (node (lf 15906250925) (lf 5839167571) (lf 3244337) (lf 15906250925))) (node (node (lf 9740061023700435124228) (lf 4228341787) (lf 53332689952801) (lf 12885426204)) (node (lf 1237127) (lf 9445602264933595545776) (lf 1957999) (lf 12080472116)) (node (lf 56627600613383) (lf 15906611405) (lf 141304224555201) (lf 16107044966)) (node (lf 11745419407) (lf 990910679573102740) (lf 3293509) (lf 11745419407)))) (node (node (node (lf 1597575) (lf 97318524493969) (lf 68725987057755) (lf 3277149)) (node (lf 44533509529617) (lf 68723570810925) (lf 15839592612) (lf 1597475)) (node (lf 10805797015) (lf 14295801989) (lf 508967238012370992) (lf 704579)) (node (lf 6789194545579406164104) (lf 16040845519) (lf 3277077) (lf 6789194545579406164104))) (node (node (lf 11074084997) (lf 8855234388183685070992) (lf 105181121531399715726917660) (lf 3244399)) (node (lf 10403094675) (lf 69823350956091) (lf 66527500754985) (lf 16107462768)) (node (lf 53330676293649) (lf 1044953874094915720) (lf 811059) (lf 1032259)) (node (lf 1925307) (lf 14027448465) (lf 3227943) (lf 1925307))) (node (node (lf 13355786375) (lf 103366241058964) (lf 69825498701911) (lf 123154966773776)) (node (lf 46732801187861) (lf 35738289143856) (lf 68726792233005) (lf 15771959336)) (node (lf 29140078338053) (lf 1925339) (lf 140754468831420) (lf 983126)) (node (lf 12684992653) (lf 5839151123) (lf 3309875) (lf 12684992653))) (node (node (lf 11342520453) (lf 12685107355) (lf 53332622934048) (lf 704540)) (node (lf 2214764553) (lf 9445602263833815416992) (lf 69826572574799) (lf 138550545711156)) (node (lf 11342766215) (lf 5436465223) (lf 141304157438144) (lf 16107044971)) (node (lf 1450033) (lf 51682885648406) (lf 3293511) (lf 1450033)))) (node (node (node (lf 1089541) (lf 132503030849681) (lf 68725718605853) (lf 3244383)) (node (lf 7674566190327676371080) (lf 95509714830349899919622172) (lf 61029942616135) (lf 14228414548)) (node (lf 999903581619568782) (lf 1630279) (lf 132507057660081) (lf 835651)) (node (lf 8560118009301034107016) (lf 1712209) (lf 3162395) (lf 8560118009301034107016))) (node (node (lf 11074183301) (lf 1482805) (lf 139103053766869) (lf 3252619)) (node (lf 1946329107) (lf 12953575611) (lf 1908905) (lf 16912769148)) (node (lf 15101075617) (lf 745549) (lf 8389615707) (lf 14227914836)) (node (lf 7315267629) (lf 15101206733) (lf 3162411) (lf 7315267629))) (node (node (lf 13356032135) (lf 12953526453) (lf 12913153249393756520526) (lf 131951059927056)) (node (lf 117110136283269) (lf 106115691421857) (lf 16980517101) (lf 11275321384)) (node (lf 99517145063557) (lf 7315529805) (lf 69827243532351) (lf 15033262176)) (node (lf 7449485359) (lf 50583239802900) (lf 3326269) (lf 7449485359))) (node (node (lf 42333143965709) (lf 35738222026781) (lf 141302345490649) (lf 1925148)) (node (lf 2147663880) (lf 680003) (lf 110620845065368920025317422) (lf 116561118134336)) (node (lf 26940786663461) (lf 7449731143) (lf 3195139) (lf 16912449643)) (node (lf 62126769446959) (lf 15034163412) (lf 3244363) (lf 62126769446959))))) (node (node (node (node (lf 155655) (lf 35737416572945) (lf 6376087635) (lf 3211601)) (node (lf 13892722831) (lf 35738221977645) (lf 9445746397716005126304) (lf 11274616867)) (node (lf 12550627475) (lf 46734412128261) (lf 1974385) (lf 15772155968)) (node (lf 468400752277372936) (lf 14027448519) (lf 3318163) (lf 138554572243056))) (node (node (lf 1409392645) (lf 132503030833297) (lf 53332555702301) (lf 3342691)) (node (lf 1543675923) (lf 106115557138605) (lf 495453140528414790) (lf 835619)) (node (lf 6509830173) (lf 13893165191) (lf 9445818464107209818288) (lf 1925315)) (node (lf 876603) (lf 53331750395921) (lf 3178789) (lf 876603))) (node (node (lf 4764803079) (lf 32988905898004) (lf 1008927827197329612) (lf 10939924496)) (node (lf 1946329093) (lf 1564859) (lf 876643) (lf 11274838056)) (node (lf 417827) (lf 1695949) (lf 68726792364093) (lf 138552693194836)) (node (lf 11879686309) (lf 15101206673) (lf 3326251) (lf 11879686309))) (node (node (lf 1140924421) (lf 4228358203) (lf 1843297) (lf 1335324)) (node (lf 5838659591) (lf 106115288670369) (lf 16980484301) (lf 12080300084)) (node (lf 6641602578041397330052) (lf 14832771277) (lf 69826371108926) (lf 15033417824)) (node (lf 12819243183) (lf 120960776315028) (lf 3350935) (lf 12819243183)))) (node (node (node (lf 1597573) (lf 91880723694654925561987088) (lf 122060556427418) (lf 3342673)) (node (lf 927837190414786694) (lf 68723839311917) (lf 15906709669) (lf 12885426211)) (node (lf 2213753419977885646860) (lf 1679557) (lf 62129722499121) (lf 12885934144)) (node (lf 128104984289447) (lf 14966972615) (lf 3211529) (lf 16912466044))) (node (node (lf 4630814725) (lf 132504104607889) (lf 68725718556701) (lf 3309933)) (node (lf 5570224147) (lf 1135012671898730668) (lf 1908841) (lf 1335403)) (node (lf 4362346513) (lf 1044953874766020804) (lf 1007699) (lf 1597560)) (node (lf 1925293) (lf 12396716465226540220432) (lf 3309861) (lf 1925293))) (node (node (lf 4765048839) (lf 103366442524836) (lf 53332690034775) (lf 13087408144)) (node (lf 5704425477) (lf 35738356260897) (lf 1941613) (lf 123156577386536)) (node (lf 1351717) (lf 1794255) (lf 68726725247036) (lf 876630)) (node (lf 12684992677) (lf 6107603027) (lf 3162419) (lf 12684992677))) (node (node (lf 9731907719) (lf 8254906427) (lf 53332555735073) (lf 548892)) (node (lf 2214780949) (lf 9445602264933595545760) (lf 69826572574823) (lf 15772057652)) (node (lf 10846892702916925472774) (lf 14832738445) (lf 141303419248833) (lf 983142)) (node (lf 16040452263) (lf 52232641470535) (lf 3342661) (lf 16040452263)))) (node (node (node (lf 1335443) (lf 132503030849705) (lf 53332555816989) (lf 3293533)) (node (lf 2951695242168969052168) (lf 68723570810909) (lf 129757942939812) (lf 1335363)) (node (lf 855771900466610318) (lf 1613957) (lf 508966138500743216) (lf 1597526)) (node (lf 8560118009301034123428) (lf 14966972559) (lf 3277079) (lf 8560118009301034123428))) (node (node (lf 13221568645) (lf 3959857203) (lf 105181121517887267174711324) (lf 3285391)) (node (lf 10403111059) (lf 69823350956079) (lf 66528037642281) (lf 983075)) (node (lf 10625756967207516209168) (lf 1044953874766020744) (lf 679987) (lf 1597566)) (node (lf 1053944579064430754) (lf 132506252353743) (lf 3260711) (lf 1053944579064430754))) (node (node (lf 10134610055) (lf 1515671) (lf 69825498701903) (lf 9664512016)) (node (lf 46732801122309) (lf 35738289143840) (lf 13429788193594314408012) (lf 131952670539816)) (node (lf 10773096719422698307588) (lf 1053962173398220994) (lf 140754468700348) (lf 16912449622)) (node (lf 1433647) (lf 1744981) (lf 3178813) (lf 1433647))) (node (node (lf 11342585993) (lf 104466222637210) (lf 53332622835744) (lf 15033171996)) (node (lf 17593662603272) (lf 1597507) (lf 69826572574767) (lf 12080627764)) (node (lf 11745419399) (lf 6376005711) (lf 141303352131776) (lf 16108052592)) (node (lf 35737416622121) (lf 47834259308566) (lf 3342663) (lf 35737416622121)))) (node (node (node (lf 872488965) (lf 106114751766697) (lf 53332555767885) (lf 3318163)) (node (lf 7674638256168252850316) (lf 95509714816837451367415836) (lf 61029808365639) (lf 704547)) (node (lf 999903581619536014) (lf 56630687948871) (lf 141303419314353) (lf 1597542)) (node (lf 385069) (lf 62128917192783) (lf 3293467) (lf 385069))) (node (node (lf 13221798021) (lf 33538661720085) (lf 123709890928845) (lf 3187075)) (node (lf 3556941843) (lf 12953575611) (lf 16175145129) (lf 1032227)) (node (lf 123708011454609) (lf 876621) (lf 8389615675) (lf 14227955796)) (node (lf 4094009381) (lf 16174948557) (lf 3195179) (lf 4094009381))) (node (node (lf 7305658333200028598407) (lf 12416622761) (lf 12913288357932669026382) (lf 9664659472)) (node (lf 98966046916740) (lf 106115557171377) (lf 16175177933) (lf 105565196386356)) (node (lf 12148088997) (lf 6241755205) (lf 69826438225983) (lf 15772418144)) (node (lf 4228243495) (lf 46734747664404) (lf 3211583) (lf 4228243495))) (node (node (lf 9887797121270329483268) (lf 68723839311931) (lf 141302345474209) (lf 16107044892)) (node (lf 2147647496) (lf 811075) (lf 110621361578709332567638062) (lf 12885606464)) (node (lf 22542605918217) (lf 5302181903) (lf 3227907) (lf 16913358972)) (node (lf 35737416605737) (lf 1794139) (lf 3260747) (lf 35737416605737))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e4618f845307e5 0x3e23c9c2890d01 0x14ec2b2479581a2 0x1e661e683f48f2f) (w 0x1e6e231846106ad 0xf723cec53707e9 0xc541f4479f879a 0x32412147a181ba)) (q (w 0x16da3d1c5370512 0x13743a345b78c6e 0x4f438647a58e86 0xb140db47a78eca) (w 0x4f438542c5857e 0xf341f947a98ec6 0x1eb632085fa8f57 0x1b123d7c4b10a29))) (q (q (w 0x137424947b1897a 0x1ed629785608f67 0xc341f247b787e6 0x87e10f81b6861b) (w 0x14c411b85610575 0x161e2c385988f73 0xd142e2861f0c01 0x36c12845998352)) (q (w 0xdfc1c187b68f77 0xe0e154855686ff 0x171e0d4858b0b8d 0x1ede161817504b5) (w 0x6a2cdc58b0b35 0x96a397c6b90e5e 0x5340cc47bd82e6 0xf341ef47bf8296)))) (q (q (q (w 0x1f0e2a085648f83 0xf7a3e2c4dd0a41 0x17140d447c78a6e 0x138c110852a8b8b) (w 0x12fc115819a8f93 0x10a414b854c8f97 0x1f3e18983e88f9b 0x124a3e8c53b0a99)) (q (w 0x103423247d386d2 0x11961898498881b 0x90a3eac5310a99 0x11541f947d78a6e) (w 0xd143d686328fb3 0xa4416d47db89fa 0x1f7e14482da8fbb 0x17043f0c63d0afd))) (q (q (w 0x74c27547e38012 0x6723f2c4930932 0x73627581cd03a6 0x145a3f3c2ad036d) (w 0xa943f347e9899e 0x243f085fc8fcf 0x133c2a547e1868a 0x1fb621484788fd7)) (q (w 0x12523f7c2790a95 0x162c2c447f182be 0x162e05d83e08b13 0x1fce2bd85e90615) (w 0x15223fac3450bf2 0x3541ee47f78a76 0x82416d47f98846 0x1ff609984748ff7))))) (q (q (q (q (w 0xf7406885370489 0x200609982d68fff 0xa4433548038516 0x201e269854a900b) (w 0x11da404c0c901fd 0x32c335480b8756 0x203e1ce8478901b 0x15fe2c0857f0011)) (q (w 0x7ae0f581e505d9 0x15322c0c13301fd 0x1ac07e481184f2 0x20562e3863a9027) (w 0x152240bc0e301f1 0x18a426c481986c2 0x206e1a285f90af6 0x6a240ec0d107c1))) (q (q (w 0x4c423c47e38fc6 0x208606887fe903f 0x6a2411c5310485 0x17f41a245c18b82) (w 0x209615081b68bfb 0xf6c413c52f0a99 0x20ae09386849053 0xf82416c7c70489)) (q (w 0x942417c4230196 0x3441224831839e 0x4cc093866c9067 0x2036068880c906b) (w 0x156241bc2890cf9 0x1ac07f483989d2 0x20f618283de9077 0x2241fc5310ac9)))) (q (q (q (w 0xf722bdc57b0af2 0x49c34148418846 0x243f985789087 0x1fce21184748af3) (w 0x1e7a422c12708e9 0x108423a484781a2 0x212e09c82ea9093 0xae2426c0cb0cd9)) (q (w 0xf341fb484f8bbe 0xf343fc868490a3 0x2156298856090a7 0x2052420c8410cd5) (w 0x15940f184fd056a 0x33407f48158ac2 0x2166144867490af 0x11d242dc13305b5))) (q (q (w 0xa2c3f5485d88aa 0x217e3ea82428fd7 0x12522cec63f0b39 0xa5c12148618316) (w 0x14dc3ec48638192 0x1f3629d87cc90cb 0xf92433c3130671 0x115436e48698626)) (q (w 0x10a433e486b8d9a 0x21be211879e90db 0x2d408c487181aa 0x134c14a854a90e7) (w 0xd143d6861a90eb 0x21de438866c8f5b 0xb6a43cc2970cd9 0xeac23c487b841a)))))) (q (q (q (q (q (w 0x2096153882490fb 0x94a0e7c1cf055d 0x6c4157487f82ca 0x133c2a741b18356) (w 0x220e27b85609103 0xb6c442c1250d09 0x222606887c0910f 0xdae24c836b0929)) (q (w 0x19da445c2910d09 0x49433b488d8192 0x224609282da911f 0xa44448489384f2) (w 0x2256217879e9123 0xfdc44bc533094d 0xbbc10c88249133 0x32c44a489b85e6))) (q (q (w 0x227e21783dc913b 0x1582450c0850141 0x1dfc41248a389de 0x13ec2cc48a58552) (w 0x14b425348a789f2 0x22ae1de848a9153 0x1e6a456c53b0ac1 0x73a3cdc6e30dde)) (q (w 0x73e129825104e6 0x209416281e505e5 0x88c16248af854e 0x7ca458c2ef05ea) (w 0xb1410c81f3810a 0x22c41538825115e 0xb0411281b6915f 0x22ce17782f5057a)))) (q (q (q (w 0x38245ac42f0fa1 0x442b685570882 0x133c24d48b78016 0x22ee26e85549173) (w 0x22f63a184ef0e79 0x228245fc4ef1159 0x162400448c185c6 0x230e10d88248b13)) (q (w 0xbd417982c11049 0x231e25c852a918b 0x94a464c31d07e5 0xacc12d48319062) (w 0x13bc28948cb82d2 0x96c0f6811e919b 0x133c2ac48cf8592 0x234e043839a91a3))) (q (q (w 0x235609e82c505e5 0x235e15582a3036d 0x96a46cc0d5113d 0x14ec2b148db8586) (w 0x237e18e833091bb 0x230e46288c31165 0xca2282c4cd0a09 0x133428143298606)) (q (w 0x5e60a681788a07 0x59a275c4cb09d5 0x130c26b41678296 0x136e26184da89af) (w 0x5ba26cc4c309b1 0x5140b8416f828a 0x8ee0a3823a82e3 0xc8a185c2f90615))))) (q (q (q (q (w 0xbec192432385f6 0x13fe26284fe864b 0x13f2184c2f90611 0x131c24644fd898a) (w 0x55e0a18156891b 0x1eda0acc14302b1 0x132c0e647b781da 0x231609c88b0839b)) (q (w 0x229a1bfc45b06fd 0x4e445748a7898a 0x16162c28008915f 0x222bec57d0011) (w 0x16f40d440098b06 0x16f62df81a88b07 0x8ea0d4c5c30351 0x174c11d45bf8ba2))) (q (q (w 0x17462ea823a8b87 0xd1211dc5cf0475 0x17ec1a245cf8bf2 0x17562ff83448ba7) (w 0xd122fcc6010689 0x188c24643458c06 0x17fe313848c8bf7 0x160a246c6250919)) (q (w 0x18fc11d45838c7e 0x173e31f85ce8477 0x184a2d4c6410b51 0x190431546018c82) (w 0x15f6320857c8c07 0x174a2dec6410b79 0x18f42d545d38c82 0x16d631e85b48b57)))) (q (q (q (w 0x17ca2f5c63d0bd5 0x18f42df45f38c7a 0x17ee31e85fa8b7f 0x182a2d6c6370b59) (w 0x18dc004460b8c6e 0x6a631b81a88013 0x167a2eac6370ba9 0x187c2d1459f8c3e)) (q (w 0x17b630f85ec8b47 0x18322fac61f0be9 0x187c30b460d8c3e 0x161630f85848c27) (w 0x17922fcc61f0bf1 0x179c2d845e58bce 0x16ee2f385ba8b63 0x17722c8c5e70b21))) (q (q (w 0x179c2d245dd8bce 0x179e393801a8b4b 0x6a1a6c34d0035 0x1a5400d43018602) (w 0x187e392801a8c2f 0x6a17bc2f70035 0xd2400d43038606 0xd4e1a9801a8693)) (q (w 0x6a311c6c90035 0x1bec00d46258e26 0x18ae399801a8c4f 0x6a31bc7370035) (w 0x1c5c00d463d8e56 0x190638f801a8c7f 0x6a34ac71b0035 0x193c00d46c98dc6))))))) (q (q (q (q (q (q (w 0x6e338801a8c9f 0xd5a00cc01906ad 0x3c1ab46718d32 0x5600a8356801f) (w 0x179a1abc6b10ce1 0x50430b45e78d62 0x187e357861e8c2f 0x1eda17bc69705ed)) (q (w 0x5242ff467184c2 0x12360a4848c8bff 0x188a2fdc1490bf5 0x1a7431246238d12) (w 0x189e34886268c4b 0x18da315c6bd0c55 0x1ad431e46378d82 0x18fe350863e8c7b))) (q (q (w 0x1a52320c6a90c81 0x1a3436446958d4a 0x191e323864e8d2f 0x91200dc6670035) (w 0x11041f3464f8a6a 0x8e411b87e287cf 0x91c12181530d33 0xf1425c88668d63)) (q (w 0x5400c872e8d93 0x94a371c77b001e 0x13bc37546fb82be 0x57412947138de2) (w 0x1c6e14588048e2f 0x1c7e105806b0311 0x864392c2c105e5 0xb6a393c8b111ae)))) (q (q (q (w 0xf4127472b84f2 0xf441e787e08e67 0x1ede3e382428e6f 0x1f1e0a781690305) (w 0x88e1118219036d 0xd123e1c4510f85 0x40a402c39f074a 0x31c07f41038156)) (q (w 0x130c262851291c3 0x5140a1818291c7 0x1dec111865e91cb 0x242cb48e78d72) (w 0x18bc26d459781d2 0x48440b48e98bf2 0x23b620983da91d7 0x104c477c45108e9))) (q (q (w 0x23ce0b8818291e3 0x176247ac25d049d 0x165214fc29f0352 0x105c47745958012) (w 0x23de193833091df 0x189a47cc0bd0b09 0x23ee00780150032 0x18da47ec8d10a21)) (q (w 0x23fe3c1800f002a 0xae2480c41107b9 0x129a481c5e50a86 0x974175490589de) (w 0xe9423c49078586 0x13242a5877c9213 0x175c14d490b8986 0x243e2b882f4921b))))) (q (q (q (q (w 0x1532488c4c90a91 0x245614289138a7e 0x245e0ed81dd0ac5 0x246617e82f907b5) (w 0x246e0ed81dd0acd 0x247626484c50ac5 0x172248fc2c505e1 0x173c30249218b06)) (q (w 0x942492c3af1247 0xb240f9492784ba 0x9ac2df85c083e7 0x244626189109253) (w 0x362495c27f1225 0x13425540d98b2a 0x1a406780fe8b2b 0xdec1c084a6925b))) (q (q (w 0x24c61548682925f 0x1652499c2a9124d 0x15fc2e645958096 0x198c09c891e8b9b) (w 0x93a48fc6c10f06 0x1e3c49ac25d0552 0xd0419e83ae926f 0x30405e84369273)) (q (w 0x17f42ea857f0c2a 0x1ca42b586f89277 0x13142b0493d8e62 0x150c2b2493f8992) (w 0x15ac3c44941856a 0x154a4a1c78f0e1e 0xde42b04945899e 0xb5a4a3c45708ee)))) (q (q (q (w 0xfc1804949856a 0x30405783dc9297 0x253e06e862a929b 0x229615486bd1149) (w 0x23ea4a5c14b1295 0x150c2b148fb8e0e 0x254e31784d892a3 0x1f8a31dc63b09f9)) (q (w 0x14f42a647e3851e 0x252613f894892ab 0x255e0fb81ff0b89 0x18fa4acc2b705b1) (w 0x1d4400c800f002a 0xaee2f082ba92b7 0x6124aec0db0f9d 0x25042cc495f82d2))) (q (q (w 0x258e1e783da92c3 0x8bc4b2c13905e1 0x25a62fb832292cf 0x25ae1d983bf0dc5) (w 0x24921a7c34f0891 0x11d24b6c417084e 0x11442fc496f8852 0x11442fe497188ae)) (q (w 0xf3c476497388ae 0x1e0c00c88fe91db 0x25d6208847491ff 0x22bc44d81f11049) (w 0x11e20f8c139118a 0x86c0db489b874e 0x52c12748af844a 0x25de4b98560918b)))))) (q (q (q (q (q (w 0x19424bcc0dd0035 0x25ee34e874103e2 0x1ddc00c80150c79 0x25fe14782da92fb) (w 0xcba4bcc0db12f1 0xfa201bc337006e 0x1ccc128498181b6 0x24be49784768e67)) (q (w 0x18ba4c1c04f0645 0x13644c2c30b0bda 0xf740e1802d130f 0x248649082109313) (w 0x262e1bc8375094d 0x80c16d492f925e 0x263e145854a931b 0x2024c8c62909b1))) (q (q (w 0xc604f80a10062 0x96a4c9c12d0fe5 0x265e0b4899581c6 0x266623183b10911) (w 0x72c01c836f0101 0xca201cc09d0142 0x22bc392436f871e 0x22ce45982a311ae)) (q (w 0x14aa4cdc4cf092d 0x17412d499d89be 0x22ce2b588b2933f 0x22024d0c4ef0acd) (w 0xe74199488184f2 0x269606e887e9347 0xf724d3c31307d9 0x13d42b049a981a2)))) (q (q (q (w 0xdfe1bf83849357 0xe1609c822305d5 0x21a204dc03b0135 0xfec4d3486987f6) (w 0x26b61e2852a934f 0xf72393c13f0e4d 0xf7a203c401080e 0x26be17c82fd01a2)) (q (w 0xbf41ef80cb0cdd 0x14ec29c49b185f2 0x26d609384789367 0x3e248cc4211231) (w 0x264a4dbc1270192 0xf2c243499388aa 0xbec3ec49b98ad2 0xbec1fb49bb85fa))) (q (q (w 0x13742a949bd85fa 0x27061448242937f 0xc4c24b49c381aa 0x26c64d88710938b) (w 0x1c424e3c0cb01f1 0x26ec39a49c9935e 0x27364dd87189397 0x12524e7c43f07d9)) (q (w 0xbec1f949d189ba 0x4406f49d385fa 0x8b429440118016 0x275e098880a93ab) (w 0xb5a4ecc0df0f9d 0x23724edc291024a 0x10442a949dd89de 0x14aa4f0c4dd13bf))))) (q (q (q (q (w 0x4a416d49e38456 0x279e2b6838293cb 0x622403c28f100d 0x82428a49e982b2) (w 0x27b6145824093d7 0x24824f7c38b0a45 0x6da490c7210d26 0xce241cc7e71072)) (q (w 0xe7424349f1878a 0xbec48249f3889a 0x78427f490585fe 0x27de0e8816693eb) (w 0x1c624e5c9cb0e29 0x9da4e5c9cb07f6 0x97c12849f9820e 0x1bee12f86fa93f7))) (q (q (w 0xcc24d8c9cb1361 0x6431249cb80e6 0x27f63a08015001e 0x87a4ffc15f049d) (w 0x154194421f8426 0x280619783390722 0x280e1b184010689 0x5ba01fc03f02cd)) (q (w 0x281625384ab03c2 0x20a2469c3b511a5 0x36c05c48298842 0x21ce0598872940f) (w 0x20e616482c71071 0x28261d883bd0029 0x25f63bb800f12f9 0x282e01e80330329)))) (q (q (q (w 0x153234cc6990485 0x10fc1864a0d852a 0x9040e0854e941f 0xdd41924a11852a) (w 0x12d437d86869427 0x285e0768616942b 0x228a50cc4ef0951 0x28643534a1b88aa)) (q (w 0x5240a284b90d66 0x10443e84a19895e 0x1c5a50fc3eb143b 0x57c49a4a2181ba) (w 0x286650c86be9447 0x50c0a2806b0309 0x5042b687270c8a 0xcc0cc4a258d5a))) (q (q (w 0x285e50b8a2782ba 0x285a514c12501f1 0x97c50c80b304b2 0x285e098847684b3) (w 0x93c41282c10f79 0x97c356814102be 0x1840ce425984b2 0x49416d80ff03ea)) (q (w 0x1a3c05d8a190cca 0x97c127827904b2 0xfaa12cc6fb02be 0x28b62088a2b8626) (w 0x22d434d8a2f8fa2 0x22d649986bb0cca 0x28c612882790d7e 0x7ce27681f30c89)))))))) (q (q (q (q (q (q (q (w 0x239425481f5040e 0x5240a28a310d1e 0x1a9c50a82590d0e 0x12441994a318d6e) (w 0x1acc32283c90a4a 0x8241038061063a 0x51447281850956 0x28ce34381490286)) (q (w 0x286451988b50d1d 0x1adc50a827904b2 0x94c12881ef03ca 0x22d651886a70d7e) (w 0x12a403581f503e5 0x51407180fb11ca 0x12d445a80bb0292 0x1adc12c86870d4e))) (q (q (w 0x7cc164825a83e7 0x18418e805e83e7 0xf243594a318956 0x13bc519c6450666) (w 0x1840358305063a 0x6141ef84ab0952 0x5240a18145079a 0x36c30b4a35896a)) (q (w 0x5dc51a869b01ba 0x1a9c35f869f03e6 0x286435b88b50176 0x3fa0f9c2590d0e) (w 0x3e4071808b1462 0x4940bb8149028a 0x37406d86650c2e 0x7cc05d825d0d1e)))) (q (q (q (w 0x96434386b7096a 0xc1418e8a328117 0x12ac104820700c2 0xf34472818507be) (w 0x51425a808b0d36 0x1a1c50c81490286 0x2ec12e868f04b2 0x1a7c35386b703e6)) (q (w 0x185e2b487c48117 0xf3429c853b0d7d 0x137418986bb0d36 0x19141e485250666) (w 0x18418e84ed0d66 0x12a40fa8209040e 0x51447281850956 0x1ace0a48143028e))) (q (q (w 0x9643438a19142a 0x974347869f0116 0x22e35386b703e6 0x96434384b50d4d) (w 0x1ed41fa41f38d6e 0x1a3c35986a68d6f 0x1a6c1fd88668d1f 0x26cc35d469b879a)) (q (w 0x7cc50c868e8d67 0x1aca3dac2590d0e 0x51c1e3869b144a 0x228c4b6469b8292) (w 0x24bc23b84750cca 0xacc17581210d4e 0x1aac34981490aca 0x61403588e503ea))))) (q (q (q (q (w 0x1a1c0f98143028a 0x1ab4412825d04b2 0x52635f81410116 0x1aec07989750ab1) (w 0x524297853b07ea 0x1afc34d86a308aa 0x5043da825d104a 0x1840458a190d5a)) (q (w 0x5140c2806b0c8a 0x96434381f30286 0x12444d184768d27 0xfd447a831d01e6) (w 0x11540a4852f0fb2 0x209435f869b0d46 0x2864356814104ba 0x1ac32280610116))) (q (q (w 0x7cc0a18145030a 0x1a3c34982590d0e 0x96434381f31432 0x12f424a408b8d3e) (w 0x14ec50d40f382be 0x14ec22a85608283 0x526210879e828b 0x27fa0f9c4d90a95)) (q (w 0x3fa12cc2630542 0x32433244918246 0x5840ce4645848a 0x1a1e1898a008ccb) (w 0x2422347c569137d 0x51c3224693883e 0x22e045868b0286 0x228205cc1070171)))) (q (q (q (w 0xe242454143842a 0x8561ad8436828f 0x122a322c4550ff9 0x1f62345c3c507f6) (w 0x1a6e4a383750a5e 0x148c295838b0a09 0x123617f848c8717 0x17fa2fdc2ff0bf5)) (q (w 0xfec36445ff85fe 0x1a8e12f87168d3f 0xf9a353c4c31405 0x97446143e787f6) (w 0x1ab626188e88d57 0xd3a359c56d0e4d 0x8144bf434f868e 0x1b6403b865e8d77))) (q (q (w 0x1b64038872e8d7f 0x1c9e0ad89348d93 0x1ed6209841f0689 0x1f1604580c711f1) (w 0x1ff60b680650309 0x18ba2bcc08b0af1 0xf1c24548678c1a 0xf5407283f69143)) (q (w 0x84449085cc916b 0x1140b745cd8116 0x239607283f49187 0xfcc072831f0fc1) (w 0x117a3f0c08b0f32 0x1e04474c5d30c36 0x10641ed48f98e6a 0x22c2c48579068a)))))) (q (q (q (q (q (w 0x10ac40c83da9213 0x153401687e29243 0x1f8e04583dd07b6 0x19824b6c1b902b1) (w 0x191a4bac6430852 0x196c00a800f0032 0x51e0a384849347 0x26ce161826104b5)) (q (w 0x280e0ec81e10a29 0x1ab24d5c52f1355 0x28562888515037a 0x263250cc28f0a99) (w 0xc544e5498d825e 0x150422c85609397 0x28962fb83249437 0x22c22c845b0b31))) (q (q (w 0x11dc1ad84749463 0x205604588149467 0x1ac2453c08b114d 0x22c2bd46b18116) (w 0x2604580088af7 0x1cda2bec08b0af9 0x22c2c447378116 0x15fe045857e8b13)) (q (w 0x17122c2c08b0b09 0x22c2e345c58116 0x170604585c08b8f 0x16f22c1c08b0b05) (w 0x22c0d445bd8116 0x165e04585968353 0x16624b0c08b12c1 0x22c49445998116)))) (q (q (q (w 0x255e04589569253 0x24ea14fc08b053d 0x22c06c493b8116 0x22e045869881b3) (w 0x85434cc5d50c29 0x28d62c285c4842b 0x28de0e981c70a49 0x1636036857b0b19)) (q (w 0x28e60ab85850b5d 0x28ee2e085b502dd 0x159a51ec45b0acd 0x5434a4a3f88aa) (w 0x29063af8019001e 0x25ba521c5890689 0x14d4254496f825a 0x291e25d8522948b))) (q (q (w 0xf14524c4dd0a55 0x66c01a81969497 0x293e0648672949b 0x18442194a5181a2) (w 0xac51c4a538b9e 0x1bda51cc2410486 0x1534298853b0486 0x15841bb851094ab)) (q (w 0x6e40454a5789ea 0x3fc12380e70046 0x6a415d4a5981f2 0x296e12f824e8577) (w 0x2976229844f0bf9 0x217a52fc1dd09f9 0x2882530c42f01aa 0x3741f54a2184be))))) (q (q (q (q (w 0x1ddc11586d494c7 0x299e06a867c94cb 0x132c26683c50a41 0x29ae265855494d3) (w 0x1dfa536c42107b9 0x132c20884210ab6 0x29c622a879694df 0xc92539c89f0cf9)) (q (w 0x17f253ac5fd0be6 0x12d45324a778bf6 0x4c443e4a658962 0x29e6189849290fb) (w 0x108c23c4a7b8996 0xd44520867d0256 0x29ec3a083550696 0x1334290839d14d2))) (q (q (w 0xd4411789a30996 0x29a625c834b06aa 0x10841f080bb124d 0xc1401f83130e82) (w 0x29043bf8493092a 0x15bc2b5851f05c6 0xd4426581af14d2 0x124a28fc34b06aa)) (q (w 0x13c44b44a698972 0xf4425484ab0b12 0x1f0403283df0a66 0x1bba4b4c4b30e46) (w 0x25a405d8a67049a 0x1ddc36a83130e82 0x53c011849b060a 0x12cc2658183030e)))) (q (q (q (w 0xeb2126c6d50eee 0x116c1ae89239246 0x1adc28a8a1b08aa 0x1c8c26084ef119a) (w 0x1d4412d80e30f06 0x5a436a80910966 0xb0c0fa824d0eee 0x147c0d981af046a)) (q (w 0xbba048c2e905c6 0x1e0c3e882790272 0x154a126c7410842 0x119c126877f088e) (w 0x93626583550696 0x104406a879f12b5 0xaa42a9867d0dde 0x132c1aa83510696))) (q (q (w 0xd541a5844a85d3 0x14544f98560888f 0x111c3c184ef0a76 0x4fc17782e90efe) (w 0x1d04259824d0ebe 0xf6c01687f4849b 0x13041e6879f1436 0x10444ad84ef0e46)) (q (w 0xe742268377090e 0x233428a856109a2 0xd2c3c184ef0a76 0x1ddc259835506a2) (w 0xc8a174c7410daa 0x5ac0c384ad00ca 0x11444b985990be6 0x13442698267073e))))))) (q (q (q (q (q (q (w 0x1f440a285150ac2 0x13bc29d89dd119a 0x112e25987230982 0xba45208a6f0f06) (w 0xb9c16f8a6b0efe 0xd2c0fa8741049a 0x8d4161835506a2 0x147c3bb81b3035e)) (q (w 0x126a126c0910daa 0xba626582e78626 0x14c41d2857f12ed 0x90428a816d0186) (w 0x745208183048e 0x19f437781670882 0x29ac154855304f2 0xd541a8834b035e))) (q (q (w 0x12cc39184cb0982 0x25a6277814f0daa 0x158428a84690895 0x112e29d84ef0966) (w 0xe744bbc3fb0911 0x4fc2b08515089a 0x27ce3bf853b0eee 0x1dfc4f9844b1481)) (q (w 0xba43c184ef12d2 0xd441a581f5049a 0x6cc0d7823506aa 0x1b5428f87770966) (w 0x134c2cc40918122 0x90c064867c849b 0x1d0425e8a7a8897 0x25a605d8a2a8a3f)))) (q (q (q (w 0x19f406488550485 0x155413c88a50dde 0x21563bf84cb0366 0x1564520841110f9) (w 0x132c42a82e30ada 0xd541a882291346 0x1ddc3bf84ef0696 0xb8e3c180910456)) (q (w 0x15b452083ab0f5d 0xd4411489a303ea 0x1ddc277834b06aa 0x21563c180910456) (w 0x129c2fe804f0afd 0x1ec20483a30952 0x1ebc29a823900fa 0x48c12181130222))) (q (q (w 0x1044377867d0192 0x15542a98279114a 0x1c8c26584c10366 0x7d417188550efe) (w 0xd541a882291346 0x29943bf84ef0696 0x1e0c048822b0eee 0x111c243407b8ef6)) (q (w 0x1d7c25e8a7b027a 0x1ebc226839d0756 0x14ec2a284ef1146 0x8ac3bb87830ef6) (w 0xd541a882291346 0x1ec0fa80910696 0x44e258877a80fb 0x151c3fa802f048d))))) (q (q (q (q (w 0x186c22e879f0f82 0x1bbc06884070ba6 0x12f453d80f30e82 0x23343d784d10746) (w 0x1dec2b884671146 0x1c8c26584c10226 0x1ddc29d854509de 0x268c03d807d0f06)) (q (w 0x7d404882290456 0x1ee1aa83510696 0x61a03ec0c9048d 0x1624512409180d6) (w 0x11043fb877e81e7 0x108449141138822 0xb8e39184c10832 0x1daa1a5ca7b0e81))) (q (q (w 0x2294535407b80f6 0x124a1aac77f0366 0x14e201fc495007e 0xf743a043a387aa) (w 0x111e26585528813 0x215637784cb0fe1 0x1c1c4d1c1250cf9 0x7d416d807b13e7)) (q (w 0x2152512c07b0e0e 0x1ec3838a25106e 0x215614582d4906f 0x25ca512c42f0cf9) (w 0x4cc16c4a658afe 0xca418b833294cf 0x29be1a8800b00e6 0x1f0453ec0cb0cf9)))) (q (q (q (w 0x125253fc3fb0e82 0x6240a78a818996 0xc1453f833700c2 0xcde3b584b503ea) (w 0xbc1e689210af1 0x61c0c4874102da 0xcbc03083fb14fe 0x179c05283370666)) (q (w 0x1c8c0fa83510652 0x1dac25a853b0ea2 0xa3c2cc433794de 0x116c22c84fb04fe) (w 0x24843cb856305aa 0x47c3a082b3079a 0x1c8c260847d07f6 0x1c1c29d876b03ea))) (q (q (w 0x116c484435180f6 0x1f041f980e5019e 0x1d041e6892110a2 0xc1429d87230982) (w 0xc741a889f114f6 0x3b4037808300be 0x1d4409d83370082 0xf2c29085690efe)) (q (w 0x8c426584cd0ebe 0x1b540d981af0466 0x10603d877b106e 0x29ec3a089930cf9) (w 0x1d4403d87070082 0x17e0df82da8083 0x8ca020c0410f05 0x6cc0d7817b0972)))))) (q (q (q (q (q (w 0x1b52118c04100f6 0x1060208231097a 0x8c629e84190a91 0x265219bc8910cf9) (w 0x63c43043518566 0x2a020c7c0410996 0x12bc25a86d50316 0x2a0223ec0410ed6)) (q (w 0x6cc0d782330972 0x5a436a8183029e 0x1ec0c781f50082 0x13cc2cc404188fa) (w 0x106020877a80f7 0x16e20c7c53b0a95 0x5f425442338b0a 0x20de15989dc88fb))) (q (q (w 0x22b2430c1270cf9 0x99c2cc49f1889a 0x112e13c844a94df 0x1d42436c86d08f1) (w 0x29fe23b8a7b88aa 0xe741e4865b0262 0x10426584cd0a4e 0xf143bb87830ebe)) (q (w 0x10426584cd0a4e 0x10841a54a818eee 0xf2432d813108f2 0x13340208525073a) (w 0x1dfc2b7875f0996 0xd2e3bb87070ad6 0x29605280830bcd 0x9022f3c73707b9)))) (q (q (q (w 0x13e42b04a83846e 0x3341844a8588ae 0xd2a184c833048a 0xd2e3bb8a810972) (w 0x18a2540c41912c5 0x2942c44a878b06 0x18403480650142 0x1492052c0410e46)) (q (w 0x4cc4364a898972 0x21b41ce8a8890db 0x1ddc02084cb099a 0x2a2e22d834490db) (w 0x21b43af83c51511 0x1ddc02084cb099a 0xf2c32d486d8696 0xf2e099812f0ebe))) (q (q (w 0x10426584cd1511 0xd9449d4a898eee 0x61c07f8049004e 0x81c03580970132) (w 0x11dc32d840108ae 0x2a241ce83c908f2 0x1e0c36a87230982 0x15a43af834b0266)) (q (w 0x9e3bb886d0efe 0x1b5401384b50ed5 0xf1429340278ef6 0x10426584cd004e) (w 0x278423c40498eee 0xf2c024875f012f 0x13340138527073a 0xd2c3bb80410996))))) (q (q (q (q (w 0x29fa013c86d0efe 0x133425f8525073a 0x4cc3c180410996 0x1ddc3bf85690ebe) (w 0xd2c4368027148e 0x10426584cd0eee 0x12615a8950804f 0x2661ba89ab07e5)) (q (w 0x10c1a5c94d0b2d 0x32c4e380ff0f3e 0x10442208741125a 0x1c8c26585590cfa) (w 0x1d7c4d182db04f2 0xd9601386d50412 0x8241b283370efd 0x102219bc0270daa))) (q (q (w 0x3242a984110882 0x29ac225867d0a6e 0x15142b683550dde 0x28942a643658996) (w 0x32c08043cb8a76 0xf3c1ee840b0182 0x151c2e285990b3e 0x1ac17143cf84ce)) (q (w 0x10642cc81bf0312 0xb8e1ad87230982 0x10261b283cb0efd 0x27a2266c75f0e0e) (w 0x169c01680f501a2 0x16642c18963080e 0x179a3bbc7230982 0x61c034806501ea)))) (q (q (q (w 0x134c2a3877703be 0x13042af82670a26 0x1dec01384b70e46 0x1c1c1b2877f099a) (w 0x292266c3770ebe 0xeb4051860f0076 0x624030806b0cb6 0x13343a082e9029e)) (q (w 0x2774268839d06ee 0x13bc46688a30f5e 0x1dfc29d80410ed6 0x1d7c19b870706ca) (w 0x1b54013877b096e 0x10ac53740a38242 0x142c2a4854b0832 0x13043cb856109ea))) (q (q (w 0x4da052c53b0e46 0x152c353842f0b4a 0x29429d87230fa2 0x168c0658136899b) (w 0x99c2cc85c5080e 0x15222d1c7230982 0x13322d2c4d10856 0x1c1c1b2877f0b46)) (q (w 0x8040fc820b0ebe 0x116c3a844cd804e 0x228c4ee84cd0bcf 0x1c1c1b2877f0a76) (w 0x269a266c0270ebe 0x183e37789070496 0x100452981090d62 0x1c8c26087d10822))))))))) (q (q (q (q (q (q (q (q (w 0x4843af86d50082 0x16f442741098e82 0x424427c2670eef 0x53c3fe87070982) (w 0x1d0417485e70daa 0x277428884d1099a 0x14ec3b584ef1146 0xcdc38383650efe)) (q (w 0x7e43bd84b70ebe 0x9c36a80a30402 0x10042d18a528213 0x15242a5810b06b6) (w 0x143c46e856114ae 0x7e410081090a1a 0x1c8c26080a30416 0x1c1c1b2877f0a76))) (q (q (w 0x1dec25b875f066e 0x1022051c6d5004e 0x1c8c26084d3079e 0x158427a84f70f2e) (w 0x9c1b2877f0a76 0x145c13382e28213 0x9c25b85490a96 0x134408442e38ef6)) (q (w 0x158427b84f505c6 0xd943bf853b0f2e 0x10243af4109804e 0x175c068829a85c7) (w 0x13042cc8583080e 0x101c2cc43cf8e46 0x151c33e89150196 0x145426984f705c6)))) (q (q (q (w 0x1dfc39184c10a2e 0x1dec01384b706ca 0x10263af87070212 0x101a266c06b0759) (w 0x13042cc83cf0196 0x2fc1ee43cf8e46 0x241c39b89090dde 0x77c0c38065027a)) (q (w 0x9e42a38267079e 0x134c28488dd05c6 0x1dfc02087230982 0x12dc3af870706ca) (w 0x1522171c77b004e 0x102417185a3944a 0x24b41b2877f0a76 0xb8e3af87070212))) (q (q (w 0x10261bb84f50a29 0x42420485a505c5 0x1c1c1b2877f0a76 0x9c3bd84b70ebe) (w 0xb8e451876a8213 0x1c1c1b2877f0a76 0x13bc3b545a5804e 0x562436c0270e6f)) (q (w 0x3fc0c4802b0192 0x294c2d88607099a 0x130420086a70ba6 0x13043bb494d8e46) (w 0x60c0a782e89357 0x1f4413389ab03be 0x21b446e8515129a 0xd943bf84d309a2))))) (q (q (q (q (w 0x169420487410e0e 0x1d7c19b80a30212 0x9c3bd86d5096e 0xa1414c859890db) (w 0x100427b835b14a6 0x15242a585130a2e 0x4242d2840910da 0x1dfc29d87230982)) (q (w 0x1d7c19b870706ca 0x1b54013877b096e 0x99c1e740a38146 0x134446e85e70796) (w 0x8040fc80a50a16 0x9c38383650efe 0xd943bf853b0b46 0x183a052c75f0e0e))) (q (q (w 0x9ac174814f0482 0x1f4420884010b32 0x7e402087230982 0x82c32d813f0402) (w 0x237426880a50e82 0x14ec051850b0ac2 0xcdc38383650efe 0x42601386d50ebe)) (q (w 0xa1607f80690b09 0x7e4260884f0211 0x28c28588dd0402 0xcdc38383650efe) (w 0x179c36a80270ebe 0x1dfc29d850b0ac2 0x9c3af870706ca 0x120a084c3370146)))) (q (q (q (w 0x169422683fb078e 0x2943a081090226 0x28c105865b027e 0x9c36a83370e0e) (w 0x171c40240a38ebe 0x4260ef8186814b 0x171a089c8cd0ed5 0x2014123888302a2)) (q (w 0x23bc0648531046e 0x2294377867d0896 0x111c2ac857704f2 0x6cc23a84770822) (w 0x141c39184cb0982 0x1dfc430802708ce 0x6ce36a80a314f6 0x9a174c7370a29))) (q (q (w 0x6cc53d853b05c6 0x1522051c7830146 0x1e7a0d9c53d0802 0x201219bc79901de) (w 0xd9623a8477082a 0xf2e07280e70b11 0xf3e29f82830a95 0xb8a174c2e9004d)) (q (w 0x44a171c0270a82 0xa3433e411386ba 0x102408985988813 0x268c16d82e90132) (w 0x9c39184c105c6 0x1daa089c2b5056e 0x1dec08982e98962 0x159a089c783004e)))))) (q (q (q (q (q (w 0x44c3c180270e6e 0x111e22084468227 0x344225c9df07b9 0x1bbc2238741079a) (w 0xd56383856d06aa 0x1dfc3af84cb0226 0x9c174877a8227 0x44e08987508b47)) (q (w 0x14b40738a3b0951 0x1dac27788a30d6e 0x5ec01384c11282 0x7f43c180a30b46) (w 0x132c1aa8027040a 0x6ec2cc43558efe 0x44c1aa87508b4b 0x22fc3c141138ebe))) (q (q (w 0x44e01381130ed6 0x11da1aac9a305ad 0x1c1c2dd8133100a 0x5a40ef89b302de) (w 0x1adc25480e301ce 0x1dac45184ef0a5a 0x5ec39184c105c6 0x9c08985a30146)) (q (w 0xc143e041138ea2 0x44e089878285c7 0x44c3b589a10f05 0x147c0514113804e) (w 0x108419b88488a3f 0x168e2148844866f 0x1c1c2b6826105e5 0x28c0208121024a)))) (q (q (q (w 0x39c01285888bcf 0x183e07c80ff01ca 0xd1430a84350bce 0x130422d84590baa) (w 0x1d7c3bf81130e46 0x179e53e878306be 0x102413e81fd1461 0x1c1c09282d705b2)) (q (w 0x175430a82c3086a 0x9c39184c108b6 0xd7c2f382b30226 0x116453e87c10f3e) (w 0x1452204c1130f06 0x4941688a5306b6 0x179e01387230982 0x28c41ad83630a21))) (q (q (w 0xad42f382db040a 0x1c8c260855f056e 0x44c22c845b004e 0x9e43c183550bcf) (w 0x1c1c22084cb0ab2 0x10243a084470ada 0x27ca36ac75f0efe 0xf9a39bc4470ada)) (q (w 0x1c8c2608a590176 0x1104265855904f2 0x3e4055810487cf 0x19f437d80bb0222) (w 0x17142cf83e70dde 0xad439b82db040a 0x28c01384c1056e 0x9e4089878308b2))))) (q (q (q (q (w 0x1c1c22084cb0ab2 0x1b541aa84470ada 0x15642b682790e0e 0x10243a08441088e) (w 0x2ae3af877f0996 0xd5613082c305e5 0x1e0a055c0ab0ea1 0x2ac089875108aa)) (q (w 0x2ae013877b05d2 0x21442c483210ed5 0x1c8c07780c1019e 0x10261e3848687cf) (w 0xd141f3879f0822 0x14ec22d84591242 0x4bc32d87830ae6 0x141c39184c10596))) (q (q (w 0x2ac2a28113089a 0x4843a883cd004e 0x111e05d86fa87cf 0xf340558a730146) (w 0x145a265c6ef0ea2 0x2634036465b86b6 0x132e265851e8cfb 0x1f442a584d114a5)) (q (w 0x1e0c29d845b08b2 0x44c39184c107ce 0x49401387510ebe 0xf9e26580ab0516) (w 0xac616182b105d5 0x1040da81af04c2 0x8f405585450146 0xf9c38381210996)))) (q (q (q (w 0x15241ad851087cf 0x179c3e8435b89a2 0x296406887830156 0xa2c16d82d703fa) (w 0x2ac3a887230982 0xf9e1f384cb004e 0x1c1c130813d0561 0x1040da81af07ce)) (q (w 0x2ac3af85450146 0x44a020c4cb047a 0x1442020c04114f6 0x1e0a051c80509a2) (w 0xad42e240418082 0xba402040ab856e 0x2482013c77b004e 0xdf41a24041879a))) (q (q (w 0x6be0b484ac8227 0x228c0dac52d0951 0x109444d42b189de 0x77c0f184a885d3) (w 0x13061ce833087cf 0x132e03280e701f5 0x11c28fc04f030d 0x145236ac3250bcf)) (q (w 0x2aa377c38106ee 0x1c8e16d8707851a 0x77c13381bf0b89 0xb6c0c381890b0a) (w 0x3bc07880e705b2 0x3d402f81588e6f 0xf6a02fc1870306 0x144c1ae86a70af2))))))) (q (q (q (q (q (q (w 0x16bc02f84a50f5e 0x1bbc19085850b12 0xf3439b879907ee 0x82447180c1019e) (w 0x162419083f68e83 0x10044b147518796 0x1d7e2f783450616 0xb523b5c0ab1479)) (q (w 0x1dee2e8826b04d2 0x13240d385c30a71 0x1dfe2028538834f 0xfcc3c1c37d1159) (w 0x4bc036484988b6 0x175430a8434909f 0xe4c04183288c2b 0x10d2428c3330142))) (q (q (w 0xfcc1e584070c32 0xf7c1af82f907ee 0xff2430c3cd07ba 0x21b619a8333078a) (w 0xc92441c1df0305 0x186443084350682 0x39c1e581250bee 0xd7c17c80fb01fe)) (q (w 0x226e1e683dd07be 0xf2c2c485e707ed 0x248652f89508bcf 0x17020d3c4c7034d) (w 0x2552490c6351242 0x1594387494d8832 0x268e154866c92ab 0x5c24d5c26b0ba1)))) (q (q (q (w 0x271e0c2818903b2 0x2184308837b0b9d 0xf7c1af8407086a 0x1ed2430c3cd07ba) (w 0x11ac22980f90796 0x1c3a4efc3cd07ba 0x13c0c249e188b6 0x27a6073806507ee)) (q (w 0x27ce36789e70db5 0x1852512c6110869 0x28f62a287051436 0x1ed42b089030acd) (w 0x5ac252870f147a 0x15e4012802f030a 0xbec07380e5063e 0xf741ef835f07e6))) (q (q (w 0x28f63cc8705079a 0x39c523c0e50af1 0xd7c1f98a5985f6 0x28f651e870294d7) (w 0x1c2425c85691491 0x18141e383ad142a 0x48c38085cf0c9a 0x151451e84230836)) (q (w 0x1294496831f0e0a 0xbc0c2818903ea 0x3943818579004a 0xbec1ee835f01ce) (w 0x1e641e683df07e6 0x28f4456870c947b 0xbc0c284a50e1e 0x3943818579004a))))) (q (q (q (q (w 0xfcc17d879901ce 0xf341ee83df06be 0xb442b38684947b 0x6140c48125094a) (w 0x15e4012802f125a 0x7fc2e04a4985f6 0x271c0c481d90b6a 0x29ac012802f030a)) (q (w 0x29be073893f1282 0xc941a081250869 0x16cc2dc86010bea 0xbc49689c70266) (w 0x15145248a6b004a 0x39c07283cd07e6 0x14fc0f94a4986be 0x173c2cc862914e7))) (q (q (w 0x242c3c78a7b8832 0x8240ff82d10ace 0x624169816b094a 0x94017892d030a) (w 0xd7c17d831f0af2 0x29fe29f854a94fb 0xc942de8341086a 0x180c2fa81a709b2)) (q (w 0x16dc10481ff0c02 0xb4c0ec85b30b72 0x271c0c48133024a 0x94017892d030a) (w 0x28f45248a7d14d6 0x8f41ee83df06be 0x39c07283cd07e6 0x67c0b846018f32)))) (q (q (q (w 0x271c4b68159030e 0x25044ab87368c07 0x28f607280e70b0a 0x240d3866d0d0a) (w 0x8f430080cb019e 0xbec3cc80e701ca 0x241a300c3cd07e6 0x97446d4a498552)) (q (w 0x29f60c2816911b7 0xf7c5358025005e 0xf343cc80e307ba 0xd843fb86849513) (w 0x1a0c484842b07b6 0x69c301831f1266 0x161400485b30b5e 0x32c06780f10afa))) (q (q (w 0xbec3008a890176 0x1e641f980e501ce 0x15e2300c23d079a 0x2a26072890985f2) (w 0x2a3638289e10b9d 0x1a1422d891d0b9d 0x10d43088a8d05a2 0x14e248ec46b0a8a)) (q (w 0x128613489510942 0x28962e78a7b1449 0x16742c1810304e1 0x14b42a584d90c52) (w 0x116c253878f0a6a 0xb444858a250702 0x19b4169820903fe 0x76423583f1123a)))))) (q (q (q (q (q (w 0xeb42778a148207 0x2a344dc86050e12 0x1c3432689e10e1e 0x49444f81230e02) (w 0xbe4208844d0206 0x940178189030a 0x2a24496846b0242 0xf7c20384cb06be)) (q (w 0x40e30083cd07ba 0x174c22d88850e1d 0x271c2d985b7034e 0x24b407282f90206) (w 0xd7c5448025005e 0x180420384cb07ba 0x29f41e683df047a 0x38c5448025005e))) (q (q (w 0xf741ef835f0996 0x14443ba4103879a 0x182419983ad0972 0x1d7432c85eb078e) (w 0x1fd418584c3098a 0x184034806b08d6 0x3ec07c831d06f6 0xbe41af810307ee)) (q (w 0xf741ef8407060a 0x29ca081c601079a 0x1cdc4ab81ff04fe 0x10d422d870f0e82) (w 0x16240658a5d0ebe 0x15ec308862f0afe 0x180c1e68009034e 0x15f42d985850b5e)))) (q (q (q (w 0x8f407380cf0182 0xb5a138c0f10802 0x61415a85430942 0x19b439b896d12ae) (w 0xcec20f84a188be 0x32c300840104e2 0x240d3861b01de 0x16142d78603079a)) (q (w 0x3c4060857d0b66 0x8f40738103019e 0x16760738a8884e3 0x69c30d80ef0941) (w 0x16142d786030012 0x39c078857d0b66 0xcf41ac8479047a 0x9c41ed859d0676))) (q (q (w 0x33c0658601079a 0x9c608180ef0182 0x10041a2845b0d09 0x128454483da8943) (w 0x1a0a250c0e7079a 0xd841ed459d9266 0x117c2ce842b0fee 0x181619e833b079a)) (q (w 0x18261ed835908f1 0x128419d86050f6a 0x162430d81a704e2 0x8f41e6857d0012) (w 0x33c06580bb0c02 0x40c07780e70182 0x9c608180cb0cde 0x179c2c4896d13d1))))) (q (q (q (q (w 0x5644f4433b8b62 0x68c0d385ad0012 0x150c25285628013 0x25b44ab82d1030a) (w 0x157416a41a38b5e 0x128c0ac8539037e 0x68c0c381890ef6 0xdec2c280f30b5e)) (q (w 0x8242d589208347 0x6e40fb896d05a2 0x68c19089e90daa 0x17dc1fb837b01fa) (w 0x14e20d1c0090676 0x254416b849f04d2 0x7fc4ab80ab0a86 0x157425185388943))) (q (q (w 0x128416c805f0ef6 0x3d42c280f30b5e 0x19b402fc1a300ca 0x2431080cb08be) (w 0x33c06089bd0676 0x9c41fb837b047a 0x40c3008401079a 0xfdc1bd80090f6a)) (q (w 0x9c44de833b0c02 0x8f408180cf0182 0xcf43af41a3879a 0x213408144a188be) (w 0xfdc1bd805e8947 0x33c06089bd0012 0xdec00484a1079a 0x26f419d862107ee)))) (q (q (q (w 0x128c1e680cf0182 0x8f408182710c02 0x6fc0dd818880bf 0x1b5214dc53f0536) (w 0x16b419089e912da 0x17dc2eb85d90af6 0x115438744a18676 0xc2a251c05f0c02)) (q (w 0x128c099847906b2 0x26f419d85ef00be 0x40c06780c104e2 0xf340d183db047a) (w 0xd14215859c80bf 0xf3411e833b0012 0x26f41fb837b0802 0x30406580bb079a))) (q (q (w 0x1fdc2ce4009819e 0xc2c19e836108be 0x18842f783f706f6 0xf6c11e89bd0676) (w 0x32c05d8009079a 0x1ed2004c0cf0182 0x3d414d41a38f02 0x167423c85490a9e)) (q (w 0xc2c250835906c2 0xcec2f783f70176 0xf6c165823d137a 0x17c00484550346) (w 0x26f41fb837b0676 0x32c06780c104e2 0x8f41e686010206 0x15e202fc6690013)))))))) (q (q (q (q (q (q (q (w 0x49402f4103804a 0x394073810301fe 0xf7c1af86c70f32 0x17e00483cd07ba) (w 0x3ec1bd80250fe9 0x9407f41a387ee 0xf744ef846b04e3 0x1b7214dc3cd07be)) (q (w 0x941e5833b9516 0x68c334812501fe 0x1b4c363805f080e 0xf341ee83df06be) (w 0x101c0d1405f8012 0xf741ef835f0f32 0x227c4f94361879a 0x17c36286690846))) (q (q (w 0x241e683dd0822 0x17c065866880bf 0x263c38240098012 0xb6202fc4c30992) (w 0x91a22fc9570e46 0x29ac3cc44a18512 0x128e1e683dd07be 0x6a614e81a90bb1)) (q (w 0x20cc12382370376 0x159a2aec7050dbe 0x91c37b8a6f094a 0x12961f982d105a6) (w 0x15742cec10b048d 0xf743cc84a50dbe 0x12960ec83cd07be 0x96c29882b312a9)))) (q (q (q (w 0x1bda2aec6df1066 0xb441698797048e 0x6240b484a50aba 0x94017892d030a) (w 0x38c1e683df0946 0x28f437b44a58f32 0x34406786ed0dbe 0xbec3cc8265094a)) (q (w 0x129600483cd07e6 0x128a2aec0190d2d 0x11842ae44a3901a 0xc424383970106) (w 0x154c32584e7078e 0xbc4155866b0246 0x1ba437a82c30ada 0x10d22aec0270242))) (q (q (w 0x160c30983438686 0x6ec14e85d70bb6 0x20cc12382370216 0x7d420882cb0aba) (w 0x24fc1be85988b5b 0x16622ebc2fb115a 0x175c3c08773063e 0x20cc1238237052a)) (q (w 0x16b444a84190cd6 0xbc0c2818903b2 0x24b41ee83df06be 0x128c00e80cf00d2) (w 0xf341f982fb094a 0x2a240d144a38012 0x129617c84cb0dda 0x132426382390a71))))) (q (q (q (q (w 0x16b607d83610206 0x16b417c84cb148d 0xbe420384cb094a 0xf341ee83df06be) (w 0xf2c54586f6894b 0x2425245ad8dda 0x16142e844a58946 0x14ec02083448ba3)) (q (w 0x12922ebc45908b6 0x2892252c009101a 0x82416986f708b6 0x1bb436f812503fe) (w 0x176e44a866a8bb3 0x1400e85d90aba 0x1044251892d080e 0x7640fa83dd06be))) (q (q (w 0xf7c01781850312 0x1a400483cd019e 0x129c4e3455d894a 0x16642de83810b66) (w 0x17660c2818903b2 0x13142f3c4a70ed1 0x14d411b81bb0bb2 0x6242ae8833048e)) (q (w 0x3ec1af802f07e2 0x1a41ee83df080e 0x12940028001019e 0x2102002c3cd0946) (w 0xd642bc44a3879a 0xc7c3da83db08e6 0x16142d985af0c06 0x3bc07883cb0afa)))) (q (q (q (w 0x39437684a3019e 0xfcc17d879901ce 0x7640d440f1879a 0x6140c482370376) (w 0x29640178833048e 0x40c07f81330cf6 0xf741ef841f0842 0xbec07887f901a2)) (q (w 0x1e641f980e501ce 0x203414d40f1879a 0x2407886e10dda 0x19ec14d4359800a) (w 0xd643fc89af01a2 0x241e6800501e2 0x159c2028112800b 0x3c62c280ab0aca))) (q (q (w 0x155a089c35f14b1 0x42c33443598ada 0x44c017810b848e 0x394073810301fe) (w 0xd7c363879907e6 0x1b0c06883dd07be 0x44e0028009079a 0x3ec07c8047109d)) (q (w 0x11ce2c883cb07ee 0x94017810b10ad 0xcec06886c70796 0x1b1c089840706c2) (w 0xf741ef835f0da6 0xf3400286c301a2 0x127c29c40098012 0xd042028a1b064a)))))) (q (q (q (q (q (w 0x44e26e88c68217 0xbd219dc20b0759 0x238a203c2a90ada 0x162407844a38412) (w 0x12961be8a7481e3 0x157615888cb1341 0x164626484c70a71 0x16be1ba837d0a21)) (q (w 0x18522ecc1bd0311 0x15942b3854106fa 0xf1425c832e8bdf 0x180e16182ee8c03) (w 0x15844d5837d0bf1 0x181649f8531107e 0x18462a182670ac9 0xd0a30dc37508ed))) (q (q (w 0x10642fe433f867e 0x12e424b43438856 0xa0c541462189ba 0xcee19d85108cb3) (w 0xf741ef835f0af1 0x1b5606a86828af3 0x1c8e2b4856b0e01 0x196e30a83630cb5)) (q (w 0x196a01dc03b13ed 0x1d9a32dc6ef0802 0x91a39bc70f0ada 0x1ba2149c1510526) (w 0x1d063b28701126a 0x6da03fc07f021d 0x9c16241b7804e 0x1d7e01387e4858b)))) (q (q (q (w 0x1aaa3bdc0271049 0x9c46a46ab804e 0x209601388d68fcb 0x3a3f3c0270fcd) (w 0x9c458400f804e 0x88e01382229083 0x6200ac0270029 0x9c0f84019804e)) (q (w 0x213601388ae83e3 0xe12427c0271165 0x9c3594385804e 0x20e601388388d67) (w 0x282210fc027043d 0x24443be4027804e 0x22c60df88f2915f 0x1aaa459c1c102b1))) (q (q (w 0x7d417548c78ade 0x235600786969197 0x166246bc0ed04b5 0x238e4958a190082) (w 0x2372002c17b0009 0x24320f0c1e103be 0x6431548f38b06 0xec4013800f121b)) (q (w 0x8ac1aa491d877a 0x25564d486f69243 0x1a124b6c13d0ced 0x5cc3bd49b98196) (w 0x6400a88d4937b 0x277e25d819691ab 0x2786161813d05dd 0x188a4f4c2a3043d))))) (q (q (q (q (w 0x87a4f9c00f0032 0x87a203c40704b2 0xaf617a82ef057a 0xa8c412821f0e49) (w 0x165450242bd857a 0x162402383f68e4b 0x4cc06083cb01fa 0x14c412049f7879a)) (q (w 0x285612f80089413 0x2432512c0770665 0x1712486c00f002a 0x1bd251ec27b050e) (w 0x1bec00446d58daa 0x19a252cc0bb148f 0x28242a64a6b8522 0x29ce0eb87e694df))) (q (q (w 0x125a53dc12f0c85 0xf7253ec4bb09ba 0x1bc2541c3cd1372 0x20341ee4a8981a2) (w 0x27de06789f69517 0x144a546c15f14b5 0x10044744a8f8a8e 0x2a464fb829a91d3)) (q (w 0x2a0a549c06301f9 0x8840db48e991d2 0x19c43154217842e 0x6da110c6db0e1a) (w 0x1a12163c2c9058e 0x1a1254aca83085e 0x279c3b34a978846 0x1e3c20886f7152e)))) (q (q (q (w 0x27a41aa4a998e1e 0x1cdc1aac9e1027a 0x2a64068829b0ece 0x1b74541870f04c2) (w 0x1e3c3608735000a 0x2a443da429b952a 0x29cc54649e988a6 0x1dcc2d984ad02de)) (q (w 0x39c07280250afa 0x3e407f837b0702 0x32c09288e907be 0x1b741e68685085a) (w 0x2a543c786c1000a 0x2a0c39a829b13d2 0xb4c32d878894e7 0xbc07f82470d1e))) (q (q (w 0x1e3c2088861004a 0x1cd44f48767152a 0xf3406883df1506 0x14d425387728cb7) (w 0xdec1c0865b1386 0x3441ef835f11d2 0xa6c4f48a730dee 0xa6e39a8a83079a)) (q (w 0x196e50a82610dbd 0x27dc1e5827107bd 0x40c07f468f879a 0x11dc03084c090c3) (w 0xbc2bc44c181fe 0x6400a801a91d3 0xf1c51249e9801e 0xf1425f852893ef))))))) (q (q (q (q (q (q (w 0xf7c4748244944b 0x23a6474824694e7 0x24da4f9c01513e5 0x1436e833702be) (w 0xcdc54b8954866f 0xcde14d83cd0ece 0x1dec127818b120d 0x38c4d9813d02e6)) (q (w 0x98436086f70f32 0x1a1249bc0050dba 0xcdc49b83cd11b2 0x20944f049378536) (w 0x5cc49b878f0e6e 0x119c3cc80e31366 0x1b7414d8261066e 0xcde38786c1000a))) (q (q (w 0x4cc23a868f0f69 0x3fc01287e08d1f 0xd7c34281250836 0x1dcc4dc83df07ba) (w 0x1e640738735079a 0xd1214dc3370536 0x23c451983cb06ea 0x115407780cf08ee)) (q (w 0x11543cc833785f6 0x24de1e6829b0fb2 0x52433689311519 0xf3449b83dd0846) (w 0xf74211866b0012 0x6a498c3cd126e 0x5cc4d98a0b0166 0x2a34150877b043e)))) (q (q (q (w 0x2452386670ce2 0x22543368a59112a 0x2274335489594b2 0x2256004865b112a) (w 0x88249bc9330ec9 0x5cc46d80eb0e2e 0x1412882a9114a 0x12fc5008a248e2f)) (q (w 0x288c3d349558456 0x87c05a82769373 0x2924154815d0d2a 0x1d943a086710586) (w 0x24d435e49e18d4a 0x2cc1104a018296 0x87c0b988db1416 0x101c54682a1114a))) (q (q (w 0x26e400289e11402 0x2449888950e2e 0x3b407586268443 0x1f9c0b982c904b6) (w 0xa8634886a313f6 0x2cc07087b1144d 0x1f9c0b982c904b6 0x1a4400283d7151a)) (q (w 0x5d446b44078542 0x884203870c8c4f 0xd52110c8950012 0x1b7c37a83558ada) (w 0x24110868d0dd2 0x2432d88951262 0x14e424f848c8443 0x101e29d856104d6))))) (q (q (q (q (w 0x96425e821f0339 0x87c3f2465b82be 0x1f2a351c2ab0546 0x3b434a471782ea) (w 0xd7c0d147e581d6 0xbec22c83df0f3e 0x68e1e6829b07ee 0x125a138c12504e1)) (q (w 0x9e42a584cf097a 0xc1429d815f151a 0xa6c1e680bb07be 0x1fd617c87f4912b) (w 0x225430a81250c1d 0x1e7c1af834508aa 0xf7c17c845b08b2 0x291c14d83cd0176))) (q (q (w 0x158a307c0090442 0x2ac26c889589ee 0xf6450c88e30fee 0x14ec02085f90c5e) (w 0x1dc43f38a8c91af 0x56c16348e38d52 0xf7a498c7e714b6 0x1f8a4dcc3cd14b2)) (q (w 0x1812053c0a707b2 0x29d424f8539015a 0xdf4053879f0832 0x1e5c4568041056e) (w 0x13417d89410a76 0x8843cc83cd07e6 0x20e43de40a78536 0x2b63b886a911c6)))) (q (q (q (w 0x24a431484d70389 0x228c24f85390476 0xb3c16885411436 0x4942f78615056e) (w 0xa4056831f01fe 0x25041e68025005e 0xa61af841105f6 0x1f84146867d1135)) (q (w 0x18642c7810b086a 0x15f42e880f10bee 0x13417d89410b12 0x22056c3cd07e6) (w 0x38c1e683f30052 0x29643cf835f015a 0x8843078799014e 0xa64dc80050536))) (q (q (w 0xc7c45185410c29 0x39450a802881e3 0x15e2014c60f0f32 0x942c0410b879a) (w 0xa4072810b038b 0x13417d89b914b2 0x183c3cc83cd07e6 0x20341ef40298442)) (q (w 0x176a085c029079a 0x116c08586e111ae 0xa414d822108b2 0xb464fb864a8477) (w 0x16b226bc0291019 0x68c1af861504e2 0x42c11d84d70f3e 0x88422a845908b6)))))) (q (w 0x68e01486e10536 0x3fc09784bd05a1 0xc7437480ad004a 0x1b0c1e683f3060a) (w 0x2b61af83d901ca 0xfcc34781330c35 0x23b879a 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,544992735355641897),(4,756671264831758421),(7,119860593524869),(8,12080816263),(10,119860593524871),(12,119860593524883),(13,80273342496796),(19,123709689569415),(20,54708357927066548812030004),(24,62871669684270893737582734),(27,1044953874766020741),(28,66800826099900788803485832),(29,98967322140813),(31,1062977067489263784),(32,563017029469773901),(36,69826370871355),(47,105561505751093),(61,18777597050402363529304283675741339692),(62,32988905898013),(63,44530679470490663348213389820904472580),(69,2150098844208105591415719610859524),(72,468400752277372945),(75,9445872508942676525088),(76,4685981953163004616783),(77,53198824209243672341971077),(81,67793163366038864226610669230240669762),(82,2292174757820739162940200808988716),(83,2535600813986337430961136148717620),(85,14905541226988472623148),(86,134703592948452824968680674820093644105870468519886871),(92,102814404739219),(108,207993875794555023565875363844),(120,11602052046341595020410761271832792545437166354460),(121,30830486412040401280090116),(129,2804215883863232159750),(132,3837206520499544596488),(133,36573917221508354666954804),(137,1153060609002700976),(160,4686036006804967399511),(161,7674633757517434462344),(162,572025879535558743),(163,9445746396616225054880),(164,563003285574426644),(171,1315075283132653572),(172,1315079681447600132),(179,810742502202318980),(183,1324083581899038726),(184,1324114368627269638),(188,95668787273862),(199,69827377856572),(209,36573917221512752847822900),(211,1801498680323637266),(212,307041168638452088749129302044),(215,752161617890566214),(216,138551351550127),(217,68726725271643),(218,554003234286264358),(219,102266259734690),(226,436887101368336389),(230,623994324093810174514053849224),(231,9298023809293779116180),(240,69827377356839),(245,9445602263833815408807),(248,9445602261634590720145),(249,110016861820450414577287212),(266,20605184100368234344513846969725632540),(267,1085469776657326242),(271,869296994543542434),(272,36573917221508354666922036),(273,869296994543485073),(280,68726725238869),(281,1328598175166021636),(285,262472608248006018794751795223),(294,20771479616327491572077834781940203566),(300,106115422920873),(322,122406174390864111850373126),(329,238715522013962260),(333,4649124500410815144021),(335,307041168527758110209454997532),(336,76471642469111448349081664),(344,4685981958661636603942),(349,4649056922773817245740),(350,77380587377133458709299360),(354,106115691282594),(355,12819202210),(369,108307734503444),(371,15839436964),(372,563003284902903825),(379,80273342496835),(384,887298196832829572),(385,896305396087570564),(388,11953832471272177942564),(389,178125984538628),(390,120960776315085),(401,1468220762757849094),(402,1468229558850871302),(404,13826056326),(411,314468810091766587698750611477),(413,55829868007631132777986213818562650153),(415,12839492380485957165084),(417,119688268305299409180672066),(418,15053020595190753755202),(420,923326993851793540),(421,27808467073959402814881796),(422,932334193106534532),(423,138553499295951),(424,101166210342935),(425,986377388634980484),(426,9335065917328412975266),(427,119860593524899),(428,1139534415548391612),(429,4612235519711716900941),(432,3911101603527679721492),(434,1010196855158174857030877593632),(437,15570935972),(439,14966907014),(447,38387453479846891496267846),(449,1153060607593291957),(450,58337681405932864185581713),(453,9445818463007429492910),(465,549493036447842323),(485,1842020080779714564),(487,68726724976693),(499,468430992672546863),(515,1000293939749469428471892009019),(516,9445746397716004733073),(518,123160269275291),(547,12148088853),(549,9445872506193092165652),(559,1000293939048362536085582250013),(562,15571001508),(569,1012661249297580984452618813444),(574,33249297426094274868748325),(582,27112816739),(584,15944260919304),(592,292763115253374996),(593,508965588744806441),(594,274854729019115365490154291206),(608,65289300052602024003633172),(613,47831507435527),(614,101553310987325458780332041),(620,1639371844329504812),(621,1639378441399271468),(629,1135039063399170220),(638,13503521126143398363182),(639,13503584177088541343790),(641,16108085422),(642,16040706222),(655,3837242549296160636935),(686,55616122297514336965156958),(700,25692699230087530059710468),(701,1751936540138848260),(702,1769950938648330244),(703,1787965337157812228),(705,1751958533056086060),(706,1823994134176776196),(707,3318039),(708,1842008532686258180),(709,81919790981188),(710,19948751844240868136501252),(712,7181320242),(714,468430992672219143),(715,3173137230899041058820),(716,262470492037476332793191841836),(717,3350807),(718,3431333108283651366932),(719,3318043),(721,68725987065885),(722,2150158270771006118243477641109550),(724,3219749),(725,3252517),(727,508966138500735047),(728,3350821),(730,3252519),(731,3285287),(733,3350823),(734,1769972931565568044),(735,1787960941393371154),(736,1783483730447679532),(737,1801471740275482642),(738,1819512527466643500),(739,1842030525603495980),(742,18610368442077862137924355328336510980),(743,14352044320389790793794),(745,14499618272979467206722),(746,14794766178158820032578),(747,1010197460063806521014512951362),(748,4021858607171692167176),(750,3350845),(754,3350847),(755,495454789862965318),(757,3252549),(758,3318085),(759,172884047579944536523232365190066219761692),(761,3252551),(762,3318087),(764,14942340130748496445506),(765,26643054691),(766,14610298737421724516418),(767,27381252195),(768,1085491219751551172),(769,1153027620096901280),(772,3579082728200118837280),(773,3285329),(774,3318097),(776,69825297096763),(777,3318109),(778,2515281263158786803703400460992540),(779,9335137999664684212432),(783,80273342496875),(784,139104395755684),(785,756685010740740136),(786,954843394345042004),(787,104465954054279),(789,1134987379439861884),(795,80273342496894),(797,15053047628335000698926),(798,1080944183911415920),(799,80273342496854),(800,80273342496870),(802,572010485164728385),(803,657604719426961424),(807,54429382639636),(812,68723436593188),(813,7121271974300468134024),(818,8560118009301033877637),(824,12953395335),(835,1076487868787630288),(837,9445818456959310536864),(841,508960089911697440),(842,1008886589873487968),(843,810728206269186100),(844,12876304794493026664514),(845,4685909891720273322016),(847,132506252386440),(849,633901772974109457857230741666),(851,15053034108739421585474),(853,9445818439364506828960),(854,37480722203628425615786028),(856,2150098844208105591415721020260358),(857,9335065917328412917905),(859,572017632124526614),(861,563012080190726176),(863,75324599894032),(868,657600871001948200),(874,1135006070466060309),(881,119860593524856),(887,508963938873499696),(893,12148088980),(899,122106193731489567728967709),(905,1080962875139153972),(907,8892199939422498652295),(909,98964435640381),(911,508963935249268753),(913,1157564208629153856),(914,88859885128367218314510359),(915,1139516820744937641),(917,103908211294240),(919,80273342496888),(921,103366442524805),(923,1157564200911634496),(928,8264880003536931782708),(936,123616465476733269268643844),(943,1135039063063625924),(949,1000293939196121152205449863212),(955,3910998008641085620268),(957,869298644079460514),(959,441403896880578610),(961,572025878461669447),(968,463924093772251215),(969,65975060242485),(970,46732801212438),(971,69827377741886),(972,51682885672982),(973,1013432525396541492),(974,51682885394454),(975,50583374045204),(976,118761551470725),(977,45634095063069),(978,1067469668241768532),(979,1134995625105686592),(980,88518739886144),(981,51682885673030),(982,12950091770787864870978),(983,4464621033075656753200),(984,128105990062120),(985,139104396050628),(986,123314344747336099095494722),(987,382843355748802580),(988,96113661366432238636785710),(989,959370087072440467),(990,855785096015585430),(991,1044936279962443912),(992,47834460618772),(993,69825498669118),(994,1823994134915096582),(995,752191854459879465),(996,77380587593332631719485609),(997,8892199939422498898056),(998,572025878662783005),(999,14497259668),(1000,69827377725500),(1001,127557376254148),(1002,68725651243059),(1003,45633759518740),(1004,572010484829143110),(1005,2271904730338006202848682145497134),(1006,562985690770702365),(1007,292763116058705949),(1008,144296839291692997547935750815164783443972),(1010,123155436830816),(1011,1139514621721690274),(1012,1067415241073754160),(1013,1067421839351357493),(1014,563003285104230429),(1015,103912238432364),(1016,129757942816937),(1017,436900846605959197),(1018,3911115110478942609412),(1019,69827377856604),(1020,436895898602479645),(1021,508942496047636512),(1022,468430988847120391),(1023,414377898519330836),(1024,53330676531260),(1025,563003284097843253),(1026,123314603042287727034376258),(1027,563017031214440493),(1028,29139205857288),(1029,508960090515308561),(1030,12080291861),(1031,114905475416096),(1032,103912238432348),(1033,22542136033297),(1034,2576168110887181895000463889670188),(1035,10133700628),(1036,563017029805252677),(1037,277331515939624790701357154348),(1038,50583239688245),(1039,53332488618001),(1040,50583239565348),(1041,67623992074260),(1042,1139516821281816738),(1043,68725651431484),(1044,563003285440069692),(1045,8456511521),(1046,382843355278901268),(1047,53332018757661),(1048,101167217877140),(1049,46732801359908),(1050,12885696545),(1051,860257356205662311),(1053,22542136016913),(1054,108307600261140),(1055,69825297104947),(1056,77378373745326614956474513),(1057,138546787393569),(1058,53332622934045),(1059,50583374045237),(1060,572025877991931983),(1061,7121298999747529801873),(1062,1085473625552068770),(1063,9335137974922450845856),(1064,70125372265985450032898184),(1065,567506885201797173),(1066,562985691710398512),(1067,29139205685253),(1068,47283362570293),(1069,53330676514864),(1070,572010485164728352),(1071,563000534983155732),(1072,22972136520615295172362246),(1073,68723033915421),(1074,572010484829044787),(1075,2990417),(1076,15101296853),(1077,92365487071272),(1078,8892375595203075539080),(1079,436896998315237396),(1080,436896998315434013),(1081,999887088206897294),(1082,563017031214342189),(1083,7083986621302783344693),(1084,864759852227338293),(1085,508942496047562769),(1086,62128917282833),(1087,101167217672325),(1088,130304812490844),(1089,3837206520499544596516),(1090,8456249377),(1091,69273595117616),(1092,47834460618805),(1093,69277621690429),(1094,123151745196053),(1095,123151745294369),(1096,68723839205405),(1097,103908211294237),(1098,572024230469156911),(1099,495453140528291910),(1100,4058752127208035762198),(1102,68725315903517),(1103,562996688168656916),(1104,9445746396616224669841),(1105,572024230469492830),(1106,869298644079460476),(1107,314470321470415540720478142508),(1108,554003234286264390),(1109,9445746396616225038496),(1110,69827377872990),(1111,16912310364),(1112,5963285945831621582885781317689350),(1113,1315111018065862660),(1114,5839044627),(1115,9335065917328681246855),(1116,13154680941),(1117,140754468872380),(1118,1080980467325198420),(1119,572025879736934494),(1120,636364051456599911014700556424),(1121,1324083581899038729),(1122,103366442524835),(1123,8892344059559182352544),(1124,109407715909714),(1125,7121298999747529670705),(1126,4685981960860727042096),(1127,999900284091367574),(1128,139102986403949),(1129,1071978770998018193),(1130,981897982156111924),(1132,562996688168853533),(1133,106115020144790),(1134,69827377872958),(1135,972891881875767367),(1136,17594132267013),(1138,51682885648403),(1139,869296994543140880),(1140,1724207859333240417215798782869510),(1141,10805764116),(1142,53332421550148),(1143,572010485097168925),(1144,572010485097603104),(1145,262462633392378466706752110620),(1146,106115490029732),(1147,7969930302377627287687),(1148,4649011904371877331020),(1149,981897982156210240),(1150,76472675504756587238326352),(1151,119860593524862),(1152,121501739794452),(1153,15090008677071349866542),(1154,572019282063188035),(1155,869298094323663008),(1156,342311506039324676),(1157,16912310332),(1158,1135026966690889852),(1159,623994323614019179416045093024),(1160,8389484636),(1161,68725651243067),(1162,68725651234845),(1163,69827176046639),(1164,68725986992195),(1165,69825296998447),(1166,1135030815786934396),(1167,77378373745322217580773392),(1168,1153054008711389344),(1169,262472305868950137102397882384),(1170,277330608654923736974124138512),(1171,106115490029716),(1173,68725651284027),(1174,46731995906053),(1175,3837386691975785865248),(1176,9334912788343341523106),(1177,139101174407316),(1178,139101174407332),(1179,8265010639265697071200),(1180,1513271053555212304),(1181,20605184100368234123130393486312914948),(1182,1157493281471881280),(1183,8523702366),(1184,69825297129531),(1185,1157494381789184064),(1186,140754468700269),(1187,572024229395554336),(1188,572025876515348512),(1189,108312969494662),(1190,68725584339004),(1191,76170185763930494244798588),(1192,69826370846779),(1193,1819515829424324652),(1194,633898146196754207207302111401),(1195,14905446628855839596585),(1196,571992890025566240),(1197,119860593524822),(1198,118761551470739),(1199,752158315127275528),(1200,21103644601263457654040081686669410348),(1201,50583642480708),(1202,9445602264933595480209),(1203,9445818439365111021713),(1204,14765694997),(1205,132505782591608),(1206,106113677393948),(1207,563003286044024861),(1208,122408425186410819356295234),(1209,119688342092277903713206338),(1210,1134986277444886544),(1211,9445746397715535364256),(1212,959366236432547868),(1213,77379074744119415330734096),(1214,1080983771162443888),(1215,562985690770808864),(1216,972894630655205523),(1217,1468220762757849127),(1218,200665972908036),(1219,4132561606656395673604),(1220,277331515423093440838376136765),(1221,468430992672694351),(1222,35738154803217),(1223,563017030878896181),(1224,1747458235386396716),(1225,4685909891720541642781),(1226,104465954029591),(1227,104465952989207),(1228,1153045214162182304),(1229,127556503502957),(1230,9445818460806795862192),(1231,896320791800627335),(1232,572019281996005438),(1233,1139514621720789020),(1234,117110337872005),(1235,123709823819924),(1236,50583239802933),(1237,1819488887564034066),(1238,9445818463007429894320),(1239,5704802357),(1240,1777731),(1241,106114214838422),(1242,53332488618013),(1243,53329870954518),(1245,69825498636355),(1246,7121294492298605027490),(1247,140754468872412),(1248,292763116192899092),(1249,382841706011574301),(1250,129757943079076),(1251,88859885123832280323784710),(1252,14227628085),(1253,7969952820925654245509),(1254,123153825849411),(1255,8302007727800557535380),(1256,139104396050596),(1257,6308945987),(1258,77380144857964063808102545),(1259,62128917299217),(1260,972894629581176964),(1261,68723839320093),(1262,572025879736934462),(1263,8892159402627806052516),(1265,77380144848956864553558185),(1266,292766964349378577),(1267,1139534415548391605),(1268,119860593524764),(1269,4169459613797343305769),(1270,562985691106394148),(1271,77380144848956864620781744),(1272,122604070346862),(1273,981897982156013608),(1274,13503584177088541343783),(1276,104466222637203),(1277,103366241099924),(1278,981901280825409620),(1279,103366442524841),(1280,106115020120188),(1281,508963937866604583),(1282,88859885128367218314510342),(1283,959366236768223379),(1284,67623992074276),(1286,563017029805056045),(1287,123709555384525),(1288,563000534513369133),(1289,1468229559052197894),(1290,6826110525332521672789),(1291,53332622835729),(1293,69826371084375),(1294,121504558719036),(1295,7859195762299617910844),(1296,117110136447109),(1297,139101174407337),(1298,9445818464106471358633),(1299,70124486754712069675851909),(1300,35736074240020),(1301,14765695124),(1302,14295400541),(1303,959348093014220860),(1304,2576128491667288936085707345477676),(1305,53332622811168),(1306,262463237744553761983627837444),(1307,8892402627796626940069),(1308,163426221028544491710826299398),(1309,32038674249289998237229062),(1310,14905446628856040955950),(1311,572017632325853246),(1312,1008926177124515936),(1313,262470492037476332790507159556),(1314,495453140528029734),(1316,1139516820744962208),(1317,9445872508951737409712),(1318,8560118009301034123397),(1319,116553870123029),(1320,14227513365),(1321,2150173130585465956269840052797468),(1322,810716658577932308),(1323,4686022496006420889679),(1325,103366241099940),(1326,119687567288493311217205314),(1327,13503521126143398363185),(1328,562996686692458525),(1329,990909029164687493),(1330,2576128492272046993798198600974340),(1331,53330676531248),(1332,16175169732),(1333,756673461237555240),(1334,563003285440184340),(1335,563000534983155748),(1336,572025878663061566),(1337,210474592093025682629977063430),(1338,262474119257666047147430658054),(1339,32040297801484556246286402),(1340,15839592661),(1341,79169199546396),(1342,1139543210030604452),(1343,68726724984891),(1344,68725584339012),(1346,572024229798355023),(1347,1643872141999194156),(1348,1080962874132307989),(1349,98962221211730),(1350,12617949353),(1351,37783101322570959925256240),(1353,17593662578695),(1354,69277621870677)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2612747,get4 s2612747 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2612747 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x29c11d80ad1515 0xf340d187990216 0xa4370829b0442 0x29e4448029800a) (w 0x2b61aa814d1365 0x42e2b18a5f05a9 0x68e2b785690e19 0x55a110c91705a9)) (q (w 0x152c12381c1005e 0x13dc28942718516 0x14d4502867885a3 0x401783f10612) (w 0xf3446c830b06c2 0x1042e785e90b76 0x175c1ec845908b6 0xa4053853b05f2))) (q (q (w 0xa44d480050536 0x167442b4309879a 0xd841e58025005e 0xd7c1a283d90052) (w 0xbe414d845b08b2 0x116422a835f0c2a 0x29c17c829b08b6 0xc2601488470612)) (q (w 0x31406b857f0685 0xae226bc3df07b6 0x16ac2ef840704e2 0x10641a185d30bf2) (w 0x78c29d804107b2 0x134456837d09ae 0x9c61e689af07e6 0x184406280d71469)))) (q (q (q (w 0x9c43e883dd141a 0xfcc456804d03c6 0x14ec3cb89af0f32 0xa414d8005079a) (w 0x213c33f40c58612 0xbc167824681af 0x394081857901fe 0xd7c1ec82f9079a)) (q (w 0xbe42f78103809a 0xd0e233827186be 0x40e4e18103107d 0xfcc014829b0686) (w 0xd0e1848799079a 0x1a0c333896d01ad 0x101e233866d04c2 0xa6c20380f10cf1))) (q (q (w 0xfcc233835f05f2 0x48c32640f1879a 0x21b4030807701fe 0xc141eb87090f62) (w 0x101e1e683f3063a 0x1e1c3d381a31241 0x98405681a388ce 0x240a056c0e3080e)) (q (w 0x228c1a2840783be 0x1c0c4d0831f0562 0x29c1af82f90536 0x135e18483cd07e6) (w 0x246c0de85430eed 0x16bc28a85610ace 0x157453a837506fa 0x106c05684d704c2))))) (q (q (q (q (w 0xfcc026834301e2 0x141e6879901c6 0xbe406283090536 0x2b6053835f07b2) (w 0x1d6a078c1570489 0x1aa4427812108ee 0x40c11d82708687 0x1e641e683f305f2)) (q (w 0x8ac2b582ec8207 0x1ef42ae88250ec2 0x1c0413082c30eb6 0x8ee07186a50eca) (w 0x1dc43b683750685 0x1932138ca750e06 0x1304436813100ee 0xc141eb87090f62))) (q (q (w 0xd0e1e683f3063a 0x8dc41f83e70571 0x1f8401788330a6a 0x9c418f87b50bca) (w 0x8ec209804d05f2 0x40c3cc83cd07e6 0xd7c056829b018a 0x9840148309014e)) (q (w 0xff41ec80050686 0x29c081823b07ae 0x31405680290f32 0x15c2017c29b0612) (w 0x1ef417982eb104a 0x145409082b303ea 0xdd41be84770ace 0x9842ae8a750d52)))) (q (q (q (w 0x104c017850709ae 0xbe406281030476 0xfcc02680e306be 0x2b40148799079a) (w 0x211c14d8309014e 0x2a32004c0090052 0x1324261854b04f2 0x12a43b440298dda)) (q (w 0x69c2db816f005f 0x29e26384c5034a 0x30407c81250cf5 0xc843b440ad81ca) (w 0x29e05380e707ee 0x1df41aa80ad0e09 0x11543ae80a70052 0x132435783cd0ac2))) (q (q (w 0x285400286d3098a 0xba014c0090dda 0xbe26384c502d2 0xa600480290f01) (w 0x2401480d50cf5 0x230c0128232814f 0x129c254832101f6 0xacc12d876901c6)) (q (w 0x69426487810ac6 0xbc39084c7098a 0x2b622a8780805f 0x8e4053802f07bd) (w 0x131c2648539000a 0xbe00483cd0052 0xcfa053c5610f01 0x9409284730c32)))))) (q (q (q (q (q (w 0x31639080fb01f2 0x131406283f10bcd 0x263c06883df1352 0xf3401782610e0a) (w 0xa400286d3098e 0x2b400484c30992 0x131426480a70012 0x3ac39740058012)) (q (w 0x32c340400981da 0x1e6419b83f28053 0x70c479402f879a 0xd7c30a40a783c6) (w 0x316210885c815b 0x79c36480b304b5 0x12f451381970332 0x5cc0af86fb02f6))) (q (q (w 0x69619483328207 0x1e2c54681030fcd 0xa444f41038d72 0x8ce23186e2834f) (w 0x1a0211dc5010a4d 0x69c3404271885e 0xa6e27788a8834f 0xc2626e84bb0929)) (q (w 0x6740f287e713fd 0x15fc52e43378332 0x57c3df8336867f 0x936268824c866f) (w 0xd0e09381310c85 0x19aa1ecc79b090d 0x494340441b9326 0x130619084ac88e7)))) (q (q (q (w 0x131e18f845b07e5 0x125a264ca010d21 0x882187c4df061e 0x208c4c74221856e) (w 0x232419a44d78516 0xce41c383288b03 0xf2c1a24387866a 0x58418b84988b3b)) (q (w 0x16be02284aa8b5b 0x16de07580ed0c55 0x174621584190b31 0x13622ebc8710d01) (w 0x4bc43d45db950e 0xf061e0848a8bcf 0x3e2245c3bf0a55 0x5340cb45e98242))) (q (q (w 0xc7c52145ef8296 0x264c34046058642 0x18562eb87628c1f 0x186622c85411145) (w 0x90c122828702ad 0x15b422a87628c37 0xf7233ec70b0f1a 0x1daa347c3df015a)) (q (w 0x2b421a84f50c26 0x7ee0fd82d8815b 0xf2a21ac4bd0b59 0x19c42b45ad80ce) (w 0x1a0409287948d5f 0x1e5647487b68ed7 0x1e323cdc023048d 0x9841aa47b188aa))))) (q (q (q (q (w 0x99c0df81a886ab 0x138c16282ec837f 0x2142271c2610456 0xc8444c47b780ee) (w 0x3943ca47e181ce 0x52c18486b48fc7 0xfd4071855c9067 0x211e42987669073)) (q (w 0x204a427c8770dbd 0x4c441d48138262 0xbcc151822290a3 0x210616181391082) (w 0x1ac2429c1630589 0x74404f486d8526 0x21c603b814283a3 0x126243bc56d0c29))) (q (q (w 0x274218bc31702ca 0x19fa444c4af0296 0x66a44dc669096e 0x1d6a0cdc7bf043e) (w 0x213433c89ad0ff2 0x1db426e88bb0546 0x1aa425786d1096e 0x1b7425b87888f7f)) (q (w 0x12dc45d876c9153 0x1b4425b876c9187 0x235e05d883c9193 0x1b5a43bc8770de5) (w 0x1fe43b148d99176 0x292c36748e38ada 0x23ce093868091d3 0x1bca481c06b0921)))) (q (q (q (w 0x239c48345d78bae 0x382473c65f0272 0x9dc3998251020e 0xf5c4eb88e7057e) (w 0x1d8c480835891cf 0x1bcc06883cd0bae 0x239c3d482ee86b3 0x22ec0b18785058a)) (q (w 0x175e12e89350d72 0x175c3d887a90c05 0xb121acc35904ba 0x14b445145d78e4e) (w 0x1c9e43b83588c07 0x19f4393825d11cd 0x15b43b1856b0f0a 0xf14089435986b2))) (q (q (w 0x1e1433ec84d0227 0x19f2393c6b90966 0x130233ec2a30d72 0x1306277886d02da) (w 0x1e123d4c0e710d9 0x1d8c393867d0982 0x1ae441281d710de 0xaa440686810de6)) (q (w 0xa8c3bc872d04f2 0x13063c6876f06b2 0x1bcc13086a30c29 0x1ef230ac6b90552) (w 0x1b6233ec2bd11d6 0x238c1ac84c10c2a 0xd6415486810de6 0x12942b04359879a))))))) (q (q (q (q (q (q (w 0x14c43ec83070826 0x1f04539857907ba 0x1d82183c3cd135e 0xbec3d544a59176) (w 0x12dc44486b48983 0x1425a88c28c2b 0x1c9e45d86f08d47 0x12d40bd83cd0f7d)) (q (w 0x1425a86eb000a 0xba351c6a30552 0x23623d5c0d10dda 0x10442ad867f09c6) (w 0x1c9c1e687f907ba 0xd543b044e38f56 0x1a8c45d87278dae 0xbb2271c6a309c6))) (q (q (w 0x2364131822b0bae 0x175c54686d68baf 0x17ba271c6a309c6 0x1a2435a822b04c2) (w 0x1a8c00284af09c6 0x175e464800489c7 0x1f023d5c0d10dd5 0x39c07287bf90c2)) (q (w 0x11d420f85e90fb3 0x130413082bd0242 0x17a600284b10f56 0xf343df842d07b9) (w 0x39c072896d085b 0x98415e812101f2 0x175c3d584c10bd2 0x130600284b10a0e)))) (q (q (q (w 0x13042ebca8d1191 0x1aa400284b10a0e 0x130600284e30962 0x1dca271c8bb0f11) (w 0x1427185e98962 0x1f22260c4c109c7 0x4f417882c5078a 0x12bc46c84a50456)) (q (w 0x130422a86a3000a 0x130422a86a30e4e 0x39c072842c8e4f 0x10b63e082f901f2) (w 0x98415e812112da 0x130422a880d1192 0x1c9c00284b10a0e 0x1c9c28384b10bae))) (q (q (w 0xb8c24c44c1800a 0x52c00284af101a 0x175c13188c48baf 0x130635184c10d12) (w 0x138a2ebc26105d9 0x23a2260c3590982 0x12c436844e3909a 0x1fe427187278dae)) (q (w 0x12bc1e686c30cd2 0x24044df44e3800a 0x19f23fcc3cd0f93 0x20942718261058a) (w 0xaa440682a30556 0x20cc25886a889c7 0x1a8c00284e30d12 0x1baa260c3590982))))) (q (q (q (q (w 0x34454484e38962 0x1274183875a8cfb 0x39453985310ac2 0x1e641f9893f01ce) (w 0xc1e4d78005079a 0x1a8e3b084b10eb5 0xc1e002830708aa 0xc1c271c4e30de1)) (q (w 0x15ac1ac80050cfa 0x1db2183c4c10ada 0x19f600284b7096a 0xc1c33e8a8d0e4d) (w 0x13042b58359000a 0x15142f489428cfb 0xd662608359000a 0xd6418382a90cf9))) (q (q (w 0xd660eb886c860f 0x1306340886f0ec5 0x1fe22f4c4b50e05 0x19f618386df01a2) (w 0x1c9e38484b10e05 0xc1c38580050cfa 0x17a43f886c48cfb 0x1c2c00284af09ba)) (q (w 0x14393867d060e 0x1c8a33ec3070e16 0x1c9c183867d109e 0x1fc6183870b000a) (w 0xc1c38585e90009 0x268c41a87f28bd3 0x1b143f8815f14b6 0x1c8c22a83070bd2)))) (q (q (q (w 0x151433e85071286 0xc1c38580050e4e 0x17a6230800e860f 0x7be0f781e50a45) (w 0x229a291c60f0f19 0x183e2b28561056a 0x233233ec72b0aad 0xe7c35647f18966)) (q (w 0x1fe611c82428fe7 0x1ab2419c46112f9 0x19407e484f86ba 0x21be42789ea90c3) (w 0x21de22d84590d1d 0x1ea444c1fd1479 0x544120407b89e2 0x1e4e3c983068483))) (q (q (w 0x128a187c4b9061d 0x15a408944a3896e 0x229e25888cc8227 0x196a079c2fb01e5) (w 0x98415e465b84c6 0x230e17d8a74857b 0x68a150c9330541 0x97c08141a38596)) (q (w 0x936261824c8207 0x1ea17dc2fb0c09 0xddc04c407b898a 0x181649f88148133) (w 0xa8240ac29714c1 0x49433442a184be 0x23360a687e6918b 0x23661d985010a51)))))) (q (q (q (q (q (w 0x8ca20dc41b0dd1 0x39c3ca423388c2 0x1fe43b5872d079a 0x1dae37983070f26) (w 0x1eca3c9c4110ab1 0x148c18347f98972 0x1f9c45d45238ec6 0x137425c852103d2)) (q (w 0x1dac35c83c50226 0x15e2291c5230ad2 0x70c2894579925a 0xf34072857891c7) (w 0x3e425984ef0fc2 0x40c36c84730ede 0x1dac183872d0a8a 0xa429187850f1a))) (q (q (w 0x3f403083328207 0x15e61e488708a47 0xf723b5c7e704a1 0x1d6a3c9c3cd0f26) (w 0x239e3678871896a 0x264c33484b50cf1 0x12d436b48e991ce 0x24fc01748eb8962)) (q (w 0x12dc3b0402f88aa 0x12d43b949018d9e 0x1a224bec6dd1253 0x118424246158c2a) (w 0x25f400249938876 0x12d433449ad8206 0x26b447480049373 0x472474c103060e)))) (q (q (q (w 0xe54159812104ea 0xe6416a82db036e 0x7d40e481e90a0a 0x12bc1e281130a42) (w 0x9e42b484dd0c2a 0xc1c47485691176 0x23221cac103000a 0x141ca839991d6)) (q (w 0x10c3f143958206 0x1e4c07f80f904f2 0x26bc1e680d10266 0x1d9c26e8615860e) (w 0x19ac406842c8fc7 0x1f8e3f186f6885b 0x39c07282790f29 0xf3406883610f26))) (q (q (w 0x53c53e48e9935e 0xf7c13c8305048e 0x13741ca83cd0f26 0x26b624e83f28f27) (w 0x137430a875d11d1 0xc1c20d87e28c2b 0x3b431b441b8c2a 0x1e4e06887928c2b)) (q (w 0x192c33581290859 0x106c3c98113045a 0xc22116c395060e 0x8b6116839502be) (w 0x2b60568459107d 0x1da41b081330fb1 0xf341ee835f05f2 0x7143fa42f98f82))))) (q (q (q (q (w 0xbe425887910eea 0xd7c11680050826 0xc1c3e083cd07ba 0x8b400286a30206) (w 0x1eaa0e2c80d0206 0x21dc41f42f98962 0x1e543c48125059e 0x39c0728a730f7e)) (q (w 0x26bc233854506c2 0x1f041e683dd06be 0x7141168775060e 0x40c002822d09c6) (w 0xb3c14380ac8613 0x1efc3ca8773024a 0xd8407380e514e6 0xd7c4d784670a8a))) (q (q (w 0xc1c3e083cd07ba 0x40c00284b10ed2 0x8b427181c50612 0x19fa056c103000a) (w 0x138c05680d505f2 0x2b61168103000a 0x12620e2c4b10cfd 0xf3441e822d82be)) (q (w 0x140568395095e 0xe5405684470206 0x40e05582d8815b 0x3e2167c0e501f1) (w 0x100c1f942f981ce 0xc1e2fa85f91426 0x100c184c0e707e9 0xe7c1b0c5f9060e)))) (q (q (q (w 0x106e1dc8482872b 0x10b621e844513e5 0x1a9409188410ca9 0xb6c0c08246888f) (w 0xd661ac88248d47 0x3ca3c9c69b08ed 0x49c334479586fa 0x1efe0fb89588f57)) (q (w 0xb623ecc5690ecd 0x1f8e05582d71112 0x228241ec153138d 0x2314362483f87f6) (w 0x118c043811e9083 0x10ec22189fc90ef 0x47c1c480a09113 0x11c0794389810e))) (q (q (w 0x10f422286e281e7 0x79e0f381b69143 0x231621e844513d1 0x104433b86450d09) (w 0x256610280aa91d3 0x17124e3c4410ce5 0xb6a13ec27d051a 0x28f24acc2d712b2)) (q (w 0x1f8e3f18959033e 0x11543f1839f060d 0x278611b824293af 0xfec18983c70671) (w 0x27fe220886893ef 0xa1c12381b905b5 0x5400c83009417 0xc6e18d831906ae)))))))) (q (q (q (q (q (q (q (w 0x28cc49f83950fc5 0x11d423b84550266 0x1e521cac13308aa 0x3f41fc86b700ca) (w 0x1f8e07388608f2b 0x1adc1be83d31249 0x11541fc881307ea 0x824146810290c3)) (q (w 0xad44ab410392b2 0x284e16d82d7141b 0xfd41fb845301e5 0x28561e983f481e7) (w 0x171c31d4a1988b2 0x289e21e83e48c77 0xfca51ac3b30a4d 0x205c3de4a478a66))) (q (q (w 0xb14064812704c2 0x1b0415588250d0a 0x205c16185d6902f 0x3243d445d78456) (w 0x198a3d4c0c901f2 0x32442882c312ce 0x75c09387a89497 0x1b0413c88250d0a)) (q (w 0x47a52cc7350f02 0x2141c48117081a 0x103642982ec8713 0x214e37b82a91175) (w 0x6400780df07d5 0x28d252dc4e70636 0x10f42228a410a02 0x137416f8825137e)))) (q (q (q (w 0x28d628384a50d4a 0xb1417981210f51 0x1ba4367875d0e32 0xa8c42682ab04f2) (w 0x19dc352882503ae 0x8ea51aca351176 0x8ee1518825109a 0x129628382a90949)) (q (w 0x81c29383bb0ca9 0x1114520484d83ea 0x29864df8a5f887a 0x1202539c441137d) (w 0x37a53ac3fb0762 0x118c2444a838166 0xedc11d4a87876e 0x1a1452c8a4a9513))) (q (q (w 0x8740184a4b8e1e 0x49c33c41ab8356 0x2a4621384789517 0x117e47785f908bd) (w 0x162254bc0c70795 0x2a661a2892500ce 0x32407f82cf05f2 0x115423b8a3311de)) (q (w 0x8bc043803085f3 0x2a6e0938666845f 0x263254bca9710a1 0x1a6c4928599051a) (w 0x250423b8a3311de 0xb3c1424a9d88aa 0x39c3ca42858f8a 0x298e18a8a628f2b))))) (q (q (q (q (w 0x11544df84111089 0x1bda54fc6690dba 0x214c3874a4b9496 0x2312429ca4b047a) (w 0x191a11dc23b024e 0x199c1ab812b045e 0x8ec00b800d0026 0x484222843d0556)) (q (w 0xc2117c4dd1176 0x20d211dc09f03aa 0x11d4238839d045e 0x214c22a89bf0822) (w 0x7dc3d4422f953e 0x1a14096828905b6 0x191436e87810e6a 0x1f9a429c9bf0822))) (q (q (w 0x149a525c5010d82 0x292c16d81f5101e 0x104426e86f711fe 0x214c13c8445087a) (w 0x4b4342480f937e 0x292c40788ba9497 0xeec10e823a901f 0x231432187e7011a)) (q (w 0x4b409a866b0cce 0x1114208885d0242 0x26fc429880f1176 0x129451a4135845e) (w 0x8740db422f826a 0x1c643df87a8843b 0x49433b82790eba 0x19dc38086cf0dd2)))) (q (q (q (w 0x19541dd81aa894b 0x23416d81210252 0x12943f38501109a 0x26fc2228a5f0cee) (w 0x1b3c35284dd04f2 0x4d43b3822f0e02 0x224018408d9176 0x4ac1ce86490446)) (q (w 0x21ac23a84710242 0x19a415182ab104a 0x104434486c5085a 0x49c33f4031888a) (w 0x4ae54584ef0253 0x25642868a1b0bf1 0x10442ab413585b6 0x78c28941ab88ea))) (q (q (w 0x17e2111c6ad0b32 0x40e519810311de 0xc1c14f85b91161 0x1e22117c04d13ae) (w 0x75c3d4429f811a 0x296437b43bb904a 0x19aa216c70f0552 0x10b436e44a59346)) (q (w 0x203e09384a4885b 0xf54255816d0afd 0xfdc3b9801d0a66 0xe6c18e83270606) (w 0x1554267851309da 0x4740fa80e3016e 0x1b04162891f023e 0x198c04381390e6a)))))) (q (q (q (q (q (w 0x2dc2748554816f 0xe941d5844d14ba 0x11e423a88ff073a 0x155c208843d088a) (w 0x1e2439a87811152 0x10b4415870f0dba 0x139c2a940b7811a 0x21409c823b0737)) (q (w 0xe7432480858432 0x209422a84771016 0x49c36280310d12 0x19fa018c6d70cd2) (w 0x9e449f86b50776 0xae210cc4551376 0x9be4d088a304de 0x11544dd893f0f51))) (q (q (w 0x228c33c43bb83ae 0x15141dd82150a82 0x26ec13c893f015a 0x11dc34d8a3308ea) (w 0x101c45143bb88aa 0x101e1a289a10562 0x209433388ef0d52 0x1a6c10c84b70776)) (q (w 0x26ec49f84771466 0x214325421988aa 0x11dc4058411073a 0x1bc4346882508ea) (w 0xaa401884550432 0x14c40778242810b 0x115409585610d6e 0x2dc042880f04f2)))) (q (q (q (w 0x14bc41c4085811a 0x99438182199146 0x1c0a132c4b7047a 0x20140eb85e504de) (w 0x129436f88ef0fce 0x1be422a847704ca 0x9921ddc7050d22 0xc4042870908aa)) (q (w 0xeec407808d016e 0x23401880850e12 0x11540d54031816e 0x1a6c17c867e810b) (w 0xc404241ab88ee 0x17941374265816e 0x268450d81df100a 0x11c4545812b0562))) (q (q (w 0x24fc4dd85570822 0x4a43d584b708aa 0x99401880b7011a 0x2de096867e8063) (w 0x2ac34d860d075d 0x81c16b84771466 0x4a622a82db03fe 0x28cc477869b0bf1)) (q (w 0xb5c0ff80ab08ee 0x4a2095c45505b6 0x2dc36b877504f2 0x4a6018808d053e) (w 0x81415882b51475 0x13bc16b87e103fa 0x1b0c1ca82db11d6 0x1fec22a86d30d8e))))) (q (q (q (q (w 0x23bc10280a484cb 0x75c16d894108ee 0x115413287e70cd2 0x1b1c34486d30dba) (w 0x9e4018808d0ff6 0x29601881330252 0x1dd4394845f0cfd 0x11dc34d8a331282)) (q (w 0x2343c486d708aa 0x23401880b70062 0x113c1d28222816f 0x104423a847908a6) (w 0x144c0f182ba8253 0xa34094855b099e 0x1cd413384a30a8a 0x1a1410482d90ff6))) (q (q (w 0x29401886dd1496 0x4a604688a9016e 0x216042812d0cd1 0xf4c1fa822f07e5) (w 0x23440818215114e 0x28cc23b8411073e 0x15143fd87bf08ea 0x25044dd8209015a)) (q (w 0x4cc22a84b7127e 0x29405b8129010a 0x82444940318062 0x2960188766810b) (w 0x90a05bc945114d 0x5f4254853512d2 0x1d6c27780b700fa 0x29433b82a90dd2)))) (q (q (q (w 0x234480876104f2 0x162203ec0310d9e 0x60c06180d302da 0xd1435681510526) (w 0x229c50d851506ba 0xed411d40c389de 0x82c32a80890272 0xdcc3ad80c303ea)) (q (w 0x1ba403e844514be 0x151415488250cee 0x1b3c352875d0e32 0x23401887611202) (w 0x214380407d814a 0x1b3c046876100fa 0x1f601886770062 0xb0c4b240858aae))) (q (q (w 0x30c0fa820b0caa 0x21452f83730eb6 0x1b3c3ae87190a8a 0x23401887611202) (w 0x3e2042c0a500fa 0x111c0c182c5132e 0x9740a781630176 0x1a942a28741126e)) (q (w 0x1032044c7010dd2 0x2240fa874104ba 0x1a942a280850dd2 0x1f404689010d9e) (w 0xc433b80310e02 0x1c0008794810b 0x229c13e855f050a 0xb643df82db0a26))))))) (q (q (q (q (q (q (w 0x1d7438c84cf024a 0x1f448085550412 0x2343b08085014a 0xc433b80310d9e) (w 0xb6c3838a66800f 0x7c0874031825a 0x2a4200fc0c701fe 0x1abc49c407d874a)) (q (w 0x22634c8436810b 0xd144308a971249 0x23bc51984770d36 0x250c046c455024e) (w 0x34e03483ca814b 0x24ea052c7750149 0xf2c07c80fd00ca 0x43e03488e08207))) (q (q (w 0x1a442b41038206 0x2f403285888253 0x43c1e580f901fa 0x1e04093807d068a) (w 0x5b62a289430e6a 0x1dd20bec93f0f01 0x11543c942058946 0xa340ff82da8447)) (q (w 0x26840ef826e845f 0x1784368823b8562 0x1b1c3c988ef0baa 0x1b5c43586dd0da6) (w 0x119c00386c50ad6 0x1c362856b0732 0x21ac519866908ce 0x1c14046866c84cb)))) (q (q (q (w 0x141c2b5893d1286 0x99423380070a8a 0x15840f184fc811b 0xfd402688c284df) (w 0x105c0b6428587e6 0x40c1a2428d88ea 0x105c1cf828d127e 0x274c23a8477014a)) (q (w 0x113c0b640a58a8a 0x296052845508a6 0xf2c0b88069030d 0xc1c19285b90bee) (w 0x13433f88a30a1a 0x286c1f983f503c6 0x8541e985410f86 0x11dc342893f0f26))) (q (q (w 0x2b42a289d308ea 0x1c132808d014a 0x1154342410388ce 0x234052810302db) (w 0x2361328467000e 0x11544a1807d02d9 0x1c2a2808d1466 0x15ac381408d88ce)) (q (w 0x23425a88c9014b 0x236233800704ca 0x13bc3c88a1b080d 0x40e22a88a30a5e) (w 0x13bc08183a511f9 0x1c2b5867e82e3 0xb844ca426588ce 0x5c435b81690566))))) (q (q (q (q (w 0x274c27782b11342 0x9943428a8b02fa 0x2342338007024e 0xe940818a8a82e3) (w 0x1a140b8841108e2 0x49c13289d302fa 0x234093816d011a 0x226a081c08d106a)) (q (w 0x119c003856b024e 0x12d4052870882e3 0x40c0b886c5096e 0x2362338007011a) (w 0x296227841708e9 0x40e18e83f10a45 0x1c18987f90aed 0x23604682cb08ce))) (q (q (w 0x13740b8c31314d1 0xa362578a7884cb 0x11dc23a84171009 0xb862b589e2853f) (w 0x15ac170839d012d 0x55a04bc4dd0976 0x50c412402b8056 0x14441b180888287)) (q (w 0x33405f8588860f 0xdd420b893a8777 0x11dc23a8a3307f2 0x29741d38a90880f) (w 0x15f42c7806d080e 0x1b601080bd0afe 0x175a183c30708f1 0x2342a2870f1286)))) (q (q (q (w 0x12f41898332874f 0xcde25e8336880f 0xfbc253440d80ee 0x3342c644178a66) (w 0xfd407c80fd07aa 0x10b61fc832113a6 0x3e41e980cd1275 0x28cc23a89d307ea)) (q (w 0x15f43058084886f 0x8dc15c85df0bc2 0x127c07380e50a72 0x286c1fa83f303c6) (w 0x8541e984050f86 0x28cc1d3879305f2 0x274c0be847708ea 0x1e22042c545015a))) (q (q (w 0x274c0be80850356 0x177c50d85d2810b 0xbaa0d5c23b09de 0x8ee1148139102e) (w 0x1c3c161866304c2 0x2141cf83ab0356 0x274c0be84771466 0x25c0464085811a)) (q (w 0x6ac10c86f08357 0x21437b86df04c2 0x25c3814085811a 0xbaa04bc085011a) (w 0x1dc16181390286 0x1db440586570452 0x98423b839d012e 0x23404287030d52)))))) (q (q (q (q (q (w 0xe840238436810b 0x11dc21680fd07f2 0x249403382fa812f 0xc7c06480a501fe) (w 0x1c403a863c8287 0x1e8c49782148357 0x101a1d0c53307a6 0xf5406c442d80ee)) (q (w 0xfe4010804700da 0x274c07e80f907ea 0x12fc26e8a788043 0x50c33f806d811a) (w 0x5ec0be809701ca 0x274c23b8a33011a 0x17943dc40978a8a 0x14340fe88010486))) (q (q (w 0x1f7c14480c9053e 0x228c342414388ee 0x25c0a18215080a 0x15141d0879107e6) (w 0x11dc51989d3015a 0xc204bc17d08ea 0x29454e85f91236 0x19ac1118a3313a6)) (q (w 0x15dc16680b68063 0xc428381351342 0x5f404b86f70446 0x11dc4e982cb08ce) (w 0x21423a84111466 0x286c15b84fc8063 0xbe431c82150f86 0x1dcc111839506c2)))) (q (q (q (w 0x28cc01887690dd6 0x2144e9847708ea 0x1c92018c0ad0a8a 0xfc41e580230c9e) (w 0x324042c0f901fe 0x29741a280890b6a 0x1f404bc44f08a6 0x113c2298479060e)) (q (w 0x2162dd8084814b 0x21406680bf0ea1 0x113c40280a4810b 0x1e22052c417010a) (w 0x1f434240b7874e 0x2b42a28479012e 0x4d622a87350f02 0x4d41d5823b0cc5))) (q (q (w 0x1c3c13082c3016e 0x1154046817b0dee 0x8c2e640b78062 0x9ac11c80e70126) (w 0x3e407f8a0b03b6 0x32440082470486 0x12aa049c7df0512 0x14cc1f7841713ea)) (q (w 0x174c1a28633010a 0x4d62138684810b 0x50e018845508f2 0x2140a180930d09) (w 0x2340bd87810e6a 0xc4227845308aa 0x28f416d4085816e 0x24e1d2850d0bf2))))) (q (q (q (q (w 0x151423c8135012d 0x1154056817b0f02 0x1e0405284f30126 0x2340bd80ad0a8a) (w 0xc4227845308aa 0x1cd437b8085016e 0x11543b9803108aa 0x57c4ef40318062)) (q (w 0xa943f3821702e6 0x2a342a284c904be 0x1c22042c08d0062 0xc404680851446) (w 0x2345118030810b 0x24c206864c8127 0x97c04284770756 0x96a042c031011a))) (q (q (w 0x200415987bd119a 0x24e546825f04f2 0x2140be802101c6 0x2340bd80ad0a8a) (w 0x18da010c031047a 0x2884150867101b6 0x12f423240858e1e 0x2960758614812f)) (q (w 0x24a05bc2c70c4d 0x11540428a21014a 0x86018808d0042 0x9840908a9b01ad) (w 0x49c099808d0cda 0x86434240318042 0x234018866d04c2 0x2a2c01081270266)))) (q (q (q (w 0x86010812702da 0x1882018c1ef0f95 0x71433c40858626 0xf4c4d68a1a8127) (w 0x28ac05a80de81af 0x62c17682770aa2 0x96c04b8825036e 0x32407c80e30f7a)) (q (w 0x984189822d024e 0x10d404984e9058a 0x12bc189822d09c6 0x4d6046802100da) (w 0xa320a1c14b012d 0x2340108143026a 0x15ec3908582826b 0x8e407381570b4e))) (q (q (w 0x282c12381db046e 0xb6c16b824301f2 0x3fa0a1c2890192 0x3240a1816d8f36) (w 0x4cc04981438512 0x8b427181350e4e 0x12bc046817b0626 0x2832010c06d0042)) (q (w 0x3fc16b82db0f8a 0x1c6433b806d824a 0x1c8c3ec86cf0eba 0x1612046c021000e) (w 0x255c09ac7c5059e 0x49416b82db056a 0x23403486770317 0x1c8c367875d0e32))))))))) (q (q (q (q (q (q (q (q (w 0x23601080070fb2 0x23413c84dd0ab1 0x1ff40a78084811b 0x84367808d010b) (w 0x62c09a827c811b 0x23a4092810f0f7e 0x1c8c3ec8085011a 0x1d6c00386cf11ce)) (q (w 0x21601087190eba 0x29ca046c13d0d89 0x9f2042c0850ad2 0x27fc36741358f8a) (w 0x14d41f341b78042 0x181c2668188838b 0x26435685d30382 0x286c453851506ba))) (q (q (w 0x11f412241ef89de 0xae42b185310a5a 0x21b414085bd0bbe 0x19dc10ac0c90996) (w 0x85e010875d0e32 0x4e410b8a490dd1 0x80410581f90caa 0x1cdc27781ef03ea)) (q (w 0x1d7438c85450e02 0xb2c2bb41ef8042 0x843b0800703de 0x1e0db808511d6) (w 0x15619c8055065d 0x1d6a003c9ff000d 0x84003808593fe 0x1ef406d876a800f)))) (q (q (q (w 0x288431387e50d2a 0x24c20dbc6a504be 0x6de35281b70592 0x7be073832107f1) (w 0x18da100c3d511c9 0x241439440b7816e 0x50e0928142842f 0x8ac17089ef14c1)) (q (w 0x1c0425d84dd0e46 0x8ee0108766845b 0x38c1f881af1365 0x9de25e8492835f) (w 0x40c03b80950ca9 0x229c288839d080e 0x226418e8277099e 0x86418984bd035e))) (q (q (w 0x1c04130823b09de 0x256010822d0ec2 0x5ec0d7c1430ced 0x1ba204ac0950042) (w 0x2560108095036e 0x29f40af81af0dd1 0x12c43b0822d0626 0x27fc0bd8021012a)) (q (w 0x50c33c4007800e 0x840038084812b 0x1b407380fc800f 0x160c2e44021824a) (w 0x12e401b406d8422 0x2163eb83dc806f 0x6be23084390905 0x291a0dbc4630835))))) (q (q (q (q (w 0x2482116c98b06ee 0x10ec434423b8ade 0x2b43aa42778e8a 0x19f213bc27704fb) (w 0x19441e28743041a 0x10ec05680070dfa 0xa8643d8752851b 0xa341e286ff0ca6)) (q (w 0x120409d812104ee 0x155c242813d04f2 0x1c37f42778876 0x9843de42c98dfa) (w 0x9dc1fd8738859b 0x48c204865084ef 0x1ac36542f98242 0x1024146865106aa))) (q (q (w 0x32407f869d090e 0x19cc372843b05f2 0x50a183c277000e 0x4f437e82890d46) (w 0x32417c80ff060e 0x9dc00386e50ce6 0x45420743078876 0x45612f82c70f7a)) (q (w 0x1f9c156806b0d96 0x194421d85570d3a 0x1b2a19cc0070276 0xce408a87490042) (w 0x1c4439f82ad04f2 0x155c003869d0fce 0x102414640218876 0x19cc17c8021090e)))) (q (q (q (w 0xc1c4f382c9000e 0x1022010c2770876 0x2b437341158276 0x2b431242778dca) (w 0x9e41ac428d800e 0x3fc0328557055b 0x1b9c06487150d42 0x118420442f98706)) (q (w 0x15b417c81230ca6 0x118401042f98876 0x1b343a782f88043 0x19d42b686a1057a) (w 0x2b43a242f9827a 0xbe419cc3fb060f 0x842b6813d1326 0x862b682f9015a))) (q (q (w 0xbe637280070de5 0x15b445d84dd1511 0x30c0fc821486b3 0x30e06484b50526) (w 0xd643a188bd060e 0x271c44483730e92 0x1b2c39f87110a8a 0xb2c17c856d057a)) (q (w 0x30c19c42158e7a 0xdcc0a38749117a 0x1d0c273867313fa 0x1cf410a89bf0aa6) (w 0x84165854505f2 0xaf4365873f0e22 0xb1417740c38ada 0x24d412e82a902c6)))))) (q (q (q (q (q (w 0x296c1fd8146842b 0x85406184410aa6 0x1ae2061c56d0042 0x30a0a3c69d000e) (w 0x18fa061c147027a 0x7ac12d80b3116e 0xb1417688bb046a 0xf4154856d02c6)) (q (w 0x9743598933126a 0x19d20a3c5451402 0x30c39c41eb8192 0x118c2208a74842b) (w 0xe6c4ad42ed8ada 0x15b410a844105da 0x2092061c0c30042 0x85613082dd0f7a))) (q (q (w 0xd52176c1b50ac5 0xbe606180ad0d42 0x2ec06889330dcd 0xbe40a34307815a) (w 0x15520a3c0c3015a 0xab42aa42df85be 0x1b9c38a86a10cea 0x256a156c56d0d9a)) (q (w 0x13a427382c510ee 0x38c3a78021055a 0x1a8409f80f90086 0x51c07f806b0ca6) (w 0x2b417c86cd060e 0x14dc22542ad8186 0xb7c17882790486 0x194c35982c30242)))) (q (q (q (w 0x1a842b686750246 0x2b40a386e7060e 0x21da0a3c2ad0186 0x48c32986b304ae) (w 0xb1415681210cea 0x139c4ad86a109d2 0x30c0568021028e 0x256c05689fc8043)) (q (w 0x51e0ff897e8187 0x90212bc2a313f1 0x41c1574241852a 0x10541a24107940e) (w 0xb7e00286fe855b 0xbe62e3863109b5 0x8ea03dc07b0a21 0x1fac24b423b827a))) (q (q (w 0x91c121814f0a62 0x1c39d43078516 0x1c13b4339815a 0x8ac2f742778dce) (w 0xd661b18a5286ab 0x153a1b0c7ad08b9 0xf441ee43838822 0xe6e25c8464872b)) (q (w 0x10fc45543a18296 0x27741a88898874f 0x209c1ee43ab89de 0x13ac0a5836a87df) (w 0x6b60a581ad092a 0xdae397828d0c7d 0xfd60098017001a 0x10162548983094d))))) (q (q (q (q (w 0x190412d88370d81 0x4c006801704be 0x32c1f74407829a 0x6b625781ac8813) (w 0xb9a206c4390909 0xb9e2a584cf0296 0x103e1fa86bd04f2 0x1af4207853b0d81)) (q (w 0x52c47a440f87ea 0x8242038688882f 0x28a409282db01c6 0x95405d801b0522) (w 0x14312840f0296 0x141c1fa81ad0d7a 0x4c00b800d0e5e 0x52c20b86908297))) (q (q (w 0x6b40028625081e 0x5c006872f07ea 0x227a0a5c5070026 0x18fa203c42f104e) (w 0x4c00b800d0296 0xf4c22c83088297 0x32405f84330b0a 0xc2630980cd01a2)) (q (w 0xb9a0d6c5070359 0x189435e86c10a76 0x1cbc14681ad000a 0x6b60098017001a) (w 0x1a5c0d682970ccd 0x1cbc14686bd0296 0x52e0098017001a 0x18fa022c04501f5)))) (q (q (q (w 0x5c00680130296 0x30406785848297 0x17f42f98404835b 0x18941fd89d885cf) (w 0x256c39784b7000a 0x52c1a98349069a 0x105e1e38646881f 0x1b8a207c23d081d)) (q (w 0x28aa20dc62b051a 0x1894207828d0892 0x1cbc25b895b000a 0x52c1a4834d06a6) (w 0x1d7a207c23d01be 0x141c397828d097a 0xd341a9895b0602 0x188c146c14b0692))) (q (q (w 0x25e41f5440f881e 0xcc2213c4110852 0x105e030806b082e 0x96c23d88cf02f1) (w 0x191c12e82c303e2 0x484092812311f6 0x105c07d80ff01c6 0xfa405d89790892)) (q (w 0xd34181830106a6 0x1431286230692 0xd4c1fd8448882f 0x105c2a2814b0692) (w 0x1514146840f0d2e 0xd344ad80050c4a 0x105e0a583530692 0x3e41cf844f0b39))))))) (q (q (q (q (q (q (w 0x43c23c847500fa 0x290405d8979024e 0x187c20b88691456 0x188c207869705ee) (w 0x256c0028625051a 0x52c1a4834d06a6 0xd241a683530dc6 0xfec52042f78296)) (q (w 0x1431283e5084e 0xc0417b84110e5e 0xd241a6835312b6 0x106c20786970296) (w 0xd241a6835312b6 0x12dc37142f78296 0xd4c146862305ee 0xa360a58349069a))) (q (q (w 0xbde14b80c910bd 0x103e12f81750329 0x105e19787d30ebd 0x106e37784f51159) (w 0x11e2213c2910a9d 0xa5c1234433884a 0x53c34284358192 0x111e1048854886f)) (q (w 0xb6a1e0c43f0781 0x18da225c1c3037a 0x29222fc7bb02ea 0x10dc3c7447b82ca) (w 0x10de37b8759000e 0x11ee3a4878d08f6 0xfec03583890cc5 0x92c3bd831307d2)))) (q (q (q (w 0x6140fa8061120e 0x96c4be81690306 0x9740a786c10586 0x198a23ec6dd086e) (w 0x3fc24ac06b0272 0x12540c2449f8242 0x249c16e825b02d2 0x11f44be849f0176)) (q (w 0x10dc12e814f0dba 0x96c3bd845e85bb 0x56c0ae82c50f7a 0x11ec21b825d05ba) (w 0xb763c687490d82 0x10de14c84d30a9d 0xe0e51582790705 0x2da22fc5c70d4d))) (q (q (w 0x2de12f86c101b6 0x172c0738a930421 0x76c2e285bd0b0a 0x23e223dc2db05ae) (w 0x1e741fb837b0802 0xb6223ec13301de 0x77c15d4495910a 0x1e040c1849504d6)) (q (w 0x221416b4495829e 0x18a42c1827f04d6 0x1c3c7878109b2 0xb7438787590e92) (w 0x40c1fb426b8f1a 0xf2425c80e50402 0xa2c16985bf0626 0xd8c495854d0b82))))) (q (q (q (q (w 0x7dc331878904d6 0x1e0424a82070412 0x1c3c3ac80070f1e 0x24a429b853105ba) (w 0x1d9a081c7490f1a 0x1e2409980610d3e 0x7fc403844b0312 0x1e3c0a789290206)) (q (w 0x1c3c3ac8749000e 0x40e298878d05ba 0xaea0fbc53708f9 0x112c16d82d703b6) (w 0x91c537836303ee 0x57c37b828b046e 0x53c3c081030dba 0x1d643a480070f1e))) (q (q (w 0x40e3c682dd0e1e 0x14c4081888b0a95 0x1d643a480070f1e 0x40e3c682dd0e1e) (w 0x1c3c003888b0f1d 0x1d243c6875905ba 0x7de16e870f110e 0x164c03f87c512a5)) (q (w 0x2f4058407f8afe 0x1f8c03f80e507aa 0x24ac53f826d06c6 0x8240ff810f0576) (w 0x1cd43c086dd040e 0xa4409282d703b6 0x27ea03fc0070f1e 0x2dc0528637020e)))) (q (q (q (w 0x97c0ad815d0c4e 0xa4416b82b300fe 0x1bdc0fb8685024a 0xb74387810313da) (w 0x1d64003878f029e 0x279203fc78d0e92 0x8ac0cb40b18522 0x6e412340b784c6)) (q (w 0x139424541038376 0x56e18c89ce820f 0x7de1e183b911a9 0x7fe349892f05cd) (w 0x165a135c8450cd5 0xfec37242d38182 0x7dc105864a85bb 0x12141ce84390a2a))) (q (q (w 0x22fc22682dd0912 0x1437286f10e26 0x9dc37a86eb096a 0x22b4226897683ef) (w 0x1437282770dea 0x1b0c25a852109da 0x1fdc20883d885bb 0xf1416e84cf09be)) (q (w 0x1bac361813d03ee 0x7de37982770dea 0x237415987ef05e1 0x14ac29484cf09da) (w 0x1bcc13b86f50a76 0xb761e281f70456 0xb9e13b88dd0de9 0x46c02b838d011d)))))) (q (q (q (q (q (w 0x9d4456844d023a 0xbbc1098229043e 0x121a02bc68d05e6 0x15c13c89f1143a) (w 0xb9c159826105de 0x9dc37a82dd0e26 0x15e09e81f70de6 0x12b418e8313082d)) (q (w 0xe7428a891702de 0x1134389853b0906 0x1bc437a86eb117e 0x1b943e8841107f6) (w 0x116c2fe85b5000a 0x1b8450d86ed117e 0x1c4c37886eb06b6 0x9dc37a853b09c6))) (q (q (w 0x144c2678a78811f 0x23c13c82eb03ea 0x158c159813d0fc2 0x14ec375817b04c2) (w 0x1c4c37882770dea 0x15bc27180050dca 0x124a047c6f300ae 0xcec453411d899e)) (q (w 0x143728313023a 0x22fc22d85d30c0e 0x1bac1ad86ed1436 0x1b8413b86f50a76) (w 0x1c4c271808f0d86 0x119c02b856f0de2 0x82c04840578de6 0x2464088966811f)))) (q (q (q (w 0x47625c83bf1339 0x25a0b7c13101fd 0x1c6c2a6416182c2 0x1ba20bdc53b0822) (w 0x20341f741f790d2 0x1bca105c42f0522 0xb43fa427584ee 0x7fe47881fe805b)) (q (w 0xb761e484bf13a9 0x22b2137c26f0ac9 0x1f441338549014e 0x7ca053c53b0f2e) (w 0x7ce29d81a10c22 0xae2173c43f11a9 0x78c3088599051e 0x178c29d8565115a))) (q (q (w 0x15bc1e042ef8bf2 0x19ac21486f485e3 0x9d437a42f384ea 0xb9e21c82e684eb) (w 0x2cc01980510c49 0x8b61ba822c8633 0x79e13981c903cd 0x9ce40385310481)) (q (w 0xcee39880070e21 0xe3637e82910ce5 0x456208844d0229 0xe860a583a10d69) (w 0x1ad2146c28d0c79 0x276c334414b8296 0xf0609286748773 0xb143bd816311e9))))) (q (q (q (q (w 0xf5621784088787 0x1b9a18dc31b0925 0x1d121ecc6f3000a 0xec1b8427d84fa) (w 0xe0420087da8077 0x15942b181dd0a16 0xd8c2a2890b05aa 0xa2c3e8853b131e)) (q (w 0x10e421f89f285ab 0x81e10380b086e3 0x15fa1f7c0c90921 0x1af21fbc10f0fc6) (w 0x78c456440187ea 0x10fc37144098f2e 0xd540a544178872 0xb3616082cc86ab))) (q (q (w 0x95a23ec3fb141d 0xb041e14257857e 0x68e01081a2857f 0xbe21e1c56b1175) (w 0x131431d42f98986 0xbbe49f82ee8917 0xc1a248c4b10ee1 0x1425780d105c6)) (q (w 0x1246248878685c7 0x24a24ac0ad000a 0x24e24a8005113a 0xee26f803b061d) (w 0xf6c1ee89110059 0x15bc4b68486805b 0xb4208842f08ce 0xf6e1e6844d08b2)))) (q (q (q (w 0xc05487f50f81 0x26ac134810a8153 0x18cc29c80a90b86 0x17542e985f90bf6) (w 0x5f414240a98bfa 0x8c44c489628217 0xf3419e8419129a 0x1c0c25a86c482fb)) (q (w 0x1bec46b84968463 0x133c0c7426982be 0x9a6546826904f2 0x1c32142c9ad1159) (w 0x68e05685070346 0x39c1af80251211 0xf741ef80ff01ca 0xf3406581251452))) (q (q (w 0x35e22c80d68197 0xcf605d86fb0da9 0x35c19e84c70d1d 0x119c3c781a30196) (w 0x1cc43be8093079a 0x143b884b50db6 0x35e54a80cb815a 0x19aa0d1c28f1319)) (q (w 0x2124016842f05c6 0x141c0be853b0082 0x35c25782690126 0x19b400283cd0196) (w 0x104424802d085e 0x14ec049850702fa 0x9a606b83cd0196 0x1da438e82e30151)))))))) (q (q (q (q (q (q (w 0x212429d804102fa 0x9a411889b9079a 0x2124016842f000a 0x35c0be853b0082) (w 0x32c1e680930a0e 0xf6c142810a805b 0x5f40208849005a 0xf3400280d70a76)) (q (w 0x32c04983c50a0e 0x106007828c805b 0x24e2c88a770a71 0x1c2c37e802d0dfd) (w 0x2b4003873c8153 0x35e1bd87828197 0x42e1bc83771159 0x1b2a0bec5dd0689))) (q (q (w 0x12b2118c6db000e 0x1032134c1df03c6 0x10e4434428588c2 0x96410f819685c7) (w 0x1982131c26302be 0xb43c5433d8262 0x15fc52e858086ef 0x39c0308025083e)) (q (w 0x3e407f83dd01ca 0x1cc43be87c1060a 0xf5c1fe84af079a 0xddc3b2878b000a) (w 0xdd4209893a86f3 0x11dc3cc8475009a 0x1cc43be83f31466 0x33c1bb8765079a)))) (q (q (q (w 0x1d4407980fc86eb 0xd12079c3cd0796 0x113c07987b50c12 0x33c060837508a6) (w 0xf34398877d06f2 0x1d9442183770eca 0x115415840c186ee 0xac60a9858881e7)) (q (w 0xdd636d84b50ee1 0xa7a1bbc8a511e9 0x15fc2c4837994ba 0x14420740d981b2) (w 0x3fa1edc2cd0c56 0x10ca069c0f901a6 0x114c2278345100a 0x1154204436586ca))) (q (q (w 0x2c610680b087bb 0xff6279816b0951 0x19aa10ec2270439 0x4b43f6422792de) (w 0x103e225818e881b 0x10662b7813d0d15 0x26d2105c20b0cd5 0x82c13a441f8852)) (q (w 0x1bd40bd88688417 0x1bcc10586e504ee 0x1b9c22a822682f7 0x82e37982770dea) (w 0x1bdc105817b0dd1 0x11c41ae854882f7 0xf24216420b884a 0x9ac22a86f6844f))))) (q (q (q (q (w 0x1992135c6e705e6 0xfec3e7427580ea 0x1bdc25c805684ef 0x9ac374817b0dbe) (w 0x138c1ec42f38dce 0x7da1ecc6f305e6 0x7de1ec86e504d6 0x15e37b84bd00ad)) (q (w 0x9ac37482e703ed 0x22fa0fbc3d90dca 0x1bac24186f7089a 0x5ec36f80210dea) (w 0x1b941fd82f30de2 0x1ba40fb83b107b2 0x15c37442e784d6 0x1b9c0bd86df04d6))) (q (q (w 0x60c01188b280af 0x169c48b81df030e 0x134c48a85cf0b32 0x27743fb866b06b6) (w 0x104429d87131436 0x1b0c09e82e70dee 0x1b9c0fb837300ae 0x1bd417986f109c6)) (q (w 0x1bb413586e90042 0x1b7c37986eb0dc2 0x4f4244405782f6 0x7de460877a82f7) (w 0x2552135c77b00ad 0x110c4ad42e7878a 0xaa402b42f38876 0x10b61af881887b3)))) (q (q (q (w 0x28841bb80db07b5 0x1af412c821f0df6 0xcc210fc00702be 0x9661fd82e3123a) (w 0x28cc14f822d1249 0x1a41e5847711de 0x49c07c80ff00d6 0xc4c12c876508aa)) (q (w 0xdd434187310efa 0x1e3c49380bb0db6 0x18ac3b8805300ba 0x1af43bd87bb0e66) (w 0x16dc46d425984ba 0x1dec399825906ef 0xdda12cc25d0d7a 0x26a1bbc25d134a))) (q (q (w 0xfec1c4409b8272 0x1ac330895d0272 0xb0431585b70db6 0x26c33042c180c2) (w 0x257c030806b0582 0x5dc1ba86db029e 0x253a04dc1e503da 0x26c12941e581b6)) (q (w 0xddc12e817703ca 0x26e3ab878b04b2 0x7b62cc81fd1035 0x94a12cc29b1145) (w 0x3043a3429b8176 0x168c33f42c18eae 0x524060437788aa 0xc21c4c0d1015a)))))) (q (q (q (q (q (w 0x8ac295838b065a 0x1c05687428063 0xf6e14189128717 0xcfa219c327065d) (w 0x26f4131433f817a 0xa5c21487d484c7 0xddc3c4443b90c6 0x1e143b0838b0f0e)) (q (w 0x10b44c343778ea6 0x15243ff83e102a6 0x108429b852f1422 0xe5c08b438b94da) (w 0xd8c4c841178236 0x2954149818f0af6 0x15c06482970996 0xe5c12e89a4872f))) (q (q (w 0x272c18e8789116a 0x843c38729078e 0x1d0c1fd867f003a 0x15a1f0c785005a) (w 0x15a216c3ef0f42 0x1ac216444384ba 0xfec33f83e10cba 0xf863c2802d0e86)) (q (w 0x8e40a983970f11 0x1e1c3948863086a 0x8e41d1442d80ae 0x84216867e8747) (w 0x1740298330885b 0x14402d833080bb 0x9c02dc05d04b6 0xa3415f82e30626)))) (q (q (q (w 0xfec0a5825d12ba 0xf84216802d0e86 0x1f3a013c7530f0a 0x20cc08d43e1816a) (w 0xfec09e83e1022e 0x96c0ba828d08fa 0xb0c016874304c2 0x2cc3e741178ea6)) (q (w 0x1d4c016874307f6 0x1d0a08dc6d7022e 0x2a0a13bc02d04ee 0x46c0d582770cb6) (w 0x1b5c08b87530296 0xb40b08742822f 0x9c36b81170ea6 0x9d2013c3770f0a))) (q (q (w 0x45e130822b097e 0x293a08dc297031d 0x19ca0a5c057101a 0x8f40a587ff086a) (w 0x41e11281068297 0xf1401d84110295 0xc3c188814f047a 0x1ce440a86748077)) (q (w 0x12fc03a81a48297 0xec18883470016 0xee01082c1078a 0xec02b813d118d) (w 0x10fc20c403b801a 0x5ea01dc03b02c3 0x2c1e2856f06de 0xf141fd803707f6))))) (q (q (q (q (w 0x12244cc85e8806f 0x5ee1e2856f027a 0x6963ac802d0e91 0x15c4318239072d) (w 0xb436586730357 0x4f435580570296 0x5ec0d289b1022e 0x7401d80370582)) (q (w 0x9c2b78021001a 0x1a7401686a0803b 0x10d40a981aa806f 0xb438886cb0ce6) (w 0x69401082c10296 0x4f435580570476 0x19ca01dc0370ade 0x24208bc675005a))) (q (q (w 0x4fc41f84110586 0xc0c19882e700f2 0x23fc00c853b0602 0x841ab8015121a) (w 0x2461fd83c50ade 0xe3c18983fb0c01 0xfec1e2856f0912 0x14c028825a8297)) (q (w 0xcbc193807882f7 0xfec1e283130d3e 0x289203cc13f0972 0x12e403c822b0d0e) (w 0x2441fd83c50ade 0xb8c01d80910296 0xee00e80270076 0x1e613084bf06a9)))) (q (q (q (w 0x12e40838167061d 0xfec0ad40918ade 0x1d34016873c820f 0x52e13087ca827f) (w 0xdc07680eb0691 0x1414512415b82c2 0xd1c2b7822b059a 0x4f435580908357)) (q (w 0x56c2b780370356 0x9c00e803b02c2 0xde0e08246803b 0xe2a01dc295031e) (w 0xbc0a4409181a2 0x56e1318a8c805f 0x136203cc4bf00f2 0x21441ae83af10ce))) (w 0x249c05d87f708f2 0x21ac2a682790532 0x49c422845700f2 0x1e629d8057004e)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,66527433515093),(3,139102516093015),(4,10134519928),(7,119860593524869),(8,12080816263),(10,119860593524871),(12,119860593524883),(13,80273342496796),(14,123708011126896),(15,270233571774644229),(16,16980385985),(19,16107708528),(20,8053760021),(21,1315075283132653589),(22,123703179010133),(23,572025878663061589),(24,633898146602654639370551099561),(27,490925348289355796),(28,66800826099900788803485832),(29,572025875709927444),(31,1062977067489263784),(32,8855419053362740609158),(34,21441953300487),(36,69826370871355),(42,1044953874766004359),(43,1474612),(45,7969930296329911074951),(46,972891881876021383),(47,105561505751093),(54,277330607474187983474303238160),(60,477883243171120025505500659741),(61,18777536198221792417160497933645725740),(62,508960089374457885),(63,11073994836),(66,414377898989232148),(68,2515281262251981731506388558430236),(69,2150098844208105591415719610859524),(70,1013402285940146216),(71,508963935249285137),(72,4612190474917672034345),(73,302088200514816231442559287346),(74,459414995110109224),(75,14295572644),(76,572019280922157135),(77,9298118385985264091260),(81,67793163366038864226610669230240669762),(82,10134519934),(83,314474552821482679559315161116),(84,123709286776896),(85,14905541226988472623148),(86,16979255381),(88,563012080190595089),(91,72846340790325854235574436),(92,102814404739219),(96,138546787311701),(97,1139530566720929996),(98,4686035998007800537120),(101,139096341921879),(105,15089828501748629897236),(107,69827377619015),(108,10323037385189039406528903849940698339921562222596),(120,88253540411943916274876420),(121,38387564205356127261220902),(129,29140346839060),(131,123709353992340),(132,3837206520499544596488),(133,69827377635407),(135,22542136090629),(137,139104395993264),(138,1153045209396535389),(139,123709286195228),(141,572025879400980509),(142,140753663271088),(148,29139809861637),(149,21103644608690190752616251699107201053),(154,262463238002875734110222065670),(159,123709286195302),(160,4686036006804967399511),(161,391848905266233373),(162,572025879535558743),(163,562985690569449504),(164,563003285574426644),(165,1085473624411127944),(171,1315075283132653572),(172,1315079681447600132),(173,1044941228570124450),(179,810742502202318980),(182,270245116848013317),(183,53327656263688),(184,16175169749),(188,95668787273862),(189,104465953792135),(190,11695713173775615361090),(197,21103644583925043069439652806235570180),(199,69827377856572),(205,70124818818631641123307656),(209,68723839180817),(210,123709286236281),(211,68727530496082),(212,307041168638452088749129302044),(214,1824004582758588422),(215,8302021240249244057760),(216,138551351550127),(217,68726725271643),(218,554003234286264358),(219,8302025743848468381841),(223,307041168638461097597651427356),(226,468430990323638319),(230,623994324093810174514053849224),(231,9298023809293779116180),(232,62870636653088118829883534),(240,69827377356839),(242,9298118379386046562428),(243,105016045478050),(245,5771796501),(246,18112881600840249774432616872984059948),(247,56631157776391),(248,9445602261634590720145),(249,110016935620937509505695803),(251,5213094309532466498055125240782984),(253,292768063793922065),(255,1416251146015577968656245512340924378250756128),(256,6308945939),(258,1080930438203580457),(259,562985690300915729),(261,563017030140936269),(266,76471679385110996365615254),(267,1080933736537448515),(268,55615273684231603673088087),(270,1085469776657268881),(271,64382421152935905049124951),(272,572024227247915055),(273,572010484829118496),(275,1085484621473587345),(278,468430991934496847),(279,292758717542432797),(280,6198664521646495924264),(281,123710025072760),(285,132506252222633),(288,562979093835259945),(294,309519165997544756919495245870),(299,139101174456467),(300,4685981958661636603974),(306,16980517077),(308,468430990793498671),(309,869298643609600052),(311,110621398517234025747955790),(312,68727530561621),(313,4612194960922965811241),(314,1044936280432255109),(318,16980279416),(322,9445746396066469290144),(326,131951194325124),(329,238715522013962260),(333,101167217803285),(335,1010193228122421062063626649629),(336,8854824500686693335057),(342,1010196854899879905402200621122),(344,123615100264526885496700934),(349,4649056922773817245740),(350,9445872482559229968544),(351,106115691356322),(352,16913170556),(354,106115691282594),(355,12819202210),(356,1139516266961862720),(358,106114617516182),(359,47830903455763),(360,4685981960860726591535),(361,25995041365457279079464964),(362,38388006918186353922916405),(366,1153054011731288209),(367,864757655888633920),(368,76473450484245892672528553),(369,15101288661),(372,563003284902903825),(374,4685968447862754230310),(375,314474552378742799696000467005),(376,72846082639509208333557920),(377,1139534415615606870),(379,68725651185693),(380,4575283464424686731308),(381,262474421489161483201370275844),(384,887298196832829572),(385,896305396087570564),(387,8560172024452035813396),(388,8214690355266556165292224770646037),(389,178125984538628),(390,120960776315085),(395,15570739333),(396,954846144130785364),(397,1062977070039736526),(401,1468220762757849094),(402,1468229558850871302),(404,13826056326),(411,1139511872942579848),(412,1139533859148005463),(413,558512880086581315),(414,1134986279256858657),(415,17614238573116593933007789571059007492),(417,9664471073),(418,15053020595190753755202),(420,923326993851793540),(421,27808467073959402814881796),(422,932334193106534532),(423,138553499295951),(424,101166210342935),(425,986377388634980484),(428,2211045119104011747347490360803356),(429,4612235519711716900941),(432,262472306053458114634320543810),(434,1010196855158174857030407831584),(437,139098019905668),(440,8302030245798761267240),(442,1134999473396588649),(444,67798659899040244571357978239244173341),(447,38387453479846891496267846),(449,959370634411876460),(450,58337681405932864185581713),(451,1044953873960206470),(452,53332153114677),(454,954868682508107837),(458,50583239294995),(460,131952670613609),(461,16174981284),(464,1745059),(465,549493036447866899),(467,9445746394417000456352),(469,3732374401552957072004403841130566),(476,756673461237563432),(477,1842008535035191302),(480,5771894817),(481,139104395731132),(485,1842020080779714564),(487,68726724976693),(490,68725181480989),(492,139101174472756),(493,68725651234869),(494,572025878663061551),(499,468430992672546863),(503,29139004432392),(506,2072739),(507,119989097627480888594112530),(510,4169432591651031081001),(512,1335420),(514,98531513050719486512644174),(515,562996686692261908),(516,69827377741871),(518,563003285104500765),(519,4686035980413802225696),(523,1013431426489106552),(525,4686036006805034360880),(527,68725986951197),(531,563009333223759901),(537,8560262142083846406279),(538,68723033800733),(539,563012082002665501),(541,68725986730013),(545,12953526324),(547,4612194960923569856553),(549,59927746158624),(559,2211045118801780238390740591689772),(562,15571001508),(569,8053596193),(573,1248986025297982627979650956592889713989402628),(574,15101239501),(581,33854018585804027250196524),(582,27112816739),(584,1135039055815188585),(592,292763115253374996),(608,1008872293067825172),(613,47831507435527),(619,563009331411722260),(620,1639371844329504812),(621,1639378441399271468),(639,13503584177088541343790),(641,16108085422),(642,16040706222),(655,3837242549296160636935),(686,55616122297514336965156958),(700,1085463728806428817),(703,1787965337157812228),(705,1751958533056086060),(706,1823994134176776196),(707,3318039),(709,81919790981188),(710,19948751844240868136501252),(714,468430992672219143),(715,3173137230899041058820),(716,262470492037476332793191841836),(717,3350807),(719,3318043),(721,68725987065885),(722,2150158270771006118243477641109550),(724,3219749),(725,3252517),(726,15089828501747421814793),(727,3837386691973973352455),(728,3350821),(730,3252519),(733,3350823),(734,1769972931565568044),(736,1783483730447679532),(738,1819512527466643500),(739,1842030525603495980),(744,2535563671855448907461402672087084),(745,14499618272979467206722),(748,4021858607171692167176),(749,33853944816841031409844268),(755,62126769537041),(757,3252549),(758,3318085),(761,3252551),(762,3318087),(764,14942340130748496445506),(766,14610298737421724516418),(767,27381252195),(769,572019281996046430),(770,314473646348514927369418973228),(775,2576168108166656024956687278940204),(779,9335137999664684212432),(780,572019281995980887),(781,88253983147315782721110020),(784,139104395755684),(786,954843394345042004),(789,1134987379439861884),(795,80273342496894),(799,80273342496854),(800,80273342496870),(802,572010485164728385),(803,657604719426961424),(812,68723436593188),(813,869294245227544712),(841,508960089911697440),(842,1008886589873487968),(847,132506252386440),(854,37480722203628425615786028),(856,2150098844208105591415721020260358),(859,572017632124526614),(861,563012080190726176),(863,75324599894032),(868,657600871001948200),(887,508963938873499696),(907,8892199939422498652295),(911,508963935249268753),(917,103908211294240),(919,80273342496888),(921,103366442524805),(936,123616465476733269268643844),(955,3910998008641085620268),(957,869298644079460514),(959,441403896880578610),(971,69827377741886),(975,50583374045204),(978,1067469668241768532),(979,1134995625105686592),(983,4464621033075656753200),(984,65977208004695),(985,139104396050628),(987,70125372265985450637000849),(989,959370087072440467),(991,571992889958408224),(993,69825498669118),(995,752191854459879465),(996,9445872508941871235092),(997,8892199939422498898056),(998,572025878662783005),(999,14497259668),(1000,69827377725500),(1005,2271904730338006202848682145497134),(1006,562985690770702365),(1007,292763116058705949),(1008,495453140528324615),(1009,47831507533831),(1010,123155436830816),(1011,1139514621721690274),(1012,1067415241073754160),(1016,4685981960860659482665),(1017,2515298598248493286729032810381356),(1019,69827377856604),(1020,16980517060),(1021,508942496047636512),(1022,468430988847120391),(1025,563003284097843253),(1026,123314603042287727034376258),(1027,563017031214440493),(1028,29139205857288),(1033,53329065590801),(1034,68725181423645),(1037,277331515939624790701357154348),(1038,50583239688245),(1039,53332488618001),(1040,50583239565348),(1041,67623992074260),(1042,1139516821281816738),(1043,68725651431484),(1044,563003285440069692),(1046,382843355278901268),(1047,53332018757661),(1048,101167217877140),(1050,12885696545),(1053,22542136016913),(1054,727940178934488086356751859717),(1056,105564390883361),(1059,1008875591602708533),(1060,572025877991931983),(1061,7121298999747529801873),(1063,37480722203630075017445420),(1064,53329065574417),(1066,562985691710398512),(1068,47283362570293),(1069,53330676514864),(1071,563000534983155732),(1073,68723033915421),(1074,572010484829044787),(1076,15101296853),(1077,92365487071272),(1078,2150098844208105591414070947512326),(1079,168798831569560898580178606325694585995305),(1080,1008872844031688745),(1081,999887088206897294),(1082,563017031214342189),(1084,864759852227338293),(1086,62128917282833),(1087,101167217672325),(1088,130304812490844),(1089,3837206520499544596516),(1094,123151745196053),(1095,123151745294369),(1096,68723839205405),(1098,572024230469156911),(1099,495453140528291910),(1100,4058752127208035762198),(1102,68725315903517),(1104,1139532216055480440),(1105,572024230469492830),(1107,4686017992406793510960),(1110,69827377872990),(1111,16912310364),(1116,13154680941),(1117,140754468872380),(1118,1080980467325198420),(1119,572025879736934494),(1123,8892344059559182352544),(1125,7121298999747529670705),(1127,999900284091367574),(1129,1071978770998018193),(1132,9445818460806728515759),(1134,69827377872958),(1135,972891881875767367),(1137,4169459613796068098093),(1139,1008898683628757088),(1142,53332421550148),(1143,572010485097168925),(1145,8053858337),(1146,106115490029732),(1147,7969930302377627287687),(1153,22541934690321),(1154,572019282063188035),(1155,869298094323663008),(1159,623994323614019179416045093024),(1160,8389484636),(1162,68725651234845),(1163,69827176046639),(1164,68725986992195),(1169,262472305868950137102397882384),(1174,46731995906053),(1177,139101174407316),(1178,139101174407332),(1187,572024229395554336),(1188,572025876515348512),(1189,108312969494662),(1192,69826370846779),(1200,21103644601263457654040081686669410348),(1205,132505782591608),(1208,122408425186410819356295234),(1209,119688342092277903713206338),(1210,1134986277444886544),(1212,959366236432547868),(1213,77379074744119415330734096),(1214,92367433441385),(1216,972894630655205523),(1218,200665972908036),(1223,563017030878896181),(1229,127556503502957),(1231,896320791800627335),(1232,572019281996005438),(1234,117110337872005),(1235,123709823819924),(1236,50583239802933),(1239,5704802357),(1240,1777731),(1243,53329870954518),(1245,69825498636355),(1247,140754468872412),(1248,292763116192899092),(1249,382841706011574301),(1250,129757943079076),(1252,14227628085),(1254,123153825849411),(1256,139104396050596),(1261,68723839320093),(1262,572025879736934462),(1264,32989308690452),(1268,119860593524764),(1269,4169459613797343305769),(1273,981897982156013608),(1275,1044958822903455880),(1281,508963937866604583),(1282,88859885128367218314510342),(1284,67623992074276),(1285,292763115857379348),(1289,122106193731489567527477280),(1290,51683154124822),(1291,53332622835729),(1292,69825095983126),(1293,69826371084375),(1295,7859195762299617910844),(1296,117110136447109),(1299,1139531116745236676),(1300,35736074240020),(1301,14765695124),(1302,14295400541),(1303,959348093014220860),(1304,2576128491667288936085707345477676),(1305,53332622811168),(1307,8892402627796626940069),(1308,163426221028544491710826299398),(1309,32038674249289998237229062),(1310,14905446628856040955950),(1311,572017632325853246),(1313,262470492037476332790507159556),(1314,495453140528029734),(1318,8560118009301034123397),(1320,14227513365),(1321,2150173130585465956269840052797468),(1323,4686022496006420889679),(1329,120960574726277),(1330,2576128492272046993798198600974340),(1333,756673461237555240),(1334,563003285440184340),(1335,563000534983155748),(1336,572025878663061566),(1341,79169199546396),(1344,68725584339012),(1345,98966181159044),(1346,572024229798355023),(1347,9445818456959042052256),(1350,12617949353),(1351,37783101322570959925256240),(1356,18611342099260499994968268330653261830)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2612747 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x29a0b0c4550ce9 0x1e40b082cb0cf6 0x18bc0f982b880f3 0xf7454285f90bc6) (w 0x19ec33786790f2e 0x109429d82cb0cea 0x58403c8429082a 0x1c5a03cc0790852)) (q (w 0x87c04d40a780e2 0x1e404dc7570582 0x1ccc3f2407980ae 0x37450f41ab84ba) (w 0x227439d87e5062a 0x1d2c0d582790cee 0x36c34a41ab80ae 0x1cec2088a63145e))) (q (q (w 0x1d2c0bb80050a9a 0xb14166825b11ce 0x97413c82a70ef6 0x19520bbc53b0d4a) (w 0x60c03581f51096 0xb0c12d8169030a 0x1a5405386cf11ce 0x974127814f0f76)) (q (w 0x12bc0ad88e6814f 0x1d2c053873b000a 0x5dc39981770d4a 0x9c03c87650356) (w 0x1e602b825d003a 0x18cc2e984d50b79 0x12a4255837d09fe 0x153448a852d0a7a)))) (q (q (q (w 0x1a143b984290a9e 0x1e0439a897d0f1e 0x5343bd81d702e6 0x29e13c876702d2) (w 0x1407c807f0535 0x57405b414d92fa 0x294093814d097e 0x96c3ac80e304ba)) (q (w 0x29c3608685058a 0x2963b3825d054e 0x25f2053c07f11e9 0x2de25786c102b6) (w 0x29c05b80050eb1 0x1e4013801d014a 0xaa41e1407980ae 0x1e6013805700f2))) (q (q (w 0x1d32044ca330111 0xce43a540a58196 0x2de1e18026814f 0x8f425c84dd007d) (w 0x9c05b82ab00f2 0x3ac1a980c2807f 0x4740188a830f9e 0x2364526807109ba)) (q (w 0xaf410a81730336 0x86c01f8261097e 0x8f405b88250546 0xfd4013856b00f2) (w 0x1efc51e8a128063 0x28e205bc585007f 0x19da061c243017e 0x1d2a065c73b102a))))) (q (q (q (q (w 0x2b433a411d815a 0x34c1b2414d8ce6 0x576214842682b7 0x28520bbc0db04a9) (w 0x10a42a74185889e 0xa443fd419b852e 0x4e408f41ab824a 0x47608e873a8273)) (q (w 0x1b6a0f9c89d0cd1 0x86e362821594d6 0x87e37f82910ce9 0x28404e81cb0101) (w 0x6400a80408103 0x1bf405686fe8083 0x28627a824c813b 0x72e21e84450081))) (q (q (w 0x29ea020c3bd0081 0x15e42824225824a 0x484098864d05ba 0x192405886d684bb) (w 0x27ca131c3c7078a 0x23414282f1150e 0x7cc36d42778596 0x245c28a41f3815a)) (q (w 0xa6e39980568533 0xb436583fb04ed 0xa8e36c856f0d9a 0x1b6a153c5a30cd1) (w 0x141c03c80310f9a 0x1b7436c82a30d9e 0x21ac15342a38cd2 0x71c46982348553)))) (q (q (q (w 0x241c47a8503063a 0xae402b81d704d2 0x19a413c8267052e 0x21a420883710a9a) (w 0x11641ad85d30bbe 0x2774277844d08b6 0x23436883991146 0x1b5c16586d30d8e)) (q (w 0x1b7429d86d90546 0x23636682a90d9e 0x1b6404682310d99 0x14366408d87ae) (w 0x103c05541d78d96 0xa8e2a2821a846b 0xd12154c28b10bd 0x13dc14c42ab86b6))) (q (q (w 0xa0c11b80c28533 0x1cfa061c53b10ea 0x229a15cc77d000e 0x32450541c18382) (w 0x6e450442bd824a 0xa1c22582db131e 0x7f413682ba8373 0x44435d889105ae)) (q (w 0x15a088c291024a 0x94c02b424f849e 0x946128805684a7 0x37a12ac25500ad) (w 0x36c02b40df847a 0x37606e805681b7 0x15a124c24900ad 0xa9402b425f84be)))))) (q (q (q (q (q (w 0x57e0af805684db 0x15a0b1c16300ad 0x8f40b3416582ca 0x92e125805682cf) (w 0x15a152c83100ad 0x1f9c02b41cf839e 0xb3643f8056858b 0x15a173c93300ad)) (q (w 0x25e402b42f1926a 0xc464bd8056861f 0x15a0f8c1f100ad 0x196c02b43159442) (w 0xd565468056868f 0x15a1abc8c700ad 0xcdc02b4317862e 0xdbe11e8a82866f))) (q (q (w 0x15a1bbc98100ad 0x8f400842bf857e 0x8f64d280568023 0x15a04dc09b00ad) (w 0x5dc02b41f783ee 0x15e0f2805682ef 0x9601280231059 0x158c3cb838106c1)) (q (w 0x2ec20341e58a76 0x205408b437d822e 0x1ce401082c10717 0x3b4075863e872f) (w 0x1b340fa87c6875f 0xbac12d8399049e 0x110c35082bf06aa 0x22fc22688cf04d6)))) (q (q (q (w 0xb0435081a50e9a 0x110c283813d0042 0x9e41be4399872e 0xe641d7829b059a) (w 0xb0439c83970886 0xe2c1ab429b8042 0xb0409e829b0ea6 0xa6e35087390042)) (q (w 0x6cc13389170b49 0x23740c78a570a26 0x6ce29d835b115a 0xfa2020c3b10081) (w 0xd5e1bb872f01ba 0xb3a095c12d0255 0x9c384412d817a 0x15fc51985fc804f))) (q (q (w 0xb22167c0cd01de 0xce619c837d8042 0xdf63ab837d0e95 0x144c28a8099109d) (w 0x741be833b1436 0xdf419c870d0eca 0xdd411d84908133 0xce43b2870d0132)) (q (w 0x2b4060409986fa 0x8ee1eb82c08183 0x8ec06080210e95 0xf5c11d809d0132) (w 0xadc0ed81e30132 0x45c3404099833e 0x5460a885d8833f 0x263c0f1c36309b1))))) (q (q (q (q (w 0x166219cc28b0a9a 0x57c24b4375928e 0xa6c3a5437d897a 0x96a1c5c3d70842) (w 0x78c1e74397858e 0xe7450b41a18342 0x12fc16e85290ca6 0xb7621d867483c7)) (q (w 0x216437f43998eae 0xef6298854a8763 0xc6a1dac3b511ed 0x190a18dc44909ba) (w 0xfbc33043c3903e 0x19dc1f7865487c3 0x18421d83e087d3 0xc6c21e83e90786))) (q (q (w 0xd9c1e283c90766 0xcd41978061073a 0xcd620884b90626 0x1c1b3c34f0651) (w 0xe621e1c467066a 0x12e4189849309ba 0x110405343c38786 0xf841b3833487c3)) (q (w 0x11fc08c43678786 0xe3c1c983910a52 0x59c05a80190322 0xd40e980df06de) (w 0xc4c24c84930f9e 0x10fc17183c50972 0x2d619a83670d3e 0x1a0208cc19102cd)))) (q (q (q (w 0x2d43c5814f086a 0x28dc08c85248323 0x25ac01e8391070e 0x289c3e784dd1142) (w 0xcd425c83130322 0x2d625c8465016a 0xf9405a80110f9d 0xecc21940118626)) (q (w 0xf1418d40b5802a 0xd241a6832f07ca 0xddc25c83a10606 0x15208cc3130022) (w 0xc4c08c80b5077e 0x2d625c8011062e 0x19dc32a89030d9d 0x48417a88348233))) (q (q (w 0x147428d811908f2 0x124c0af82490496 0x1541ce83c908ca 0x1f3c1f280bb0822) (w 0xc5c05a82e306a6 0xc4c1d0801106ee 0xd0c23c40118972 0x2d61e4834280ab)) (q (w 0x19a208cc83b0db5 0x10a408c41919076 0xfac05d89750322 0xc4c02a8411016a) (w 0xc4c3d983c9073a 0xbd412e40558972 0xe740b084770242 0x263c28d851d0766))))))) (q (q (q (q (q (q (w 0x63c13c87cd0a76 0x212417740b5899e 0x98437f411983c6 0x91429b811908aa) (w 0x105451580bb016a 0x63c4c78411084a 0x53c00889b10fee 0x133c29d805502be)) (q (w 0x124c28d85190a3a 0x28b202ac3130972 0xa2c1838a6f0176 0x15403f40b58626) (w 0xc4c25c849907ae 0x1c098865280ab 0x11543c74119867a 0xe7423b82650eae))) (q (q (w 0x1561e480550232 0x1f2c13a81750d29 0x12e418387010456 0x46413087008233) (w 0x12e4189888d060e 0x1540538765065a 0x67208cc01107f6 0x57c1be851d04be)) (q (w 0xcb425c83130232 0x1e438041198022 0x141c33b820702c3 0x29c3b283c90caa) (w 0x441fd80550d9e 0x6441f786768323 0xf2432a86cf00d6 0x64600883fb00aa)))) (q (q (q (w 0x10d40a782610339 0x223418387010456 0x441fd84b90626 0x5dc267838283a7) (w 0x74c0af837d01b6 0xcb405387650626 0x1540c881190cee 0x152a02ac01107f6)) (q (w 0x10d4298814f1336 0xc4c33b829710c6 0xfec05387650972 0x58c24b41198022) (w 0xa440b0416389c2 0x124c267854b0cee 0x46425c85070626 0x29c3b287670a76))) (q (q (w 0xec208cc01107f6 0xe620b0c75705c2 0x133c29284ed028a 0xcf20c8c22b0fee) (w 0x115423a81210f6e 0x64611581910eae 0xf5c0c8807f0931 0xc4c08c80550972)) (q (w 0x137417041918822 0x64602a84b90322 0x53c0b081eb048d 0x151426e8621000e) (w 0x58602a84b90626 0x74e3ab86450e19 0x10441eb807f0fee 0x133c0c8811902c2))))) (q (q (q (q (w 0x12e4189849902e2 0x441fd834e82c3 0xc4c01a83330652 0x59c00580550972) (w 0x1412005c1610736 0x13842494035869e 0x2e25c83130016 0xb2433a81eb0941)) (q (w 0xf5c00580070062 0x2e1cd814f0a0e 0x14ac29081e90069 0x74c20887f7099e) (w 0x220412a40358822 0xd403f878f092e 0x1e43d985750822 0x1541fd850707ae))) (q (q (w 0x2c00883e30232 0x191a005c3130972 0x2194122403582de 0x5be1cc831d02c3) (w 0xccc0c9818d072d 0x2ec02a80b302de 0xf5c03f84dd029e 0x124c27081670232)) (q (w 0x12e4232803d0626 0x18401a40b38742 0x2cc1818333044e 0x46405d80550742) (w 0xc4c24984e102ce 0xd625c8465007a 0x1d5c05a814b0dfd 0x1c4199831d02c2)))) (q (q (q (w 0x13840b3803502ea 0x53c01e807f09ba 0xc4c1eb84650926 0x2ec08c80550972) (w 0x28cc54c8476806b 0x49c47780ff0446 0x28aa01ec4550402 0x28aa01ac00b006a)) (q (w 0x267c199400b8016 0x3fc24c80610492 0x1541d082c701da 0x2ec18984b902c6) (w 0x141c03c8119106a 0xd402b80350016 0xa3c4b0400b8016 0x19b41ee8455150a))) (q (q (w 0x109410f867b0cf2 0x1fdc0c784150852 0x124c03f84cf0a76 0x26c418984b907ae) (w 0x141c01a80790232 0x1264132800b0022 0x168a005c4b90626 0x1d8c340878d08aa)) (q (w 0x44005875507f6 0x443d9878a8023 0x2e00584b90626 0x1f3a008c8690ec5) (w 0xfec09080730072 0x21c00582e30082 0x197c3b18011082e 0x1f3a01ac6810246)))))) (q (q (q (q (q (w 0x204037828d10e6 0x105c1198087006a 0x48c32f8011087e 0xfec17180410d02) (w 0x23cc090800b0ec6 0x1a040308809006b 0x1b2439581768073 0x1afc03a815f041a)) (q (w 0xd400587850db2 0x3fc086887c80ab 0x12cc0c440718bce 0x8240bb814f0ede) (w 0x9e43fd40758e16 0x1bc397807500ff 0x154038865f00e6 0x1a0403080350e16))) (q (q (w 0x15601c800b0f0a 0xf5c03e87e301b1 0x1e1401a87790e5a 0x31c05e80390016) (w 0x18401a80ff0d02 0x12f40af849880e3 0xe402a8071011a 0x96a02ac7550626)) (q (w 0x1e2a038c2bf0886 0x1c2c3408441040e 0x1543b183a100e2 0x144029865f10d2) (w 0x37c364828d00de 0x1543b1800b0066 0x1543b183fb0f9e 0xcc01c83768067)))) (q (q (q (w 0x1543b183fb0626 0x12cc22a82188067 0x10402e83568073 0xe43b183fb05c6) (w 0x1b6418980710f1a 0xcc1a387550ede 0x241d0800b0f0a 0x2f406c4009847a)) (q (w 0x105c19383568073 0x2c17180410662 0x1461fd80330626 0x5743c5405390d2) (w 0x92c26785570d02 0x126451584930aee 0x2c18983e50656 0x14c3b180090e16))) (q (q (w 0x15643ee878a80ab 0x1e143858209091e 0x12f436c807f049e 0x1c2c0058785006a) (w 0x156203ac6810012 0x10343c5872b0fd2 0x1c2c3c282090966 0x73203fc6810ec6)) (q (w 0xc4c1be833706d2 0x1fc3b740818016 0xccc1ce80810db2 0xd4005831300ea) (w 0x15402980090066 0xd4395825080ab 0x1e14004870b0412 0x22443c540758016))))) (q (q (q (q (w 0x1cbc32f83b50396 0x36c1f188510d02 0xc4c03a80bb01ba 0x15402987630066) (w 0x1e14004870b0412 0xdb40e640098016 0x1b6425e837d066e 0x2c18980550012)) (q (w 0x57c04b40098066 0xfdc05e80d28067 0x11d43d8876280a7 0x1d8c20880350eaa) (w 0xfdc1bc405180a2 0x1f408780e50796 0x15401c8a2880ab 0x1c2c08787e300fa))) (q (q (w 0x1de439683d70886 0x1e143aa8009006a 0xcc34086d90016 0x1e2a004c0510022) (w 0x1044220868105ee 0x4600487630022 0xd9406987e30775 0xc7c44b83f28067)) (q (w 0x1b6201cc45309e2 0xb0c4254051821e 0xa2438582610452 0x19c32f824704f2) (w 0x14406680ff0046 0x14601a80090d02 0xf2c3c68455053d 0x1ada02ac7790e5a)))) (q (q (q (w 0x1e3403ac45509de 0x14401a868100aa 0x1dbc00587850022 0xf2c14f40118eaa) (w 0x1b3c0168a52806b 0x183c0de885b1122 0x63c1b186c70da6 0x22b427c853b0a9a)) (q (w 0x156060823080a3 0x127436b800b03ad 0x112c22f407f89de 0x854092854d031e) (w 0x151436386d30cd2 0x20615a82b70a76 0x21e02a88ad08b6 0xfcc1e982a300a1))) (q (q (w 0xb2c043855f00fe 0x14602a83b900aa 0x9da03fc23505ad 0x1f4436e40878ade) (w 0x6dc208808d0436 0x1b3402a80070276 0x1440408604812f 0x68c36e80550a76)) (q (w 0x23436280b113b6 0x1924366805506e6 0x7a028c0970cd2 0x80c4a4847b020a) (w 0x4b403f82db0b3e 0xffc0d7813b0c92 0x141c02a86c70da6 0x1b34003821b0cd2)))))))) (q (q (q (q (q (q (q (w 0x27ca00fc0870d8a 0x1441b8801f061a 0x21c420401f878a 0x1b4200fc6dd003e) (w 0x15cc240844d117e 0x1b5c1b880070dba 0x1540468051003e 0x98c334401f8d9a)) (q (w 0x15404686c5003e 0xa9a00fc3fb0d9a 0x7c367805508aa 0x25241ba401f8dba) (w 0xb6c2128415037a 0x1f444c781330442 0x1b32028c53b0516 0x28ea00fc6d9003e))) (q (q (w 0x9ec4f0404f809e 0xa6450181b480ab 0x14dc3e4407f89de 0x6d2040c0d51386) (w 0x1b2a043c91703b2 0x7e366801f03e6 0x2372046c89d0181 0x162c12a409789f6)) (q (w 0x2ce27781fe8163 0x2da05ac01d0ea9 0xadc51840b78252 0x277445f835b0092) (w 0x2f629d880709de 0x42c27c845b06fd 0x34e1aa801e818f 0x2b63a480ad0eb1)))) (q (q (q (w 0x1bfa06ac15f003d 0xb1206cc0210782 0x7d429380810a02 0xbcc33a83b705b6) (w 0x137401086ff0d42 0x1ce44df82790ad2 0x1d5423381190ad2 0x15a445d408181b2)) (q (w 0x67400f40818102 0x37625b800481b3 0x12082c4b50009 0x66400f410b8962) (w 0x4b61338950821b 0x1d4a09dc3810915 0x26444a40818102 0x5761ae82f88297))) (q (q (w 0xb5c15e81db0115 0x3fc07c82db0086 0x223a0afc0c90512 0xb432841618266) (w 0x7420b1c6530cbe 0x4c163824f038e 0x75404f41678106 0x20c1e381670392)) (q (w 0xb1c0b08121044a 0x11f44f440838026 0x4942318461022e 0x96c2398059023e) (w 0x58409080ed0106 0x45c18a801a8107 0x2e4157409f81d6 0xc5415282510036))))) (q (q (q (q (w 0x27e04f8117061e 0x45c0d8830f04a1 0xb3205cc25b02f2 0x3ac08b801b061e) (w 0xb2c2a2809f0172 0x27e092808302c2 0x2e633a8007022d 0x58404f80ed8d06)) (q (w 0xc3c0e7409f824a 0x49404f81170172 0x11cc04181610596 0x27e09286788107) (w 0x12d405e81190cfd 0x7c33a8117013e 0x19bc0b0813304be 0x11cc09286850cf6))) (q (q (w 0x4940b080ed0106 0x12e430b408388e6 0xe84180409f878a 0x189401686b881db) (w 0x3b6180863f01da 0x108441482790161 0xc02058c421103a 0xc1431280b10802)) (q (w 0x2c607686951296 0x2c2076c43b0035 0x18aa058c3010742 0x12fc00f411986d6) (w 0x586060833a823f 0x1020b3c0c10571 0xc3c3394041878a 0x31606280c082df)))) (q (q (q (w 0xff20b8c3fb074d 0x130c2ed41778966 0x62626287da82f3 0x21a0c6c4c31035) (w 0x13dc050408783ba 0x64629d82208143 0x31a0c9c2e503ed 0x12c410c40c7863e)) (q (w 0xbe01780c08333 0x920cec1bd03d9 0x84c00f4025819e 0x68e114801e819f) (w 0x7a0d7c22b003d 0x98400f41b1897a 0x1de03b801e836f 0x7a0dec25f003d))) (q (q (w 0x5d400f417382e6 0x65e0cb801e82eb 0x63a00fc195003d 0x12620a8c29502a2) (w 0x2c312419581aa 0x65608f8194838f 0x18da076c0ed0231 0x104408c82970fa2)) (q (w 0x2c406f801b07da 0x3b434a401b87f6 0x53c45c401b8036 0x3b601d877681bf) (w 0x1a5205bc7e3016d 0x189431f802d0712 0x1b200dc72f0036 0x12d4320406d922e)))))) (q (q (q (q (q (w 0x6c058828d032a 0x71c31f872f000a 0x8c122401b851a 0x57a058c0cd01f6) (w 0x494064828902da 0x57e398877d0233 0x1de434080290221 0x6b41ca85848053)) (q (w 0x11a414c85988223 0x5b629d842508ae 0xa20cac59501ed 0x90a014c681085e) (w 0xa0c11b86590056 0x71e2d485bd0057 0x11e023804d01f5 0x94a026c00b0e75))) (q (q (w 0xa0c4f041c981aa 0x196415883448397 0x5e20e6c24d09a2 0xadc04b41cf86c6) (w 0x74622a81ee812f 0x6a0e9c0210df9 0x3e00c8015001e 0x10200ac28508c6)) (q (w 0xfec24484850872 0x75600580268033 0x2a020ebc2df0df9 0x16ac31641dd8616) (w 0x100c3bf41e382ae 0x57e0af868283d3 0x1ea0f1c1e30671 0x1ee20a84250a8e)))) (q (q (q (w 0xaec29f81e30cb1 0x72c0bc84d683c7 0x7b406681e283db 0x71c2e5821105d2) (w 0x6e442d82d703b6 0xaea0e3c28b0266 0x7160e58243038a 0x78e33f829107a9)) (q (w 0x7be210882714d9 0x7ce3ad810b0e95 0x3fa0fbc02d0535 0x1f20ffc0f90b5a) (w 0xac2e34203824e 0xd940dc81fd0b62 0xae145813310b6 0x1ab426d898511d9))) (q (q (w 0x1ebc289839f0386 0xa3c04187fa840f 0x20c16c420d84e6 0xc2c1ef4211888e) (w 0x6760ce854a8427 0x5c00680130035 0x4e1458878801b 0xacc2af88cb0a29)) (q (w 0x4b609681a8802f 0x9120d4c24102f1 0x3a20dfc243037e 0x10843a142158b2a) (w 0x9c43a2421b8f0e 0xa0c14a85c0843f 0x96012834a8443 0xb12112c00d04d5))))) (q (q (q (q (w 0x341c24227801a 0x8ae00682be8453 0x8720f3c00d03cd 0x340c9421d801a) (w 0x7c600681f08327 0x1232006c00d00e1 0x4413e40718612 0x116c45642318f16)) (q (w 0xfc407d423389ea 0x1e5c2048776846b 0x4410f424988b2 0x1d141e689a90462) (w 0x1a02008c7550022 0x8c63aa821f811a 0x14ec3e883590a95 0x93e03385848497))) (q (q (w 0x16142e080ab03f5 0x18e03180670afe 0x3941e5857f06f1 0x1fc2033c07d01ce) (w 0x824277861910de 0x226044847483f7 0x1d22128c0ef07f1 0x80417d4253908e)) (q (w 0x228a12ac42508d6 0x96e29d842b1462 0x238a12ec1910d61 0x115c2b041bb8376) (w 0x42444a425f89ea 0x2943b8410983f2 0x8601086fe814b 0x22b448b86ef06c1)))) (q (q (q (w 0x10740f280a10eee 0x46c17b81cb09a2 0x91a08dc53b0192 0x40e00881030382) (w 0x12a20e0c1d30e8d 0x1d5a0e9c4a7009e 0x6ec08140218042 0xa5441188748207)) (q (w 0x40e277810283cb 0x21540fe850b03a5 0x90c2698535038a 0x16d441e857e838b) (w 0xec134877683fb 0x90a130c1cb13ba 0x179c3364263877a 0x19fa009c0130c86))) (q (q (w 0x4ec46e42658232 0x18ba09dc7770f2e 0xf3c0d083630612 0x2ac1b183088343) (w 0xb543e88151031e 0x52c0e941518516 0x52e27785310a6a 0x99e31a897304dd)) (q (w 0x14ec48b81e1030d 0x78608c8672830f 0xee01d81cb0275 0x4ee26281450eb9) (w 0x9a61e7835907b5 0x98a135c43b0cf1 0x19e201bc295006e 0x294008426f8192))))))) (q (q (q (q (q (q (w 0x9ce07480b084e3 0x90a13ac8050a2d 0xa7a13bc2370502 0x9dc2e385c512e2) (w 0x9ee06481270406 0x9f607c804301fd 0x1cea010c0210e95 0xc13942818382)) (q (w 0xa0e01886fe84e7 0x92142c0310df9 0x26dc07f80430846 0x6fa012c0c9024e) (w 0x46433a40438a62 0xb443f98514837f 0x1f447781f909ee 0x12dc3a7812704f6))) (q (q (w 0x97c0be428d8022 0x19da0bec413053a 0x1a0a147c7190232 0xd7c0be4025804a) (w 0x20b41238531046e 0x5f606882451042 0x26dc093810f0069 0xa760058786806b)) (q (w 0x11540998201016d 0x49c0948066816f 0x1fcc1684067936e 0x40c13d807f010e) (w 0x324093807d11de 0xa0c33a80110962 0x9c43a787150022 0x6dc0cc407d8eb2)))) (q (q (q (w 0xb240568455050a 0x9c403e80c1000e 0xa4c146407d8022 0xa0c33a80878192) (w 0x4400387150eb2 0x81c121412980fa 0x1a4c07f85350302 0x13bc00884b50166)) (q (w 0x81a059c15301a2 0x4b40fc807f074a 0x228a03fc4ef096a 0x90c042853108d6) (w 0x5f40a980b300fe 0x1ce404380d10206 0x1fe00889c9096a 0xb3c451816b0085))) (q (q (w 0xe430c8a3f0402 0x74403380f300ea 0x272425a807f08aa 0x1d3a021c4ef0022) (w 0x10c018406782ce 0x4a403381d7015a 0x9c4008807d096a 0x1c38a81be8063)) (q (w 0x4640a640438022 0x19c01880431392 0x58438a40318022 0xb400381c08087) (w 0xbb2010c0a70042 0x12d427d816b0132 0x86010801080fb 0x161c031821501ed))))) (q (q (q (q (w 0x8e40a580ab00da 0x1f7c16b85310a6a 0x49415e89c104ee 0x443a780c90512) (w 0x281427c832280c7 0x3a4058853503a6 0x17d42c380030002 0x1542de85b30b8a)) (q (w 0x11425540018e9e 0x1614001c0470b2a 0x430d85350472 0x1d3c2e285830b4e) (w 0x163407d400180aa 0x8e40aa80030b2e 0x4bc12182470a6a 0x60008a0b050e))) (q (q (w 0x101422e85f30c39 0x14b42a084a706f6 0x13ec15b85630ace 0x8403186748007) (w 0x9f4072824e808b 0x782031c0f901fe 0x19c0108045000e 0xc00040458022)) (q (w 0x29c022802d01a2 0x9c401880210022 0x1c0a181168003 0x425880a70102) (w 0x9c401880210022 0xe02180108003 0x21b429a80650329 0x32414481251382)))) (q (q (q (w 0x19c05c8011096a 0x29c010800300fa 0xc400180010022 0x1c3ac400184e2) (w 0x60008011015a 0x13a001c1190d05 0xb3c2a183e70206 0x228c4d082590c06)) (q (w 0x3cc03a80390c32 0x1df439880270922 0x4422a820103a2 0x1a0c064803c8043) (w 0x1df439880210a0e 0x9c4000875703a2 0x22430c829c8043 0x8409981190446))) (q (q (w 0x11543a3877d0e62 0x8613880010eae 0x115406480350079 0x1d5c0e880210d06) (w 0x9c4000877d0e62 0x8401780248043 0xd12010c0010e62 0x19841d4812303fe)) (q (w 0xbac0fa81a30f5e 0x116c0a5824304f2 0x13bc30c81990206 0x1cc40db801d0586) (w 0x32413b87650efa 0x2c24840258022 0x1d5c3d38024805f 0x1a0c3868011005e)))))) (q (q (q (q (q (w 0x640b88014804b 0xc012401587f6 0x8d2001c77d0e62 0x6d412284a702fe) (w 0x158c2b385310a5a 0x32414982770eee 0x1c3400e84ef0d06 0xc017807d0efa)) (q (w 0x57c00887650eae 0x401082710e8e 0x43c780010476 0x2840b687f68003) (w 0xe46e87970f86 0x3b200cc2dd0001 0x94411140218396 0x2012c45501ae))) (q (q (w 0xac0e3403184d6 0xd60d889c48057 0x19bc028403d899e 0x10e165805f0876) (w 0x1f4201ec14f0079 0x15fc1a28221082a 0x82c01080cd0776 0x115402882010f2e)) (q (w 0x26ec542813b07ba 0x116233853b03a2 0x12a423a81d9151d 0x171c50284f307e2) (w 0x91c12282950a6a 0x9f42dd83cb0046 0x12c41b280f901fe 0xab2011c0110396)))) (q (q (q (w 0x804080404f884a 0x113c1e9853d0816 0x19c126827480cf 0x167c2e4820f009e) (w 0x13e2e385c50b06 0x1ec5018a450485 0x440e584b108de 0x68c487406789e6)) (q (w 0x15143368643036e 0x13c033885f04f2 0xe4283843b08ce 0x48400881cb0962) (w 0xc400c80230262 0x8e00081e50002 0x3f419085330b5d 0xd941e583bb0ea2))) (q (q (w 0x2fc06680110962 0x11ac12a83f880cf 0x28c17d406d830a 0x12c43f088990776) (w 0x3bc0c280bf019a 0x153a03ac01100ce 0x13cc027824d052a 0x61403683db00ea)) (q (w 0x334033813101de 0xe4000843b0046 0x4401880190962 0xc400c80450e6a) (w 0x2c3a440238002 0x8c0138389008a 0x19ec01880190002 0xaa011c0010876))))) (q (q (q (q (w 0x14e2015c2cb00be 0x14fc01582fd05fe 0x6e40ed82bb046e 0x4cc401805f10b6) (w 0x11401182cb0516 0x6600080310032 0x8e3a580b50dfd 0x16a42cd827302ad)) (q (w 0x14d42f885f7048a 0x35c02383e70646 0x277401b82610042 0x8c3ac80110962) (w 0x1d34000801903d6 0x53c01a873c8047 0xa5c21a818f099e 0x1d6c33c8011005a))) (q (q (w 0x10d401e82628057 0x1d2433c8031852e 0x44015875b005a 0x64011802b84de) (w 0x2c407840358002 0x9841f383f10a6a 0x30c2d583bb0b8e 0xd6c3f085fd068a)) (q (w 0x13bc45f8875042e 0x141c25889dd0c32 0xe600880c70a76 0xf6026808d0ced) (w 0x1bf2023c039004e 0xb4005801d803a 0x9c0088047009f 0xc434240398072)))) (q (q (q (w 0xe4008810b0e92 0x9c02787668063 0xc601c80110062 0xe401880c90d09) (w 0x640008023006a 0x244420888688047 0x1d3c016873f0063 0x400880230eba)) (q (w 0xeec15540238032 0xfcc0738324806b 0xd0422c83d31432 0x17c10b80bc8073) (w 0x4425885070596 0x1dc0d889f6808f 0x1540e240138026 0xb2c02f828b09ae))) (q (q (w 0x4a027c0110962 0x13c06486770192 0x25408580470e92 0x269a009c0110596) (w 0x2ec14587d10822 0x440168673009f 0x400c802a80bf 0x17e064805e8057)) (q (w 0x25c02a803702f1 0xa2c3e8818f06c6 0x32402f867680cf 0x19fa02fc01300ce) (w 0xb43a481430016 0xac02f87670022 0x401180190026 0x19d43a781188027))))))))) (q (q (q (q (q (q (q (w 0x4e01180130e2a 0x82416d81210029 0xa2c00587530ae6 0x19d200cc5450596) (w 0x9c25b80370236 0x7ac09e80150ade 0x1d3c38a84670022 0x400980190dfe)) (q (w 0x1d3c38a81188033 0x12dc104841a8047 0x1540c881ed0ba2 0xaa421580370e9e) (w 0xa2c00880d1135e 0x1bfa011c0230ce6 0x64011802b8536 0x6600880010026))) (q (q (w 0x8e3a78043051d 0x46c33b404383aa 0x24a02ac74f0e32 0xc8c11c80af04c2) (w 0x11b42f9857f01f2 0x22b41ad845112e6 0x13dc14c806900ca 0x1d3c0018777030e)) (q (w 0x97c25b81cb006e 0x19bc02fc0110a76 0x10c25b80550876 0x1560118011006e) (w 0xf3a001c7770005 0x2992033c65901be 0x13dc03288ad06b6 0xc4c0338003030e)))) (q (q (q (w 0x12dc3a787150e96 0x10c29d801110ea 0x8c02a80cd017e 0x19ca021c0cb0047) (w 0x17a02ac43b0122 0x10c028805514a2 0x4c01189c90e9e 0x97200cc0190002)) (q (w 0xdc0f640238516 0x263c0c88363009e 0x14ec0ea828b0fa2 0x161403481fc8087) (w 0x17044ee85ff0746 0x12dc01085c50b8e 0x21d426580230396 0x248a028c0110a76))) (q (q (w 0xa6422d806b06b6 0x144204810909ee 0x132c0e580230492 0x14ec0088875096e) (w 0x7e4441889480a3 0x1f443fb824d047e 0x3c208824906e6 0xc4c17189a700ce)) (q (w 0x14405d8107009e 0x14ec02184b710ea 0x1c72007c4670022 0x2c39484b7120a) (w 0x3e018800f0022 0x8e26580370045 0x14dc50c88490495 0x68401f81a901de))))) (q (q (q (q (w 0x4641b180230612 0xa2c3e8898f0322 0x2724233853b003a 0x76008802d0e7e) (w 0x11c3fd80f502a1 0xc600884b70516 0x1cfc3bb88bd11b9 0x7a201bc507005a)) (q (w 0x9a4268861900e2 0x119c11b83db079e 0x3240088233005a 0x1941ad8a42807f) (w 0x92401b810909ee 0x33405f8031007e 0x1cfc4e4846700a2 0x14ec43a84b7005a))) (q (q (w 0x44007801d0466 0x8fc38f8136801f 0x16842bf818f0fc6 0x12dc2c185c1049a) (w 0x44119853b10ea 0xc405f80c9019a 0x13dc0328034803b 0x76124801d0212)) (q (w 0x4009800f0031 0xf74022803a801f 0x4ec0118027007a 0x34402687608047) (w 0x6242f98038806b 0x114012820b04ce 0x14ec1ee814508aa 0x8e09d8023006a)))) (q (q (q (w 0x12dc18980670039 0x1cec119853b10ea 0x273409d803101ba 0x8c09d80510022) (w 0x142c28f401d939a 0xf3c0c283f9039a 0xc10080ef01ea 0x115405b8a710042)) (q (w 0x7401983dd028a 0x14ec43a84b70276 0x444e680230466 0x4c0008019001e) (w 0x21d2007c7590007 0x9a00cc2410a62 0x76005872904ca 0x7600e800b0ee9))) (q (q (w 0x3c008802d0e92 0x5dc04540118006 0x1dcc26581530a6a 0x1a14064843510c6) (w 0x1a1200cc0190e6a 0x400cc019052e 0x44001800f0026 0x19ea008c0030f02)) (q (w 0x86261875d0336 0x3c008801d04a5 0xc00c401d8006 0x4009801d001e) (w 0x600880010042 0xb5c07c817506a1 0x72413c80bb00ae 0x404181bd01a6)))))) (q (q (q (q (q (w 0x145411681fa8007 0x8243f884ef0386 0x2c3c387fb0f1e 0x20c052802f0006) (w 0xe00087310eae 0x4001809b0e19 0xc4c0d884988007 0x3e2007c00101aa)) (q (w 0x460b982d706a2 0x9e411380bb0106 0x6f406981c90592 0xc1eb80d505e2) (w 0x6ec17c40138002 0x1efc3fd87f1074a 0x20c104804913d6 0x4e200cc00109de))) (q (q (w 0x342ae8059089a 0x49c32980f901c6 0x36c33a871f0036 0x8ac0a781650176) (w 0xb2417882e70886 0x12dc1eb80a50032 0x1c009800b0ea6 0x144a009c0010006)) (q (w 0x77c279818301be 0x4c3ac40198576 0x21a2009c003000e 0x1c009874b07c2) (w 0xe00080090006 0x1e000826d1175 0x1fda009c35d0319 0x56a00ec4d10862)))) (q (q (q (w 0x80c08787e3067e 0x5ea010c1270b46 0x6f40cb810d03ce 0x32011c00102ea) (w 0x1041d7801b00ba 0xc4c171823d06ee 0xc0d586ff0886 0x19d2012c0010ea6)) (q (w 0xbe00187530356 0x77c0c1814f0935 0x142428788dd0eee 0x24543a787f7099e) (w 0xc4c0018429086e 0xc20f800f0eb2 0x3c0178675004e 0xfec012402f8016))) (q (q (w 0x2c33a802f0e96 0x73c0c74025801e 0x62c3c4402f8fa2 0x19fc3948291021e) (w 0xc00582050fc6 0x2f418980188063 0x844337867904fe 0xc410481ab0ff6)) (q (w 0x20c0a3800b040a 0x660008003001e 0xc33c81410d09 0x82018c00b004e) (w 0x168c45784550e6a 0x3c2a280310852 0x6400580270006 0x1a1446f83aa8043))))) (q (q (q (q (w 0x8f400d805d02f6 0x8ac22183770082 0x19b418983fb05c6 0x400186790cee) (w 0x19540b4808e8063 0x8f43f281f1001a 0x151438085710886 0x2c0138003001e)) (q (w 0x401280210032 0xd1409080528067 0x15cc30c80150bfa 0x16c00d40158e06) (w 0xddc1158443047a 0x5201ac0010626 0x1c1437c801d0a8a 0xfec1718041006a))) (q (q (w 0x8cc0108031001e 0xc00c800b004e 0x1c3a001c033004a 0xfec1718041006a) (w 0x6401080030ece 0x2c3b64003804a 0x3c00184b7096a 0x4a001c0010012)) (q (w 0x251c23a847908a2 0x24b402582d28013 0x4c404788511026 0x3e09980c48017) (w 0x4e03780730035 0x56200ac0010885 0x40b240198002 0x7600083d88037)))) (q (q (q (w 0x89a010c0010449 0x417340258002 0xc600082f0804f 0x8aa019c0010621) (w 0x403c40358002 0xe60008192806f 0x7c201dc00102dd 0x4006403d8002)) (q (w 0xfe00080d4801b 0x6f2020c0010105 0x406940438002 0x600081c8808b) (w 0x22b2023c08d033d 0x12e2a484d11462 0x1d1c026c11f13a1 0x13e01f80030e86))) (q (q (w 0x3043a9804d0581 0x13601f8003009e 0x107406389490339 0x14ec3e882db0862) (w 0x1c4439f80410e92 0xec001873d0e72 0xc3a1811f0046 0x9e40218001007e)) (q (w 0x78a011c04d008a 0x3fc03080d9023e 0x9e401f82db03ea 0x10c00080bb008a) (w 0x8e02680230082 0x65a01dc4c10ea9 0x13e0d7802102e6 0xc3a186fd023e))))))) (q (q (q (q (q (w 0x8c0228043007e 0x13e021804e80a3 0x14441a80c50e1d 0x47c02787010dfe) (w 0x156011803f008a 0x1d843a9821b0f3d 0x405d800300aa 0x14402685450086)) (q (w 0x47c02780a8809b 0x8c022803f0006 0xb43c24023809a 0x14402680230ea6) (w 0x4600880248047 0x405d804504f2 0x2f2012c0410086 0x1cfc3a287490962))) (q (q (w 0x1d1c39e87390e22 0x960018023004a 0x9e400180110581 0x10c00080bb008a) (w 0x7bc0f940118082 0x405d804504f2 0x9400880230086 0x10c00080bb0076)) (q (w 0x454456403b804a 0xa8427787d10ca6 0xb409f81a50ae6 0x141c02282790006) (w 0x9402082cb0046 0x4601d80110a8a 0xec0128003008d 0x272008c0110eaa)))) (q (q (q (w 0x4401f80030062 0x7c18c800c804b 0x1bf401080cf02e6 0x4022803f0006) (w 0x1f42006c0110086 0x1bfc3aa87590716 0x1d8c0a0878c803f 0x5243ad403b8216)) (q (w 0x11413c801f0076 0x8c02180010176 0xc01282c10022 0x7dc1184001801a) (w 0x4400180010152 0x6ec0ae4001801a 0x1efc02487af0fe2 0x12cc10480410ff6))) (q (q (w 0x1fda006c4ef0002 0x246429d84210012 0xf4421582128013 0x1ff40d685850222) (w 0x1dcc082878c8023 0x7e00187490002 0x1fe4182882f0299 0x20408e80030e72)) (q (w 0x8e00187530582 0x16ac2f580190021 0x51c4a485c10b8a 0x12d43df892d0046) (w 0x1ce402087550eb2 0x1d3438a874f0006 0x4ac33940118002 0x1914208855904f2))))) (q (q (q (q (w 0x400187110e7e 0x171409a80628033 0x8bc02482db02c6 0x1c27681f5043a) (w 0x15a404f81130ce6 0xb043d280190e76 0x1efc38887430e7e 0x4400187e30e92)) (q (w 0xba003c0010082 0x1c4a48147071a 0xb2c00187490f7e 0x21c2003c0010082) (w 0x10400281470012 0x4400380c10002 0x140078762800b 0x69a002c011000e))) (q (q (w 0xf340608005005a 0x4400f8011000e 0x93449681dc800b 0x6cc20d85ed09a2) (w 0x83413f82b70156 0xb6c16c84ef001a 0x1d343aa87590966 0xc39c874f0e2a)) (q (w 0x400282090082 0x12cc05e800c800f 0x1d143a48001000a 0xc39f87110e7a) (w 0x96c0254009800e 0xb6415b82b5100e 0x82402084ef0a76 0x1dbc3bc872d0182)))) (q (q (q (w 0x14003800901ba 0x30406e80290002 0x1400080070012 0x1c2c25a81d6800b) (w 0xc39c40078e06 0x3600286fe8013 0x6c114825701c1 0x15c4018801d004e)) (q (w 0x141c0058653007a 0xac25a874b006e 0xd400a87150e9a 0x140008003001a) (w 0x1a004c7550012 0x1e00280010006 0x3ac467400b806e 0x5c01c80210026))) (q (q (w 0x194401983ad078e 0x181c33980530246 0xd6c2fe83450ba6 0xa0409e853b13ba) (w 0x113422a845b0e76 0x2c27782190c32 0x1cfc388873d096a 0x40038015000a)) (q (w 0x160048003003e 0x400280dd006d 0x1d12000c0070012 0x240018001043e) (w 0x0 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1.H3 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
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
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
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
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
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
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  intro h12 h15 h28 h44 h58 h59 h64 h76 h78 h79 h91 h100 h114 h123 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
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
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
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
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u124 := (R u123 (R u121 (R u91 Z3029 91) 121) 123)
  have u127 := (R u123 (R u121 (R u91 Z3038 91) 121) 123)
  have u115 := (R u123 (R u121 (R u91 Z3040 91) 121) 123)
  have u107 := (R u123 (R u121 (R u91 Z3041 91) 121) 123)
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
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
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
  have good : Claims4 f s2612747 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1195,(R u37 Z2278 37),Z3668⟩,⟨(R (R Z298 u69 69) u78 78),Z1506,Z2482,(R (R Z3958 u78 78) u124 124)⟩,⟨(R (R Z639 u5 5) u15 15),(R u101 (R u65 Z1692 65) 101),Z2842,Z4070⟩,⟨Z1001,(R u37 Z1972 37),Z3322,(R Z4160 u127 127)⟩⟩,⟨⟨(R u1 Z37 1),Z1221,Z2341,Z3757⟩,⟨Z404,Z1527,Z2607,(R Z3998 u107 107)⟩,⟨Z777,Z1785,Z2906,Z4091⟩,⟨(R u21 Z1046 21),Z2020,Z3469,(R u21 Z1046 21)⟩⟩,⟨⟨Z88,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2367,Z3868⟩,⟨(R u12 Z463 12),(R u91 Z1584 91),Z2700,(R Z4016 u127 127)⟩,⟨Z830,(R u37 Z1879 37),(R u57 Z3117 57),Z4119⟩,⟨(R u21 Z1083 21),Z2051,Z3521,(R u21 Z1083 21)⟩⟩,⟨⟨Z141,(R u91 Z1425 91),(R u79 Z2412 79),Z3916⟩,⟨(R (R Z507 u76 76) u78 78),Z1645,(R u114 Z2792 114),Z4036⟩,⟨(R u114 Z925 114),(R u37 Z1911 37),(R (R (R Z3232 u59 59) u64 64) u191 191),Z4137⟩,⟨(R u21 Z1142 21),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3610,(R u21 Z1142 21)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1200,(R u37 Z2291 37),Z3691⟩,⟨Z336,Z1512,Z2486,Z3982⟩,⟨Z684,(R Z1734 u36 36),Z2862,Z4075⟩,⟨(R (R Z1015 u28 28) u148 148),(R u101 Z1986 101),Z3327,(R Z4164 u127 127)⟩⟩,⟨⟨(R u1 Z42 1),Z1225,Z2345,Z3810⟩,⟨(R u1 Z414 1),Z1539,(R (R Z2616 u59 59) u179 179),(R Z4004 u115 115)⟩,⟨Z791,(R (R Z1817 u107 107) u115 115),Z2910,Z4095⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2027,Z3489,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R u1 Z100 1),Z1328,(R Z2379 u78 78),Z3900⟩,⟨(R u12 Z471 12),(R u91 (R u79 Z1596 79) 91),(R u37 (R u21 Z2720 21) 37),Z4021⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1890 101),(R (R (R Z3179 u58 58) u64 64) u190 190),(R Z4123 u127 127)⟩,⟨(R u85 Z1104 85),(R u100 Z2056 100),Z3545,(R u85 Z1104 85)⟩⟩,⟨⟨(R u12 Z155 12),(R u21 Z1452 21),Z2437,(R Z3943 u78 78)⟩,⟨(R (R Z538 u15 15) u27 27),Z1650,(R u114 Z2797 114),Z4041⟩,⟨Z936,(R u101 Z1934 101),Z3304,(R Z4148 u115 115)⟩,⟨(R u85 Z1159 85),(R (R Z2167 u105 105) u122 122),Z3632,(R u85 Z1159 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1205,Z2329,Z3742⟩,⟨Z353,Z1516,(R u114 Z2586 114),Z3988⟩,⟨(R Z694 u142 142),(R u100 Z1751 100),(R (R Z2880 u64 64) u184 184),Z4081⟩,⟨Z1027,(R u101 Z1996 101),Z3359,Z1027⟩⟩,⟨⟨(R u65 Z62 65),Z1229,Z2349,Z3817⟩,⟨(R Z429 u137 137),(R Z1551 u78 78),Z2652,Z4008⟩,⟨(R u12 Z795 12),(R u100 Z1866 100),(R u57 Z2925 57),Z4099⟩,⟨(R u85 Z1066 85),(R u100 Z2042 100),Z3496,(R u85 Z1066 85)⟩⟩,⟨⟨(R u65 Z116 65),(R (R Z1337 u89 89) u122 122),Z2385,Z3907⟩,⟨(R u12 Z475 12),Z1614,Z2767,(R Z4027 u115 115)⟩,⟨Z894,(R u101 Z1896 101),Z3198,(R Z4128 u107 107)⟩,⟨(R u85 Z1108 85),(R u57 Z2074 57),Z3557,(R u85 Z1108 85)⟩⟩,⟨⟨(R u100 Z177 100),(R Z1470 u157 157),(R (R (R Z2456 u44 44) u64 64) u176 176),(R Z3948 u78 78)⟩,⟨(R u12 Z567 12),Z1656,Z2812,Z4046⟩,⟨(R Z962 u27 27),Z1957,(R (R Z3311 u124 124) u127 127),(R Z4152 u115 115)⟩,⟨(R u85 Z1170 85),Z2188,Z3644,(R u85 Z1170 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1216,Z2335,Z3749⟩,⟨(R Z379 u136 136),Z1520,(R (R u114 (R Z2591 u113 113) 114) u122 122),Z3992⟩,⟨(R u79 Z772 79),(R u114 Z1755 114),Z2888,Z4085⟩,⟨Z1039,(R u101 Z2000 101),Z3428,Z1039⟩⟩,⟨⟨(R u65 Z66 65),(R u57 Z1245 57),Z2356,Z3824⟩,⟨(R (R Z455 u89 89) u105 105),(R (R Z1574 u15 15) u27 27),(R u114 (R u100 Z2685 100) 114),(R Z4012 u124 124)⟩,⟨(R u79 Z811 79),(R u100 Z1870 100),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R Z4114 u107 107)⟩,⟨(R u21 Z1077 21),Z2046,Z3505,(R u21 Z1077 21)⟩⟩,⟨⟨(R u65 Z126 65),(R u123 (R u91 Z1387 91) 123),Z2394,Z3912⟩,⟨Z484,(R (R (R Z1631 u28 28) u64 64) u160 160),(R Z2776 u50 50),(R Z4031 u124 124)⟩,⟨(R Z908 u50 50),(R u37 Z1906 37),(R (R Z3209 u122 122) u125 125),(R (R Z4132 u107 107) u127 127)⟩,⟨(R u21 Z1130 21),Z2135,Z3602,(R u21 Z1130 21)⟩⟩,⟨⟨(R Z188 u76 76),Z1500,(R (R (R Z2461 u44 44) u64 64) u176 176),(R (R Z3954 u78 78) u115 115)⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R u37 (R u1 Z1666 1) 37),Z2823,Z4065⟩,⟨(R Z985 u115 115),(R u37 Z1961 37),Z3317,(R Z4156 u124 124)⟩,⟨Z1189,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3661,Z1189⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1196,(R u37 Z2281 37),Z3670⟩,⟨(R u79 Z331 79),Z1507,Z2483,(R Z3959 u78 78)⟩,⟨(R (R Z640 u5 5) u15 15),(R u101 (R u65 Z1698 65) 101),(R (R Z2854 u115 115) u127 127),(R Z4072 u115 115)⟩,⟨(R (R Z1011 u28 28) u148 148),(R u37 Z1974 37),Z3323,(R Z4161 u127 127)⟩⟩,⟨⟨(R u1 Z38 1),Z1222,Z2342,Z3769⟩,⟨Z405,Z1530,Z2610,Z3999⟩,⟨(R u12 Z788 12),(R Z1787 u36 36),Z2907,Z4092⟩,⟨(R u21 Z1048 21),Z2021,Z3473,(R u21 Z1048 21)⟩⟩,⟨⟨(R u1 Z90 1),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2369,(R Z3896 u78 78)⟩,⟨Z465,(R u91 (R u79 Z1585 79) 91),(R u37 (R u21 Z2710 21) 37),Z4017⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1885 37),(R u57 Z3118 57),Z4120⟩,⟨(R u21 Z1085 21),Z2052,Z3522,(R u21 Z1085 21)⟩⟩,⟨⟨(R u12 Z146 12),Z1431,(R u79 Z2417 79),(R Z3917 u127 127)⟩,⟨Z512,Z1647,Z2794,Z4037⟩,⟨(R u114 Z927 114),(R u37 Z1913 37),(R (R (R Z3233 u59 59) u64 64) u191 191),(R Z4138 u124 124)⟩,⟨(R u21 Z1144 21),Z2156,Z3611,(R u21 Z1144 21)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1201,(R Z2299 u173 173),Z3692⟩,⟨(R u79 Z343 79),Z1513,Z2487,Z3983⟩,⟨Z687,(R (R Z1735 u36 36) u50 50),Z2863,(R Z4076 u124 124)⟩,⟨Z1016,(R u101 Z1987 101),Z3328,(R Z4165 u124 124)⟩⟩,⟨⟨(R u1 Z43 1),Z1226,Z2346,Z3811⟩,⟨(R u1 Z417 1),Z1541,(R (R Z2618 u59 59) u179 179),Z4005⟩,⟨Z792,(R u100 Z1852 100),Z2911,Z4096⟩,⟨(R u85 Z1060 85),Z2031,Z3491,(R u85 Z1060 85)⟩⟩,⟨⟨(R u1 Z102 1),Z1331,(R Z2380 u78 78),Z3901⟩,⟨(R u12 Z472 12),Z1606,(R u101 (R u85 Z2736 85) 101),Z4023⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1892 101),(R (R (R Z3180 u58 58) u64 64) u190 190),(R Z4124 u107 107)⟩,⟨(R u85 Z1105 85),Z2057,Z3546,(R u85 Z1105 85)⟩⟩,⟨⟨(R u12 Z158 12),(R u21 Z1458 21),Z2439,(R Z3944 u78 78)⟩,⟨(R u91 (R u79 Z550 79) 91),Z1653,Z2803,(R Z4043 u115 115)⟩,⟨Z943,(R u101 Z1937 101),Z3305,(R Z4149 u115 115)⟩,⟨(R u85 Z1166 85),(R (R Z2168 u105 105) u122 122),Z3635,(R u85 Z1166 85)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1213,Z2330,Z3743⟩,⟨Z372,Z1517,(R (R u114 (R Z2588 u113 113) 114) u122 122),Z3989⟩,⟨(R Z697 u142 142),(R u114 (R u100 Z1752 100) 114),(R (R Z2881 u64 64) u184 184),Z4082⟩,⟨Z1029,(R u101 Z1997 101),Z3375,Z1029⟩⟩,⟨⟨(R u65 Z63 65),Z1230,Z2351,Z3820⟩,⟨(R u65 Z434 65),Z1553,Z2654,Z4009⟩,⟨(R u12 Z796 12),(R u100 Z1867 100),(R u57 Z2926 57),Z4100⟩,⟨(R u85 Z1068 85),(R u100 Z2043 100),Z3500,(R u85 Z1068 85)⟩⟩,⟨⟨(R u65 Z117 65),(R (R Z1338 u89 89) u122 122),Z2387,(R Z3908 u107 107)⟩,⟨Z476,Z1620,Z2768,Z4028⟩,⟨Z897,(R u101 Z1898 101),(R (R Z3205 u122 122) u125 125),(R Z4129 u107 107)⟩,⟨(R u85 Z1109 85),(R u57 Z2076 57),Z3559,(R u85 Z1109 85)⟩⟩,⟨⟨(R u100 Z180 100),(R u85 Z1475 85),(R (R Z2457 u44 44) u176 176),(R Z3950 u78 78)⟩,⟨(R u12 Z570 12),Z1657,Z2813,(R Z4047 u124 124)⟩,⟨(R u91 Z967 91),Z1958,(R (R Z3312 u124 124) u127 127),(R (R Z4153 u115 115) u127 127)⟩,⟨Z1180,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3645,Z1180⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1217,Z2336,Z3752⟩,⟨Z400,Z1521,(R (R u114 (R Z2592 u113 113) 114) u122 122),Z3995⟩,⟨(R u79 Z773 79),(R u114 Z1758 114),Z2899,Z4086⟩,⟨Z1040,Z2009,Z3430,Z1040⟩⟩,⟨⟨(R u65 Z67 65),(R Z1256 u27 27),Z2358,Z3825⟩,⟨Z459,(R (R Z1579 u15 15) u27 27),(R u114 Z2686 114),Z4013⟩,⟨(R u79 Z812 79),(R u37 Z1873 37),(R u57 Z3106 57),Z4115⟩,⟨(R u21 Z1078 21),Z2047,Z3506,(R u21 Z1078 21)⟩⟩,⟨⟨(R u65 Z129 65),(R u91 (R Z1388 u89 89) 91),Z2399,Z3913⟩,⟨Z495,(R (R (R Z1632 u28 28) u64 64) u160 160),(R Z2778 u50 50),Z4032⟩,⟨Z920,(R u37 Z1907 37),(R Z3210 u122 122),(R Z4134 u115 115)⟩,⟨(R u21 Z1131 21),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3603,(R u21 Z1131 21)⟩⟩,⟨⟨Z258,Z1501,Z2464,(R Z3955 u78 78)⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R u37 (R u1 Z1672 1) 37),Z2824,Z4066⟩,⟨Z989,(R u37 Z1969 37),Z3318,(R Z4157 u124 124)⟩,⟨Z1190,(R u100 Z2260 100),Z3663,Z1190⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z1197,(R u37 Z2284 37),Z3689⟩,⟨(R u79 Z334 79),Z1510,Z2484,(R (R Z3960 u78 78) u127 127)⟩,⟨(R (R Z644 u5 5) u15 15),Z1712,(R (R Z2858 u115 115) u127 127),Z4073⟩,⟨(R (R Z1013 u28 28) u148 148),(R Z1983 u167 167),Z3325,(R Z4162 u124 124)⟩⟩,⟨⟨(R u1 Z39 1),Z1223,Z2343,Z3773⟩,⟨Z406,Z1533,Z2613,Z4000⟩,⟨(R u12 Z789 12),(R Z1788 u36 36),Z2908,Z4093⟩,⟨(R u21 Z1052 21),Z2025,Z3475,(R u21 Z1052 21)⟩⟩,⟨⟨(R u1 Z91 1),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2372,Z3898⟩,⟨Z469,(R u79 Z1587 79),(R u37 (R u21 Z2716 21) 37),Z4019⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 (R Z1888 u5 5) 37),Z3158,(R Z4121 u124 124)⟩,⟨(R Z1102 u150 150),(R u100 Z2054 100),Z3524,(R Z1102 u150 150)⟩⟩,⟨⟨(R u12 Z149 12),(R (R Z1446 u76 76) u124 124),(R (R Z2429 u107 107) u127 127),(R Z3941 u78 78)⟩,⟨(R u12 Z516 12),Z1648,Z2795,Z4039⟩,⟨(R u114 Z929 114),(R u37 Z1914 37),(R (R (R Z3234 u59 59) u64 64) u191 191),Z4139⟩,⟨(R u85 Z1156 85),(R (R Z2164 u105 105) u122 122),Z3612,(R u85 Z1156 85)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1202,(R u101 Z2317 101),Z3694⟩,⟨(R u79 Z346 79),Z1514,(R Z2511 u50 50),Z3984⟩,⟨Z690,(R u100 Z1749 100),Z2869,Z4077⟩,⟨Z1018,(R u101 Z1988 101),Z3351,(R (R Z4166 u124 124) u127 127)⟩⟩,⟨⟨(R u1 Z44 1),Z1227,Z2347,Z3813⟩,⟨(R u1 Z420 1),Z1544,(R (R Z2619 u59 59) u179 179),Z4006⟩,⟨Z793,(R u100 Z1862 100),(R u57 Z2923 57),(R Z4097 u124 124)⟩,⟨(R u85 Z1061 85),(R Z2033 u36 36),Z3493,(R u85 Z1061 85)⟩⟩,⟨⟨(R u1 Z103 1),(R Z1335 u89 89),Z2382,Z3903⟩,⟨(R u12 Z473 12),Z1608,(R u101 (R u85 Z2742 85) 101),(R Z4024 u107 107)⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1894 101),(R (R (R Z3181 u58 58) u64 64) u190 190),(R (R Z4126 u107 107) u115 115)⟩,⟨(R u85 Z1106 85),(R u57 Z2067 57),Z3547,(R u85 Z1106 85)⟩⟩,⟨⟨(R Z164 u36 36),(R u21 Z1461 21),Z2444,(R Z3946 u78 78)⟩,⟨(R u91 (R u79 Z555 79) 91),Z1654,Z2806,Z4044⟩,⟨Z946,(R u101 Z1939 101),Z3306,(R Z4150 u115 115)⟩,⟨(R u85 Z1167 85),(R Z2169 u122 122),Z3639,(R u85 Z1167 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1214,Z2332,Z3746⟩,⟨Z373,Z1518,(R (R u114 (R Z2589 u113 113) 114) u122 122),Z3990⟩,⟨(R u79 Z751 79),(R u100 Z1753 100),(R (R Z2884 u64 64) u184 184),(R Z4083 u107 107)⟩,⟨Z1036,(R u101 Z1998 101),Z3417,Z1036⟩⟩,⟨⟨(R u65 Z64 65),Z1231,Z2353,Z3821⟩,⟨(R u65 Z437 65),Z1557,Z2656,Z4010⟩,⟨Z797,(R u100 Z1868 100),(R u57 Z2927 57),(R Z4101 u127 127)⟩,⟨(R u85 Z1073 85),(R u100 Z2044 100),Z3501,(R u85 Z1073 85)⟩⟩,⟨⟨(R u65 Z118 65),(R (R Z1339 u89 89) u122 122),Z2388,Z3909⟩,⟨Z478,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2773,Z4029⟩,⟨Z900,(R u101 Z1901 101),(R (R Z3206 u122 122) u125 125),(R (R Z4130 u107 107) u124 124)⟩,⟨(R u85 Z1110 85),(R u57 Z2080 57),Z3560,(R u85 Z1110 85)⟩⟩,⟨⟨(R u100 Z183 100),(R u85 Z1481 85),(R (R (R Z2458 u44 44) u64 64) u176 176),(R (R Z3951 u78 78) u107 107)⟩,⟨(R u12 Z576 12),Z1658,Z2814,Z4048⟩,⟨(R u91 Z970 91),(R u37 Z1959 37),(R (R Z3313 u124 124) u127 127),Z4154⟩,⟨Z1182,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3649,Z1182⟩⟩⟩,⟨⟨⟨Z35,Z1218,Z2339,Z3753⟩,⟨Z401,Z1524,Z2600,Z3996⟩,⟨(R u79 Z774 79),Z1765,Z2901,(R Z4089 u115 115)⟩,⟨Z1041,Z2011,Z3441,Z1041⟩⟩,⟨⟨(R u65 Z69 65),Z1288,Z2361,Z3854⟩,⟨(R u12 Z460 12),(R u91 Z1580 91),(R u114 (R u100 Z2689 100) 114),Z4014⟩,⟨(R u79 Z813 79),(R u37 Z1875 37),(R u57 Z3111 57),(R Z4117 u115 115)⟩,⟨(R u21 Z1080 21),(R u100 Z2048 100),Z3517,(R u21 Z1080 21)⟩⟩,⟨⟨(R u65 Z130 65),(R u91 Z1421 91),(R Z2404 u15 15),Z3914⟩,⟨Z505,Z1635,(R u114 Z2790 114),(R Z4033 u127 127)⟩,⟨Z923,(R u37 Z1908 37),Z3227,Z4135⟩,⟨(R u21 Z1133 21),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3604,(R u21 Z1133 21)⟩⟩,⟨⟨Z262,Z1503,Z2467,(R Z3956 u78 78)⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R u37 (R u1 Z1677 1) 37),Z2829,Z4068⟩,⟨Z990,(R u37 Z1970 37),Z3319,Z4158⟩,⟨Z1191,(R (R (R Z2272 u76 76) u107 107) u124 124),Z3665,Z1191⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1199,(R u37 Z2287 37),Z3690⟩,⟨(R u79 Z335 79),Z1511,Z2485,Z3981⟩,⟨(R u79 Z656 79),Z1730,Z2859,Z4074⟩,⟨(R (R Z1014 u28 28) u148 148),(R u101 Z1985 101),Z3326,Z4163⟩⟩,⟨⟨(R u1 Z40 1),Z1224,Z2344,Z3774⟩,⟨(R u1 Z408 1),Z1537,(R (R Z2615 u59 59) u179 179),(R Z4003 u115 115)⟩,⟨(R u12 Z790 12),(R u100 Z1798 100),Z2909,Z4094⟩,⟨(R u21 Z1057 21),Z2026,Z3488,(R u21 Z1057 21)⟩⟩,⟨⟨(R u1 Z92 1),(R (R (R Z1314 u28 28) u58 58) u154 154),(R Z2377 u78 78),Z3899⟩,⟨(R u12 Z470 12),(R u91 (R u79 Z1591 79) 91),(R u37 (R u21 Z2719 21) 37),Z4020⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1889 101),Z3178,Z4122⟩,⟨(R u85 Z1103 85),(R u100 Z2055 100),Z3525,(R u85 Z1103 85)⟩⟩,⟨⟨(R u12 Z152 12),(R u21 Z1449 21),Z2435,(R Z3942 u78 78)⟩,⟨(R u12 Z521 12),Z1649,(R u114 Z2796 114),(R Z4040 u107 107)⟩,⟨Z930,(R u101 Z1933 101),(R (R (R Z3236 u59 59) u64 64) u191 191),(R Z4140 u127 127)⟩,⟨(R u85 Z1157 85),(R (R Z2166 u105 105) u122 122),Z3613,(R u85 Z1157 85)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1203,(R (R Z2325 u105 105) u125 125),Z3696⟩,⟨(R Z349 u69 69),Z1515,(R u114 Z2580 114),Z3987⟩,⟨(R Z692 u142 142),(R u114 (R u100 Z1750 100) 114),Z2875,(R Z4078 u127 127)⟩,⟨Z1022,(R u101 Z1995 101),Z3352,(R Z4167 u127 127)⟩⟩,⟨⟨(R u1 Z45 1),Z1228,Z2348,Z3816⟩,⟨(R u1 Z421 1),(R Z1550 u78 78),Z2647,Z4007⟩,⟨(R u12 Z794 12),(R u100 Z1865 100),(R u57 Z2924 57),(R Z4098 u124 124)⟩,⟨(R u85 Z1064 85),(R Z2034 u36 36),Z3495,(R u85 Z1064 85)⟩⟩,⟨⟨(R u1 Z104 1),(R (R Z1336 u89 89) u122 122),Z2383,Z3905⟩,⟨(R u12 Z474 12),Z1609,Z2753,Z4025⟩,⟨Z883,(R u101 Z1895 101),(R (R (R Z3184 u58 58) u64 64) u190 190),(R Z4127 u107 107)⟩,⟨(R u85 Z1107 85),(R u57 Z2070 57),Z3553,(R u85 Z1107 85)⟩⟩,⟨⟨(R u100 Z174 100),(R u21 Z1462 21),Z2450,(R Z3947 u78 78)⟩,⟨(R u12 Z566 12),Z1655,Z2811,Z4045⟩,⟨(R Z957 u27 27),(R u101 Z1940 101),Z3310,(R (R Z4151 u115 115) u124 124)⟩,⟨(R u85 Z1168 85),Z2181,Z3641,(R u85 Z1168 85)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1215,Z2333,Z3747⟩,⟨(R Z378 u136 136),Z1519,(R u114 (R Z2590 u113 113) 114),Z3991⟩,⟨(R u79 Z771 79),(R u114 (R u100 Z1754 100) 114),(R (R Z2885 u64 64) u184 184),(R Z4084 u107 107)⟩,⟨Z1037,(R u101 Z1999 101),Z3427,Z1037⟩⟩,⟨⟨(R u65 Z65 65),(R u57 Z1242 57),Z2354,Z3823⟩,⟨(R u65 Z443 65),Z1562,Z2665,(R Z4011 u124 124)⟩,⟨(R Z801 u15 15),(R u100 Z1869 100),(R u57 Z2928 57),(R Z4102 u127 127)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2045,Z3503,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨(R u65 Z125 65),(R u123 (R u91 Z1377 91) 123),Z2390,(R Z3911 u115 115)⟩,⟨Z479,(R (R (R Z1629 u28 28) u64 64) u160 160),(R Z2774 u50 50),Z4030⟩,⟨(R Z906 u50 50),(R u101 (R Z1904 u69 69) 101),(R (R Z3207 u122 122) u125 125),(R Z4131 u107 107)⟩,⟨Z1129,Z2117,Z3598,Z1129⟩⟩,⟨⟨(R u100 Z186 100),(R (R Z1496 u89 89) u125 125),(R (R (R Z2460 u44 44) u64 64) u176 176),(R Z3952 u78 78)⟩,⟨(R (R (R u12 Z586 12) u28 28) u140 140),Z1659,Z2815,(R Z4049 u127 127)⟩,⟨(R u91 Z979 91),(R u37 Z1960 37),(R (R Z3315 u124 124) u127 127),Z4155⟩,⟨Z1187,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3651,Z1187⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1219,Z2340,Z3756⟩,⟨Z403,Z1525,Z2606,(R Z3997 u107 107)⟩,⟨(R u79 Z775 79),Z1782,Z2903,(R Z4090 u115 115)⟩,⟨(R u21 Z1044 21),Z2019,Z3447,(R u21 Z1044 21)⟩⟩,⟨⟨(R u65 Z71 65),Z1305,Z2366,Z3866⟩,⟨(R u12 Z462 12),(R u79 Z1582 79),(R u100 Z2692 100),(R Z4015 u127 127)⟩,⟨Z823,(R u37 Z1876 37),(R u57 Z3112 57),Z4118⟩,⟨(R u21 Z1081 21),(R u100 Z2049 100),Z3519,(R u21 Z1081 21)⟩⟩,⟨⟨Z139,(R u91 Z1422 91),(R Z2406 u15 15),(R Z3915 u124 124)⟩,⟨(R (R Z506 u76 76) u78 78),Z1643,(R u114 Z2791 114),Z4035⟩,⟨(R u114 Z924 114),(R u37 Z1910 37),Z3231,Z4136⟩,⟨(R u21 Z1140 21),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3608,(R u21 Z1140 21)⟩⟩,⟨⟨(R Z270 u5 5),Z1504,Z2477,(R Z3957 u78 78)⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R u37 (R u1 Z1678 1) 37),Z2830,(R Z4069 u107 107)⟩,⟨Z992,(R u37 Z1971 37),Z3321,Z4159⟩,⟨Z1193,Z2276,Z3666,Z1193⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
