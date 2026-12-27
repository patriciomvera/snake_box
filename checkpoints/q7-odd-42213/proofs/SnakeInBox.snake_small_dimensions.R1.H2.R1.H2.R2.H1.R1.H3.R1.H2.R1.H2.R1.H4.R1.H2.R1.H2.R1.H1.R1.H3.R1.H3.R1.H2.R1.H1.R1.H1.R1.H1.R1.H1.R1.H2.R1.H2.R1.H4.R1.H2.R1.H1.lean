import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1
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
private def s2506713 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 426012) (lf 57349) (lf 57349)) (lf 15906218149) (lf 123709085573321) (lf 132507192058063)) (node (node (lf 9887797121270329483268) (lf 876596) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 8254890043) (lf 9076798001593970114710) (lf 114248139091603012690067514)) (node (node (lf 14429642899) (lf 15772467302) (lf 14429642899) (lf 14429642899)) (lf 14295801989) (lf 53332690034775) (lf 3244301)) (node (lf 94569074278532) (lf 1794243) (lf 61029808136231) (lf 3260743))) (node (node (node (lf 2483101701) (lf 426019) (lf 2483101701) (lf 2483101701)) (lf 12819226791) (lf 8265082710607389065360) (lf 62129722499121)) (node (node (lf 2951623176328392572936) (lf 16912449590) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 68723570810925) (lf 6376087635) (lf 68726725247036)) (node (node (lf 1270064574820999186) (lf 16912449656) (lf 1270064574820999186) (lf 1270064574820999186)) (lf 127007486189767) (lf 140202833862863) (lf 3211553)) (node (lf 126455515504802) (lf 14027432077) (lf 66527500755017) (lf 3277149))) (node (node (node (lf 1543577607) (lf 1925155) (lf 1543577607) (lf 1543577607)) (lf 11879702673) (lf 46734814781461) (lf 1007667)) (node (node (lf 1812127763) (lf 126457259802696) (lf 1812127763) (lf 1812127763)) (lf 17114325179) (lf 68725987057755) (lf 69827176546366)) (node (lf 33537050976269) (lf 44535120437257) (lf 53332622934096) (lf 3162411)) (node (lf 483373) (lf 6375989263) (lf 1007723) (lf 3342701))) (node (node (node (lf 1122313) (lf 14362001448) (lf 1122313) (lf 1122313)) (lf 29140480991253) (lf 1761367) (lf 1859795)) (node (node (lf 29139004465157) (lf 123159664394326) (lf 29139004465157) (lf 29139004465157)) (lf 1728707) (lf 105181121531399715726917660) (lf 17249050865)) (node (lf 1335331) (lf 8560262138234951729288) (lf 1892579) (lf 3162431)) (node (lf 1053944579064430754) (lf 62127843434569) (lf 132507057627309) (lf 9664004112)))) (node (node (node (node (lf 1106053) (lf 14227767324) (lf 1106053) (lf 1106053)) (lf 1433647) (lf 123709085573265) (lf 132507191861423)) (node (node (lf 9731956871) (lf 16912449588) (lf 9731956871) (lf 9731956871)) (lf 8254873627) (lf 123709622509769) (lf 17114816731)) (node (node (lf 14429642899) (lf 139653412798566) (lf 14429642899) (lf 14429642899)) (lf 56630151028807) (lf 69825498701903) (lf 3227925)) (node (lf 56628003282983) (lf 5436448837) (lf 495453140528185382) (lf 3195211))) (node (node (node (lf 4630814725) (lf 1597475) (lf 4630814725) (lf 4630814725)) (lf 16040583343) (lf 5839167571) (lf 508967238012370992)) (node (node (lf 114910844559501) (lf 14362894422) (lf 114910844559501) (lf 114910844559501)) (lf 11658900734477227884572) (lf 4501428942933745877018) (lf 139104127525053)) (node (lf 14698111123) (lf 127007083520135) (lf 14967070935) (lf 3326241)) (node (lf 26940786663433) (lf 15906611405) (lf 66528037642281) (lf 3293535))) (node (node (node (lf 4764917767) (lf 16107462768) (lf 4764917767) (lf 4764917767)) (lf 16174686381) (lf 46734747664404) (lf 67076786634802)) (node (node (lf 10134659219) (lf 13422755912) (lf 10134659219) (lf 10134659219)) (lf 17114325179) (lf 68725718605853) (lf 9445881521099734106302)) (node (lf 3394471141484863324172) (lf 468418346611146760) (lf 53332488618016) (lf 3309867)) (node (lf 483363) (lf 14966989007) (lf 2056427) (lf 3285391))) (node (node (node (lf 40133315338245) (lf 1925160) (lf 40133315338245) (lf 40133315338245)) (lf 29140413874196) (lf 52232641372183) (lf 16980549845)) (node (node (lf 10182836931262867980292) (lf 131955757547606) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 42336097181701) (lf 139103053766869) (lf 3162371)) (node (lf 811043) (lf 745549) (lf 15637979301) (lf 3309887)) (node (lf 3288702989) (lf 62127843418185) (lf 1957999) (lf 109960827043856)))) (node (node (node (node (lf 1204359) (lf 876572) (lf 1204359) (lf 1204359)) (lf 4228243495) (lf 114912724066449) (lf 9372026984762366017742)) (node (node (lf 13892722831) (lf 14227767350) (lf 13892722831) (lf 13892722831)) (lf 12550824091) (lf 15101272277) (lf 68727732019293)) (node (node (lf 1237129) (lf 1925240) (lf 1237129) (lf 1237129)) (lf 56629748359175) (lf 12913288357932669026382) (lf 3227927)) (node (lf 30239724199943) (lf 7315497029) (lf 8781695141208057757862) (lf 3342667))) (node (node (node (lf 13221568645) (lf 14227767331) (lf 13221568645) (lf 13221568645)) (lf 26941189333009) (lf 5839151123) (lf 9445818464107210014928)) (node (node (lf 936845489248256140) (lf 1925315) (lf 936845489248256140) (lf 936845489248256140)) (lf 1564735) (lf 14832853147) (lf 9445872513899808129212)) (node (lf 33537319477275) (lf 7896134315035445444742) (lf 17114587351) (lf 3260709)) (node (lf 57727112224777) (lf 1695823) (lf 15638257865) (lf 3195235))) (node (node (node (lf 11208302727) (lf 16912769148) (lf 11208302727) (lf 11208302727)) (lf 3691421747) (lf 121510599237829) (lf 2007251)) (node (node (lf 12013723795) (lf 123159530176596) (lf 12013723795) (lf 12013723795)) (lf 1564849) (lf 68725987057741) (lf 9408965512754617893054)) (node (lf 122058542629014) (lf 128107132035271) (lf 9445746397716005191888) (lf 3244337)) (node (lf 1417379) (lf 16040714439) (lf 62129722466349) (lf 3162491))) (node (node (node (lf 9740205138888510980100) (lf 17046683688) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 30239992635415) (lf 51682885550102) (lf 16577781975)) (node (node (lf 14295408773) (lf 126458870415456) (lf 14295408773) (lf 14295408773)) (lf 117111747322053) (lf 139103053717709) (lf 3252619)) (node (lf 1859747) (lf 1486246157188972620) (lf 1062977070576468132) (lf 3195205)) (node (lf 7315234853) (lf 62128917192777) (lf 69826572574799) (lf 15771762704)))) (node (node (node (node (lf 1597587) (lf 16912449564) (lf 1597587) (lf 1597587)) (lf 7449600047) (lf 132506252353737) (lf 1974385)) (node (node (lf 13892968591) (lf 876598) (lf 13892968591) (lf 13892968591)) (lf 33539064504349) (lf 1794139) (lf 68727664902236)) (node (node (lf 118757323341960) (lf 17047576702) (lf 118757323341960) (lf 118757323341960)) (lf 12027664488512367419398) (lf 15101321435) (lf 3277083)) (node (lf 88859811084653856798556166) (lf 3984911095072614285324) (lf 1908841) (lf 3342673))) (node (node (node (lf 11074183301) (lf 15033172003) (lf 11074183301) (lf 11074183301)) (lf 62125695672361) (lf 14295916691) (lf 9445818464106941382832)) (node (node (lf 1543675923) (lf 17047249022) (lf 1543675923) (lf 1543675923)) (lf 1432213954964701238) (lf 16846119067) (lf 69827243663455)) (node (lf 33537319477269) (lf 44535120453701) (lf 53332690051153) (lf 3227943)) (node (lf 468400752277372936) (lf 6375989319) (lf 1925227) (lf 3178861))) (node (node (node (lf 11208417415) (lf 442408) (lf 11208417415) (lf 11208417415)) (lf 3691405331) (lf 9003002018649834406036) (lf 2023635)) (node (node (lf 1220629) (lf 131955623329876) (lf 1220629) (lf 1220629)) (lf 2105521) (lf 51132995575837) (lf 141304358904033)) (node (lf 53328528777233) (lf 128107668906121) (lf 1153045214564909264) (lf 3244349)) (node (lf 1532079) (lf 16040714383) (lf 16175177933) (lf 3309947))) (node (node (node (lf 9731907717) (lf 14227767348) (lf 9731907717) (lf 9731907717)) (lf 30239925518358) (lf 8191327264458147414166) (lf 8389615675)) (node (node (lf 47832446984199) (lf 15033368672) (lf 47832446984199) (lf 47832446984199)) (lf 117111478853765) (lf 1135030266232520908) (lf 3350935)) (node (lf 29139809902597) (lf 1925325) (lf 1892455) (lf 3342661)) (node (lf 11879686285) (lf 101553901350691461298487368) (lf 110620845065368920025317422) (lf 139647641436176))))) (node (node (node (node (node (lf 155653) (lf 442396) (lf 155653) (lf 155653)) (lf 12684992653) (lf 132505178595529) (lf 132507192058031)) (node (node (lf 9887797121271134789636) (lf 1925172) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 4228341811) (lf 123709622509781) (lf 17114833147)) (node (node (lf 1237127) (lf 131956831289446) (lf 1237127) (lf 1237127)) (lf 7822338331541218279556) (lf 69825498701915) (lf 3211535)) (node (lf 1368103) (lf 1925339) (lf 495453140528414790) (lf 3293511))) (node (node (node (lf 4630585349) (lf 1335348) (lf 4630585349) (lf 4630585349)) (lf 11745419407) (lf 8855378520966094717072) (lf 508967238281003088)) (node (node (lf 2951695233922430500872) (lf 17046683702) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 68723570810909) (lf 8255168603) (lf 141304224719037)) (node (node (lf 1270064576834273307) (lf 17046683768) (lf 1270064576834273307) (lf 1270064576834273307)) (lf 113812943986823) (lf 15101321423) (lf 3244321)) (node (lf 26940786663461) (lf 14832738501) (lf 66527500754985) (lf 3342685))) (node (node (node (lf 2617319431) (lf 1335403) (lf 2617319431) (lf 2617319431)) (lf 16174686383) (lf 51132995510293) (lf 811091)) (node (node (lf 3422740499) (lf 13422649416) (lf 3422740499) (lf 3422740499)) (lf 1564847) (lf 53332555816989) (lf 69827176415294)) (node (lf 51129237020685) (lf 468418346611163204) (lf 436900847076114464) (lf 3195179)) (node (lf 876589) (lf 7449731087) (lf 1941739) (lf 3162479))) (node (node (node (lf 22541129293831) (lf 15033172008) (lf 22541129293831) (lf 22541129293831)) (lf 33538661720085) (lf 52232641470535) (lf 1728691)) (node (node (lf 46731190509573) (lf 126458199326806) (lf 46731190509573) (lf 46731190509573)) (lf 1859779) (lf 105181121517887267174711324) (lf 17249050849)) (node (lf 303139) (lf 8560262142083443769480) (lf 15235326117) (lf 3211583)) (node (lf 1417261) (lf 62128917192783) (lf 16980484301) (lf 9664102416)))) (node (node (node (node (lf 1204357) (lf 14362001436) (lf 1204357) (lf 1204357)) (lf 3288719399) (lf 132505178595473) (lf 140203773452495)) (node (node (lf 96216999387271) (lf 17046683700) (lf 96216999387271) (lf 96216999387271)) (lf 4501284810151336230938) (lf 15101272279) (lf 17114816699)) (node (node (lf 14429642887) (lf 16107044971) (lf 14429642887) (lf 14429642887)) (lf 43435608825863) (lf 69825364451415) (lf 3277077)) (node (lf 30239321546759) (lf 6241787981) (lf 131407277777095) (lf 3244363))) (node (node (node (lf 9463472261) (lf 1597603) (lf 9463472261) (lf 9463472261)) (lf 16040452239) (lf 6107603027) (lf 508966138500743216)) (node (node (lf 792713258540826760) (lf 15033983072) (lf 792713258540826760) (lf 792713258540826760)) (lf 16980091067) (lf 14967087323) (lf 9445872513900345131228)) (node (lf 14698373275) (lf 127008023109831) (lf 17114587355) (lf 3178789)) (node (lf 57727649128487) (lf 14832738445) (lf 62129453998121) (lf 3318163))) (node (node (node (lf 4765048839) (lf 983075) (lf 4765048839) (lf 4765048839)) (lf 16174686353) (lf 50583239688212) (lf 2023669)) (node (node (lf 10403094675) (lf 138551887888456) (lf 10403094675) (lf 10403094675)) (lf 17114325167) (lf 53332555767885) (lf 9445881521099733975230)) (node (lf 14966546575) (lf 114912455614661) (lf 123710025212113) (lf 3326251)) (node (lf 876603) (lf 16040730831) (lf 1941613) (lf 3309935))) (node (node (node (lf 40134925950981) (lf 16107044904) (lf 40134925950981) (lf 40134925950981)) (lf 32988905898004) (lf 51682885648454) (lf 2007253)) (node (node (lf 10182981046450943836164) (lf 14362280022) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 46734143692805) (lf 123709890928845) (lf 3187075)) (node (lf 1351843) (lf 876621) (lf 15906414757) (lf 3326271)) (node (lf 7315267629) (lf 44535388905489) (lf 69826572574823) (lf 116557896908816)))) (node (node (node (node (lf 1335431) (lf 1925148) (lf 1335431) (lf 1335431)) (lf 3154436111) (lf 132506252353741) (lf 8855513644349823500462)) (node (node (lf 113811198713999) (lf 14362001462) (lf 113811198713999) (lf 113811198713999)) (lf 16845856923) (lf 14564368585) (lf 68727732019261)) (node (node (lf 1777815) (lf 16912449643) (lf 1777815) (lf 1777815)) (lf 56630687948871) (lf 12913288357382577635406) (lf 3277079)) (node (lf 56628540203047) (lf 5167947789) (lf 9076843046387410583718) (lf 3178833))) (node (node (node (lf 10000375941) (lf 14228414548) (lf 10000375941) (lf 10000375941)) (lf 62125695688745) (lf 12470404365078758055954) (lf 9445818464107210014896)) (node (node (lf 936845489248256136) (lf 16107724912) (lf 936845489248256136) (lf 936845489248256136)) (lf 69823216705591) (lf 16846151899) (lf 9335178535360133824700)) (node (lf 33537051025429) (lf 8486430125394151096454) (lf 17114587343) (lf 3309861)) (node (lf 216195324652584968) (lf 5436465223) (lf 132506789404873) (lf 3228003))) (node (node (node (lf 13355786375) (lf 17046683683) (lf 13355786375) (lf 13355786375)) (lf 3959857203) (lf 134705007239381) (lf 2007219)) (node (node (lf 12013756563) (lf 126458065109076) (lf 12013756563) (lf 12013756563)) (lf 2105535) (lf 53332555702301) (lf 141304359002353)) (node (lf 122058542629006) (lf 114912455614601) (lf 1013431976714764496) (lf 3326257)) (node (lf 1532077) (lf 13893165199) (lf 13429734148749316948012) (lf 3187075))) (node (node (node (lf 9731907719) (lf 442420) (lf 9731907719) (lf 9731907719)) (lf 34638307581975) (lf 423386199232135190) (lf 2056315)) (node (node (lf 116558232961156) (lf 15033262176) (lf 116558232961156) (lf 116558232961156)) (lf 13758963909) (lf 9298167940976811344076) (lf 3260675)) (node (lf 1351717) (lf 1695949) (lf 1099005867595432100) (lf 3227973)) (node (lf 4094009357) (lf 53331750363153) (lf 69826572574767) (lf 131951059927056)))) (node (node (node (node (lf 873787397950718084) (lf 17046683676) (lf 873787397950718084) (lf 873787397950718084)) (lf 4058562945784431820814) (lf 132505178546321) (lf 62129856946281)) (node (node (lf 927837190414786694) (lf 1925174) (lf 927837190414786694) (lf 927837190414786694)) (lf 68723570860085) (lf 6376104027) (lf 68727664902204)) (node (node (lf 1269787) (lf 16107110512) (lf 1269787) (lf 1269787)) (lf 12027736546106405347334) (lf 123710025162959) (lf 3293467)) (node (lf 88859811120685952352403462) (lf 14027432133) (lf 66528037642343) (lf 3227987))) (node (node (node (lf 13221798021) (lf 15033720928) (lf 13221798021) (lf 13221798021)) (lf 62125695639569) (lf 14698602707) (lf 9445818463007429755056)) (node (node (lf 1812111379) (lf 116561655005256) (lf 1812111379) (lf 1812111379)) (lf 1432213954964701230) (lf 9224371956933029675162) (lf 69827243532351)) (node (lf 51129505521685) (lf 57729259987013) (lf 53332690051105) (lf 3260711)) (node (lf 468400752277356552) (lf 7449731143) (lf 893035) (lf 3244397))) (node (node (node (lf 13355901063) (lf 1597480) (lf 13355901063) (lf 13355901063)) (lf 102266595197074) (lf 9002984002601856041108) (lf 2023603)) (node (node (lf 29139004465171) (lf 14228062292) (lf 29139004465171) (lf 29139004465171)) (lf 140750240579760) (lf 68725718556701) (lf 17249067249)) (node (lf 158331889221648) (lf 8560262142083443769540) (lf 1153045214430691536) (lf 3277117)) (node (lf 1925295) (lf 8781650092566125265038) (lf 16175177901) (lf 3342715))) (node (node (node (lf 13490004101) (lf 14362001460) (lf 13490004101) (lf 13490004101)) (lf 34088551759894) (lf 9076798002144061571222) (lf 8523833435)) (node (node (lf 1252030384766599174) (lf 138553498501216) (lf 1252030384766599174) (lf 1252030384766599174)) (lf 13490495621) (lf 1135028616763703500) (lf 3178761)) (node (lf 10773096719422698307588) (lf 1695939) (lf 61029808365639) (lf 3162439)) (node (lf 15906250925) (lf 101553310987325458780586000) (lf 110621361578709332567638062) (lf 286748))))) (node (node (node (node (node (lf 155655) (lf 1597468) (lf 155655) (lf 155655)) (lf 15906349229) (lf 114912858284177) (lf 140203907735759)) (node (node (lf 112161729912964) (lf 16107044916) (lf 112161729912964) (lf 112161729912964)) (lf 4228341787) (lf 119311441764553) (lf 16980599003)) (node (node (lf 1761431) (lf 15436021862) (lf 1761431) (lf 1761431)) (lf 1630279) (lf 53332690001999) (lf 3244303)) (node (lf 30239724216359) (lf 1053962173398220994) (lf 495453140528414758) (lf 3342663))) (node (node (node (lf 2483200005) (lf 442403) (lf 2483200005) (lf 2483200005)) (lf 16040452263) (lf 8855446076609906966672) (lf 508967238281003056)) (node (node (lf 2951695242168969052172) (lf 13423370312) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 68723570745373) (lf 6376087579) (lf 141304224653533)) (node (node (lf 1270064576834265106) (lf 139654889193596) (lf 1270064576834265106) (lf 1270064576834265106)) (lf 127008023060679) (lf 17114603743) (lf 3277089)) (node (lf 22542605918217) (lf 15906480325) (lf 57731273269289) (lf 3211615))) (node (node (node (lf 4764803079) (lf 1925283) (lf 4764803079) (lf 4764803079)) (lf 132503030849681) (lf 50583239802948) (lf 811059)) (node (node (lf 5570224147) (lf 15772221512) (lf 5570224147) (lf 5570224147)) (lf 17114325167) (lf 68725718605909) (lf 69826371108926)) (node (lf 51131384569877) (lf 468414498119122952) (lf 53332622934048) (lf 3244331)) (node (lf 483375) (lf 4058707078566841466894) (lf 1958123) (lf 3211631))) (node (node (node (lf 40134925950983) (lf 15435874344) (lf 40134925950983) (lf 40134925950983)) (lf 32988906012708) (lf 52232641470487) (lf 9224480056518695862450)) (node (node (lf 46732801187861) (lf 14362173526) (lf 46732801187861) (lf 46732801187861)) (lf 1613893) (lf 123709890978005) (lf 17248952545)) (node (lf 319523) (lf 8560262142083443753096) (lf 15906709701) (lf 3244351)) (node (lf 3288703013) (lf 53331750412305) (lf 16980484269) (lf 9664118800)))) (node (node (node (node (lf 1335429) (lf 15033171996) (lf 1335429) (lf 1335429)) (lf 4228259887) (lf 123709085556937) (lf 140203773452463)) (node (node (lf 113809185431687) (lf 1597494) (lf 113809185431687) (lf 113809185431687)) (lf 12819341499) (lf 14564384969) (lf 9372081034554964132026)) (node (node (lf 10134659209) (lf 16108052592) (lf 10134659209) (lf 10134659209)) (lf 56630687899719) (lf 69825364418639) (lf 3326229)) (node (lf 56628540153895) (lf 7315529805) (lf 9076870068535266394310) (lf 3260747))) (node (node (node (lf 10000343173) (lf 13422362659) (lf 10000343173) (lf 10000343173)) (lf 8781505959783715618958) (lf 5704933395) (lf 132507192107217)) (node (node (lf 936828446616682632) (lf 15436636262) (lf 936828446616682632) (lf 936828446616682632)) (lf 16980091053) (lf 14832853203) (lf 9445872513900345131196)) (node (lf 119859250946194) (lf 118211393151111) (lf 140202699579599) (lf 3195173)) (node (lf 26940786647049) (lf 15906480269) (lf 66527500509225) (lf 3342687))) (node (node (node (lf 9597689991) (lf 1335416) (lf 9597689991) (lf 9597689991)) (lf 1080961229026328720) (lf 121510599237843) (lf 2056437)) (node (node (lf 12013707411) (lf 139651399532616) (lf 12013707411) (lf 12013707411)) (lf 1564861) (lf 68725987057749) (lf 9445881521099197104318)) (node (lf 104463940632718) (lf 110514274869385) (lf 123709890961617) (lf 3178801)) (node (lf 10994736881380318609442) (lf 14027448463) (lf 68727060930637) (lf 3342703))) (node (node (node (lf 40134926016521) (lf 983080) (lf 40134926016521) (lf 40134926016521)) (lf 34638307680295) (lf 51682885648406) (lf 17114783975)) (node (node (lf 10182981059645083369476) (lf 138552827412566) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 1459208065542299652) (lf 139103322218709) (lf 3195139)) (node (lf 1368227) (lf 745551) (lf 1099008067021586628) (lf 3350935)) (node (lf 4094009381) (lf 62128917192781) (lf 62129856897103) (lf 117657408552976)))) (node (node (node (node (lf 1597575) (lf 16107044892) (lf 1597575) (lf 1597575)) (lf 7449468967) (lf 123709085556881) (lf 9372026984762365821102)) (node (node (lf 11745222791) (lf 15033172022) (lf 11745222791) (lf 11745222791)) (lf 9224227824150620029082) (lf 15101272265) (lf 68727731888189)) (node (node (lf 1220745) (lf 16913358972) (lf 1220745) (lf 1220745)) (lf 56630151012359) (lf 123710025195735) (lf 3326231)) (node (lf 56628540137479) (lf 7315628109) (lf 9076870068535266164902) (lf 3211601))) (node (node (node (lf 11074117765) (lf 14362001443) (lf 11074117765) (lf 11074117765)) (lf 62125695688721) (lf 14430150867) (lf 8892402629997261095088)) (node (node (lf 936845489248239752) (lf 1597560) (lf 936845489248239752) (lf 936845489248239752)) (lf 69823216672815) (lf 14967070875) (lf 9445872510601273245884)) (node (lf 51129237069845) (lf 8486466157489704943750) (lf 9371954918371161194702) (lf 3326245)) (node (lf 468400752277372964) (lf 6376005711) (lf 16175145161) (lf 3309923))) (node (node (node (lf 11208351879) (lf 17046986878) (lf 11208351879) (lf 11208351879)) (lf 3557187603) (lf 9003002018649834406084) (lf 2056439)) (node (node (lf 14161240211) (lf 14227955796) (lf 14161240211) (lf 14161240211)) (lf 1548465) (lf 68725987057693) (lf 141304359002337)) (node (lf 122058542596238) (lf 128107668906181) (lf 1153045214564942040) (lf 3178813)) (node (lf 1925293) (lf 16040845519) (lf 13429788191944845393964) (lf 3219847))) (node (node (node (lf 110510650499207) (lf 1597492) (lf 110510650499207) (lf 110510650499207)) (lf 34088551858214) (lf 135804653068487) (lf 8523849851)) (node (node (lf 1237015) (lf 15772418144) (lf 1237015) (lf 1237015)) (lf 112713432342661) (lf 1008927827197329612) (lf 3293443)) (node (lf 29140078370853) (lf 1679555) (lf 1099008066618687652) (lf 3260741)) (node (lf 7315365933) (lf 62127843385361) (lf 69826438291535) (lf 9664659472)))) (node (node (node (node (lf 1089541) (lf 327715) (lf 1089541) (lf 1089541)) (lf 11879702695) (lf 132506252353681) (lf 62129856946257)) (node (node (lf 26940249612297) (lf 16107044918) (lf 26940249612297) (lf 26940249612297)) (lf 68723570860061) (lf 6241869907) (lf 68727664771132)) (node (node (lf 32437539397651) (lf 138554572243056) (lf 32437539397651) (lf 32437539397651)) (lf 12027736550504854511622) (lf 140202833862871) (lf 3326235)) (node (lf 127005338427527) (lf 14832771277) (lf 62129454243913) (lf 3277139))) (node (node (node (lf 7231862348606289805445) (lf 15435874339) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 11215841098488869093392) (lf 14430134419) (lf 1007715)) (node (node (lf 3422724115) (lf 117661166649416) (lf 3422724115) (lf 3422724115)) (lf 1432213954964668462) (lf 1810525) (lf 69826438225983)) (node (lf 33537319477261) (lf 40136939708425) (lf 53332689952801) (lf 3309863)) (node (lf 385069) (lf 5302181903) (lf 909419) (lf 3260781))) (node (node (node (lf 13356032135) (lf 13422362664) (lf 13356032135) (lf 13356032135)) (lf 33538661834789) (lf 9003002017000365523092) (lf 2056419)) (node (node (lf 46731190509587) (lf 138552693194836) (lf 46731190509587) (lf 46731190509587)) (lf 1614019) (lf 68725718491165) (lf 17249067233)) (node (lf 158336117121052) (lf 7969930299079227113608) (lf 1859683) (lf 3309885)) (node (lf 1532067) (lf 1712209) (lf 139104396091597) (lf 9663905808))) (node (node (node (lf 13490069641) (lf 15033172020) (lf 13490069641) (lf 13490069641)) (lf 4228358203) (lf 9076770979996205891734) (lf 8523833403)) (node (node (lf 1252047976952643590) (lf 139653010145376) (lf 1252047976952643590) (lf 1252047976952643590)) (lf 14295867589) (lf 1135030266232471756) (lf 3211529)) (node (lf 10773132750418740527108) (lf 1794255) (lf 61029808365607) (lf 3211591)) (node (lf 12684992677) (lf 101553901283135817486237712) (lf 110621361574202983892762670) (lf 1335324))))) (node (node (node (node (node (lf 1161947396767268868) (lf 13422362652) (lf 1161947396767268868) (lf 1161947396767268868)) (lf 15906218125) (lf 132506252353743) (lf 140203907735727)) (node (node (lf 1216014783430647814) (lf 983092) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 8254906427) (lf 14564384981) (lf 16980598971)) (node (node (lf 14429642887) (lf 138553901154406) (lf 14429642887) (lf 14429642887)) (lf 47834058006599) (lf 69825498701911) (lf 3178773)) (node (lf 25841275035655) (lf 1679437) (lf 468430992672604198) (lf 3162443))) (node (node (node (lf 4630683653) (lf 1335350) (lf 4630683653) (lf 4630683653)) (lf 12819226767) (lf 1728595) (lf 4169459615997977296944)) (node (node (lf 114908697059465) (lf 14228676692) (lf 114908697059465) (lf 114908697059465)) (lf 11658617006051033448476) (lf 8255135771) (lf 141304224653501)) (node (lf 12550627475) (lf 118210990497927) (lf 140202699612375) (lf 3293473)) (node (lf 57727112241189) (lf 13758931085) (lf 66528037642313) (lf 3277151))) (node (node (node (lf 2617434119) (lf 16107044899) (lf 2617434119) (lf 2617434119)) (lf 11879686289) (lf 50583239802900) (lf 679987)) (node (node (lf 3025491222364862709779) (lf 131954818023496) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 2089151) (lf 51133398294557) (lf 9445881521099734106334)) (node (lf 3394471143134332141580) (lf 468418346611163144) (lf 53332622835744) (lf 3260715)) (node (lf 876591) (lf 14027448519) (lf 1925347) (lf 3244399))) (node (node (node (lf 22541129293829) (lf 876584) (lf 22541129293829) (lf 22541129293829)) (lf 32988906012692) (lf 47834326425623) (lf 2072821)) (node (node (lf 46732801122309) (lf 15772336214) (lf 46732801122309) (lf 46732801122309)) (lf 46734412161093) (lf 139103322218715) (lf 1157564759124345056)) (node (lf 417827) (lf 647245) (lf 15906709669) (lf 3277119)) (node (lf 4094042157) (lf 53331750395977) (lf 9298240007368015970476) (lf 13087408144)))) (node (node (node (node (lf 1597573) (lf 15435874332) (lf 1597573) (lf 1597573)) (lf 7449485359) (lf 132505178579145) (lf 140203773255855)) (node (node (lf 11745239183) (lf 13422362678) (lf 11745239183) (lf 11745239183)) (lf 12819325083) (lf 123709622493385) (lf 2072701)) (node (node (lf 1237141) (lf 983147) (lf 1237141) (lf 1237141)) (lf 47833655336967) (lf 12913153249393756520526) (lf 3211543)) (node (lf 56627600613383) (lf 6241755205) (lf 9076870068535266394278) (lf 3293515))) (node (node (node (lf 11074084997) (lf 13423108168) (lf 11074084997) (lf 11074084997)) (lf 1450033) (lf 6107619411) (lf 132507192107185)) (node (node (lf 7674638247921714299016) (lf 1597547) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 138551150198956) (lf 16846135515) (lf 9445872513900345000124)) (node (lf 18143888236565) (lf 127008023044231) (lf 14967038159) (lf 3227941)) (node (lf 57727649128485) (lf 8707854109071898083468) (lf 16175145191) (lf 3162467))) (node (node (node (lf 10134560903) (lf 16912449571) (lf 10134560903) (lf 10134560903)) (lf 1466419) (lf 121510330785941) (lf 2007267)) (node (node (lf 10403111059) (lf 117661971955796) (lf 10403111059) (lf 10403111059)) (lf 17248542909) (lf 53332555767837) (lf 9445881518900173848766)) (node (lf 122056126677134) (lf 119311039013063) (lf 141302345474257) (lf 3211569)) (node (lf 1433773) (lf 14966972615) (lf 68727060930605) (lf 3252619))) (node (node (node (lf 9740061023700435124228) (lf 16912449576) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 34638307680279) (lf 47834259308566) (lf 17114783959)) (node (node (lf 14295408787) (lf 139652339056726) (lf 14295408787) (lf 14295408787)) (lf 1459212463857246212) (lf 139103322218701) (lf 3227907)) (node (lf 1466531) (lf 876635) (lf 1099008067021586596) (lf 3178821)) (node (lf 3020201997) (lf 53331750395921) (lf 62129856897071) (lf 123154966773776)))) (node (node (node (node (lf 1335443) (lf 983068) (lf 1335443) (lf 1335443)) (lf 4228243471) (lf 132505178579089) (lf 9372022478413690945710)) (node (node (lf 13892706439) (lf 15435874358) (lf 13892706439) (lf 13892706439)) (lf 1548349) (lf 1008925627905638600) (lf 68726792364093)) (node (node (lf 1777801) (lf 17046683755) (lf 1777801) (lf 1777801)) (lf 56630687883271) (lf 140202833862875) (lf 3244315)) (node (lf 88858040197222780681601030) (lf 6241755149) (lf 9076870067985174806694) (lf 3293521))) (node (node (node (lf 13221601413) (lf 14362632278) (lf 13221601413) (lf 13221601413)) (lf 26941055115281) (lf 14698586323) (lf 9445818464107209818288)) (node (node (lf 1204243) (lf 16913031292) (lf 1204243) (lf 1204243)) (lf 1432179320012849198) (lf 14698569883) (lf 2089087)) (node (lf 51131384569883) (lf 1646665) (lf 1843297) (lf 3211559)) (node (lf 468396903785332744) (lf 7449747535) (lf 131957033582792) (lf 3342691))) (node (node (node (lf 13355835527) (lf 426024) (lf 13355835527) (lf 13355835527)) (lf 3959873587) (lf 8117540287063797563540) (lf 2023651)) (node (node (lf 7748434236364146507923) (lf 15772319828) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 2105533) (lf 68725718556749) (lf 17249067261)) (node (lf 999903581216882830) (lf 128107668971721) (lf 1153045214564942032) (lf 3195197)) (node (lf 1433763) (lf 14966972559) (lf 16980517101) (lf 3277179))) (node (node (node (lf 13490004103) (lf 13422362676) (lf 13490004103) (lf 13490004103)) (lf 34088551858198) (lf 9076798002144061571270) (lf 8389615707)) (node (node (lf 47832446984211) (lf 131956428636256) (lf 47832446984211) (lf 47832446984211)) (lf 14295834821) (lf 1135030266232520916) (lf 3326211)) (node (lf 24741763391493) (lf 1794253) (lf 1099008067021340836) (lf 3293509)) (node (lf 11879686309) (lf 62128917192721) (lf 69826438291503) (lf 138548129792016)))) (node (node (node (node (lf 1409359877) (lf 1335336) (lf 1409359877) (lf 1409359877)) (lf 16040468655) (lf 8855446076609906966728) (lf 62129856946225)) (node (node (lf 1771031555610981269512) (lf 983094) (lf 1771031555610981269512) (lf 1771031555610981269512)) (lf 33538661785629) (lf 8255152219) (lf 563017030879117372)) (node (node (lf 1270046982634954770) (lf 139654083887216) (lf 1270046982634954770) (lf 1270046982634954770)) (lf 118211393167559) (lf 15101321431) (lf 3178785)) (node (lf 95668720124038) (lf 15906513101) (lf 62129454243881) (lf 3178845))) (node (node (node (lf 1105927) (lf 15436374118) (lf 1105927) (lf 1105927)) (lf 11216124826914795126800) (lf 1744981) (lf 1007699)) (node (node (lf 5570207763) (lf 123158724870216) (lf 5570207763) (lf 5570207763)) (lf 1564859) (lf 53332555817045) (lf 69827176546398)) (node (lf 51131384602653) (lf 44535120453641) (lf 53332555735073) (lf 3326247)) (node (lf 368675) (lf 7449862223) (lf 876643) (lf 3309933))) (node (node (node (lf 7305658333200028598407) (lf 14227767336) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 33538661834773) (lf 9003002018649834291348) (lf 2056403)) (node (node (lf 46732801122323) (lf 139652204838996) (lf 46732801122323) (lf 46732801122323)) (lf 1630403) (lf 105180088500219139439820828) (lf 141304224686305)) (node (lf 158336117121040) (lf 8560226109437932765320) (lf 1594332549051342882) (lf 3326269)) (node (lf 1925307) (lf 53331750412361) (lf 139104396091565) (lf 10939924496))) (node (node (node (lf 900799099506311300) (lf 15435874356) (lf 900799099506311300) (lf 900799099506311300)) (lf 4094124083) (lf 9076798002144061472918) (lf 8255135803)) (node (node (lf 1237139) (lf 15435915366) (lf 1237139) (lf 1237139)) (lf 117111747289221) (lf 1826911) (lf 3178765)) (node (lf 11611185285) (lf 1925327) (lf 56631493189671) (lf 3227975)) (node (lf 11611185293) (lf 101553901350691461298487312) (lf 140203907735783) (lf 327708))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x11aa340c5c10d01 0x14142354927861a 0x19d436149298626 0x24b6214846c9257) (w 0x24be34c863f0889 0xb04498c2c503c1 0x24ce31f86c28583 0x1ac635a864d0d61)) (q (w 0x1ad6337852d08ed 0x24d62c3864504f1 0x15da49bc30d08e1 0x9d22b8c5710c9e) (w 0x73415a8577830a 0x1bc4395874502f6 0x1c37486ef0dd6 0x21404680ae9273))) (q (q (w 0x197c363408d870a 0x175c35540af8cb2 0x9da49dc6690d0a 0x14641c2493d8c82) (w 0x191c236493f8a46 0x117c32884569283 0x117e128827688af 0x250e33486830d55)) (q (w 0x11ea4a2c429088d 0x252608289478cde 0x252e07f81030035 0x11e623c865908fd) (w 0x116a23fc51b063e 0x1f2439d494d85f2 0x22142eb88888e77 0x23642eb88dc929f)))) (q (q (q (w 0x254e32a86aa92a3 0x255615f82c303c1 0x255e47c84951191 0x256643b849310f1) (w 0x256e34186d70d5d 0x1e224aec42908d5 0x1f243de495f8faa 0x217c24888628f7b)) (q (w 0x258e34186ae92c3 0x14944b2c6dd0aa9 0x22fc24988d092cf 0x125424888ba92d3) (w 0x14c44a3496992d2 0x21ec43c888b086a 0x25b62cd862892d7 0x25be45f848d11c1))) (q (q (w 0x25bc24584951179 0x25c6193805e92df 0x25ce49086d71245 0x164a4bac5d70ad9) (w 0xa240924977864a 0xc9423e4289894e 0x25e628f847a894f 0x11ac4bdc63f0d7d)) (q (w 0x25fe178845492fb 0x11e24c0c6830d59 0x124c4484983864e 0x1b544b14985911e) (w 0x262638780fa930f 0x9d24c5c70f01f9 0x156a109c2170426 0x944134498d8832))))) (q (q (q (q (w 0x26462eb86b0931f 0x1e3a4c9c66911b5 0x7341b887490f56 0x171430381e0932b) (w 0x25f24cbc2ab055a 0x18ca1e1c3bd0786 0x1be43a5497d8c0e 0x1a1c0f0474b839a)) (q (w 0x252629889489333 0xd8a388c7cf0e21 0x1c524cdc3610736 0x22d400d47158df2) (w 0x123447548b5909a 0x10a4224499d9192 0x268628f8478933f 0x12ea4d1c67b0d85))) (q (q (w 0x175c31949a58d0a 0x26a63238448934f 0x156a3a4c7490399 0x14942ac49ab897a) (w 0x26be2588554935b 0xf3c25583a30709 0x252a4d8c5590ab6 0x26ce08288371152)) (q (w 0x252e45388331295 0x26d619583211179 0x1a724dbc0390ae5 0x116a4dcc4d50546) (w 0x1f408c49bb85ee 0x26fe25e869c937b 0x1a724e0c30108b5 0xe7c2b649c38cea)))) (q (q (q (w 0x271e17e8454938b 0x14d24e4c25104c9 0x5341e789cb896a 0xbdc2b949cd82aa) (w 0x274606c826a939f 0x1a724e9c2a304c9 0x191c13349d58c82 0x2766283846a93af)) (q (w 0x271a4edc3f10a8d 0x257c3e249c789e2 0xd0a4eec5f906e2 0x94413a49df85ca) (w 0x278e34186c693c3 0x1d144f2c7cf0ddd 0x1dbc17749e7800e 0x27a61b887870dd6))) (q (q (w 0x15b42b982010bcd 0x1c4f2878a93d7 0xa40db49e586e2 0x27be158827493db) (w 0x55a4f8c4d50a91 0x172c2b64157825a 0x27d621489d893e7 0x1bda4fbc5e30ad9)) (q (w 0x1dbc17646f78df2 0xdc43c386f98dd6 0x27ee33a869893f3 0x15ca4fec3f10a81) (w 0x19924ffc26502e6 0x3942234a018d0a 0x27cc34c4a03899e 0x190413a49f38cea)))))) (q (q (q (q (q (w 0x281e14b82da940b 0x282631c81fb0c61 0x782505c4d51011 0xfc41a34a0d8d16) (w 0x9e2508c5ab141f 0xfdc2a34a1384a2 0x1bc43778006942b 0x1bc632384468ddf)) (q (w 0x1a7450bc2a31029 0x1bc637882689433 0x174a50dc3910d31 0xdc43c386eb0f72) (w 0x279e4f381cc943b 0x73250fc25104cd 0x191413a47458e8a 0x111c31f86989443))) (q (q (w 0x1e2e3c583709447 0x1114512c63f0d39 0x26a64d48268944f 0x96a514c4cf0ffd) (w 0x179435940d381a6 0x28b632086c29457 0x1a517c4cb0889 0x2062375c6eb0dd2)) (q (w 0x133c2234a31899e 0x1c37c86e89467 0x1be626785448dd3 0x283251ac0f508e1) (w 0x1d8c15b4a0d8b92 0x28e6214846e946f 0x206a51dc6830d91 0x200a51ec4291406)))) (q (q (q (w 0x109c4ec4a3f899e 0x36425e84589483 0x11bc32382789487 0x291e1808572948b) (w 0x6e2524c64708dd 0x26e44014a4b8476 0x27541334a4d8cea 0x293e1d4845493ab)) (q (w 0x99a528c0f504f1 0x19d44dc4a538546 0x295e180845694ab 0x115252cc2f706c9) (w 0x3d40aa4a5b85ee 0x297e06c845c94bb 0x2986430850710e1 0x1b42531c4d51001))) (q (q (w 0x133c4a24a658592 0x280c40c4a6781ca 0x2c403c808494d3 0x1b45254a6b8166) (w 0x29b607282669497 0xa443324a6f8546 0xa8434d42938526 0x257c3d24a718b9e)) (q (w 0x29ce289895f86e2 0x26a345c68b14c9 0x3fc0964a658446 0x152253ac15502a6) (w 0x17cc35f4a7787ee 0x29ee0b9826a94f3 0x147c2a94a7d8ae6 0x15cc1d2856e94ff))))) (q (q (q (q (w 0x2a0e1fa862a9503 0x1a72542c43508b5 0x2512543c2a309b6 0x2a2e0728a8989b6) (w 0x2a3631c839f0c65 0x11bc547c6430b05 0x2a4e26d84469523 0x1afa54ac08f0165)) (q (w 0x18340f04a978bd6 0x2a6e28d84769533 0x2a7621d851508ed 0x2a7e34e86751245) (w 0x15d2550c5250d95 0x1f543b84aa385ca 0x2a961e886148ee3 0x2a9e2fa85f71329))) (q (q (w 0x1622554c6430b0d 0x2ab62f58aab831a 0x13bc557c40d0ab5 0x2ace27f85589563) (w 0x24fa55ac6750d7d 0x156249fc8751106 0x147c2ac4ab7880e 0x101c28d85589573)) (q (w 0x26ae1ee89aa9577 0x165a2b4c56908b5 0x116255ec5e9060a 0x12f422b4abf81e2) (w 0x2b0e1fa83489583 0x2aa42374ac580da 0x2b262f4858c958f 0x2b2e2d685a31181)))) (q (q (q (w 0x67a566c5cb0ae9 0x1ab2110c22100b2 0x17ac4694acf8bae 0xc344634ad191b2) (w 0x16bc3194ad391d2 0x2b5e029859295ab 0x16da56cc5eb1569 0xb941a44adb8b2e)) (q (w 0x2b7e338859695bb 0x1a570c39f0ab5 0x19b42c746f78dee 0x2b9628a847895c7) (w 0x164a573c51d08f1 0x2ba62b085af0ce2 0x1fe2575c06d0691 0x11ba576c91f0476))) (q (q (w 0xc342c44aef861a 0x2bce047815495e3 0x18ea57ac0890165 0x17ac3144af78b6a) (w 0x2bee182846a95f3 0xd8a57ec5d90c6d 0x14744a34aff8652 0x2c0e2f586249603)) (q (w 0x2362582ca0d0d91 0xd8a583c7eb0476 0x1622584c4190b66 0x13b422c4b0b8bd6) (w 0xab415581e0961b 0x2b261828ac8961f 0x2a4a588c6670d59 0x15842c64a9381ca))))))) (q (q (q (q (q (q (w 0x2c56018845a9627 0x2c2258bc6750d81 0x181c5064b098652 0x1b2a58cc6cf0d96) (w 0x17344fc4b1b8562 0x16b42d488c6963b 0x1a2c4988b18963f 0x15d2345c66d0bfe)) (q (w 0x2c8635589318cba 0x28340f082c90d95 0x1b3432a86ce9647 0x15602a8a648d9b) (w 0x682110c16d0441 0x5bc12d41a182da 0x1a362e4868c84b7 0x184230bc5c50c2d))) (q (q (w 0xb7c19a46118b8a 0x184e2e28612866b 0xcc2199c2df0665 0xb74181433185be) (w 0x11fe244847e8607 0x18520cfc16d033d 0x170c2f346158b8a 0x6060b581808bcf)) (q (w 0x2a92069c29101a5 0x16ec2ea42918b8a 0x174e2dd85d28bab 0x66a0cbc165032d) (w 0x5940cc419b82ca 0x17ee2de85fa8333 0x17e22fec5bd0bf9 0x16fc2af45f98b7a)))) (q (q (q (w 0x5ee0b1817a8abf 0x273a0bec16302f9 0x19ac52346cf8cd6 0x291e3338b20939f) (w 0xf0a4d8c2dd1361 0x16ec58e43c38a1a 0x2a962de8aa694cb 0x24e2046c0150119)) (q (w 0x1bd4003493982c6 0x1bb637680068deb 0x732003c6f3000d 0x1d0c0e646f38e82) (w 0x7363a381cc8e83 0xdc23a1c78706e1 0x1e341b847478f12 0x1e263c783708f0f))) (q (q (w 0x10ca1b8c79106e1 0x1e74219478d8f36 0x1e3e3d9855e8867 0x157a3c8c7b70abd) (w 0x1ed42af479b8f62 0x157e3d7855e8f3b 0x1a023d7c7d70d01 0x1f6434047b18fb6)) (q (w 0x1a063e886808f67 0x1dea3b0c7d30ec1 0x1f4c3e1477b8fa6 0x1bce3e986f28f6b) (w 0x157a3a1c7d30e85 0x1f4c340455f8fa6 0x1cb63ea872c8d03 0x1bb23abc7d50ead))))) (q (q (q (q (w 0x1f543a046ed8faa 0x1d1e3ea87468e83 0x1c223cdc7d50f35 0x1f3c39747098f9e) (w 0x1ce63e787388e5f 0x1dfa3b9c7cf0ee5 0x1f3c3c6477f8f9e 0x1e3e3e7878e8f1b)) (q (w 0x1dd2398c7c90e61 0x1f243c047758f92 0x1e3e480068f03 0x1e1a0e6c7c90399) (w 0x1eac38d47878f92 0x1c9e3d587268e37 0x1e0a3bbc7ab0eed 0x1eac3cb47838f56))) (q (q (w 0x1ea63d587a88f2f 0x1e2237ac7ab0de9 0x1db43b547898f56 0x1cd63b687348ed7) (w 0x1cfa38ec76d0e39 0x1db4386473f8eda 0x1d7e3b6875e8e1b 0x1d4a394c76d0e51)) (q (w 0x22c400d47538eda 0xdee1bd801a8edb 0x6a170c2e10035 0x20a400d42dd85ba) (w 0x1ede457801a8f57 0x6a16fc2df0035 0xdd400d42e385c6 0xe061c0801a86eb)))) (q (q (q (w 0x6a3e1c85b0035 0x229c00d47c9914a 0x1f4645b801a8f9f 0x6a3e9c8b90035) (w 0x22a400d47d59166 0x1f66446801a8faf 0x6a3edc8ad0035 0x21d400d48299156)) (q (w 0x1f9e3f3801a90b7 0xe1200dc8050035 0x20ac1c240198032 0x3e0078384900b) (w 0x201200ac0150709 0x21143b64385908a 0x34e0b780d28edb 0x1eda3d5c1610f55))) (q (q (w 0x5c417147b79086 0x1e460b4879085c7 0x157a3cec1690f39 0x5a43cd455f82d2) (w 0x1e3e0b4878e8f37 0x1f223e1c81f0f85 0x20cc3e747c9905e 0x1f4642887d08f9f)) (q (w 0x1f523e9c8550fa5 0x20dc3eb47d59092 0x1f6641387d88faf 0x20a23edc83f0fb5) (w 0x208c42d48059076 0x1f7e3ef87e69053 0x2b1200dc7fd0035 0x2404647e78b56)))))) (q (q (q (q (q (w 0x198456686a0811b 0x19ac22b845b097a 0x216e03b8b089057 0x115c21c82f905c1) (w 0x21d633484ed08b2 0x223612a825313cd 0x2296135826702f2 0x22d2453c5b514b1)) (q (w 0x244400780150032 0x106417d83649153 0x104c31848ab8b6a 0x148400a48ad8bb2) (w 0x81435748af8a2e 0x3bc07887c29163 0x21dc186887e9167 0x10c418786ee916f))) (q (q (w 0x21fa45cc46d08e2 0x2a0a52cc8850bd6 0xb9422e4a838b4e 0x10b421589e4954f) (w 0x2b161f8834893cb 0x1ac435781fb1331 0x6240c789e683f7 0x279e34186ca9333)) (q (w 0x2b36123824103c1 0xdc2584c5031345 0x48258ec3e307da 0x16f431240c18182) (w 0x58c0da4b218b76 0x209c5664b2582ca 0x1752593c7e51136 0x112a594c7890f7e)))) (q (q (q (w 0x96413b4b2b8722 0x2cbe25f8444965b 0x12fc598c5030a89 0x2cd633789e69667) (w 0xae615c81c50579 0x9da15ec2c71145 0x2240aa4b378c8e 0x14c41638b349673)) (q (w 0x130c5984b3b8dae 0x21259ecb1d1663 0x6342c34b3f874e 0x2d0e191835c9683) (w 0x1abc1d484e91151 0x25fa5a2c6831302 0x14a4454497f89e2 0x62c13c4b478a5e))) (q (q (w 0x3c00a87d29693 0x1b5c4f34b4b9232 0x2d3e16382da969b 0x2d463b5867d056d) (w 0x188a5a9c3ed0a91 0x279a5aac5bb0b7a 0x188a5abc6d7058e 0x42c4c14b598bd6)) (q (w 0x170434d89129307 0x1d541534b5b8b76 0x2d7e33b8b1c96bb 0x9f415d81cd0ecd) (w 0x2d8e15882da96c3 0x11625b2c5c10d31 0x95c3244b67890a 0x2dae297847896d3))))) (q (q (q (q (w 0xa745b6c6790d39 0x2dc633786d096df 0x2dce084810b1169 0x2dd6106820f0d81) (w 0x2dde106820f0d89 0xb6a5bcc6d71301 0x28145ba4b7b92aa 0x2d3a502c20d0416)) (q (w 0x1bcc3a64b7d8db6 0x1d0c3c9474d847e 0x19c419284768f27 0x10d4242847a96ff) (w 0x2cd63698b349703 0x161a5c1c5f90d81 0x83413a4b858c8a 0x2d962dd8b64970f))) (q (q (w 0x2e260b28163036d 0x161a5c5c1e70d41 0x17fc4834b8d8092 0x2e461df8582971f) (w 0x11c5c64b938772 0x2e562988924971b 0x2dee42a891916f5 0x18e25cbc2870575)) (q (w 0xf7c3c54b998bfe 0xdb41b483fc9737 0x2284370889c973b 0x2d9e21a8b66973f) (w 0x2e862e085bd0d7d 0x247a5d1c67d0d85 0x24925d2c6d70dc2 0x2e965d2891d0db6)))) (q (q (q (w 0x16325d3c5ff0d99 0x17fc2d98ba9864a 0x2eb62e586aa9757 0x14242a383b70d7d) (w 0x2ec61ef8346975f 0x6da5d9c03b05b9 0x7ac5c54bb5804a 0x10d424284a69717)) (q (w 0x19bc2ff8594976f 0x2bd61258af49773 0x2eca5ddc2b10d85 0x13fc23c4bb382d6) (w 0x2ef25dfc0f5177b 0x2f0607a8bbd860a 0x247a5e1c5090d85 0x1b025e2c7f90496))) (q (q (w 0x4940a34bc78cfa 0x116c1d184f8824b 0x2f2e00c82de9793 0x2f361c4838d125d) (w 0x17e25e7c1f51439 0x19dc34e4bd18f9a 0x3c00a87d697a7 0x16325eac8e70032)) (q (w 0xc942ff84810cc2 0x19743684bd78b66 0x2f5c2c6822117b3 0xc9433885ff1772) (w 0x2f5e21a84809773 0x11125edc1330951 0x2d1c23c4bdd8856 0xb0458c4b7396e6)))))))) (q (q (q (q (q (q (q (w 0xb045824bdf8db6 0x2c1636d82490486 0x2ee25f0c2c70d99 0x92c16d4bb98b66) (w 0x16cc2ff8a8c97c7 0x1b6c2ff8b0517cb 0x121421a8b7e97cf 0x2fa604980b296ff)) (q (w 0x1ab25f5c37d09f1 0x177c3564bed8d0e 0x2fc6172834497df 0x15125f9c0151765) (w 0xb2c58c4bf589aa 0x142428187889633 0x1424281878a97ef 0x2cbe2158b2e97f3))) (q (q (w 0x2d2e48c80191695 0x23325fdc53111bd 0x17f43124bfd8a62 0x30061f7854897ff) (w 0x300e124824303c1 0x1202602c77d0639 0x1922603c0f5060a 0xcbc23e4c0984de)) (q (w 0xc7c1938bca9817 0x6400a87d49797 0xc9423c4c0d921a 0x30462978476981f) (w 0xb7c0b78a010709 0x8940cf4c1385c6 0x305e2c98c158b1a 0x30661b1803106b5)))) (q (q (q (w 0x184a60dc18d0369 0x10f41704c1d8452 0x17742788942983f 0x30861e586148bbb) (w 0xf7c1a183b90a8d 0x2e461848b909847 0x151a612c5310da1 0x12c18c4b939726)) (q (w 0xbb43bb87be984f 0x7d40138c298ba6 0x65413c4c2b888e 0xedc1d98582985b) (w 0x2c25c9cb93185f 0x22a2015c0b30056 0x149c23b4c318736 0x2eae3378baa9867))) (q (q (w 0x18f436885e90b09 0xcca61ac69d0ce6 0x162e2c58c3787a2 0x13de27e837709ed) (w 0x151a27ec7b90ba5 0x21405a4c3987e6 0x136c3ff4c3b80fa 0x30fe2008558987b)) (q (w 0x89c04d4c418a46 0x212113c151029e 0x2cc0fc80330756 0x40c3e14033815a) (w 0x13b422b41f981fe 0x19b42ff8b049887 0x122c0828978960b 0x31162e5857092f3))))) (q (q (q (q (w 0x18ea028c05115ad 0x19ac22d4ad78bb2 0x312608087c2988f 0x28ea625c5e50d61) (w 0xfdc3154c4d8dae 0x314603b82e0989f 0x11f423d83cf0665 0x17b4184858298a7)) (q (w 0x315e2f586c498ab 0x316642e85a110c9 0x316e32586570ae5 0xeec2f9867d1329) (w 0x317623586c50d86 0x21aa62fcaa9124d 0x15842b74c618b4e 0x319617b845698c7))) (q (q (w 0x1892633c3dd0c6d 0xfbc2e94c69845e 0x31ae2f886be87df 0xc1c1e1c3c30789) (w 0x1cbc3c543c58be2 0x31be21a845498db 0x319252dc48f14b5 0x106431d4c65891e)) (q (w 0x2a1e33a8a8698e3 0x31ce26085010a89 0x122463ac4190ab1 0x126c250844698ef) (w 0x5940b3827498f3 0x31f62cc857298f7 0x192263fc18d04f1 0x181c3664c8184a2)))) (q (q (q (w 0x1b3411581549907 0x19ac22c4c85858a 0x322633386ae990f 0x122c2a94c8b852e) (w 0x1b7c20e8556991b 0x182c190858c991f 0x17fc3634c918cda 0x121c4a44c938cda)) (q (w 0xf742a94949886a 0x175c33386aa992b 0x326629086cc992f 0xd7264dc6d91359) (w 0x1841a24c9d85f6 0x15641e68154993f 0x328e338847c9943 0x20aa652c2010301))) (q (q (w 0x19c42534ca785ee 0x32a629286cc894f 0x1814655c5330d99 0x32be15686ac995b) (w 0x32c62f286670d06 0x1562659c6691619 0xf3c23e4cb58812 0x178c3584cb788f6)) (q (w 0x11641d1845a9973 0x2f265e484589977 0x11ea65ec4eb08ad 0x11e265fc47700b6) (w 0x1852660c10b065a 0x164c2c6819d07aa 0x330e2eb856e833b 0x1b2a662c05908f9)))))) (q (q (q (q (q (w 0x15b260ec6c7183a 0x3644154cc785ee 0x3326132826702e6 0x26ea665c0d904cd) (w 0x19a44bf49bb8cd6 0x333621a848512ff 0x12e634384b90259 0x333e25b84b108b1)) (q (w 0xd82668c52f1305 0x197c3574cd38652 0x195432f8cbe99ab 0x2b8657086b099af) (w 0x260a66cc6e30aa9 0x294a66dc4950a3e 0x12d44d74cdd84a2 0x337e0798118935f))) (q (q (w 0x31da670c40d0aa5 0x17ac58b4ce38a3a 0x339e292855699cb 0x2fb2674c6871805) (w 0x1ec4554bed8bae 0x33ae06c81189157 0x154a676c4391375 0x199c5674cef8a46)) (q (w 0xf241e586cc959f 0xf34053822699e3 0x1360a78119009a 0x1aaa053c07b1939) (w 0xe6c1cf84550cbe 0x1ec1ae4c9d8cd2 0x33d61288a6e99e7 0x129a67bc43b197d)))) (q (q (q (w 0x1a0c5674cf9887a 0x33f6201863899f7 0xd7267fc0d9143d 0x41c23c80770792) (w 0x270607889c09a03 0x1112681c0770231 0xbdc6374d05899a 0x10ec294847a9a0f)) (q (w 0x342e21d847a9a13 0x15b2686c66b08a9 0x32942b64d0f8cc2 0x19443308ca58ae6) (w 0x344e20c83649a23 0x155a676c0ef19d9 0x1b7c4c84d1587ba 0x175c36986aa9a2f))) (q (q (w 0x115268cc6670d06 0x250a68dc4ed0cd2 0x60236ac4ed0daa 0x15845d54d1d83fe) (w 0x347e4a082789757 0x5400780190f9d 0xcbc60f4d2191ae 0x307e338847908f6)) (q (w 0x1632691c21f0c29 0x19c41984d258cda 0xdc2693c58f0b22 0x2eda694c3950936) (w 0xad44ca4bb78ce2 0xec0c04d2b8566 0x31562ce8c549a5b 0x34be06f80e70ded))))) (q (q (q (q (w 0x4b2513c4cd144d 0x103400a428f851e 0x169c4814d318802 0xa340f04d338b42) (w 0x81635786ab040a 0xa36486800f1819 0x1a6c01286f71a51 0x3036132869d04ce)) (q (w 0x341a446c88d04cd 0x10ec6194d078cd6 0xa3c0a74c338cde 0x34de077845a9a6b) (w 0xacc1db874b17a1 0x34e636186bf056a 0x5ea69dc2a10d39 0x1bd439780f91692))) (q (q (w 0x1ec269ec7490e8a 0x7c43504d3f8946 0x8ac1ec86129a83 0xa846a082649a87) (w 0x9e4025846e9a83 0xecc18d4d4581f2 0x352607287fa9a8f 0x59c0b282791049)) (q (w 0x274c3fd4d4b81ea 0x353e18284709a9b 0x2c926a8c507152d 0x1dfc3e34d538476) (w 0x25ee4bd846c9aab 0x355e21a84851375 0x35662ff866d1475 0xd0a5d4c5611751)))) (q (q (q (w 0x12f42a04d5b8722 0x357e0ac8a149abb 0x35862f484ff0d99 0x1b446b1c65f0901) (w 0x359e27f8a969acb 0x1afa6a8c6751aa1 0x27c26b4c6750a0e 0x13344a249f187e6)) (q (w 0x35b62e9869a9ad7 0x16126b7c66d0d95 0x4142534d718b46 0xf5400a4d73891a) (w 0x35de07a84809aeb 0x35e62c883c71a4d 0x19226bdc3390a81 0x58c6a64d7d8856))) (q (q (w 0x188a6a6c1671042 0x19ac22e4d7f8bd2 0x33f26c1c2f71b03 0x35241344cfd8c0a) (w 0x3616410816302ce 0x26326c3cacf108d 0x1b7c64b498d892a 0x12f46a484469b13)) (q (w 0x322c1324d499042 0x1b8c410816302ce 0x19cc6a6884f1a92 0x10a40b481670c92) (w 0x322e3be831a82d3 0x2d4a6a4c15b0a8d 0x1b4c5674b538996 0x58c0b382689b17))))))) (q (q (q (q (q (q (w 0x280c3fd4d8d9042 0x208421481691072 0xbb43ba875a82d3 0x16a46c347fb8552) (w 0x363e32f845c9b0f 0x59c16d829704c9 0x8bc158882102c6 0x3644592881c9b23)) (q (w 0x181c5874b2598f6 0x361c67488468c0f 0xa5c16d881d0b52 0x21040b08b2504ca) (w 0x31ec158882102c6 0x212c6a6884f02ce 0xaa43ab872082c3 0x276c2a0813f02b6))) (q (q (w 0x464249882d07e2 0x16a46a98b8900c2 0x363406c8265103a 0x20e442988470a0e) (w 0x59c37186d70dc2 0x213c0e481bf02c6 0x212c0b488311a9a 0x9e407a81611042)) (q (w 0x2c320b0c16702ca 0x19a424884ed19aa 0x5860b0882482cb 0x19220b4c3c90ab5) (w 0xe2c27141bf8cf6 0xecc31f89d88393 0xc141b04757975e 0x20c66c28830904b)))) (q (q (q (w 0x20e617d807b06c1 0x35d2423c10119f1 0x129c23c899b0876 0x211c3d5810700a2) (w 0x1584192858d1072 0x58441a88410ce2 0x18ec1e586168f57 0x1eac41648398c66)) (q (w 0x25323d5c84b0b5a 0xec181482d886a 0x213e24684a69083 0x20c2429c4ef15c1) (w 0x5860b08835090e 0x16642d187ab1079 0x1eae40e81611096 0x1840b08d4b0231))) (q (q (w 0x207413480d91712 0x1eac0b1882102ce 0x58e36b8cb082c3 0x341a0b3c6d31ab1) (w 0x124c67647ab890a 0x20862468846903b 0x2df2418c49510b5 0x19ac52d48358496)) (q (w 0x211e1ce8c9c907b 0x22aa425c66717d9 0x16ec694485b892a 0x24ee274893a9157) (w 0x2d1243ac48f10e9 0x16ec594494d8cd2 0x2b863368be694b7 0xf12586c37317d5))))) (q (q (q (q (w 0x195c2ca43c58a1a 0xde457045918b22 0x2b8626b8bcc8b2b 0xf12592c507124d) (w 0x132c1b843c587c2 0x645f94b29897e 0x2e265658c58968b 0x1bdc5e6c7910c91)) (q (w 0xc3c18680f704de 0x584235846d1256 0x111421482eb17cf 0x38c1534beb8852) (w 0x5843744bed81ce 0xe961d286b08dd3 0x21025f9c3dd068d 0x9fc13a4c598746))) (q (q (w 0x28842c24c7b84fa 0x3276107820d1443 0x35ba658c30d0b05 0x111a66ac6830dae) (w 0x4043e94ce98c86 0x240794ced820e 0x1e942884cf98022 0x10ec2404d078e8e)) (q (w 0x13142224d298cde 0x1bdc3748d4b86e2 0x96413c4d4d82c2 0x286c2224d5381ee) (w 0x8542fe4d5989ae 0x1bac38380e89adf 0xed41a34d7582c2 0x5f24aec30712ba)))) (q (q (q (w 0x13544e14d8583ca 0x363630686d09b0f 0x19b42cb85c51531 0xfdc1f988c69533) (w 0x3c00c87de9b23 0x15526c9c7f1002a 0x13342a0416982d2 0x3dc07c8d749b2b)) (q (w 0x19bc28e84809b2f 0x82c10a86289b33 0x367631f8c6a9b37 0x2a826cfc4831a35) (w 0x7ac52d4aa1858e 0x10ca6d0c6230c52 0x11c07e44338942 0x11e207ec27704ea))) (q (q (w 0x11e2250c05900ba 0x307a027c04f00a6 0xc9454e4da38212 0x142c35f4a9d8ce2) (w 0x1e1418d4da58cf6 0x142c28689949b4f 0x10240074da982c2 0x17943554dab882a)) (q (w 0x151c1c585449b5b 0x2a960b08aa49b5f 0x2662452c1611149 0x584375499982c2) (w 0x1e0b080068dd7 0x2792376c1610dd9 0x58437b49e582c2 0x1bbe0b086ee8def)))))) (q (q (q (q (q (w 0x1d2237ac1610de9 0x5843a5474982c2 0x1d160b087448e97 0x1d02379c1610de5) (w 0x5840e6474182c2 0x22e60b088b8839b 0x1d324cac1611329 0x5845b0474d82c2)) (q (w 0x31760b08c5c96c3 0x34aa69cc1611a71 0x5844464d2b82c2 0x30360b08c0c911b) (w 0x34f2697c1611a5d 0xf7c4ca416182c2 0x36c624388ea9a7b 0x36ce37a873d0331))) (q (q (w 0x7246dac7870f41 0x2ea62d88ba88393 0x1fda6dbc6f50e91 0x18d26dcc8cb07e6) (w 0x1bea6ddc20103ee 0x1bd439946fb8dd6 0x1ce40cb4dbd82f6 0x143436241978e8a)) (q (w 0x37061f886289b7f 0x6400780151009 0x1bdc1b84dc391ea 0x9e432285849b8b) (w 0xe926e4c18d1b8f 0x1a1427a43a38746 0x31321d2c6ad0d62 0x192c35546078c0e)))) (q (q (q (w 0x156a6e5c6831476 0x12dc0964dcd8916 0x13c08c40d581aa 0x13c4b844b7820e) (w 0x137a250c1070942 0x11e24b8c7430f3e 0x36f26e7cc1f0666 0x37461328267004a)) (q (w 0x17c435f83b50c45 0x1434183846a9ba7 0xc3c69787909bab 0x1bb44c44dd7861a) (w 0x376624689bc9313 0x1e2a6edc0b91ae9 0x17e26eec5050a02 0x3944ea4ddf841e))) (q (q (w 0xe7c2a94de189b6 0xb9c6e24de38752 0x111407180dd1bcb 0xc3c18384291512) (w 0x37a624984569bcf 0x165a6f5c2f901e2 0x10643184ded833e 0x2c426f7c5c30b8a)) (q (w 0x15ba588c5c30b92 0xde4420c56d1082 0x111a6f8c5c70b86 0x1ac448a4df3899a) (w 0x37d62e184bd099a 0x170c33585b1198d 0x141c4954cc78b8e 0x172433486ac9bef))))) (q (q (q (q (w 0xa8c4094df98b86 0x37f62d7858e9bf7 0x17142c7805d0b19 0x331c4624dff8b8e) (w 0x1e2c3bf831a9c03 0x38163c7878a9c07 0x9d2703c06d0375 0x63413a457d8afa)) (q (w 0x19d42838bea9c13 0x382e0c681b897d7 0x21a2704c2511c11 0x19ac2b64e0d8b46) (w 0x383e2e385c305ee 0x381c4624e11918a 0x56426785489c0f 0xdfc6e188131c27))) (q (q (w 0x385646b838306f2 0x1522551c1731545 0x306c44d4e1782b2 0xf746f78e149837) (w 0x170c2e286311be2 0x6e40c6889a9be3 0x16d470ac8c500da 0xdfc6c988691be2)) (q (w 0x381a6f8c3790706 0x15b42ba85b502e6 0x364c2e385c3045e 0xde41c1837f0496) (w 0x381c17b8e149c0f 0x21a411782d91be2 0xe0c1bf824b1b26 0x37c64888e0d06f2)))) (q (q (q (w 0x2f54082848d08f5 0x13342a084ff0a0e 0x18c46f783dd1b86 0xdfc1bc85c50b6a) (w 0x246470a85c30706 0xb642e285c90d92 0x19ac33388d7122a 0x38346f8864b0ca2)) (q (w 0x8bc1258d931222 0xb441c1837f06f2 0x1714654463190d2 0x9c57889f89bdf) (w 0x36946d484450312 0x167c2dc8429128a 0x37c62f586750d7e 0x9f46f8848b17a9))) (q (q (w 0x15642ab84bd0d3a 0x173c1ee84ff076a 0x2c0c31486bf0b9a 0x24642f5867519ca) (w 0xe0c1bf83791bde 0x235c434890d0b3e 0x140c695889a9be3 0x1afc2e685cf07c6)) (q (w 0x19d46728b030c52 0x381e2cf85b90bd6 0xfb422280271a99 0x25140c68d5301f2) (w 0x150421489271252 0x13fc473889b125a 0x246436486cd0cde 0x37c46e18df51c0e))))))))) (q (q (q (q (q (q (q (q (w 0x235c16a8b11122a 0xde42e285c9045e 0xb442dc838306fe 0xb644348631121a) (w 0x15d417b85b6928b 0x19ac2e385c30ade 0x5cc2cf8c1a9be3 0x15e411789451be2)) (q (w 0x18c64348631121a 0x284a4a2c5cf1329 0x3bc3b64c1b831a 0x381e14d87489beb) (w 0xd0a706c64b0add 0x19b43644e15861a 0x386e15981609c33 0x163a70ec6f71b4d))) (q (q (w 0x6ec0c181731c1a 0x171c2e185c50372 0x15bc696856c9c1b 0x171c2e181d51c3f) (w 0x163c6ff819e9c43 0x24040ed8e210c96 0x37fe2e285c70c62 0x1922711c0df11ad)) (q (w 0x1e4437a8e258862 0xa8414d874b0e92 0x389e0d2806b04ca 0x2f9c13b82b31b51) (w 0x19d42dc84310172 0x3034159892a9c53 0x1a6c1ca8e2902c2 0x9442dc82631386)))) (q (q (q (w 0x1e3c3244e298cea 0x24e43a284311c57 0x5e471482670536 0x19d471381bb02ea) (w 0x2c444628915078a 0x16e40c2818b0b62 0x94443485991202 0x5e415a8e1a9c4f)) (q (w 0x6d413a8d5302ea 0x21a42cc85b91c4e 0x3147154e1b84a2 0xad415989390e8a) (w 0x9d40ba817900ca 0x9440da81b904f2 0x389e2458ab8818b 0xd1c50883dd11ea))) (q (q (w 0x1e3c05f86489c53 0xa6c3a487450dea 0x1ac4c782650542 0x6140c58e29034a) (w 0x2c4448a8675018a 0x165c1828325118a 0x8bc70d8bd50ce2 0xe0c1bf83790b8a)) (q (w 0x166448085c70b72 0x243270dc25110d2 0x246470d8e298b5e 0xb6416a8e191136) (w 0x240416885c50b92 0x192270dcdff0c62 0x46c0a84e2d8d76 0x10c423680c709fe))))) (q (q (q (q (w 0x37ec48a4e2f81ee 0x245433a80c49c63 0xb5470c8b111232 0x226c2d888c505b2) (w 0x8bc4348e1b0306 0xb442dc85c50b92 0x37fc2cc86311202 0x18c607b846c818b)) (q (w 0x55a588c66d1899 0x3136008805b00ae 0x220a6ffc43512f1 0x13ec2aa40c5818a) (w 0x172433486aa89f7 0x28b413a4e1b8b86 0x367e21a8d9e945b 0x11aa6fac0f11be9))) (q (q (w 0x16847084e33885e 0x38d603e83629c23 0x1e1271bc66b0add 0x123471a4e398dee) (w 0x262e376898a9c6b 0x317a71dc1790375 0x1bec0384c5f861a 0xc5c07c8ac68df7)) (q (w 0x38f60c68c5e958f 0x19bc27f88e71136 0x17142e486c90d9a 0x39062da88c49c7f) (w 0x390e33b84c50d31 0x2e160c68b8504e9 0x24b422380f519d5 0x41423c4ceb8852)))) (q (q (q (w 0x391e06f89889c8b 0xd72662c05d1989 0x5cc1324e4985ee 0x39362f789949c97) (w 0x1112727c6750d35 0x190c6584e518852 0x141c2a04e53924e 0x6ea72bc3f11cab)) (q (w 0x15c1994e5982e6 0x39760b985749cb7 0x150272fc0390301 0x2a9435f4e618982) (w 0x398e33a85390982 0x1afa732c25304c9 0x1ee2733c5090bea 0x26642c34e698de6))) (q (q (w 0x1e4e3c983fe9cd7 0x29fa5b3c66916cd 0x9643244a7f8912 0x39be10881b89cdb) (w 0x39c63a2818b0ddd 0x1aca5d4c6711751 0xb1c6f74e738cce 0x126c34c4def8dba)) (q (w 0x5cc6f84e758cee 0x19e414d869a9cef 0x386e2768e1a9cf3 0x1ac273dc5f30e89) (w 0x111c13384bd052e 0x39fe0f586229cfb 0xc3c3774e818c52 0x3a16090828a9d07)))))) (q (q (q (q (q (w 0x18aa743c4cb0a91 0xe2c3114e898716 0x1b32745c5cd0d32 0xee41a14e8d8dba) (w 0x10a46ac4e8f876a 0x3a4e32889789d23 0x204a74ac29719fd 0x10a473e4e978276)) (q (w 0x220a73ec2510b86 0x192c7494e99943e 0x239c74c82970d5a 0x226c40980e51cfa) (w 0x17243718e1b11ae 0x371270dc8830b86 0x131406f8dd51a8a 0x124446288d70852))) (q (q (w 0x39f612885b9092a 0x24e43ce82b31c11 0x37c3248d450dea 0x9412885b90852) (w 0x1e2c704878e9d27 0x2f9c6ea849b1a56 0xbdc21388c50c92 0x235c335845708b2)) (q (w 0x94433a85b91d26 0x21a401280d9097a 0x7c41ca80251cfa 0x1a7450f869b04ca) (w 0x386c48a82510cea 0x24546fd889b1106 0x373a5f3c8831c36 0x4641a9842300f2)))) (q (q (q (w 0x15542a984b70dca 0x1a7450f84bd01b2 0x11e41bf8379108a 0x147c0828dfb0916) (w 0x19d444d8be711ce 0x23d44418e1b122a 0x24f649e869c86a7 0xd4c48c8def11e9)) (q (w 0x23d625e8e5686a7 0x2a5c5f3c63d0b09 0x331c7114dd58bd6 0x994012817502c2) (w 0x331e12885b9143e 0x263c717817902c1 0x1bcc3aa82a90272 0xacc15882510b72))) (q (q (w 0xa7c4094def856a 0x151c59e82a89bf7 0x1d2c3798def0eaa 0xb6c373868f1bf6) (w 0x14dc06285b9052e 0xac444183530a0e 0x186448c82b50566 0x2cf60c68d528dcf)) (q (w 0x940ba890102c2 0x16e450f8265198e 0x746db4cc784a2 0x1db46fd818b0862) (w 0x3fc081827908da 0x141c2dc86e701ea 0xacc441825106a6 0x22e2373c919056a))))) (q (q (q (q (w 0x23140b0874501ee 0x994663802502ea 0xd4c28385b9143e 0x1db615a82b304a2) (w 0x26c02a8c4d0b21 0x17142d986350836 0xe0c1bf81df03b6 0x235a02ac0c50b86)) (q (w 0x16d4707898f17da 0x2b1c6a986f502f2 0x28d40aa41db831a 0x24042fc80550776) (w 0xdfc29b853503b6 0x35a428384610706 0x1d2c3e6874906a6 0x245415086f30eaa))) (q (q (w 0xb6c373890d0dc2 0x1db415880c5052e 0xacc15a85b91106 0x1b41a340559232) (w 0x151c183815b03b7 0x141c2dc8d390bf2 0x1544628e3d06a6 0x1d243a587270f9a)) (q (w 0x19d46b48a550542 0xb6c48686e1122a 0xad43b682970dce 0x3142dc82b10566) (w 0x220c1a989190a0e 0xa5c74b8a1e80ab 0x395c4ed84bd0d66 0xd4c28385c30b92)))) (q (q (q (w 0x192c2d888c51c52 0x240418285910b2e 0x382448a818313b2 0x15449589e11266) (w 0x141c2e385c51136 0x21a444183531232 0x1b9e325859680ab 0x60c1398d4f1531)) (q (w 0x171c0ef884503aa 0x211603e80b28edb 0x240254cc4d11801 0x13d23b6c18d0eda) (w 0x372c14b82651cee 0x171436b8b1105b6 0x3142e1838306f2 0x1bba5f6c3530a6e))) (q (q (w 0xfdc37d4c0181f2 0x31361a98dc10c52 0xd4c26a84cd01d5 0x15045af869c998f) (w 0x1bac37b8707198e 0x16e46a98d1f01f2 0x28444624b5f86a6 0x19b42cb85b1060a)) (q (w 0x6940d189011c1a 0x5e45af8183031a 0x171c2e28a1f04ca 0x220c44d825100aa) (w 0x5e46264b5f86a6 0x86407c81b9036a 0x2d846a98d1f0466 0x220c35b85b90eda))))))) (q (q (q (q (q (q (w 0x6ea3b6c0551136 0x56c0bc823b00ce 0x1d043a487210dea 0x9d407c80f7030a) (w 0xa84151876d04ee 0x9442dc8b5f0536 0x3032626c89b1106 0x18f410c8cc796c2)) (q (w 0x9e423485870b12 0x38240c68ac71aa6 0x1b446a0866d1202 0x313427f85050a76) (w 0x1adc2dc85c50b92 0x15444d888304a2 0x15dc3a54c4d86a6 0xdc414d82a10eda))) (q (q (w 0x36bc5af84c107c6 0x9442dc85450a8e 0x15de1a988831136 0x18f410c8a71198d) (w 0x9e423485870b12 0x38240c68ac71aa6 0x1414368866d1202 0x2454626857709fe)) (q (w 0x172448682c717da 0x94435b85b90b8a 0x226c1a9888310d2 0x38fc720457780aa) (w 0x1b6c70c86331202 0x170c2e285c9058e 0x15dc02a8869018a 0x15de0ca8ac680ab)))) (q (q (q (w 0x1db610882190b09 0x46437784871c45 0x2d7e06c806100ca 0x2fb62e285c91849) (w 0x30964f081a304c9 0x313607e80070e25 0x37643f881591025 0xad43a04d3986a6)) (q (w 0x56c48c87210566 0x39415885b917da 0xc140308bf097db 0x19ac23e81190aea) (w 0x2fb446b8435090e 0x34e446285c70b86 0x2fb602a88e701b2 0x1d143a68b5f1c15))) (q (q (w 0x16dc15982b50c32 0x19c471089191202 0x16e45f6864b0cde 0x34e4462888310d2) (w 0x16e602a88e701b2 0x110c2ba866b11ad 0x1b42a0834905ca 0x34e446285b907e6)) (q (w 0x239c1a985c70b86 0x16e606c886900aa 0x245448c82b31cc5 0x18dc48086e10db6) (w 0x170c2e286350b5e 0x3161ee8353018a 0xfdc4628dd90fe1 0x36bc062890d07e2))))) (q (q (q (q (w 0xd4c2dc85450a8e 0x5d406c805511ce 0x414132817302f2 0x226c4418251143e) (w 0x316434805511ce 0x24322dcc4cd0d39 0xc942d788c5141e 0x19c42cb858f060a)) (q (w 0x9940c18901034a 0x171412889e11c12 0x15447383530b8e 0x220c43480c51136) (w 0xa8c7398914818b 0xde42e4881309ea 0xd4c29b85c30706 0x220c21f8379852e))) (q (q (w 0x7d431545c5818a 0x1b3c2da8df08fe3 0x171c0ea80f10302 0x121c21a884f1376) (w 0x15447385c511ae 0x243425e89fc83ab 0x37e437086690d66 0x38c41a985c30b92)) (q (w 0x31414b81d5118a 0x4142e288d71106 0x99a062c05511ce 0x94440980e506f2) (w 0x75621f88831136 0x116c08c834d0665 0x19c4325837f096e 0x10d4243847908f6)))) (q (q (q (w 0x239c27f81d511ae 0x53a1a9c0c500aa 0x37d4096837980ae 0x121c23c835301de) (w 0xe0c0ef81d511ae 0x31427f805511ce 0x77e333856e818b 0x15447381050189)) (q (w 0x31607386ee80ab 0x384448085ad1c01 0x166448881d511ae 0x18a202ac86900aa) (w 0x12c0dc41d58776 0x18a21a9c31b008a 0x376a1bfc3bf076a 0x10a4496846b0092))) (q (q (w 0x170e01481ba8707 0x1e141a98d4703a9 0x24b423580490dee 0xee423741d58852) (w 0x171e71c8d468b8b 0x11122e4c0f90ded 0xc5c23748138dd2 0xbb424d8bdc90d3)) (q (w 0x28e2441c77906e2 0x63c18b81b90082 0x1de41768d4a9137 0x235e24f8648918b) (w 0x11ac473c3bb1569 0x1e8427049018a1a 0xdb4270490d8f0e 0x24566a3846a9223)))))) (q (q (q (q (q (w 0x144248cc4c517a5 0x82c0cd4a0f8f4e 0x6da5afc1b70376 0xb1c66a4bed8096) (w 0x306060828a99ab 0xb6a69cc6231215 0x1ecc3244d4b845e 0x382c6c281b68f67)) (q (w 0x1bd470e8733031a 0x6dc6c281b89a9f 0x35fe6bf86cc9bdf 0x37c6011833d0dd1) (w 0x1d6e15481cd0eb5 0xeec4ca4df583ce 0xdc26fccab51742 0x142c28686751d22))) (q (q (w 0x1cdc2c18b5e9bf7 0x82c4ca8741077e 0x1ba2700c1b70376 0x8646fc4e0d8712) (w 0x26326fccab51256 0x10641ad4e0f8dbe 0x175c57b4e118b66 0x19241388dee95ef)) (q (w 0x386e3c88733093e 0xc6c32487830f39 0x6d2710c36d093e 0x27b43744e2382fa) (w 0x27b66f8830d031a 0x38a617583071b89 0xfea717c4951379 0xeec6df43fb8476)))) (q (q (q (w 0x9cc1388e211c06 0x37c43748029036e 0xe3c02480f713da 0x1bdc37a8e1a9c43) (w 0x37c421482eb1c52 0xe3c02480f713da 0x317611c8c5c9c37 0x11ac4398e1b1c41)) (q (w 0x3362710c92d0852 0x222444584950a4a 0x21cc70d887d10ee 0x10a423584bd1c42) (w 0x2a244004e1b925a 0x111c2248e1b1513 0x265270dc8810852 0x1922710c3130312))) (q (q (w 0x8c2e14e318502 0x17543de87248b87 0x2002392c62302b6 0x10a42238e1b099e) (w 0x131c26c8dc48f7b 0x7c5da4e1b81c6 0x38fe0718988976b 0x390600f80250375)) (q (w 0x398e044807300bd 0x39ce2e085bf0c91 0x39de23580491311 0x39da73ec2e706e1) (w 0x1d1273bc92d0852 0x9cc4d14e938462 0x1ccc1738def1c52 0x10a423580490dea))))) (q (q (q (q (w 0x27ec4894e97925a 0x39c7234e998b76 0x5d40f3826a9d37 0xeec33d83709d3b) (w 0x6ea74fc6c50d86 0x36944fc4ea183d6 0x3a8e18683130bd6 0x24e471482b31345)) (q (w 0x3dc4c781750dd2 0x24b4235804904a2 0x10a42238449071e 0x11ac0248e469347) (w 0x391e073892d0852 0xb9c7148dd7037d 0xd6a0dfc0df0852 0x3a9624a84190b6a))) (q (q (w 0x10a4235833d1d2d 0x33ac0308d4e9d2f 0x21dc176849506ce 0x9c37b87791d2e) (w 0x10a423580490886 0x21cc49680b91102 0x752753c7bd10fa 0x26f444287e30476)) (q (w 0xc4c43b84951c1e 0x3d46ed8e1b060e 0x2204214846b0092 0x12f449680b901b2) (w 0x383e071880083ab 0x21f4753844503aa 0x268a0eac4290f7a 0x3a9e4c789a382f2)))) (q (q (q (w 0x1d12754cd171139 0x29e4361878f04fa 0x199c35786730c92 0x5d414b8ea91d46) (w 0x39dc12a826904ce 0xe3c25e86e308d6 0x2e8421484470892 0x1cdc54b819a9d47)) (q (w 0x79c10587411d52 0x6dc3208253052e 0x8c134826b0376 0x1245d08ea302f2) (w 0x12f4224892d08d6 0x268a751c429088e 0x3a8c128898f1ce6 0xc345af49a38852))) (q (q (w 0x39c4c44ea3867a 0x391c4d14ea98092 0x3ab605286fa9d57 0x79c0f98eaf8376) (w 0x21c0ba826503e7 0x382415a82b30e8a 0xbb41b383891c3a 0x1c146978779037e)) (q (w 0x39cc06f80e70dde 0x2e8a0dfc42904a2 0x5d449c4eb18566 0x19cc6444eb384a2) (w 0x6d40c687910c92 0x99414b82a903ce 0x111425e8eb11d66 0x9440ae8e73037e)))))))) (q (q (q (q (q (q (q (w 0x1bbc39187591d56 0x39407380df1a5e 0x11ac02486e31346 0x754347892d0852) (w 0x23cc75388949347 0x3224072880c9913 0x1e420eac1d51346 0x19242bd8bb50dee)) (q (w 0x2ad4439827304de 0x222405c86751256 0x10a423580490f7a 0x37e24d1c1d5125a) (w 0x99c45084c50536 0x11241c7846b04aa 0x244a644c429088e 0xaa26fcc5bd156a))) (q (q (w 0x16047108ab5098e 0x1bcc39c875516be 0x94c1058e9d0e8a 0x9a413581b70376) (w 0x11ac02481790046 0x111c224838f125a 0x5d464445818852 0x160473b825504d2)) (q (w 0x11ac0248e9b1bf2 0x1d12644c92d0852 0x3aae49582a1056a 0x3ac475982651032) (w 0x3a9c07280e70dde 0x37e4644825101ee 0x11ac02481d51346 0x38fa0eac429125a)))) (q (q (q (w 0x24a45af49a38172 0x1c3c38987470e76 0x388439c8b5e8e77 0x3ea39cc1b70e8a) (w 0x111459784cb0e76 0xe0c00f8027004a 0x11ac0248ba11346 0x1cee49680b90852)) (q (w 0x11142a08e971c19 0x1245d08ddb099e 0x24b405c842908d6 0x1f2c6ef49a38e76) (w 0x19f43a587890472 0x1b143618e9f0776 0x2ddc139818d0996 0x39040db8445165e))) (q (q (w 0x268c00f8027004a 0x11ac49687bd0e76 0x1cee0ea8ba10852 0x268e494892713f1) (w 0x2dde33e827d0d85 0x3226594875f0551 0x37e65bb84cd1742 0x2ddc6fc83070ff5)) (q (w 0x5d473b825504ce 0x1124501846b02f2 0x10a422384cd0996 0x9542c08e768ff7) (w 0x3a6c5d087fb04d2 0x24b4214846b0092 0xaa40f381b48b03 0x395c70e47fb84e6))))) (q (q (q (q (w 0x6141dd85f90996 0x38244f086c51d3e 0x3acc1328eab0ff6 0x1bbc3e687591d62) (w 0x3dc75380e71a5e 0x1cec501858104a2 0x10a423580491742 0x20520eac1d5125a)) (q (w 0x16061728a470bae 0x8cc0dc82150c4d 0x17fc2b08d248e77 0x3a8c3744df98b5e) (w 0x2e942c088a09c1b 0x175412987450e76 0x127c26384c50c92 0xc3471483390f3a))) (q (q (w 0x1bd46f886e90f82 0x5e40ba86f70dde 0xe3c25e842902e6 0x1bb439b8e0c8b03) (w 0x1242238449071e 0x3836496842908d6 0x1d5426384c50551 0x3a7410586f30e72)) (q (w 0x383401181b70376 0x1604134826b04a6 0x1242238449071e 0x1606496842908d6) (w 0x1d0c3ba830705d9 0xe3c270879f0f42 0xc1c1868e048eeb 0x1dbc189855e8f43)))) (q (q (q (w 0x19243d082ed13f2 0x38361c787750d2a 0x189403883f90149 0x256c45140718372) (w 0x383426288a10cce 0x29614b84bd0852 0xc1c3d087890f65 0x38863ce86488f67)) (q (w 0x1dbc3bb83130d02 0xa643d982ed13f2 0x99c0528a93098e 0xe3c2c0800304aa) (w 0x10a423584470892 0x2960ea87bd1132 0x160611c82330e89 0x1e2a340c3950ba9))) (q (q (w 0x3a4a71fc4d7098a 0x199c4b14237846e 0x175c2da857092c7 0x82c37d81b69cef) (w 0x3a4e3778745046e 0x2442732c29b1cc9 0x2e4754491186ce 0xfe4050823e9d2f)) (q (w 0xfe41fd862287f3 0xfee75681b887f3 0x3a6e4cc8e930369 0x79c324857f0369) (w 0x3a6c15082a90f62 0x2922bfc6ef0eb2 0x2e44c44e479c8e 0x10a423580491d3f)))))) (q (q (q (q (q (w 0x188c11f4ea7925a 0x1cfc0cd4ea98142 0x66e183830d06e2 0x391c0528e0f1d4d) (w 0x38a43ce88d6814b 0x39cc2238449071e 0x235e186842904a2 0x391e4f081a50691)) (q (w 0x1ba2753c1850e89 0x3aae2238449071e 0x204e1b389111025 0x127c756c2810f61) (w 0x199c35485749d6b 0x31ec2c081b49d6f 0x3aee0c281b49d73 0x3af60738179131d))) (q (q (w 0x1bd421488d71d55 0xa1c7234ebf9d7a 0x127c27087b10716 0x127e07287a30886) (w 0x6144f0820d0371 0xb9c1b8867f02c2 0x5d424f8445067a 0x127e18382510852)) (q (w 0x11140f3833d0375 0x9941408eb50552 0x3941288429093e 0x19dc73e8444893f) (w 0x375c324849f1c7e 0x1d6421482511ce6 0x3af437786f7060e 0x127e07b80f91d7e)))) (q (q (q (w 0x204e37b87a31025 0xfea038c08300e1 0x1c4723c3970716 0x1bdc3cc82130432) (w 0x1bb437e86ef0e02 0x19242bd80709cfb 0x58404382871c8e 0x1bdc3cc8e731cfa)) (q (w 0x1bf437787050e02 0x1c670e818d0dda 0x3aa21fcc08307f1 0x15ec1fc83970716) (w 0x58404382870c92 0x1a040388c9d035a 0x1bdc3e087991ce6 0x6343a887050e02))) (q (q (w 0x1bbc391815d1c3a 0xe5e10b808680e3 0x8fc324857b0c45 0x6b40b080a1050e) (w 0xe441c983fb193a 0x1c422286e90712 0x944739817502ba 0xe5c0c687510e46)) (q (w 0x3944098e1d1c12 0x1c637787050852 0x9940f38c7b1d25 0x38740c68071036a) (w 0x10a41288e731026 0x3a9c1fd407181ca 0xef432480830cf2 0x38746a3879d06ce))))) (q (q (q (q (w 0x1bdc3c286f51ce6 0x1a82050c6ef0e02 0x3534222823f8722 0x1d121cbc6ef1c7e) (w 0x68c33c89e1041a 0xc4c3ce80a10c92 0x39cc0ba8263072e 0x1bd4377842904a2)) (q (w 0x3a6c05043f981ca 0x99414d82a11d26 0x944739815d07f2 0x39437787230852) (w 0x3af475f849f00e2 0x386a038c0f901ee 0xcf413884451ce6 0x22da050c1bb036a))) (q (q (w 0x184675887d092a 0x38746a78e1b0af2 0x3dc1c1842908d6 0x2a821fcc92d01f2) (w 0x21f443f849f8cda 0x57c14481468af7 0x37bc05182710c92 0x386c222833d0672)) (q (w 0x7bc0de81c3010e 0x1c14050817d03da 0x1ccc37787230e2e 0x57c0a340a18dea) (w 0x1d1411b81e703d2 0x9c432482890cfe 0xb9c7148def030a 0x220470d8445067a)))) (q (q (q (w 0xc1c186879d0142 0x11ac03887bd0706 0x1c8c38b81d50852 0x3dc37a87330dde) (w 0x286052892d01f2 0x1ba41b3836b07f1 0x70e49680f901ee 0x5f432481c10f61)) (q (w 0xfec757879d04e2 0x386c1d983bd0626 0x50c263813b1102 0x10a423581c3088a) (w 0x1bd439986f70706 0x50e49680f901ee 0x31ec13a8285028d 0x1bec04e823704ae))) (q (q (w 0xe4c70e8d4f031a 0x1bbc22186e906ce 0x1a0c36e849e8387 0xc4c445887f1112) (w 0x21f40e184451c36 0x3dc05081431102 0x1c43de838301f2 0x754496842908d6)) (q (w 0x19dc5ed40a1814a 0x50e26d84291232 0xe5c0c682a51c45 0x1ba40e1836706a6) (w 0x11145b281431bce 0x1ef41c180a109b6 0x754214846b00e2 0x1bd439986f70f0a))))))) (q (q (q (q (q (q (w 0x29449680f901ee 0x50e32086988143 0x1c43de8e0f0141 0x2940ea892d08d6) (w 0x35ec22240718852 0x1ecc71882668143 0x10a43d08e2904aa 0x39cc1288898814b)) (q (w 0x34bc05284488387 0x10a425f84cb1652 0x1240e180a1060e 0x70e214892d08d6) (w 0x11ac0e184cd0141 0x37c471d40a18852 0x268c3ce41c38dd2 0xaa41408e730c92))) (q (q (w 0x1de43bb81750ebe 0x954176826704d2 0x226439c41e98006 0x9a40db82530416) (w 0x70c0bc8ebd1d3a 0x110c0f486e91be2 0x10a423580491406 0x132c25f80a1125a)) (q (w 0x6940518d488387 0x70413289e10106 0x19243d88eb5050e 0xef43ce8e9f04a2) (w 0x1c0437a89290766 0x12405c86ef0e46 0xa1c61240a388d6 0x94432487b11d6a)))) (q (q (q (w 0x24a4051879d1d3e 0x34bc37a88111652 0x70c22480b901ce 0x12450184bf0996) (w 0x28e496842908d6 0x15020e1ce77100d 0x2e407386e90712 0x1240518447088a)) (q (w 0x284496842908d6 0x2312051c1d500e2 0x39c69783b30712 0x111c2228b650a82) (w 0x12405080a3099a 0x754214892d08d6 0x346444240a180e2 0x151a051c88b1112))) (q (q (w 0x380c1d983bb0e4a 0x28c11c823b158a 0x6dc2358873031a 0x400f80250376) (w 0x132c25f84290706 0x204405087bd0886 0x1c426784cd097a 0x9c74f41d583aa)) (q (w 0x56437d41e98092 0xd9c1c48d4f0a86 0xe0c0f48d7b0dd2 0x111423580270092) (w 0x1c4214892d0172 0x1c60ea80a10f7a 0x2214050c2c702cd 0xc3c05241d590fe))))) (q (q (q (q (w 0xa5c53d8a46814b 0x38a20f4c5d71322 0x31d2144c2e7061e 0x39440c4383892a) (w 0xfe60228bec877b 0x11bc0238041036d 0x1a146c943f987f2 0x323c2ab8407192e)) (q (w 0x394401449f8dbe 0x227437081e8898f 0x112425e82e51142 0x150e21484c7088e) (w 0x3a22340c3910c55 0x3472380c90d072a 0x1c962ba8705806a 0x1c061bf849b0e01))) (q (q (w 0x1a0658e868106e1 0x95412989990b09 0x225c0bc81750c8a 0x19b42f4826b04ce) (w 0x258c5a686cd052e 0x228427f82bd1146 0x1b8c47e4751897a 0x1b7447d475f8dae)) (q (w 0x111c3a8875f124a 0x1d4626388990852 0x10a43a88a031005 0x1941a3475180e2) (w 0x192412a86f70512 0x368435c85eb0f1e 0x3454311479985d6 0x1ece2dd85bd11e6)))) (q (q (q (w 0x12541ee8799111d 0x1e2c44a8cd90aae 0x13fc21487b306e2 0x1e66286850b0a0e) (w 0x1ece0ba829f04d5 0xe3c3cc86e31129 0x10a42238449097a 0x150c3a880710a0e)) (q (w 0x11ba2a1c8a1098e 0x3dc37547519312 0x13843ba879f08de 0x3dc0634775871e) (w 0xefc2c4879c8f33 0x235c1b881850c92 0x1bdc75981610f5e 0x1e6400386f51d56))) (q (q (w 0x39cc75e8299026e 0x9441338c791a8a 0x10a42238449071e 0x11ba3d7c98f02ea) (w 0x27e437780a501ee 0x1dd428285071bba 0x112463c838f0f5e 0x35147398ebd088e)) (q (w 0x3872052c42904a2 0x17ea3bac279031a 0x63470485890432 0x220c3248dd70f3a) (w 0x39cc1b683690946 0x1ebe3e6842904a2 0x1e4432482870f61 0x1ef612889e10b12)))))) (q (q (q (q (q (w 0x1e441328ead0c91 0xd1c3de818d034a 0xee41da83bf1026 0x1ef63d682510a22) (w 0x23ea409c6670ae5 0x5cc40989251d1a 0x17bc15d8c7b04ca 0x16dc2c482b10bd2)) (q (w 0x1e742bc818d1c12 0x186419b8dd70aba 0x128c3d788830c92 0x13fc3de836d06d2) (w 0x1d9c37a8d2f01ca 0x39cc17280df000e 0xa2a409c42904a2 0x98c49c82b30cfa))) (q (q (w 0x1622462c25102ea 0x235e0c68e090d7a 0xaa40de808703e5 0x235c3c886490502) (w 0xe244628265010f 0x1434090837105ce 0x57440981bf0a16 0x39421482511ce6)) (q (w 0x1bac3aa871f1a5e 0x1bb438180070e32 0x10a43de41bf81be 0x7ce06f8d2f01ca) (w 0x9dc0c686bb1799 0xd0c04347bd84f2 0x231413287bd08d2 0xe2c0f9815d0242)))) (q (q (q (w 0x111424d84e11222 0x1e8c0728e73037e 0x1bac3aa871f1a5e 0x1bb438180070e32) (w 0x3af403880a501be 0x150c21482511a8a 0x4862348774810f 0x70c48f8cd51205)) (q (w 0x70e2ff8e18837f 0x249448e8907058e 0x68c3138ba5037e 0x17f413289e102e6) (w 0x1ec40e28281050e 0x9443c886490ce6 0x8ec0ad41bf8f9a 0x8642fd8b530c56))) (q (q (w 0x6fc0c68e090b12 0xb9c1c483910242 0x3774594844505ca 0x21c28285070a02) (w 0x1bac37787cd0e3e 0x29407280df1a5e 0x39cc75e807109fe 0x150c21482511a8a)) (q (w 0x296336880e810f 0x174a090c6830d96 0x38a43a841bf86fe 0x10a412a86e91022) (w 0x14445528588838b 0x26543c787a50312 0xd1a0f9c78b0e8e 0x1e441768589034a))))) (q (q (q (q (w 0x69410d42818ef2 0x6242c444e1835a 0xd1c176876f0abe 0x1dac3a582b909c2) (w 0xf041df850d0502 0x383432481f3076a 0x99c0ba829b0d2a 0x2a4c0e28e7304d2)) (q (w 0x31e422384d7099a 0xffa0e2c4290892 0xd1c0dc82330462 0xc3c0328795030e) (w 0x61e4fc8747132a 0x35b2118c68f16b5 0x1ddc3b987bf0b02 0x11c1a381b905da))) (q (q (w 0xee41da846f0082 0x94c12e8231030e 0x8c61fc81750c82 0x162417687770f39) (w 0xefc0208047068e 0x61c324846f076a 0x99c14d86951c1a 0xfe40ba82311ce6)) (q (w 0x135c2668a93038a 0x10a42248c79088e 0x204439c8e00830f 0x191412982a10416) (w 0x9a413581b70376 0x61c00081790046 0x111c2248c7909ae 0x11ba0c3c4291526)))) (q (q (q (w 0xe4437489891d46 0x97c32084430d3e 0x9841fc86ed0e6e 0x71606f80e70852) (w 0x1bbc71f89890b89 0x37c073842907f2 0x7142228b5b0463 0x10a4347826104be)) (q (w 0x128c32441c5830e 0x262423782891bae 0x10a473980df01ce 0x15842ff8dfc84bb) (w 0x15fc70e42618cda 0xe5c23782630536 0xbb41b383691312 0x34bc3bc8dfb04ba))) (q (q (w 0x39cc06f80e71526 0x9760c38429038a 0xaf4365866d112d 0x16042e986a0872f) (w 0x157c3df86490cf2 0xbb43b787770ee6 0x11c1a381b90b12 0xed41df846f0082)) (q (w 0x39cc0738d070772 0xfe413181750886 0x270c48c823f0852 0x110c12e83f904c6) (w 0x21c0c38429038a 0x28442e943ff80e2 0x1e2418780650f7e 0x1404350839113f2)))))))))) (q (w 0x5d413183ff0a0a 0x39c221825d07f2 0x21c0e28e73030e 0x11ba12ec42900e2) (w 0xdc438983b901f6 0x39c2148d2f000e 0x1941a240fb81be 0x3ff861e)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(7,1053962173398220933),(10,1053962173398220935),(12,1053962173398220947),(13,80273342496796),(21,936845489248256133),(25,8154397711225463095432),(38,8191327261155854041236),(39,999917878961578119),(40,9076843046387410083975),(42,235),(56,468426044132204585),(67,4575260952475675828265),(70,4746623651983288989274405549965447),(80,140204713058535),(81,990861195576475700),(82,140204309266460),(83,972891882211819653),(87,1153061708313116883),(96,5719941592802475300182913255178263),(98,14647097629632178044934),(105,1466523),(106,14161494171),(125,17614197995917986568899581996653780998),(126,10256777048639016419346),(144,77380661434346623319457820),(146,5719867316400044381368080398434316),(161,68726725247027),(171,67103426624814250410000526),(176,17614035657403322143307737144580259844),(177,17114833069),(178,9445872500154369015956),(179,1148557009375518910),(180,1153045214430691535),(189,1315075283132653572),(190,1315079681447600132),(192,11544076420),(195,2535558720699828494242512487391252),(203,262460819745340580137078677510),(204,10847144907794660253702),(205,17614096576439003086086864613136457734),(206,5152341178370962201361577613508743),(207,11678310534),(208,15436464295),(223,901253295665691991503570075692),(225,9445881521099398504638),(226,2535558720699828494242512487473193),(228,2515281262251981731508037960171548),(230,1806001728584532012),(234,1148557000717418548),(237,3837283095438648746001),(239,1139540463667921060),(244,77380587593326033843429396),(249,1182081069437905931298289493030335026919997481),(252,10134519848),(253,5192923329947815094563755007525026),(258,5192923331761572821935160869372066),(265,30239925592079),(272,12819161239),(275,8191282194922742087814),(280,1393940871913629428653888699160905802460725269),(283,14610298719827592028177),(287,563000536124137532),(301,12483715218),(302,31435281426293089106305065),(304,140203907670182),(320,555359101809529350054352628742365901004804),(324,262470492369558262365773406226),(326,1080983771162443888),(327,119859586490514),(328,1144046262788087982),(329,9076897086833086128283),(348,174830805049398),(350,12818825270),(352,1148546560659128482),(366,887298196832829572),(367,896305396087570564),(368,950348591616016516),(369,124804368744580),(385,954875284611965060),(408,963883583378350214),(409,1035941177416278150),(410,1035945575865442438),(425,807168341448865030987638505513),(440,1837526928123871308),(442,923326993851793540),(444,999908529019207815),(445,932334193106534532),(447,508963938873499696),(448,986377388634980484),(449,1153054010859307209),(450,119860593524899),(459,77380661420835820142379062),(465,1153060606586691772),(466,633901773675279406685503455420),(478,1134975281522974741),(481,38387453479846891496267846),(482,572019280922140745),(503,110016382146549456971333649),(508,3837314625581896466439),(509,1159747652645032722915952963726920701702094852),(511,3837314620635906121735),(537,14757823148216879308818),(555,990910679573102740),(559,34088551882774),(572,999917878962077846),(575,1013428127551529110),(591,76473450434700800018710544),(592,8191327264457542975623),(595,8523368657784919367830),(603,999917878961668231),(604,139105066508434),(611,46732868493333),(635,138553499295956),(637,633901470742785174534197248204),(638,1747458235386396716),(692,73753072152125359902728340),(696,129757942939812),(699,468430991934283783),(701,9445881521090069266484),(702,4095641109555126394930),(704,14610330271413866733609),(709,1076488417469587590),(712,1071984270166769830),(714,9408924972109419585698),(732,563017030140862524),(737,468412297619251205),(739,30830597097011191943839748),(740,15089828495700107870212),(745,1639371844329504812),(746,1639378441399271468),(750,9445881522748665798861),(755,1135039063399170220),(764,13503521126143398363182),(765,13503584177088541343790),(766,13503584176538181550126),(771,631425893670518145924761886882),(776,1144046262788341966),(777,1080995317645164718),(778,1144046262788145326),(779,1144045712428351662),(792,423386199232012307),(832,8275502924779131608366257556463664),(837,633902378027499746207540281506),(838,1144052860663316666),(856,1153060608667254972),(858,9408812373322977894598),(870,1153061708313116862),(871,1044959372659728548),(874,1148557009039925461),(883,9039976579837755703462),(884,2804229396311381688324),(885,213856219611140),(886,216055242866692),(887,218254266122244),(888,414377898519330836),(889,1751958533056086060),(890,222652312633348),(891,224851335888900),(892,436900846605959197),(893,2656412220204165152772),(896,2515298597342057203464388349394972),(898,1351821),(900,3252501),(902,3350805),(904,3252503),(906,3350807),(909,3318043),(910,3350811),(914,1099008066618687629),(915,3318049),(916,3350817),(918,3219749),(919,3252517),(920,3285285),(922,3350821),(925,34156139369251540314693640),(927,3350823),(928,1769972931565568044),(929,1751958535203831884),(930,1783483730447679532),(931,1769972933713313868),(932,1819512527466643500),(933,1842030525603495980),(934,33853833920188962826453008),(937,3350833),(939,4685909891720273322016),(941,37480611392548597035008028),(943,141304223744096),(944,3187007),(949,3350847),(950,468430992672546863),(952,3219781),(953,3252549),(955,3318085),(957,3187015),(959,3252551),(960,3285319),(961,3318087),(963,1806001730732277836),(964,1824016129241759820),(965,1783483732595425356),(966,14647120165776485146642),(967,26643054691),(968,27381252195),(969,277330608876325199904686833680),(971,3318097),(972,26297162090371741957390355),(973,26374619235),(974,27112816739),(976,32040187080486067940958279),(980,3318111),(981,120960709206217),(983,305338750353318312589462427653146265971082842475765764),(985,238715522013962260),(986,3187055),(987,80273342496875),(990,1010197458956893768208167018518),(993,80273342496808),(996,900800198816596040),(999,954843394345042004),(1000,1134987379439861884),(1001,1143994578694602878),(1002,1080944183911415920),(1003,963850593599782998),(1004,80273342496822),(1005,1035908187637710950),(1007,657604719426961424),(1011,508946894631018513),(1016,4169432579004164341805),(1021,430137516931527481676718013964507920171031),(1026,1008886589873487968),(1038,14295834771),(1040,127008023060627),(1042,8560262138234817019975),(1044,80273342496820),(1045,65289853454961072554352700),(1046,73752444958323253546483845),(1048,1085494518890438791),(1050,140203907317905),(1052,633902075796053850299794063534),(1054,1013430876733325513),(1056,73753182904654543158083784),(1058,936859235224002702),(1059,9445872495206566863053),(1061,1153060609002537147),(1063,1040449725517078678),(1065,9445872500154570481852),(1069,132506252288133),(1076,463918595878076423),(1082,76472860084835697019748486),(1089,1010191112096354314850010726404),(1094,262461424171356899302904479748),(1101,31435871731119442756968455),(1106,262461424171356899304313880582),(1107,8892303538159464554632),(1108,119860593524856),(1109,1837528577726980174),(1110,9445818464106941522125),(1111,9408893443614701092999),(1112,77380587633871627382128813),(1113,117107988676648),(1114,80273342496888),(1115,1035937871297044532),(1116,14647138180724011745284),(1131,314468205850253729818286137385),(1139,572025878461669447),(1146,8154032899861215109193),(1152,572025877991931983),(1158,307041169819187842248950251548),(1162,807167736690847856388574085126),(1164,68725584339004),(1171,463922444504809545),(1172,463924093772251215),(1173,69827377741886),(1174,51682885672982),(1175,563009333223923780),(1176,1130537662727880868),(1177,69825297276990),(1178,3837386676579804168214),(1179,463922444504735766),(1180,21103644512121195691409274626769993732),(1181,1153060609002791125),(1182,4612100383681993433110),(1183,123710025072692),(1184,51682885394454),(1185,9445881522748330311893),(1186,2535581007852476998544657566089262),(1187,9408839395470833500310),(1188,17114521813),(1189,116558367064148),(1190,77380661434341676591579256),(1191,130300450308148),(1192,1067469668241768532),(1193,9445872512251077689564),(1194,128655679652002),(1195,119305065463880),(1196,119302649348148),(1197,1148557009576755388),(1198,3837314627233714348040),(1199,1580821749363753036),(1200,119303454752808),(1202,1148541614937571544),(1203,140202833838296),(1204,119303454752840),(1205,7969669049061636472884),(1206,4464621033075656753200),(1207,119303454769224),(1208,262472305979671137239970709532),(1209,141295700902008),(1210,9335151512112833773764),(1211,74357498236005668642955430),(1212,135255031472338),(1213,572017632124526614),(1214,77380661380311127191584943),(1215,9335025395928628043977),(1216,9445881522748867313852),(1217,999917878962102407),(1218,119302649348150),(1219,9408979022453115945148),(1220,243207025469734916),(1221,387322213545590788),(1222,1153054010859290825),(1223,30240126828564),(1224,1153060609002799292),(1225,139104663568468),(1226,32039854985043497118449708),(1227,9408979020804787773602),(1228,262474420308376188456381071364),(1229,8560262140434176327816),(1230,119305065381960),(1231,47834460618772),(1232,1013428677844189334),(1234,9335052421375286984858),(1235,9445872508952140120240),(1236,382843355278901268),(1237,1153045214161248337),(1238,1153061707440652496),(1239,1153045214363582619),(1240,77379886544991440625787077),(1241,10134519894),(1242,1040445326731427912),(1243,9003056067341779640453),(1244,563017030140600349),(1245,972894631594893460),(1246,972888030498160785),(1247,121504424476732),(1248,1098997070630109317),(1249,69827377725500),(1250,9003056067342652514500),(1251,9335151498367663227085),(1252,32989040255012),(1253,9371954918370892693659),(1254,76775054650753708889129102),(1255,1044959372659425413),(1256,81917643235364),(1257,562979093835186205),(1258,563000534983155732),(1259,45633759518740),(1260,572010484829143110),(1261,508960090515644448),(1262,277332120402588647808677019694),(1263,887266306565939270),(1264,34088551882790),(1265,9445881522749001547998),(1266,32039670540121858879045636),(1267,9445881522749001416894),(1268,32039855012066195602448388),(1269,623995533130319276180722254020),(1270,17282053248817621515780441217660239878),(1271,105007051849766),(1272,4612122907725564977169),(1273,73753035303663857338130524),(1274,572010484829167686),(1275,9335151507164628623556),(1276,32039854985043498058162180),(1277,69827377856604),(1278,508960090515800137),(1279,73753035303663852841246770),(1280,76473634987712128990462130),(1281,436895898602479645),(1282,69822679752751),(1283,140750240481341),(1284,9445818464106941382829),(1285,954831846989602900),(1286,1148555905367113890),(1287,14757962765303624187982),(1288,4169401049959085973512),(1289,30240126844950),(1290,508960090515308561),(1291,1080932637562347573),(1292,8855000172411732328501),(1293,563017029805252677),(1294,33853944816848729333661740),(1295,32989040254996),(1296,4058752127206357917734),(1297,563009333223923732),(1298,68725651431484),(1299,563003285440069692),(1300,53332555767848),(1301,9335178535359059820717),(1302,572008833883758630),(1303,436895898602676292),(1304,1134975282328608853),(1305,436895898602283028),(1306,83019436843078),(1307,1765445692438265902),(1308,47834460635158),(1309,9445881522749001547966),(1310,9371513496329654018101),(1311,53332555767862),(1312,950329346873811014),(1313,9002984002601855197205),(1314,391851654179504150),(1315,9445872506202152796324),(1316,47833453846550),(1317,4169432575154531385361),(1318,572025878662791221),(1319,73753219726077949579468996),(1320,83016819294246),(1321,562979093835128852),(1322,572025878662783005),(1323,990910679572709509),(1324,1080990362929848372),(1325,4575283472122610548780),(1326,122058542530583),(1327,9003002017000365522965),(1328,1144031959606616104),(1329,68725987057716),(1330,309519165997544756919897989124),(1331,436896998315434013),(1332,9297717512835426828341),(1333,7674764365755724210318),(1334,382838957232504861),(1335,562996686222671901),(1336,563017031214342189),(1337,38085074455495893823635532),(1338,999918976795885710),(1339,508960090381090833),(1340,572024230469419055),(1342,73753035303663852841246740),(1343,1013430876867526857),(1344,1099005867595505828),(1345,4464621031974131597329),(1346,9002984003701568995476),(1347,572025877857476637),(1348,562997787881799700),(1349,562997787881807901),(1350,9445818464106941358256),(1351,495453140528291910),(1352,4058752127208035762198),(1353,562996688168853533),(1354,936845491261546632),(1355,572024230469492830),(1356,563003284902903825),(1357,74357239914028594649227462),(1358,8523409192380991725769),(1359,1143983032882659388),(1360,1153061709118619873),(1361,1099008066617647141),(1362,38387490413869084560539692),(1363,9003002017000365129797),(1364,468430991665971238),(1365,4058752127206894788649),(1366,38387564205356125449019433),(1367,9445746396616225038537),(1368,9445872500154570481865),(1369,1153045214162190431),(1370,69827377872990),(1371,9445818456959444779215),(1372,1153045214162247888),(1373,9445818456959042117839),(1374,9076838540034976899143),(1375,9003002018649834406021),(1376,972894630654935133),(1377,4169432575156343152648),(1378,4169432588350818648072),(1379,3837386685925653004295),(1380,9076843046387409870919),(1381,1035937873579024425),(1382,1053944579265675409),(1383,1153060609606951100),(1384,8855473099851636269140),(1385,8855401035659521876039),(1386,9445818464107210006704),(1387,9445818460806795862192),(1388,572025879736934494),(1389,609139043659283615058012717222),(1390,887266306565939208),(1391,8781690634858913120422),(1392,68725181653069),(1393,9408911461862038323366),(1394,8302021240249378193558),(1395,9408852906269715513494),(1396,1085494518219325606),(1397,3837283095438514528273),(1398,9372026932528314458153),(1399,463918595878494230),(1400,4058752127208035786790),(1401,999903582626168977),(1402,1085481869137477767),(1403,9445872508950126600368),(1404,4685981958661636489264),(1405,109407715909714),(1406,9445818464105330745520),(1407,70126220906302428157116551),(1408,9408852906269715611798),(1409,4685981960860727042096),(1410,9408924973760431661218),(1411,8855391997672062066729),(1412,69825498669118),(1413,4685981958661636407334),(1414,138553499295951),(1415,1139539361270186146),(1416,1148557009174192318),(1417,1108016365787996358),(1418,73752444949314401467441285),(1419,69827377872958),(1420,633902378211998707191070949538),(1421,9445881521099733975103),(1422,15053052129185513554001),(1423,1080973869852729385),(1424,62129588469808),(1425,633902378211967181993612247202),(1426,4685936918815998361673),(1427,102266460094480),(1428,15053020599040051159118),(1429,490942942623146004),(1430,34088551628819),(1431,53332421550148),(1432,572010485097168925),(1433,572010485097603104),(1434,9408979020803647135934),(1435,45633893752854),(1436,999903580948406407),(1437,17114833111),(1438,463918594066292755),(1439,108313439215748),(1440,3837386691973973729321),(1441,65289669037080275546341511),(1442,8634058124478226407589),(1443,122609976574072),(1444,247725470047715335),(1445,1144034165945630846),(1446,1148557009710989502),(1447,140754602655920),(1448,15090008677071282683950),(1449,508960089911697440),(1450,62129588469840),(1451,140204713099486),(1452,4685981960860727042128),(1454,14314948152665208881180),(1455,727940178934492589958258294790),(1456,4649056922774018572332),(1457,140750106263615),(1458,8389484636),(1459,9335043411426850447508),(1460,549493036112371767),(1461,972895730905170070),(1462,68725651243067),(1463,68725651234845),(1464,9408965508355497582782),(1465,7969961825925885624440),(1466,69827176046639),(1467,69825297096763),(1468,1148557009576886460),(1469,9445876983410548113534),(1470,140203907317936),(1471,1040453574143418569),(1472,9076798001594171465878),(1473,906210496653181138926179958830),(1474,3837386676580274069545),(1475,247725470584791078),(1476,126457259958377),(1477,68725651152941),(1478,468430992672219143),(1479,9408974517205159870566),(1480,3837386691975651647561),(1481,3837386691975785865248),(1482,1135029716073300092),(1483,1432213958991274030),(1484,77380661380308928101482672),(1485,119687567288490562035482697),(1486,12396716470724299653136),(1487,141295566585910),(1488,8523702366),(1489,69825297104955),(1490,141295700902000),(1491,9445881516150925017278),(1492,130857387614409),(1493,1148550411634532553),(1494,9445872513900345000045),(1495,572024229395554336),(1496,3837359659931050491912),(1497,108312969494662),(1498,468396903785209861),(1499,1040449725718405270),(1500,9408924972110560551113),(1501,105011884277854),(1502,972895727079120967),(1503,972895730300346391),(1504,972895723387936791),(1505,572024229395554366),(1506,1144011620587798544),(1507,69826370846779),(1508,623995532539951399431013286036),(1509,579421832775745762476176982148),(1510,1837535725022232626),(1511,33853944816848729333661757),(1512,15053047628335000698926),(1513,68725651497020),(1514,981902380337037398),(1515,9076798001594171441302),(1516,9408947493957323702462),(1518,50583642480708),(1519,77078097884013042943230114),(1520,140754603065566),(1521,1153054008510218385),(1522,77380661380308376600780976),(1523,554003234286264358),(1524,7674777876554807648392),(1525,314474552489432276285918879799),(1527,77380587633871627650302125),(1528,887266306096152584),(1529,941309501624598536),(1530,563003286043754525),(1531,14942434715138039472204),(1532,14610393321811267543116),(1533,1004420928631717972),(1534,1004420927826411592),(1535,7423673909982550660257605573017646),(1536,14647106637931078631428),(1537,1085496165540438178),(1538,14462706768234515324934),(1539,9076798001593969074199),(1540,4501446951832817950743),(1541,74357461274957479163379847),(1542,20771662150582959212592493219796893702),(1543,8523395679932774949014),(1544,9076770979996205965510),(1545,42041825443638678169279933591151755396),(1546,74357498236005667501826182),(1547,9076843046387410583686),(1548,8560262142083443769477),(1549,463901001746030614),(1550,633902378359595187678180262094),(1551,69823657410009289765077124),(1552,1144046262788169902),(1553,3837359659931050475552),(1555,12027664488512367419431),(1556,33853944681730844303654916),(1557,2271899774345981467347977513771069),(1558,463901001544548359),(1559,468430992672694351),(1560,981899631557910648),(1561,1148538315999994054),(1562,42374132388109497791028127430919815206),(1563,1076486768202145926),(1564,436900845800652817),(1565,62871669796863084250407044),(1566,68725718556712),(1567,9445746397715736682697),(1568,1153045214162182345),(1569,9335065929974743072916),(1570,127556503502957),(1571,972894631594852500),(1572,968356942006222888),(1573,1153060607593250989),(1574,25994192765705135744663556),(1575,4169450606599229276177),(1576,7785431311700773118084),(1577,609136020532996765652469596294),(1578,508963389319012425),(1579,572019281996005438),(1580,995412079304810661),(1581,135805256892580),(1582,172882219891445379294602827415091323215913),(1583,3837386689776091471910),(1584,1080930438069428264),(1585,1099008067021627556),(1586,1013430876733251732),(1587,9445818464107209556049),(1588,797199263834407016),(1589,572024230469419087),(1590,1319612970976264268),(1591,9003002018649968648388),(1592,77380144848956865694474416),(1593,563003285842878496),(1595,9445818456959444771017),(1596,52232909922324),(1597,33539064520742),(1598,1099002567047020649),(1599,463901001544704022),(1600,549493036112338997),(1601,9445881516150320775343),(1602,1153061707238989974),(1603,990910679573217428),(1604,20605184110272661390041568142279671836),(1605,14462706763836066160646),(1606,1013431976714756304),(1608,9408884439714182586569),(1609,9445881521099398504670),(1610,1013431976714764369),(1611,1153060609606951132),(1612,9445881514501254799550),(1613,1148550411231887568),(1614,3837386668333064380454),(1615,617050328453922884),(1616,77379554490087314904563862),(1617,8523368657784919343254),(1618,1099005867595432068),(1619,65289853477479070691205180),(1620,1153061708313141438),(1621,1153061708312993982),(1622,1153061708514320574),(1623,9445872513900345131181),(1624,4058752127208774099017),(1625,9335065929974743187604),(1626,9445746397715736682641),(1627,9076770979996205965462),(1628,1153060607593390268),(1629,9002984002601856114836),(1630,8302007727800557535380),(1631,9076798002144061571207),(1632,999917878962151559),(1633,9335151512112833773732),(1634,9076770979996205637767),(1635,11510719356631177900184534381050001778005132853254),(1636,65289853454939626171441202),(1637,81917643235378),(1638,1139528917520589001),(1639,9002997515050206584980),(1640,972895730905194631),(1641,70126220906298579530875015),(1642,140204712976606),(1643,1130525566757953671),(1644,1139534415682830552),(1645,123709488177287),(1646,562980193548083220),(1647,7969948285436699934852),(1648,8302034753247350726857),(1649,9445881516150522306761),(1650,572025879736934462),(1651,1153061707440685264),(1652,54432000286740),(1654,1144032512986611838),(1655,1013430876934635727),(1656,1153061706366836926),(1657,7969930299079227113605),(1658,562996686356914205),(1659,9076798003793396162695),(1660,14228299911),(1661,1153061709319905468),(1662,77380661380308926490812592),(1663,81917643251765),(1664,65289927291497307614773383),(1665,972888030498160775),(1666,563003285440184388),(1667,38085074460002242498510924),(1668,1108005919353659542),(1669,9076798003793396162710),(1670,990910679573217476),(1671,1099008067021463748),(1672,127557510398084),(1673,72846340934460285912645768),(1675,1139543211977179324),(1676,140204713058524),(1677,9335065929974743187652),(1679,423386197419933718),(1680,981901280825409620),(1681,1144046262788145329),(1682,9408911461862038323398),(1683,589329584920792348176835461254),(1684,9408839397120100843670),(1685,314468809833471633321831620652),(1686,13221855397),(1687,1842018980395655174),(1688,8634089656273023344775),(1689,1080990362527146057),(1690,8191336258459235664014),(1691,9002984002601856041107),(1692,8854932610720404930640),(1693,563017029805056045),(1694,2150175605558518084894544191930412),(1695,15053110685878018891834),(1696,563000534513369133),(1697,131957436235919),(1698,391858251249369095),(1701,140750240579633),(1704,4686036006804967399511),(1705,47832447107091),(1706,3006791),(1707,118211795820692),(1708,563017029335531597),(1709,4021858626415561875526),(1710,121502545199184),(1711,508960090515283985),(1712,1153061705090981983),(1713,9261373532570748764310),(1714,631423777755100336306609701014),(1715,1004372544080191591),(1716,572025879535558743),(1717,563003285574426644),(1719,13503584176538181550119),(1720,4464607518428148080678),(1721,127008023134409),(1722,1918587496001439842308),(1723,9076798001593970114583),(1724,589329584920792349826102902918),(1726,549493036716564530),(1727,633902377326325248144136011856),(1728,990909030104334484),(1729,990909030104375444),(1730,1315079681783144452),(1731,572025878662840349),(1732,1139548160853287132),(1733,1148557009979580604),(1734,77078245480481981489201327),(1735,9261364524271848161428),(1736,1080973868241920017),(1737,981897982155816976),(1738,563003286044188752),(1739,26296165952668867930267652),(1740,9408852905719624155286),(1741,508963937866604583),(1742,572019281391935567),(1743,1139534415213011140),(1744,307043285955930541509908742220),(1745,69823657410009289765052548),(1746,69826371084375),(1747,15053002574194771812358),(1748,314468810017979606455237853228),(1749,8634089656273022886021),(1750,9445872513900345000109),(1751,53332622811168),(1752,119311306784854),(1753,30829305680793252013326340),(1754,1571814550109012044),(1755,32038674249289996760563716),(1756,9298059812248247607377),(1757,8892402627796626940069),(1758,1623493642813708484612),(1759,572017631654699070),(1760,4169459613798484222000),(1761,1008926177124515936),(1762,32039854985043494433767428),(1763,4058752127205888016406),(1764,4058752127205888040982),(1765,77380661434355422500454590),(1766,1153045214430683344),(1767,4503229787095005882048728666259588),(1768,18135842874295424141901830),(1769,4686022496006420889679),(1770,4685981958661636603942),(1772,968384430870790289),(1773,1918587497101152796676),(1774,14610298741271156154444),(1775,13503521126143398363185),(1776,562996686692458525),(1777,1067476821644869837),(1778,2150158272886700121074966288449540),(1780,990909029500354708),(1781,120960574890117),(1782,74357719596934552016502918),(1783,88255421988844984502124548),(1784,2804224892711754342406),(1785,563003285440184340),(1786,37480611392548597236351004),(1787,572025878663061566),(1788,140203907670214),(1789,123315119636695131959779413),(1791,135255031472341),(1793,262474119257666047147497807878),(1794,3911169165220282744908),(1795,122106119944511073196294188),(1796,463904850171043881),(1797,3837386668332997222408),(1798,1182070179405121750161691111851237397219213316),(1800,72846304040972138493558980),(1801,436895898468065297),(1802,3837386685927331012676),(1803,436899746758762513),(1804,9445881521099197178046),(1805,262471398990104447652812963846),(1806,30830486416546749686530052),(1807,1099008067021586604),(1808,1819521326512750642),(1810,549493036447842323),(1811,140752589611216),(1813,1787996129121157170),(1814,4685914399718014181426),(1815,1013420427144495249),(1817,51683154124870),(1818,8560257638483816398993),(1819,1062977070576607396),(1820,179771359150084),(1822,31435871762645741338026025),(1823,14610384314611744284750),(1824,468400752277233669),(1825,68726725238869),(1826,122060287959238),(1828,7969952820925856006280),(1829,90713736257586),(1830,2292187139941694766760776815820844),(1831,69827377856572),(1832,50583374045252),(1833,4058752127208505663561),(1834,572010485164728400),(1835,4685981954812607651913),(1836,743151116342337544),(1837,1035941177416278159),(1838,1099008066618687525),(1839,11544076437),(1840,563003286044237904),(1841,891803995751981191),(1842,68723436593188),(1843,572024229798355023),(1844,1643872141999194156),(1845,17614380569794184447873832396580339716),(1846,549493036112338963),(1847,3837206520499544596488),(1848,2150079035656061487387155575750660),(1849,7181320242),(1850,68726725271643),(1852,68726724976693),(1853,119688342123810798424244268),(1855,4169459613797343174701),(1856,508967238012370989),(1857,14647106647829904506884),(1858,5719941592802475300182913255178258),(1859,436895898468458528),(1861,4612235519711716900941),(1863,468426593351049284),(1864,563017029469773901),(1866,103913848496181),(1867,3136266277794537988117),(1868,138546988802140),(1871,243207025671061508),(1872,4021858607171692167176),(1874,1085491218744918212),(1877,25692699257109127823933444),(1880,69825297080375),(1881,21103644512121195802076228270145191940),(1883,9335070436322008604836),(1884,8032114009535311401130060018925604),(1885,3837170491702525632548),(1886,382836208453361669)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2506713,get4 s2506713 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2506713 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13862e9878f0f75 0x174c0c783171615 0x19d4324869b0f1e 0x1d1c3df87a50a22) (w 0x10a47398e3f0f12 0x150e26b849b099a 0x138632484e10d35 0x19cc44a86d9072d)) (q (w 0x3a121cbc81509c2 0x1d9438b87450572 0x8cc34886490f1e 0x6e42c483970c46) (w 0x11bc02080471146 0xee41da83bf0a1a 0x5d413180fb0a86 0x133424d84d70462))) (q (q (w 0x714739825d088a 0x1c427f818701be 0x3ee21480871526 0xed41df86f70501) (w 0x192423781f301ee 0x5d414d86951c1a 0x31e413384cd09ae 0x2a4c2238449131e)) (q (w 0x9446a28e731d7a 0x8341fd41878852 0x20c0b0818513c2 0x1bac37f825102ea) (w 0x20c34a82648107 0x2aac3c886490cf2 0xf041df834302ba 0x135c71f83b9076a)))) (q (q (q (w 0x39cc54984cd0886 0x1bac38f86ef1a5e 0x9446a2818701be 0x3ae2041cebd0852) (w 0x1e4448c818d04c6 0x1bd425187af0c92 0x37ec75e80df0dde 0x39cc6a281871a5e)) (q (w 0x1d220aec42904a2 0x98c14d82371d76 0x15246a086a102b6 0xdc428883890722) (w 0x1a820e2c7ad04a2 0x9940ba81ad037e 0x6d20dfc36704a2 0x1d240c289e1041a))) (q (q (w 0x19e40df82630542 0xd1c55587910c92 0xee41da83bf05da 0x11140ae81c506ce) (w 0x1f046fd871f0106 0x1bac37a86ef0ef2 0x1c40c380df1a5e 0x39cc75e80871526)) (q (w 0x3ec21482511a8a 0x1ae42f58e208107 0x3ee0f881ba810f 0xbb40aec7770e65) (w 0x10402383471bde 0x41dc83b508de 0x37bc023846e830f 0x27e4399830f00ca))))) (q (q (q (q (w 0x6fe00081870f12 0x386a0e2c65d0ad9 0x20c43941f381ba 0x8de2f48aaa8463) (w 0x19b4366887f116e 0x1b8c3418aa1058e 0x9dc3d08e2c84bb 0x1bdc07b825908de)) (q (w 0x974445850d06e2 0x336424a887705d6 0x13fc43e8881037e 0x11241c784bd18f2) (w 0x15b2140c429088e 0x104c2ab42b98b5e 0x3dc5964397893e 0xfee12c8e2d0783))) (q (q (w 0x1bdc0148023036d 0xa04444449f9aa6 0x21fc13088848503 0xa2470e44e19116) (w 0x7c1a44543804e 0x15fe0228dee8abf 0x15fc23745c58316 0x1cb437680f90316)) (q (w 0x1c0e2f281808aff 0x127c3bd818d0635 0xbb439a876f0b8a 0x1c4e1b4836f1106) (w 0x1b3238bc5cb1cb9 0x161c2f4864513de 0x46239cc18d1556 0x60c1304497892e)))) (q (q (q (w 0x160407d86268ea3 0x6146b7874509c2 0x19246f782570306 0x1bbc37587910e56) (w 0xc3c19c833d0dee 0x14441b784a30e26 0x10a42bf87a50f8a 0xf04158812081f7)) (q (w 0x9c27f80fb01ba 0x283a07dc88b0ebe 0x2bbc6a980070e26 0x11a407d818d062e) (w 0x51a07dc0270852 0x6d40be81ef03da 0x1b40af81d50b02 0x192412b82711bde))) (q (q (w 0xda425184a50dd2 0x1e44395851106de 0x1bbc37587210f4a 0x3e46cb857f0dee) (w 0x3ec23787390172 0x9c22184ff0852 0x125a07dc88b0ebe 0xcdc4ae806104ba)) (q (w 0x11bc07a80b90dd2 0x3ec1b383b9030e 0x10a4230843f1116 0x3ee01380d909fe) (w 0x199c090c5610571 0x51e43f894f110a 0x7820afc0550581 0x15404641d580aa)))))) (q (q (q (q (q (w 0x78602a89b0811b 0x27aa0f7c05512a9 0x154345425d80aa 0xb0602a8b0e8573) (w 0x3a18bc0551645 0x1540fd400f80aa 0xce602a8acc83f7 0x6200ac0550029)) (q (w 0x154457401980aa 0x189e02a8bde894b 0x2c12345c0551805 0x1545e5477580aa) (w 0x81602a82048ef7 0x36aa3d1c0551a61 0x1545a247af80aa 0x15602a86068f63))) (q (q (w 0x1602303c2e5028d 0x17141a982570e5e 0x150c144877d1a8a 0xa2601384290afe) (w 0x220414480dd1001 0x3ec303850d0a16 0x1d7c2bd42898502 0x150e041888b0d06)) (q (w 0x7c3b5873b0575 0xe541c587ad04ae 0x144413d82791aea 0xee42348e1b1a0e) (w 0x63439c8d53158e 0x126c44080a30a86 0x222c07d8445097a 0xa0427f84290ebe)))) (q (q (q (w 0x1c4041868f0462 0x35d41c5855e81f7 0x150e1ff81f3121a 0x6a41cb87011109) (w 0xd2457581f31aa6 0xf7443b83ff0a86 0x1b8c66c8557092a 0x111425e887d1102)) (q (w 0x8c414084ff0852 0x1434285868f0106 0x16021cbc07101f6 0x188c315808704ae) (w 0xdc41c483910abf 0x1bbc37a8881028e 0x11bc05c80f90dee 0xe5c17280270512))) (q (q (w 0x20c11882810852 0x3ec286850b0d1e 0xe0c442428980e2 0xb9c1c888770abe) (w 0x220437183710712 0x127c37786f510fa 0xa0427f8429004e 0x3ec286850b0106)) (q (w 0x6345638d5300e2 0xe5e34782310512 0x2ed46ba888103e5 0x354c5638397088a) (w 0x3ec2868289031a 0x20c03884290502 0x21fa07dc68f0462 0x1922140c88b19aa))))) (q (q (q (q (w 0x20c1404289972e 0x1c407d850709fe 0x191410c8274872f 0x63455585870bf6) (w 0xb9c70b86fa8abf 0x140428283710712 0x35d4221807101f6 0x1bac3958def093e)) (q (w 0x6340418d53158e 0x2aaa2bdc231004e 0x15ec1b585bd13da 0xe5c0c68d53158e) (w 0x2ed4074436b8462 0x63414043979aa6 0x1d0c38383970af7 0x111426784cb1102))) (q (q (w 0x13fc041842906d6 0x140428385050462 0x127a1b5c07101f6 0x22040df8b290af6) (w 0xdac22384490996 0x8c427f80830852 0x3ec28085070a0a 0xa241e040fb80e2)) (q (w 0x127c37b8185017a 0x6fc144c76b004e 0x14141b88ddd0f1e 0x11ba1b5c5010a0e) (w 0x35146cb82891b4e 0x1524320863d0272 0xe444448e910d42 0x20c214838905ce)))) (q (q (q (w 0x1c4283850501f6 0x244a2bdc0270886 0x15ec1b545c596ca 0x171404180710852) (w 0xdae11880fb0886 0x11122bdc1f102f9 0x10a41b58d051462 0x1046f7436b81f6)) (q (w 0x36141a9846f008e 0x98441f435387f2 0x17ee0b688551092 0x188c2fe82330c55) (w 0x11bc18787128c0f 0x1c421480f9037e 0x7d42e941bf8106 0x6d2380c6991232))) (q (q (w 0x1c042c086070af6 0x20c1388def0682 0x1c0612b80710946 0xa9434f81f11d41) (w 0x37c46f781850e92 0x192412b870108de 0x1e441b8872b0946 0x1bd437487c11bf6)) (q (w 0x6fc37b86ef0dd6 0x20c2bf87c500e2 0x1b745d3469f8852 0x222c43f8885058e) (w 0x2dbc2c04497892e 0x2574030849706fe 0x1bbc37480f5066e 0xee4286818708de))))))) (q (q (q (q (q (q (w 0x118421f80dd0d3e 0x1c427f80830852 0x9c221823101b2 0xaec13e869c830f) (w 0x128c32487910ed6 0x7d469544979a0e 0x125c28589c313f6 0x2f46a983c1030a)) (q (w 0x11bc1dc81bf1aea 0x1c421481871b2e 0x110c118836b0106 0x22242218b65004e) (w 0xa2205ec0fb0106 0x1cb43cd878106a6 0x14443d287a70f5a 0x27ec4444187804e))) (q (q (w 0xda41738391030e 0x1c421480bd06ce 0x8c41b580fb0106 0x135c44440bd8886) (w 0x377a0c3c49b1a0e 0x39046d486c10472 0x19246ba825704da 0x62c0c287cb07f6)) (q (w 0x1c341cb87890f1e 0x19d426d84d71c7e 0x126c04184291bf6 0x150c1a941bf80e2) (w 0x1dfc06e80e303e6 0xdc43c5890d0e6a 0x10a4222849b0106 0x136440c41f380e2)))) (q (q (q (w 0x1c40c381bf03e6 0x11141b580fb0106 0x61e2148231017a 0x1e4438e80c10e95) (w 0x188c34886970c92 0x9c413984e10472 0x39045da8183030a 0x126c04184db1b2e)) (q (w 0x2f428683bf088a 0x61c1dc846f076a 0x2224214823100e2 0x2da2060c0fb0106) (w 0x136c40841878cf2 0x2f422280c11226 0x174a05ec0fb0852 0x18f434c869d054a))) (q (q (w 0x1943dc8b8d1422 0x1d0c37b8aef061a 0x1a82060c37113f2 0xe241c885490272) (w 0x140428280dd0182 0x341401384cd00e2 0x1cc46c240c18852 0x35d438583f91136)) (q (w 0x3a6041842901d2 0x3040748b3d10e5 0x10a46828881004e 0x20c44480bd0106) (w 0x17bc15d40c181f6 0x19142af8b6f04ea 0x6345558587077e 0xc34389851081d3))))) (q (q (q (q (w 0x1d8c06080e90772 0x37ec2bf87c50f4a 0x136c22280710dee 0x2b1c0418bb51aea) (w 0x8c405e818d1aa6 0x222404188810852 0x18a2038c0fb0106 0x3c41440bd8b02)) (q (w 0x1c40418a888183 0x1c607d80831112 0x20e2d885ff1a49 0x2d72074c0410371) (w 0x34ac68340fb8de6 0x3c00c87d8837f 0x8c600c87d083e7 0x3c00c80150fb5))) (q (q (w 0x1b7436d88f684db 0xa261288d4484e3 0x3021a9c67901f5 0x15ba060c019002a) (w 0x3943ff436b8bb6 0x1c4214844710ae 0xfe60728814872f 0x1f0a1fdc0e51035)) (q (w 0x320a24bc00f0032 0x34d40aa45118596 0x99204bc103012e 0x1d2c3c845438c82) (w 0x3c00a82308abf 0x150e2a1869c8463 0x11ba2bfc0710ffd 0x350c0aa4691861e)))) (q (q (q (w 0x75433682c90d9a 0xb2c6c642c9862e 0x3214164469f8cda 0x1a4607c86908593) (w 0x261a380c07110ad 0x136c406470b8cce 0x1c4e03888588e1b 0x4dc14f87991b79)) (q (w 0x263c13384490052 0xa24128857f01ca 0x1c421487010e26 0x133c40d4071872e) (w 0xe5e50187fe826f 0x6a2bfc0291d55 0x1c060078019002a 0x12a2389c36705d9))) (q (q (w 0x15fc134471d8cee 0x5424b457f8892 0x7ce00a81f2892f 0x662398c5ef0c51) (w 0x1dae6a983c10422 0x37923d3c2b102a9 0x1cfc0cc47ad85d6 0x1eee2f986c08e7f)) (q (w 0xc3c23780410689 0x220e0f882649027 0x1ffa44dc5f30c49 0x8445a848af9526) (w 0x24363a08a36918b 0xb6a1c5c38b0685 0x94473949118d16 0x103417a835c929f)))))) (q (q (q (q (q (w 0x25760fa80fa92ab 0x350c0a949638432 0x3fc08188b4930f 0x26c629188a89347) (w 0x22a24f5c6090c6d 0x1cfc59449ed8a56 0x283e1c683428e7f 0x2faa51bc4cf102d)) (q (w 0x1bbc6ee4a7b899a 0x2a4e691858c9513 0x2512563c1e50c49 0x3fc41449458b9a) (w 0x2c162668e50959b 0x1b021bcc05b06f1 0x2c6418b4b0b842a 0x17641798570961f))) (q (q (w 0x27b629989ec9633 0x52591c4ab09e9 0x13bc0604b2d8646 0x17a42c84b3d89ce) (w 0x2d461728c44968b 0x9445adca6f102d 0x26525b4c89f16bb 0x205a5cbc4d7098a)) (q (w 0x2f6e4908bcb8546 0x2d82533ca67102d 0x2fae13c8bdf8422 0x15025f6ce690ba5) (w 0x19b44c34915922a 0x300e209855a930f 0x2a82612c40f0c75 0x22a434489af130e)))) (q (q (q (w 0x15542ac839d19e2 0x261e16385250d9a 0x94463aca6f100d 0x33560ca8db6991f) (w 0x23e25a2c3051689 0x19ec54b4ceb94ce 0x345604781d49a0b 0x25cc371850711f1)) (q (w 0x13bc4544d1d8d1e 0xf2c4544d2389ce 0x34d61ee83429a63 0x155462084e71151) (w 0x351e46489571562 0x2ac26a4c3310b2d 0x353647c88c912ae 0x353e62085191151))) (q (q (w 0x23e26b6c60b13c5 0x35346a74d479a8e 0x23e446489571a8e 0xbcc0e286aa92af) (w 0xaa20e2c6670bc6 0x7b43ad42a98eaa 0x3536024846a9a8f 0x353e295853303e5)) (q (w 0x21a26b7c1791d65 0x235c235486981f2 0x35bc3fd826491af 0x1fee1288e090566) (w 0xcc22bfc2510afd 0xfcc5754d7b80ae 0x36360b1815e9b0b 0x18343644d978d96))))) (q (q (q (q (w 0x203c3fe82c102be 0x28426d3c683055a 0xf544f34dab80da 0x1fea6dbc6830d92) (w 0x39407386eb0eaa 0x15fe23680f70afe 0x1d2c3de475590d2 0x36f63d988a48ff7)) (q (w 0x57a6ebc4ab0181 0x7f40c04ddf8bbe 0x59c6ef89809bcb 0xc0c15683a29bbf) (w 0x15b42b7803b1a5a 0x158433385d70b5e 0x33ae3718cea9a5b 0x199c2b687030ae5))) (q (q (w 0x23e437189568e07 0x34b448d4a6794ce 0x10fc19b886d0b56 0x24140388a6719d6) (w 0x16602c859294cf 0x1e12533ca67110d 0x10a422389151a5e 0x192c327858c8f0b)) (q (w 0x19cc16d86af0c5e 0xeec6df86bf0562 0x132c25f86b11c06 0xc140248785097a) (w 0x10a428389d9125a 0x1ec4201863a8c5f 0x15b4342868b05e6 0x2b3c4258ceb8ade)))) (q (q (q (w 0x166433385610bae 0x139c62083849bcf 0x20ec24a898d09de 0x34b42cc862f1bce) (w 0x269a317c43f00e2 0x269a6f3c2c10c06 0x212c34549a78b32 0x5c43338cc29bf7)) (q (w 0x269a661c59902d6 0xaac160868b0c06 0x18be0388cc30c5e 0xb6c325864f1525) (w 0x1afc15886730d5e 0x380c1d883bb1b7e 0x1e1425e84cb097e 0x276449683050092))) (q (q (w 0x1e1635b84290a0e 0x269e34284e70d5d 0x12545588c41051a 0x269c24b4a9391ee) (w 0x218c24a8ab11882 0x269e3338a930b52 0x269a549cb1f10b9 0x18bc54985990f0a)) (q (w 0x20523c2c07114ce 0x29f24d3c7ff0b52 0x269c072899f05ca 0x199c2b08785052e) (w 0x299c03885990c5e 0x212c32e8cea8c5f 0x1e162eb8667159e 0x203c6388a0311e1)))))))) (q (q (q (q (q (q (q (w 0x175c3c282ab0d16 0x166443285a91206 0x10a431788c1107e 0x1e12317ca6700e2) (w 0x212e2cc8d2d1986 0x29f643885a9123d 0x33ae40f85a90bf5 0x6400782dd0e05)) (q (w 0x279c6db84ab002a 0x26041d48ceb1b1a 0x158453e866d12b6 0x212e2cc884b0cce) (w 0x330c4f3c68b1bcd 0x2c426dfc2ab0b32 0x18366c682c10c1a 0x212c6df8a7d19d6))) (q (q (w 0x1a2c4be484b887e 0x175c56782ab0582 0x20fc2cc85a91206 0x212c48488650d06) (w 0x18be53380710c5e 0x1664661878510ed 0x215a425c62f00e2 0x212c4bec8850b52)) (q (w 0x212e3178a6700e2 0x2c4634586030c65 0xaac41189e712f9 0x299c03885991096) (w 0x18be317887f0c5e 0x169c5c48d2d10d5 0x18bc21f83370b5a 0x171a317ca6700e2)))) (q (q (q (w 0x150405c80e30092 0x10a422389d9125a 0x269c2e3c4cf0a0e 0x1b5c53e86e311ee) (w 0x171c3ff484b8dc2 0x16a442545c790c6 0x1b5c53e86e30b8e 0x16a448145c78dc2)) (q (w 0x171c038484b90ca 0x31822e3c62f14ce 0x18bc37085c70b5a 0x242a2e3c07114ce) (w 0x166442185a90f0a 0x230c487807110ce 0x141c5d0462f8b8e 0x1b8c36b88f3122e))) (q (q (w 0x2c42317c5c70c5e 0x16a448585d70dc2 0x18bc15582c110ce 0x1c42cc88ff1086) (w 0x219a317c5c7121e 0x243c038862f0b5a 0x21343c245c78b8e 0x18be46485b51192)) (q (w 0x1a3c4ab85070afd 0x221c434890f10da 0x20922bfc429113e 0x44c4d1846f05f6) (w 0x27b416480f50222 0xf441ae4825909a 0xf412686130152 0x44408781131346))))) (q (q (q (q (w 0x1b342b38565043e 0x27b441282db0592 0x58c6c689810bc6 0x10a42bf89230cce) (w 0x18bc464884d0af2 0x167c3c2891a8153 0x2a44368599109a 0x227a054c8c90b8e)) (q (w 0x21b421488870eaa 0x6346ea410f921e 0x43e347810e843f 0x246c087859f10d9) (w 0x2a437089731a3a 0x21aa054c5c70d1e 0x166442e881f0f0a 0x1b84435410f80e2))) (q (q (w 0x168c2cd810f049b 0x2a62e380a900e2 0x394087ca1f113d 0x159e0728a1e8acb) (w 0x221c40b82970ac9 0x1ffa2bfc0a90acb 0xa5c42c825114da 0x15fc03885a30152)) (q (w 0x1c42d188570b8e 0x227a054c5c70afe 0x1694186842911ae 0xb241d489ec8aff) (w 0x199c0b1898112b6 0x10a423780f519f6 0x15fc491884d061a 0x221c05485c710da)))) (q (q (q (w 0x2c9447c45658aca 0x10a42b286e312e6 0x159605485c70d1e 0x2a42b285a100e1) (w 0x178c4c040a98b8e 0x15fe2da87848acb 0x2bda2e3c63d152d 0x330c42446138832)) (q (w 0x543e4462f8b52 0x32823aac019001e 0x180c16047858a46 0xbcc4fb48258c66) (w 0x17fc3008b4a90d3 0x279e2ef81d492af 0x15ba122c2451529 0x2d124fbce1f03fa))) (q (q (w 0x94c7354a678306 0x318a536c64504aa 0x148c2a84a958b5e 0x133c4034af78802) (w 0x14ac29987549623 0x1aac32e8e1e964b 0x32860728806968b 0x3822661cd6f04c9)) (q (w 0x7f42ba4d1d8562 0x36fe0328a109a5b 0x39326f3c5ab1b81 0x5d41324dfd8bda) (w 0xbec4db81189c03 0x1940dc49b780f6 0x2541158d489c1b 0xdc59f422b8132)))))) (q (q (q (q (q (w 0x2a762448a9c806f 0x2c6259fc5271a51 0x1b745504b198b6a 0x128624684a09543) (w 0x2c0a309c6df0c25 0x168c7054b038b36 0x51e34781469a53 0x369a3ccc2590f31)) (q (w 0x4404b4d498dae 0x25162dd8944812f 0x37f24c3c6dd130d 0x88c1154da78b7a) (w 0x32760c98c9c8457 0x66a002c0050ed5 0x1146f8419b861e 0x1e6621887988ed7))) (q (q (w 0x1e826f0c2a31bc1 0xdf404b47a18b7e 0x1a065908680812f 0x37c61f4806b1b89) (w 0x1abc358868713cd 0x100c304863893cf 0x26c628c89b09bfb 0x18924bac5b512e9)) (q (w 0x35542fc4e0b83ea 0xd0c6f883449aab 0xb947524df18b56 0x55e16581569c1f) (w 0x35b214ac12b0529 0x1d0464542cb8cda 0x35b6072880e9917 0x30204cc099033d)))) (q (q (q (w 0x168c4784e1b8a66 0x168c4354e1d90c6 0x16a447b4e218b36 0x168c4844e2390c6) (w 0x31845494e2990e2 0x18bc40f4a93963e 0x28b453386c48c5f 0xc0a630c50713b2)) (q (w 0x1552716c34b0736 0x33ba718c4e70a32 0x7f470f4cef8802 0x2b8a0fec561152a) (w 0x5b40b888550bfe 0x22142cd887e95c7 0x391e1768bdc9c77 0x2b32726c7830635))) (q (q (w 0x145c1464acd8206 0x231c2cd88c09ca3 0x39ae423893e9cd3 0x310a73bc6850d55) (w 0x1b3c24787030072 0x39f62b085b105ee 0x125a742c4090aa5 0xa02744c4e909e2)) (q (w 0x256a140c4ff0a0e 0xe422b4e8d8c1a 0xb6c12081fa9d27 0x1a0c458894283f7) (w 0x90c16d48b18cd2 0x1d5e3ab85469d37 0x150448a842f1639 0x3a760488154922b))))) (q (q (q (q (w 0x13bc6904ea38a46 0x16c43674ea789ce 0xf240594ea98ac2 0x15d2755c09102aa) (w 0x3ab633485e305fa 0x3abe27484f11151 0x308661083c70b2d 0x3ace27484f10e01)) (q (w 0x13c475ac5e31285 0x10bc33d84a89d73 0xa7c3a44ebb8a16 0x13c46a74ebf8532) (w 0xaf43368e8d169a 0x2d3633488271146 0x25ea760c25304cd 0x36dc7574a6794ce))) (q (q (w 0x3182761c66d1d1a 0x11c2630c5071266 0x12e07c82790096 0x188a762c3cb0b2d) (w 0xfa43144ec78b4e 0x5400c82dc9d93 0x3b2e18082fd070a 0x582766c4271b05)) (q (w 0x360a767c25102ea 0x13c40604d8381b2 0x10bc2364ed189d2 0x3aa76ac50b1da7) (w 0x39ea76bc6eb0e0e 0xfa431586290ba2 0x99273dc78b0b02 0x18c276cced7004a)))) (q (q (q (w 0x2cc45cd46318862 0x11b25cdcdaf0a8e 0x3b6e76b8e9f0862 0xad476ec18513c1) (w 0x3b8626989949dbf 0x3b8e07780f11009 0x11b421788b91cf5 0x2b604480ac9173)) (q (w 0x18c43398a791d9d 0x1f0c27f86af02f2 0x1b8c66c82970532 0x1edc00d898f143e) (w 0x29e63ec87d50fa6 0x108c045c08b0155 0x39f416082d5006e 0x10dc3578dad1a36))) (q (q (w 0x5a442380150d0a 0x29e400986e30ab6 0x12442768669022a 0x29e607880ef01b2) (w 0x1b8c73ec1691d95 0x32cc21b8c4309da 0x156a53cca790922 0x13b43718cd91cd6)) (q (w 0x5253cca790922 0x34aa621c39b0796 0x39ae28586bd1d92 0x18c43de82110e95) (w 0x10c407b8d530782 0x287c0f682511ade 0xa644318ee5931e 0x3b8c50f880d007e))))))) (q (q (q (q (q (q (w 0x2d22771c8f301b2 0x9447728b4981f2 0x119437a80869dcb 0x2ddc13b83c10316) (w 0x3b941598c7b178e 0x3b9e128898f02f2 0x5143778ebb1cf5 0xa6407080db0266)) (q (w 0x23cc773880d028b 0x9445a483c50b4e 0x1b0c23280869dd3 0xacc33e8bc704ee) (w 0x9445a48d6f0dea 0x3bae0d18e6a810f 0x21c6a983c10c62 0x287c132802502ea))) (q (q (w 0x23cc4318ee91ddb 0x3ba61e285a704a2 0x23cc4318b490289 0x3ba44b44eef84a2) (w 0x1af47054ee98152 0xc3c6d94e6b9cd6 0x22e631888b908e2 0x20326d9c1751dd5)) (q (w 0x1f445f83c51dde 0x98c0dd823b0fde 0x18443188f31dce 0x14346d94eeb8232) (w 0x354c1e08631117e 0x5cc01280871d52 0x388c7758a1f04ca 0x3b8c12888f310c6)))) (q (q (q (w 0xaa26d9c8f71dd2 0x1bcc5a48ee5028a 0x22e473581e710c6 0x9e447985a7078a) (w 0x94413b82b3056a 0xa24726846e8553 0x370c2138ebf0762 0x13a4278845b101a)) (q (w 0xaa445f8deb05f2 0xad447986690d1e 0x22e600e825104ee 0x1d2c21887bd0c61) (w 0x99443181751d9e 0xad4159801d1172 0x3d407f8277100a 0x23cc2bc8ee91b66))) (q (q (w 0x1ef647b8ee304a2 0x1a3c15480f71dad 0x398c3f742a98152 0xd145618183060a) (w 0xaa4013801f176a 0xfc4798ee7028a 0x3bb41e285a70206 0x94447985a7078a)) (q (w 0x25a468188be828b 0x1ef40818863028a 0x23f447b88951dc6 0x2a453c887d11f2) (w 0xb7468d41458af2 0x3c00c838505c2 0x24ec20980150553 0x1244276855b02d2))))) (q (q (q (q (w 0x22e60a287bd8dbe 0x1bd253cc74b17a1 0x3b945e8c0db01c2 0x23cc40682991d7e) (w 0x340e76f82511692 0x9940b985d71529 0x225412888631a06 0x51445c88fd0cd2)) (q (w 0x22e43de887c9173 0x2f4475f4145828a 0x2d245e8c8091173 0x94442f8ee71dbe) (w 0x236443c88d51122 0xacc3fd4d038152 0x10c407b83c10c62 0x9940128175010e))) (q (q (w 0x22441288edf143e 0x217c46a88d91a06 0x2f423fdc0a910f2 0x199c54a4bd191aa) (w 0x36ce0b989511a07 0x393630c868f131e 0x39345e88db304c9 0x22441288edf1692)) (q (w 0x1a3c42f87fb0c32 0x2a40a2887911be 0x16d468789ba8ff7 0x2f4633485d705ee) (w 0x13a4687c43708a9 0x3ae41464db38cd2 0x9e407a82c90a66 0x36cc44e8251031a)))) (q (q (q (w 0x3936424816305ee 0x14cc4f68eaf1d69 0x39ae07787d49cc7 0x3ad65558d6118bd) (w 0x377a75cc29f16c1 0x265c3664ddf8c1a 0x3a244cbc52b12b6 0x32b42ee8669092e)) (q (w 0x2f445924ee3858e 0xb0450f8c8501b2 0x3d42ee8cfb052e 0x2f46128818d04f2) (w 0x6345e8830d1d69 0x265a5e8c2c70b46 0x3b8c5e8826d09d2 0xb1c65685dd0cd2))) (q (q (w 0x265c49d8384932f 0x265e2ee82c7195a 0x2f461608d4f0a21 0x2f444ad84e903e5) (w 0xb1c65685dd0cd2 0xcc24cbc997104e 0x2b8c2cb85b3079e 0x377c009816d02e2)) (q (w 0x19b42ff86831926 0x265c33484610d6e 0x53425a812c95c7 0x3bc16e809502aa) (w 0x25622a8abf08b2 0x5440a683d70a69 0x14d62d781fc87af 0x3540a64d4f8bae)))))) (q (q (q (q (q (w 0x60c13c80f5012a 0x25c6f64095845a 0x195432e83c9078e 0xb0c2ef86ad0c6e) (w 0x377e30082db03de 0xb6a6f6c64308d5 0x3ba670482b11bf6 0x21c442a89091146)) (q (w 0x21343348ec29dd7 0x2c9471e826c9d87 0x2f4428884ff0a56 0x33ec1638cad0582) (w 0x124c77185dd1712 0xe142748d1897a3 0xb1c65685dd17a2 0x22740c68eb497a3))) (q (q (w 0x21ac71088c715a6 0x11845e889030926 0x272c0aa4ad3858e 0x272e0478eab029a) (w 0x3040ea852b0a21 0x32b415682ab1046 0x33ee2ee8cfb058e 0x57c02a4eb5910a)) (q (w 0x10dc3324055855a 0x3bb60b78171070a 0x370a777c685192d 0x1b5427482cd195a) (w 0x19a42ee8d1916f2 0x1ef447e4ef18bae 0x94444a4ef19de2 0x2d2445c4ef384ca)))) (q (q (q (w 0x3bd61288edf131e 0x115277bc8f31de6 0x319c1a14ef98cbe 0x15d46e182e50c12) (w 0xc3477981731d5a 0x197434285b5117e 0x21f42eb8c97168a 0xb0416a82ad052e)) (q (w 0x353c70e88f11076 0xc340ed4c678cd2 0x100c20588bf0fde 0x370c304863707ba) (w 0x387463384e909e2 0x353c16a82c111e2 0x218c41d85d70cd2 0xb6c68e88f083b7))) (q (q (w 0x225477b8173152a 0x20ec33481db1bf6 0x23e42eb880d10c6 0x3640f441db90fa) (w 0x11720f4c66908ba 0x27aa304c5751cbe 0x27ae15582c10d16 0x279a633c5171925)) (q (w 0xb1c65649e78582 0x13a42788dc29c3b 0x25fe249897e9cbf 0x3642f68aa71be1) (w 0x2d2450f8aab1aa6 0x22541868251031a 0x20ec74688f111e6 0x2a9e334895b052e))))) (q (q (q (q (w 0x22fc17b89691b65 0x10dc24c80a9154e 0x21f44a185e31b86 0x2a9e43188fd1cbe) (w 0x9e407a85330591 0x3bde0c6883b04a2 0x21f277dc5e91955 0x36dc33688f11dee)) (q (w 0x388c553889510c6 0x58c41d8d8d11ee 0x35845484aa791fa 0x145c25282a89def) (w 0x178c276849119b2 0x1cc04542a98daa 0x3bc19c808b8702 0xdc15582c10846))) (q (q (w 0x36b441e8abf08b2 0x1a1421b8db30d5e 0x211c3348849051a 0xde24884ed0ab6) (w 0x13b4252c49102d1 0x33666998e688dab 0x332a699c4010aa1 0x19a43578459052e)) (q (w 0x39a61c282e09b5b 0x3bf620385230ab1 0xc342d68aa911ad 0xacc3a448d7831a) (w 0x3b8e40f8ee29553 0x24dc49382731265 0x21744388a6118be 0xf7c1b84eff88c2)))) (q (q (q (w 0x4ec75d854107ce 0x1bdc3778b9b025e 0x18c450f8265004a 0x39025cdc2510096) (w 0x18c46faced71bea 0x141c76f8ef516ee 0x272a77ac2511692 0x9bc07a8095022e)) (q (w 0x8b40c18a2d1a3e 0x8b62698548812b 0x10e46284f0187ce 0x2f42781c4590232) (w 0x2b8e3418ae31926 0x3c0e2498deb1e05 0x3c16125809114d5 0x115c08180ff05b9))) (q (q (w 0x3c0e6f584931e06 0x21c26aacd550635 0xc3469a4ee39dc6 0x166442e8f0793d6) (w 0x219417282f71d96 0xab46a78609168a 0x264432e865f0d0a 0x207c2eb8669192e)) (q (w 0x166477f88649e13 0x27ac31d807d1bbe 0x24420588590166 0x15140ac87e10496) (w 0x141c78484bd1d12 0x207c3ff8ee30d6e 0x23326efc5d70cd2 0xb9417b8ecb1e0e))))))))) (q (q (q (q (q (q (q (q (w 0x353c30489091c52 0x197432f8685055a 0x346464b899110aa 0x2b8a714c5d70cd2) (w 0x2f444cb4ae389fe 0x18ec2d78eea932f 0x21545a589eb1bf6 0x13c427485d715c6)) (q (w 0x3ad44454ae39c52 0x15142a483dd15c6 0x2b8e71484bd0c32 0x19a44c08d4f132d) (w 0x347448449978bae 0x228c4f5895705b6 0x1fe45e2840b0c6e 0x215440d8b4b02b2))) (q (q (w 0x13a42eb8619132e 0x255e5718e2909e2 0x255e4ab8cfb1115 0x2d2431882b31985) (w 0xb5431b499784a2 0x29d61e48a7495c7 0x7a47658ae3079a 0x1a14343865f0bae)) (q (w 0xac435f85e91322 0x141c64b86730d86 0x22dc69a41e992ae 0x16d4172863710ee) (w 0x208c5a286090d16 0x175c33482ad1a9e 0x1a1c32f865d1322 0x1afc2f481e9192e)))) (q (q (q (w 0x255c2838c970ce6 0x2d245d18d6e83d3 0x944318899704ca 0x27ac0f949979742) (w 0x1f7a571c4f109d2 0x1ff41c281591e0a 0x2b8c00b800d0026 0x141c14b82ad132e)) (q (w 0x1f7a571c4f109d2 0x3400987fd02b2 0x18dc1258dfb002e 0x2b3c33986bf0bd2) (w 0x2b8e28385d715c6 0x2e8e058820314d5 0x2f1641189eb0181 0x17a431b88231bf5))) (q (q (w 0x2f1456786730d7e 0x2b8c27884e90bae 0x12f42a2854107ba 0x7a64ab850703d2) (w 0x264432e82ad1c3d 0x2b8a5e2c5d7192e 0x141c2a2854107ba 0x7f443f4ae3897a)) (q (w 0x180431941fd8bae 0x15fc6fd8b890eaa 0x13a42788ae303fa 0x168c2d6862f178a) (w 0x377c4ab81e90b32 0x3bc20f4c5d70cd2 0x32aa0edc1e903b6 0x29aa0f4c2c50c1e))))) (q (q (q (q (w 0x1f840fec3390126 0x15142a0815907ba 0xab416081e914c2 0x207c74487ff0556) (w 0x18be27884bd08c2 0xb040af860f0d99 0x7f41604957855a 0xd720fec2ad0556)) (q (w 0x124c03e842715f6 0x297c50f4ae392fe 0x19a451d88590cb2 0x7944e8845c94bf) (w 0x189424b823d086e 0x1d4c52f85e90c1e 0xfdc42e8b1d05ee 0x15142a389db0986))) (q (q (w 0x207c6c688670cd2 0x250c2f185cb0412 0x36c5638dd08c1f 0x287c2bb85e904ca) (w 0x13fc42c86cd04a2 0x18bc4a185cb0c1e 0x1ffc42b88651c42 0x21c41608d8d0c1a)) (q (w 0x183e14b881f10d6 0x2b4c62f8e4d118d 0x1d4e481889d031a 0x9e427f80f51909) (w 0x2274128818d0ea6 0x22144818e211206 0x212448f82c10c1a 0x38437b475383b6)))) (q (q (q (w 0x18c41288a1f1692 0x297e249845493a3 0x57c17b8a3b0cb2 0x2c744e88827111e) (w 0x19a43128b210bd2 0x22c44ed8547052e 0x151426189430b96 0x3b344614ac78b52)) (q (w 0x274406c8b1d129e 0x37ac61d494f943e 0x22c44e8c7e5111e 0x253c11789430bc6) (w 0xf744ed8297158e 0x1514261854707ee 0x19644ac8454958f 0x2b4e33480a91476))) (q (q (w 0xce45698d431745 0xaac17b8d8d0c1a 0x2b1c43b88230fc6 0x151c1fb83dd13b6) (w 0x3b5a563c9430bc6 0x287c1328b4902f2 0xa5c054863104a2 0x2b1e56388031002)) (q (w 0x222c261894f1145 0x151c4ed8ac71036 0x2f82563c2970a8a 0x2b4e2d486230bd2) (w 0x2c7404081cb0249 0x1c37b86ff0e32 0x38406d81750dd6 0x94450f82651692)))))) (q (q (q (q (q (w 0x2e8a003c3f707da 0xaac3668d430672 0xaf45a688270fca 0xf7429c83f7000e) (w 0x13fc280829715a6 0x2aac2348dc68103 0x36340c686cd0bd2 0x204411828110e6)) (q (w 0x172c2f184ff0b52 0x3c041b840819286 0x36c78186f7119a 0x287c5a480d901c2) (w 0x228c42a891704a2 0x19a4040888b024b 0x2062808505052e 0x2d240c68d531dad))) (q (q (w 0x2946a441cb84a2 0x287c5da81ca814b 0x29440181cb831a 0x206c40082970152) (w 0x1d4c2d48ac70102 0x292040c1db0c1e 0x2a400380a58396 0x15142808549052e)) (q (w 0x255c0f940078b52 0x255c06041cb904e 0x72c00382819046 0x1fe2003c54509fe) (w 0x1c42a8b4b03fa 0x13c42a483dd07ee 0x1d4c04084bd09d2 0x2e8a003c1db0c1e)))) (q (q (q (w 0x178c78181e9083e 0x18bc50f894301b2 0x1f8419c808f10b2 0xb043ff885702b2) (w 0x19a440f88710556 0x206003829703b6 0x19fc704876d0e91 0x10bc25489150c7a)) (q (w 0x15041f8894f06de 0x5d450f812f0276 0x1bb43be86f70dea 0x2d2413281790c62) (w 0x2920f4c5a904a2 0x1b32307c2970152 0x17a410785fd1a3a 0x14f43e586230c56))) (q (q (w 0x7a437a84ff0a0a 0x5e45a48a1f01b6 0x19fe2d4825104ca 0x29237fc6311dad) (w 0x16a414b80a90cfe 0x2292052c9430b96 0x83c32389411a9a 0x18ac13387b30b7a)) (q (w 0x14fe29f813b0c46 0xfc433fcb2713a1 0x56429f854107ba 0x200c4a185cb1162) (w 0x35fa48ac2ab052e 0x245427f853d057a 0x16a405289430b96 0x343a052c9430bc6))))) (q (q (q (q (w 0x107c06082f70926 0xce40478a6b19e2 0x208c3f18d8d0582 0x178c45886690556) (w 0x29440081591286 0x35425c8dac814b 0x5540a980ff0226 0x228c12881e909fe)) (q (w 0x5643fc808f03de 0xab4160881b1116 0xa5c05288550556 0x641718eb6814b) (w 0x13a400a800f1d96 0xbdc2ba40ff89e2 0x14cc4ab8171105e 0x3fc354866907e2))) (q (q (w 0xb1c048815283d3 0x34009812d0fbe 0x150427f8957002e 0x5640b980ff03d2) (w 0xa5c128860f04ca 0xaac27484bd0b52 0x14cc007818081ff 0x72c27f854103d2)) (q (w 0xab427884e9097a 0x386c14040ff81fe 0x3fe27884e901fe 0x23c0fe82c314e9) (w 0xaac16081590ff2 0x3fc42a881b1696 0x76c05284e909e2 0x1e0408753000e)))) (q (q (q (w 0x1b342f48c6905b5 0x8bc77d86248103 0x219471080a5969e 0x172c7448db70cda) (w 0x21c46c6898112b6 0x3fe334881f10d6 0x38840c680f51b8d 0x17a41ec890302aa)) (q (w 0x36346db86cd0cda 0x72e424828d113a 0x13fc040c2c70101 0x72c2d481e98a8a) (w 0x31fa0e5c54509fe 0xb24128890301ea 0x36dc44e866d0a66 0x7f6424828d1b1a))) (q (q (w 0x124c03e82df06b9 0x3c76580191b26 0x14cc5928385002a 0x13fc2a083dd07e2) (w 0x172c0408159097a 0x1abc27489810bc6 0x292040c6690d06 0x20475987fd1b1a)) (q (w 0x1a0c35789810b96 0x7f4040c5a90cd2 0x172c0ed80ff0396 0x12f44c085e30bca) (w 0x19a434186af09d2 0x7a2052ceb5000e 0x1abc25e89810b96 0x2942d486690d06))))))) (q (q (q (q (q (q (w 0x72e0ed800701fe 0x1c07f80810149 0x1fe2040c1cb03b6 0x7ec48f8aed189e) (w 0x1ac42e585e503de 0x63c37740a590aa 0x7432184310b0e 0xc8c16f846f1212)) (q (w 0x17a41ed83050642 0x1a1c35685cb0c4a 0x8bc19c80f5019e 0x7bc5bd815502a6) (w 0x33e3fc809110aa 0x2c432e81ff0ae9 0x33c2f282470d5a 0x23343fc82f70122))) (q (q (w 0xfc41fb84ff1bba 0x15145a583dd07da 0x12f427484f10a92 0x245c53e8669014a) (w 0x2732067c0ff123e 0x1f41ae8305146a 0xfc446682f70926 0x172c31583dd0a7a)) (q (w 0x8bc19c86870d5a 0x19a423081ef16f6 0x5643fc809110aa 0x206c27484f11696) (w 0x7a61f88adc8397 0x45c08a88cd08b6 0x3084059806100fa 0x38244f089090306)))) (q (q (q (w 0x195432e865f0562 0x179412386ad05b6 0x24445181cb039e 0x206c5a581590ff2) (w 0x19a405284e909e2 0x29f4067888b123e 0x76c00380ff0102 0x20603e8364800f)) (q (w 0x60452340a58926 0x23c5d1802b0bc6 0x36478140cf8482 0x3fe5cd8a1f10ba) (w 0x1ffc42b862f10b2 0x141c334881f10ce 0x265c44e41cb852e 0x2b8a0fec507052e))) (q (q (w 0x1f94447828185fa 0xa1c15b44b98cfe 0x12e2307cc57152e 0xf742a284bd132e) (w 0x141c50a89db0a8e 0x12e614b82ad0556 0x315c6ea88c5152d 0x12e40fe462f86e2)) (q (w 0xf7406787e283fb 0x15142a38a15097a 0x276c160887705ee 0x141c0fe88851046) (w 0x31aa067c2ad0396 0x1ecc1338a5b0c82 0x134c09d853f0986 0xf7442241fd8a0e))))) (q (q (q (q (w 0x7f472b8541111e 0x5643f28b27011e 0xa5c34788030a0e 0x209c44e82c10556) (w 0x141c4cb889d0b52 0x118404a44b9852e 0x2eb204ac08f0d6e 0x1afc311853f8ce6)) (q (w 0x150425e80950bd2 0x21da04ac5070cd2 0xf741f88ba30502 0x23c1618873012a) (w 0x56416087e30482 0x2004442882312fa 0xaac0e585070972 0x2560ed8007019e))) (q (q (w 0x33e54b863f124d 0x36440e5c2f714bd 0x1b0c15881fb0fe6 0x12f4357865f0ce6) (w 0x212433485450a8e 0x76c00380950a0e 0x3b9c1318ef48503 0x141c2d48ba1132e)) (q (w 0x20bc0fd87e88973 0x19a4357865f0396 0x1abc33986c30562 0x276c2a28a15097a) (w 0x1c28386690502 0x8ec3154281812a 0x3b946b78ef48cff 0x944025863116ee)))) (q (q (q (w 0x269a354c507132e 0x1aa45bb8ee50272 0x141c054868f132e 0x2274442886b1216) (w 0x18ac0f78d4a8ea7 0x12f435885cb0bca 0x1fa62d383f11cae 0x1fce3348ef90d5d)) (q (w 0xc14413ca411375 0x1f4048835d0066 0xf741fb87e1108b 0x1fcc25e8e890a82) (w 0x1fa442e82f70926 0x2d8a3f4c507103e 0x18ac36188b1845e 0x1ac435785cb0ce6))) (q (q (w 0x141c1f88e57097a 0xfdc42287e4918b 0x13c42a081f307ba 0xbdc6d987f3097a) (w 0x141c0548985111e 0x1fa42d484b9118a 0x1fa633480a90d1e 0x21dc4ac82f70fe5)) (q (w 0xbdc42247f38152 0x21dc4ac80c10fc6 0x13c427480a9108b 0x12f42a083f707ba) (w 0x16a446287f30a0e 0x1d4c33487e910ae 0xa0404a800703b6 0xd741918496800f)))))) (q (q (q (q (q (w 0x1f45718db30f86 0xbdc249881d1bd6 0x151c42e84bd07ba 0x1d9a04ac9db0a8a) (w 0x1c5534281839a 0x14fc581475383b6 0xbdc304453f952e 0x2d1432e865f0b6e)) (q (w 0x15e458185cb0d56 0x3546c147e98cd2 0xc340a98267117e 0x16142c484ff0c8a) (w 0x23c77981a31baa 0x1fa411d87ef03de 0x1adc0a288f10bd6 0x20ec160887d0556))) (q (q (w 0x23dc14b8753055a 0x1c43181db1c46 0x3840c786f68fe7 0x5d43d981b501b6) (w 0x18a41c6837114b6 0x23162f58b031b4a 0x68c48acaf1117d 0x24c5d18ef3080a)) (q (w 0x2314117823b0fde 0xec40a288f10bd6 0x21f43f984f11cbe 0x23cc34782c1101a) (w 0x23dc71188631076 0x1adc14b81db000e 0x22c436040938ea6 0x51447885eb0fd2)))) (q (q (q (w 0x1ac435785e50ce6 0x76c00388f70cd2 0x1fa63a986b70126 0x1d4c35b80070289) (w 0xb6c68e88948fe7 0x1fcc47888c5045e 0x1a3c3f48e5f0762 0x23dc711886311e6)) (q (w 0x1d4c04981db000e 0x1c406800710fa 0x219c40f80fe800f 0x3fe16c80b28127) (w 0x7a20edc3ed0459 0x36d427141e980c2 0x3fe04480fe845b 0x138e28386d71115))) (q (q (w 0x12a2e4c6310b91 0x18c437b85c91282 0xfb426985408b93 0x1d4e5d0891689a7) (w 0x375462b82110c1d 0x285404a87e08c1f 0x21ac23086d714c2 0x25629b80070dc2)) (q (w 0x1a9417b8deb0e05 0x1a352c5610ada 0x1fce29b87e98dc2 0x250635f82190bf1) (w 0x2e7a4a7c63f1266 0x1a3c5d280a90d52 0xd72354c8851216 0x2b8c6d987d3165a))))) (q (q (q (q (w 0x124c6f5881d00fa 0x255e46687f905ee 0x1e1c3b3821f0c1d 0x1514261854707c6) (w 0x11b40248e028f0f 0x12e4447498188d6 0x2616054868f10ee 0x260421381cb13b6)) (q (w 0x1b5c3a989570f0e 0x1aa44ed83f707c6 0x151c25e84c307ba 0xbba3c3c6690a8a) (w 0xfc4508834300d6 0x17f40de8a5a92af 0x255c18689d18c0e 0x1d0c3a3876f0f8a))) (q (q (w 0x28561f88da10b7a 0x1b5c2718ebf0249 0x140428285070cd2 0x15246d084bd0bde) (w 0x1e243478507174a 0x4963c385050a02 0xcd41e982d90055 0x1f407f835d0fa6)) (q (w 0x1fe417b8493103a 0xfdc015c6d7119a 0x11842bc812507ba 0x2a42838ba5142a) (w 0x1e1c28285010d1e 0x138e4e88da0824b 0x1fe42d882f70149 0xae36b802b119a)))) (q (q (q (w 0x49427183dd07ee 0x285423087470f8a 0x141c2828501174a 0x29634780a90f0e) (w 0x294092c6d7122d 0x206a052c7870a0e 0xfc440a44e38dae 0x2543f980a50a8e)) (q (w 0x203a3c3c537000e 0xbdc249835b0b62 0x1e1c40a8a97100e 0x10bc33d846b060a) (w 0x138c5d087570392 0x1a3c2a2854707ba 0x2543f980a50152 0x138a0e4c537000e))) (q (q (w 0x2940e484e38a0e 0x25429b80070fe6 0x2e940ed84e2814b 0x1a3c0528daf0a0e) (w 0x1a92052c537000e 0x19a4549884b05ee 0x168c37081c98b32 0x14dc0038095014a)) (q (w 0x19a40498856812b 0x1c36b8a6110e2 0x4fc42c84610a6e 0x21c472b84bd012a) (w 0x1c36b86e110d6 0x1aa2049c7ff0a6e 0x99c44540a58dc2 0x2854183846b0c8e)))))))) (q (q (q (q (q (q (w 0x134c261813f0276 0x1a3c40d83f10a82 0x8e469541db8152 0x2b1401481bb16be) (w 0x10c449986f700d6 0x1e2439e8371019e 0x6ec1398c5c89c7 0x1ac5628029093e)) (q (w 0x138c23683710b92 0x4fc0fe449f878a 0xc3c24f887303fb 0x130c3a1876f12ae) (w 0x1d4c054868f09a6 0xf141f885410dae 0x1bbc391815a893f 0xffc56287e700d6))) (q (q (w 0x10bc218822d071e 0x1ac11c81b887ff 0x56a271c6ed0e82 0xacc27187211496) (w 0x1922271c63104e6 0x1e6c3b082b70506 0xa0e0ad87210e3e 0x15d42b885610b6d)) (q (w 0x6ec17285cb02e6 0x8ec0368aeb0c56 0x138c51645c9866e 0x2ddc13588728d4b) (w 0x56c74f87210e82 0x6b40d4806b0d4a 0x18ac56285f30472 0x8b41ca838f0c46)))) (q (q (q (w 0xffc236846b061e 0x1d4c1f88541078a 0x8b634780a90dae 0x369410c84e30505) (w 0x1724116867b1612 0xffc235846d061e 0x76c1e280cf093e 0x1d4c05283f10a82)) (q (w 0x25433480a90d1e 0x1c37086d70126 0x161c30341db8a6e 0x1bb431587c50352) (w 0xd0c03580650722 0x190c21884631422 0x222a116c5050a0e 0x1bb408e879901b6))) (q (q (w 0x1cec11c87c50e82 0xe44174862b0c0e 0x3ae4132411d958a 0x9dc13c8185034a) (w 0x228c08e888b04a2 0x476577846f061e 0xa1413280ed0291 0x160412b8c7b04ea)) (q (w 0x3dc37586ef0e0e 0x30c13440ed8c56 0x3b44458e9f1312 0xe4431581ad0352) (w 0xd0c03580650726 0x8b408e84691422 0x141c2828501142a 0x49440d868f0152))))) (q (q (q (q (w 0x141c29e853b174a 0x1c34786d703b6 0x24e04980950a6e 0x3b63a1871f02b5) (w 0x93208ec6eb0edd 0x29629b8007014a 0x4962088405092d 0x3fc18288b3104d)) (q (w 0x1f8403e812506ba 0x1ffc24982f702b2 0xbdc24988711b66 0x14dc003885d0dae) (w 0x10442028b4a8293 0xa0e07a811883b7 0xc1416f847101e2 0x36cc0ed835d01fe))) (q (q (w 0xbdc249881d00fa 0x1b5c46688550ff2 0xac408d83d681ff 0x260424c8b091d76) (w 0x14dc230854107c6 0xe4e23680f50ea6 0xf744228ebf04cd 0x86425e80d90a82)) (q (w 0x72c4bf845b0f12 0x10bc6ce89330d7e 0x2a4323863f084e 0xbdc6d984d30cd2) (w 0x369431743d78926 0xffe2f5821f1252 0x16c443f81fd0725 0x134c6f581cb1a22)))) (q (q (q (w 0x12f41c941fd85ee 0x26141eb83ff03fa 0x1a3c3a984d301fe 0x24c0a480a50cd2) (w 0x56429b80070dae 0x36cc0ed40ff812a 0x23343fc82f70926 0x56407f85070056)) (q (w 0x1b5c049809508c2 0x200a015c537000e 0x2a434788010972 0x206c04a8149014a) (w 0x14dc00386d70056 0x19842ba402b8126 0x1b8471081c88127 0xae0158537000e))) (q (q (w 0x287a04ac2f71bd1 0x1504052c13f0276 0x20a207fc9db07e2 0x3c4735414981e2) (w 0x76e76c8a1e8393 0x34e20fec0f71801 0x2f821c9c5bb0b7a 0x8c17743d78dae)) (q (w 0x37721ffc3470686 0x287a24fc3ff0ee6 0x940bd44b981b6 0x76e12881da89a7) (w 0x2332271c00f05c1 0x21da317c9090b42 0x1fa233dc87f0b42 0x34b430446a58f7a)))))) (q (q (q (q (w 0x21f446b88948c13 0x1c3af88bf10c6 0x1aa601588f10056 0x249c17284271a35) (w 0x15541ee84ff0686 0xc3427684910ab6 0xaa636a82a88e0f 0x188c3aa85cb1ced)) (q (w 0x12442ad83dd108e 0x233446385eb094a 0x13b454986690e0e 0x8e414047078552) (w 0x14fc30781890cfa 0x9b2140cdd5152e 0x12442ad88471c62 0x1a9438384ed094a))) (q (q (w 0x14fe35486e30d52 0x3442307c4910aa5 0xd40c046a981e2 0x125c17b8db2806b) (w 0x13b437184a51562 0x14fc0158863091e 0x14342e38c2e8e0f 0x171e2f588c50c52)) (q (w 0x179431183dd0119 0xa5c35985cb0bc6 0x8ec11987ef1b7a 0x1a3c2f585c7045e) (w 0x1d7c01f880d11e6 0x21f406c865f00ee 0x37ac04a81cb100a 0x36cc40e802b0cd2)))) (q (w 0x2ca046c49305ee 0x1f4202835d07a6 0x171c117823b0fde 0x23cc347875f10fa) (w 0x397c40684930056 0x388429f82f7011a 0x1a9447b80070e0e 0x8d8056))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,10847144930335655264275),(3,9445872499604612653143),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,80273342496796),(21,1139527811834060887),(25,8154397711225463095432),(26,11544076429),(27,77380587588825184137232496),(37,423386197420032007),(38,8191327261155854041236),(39,999917878961578119),(40,9076843046387410083975),(42,9408979023553701060770),(44,74357498236005667501695111),(56,6980034645),(64,8560262142083443753105),(65,9408924972110828871878),(67,21103786607840336615563641015282843652),(69,542270936400149693301561327748),(70,76473044601822624334274647),(73,1099008065612054692),(74,120960574890132),(75,14899863687),(76,113810661826694),(80,140204713058535),(81,990861195576475700),(82,418865005472260125),(83,972891882211819653),(84,16979255381),(86,936828446482432135),(87,1153061708313116883),(94,980482667327186425950868291625),(96,119860593524788),(98,14647097629632178044934),(103,4685981958111276752969),(105,1466523),(106,14161494171),(116,3837138962656239214599),(118,32039854985043495440580624),(125,32038784983802034472189980),(126,10256777048639016419346),(127,34155733495842074677125149),(135,65974724632596),(142,178671847522308),(144,1099010816069132484),(146,981899631221940264),(155,1143983581094977621),(161,68726725247027),(162,9372085527158064939095),(163,1139518465381285940),(164,959348644045176884),(171,631416523462150734003139920014),(174,2662693),(175,140200551743650),(176,17614035657403322143307737144580259844),(177,17114833069),(178,9445872500154369015956),(179,1148557009375518910),(180,1153045214430691535),(189,1315075283132653572),(190,1315079681447600132),(192,11544076420),(195,563003834994483255),(203,262460819745340580137078677510),(204,10847144907794660253702),(205,2150158273491089243907087965470759),(206,5152341178370962201361577613508743),(207,11678310534),(208,15436464295),(223,2150173131189928839054456491794476),(225,9445881521099398504638),(226,9445872504003129614537),(228,1080981018557595760),(229,1098999269653364937),(230,1806001728584532012),(234,102266259734690),(237,25389656068923176257732614),(239,1139540463667921060),(240,9445746394416664862917),(244,7268634220319900180553),(247,12819202210),(249,119860593524790),(252,10134519848),(253,633901773675207330398156898449),(254,1787976884513071108),(258,633901773896676362166604251298),(265,30239925592079),(271,38387564205356127059632169),(272,12819161239),(275,8191282194922742087814),(277,74357461319992925010387087),(278,18777455051249799298177297594089807913),(280,1135026966690889852),(283,8818012098223959105577),(287,563000536124137532),(290,1085481871150817416),(294,141304223629352),(301,12483715218),(302,76171329727821077353693380),(304,140203907670182),(310,1035947774888738918),(312,141304357847136),(320,23386847573714207275972022427915278035508426883113),(321,118757189025815),(324,391858251249393671),(326,1080983771162443888),(327,119859586490514),(328,1144046262788087982),(329,9076897086833086128283),(330,9224358429639392583858),(340,1153061709319774421),(348,77380661380308377741394082),(350,12818825270),(352,139100905914530),(356,77380661375799826956173462),(357,9445881522747994783951),(366,887298196832829572),(367,896305396087570564),(368,950348591616016516),(369,124804368744580),(385,954875284611965060),(395,77380661402821424854696098),(408,963883583378350214),(409,1035941177416278150),(410,1035945575865442438),(412,102266460979345),(425,309522188201282710365987504156),(437,9003096603038974320804),(440,1837526928123871308),(442,923326993851793540),(444,122059146608775),(445,932334193106534532),(447,508963938873499696),(448,986377388634980484),(449,1153054010859307209),(450,119860593524899),(453,3837341644433029382212),(457,131948576833616),(459,436895898602479656),(465,1153060606586691772),(466,633901773675279406685503455420),(478,1134975281522974741),(480,47832917008403),(481,38387453479846891496267846),(482,572019280922140745),(491,140204713033950),(503,110016382146549456971333649),(508,1080925488924762133),(509,1143983580289343509),(511,97926828689898649003040838),(537,14757823148216879308818),(555,990910679573102740),(559,34088551882774),(572,999917878962077846),(575,1013428127551529110),(587,119860593524776),(591,17614380554937997909390970015904768070),(592,999917328266281095),(594,1153045214430666959),(595,8523368657784919367830),(603,999917878961668231),(604,270246217769000979),(611,46732868493333),(617,1315075283132653589),(624,747666814893080628),(625,65894242622850079749456006),(635,138553499295956),(637,633901470742785174534197248204),(638,1747458235386396716),(648,1153061708514443439),(666,1099010816069132477),(671,9335088446322739454039),(673,563000534983155748),(687,3911169165218134999084),(690,9445881522748867059900),(691,382838957366747165),(692,73753072152125359902728340),(696,129757942939812),(699,468430991934283783),(701,1315111018065862660),(702,4095641109555126394930),(703,9445872508949656731810),(704,14610330271413866733609),(709,1076488417469587590),(712,1071984270166769830),(714,9408924972109419585698),(732,563017030140862524),(737,468412297619251205),(738,16912310364),(740,604187278889875030906224582673),(745,1639371844329504812),(746,1639378441399271468),(750,9445881522748665798861),(755,1135039063399170220),(764,13503521126143398363182),(765,89618654298214),(766,13503584176538181550126),(771,7423673909982550660257605707481129),(772,604186074133542067618901950653),(774,1148557008704086178),(775,1013431976714739920),(776,1144046262788341966),(777,1139543211977023664),(778,1144046262788145326),(779,1144045712428351662),(787,9408947495606255190178),(791,9371981927318366920809),(792,51682885427219),(829,1035937873579024436),(831,4169450606598088368145),(832,1010193228048634083570570797104),(837,132503634845858),(838,1144052860663316666),(840,391858252457369607),(847,1148555359436914863),(850,1139543211171061847),(852,1044952225699889301),(856,1153060608667254972),(858,9408812373322977894598),(870,1153061708313116862),(871,1044959372659728548),(874,1153060607929000143),(883,9039976579837755703462),(884,2804229396311381688324),(885,213856219611140),(886,216055242866692),(887,218254266122244),(888,414377898519330836),(889,1751958533056086060),(890,222652312633348),(891,224851335888900),(892,436900846605959197),(893,2656412220204165152772),(895,232759024621528827622867386372),(896,119860593524764),(897,1139538264241766532),(898,1351821),(899,9335088446317437575208),(900,3252501),(901,1148557008301686972),(902,1008875042450939989),(904,3252503),(905,1459209714809741316),(906,3350807),(907,1099002567046570021),(909,3318043),(910,4612109407376003186714),(914,1099008066618687629),(915,3318049),(916,3350817),(918,3219749),(919,3252517),(920,4169432591649823129647),(922,3350821),(924,633902377325937933076073472041),(927,17614339990118186069326298220098543622),(928,1769972931565568044),(929,1751958535203831884),(930,1783483730447679532),(931,1769972933713313868),(932,1819512527466643500),(933,1842030525603495980),(934,33853833920188962826453008),(936,140203907670055),(937,17046528094),(938,981897982156275784),(941,37480611392548597035008028),(943,141304223744096),(944,3187007),(949,342312608973602825),(950,468430992672546863),(952,3219781),(953,3252549),(954,1148550411634221218),(955,3318085),(957,65894390187793823386845316),(959,3252551),(960,3285319),(961,3318087),(962,9445746394416597680278),(964,1824016129241759820),(965,1783483732595425356),(966,14647120165776485146642),(967,26643054691),(968,27381252195),(969,277330608876325199904686833680),(971,3318097),(972,391843405895991315),(973,26374619235),(974,27112816739),(976,3652860698394811244615),(977,1013429776953188487),(979,122055858176063),(980,3318111),(981,120960709206217),(982,262470492295739760873408970758),(983,1013429776952729733),(984,981897982156251301),(985,238715522013962260),(986,3187055),(987,80273342496875),(989,572024230469156911),(990,139104395993301),(993,80273342496808),(996,900800198816596040),(999,954843394345042004),(1000,1134987379439861884),(1001,1143994578694602878),(1002,1080944183911415920),(1003,963850593599782998),(1004,80273342496822),(1005,1035908187637710950),(1007,657604719426961424),(1016,4169432579004164341805),(1021,1144053409075953751),(1026,1008886589873487968),(1033,3837314625584044212231),(1038,14295834771),(1040,127008023060627),(1042,5192923329041194570895913798467746),(1044,80273342496820),(1045,65289853454961072554352700),(1046,73752444958323253546483845),(1048,1085494518890438791),(1050,140203907317905),(1052,633902075796053850299794063534),(1054,1013430876733325513),(1056,73753182904654543158083784),(1059,9445872495206566863053),(1061,1080990362527146086),(1063,1040449725517078678),(1065,9445872500154570481852),(1069,132506252288133),(1076,9335151507164628623561),(1082,76472860084835697019748486),(1089,490925348289396781),(1094,262461424171356899302904479748),(1101,4685981960860726591535),(1106,262461424171356899304313880582),(1107,8892303538159464554632),(1108,119860593524856),(1109,1837528577726980174),(1110,9445818464106941522125),(1111,562996688168853544),(1112,140750105337905),(1113,117107988676648),(1114,80273342496888),(1115,1035937871297044532),(1116,32038784961280736659415046),(1131,314473343784951064844527116329),(1139,572025878461669447),(1146,8154032899861215109193),(1152,572025877991931983),(1158,3910993502292410744876),(1160,9445818437715709345954),(1162,554657587949583221822182842406),(1164,68725584339004),(1171,463922444504809545),(1172,463924093772251215),(1173,69827377741886),(1174,51682885672982),(1175,563009333223923780),(1176,1130537662727880868),(1177,69825297276990),(1178,3837386676579804168214),(1179,463922444504735766),(1180,21103644512121195691409274626769993732),(1181,1153060609002791125),(1182,4612100383681993433110),(1183,123710025072692),(1184,906210496653181138927253831743),(1185,9445881522748330311893),(1186,37783101318059662709833774),(1187,9408839395470833500310),(1188,17114521813),(1189,116558367064148),(1190,77380661434341676591579256),(1191,110621398472192531379150926),(1192,1067469668241768532),(1193,9445872512251077689564),(1194,68010047270111171421732997),(1196,119302649348148),(1197,1148557009576755388),(1198,32947139568993738032529436),(1199,1580821749363753036),(1200,119303454752808),(1201,274855635860932423614562992156),(1202,1148541614937571544),(1203,140202833838296),(1204,119303454752840),(1205,7969669049061636472884),(1206,4464621033075656753200),(1207,119303454769224),(1208,262472305979671137239970709532),(1209,141295700902008),(1210,9335151512112430915780),(1211,74357498236005668642955430),(1212,135255031472338),(1213,572017632124526614),(1214,131949516365876),(1216,2150187986168168849249794175631432),(1217,999917878962102407),(1219,1148549861476073592),(1221,387322213545590788),(1222,1153054010859290825),(1223,30240126828564),(1224,1153060609002799292),(1225,139104663568468),(1226,32039854985043497118449708),(1227,38386863152496490314113065),(1228,262474420308376188456381071364),(1229,8560262140434176327816),(1230,119305065381960),(1231,47834460618772),(1232,1013428677844189334),(1233,10134519928),(1234,9335052421375286984858),(1235,131949516365852),(1236,382843355278901268),(1237,1153045214161248337),(1238,1153061707440652496),(1239,1153045214363582619),(1240,123710025072760),(1241,10134519894),(1242,1040445326731427912),(1243,73753035303674857420669061),(1244,563017030140600349),(1245,972894631594893460),(1246,972888030498160785),(1247,121504424476732),(1248,1098997070630109317),(1249,69827377725500),(1250,9003056067342652514500),(1251,9335151498367663227085),(1252,32989040255012),(1253,5152286701149666042906178862850184),(1254,76775054650753708889129102),(1255,1044959372659425413),(1257,562979093835186205),(1258,563000534983155732),(1259,45633759518740),(1260,572010484829143110),(1261,508960090515644448),(1262,277332120402588647808677019694),(1263,887266306565939270),(1264,34088551882790),(1265,9445881522749001547998),(1266,32039670540121858879045636),(1267,77380587606848379209236642),(1268,32039855012066195602448388),(1269,633901773564598933446817456290),(1270,140202699489400),(1271,105007051849766),(1272,4612122907725564977169),(1273,73753035303663857338130524),(1274,572010484829167686),(1275,1099008067021586621),(1276,32039854985043498058162180),(1277,69827377856604),(1278,508960090515800137),(1279,73753035303663852841246770),(1280,76473634987712128990462130),(1281,436895898602479645),(1282,69822679752751),(1283,140750240481341),(1284,9445818464106941382829),(1285,954831846989602900),(1286,1148555905367113890),(1287,4021858624766025973828),(1288,4169401049959085973512),(1289,30240126844950),(1291,1080932637562347573),(1292,8855000172411732328501),(1293,563017029805252677),(1294,33853944816848729333661740),(1295,32989040254996),(1296,4058752127206357917734),(1297,563009333223923732),(1298,68725651431484),(1299,563003285440069692),(1300,53332555767848),(1301,9335178535359059820717),(1302,572008833883758630),(1303,436895898602676292),(1304,1134975282328608853),(1305,436895898602283028),(1307,65977207988309),(1308,47834460635158),(1309,9445881522749001547966),(1310,9371513496329654018101),(1311,53332555767862),(1313,9002984002601855197205),(1314,391851654179504150),(1315,9445872506202152796324),(1316,47833453846550),(1318,572025878662791221),(1319,73753219726077949579468996),(1320,83016819294246),(1321,562979093835128852),(1322,572025878662783005),(1323,990910679572709509),(1324,1080990362929848372),(1325,4575283472122610548780),(1326,122058542530583),(1328,1144031959606616104),(1329,68725987057716),(1330,309519165997544756919897989124),(1331,574473998380395573308752715798),(1332,9297717512835426828341),(1333,7674764365755724210318),(1334,2150192940647671062001428990337028),(1335,562996686222671901),(1336,563017031214342189),(1337,38085074455495893823635532),(1339,508960090381090833),(1340,277332120402588641210264829996),(1341,38388006895679902000422967),(1343,1013430876867526857),(1344,1099005867595505828),(1345,4464621031974131597329),(1346,9002984003701568995476),(1347,572025877857476637),(1348,262472608284899501991146864644),(1349,562997787881807901),(1350,9445818464106941358256),(1351,495453140528291910),(1352,4058752127208035762198),(1353,131954818097257),(1354,1099010816069132452),(1355,572024230469492830),(1356,563003284902903825),(1357,74357239914028594649227462),(1358,1040455223679312073),(1359,1143983032882659388),(1360,140204511772897),(1361,1099008066617647141),(1362,38387490413869084560539692),(1364,122106193731488467680346156),(1365,4058752127206894788649),(1366,38387564205356125449019433),(1367,9445746396616225038537),(1368,9445872500154570481865),(1369,1153045214162190431),(1370,69827377872990),(1371,9445818456959444779215),(1372,1153045214162247888),(1373,9445818456959042117839),(1374,9076838540034976899143),(1375,9003002018649834406021),(1376,972894630654935133),(1377,4169432575156343152648),(1378,4169432588350818648072),(1380,9076843046387409870919),(1381,1035937873579024425),(1382,10134519860),(1383,1153060609606951100),(1384,8855473099851636269140),(1386,9445818464107210006704),(1387,9445818460806795862192),(1388,572025879736934494),(1389,609139043659283615058012717222),(1391,8781690634858913120422),(1392,68725181653069),(1394,8302021240249378193558),(1395,9408852906269715513494),(1396,1085494518219325606),(1399,463918595878494230),(1400,4058752127208035786790),(1401,999903582626168977),(1402,1085481869137477767),(1403,9445746396616225054921),(1404,4685981958661636489264),(1406,9445818464105330745520),(1407,70126220906302428157116551),(1408,9408852906269715611798),(1409,4686017992406793510960),(1410,563003285574426692),(1411,8855391997672062066729),(1412,69825498669118),(1413,572024227046481959),(1414,138553499295951),(1415,77380661402831873436385442),(1416,900773258029867080),(1417,1108016365787996358),(1418,73752444949314401467441285),(1419,69827377872958),(1420,132504910110884),(1421,9445881521099733975103),(1422,15053052129185513554001),(1423,1080973869852729385),(1425,1008928926910283980),(1428,15053020599040051159118),(1429,490942942623146004),(1431,53332421550148),(1432,572010485097168925),(1433,572010485097603104),(1434,9408979020803647135934),(1435,45633893752854),(1436,999903580948406407),(1437,17114833111),(1438,1139534415615606836),(1439,1148538315932745878),(1440,3837386691973973729321),(1441,65289669037080275546341511),(1443,122609976574072),(1444,391843407506776071),(1445,1144034165945630846),(1447,140754602655920),(1448,127554355568709),(1449,508960089911697440),(1450,62129588469840),(1451,140204713099486),(1452,4685981960860727042128),(1453,563015929823666226),(1454,563015929823682613),(1456,4649056922774018572332),(1457,140750106263615),(1458,8389484636),(1459,9335043411426850447508),(1460,68727530496053),(1461,972895730905170070),(1462,68725651243067),(1463,68725651234845),(1464,9408965508355497582782),(1465,7969961825925885624440),(1466,69827176046639),(1467,69825297096763),(1468,1148557009576886460),(1470,140203907317936),(1471,1040453574143418569),(1472,9076798001594171465878),(1473,906210496653181138926179958830),(1474,3837386676580274069545),(1475,247725470584791078),(1476,126457259958377),(1477,68725651152941),(1478,468430992672219143),(1479,9408974517205159870566),(1480,3837386691975651647561),(1481,3837386691975785865248),(1482,1135029716073300092),(1483,309517049787042102961060036652),(1484,77380661380308928101482672),(1486,12396716470724299653136),(1488,8523702366),(1489,7674764372902818226318),(1490,141295700902000),(1491,9445881516150925017278),(1492,130857387614409),(1493,1148550411634532553),(1495,572024229395554336),(1496,3837359659931050491912),(1497,108312969494662),(1498,468396903785209861),(1499,1040449725718405270),(1500,9408924972110560551113),(1501,105011884277854),(1502,972895727079120967),(1503,972895730300346391),(1504,972895723387936791),(1505,572024229395554366),(1506,9445872510601608888540),(1507,69826370846779),(1508,623995532539951399431013286036),(1509,68727530299445),(1510,1837535725022232626),(1511,33853944816848729333661757),(1513,68725651497020),(1514,981902380337037398),(1515,9076798001594171441302),(1516,9408947493957323702462),(1517,138546518663221),(1518,50583642480708),(1519,4649056922774018555943),(1521,1153054008510218385),(1522,77380661380308376600780976),(1523,554003234286264358),(1524,7674777876554807648392),(1525,311992928758700120052307689494),(1526,33853944816841031409844268),(1527,77380587633871627650302125),(1528,887266306096152584),(1529,941309501624598536),(1530,563003286043754525),(1531,14942434715138039472204),(1532,14610393321811267543116),(1533,1004420928631717972),(1534,1004420927826411592),(1535,7423673909982550660257605573017646),(1537,9445818456959310561485),(1538,14462706768234515324934),(1539,9076798001593969074199),(1540,4501446951832817950743),(1541,74357461274957479163379847),(1542,20771662150582959212592493219796893702),(1543,8523395679932774949014),(1544,9076770979996205965510),(1545,42041825443638678169279933591151755396),(1546,74357498236005667501826182),(1547,9076843046387410583686),(1548,8560262142083443769477),(1549,463901001746030614),(1550,633902378359595187678180262094),(1551,69823657410009289765077124),(1553,3837359659931050475552),(1554,77380144848956864352297136),(1555,12027664488512367419431),(1556,33853944681730844303654916),(1557,2271899774345981467347977513771069),(1558,463901001544548359),(1559,468430992672694351),(1560,981899631557910648),(1561,1148538315999994054),(1562,42374132388109497791028127430919815206),(1563,1076486768202145926),(1564,436900845800652817),(1566,68725718556712),(1567,9445746397715736682697),(1568,1153045214162182345),(1569,1076480171736342663),(1570,127556503502957),(1571,972894631594852500),(1572,968356942006222888),(1573,1153060607593250989),(1574,25994192765705135744663556),(1575,4169450606599229276177),(1576,7785431311700773118084),(1577,609136020532996765652469596294),(1578,508963389319012425),(1580,995412079304810661),(1581,135805256892580),(1583,3837386689776091471910),(1584,70126220505421030774784055),(1585,1099008067021627556),(1586,1013430876733251732),(1587,77380661420846272550281435),(1590,1319612970976264268),(1591,9003002018649968648388),(1592,77380144848956865694474416),(1593,563003285842878496),(1594,7379260626171318411314),(1595,9445818456959444771017),(1596,52232909922324),(1597,33539064520742),(1598,1099002567047020649),(1599,463901001544704022),(1600,549493036112338997),(1601,9445881516150320775343),(1602,1153061707238989974),(1603,990910679573217428),(1604,20605184110272661390041568142279671836),(1605,2150187981331801415933833607741446),(1606,1013431976714756304),(1607,7379260626171318427701),(1608,9408884439714182586569),(1609,9445881521099398504670),(1610,1013431976714764369),(1611,1153060609606951132),(1612,9445881514501254799550),(1613,1148550411231887568),(1614,468430989786751023),(1615,617050328453922884),(1616,900766659550552085),(1617,8523368657784919343254),(1618,1099005867595432068),(1619,65289853477479070691205180),(1620,1153061708313141438),(1622,1153061708514320574),(1623,9445872513900345131181),(1624,4058752127208774099017),(1625,9335065929974743187604),(1626,9445746397715736682641),(1627,9076770979996205965462),(1628,1153060607593390268),(1629,9002984002601856114836),(1630,8302007727800557535380),(1631,9076798002144061571207),(1632,999917878962151559),(1634,9076770979996205637767),(1635,11510719356631177900184534381050001778005132853254),(1636,65289853454939626171441202),(1637,81917643235378),(1638,1139528917520589001),(1639,9002997515050206584980),(1640,972895730905194631),(1641,70126220906298579530875015),(1642,2150190451166623586725043672072196),(1643,1130525566757953671),(1644,1080990367828877417),(1645,123709488177287),(1646,562980193548083220),(1647,7969948285436699934852),(1648,8302034753247350726857),(1649,9445881516150522306761),(1650,572025879736934462),(1651,1153061707440685264),(1652,54432000286740),(1653,734156016614973542),(1654,1144032512986611838),(1655,1013430876934627529),(1656,1153061706366836926),(1657,7969930299079227113605),(1658,562996686356914205),(1659,9076798003793396162695),(1660,14228299911),(1662,77380661380308926490812592),(1663,81917643251765),(1664,65289927291497307614773383),(1665,1139543212715466916),(1666,572019281996005467),(1667,38085074460002242498510924),(1668,1108005919353659542),(1669,9076798003793396162710),(1670,990910679573217476),(1672,127557510398084),(1673,72846340934460285912645768),(1674,837764099563724943),(1675,1139543211977179324),(1676,140204713058524),(1678,860244157368016937),(1679,423386197419933718),(1680,981901280825409620),(1681,1139534415615606904),(1682,9408911461862038323398),(1683,589329584920792348176835461254),(1684,4464575966839121977352),(1685,314468809833471633321831620652),(1687,1842018980395655174),(1688,1076480171736399992),(1689,77379554490089514531938505),(1691,9002984002601856041107),(1693,563017029805056045),(1694,2150175605558518084894544191930412),(1695,15053110685878018891834),(1696,563000534513369133),(1697,131957436235919),(1698,391858251249369095),(1699,37480611392548597034950684),(1701,140750240579633),(1703,1139544862318452925),(1704,4686036006804967399511),(1705,47832447107091),(1706,277332120254906598931869057030),(1707,118211795820692),(1708,563017029335531597),(1709,4021858626415561875526),(1710,121502545199184),(1711,508960090515283985),(1712,1153061705090981983),(1713,9261373532570748764310),(1714,631423777755100336306609701014),(1715,1004372544080191591),(1716,572025879535558743),(1717,563003285574426644),(1718,1035883995092918293),(1719,2576128480483544409433133333757958),(1720,4464607518428148080678),(1721,127008023134409),(1722,1918587496001439842308),(1723,9076798001593970114583),(1724,589329584920792349826102902918),(1725,963883583378350223),(1726,549493036716564530),(1728,990909030104334484),(1730,3837359656632179826705),(1731,572025878662840349),(1732,1139548160853287132),(1733,1148557009979580604),(1734,140204712648866),(1735,9261364524271848161428),(1738,563003286044188752),(1739,77380661434362020241326242),(1740,9408852905719624155286),(1741,508963937866604583),(1743,1139534415213011140),(1744,307043285955930541509908742220),(1745,69823657410009289765052548),(1746,69826371084375),(1747,34156250045217882449068076),(1748,314468810017979606455237853228),(1749,4169401049959085973521),(1751,53332622811168),(1752,119311306784854),(1753,1139531116745236676),(1755,9445881522749001294014),(1756,9298059812248247607377),(1757,8892402627796626940069),(1759,4169401049959085973511),(1760,4169459613798484222000),(1761,1008926177124515936),(1762,32039854985043494433767428),(1763,4058752127205888016406),(1764,4058752127205888040982),(1765,77380661434355422500454590),(1766,1153045214430683344),(1767,4503229787095005882048728666259588),(1768,18135842874295424141901830),(1769,4686022496006420889679),(1770,4685981958661636603942),(1771,1004424226764587060),(1772,968384430870790289),(1773,1918587497101152796676),(1774,14610298741271156154444),(1776,68725181423645),(1777,1067476821644869837),(1778,12684927108),(1779,4169459609948582707241),(1781,120960574890117),(1782,54432134520902),(1783,88255421988844984502124548),(1784,18777495598732707600222072007502741510),(1785,563003285440184340),(1786,1382790499314140931340552006288776257144504326),(1787,572025878663061566),(1788,140203907670214),(1789,9445872508948784226466),(1790,77380144830928721678827695),(1791,135255031472341),(1792,270245118056177705),(1794,3911169165220282744908),(1795,122106119944511073196294188),(1796,463904850171043881),(1797,4169459613796068098093),(1798,3837251556495415623687),(1799,1085491218744918085),(1800,72846304040972138493558980),(1801,436895898468065297),(1802,3837386685927331012676),(1803,436899746758762513),(1804,9445881521099197178046),(1806,140754603090127),(1807,1099008067021586604),(1808,131949516365927),(1810,549493036447842323),(1811,140752589611216),(1813,1787996129121157170),(1814,954878033323925636),(1815,1013420427144495249),(1816,1153060607929049304),(1817,51683154124870),(1818,8560257638483816398993),(1819,1062977070576607396),(1820,179771359150084),(1821,1080990362527146036),(1822,31435871762645741338026025),(1823,14610384314611744284750),(1824,468400752277233669),(1825,68726725238869),(1826,122060287959238),(1827,97926385999568826144456708),(1828,7969952820925856006280),(1829,90713736257586),(1831,69827377856572),(1832,77077876451020516003250288),(1833,4058752127208505663561),(1834,572010485164728400),(1835,4685981954812607651913),(1836,743151116342337544),(1837,1035941177416278159),(1838,1099008066618687525),(1840,563003286044237904),(1841,9445881522747457839224),(1842,68723436593188),(1843,572024229798355023),(1844,65894242622850078675615876),(1846,549493036112338963),(1847,3837206520499544596488),(1848,2150079035656061487387155575750660),(1849,7181320242),(1850,68726725271643),(1851,9445872510601273245915),(1852,68726724976693),(1853,65799361937179488720926154769025155113),(1854,77379554481081215765618885),(1855,4169459613797343174701),(1856,508967238012370989),(1857,14647106647829904506884),(1858,8302034753247350743185),(1859,436895898468458528),(1860,1139532216055480360),(1861,4612235519711716900941),(1862,9408979022453518598306),(1863,468426593351049284),(1864,563017029469773901),(1865,8117540287062857785477),(1866,103913848496181),(1867,3136266277794537988117),(1868,138546988802140),(1869,1153054008510218415),(1870,999912929481638033),(1872,4021858607171692167176),(1873,1013423728363749521),(1874,1085491218744918212),(1875,9335065932723455115348),(1876,127007888842916),(1877,7637807827212045525128),(1878,1139534964834541732),(1879,1139532216055480440),(1880,69825297080375),(1884,38085074311364760614322205),(1885,572007736318550042),(1886,382836208453361669),(1887,14905446626656480772125),(1888,32989308690452),(1889,77380661434351572666007672),(1890,74357461319990176701268134),(1891,4464621033075992297545),(1892,4169459613797142044720),(1893,119861063303365),(1895,17614035657403322253988199937570127876),(1896,1139532216055480372),(1897,51683154124822),(1898,69825095983126),(1899,3099179116718851145732),(1901,232759024621524324023240015876),(1902,279253417023889449),(1903,571987392802971689),(1904,2150175606465544499997794957099037),(1906,314468809722701085341483606036),(1908,5192923329039423368142486027804713),(1910,75566940622994009411387555),(1911,1153060609002799323),(1915,5192928265382676990855906528378902),(1918,1153054010859258063),(1920,436891499951816733)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2506713 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xde37186d5006d 0xa02252c4a51695 0x154427f8753043e 0x12942f5862307ba) (w 0x1aac2e585e30552 0xbdc6d98e210cd2 0x13b441e865f091e 0x1c1c04686e3006e)) (q (w 0x9b201bc6a50a7e 0x1b8c35585e315ee 0x123c17b8db30cd2 0x23c4276883d0cbe) (w 0xde29f802b006e 0x3a046cb3715dd 0x1622140c403081e 0x3942252ca9104e6))) (q (q (w 0x1a9c4fb453f8a42 0x1a9605c8ed68b8f 0x1c01b86d70289 0x1b5c15440078056) (w 0x1c01b802b028a 0x14742448476800f 0x242c1f883928057 0x160a154c8c3028b)) (q (w 0x16f46b846a78b46 0x180458947078b7e 0x1cee32884768c03 0x111a39ececb08a9) (w 0x185c6dd475793ae 0x73e0e78373081e 0x27843c3c1851ce1 0x3b5a3f4c6790fcf)))) (q (q (q (w 0x1bbc3c58e3f0992 0x146427285528fe7 0x115c35484548ff3 0x209e2918e848d53) (w 0x174a422cde11005 0xed46f648c58722 0x1740cf4957985e 0x15524bfc58f0b1a)) (q (w 0x325c46c498589ce 0x2a824c4c8bb0b4e 0x235c44849d18cde 0x258446f87fb11a6) (w 0x233c29b89691542 0x235e24888790916 0x21c2f483d711bd 0x36c4b089510c46))) (q (q (w 0x287c132880901c2 0x1abc35582970b96 0x224412888d70c96 0x1a3c2ab83dd10f2) (w 0x12544c488d50a6e 0x1244467868509ce 0x199246bc9850916 0x1ac20b7c16f02e2)) (q (w 0x275e2ef8989855a 0x27de43c80a910f5 0x285647580a91325 0x28d600380a90f9d) (w 0xd246bc51911ad 0xebc3588a47055a 0x1b8c20682f30bc6 0x290628d8d32806b))))) (q (q (q (q (w 0x7fe2b781ff1c3d 0x292e18285e915b5 0x30fa01ac4ef0069 0x384252fc4890a36) (w 0xa3413682dd0ef6 0x122400a8019001e 0x9b427781c484db 0x166437185a90b46)) (q (w 0x2f540548d2094eb 0x11dc330859694fb 0x198423b4a918ce2 0xf1c00a83329543) (w 0x2b1e11d896c954f 0x1b8c2ac8aa71c89 0x2b4e24584ef09ce 0x3c082807f19bd))) (q (q (w 0x146c56dc0150032 0x139c277848b15a6 0x13bc2458ada95a7 0xcac7224adb89ce) (w 0x122c5698adb0a36 0x16ac72c8a4695a7 0xe6c03688d9160e 0x217c3f58413073e)) (q (w 0x5a46e688bb1a42 0x1b8c24585550a2a 0x2b7628f855495b7 0x2b4e371848b15a6) (w 0x2b76371848b15b9 0x541c281051b9d 0x122c204854b0f5e 0x389a2a5c4e709de)))) (q (q (q (w 0x152c5694ae38dc6 0x152e5718add087e 0x3a9c28d8cb515a5 0x152c24586e309da) (w 0xe1416e8d9e95a7 0x1ebc69080150032 0x211c21147af882a 0x14543d78adb0f7a)) (q (w 0x2b4c6e6855502d2 0x152e24586e30a96 0x26123d7c64b12a5 0x192c39d49538a2a) (w 0x26161e38e448e77 0x9e2015c66f0055 0x1f6c0c6821f177e 0x29d412889790ce2))) (q (q (w 0x7cc14684970182 0x1dec0158b4b1152 0x5400c838505c2 0x122c4a98ab1001e) (w 0x3a94371854b14be 0x6400a877b05ba 0x2ac452f8385001e 0x1b8c24589530a96)) (q (w 0x7ce1528b608057 0x152e28485f10d89 0x349253ac59d1c29 0x3742569c60b0656) (w 0x1f443b4adb8b9e 0x1741304add8fc6 0x13ac22a405d9bf2 0x1d54575cecb15c7)))))) (q (q (q (q (q (w 0xa847004aed8cd6 0xa3e4d7828e95ef 0x198e32986631975 0x3b6a4d7c15917e9) (w 0x302423646ff8dfe 0x25143a2849d0f1e 0x2a5c75885f10432 0x173c33a8ab51256)) (q (w 0x61c2328276893b 0x33943c7874904ae 0x34ac3c587890f76 0x19d424e850d0936) (w 0xdc224ec5cf072a 0xb8423b4afb8982 0xd4c34c4b1385be 0x2a444843538d42))) (q (q (w 0xfd42e44b219126 0x1d2c3e085d4964b 0x2c9e28380ce8bab 0x1a74596c6771289) (w 0x2cb259bc4d516de 0x142c4934b2d8cf2 0x1c4684b45885e 0x39741354b4d8152)) (q (w 0x2540e580d90cc2 0x1a7434d84bd0b96 0x164a5afc2f70cd6 0x19c4192816d02e2) (w 0x149c0604b7b906e 0x2e7e5dc8b9b8a5a 0x27de43d800713ed 0x2b7e0b8816d15bd)))) (q (q (q (w 0x5ba5d6c5d71a05 0x15625dcc4350cd2 0x2d441a14bbf8916 0x2d460b583f10c46) (w 0x2ee21c5c38f0715 0x257c2874bb98d06 0x2f463448eec92bf 0x172c2ba8ecb05fa)) (q (w 0x1c475487ce97c3 0x3400b85b116f6 0x2d7a5fac16b0026 0x38da5afc2670c82) (w 0x24da600c17102d6 0x19bc5dc4c0984e6 0x1684367882e9773 0x30860b8816b0b32))) (q (q (w 0x5ac17985e30ae9 0xe12617c66702e2 0x14bc1c24c3b8876 0x149c296838498af) (w 0x31a63418d8a98bb 0x5ac33385d70ae9 0x37843fe4c6b82e2 0x32d607287fc9957)) (q (w 0x94406f80e71899 0x20bc58c87d49987 0x3400b85a10b36 0xcca66fc16b0026) (w 0xe146858b3f091a 0x317662e866f0026 0x1622062c0df0189 0x111a0cac1950622))))) (q (q (q (q (w 0x340e06f8cfb885a 0xdf4297812d02a1 0x343e15881dd002e 0x1f2414f82e71329) (w 0x133c6ec8a1f0896 0x26c00d80f301ca 0x21540aa82b3056a 0xe1462e84990a52)) (q (w 0x4c00680171a1e 0x10fc2bc884303ae 0x1db44ca4d0f8562 0x346e42186430856) (w 0x280c22384cd1911 0x9a413e81ed1a36 0x32d41288843143e 0x26cc687838719be))) (q (q (w 0x4c00b800d0fae 0xccc0798e2e9913 0x55423c83d30136 0x3400b848b0a3e) (w 0x213204dc1d70026 0xac404d883b1912 0x4c00b87d70af2 0x26e21f800d1366)) (q (w 0x11e411383d3029d 0x26c704881e81e7 0x89e2948c568137 0x5c40b585b50d9d) (w 0x315e1e981548d9f 0x1b3c629833308ea 0xc1455585eb0faa 0x15e4009800d002e)))) (q (q (q (w 0x293c2ba4c53886a 0x14a429782271d96 0x38241588c5308f2 0x5c40b5866b0f86) (w 0x252442a8487086a 0x5c00688b51842 0x56461c42278026 0x26c11387ce949f)) (q (w 0x3400b87d71366 0x294c00d409b8026 0x294e151801a844f 0x3400b80d9044d) (w 0x1db43f442278026 0x1a746e887490c7a 0x210c26a8d4116de 0x36c07086f504a2))) (q (q (w 0x21523f4c2a3143e 0xb6c3a486dd0566 0x34a4158822f193a 0x1f0c0308e0915ee) (w 0x1fa441d84910232 0x287c06d80e10dea 0x74400d82af0546 0x774009800d002e)) (q (w 0x214461082271086 0xdc610857704a2 0x1f0a01bc84d0af2 0x4c006801718fe) (w 0x26c01b80f504a2 0x1fa62d1881e855f 0x20cc4268c2180e2 0x20ba04dc09b055e))))))) (q (q (q (q (q (q (w 0x5c3e782271aae 0x89e1288013001a 0xe12157c3c70665 0x156427284eb0802) (w 0x13ac5574c398aaa 0x148428b8385155f 0x1f6261cc6dd1872 0x4c00680170136)) (q (w 0x314e51284468137 0x207a04dc09b1045 0x15041db83b31556 0x1fa404d8227099a) (w 0x11c407a8036844f 0x20dc61083130f9e 0x4c0068017044e 0x13fc5ab40378136))) (q (q (w 0x1fa66108836844f 0x16141dc863d0d7d 0x26c2fa818d1556 0x22d43e185a30fb2) (w 0x2d5e0098017001a 0x20ec617803710a1 0x1f5c2468ae718ba 0x15e418283130772)) (q (w 0x20bc5ab87d30762 0x20a4128827901ea 0x1f643e188b5031a 0x26c00b8013001a) (w 0x31743f48832806f 0x17b43ea8b190d9e 0x9e407a80370b12 0x26c1d8857902d6)))) (q (q (q (w 0x22d43e185a3031a 0x1f4c41487d904a2 0x34009801716ae 0x105c57e4037905e) (w 0x1f5c3ef8c5d0496 0xd1c23586db00da 0xedc1df86430faa 0x161c07a85e90bda)) (q (w 0xdc18482790b12 0x168c1288b570fa6 0x1f0c41487d9031a 0x15e404d83b1116a) (w 0xde009800d002e 0x26e36e851d177d 0x179c0b8816b1501 0x30ec60947df8ade))) (q (q (w 0x3400b85970656 0x1fa60b8816d0026 0x4c00680170fb1 0x5ac0e887de9503) (w 0x29400d47df82e2 0xfc44ed85411052 0x4c00b800d1502 0xc144ef857495cf)) (q (w 0x1ff25abc5e313bf 0x25243eb4bbf899e 0x304e0098017001a 0xcdc0098c570661) (w 0x15d2610c46109fe 0x188c30585cb1d96 0x17a45f08622985f 0x30840aa859707b2))))) (q (q (q (q (w 0xfc40b8816d02d6 0x2f425f0c66b09fe 0x30ba5e8c37d06ee 0x19ac0b8816b0bd2) (w 0x10c41168a889843 0xd1c237806b00ca 0x2f446108597060a 0x20fc3e18be101ea)) (q (w 0x4c0068017006e 0xfc4421817102da 0x186433587df0b32 0x8b66098ae7058e) (w 0x19b4544c0370fb5 0x4c0068017045a 0xad44a28ec6845b 0x17ac45a8b170566))) (q (q (w 0x4c00680170fb6 0x165a5f0c85510a2 0xddc30a85e713be 0x19c40b7868d06fa) (w 0x14243eb843517c2 0x8b442a85030a0e 0x186433587df0b32 0x4c006801703a2)) (q (w 0x75c0b8816d02d6 0x2b9c54083f103ba 0x8b6243847683bb 0x186433887e90522) (w 0x3ab433484ff03ae 0x10d40ee817102d6 0x2b9c42a85070fae 0x2a240098017001a)))) (q (q (q (w 0x75e009800d002e 0x2ee441b80071099 0x1a361598bc68523 0x75e0ee829103ad) (w 0x7762cb8b570fd1 0xa460eb8bbf1065 0x5c40b6816b03b9 0x17ac28941dd8cce)) (q (w 0x17a43d281dd0fb6 0xfc44218da10e8e 0x5c00687d715ce 0x30120eec8510026) (w 0x10b400f86ed006e 0xd0c222844b008a 0xa4403881dd05ce 0x75c41985a707e2))) (q (q (w 0x1424113885483bb 0x140c59d8854844f 0x1fa411381dc8fd3 0x169c03887d710a2) (w 0x5c00681d71066 0x2a220eecae70026 0x1c43eb81dd0ce2 0x169c0098017001a)) (q (w 0x25120eec1d71066 0x14244fd82b3056a 0x1f6c42a8ce50a06 0x3400b86710cde) (w 0x1eb41a142278026 0x1f0c182842d00ca 0x17a44a28597030e 0x1b043dd883f0f1e)))))) (q (q (q (q (q (w 0x17343c58d2b19ca 0x5c4fd86750b9e 0x5c40b68013001a 0x24ba4efc5a71086) (w 0x29ca5abc2e70b9a 0x2d5c038884313be 0x26cc24049df8b4e 0x1944368858b1773)) (q (w 0xb1c2ba858b8c9a 0x2d4442a82e50b96 0xee42848e8f0c46 0xcdc0b8816b077e) (w 0x1f5c57384ff07e2 0x75c41985a700e2 0x4c00b800d116a 0x15d42c5857096a3))) (q (q (w 0x21542e582e5058e 0x277c2818e75165e 0x1f5c0ee822716a2 0x5c45a85a700e2) (w 0x5c40b58013001a 0x13fc54083f1066e 0xa440eb883315ce 0x22d42d3807083bb)) (q (w 0x20cc009800d002e 0x39d4539429183ae 0x2ee22c5c84313f6 0x162c2e585750ca2) (w 0x5c40b584cd044e 0xb9414887d709fe 0xee4182834905ce 0x2a040eb8833068e)))) (q (q (q (w 0x3445a85a703ba 0x2b9c1f88013002e 0x17a456f8a88844f 0x89c42887e91b42) (w 0xd1c17383050772 0xfc445a85a70692 0x7740eb883315ce 0x5c00682910fae)) (q (w 0x309c2c141d78026 0x16a45fa41dd8b0a 0x20bc01b883f0f86 0x5c00688b503ae) (w 0x3454441d78026 0x1552113c0170026 0x16643ef4291873a 0x1f7e27285548b17))) (q (q (w 0x1a7434d849d1501 0x214442a86751086 0x5c00688b5146a 0xa8c3fe47e98026) (w 0x28d442888290fd2 0x4c00b800d116a 0x1ff62478c388fd3 0x210e3358bd11841)) (q (w 0x277e27584e50709 0x162a540c6dd19cd 0x19cc0b7458b8cd6 0x156434e8453089a) (w 0x2a0425e89df0a42 0x28d442882a30dba 0x5be00b8013001a 0x5c40b683c71d89))))) (q (q (q (q (w 0xcc44218596889b 0x19b40b783dd089a 0x162c3fe8037107e 0x5c40b686190036) (w 0x118441481d71076 0x5c00688b5146a 0x33aa0b7c7e90026 0x5bc41980710b36)) (q (w 0x4c45a87e90d6e 0x20ca0b7c017001a 0x1f5c3388dff1956 0x214400b800d0026) (w 0x20ec01b802b107e 0x5bc3eb882903ae 0x5be0098017001a 0x75e24581051341))) (q (q (w 0x26cc226c5310901 0x19bc23082e105be 0x135c5ab458b82de 0xb8416f8bb88fd3) (w 0x133c38047fd88c2 0x1f3c3e483f10a82 0x122c243848d1b86 0x5bc1ba838106f6)) (q (w 0x87c3e1484389fe 0x1f6445a87db0b36 0xb8416f847d0ce2 0x13fc421810502de) (w 0x172c2db856c9087 0x1f6c1f885eb0c46 0x370c45a87c919b2 0x122c246864b0ce2)))) (q (q (q (w 0x41442184790902 0xb7c16e82e30c32 0xdd41c0837b05c2 0x190c222484382de) (w 0x311a4d0c39103ba 0x89430a49b38906 0x772544c5930b1a 0x87a56fc78b0efe)) (q (w 0x13fc3fe4ae78b3e 0x2d4624384788ffb 0x162e421858b0fa5 0x36400d82a316bd) (w 0x2b02421c7cf1376 0x1c44214ac181b2 0x162c5ea82e10b52 0x5bc1c0837506f6))) (q (q (w 0x1f3c51a87d10926 0x2f5445a85a900e2 0xe041ba837b0b16 0xdec1c0875502de) (w 0x20a43e1816f06ea 0x3a2c1088da89087 0x11aa5afc58919ca 0x1c025dcc42f1cea)) (q (w 0x294c4144bbf8992 0x2f86280854097a3 0x2f4434e4bf587e2 0x28d43e88677177e) (w 0xdd41bd858b17aa 0x2efe45a816f0702 0x25141198d9b0369 0x1e84324827f0f86)))))))) (q (q (q (q (q (q (q (w 0x1dcc0b983ff08c6 0x14146ee866b0aea 0x1a642a085cb0b9a 0xb743db82e30d3a) (w 0x1f442d380710f9e 0xdec2c58bd5146a 0x22d40b7838106ea 0x2efe42183f1177e)) (q (w 0x1f445df84d50e01 0xdec2c58bd5146a 0x22d40b7838106ea 0x370c2488d0c8e03) (w 0x1c43e782e10e02 0x2f5445a88430b4e 0xe041ba837b0b16 0x1a72380c16f05ba))) (q (q (w 0x20a438084bd14a6 0x162c5ea8a350fa2 0x5bc1c0837506f6 0x392c2ba4701916a) (w 0xa8c35085cb0cd6 0x1f3c16e82e30036 0x28d43e885a700e2 0xdd41bd858b17aa)) (q (w 0x210c45a816f0702 0xd4a5dfc7010c82 0x188c3158b8b041e 0x2efc41443538d26) (w 0x2efc25e8d80977f 0x210c2d380710f9e 0xdec2c58bd5116a 0xb74170838106ea)))) (q (q (q (w 0x1a544148ccb02de 0x1f443808641177e 0x162c5ea88b5146a 0x5bc1c0837b06ea) (w 0x1a5629180968b17 0x972380c5ab1235 0xd7a421c35b138a 0x8041cf8181005e)) (q (w 0x1a6a100c25d0ada 0xd7e3a58945054a 0x2b24e2c0f108b5 0xc1c3c4407580ea) (w 0xf9c2688548946b 0x18061958600977f 0x3a4a5e8c2a31035 0xa8c2a14c058076))) (q (q (w 0x304e0b9898e8a87 0x14547658ae31695 0x2b8e33584350a36 0x5cc445898f1145) (w 0x237c6ab8c2181b2 0x13942758aa6984f 0x2c2617c5550ab2 0x156403f82d903fe)) (q (w 0x2a9c19683d30232 0x139423c8c1f1d96 0x32ec22c885515c6 0x15ac2b18c270ad2) (w 0x121c22d803b19da 0x237c3358c21086a 0xec676811883ff 0x19ac21a848708b6))))) (q (q (q (q (w 0x1ec2196c8df1842 0x18d423c83d50956 0x8bc48f83dd060a 0x6ec5628349068a) (w 0x32ec22c817310e2 0x33b42b582e50ad2 0x10d4243845b0076 0x309c61088cd0cd6)) (q (w 0x1840ff88fd11be 0xf3c76541ff865a 0xcb660f847d0956 0x33b40ff862f0ce2) (w 0x121c22d84590076 0x19ac21a892310aa 0x7fe6108c2711be 0xcb633884350659))) (q (q (w 0x158e1e883d508f1 0x305a289c5130a81 0xcac54d405980b2 0x13ac60145698ce2) (w 0x18be14d87868ad7 0x18d615285cf0d41 0x15242a283b507f9 0x21565f582768f63)) (q (w 0x27224f8c15913e1 0x24940b988a317a2 0x7fc44588ef000e 0x2f4a0ffc8df1246) (w 0x46254dc78b0fe6 0x2b8e03081a514a2 0x3b2a5e9c38905dd 0xc947084beb8a52)))) (q (q (q (w 0x271617c89c49807 0x30860f381e504d5 0x1522613c6d91731 0x1d2261cc4cd15c2) (w 0x17846124c3b97ee 0x3bc03b88288bc3 0x40423e4c25805a 0x1dec18f800e988f)) (q (w 0xf241ce80c08ef7 0x3246ab4c578956 0x322617e8cbc98bb 0x302655c4e50181) (w 0x20a265ac4150812 0x341265ec1070202 0x1df43bf874717f2 0x336631e86c09997))) (q (q (w 0x2b7e5a98b9315bd 0x2fe25c9c32b1821 0x2c4a608c54716a6 0x42660f810b0212) (w 0xc72085c2e5028d 0x1cbc5fc4b1380ca 0x104c0604cdf9bde 0x156c28a8ce7880e)) (q (w 0x15ac6554ceb8aaa 0x32ae2418ceb1576 0x302675c06d1a51 0x3c45664a419482) (w 0xad407d4ced90f2 0xc145554d058566 0x2fae2978bea9a1b 0x772687ca591ad1)))))) (q (q (q (q (q (w 0x8e43154d1b9996 0x17a455a4d258b56 0x2ad4564846a9a5b 0x141c1c1887c9593) (w 0xad46aa4d3389fe 0x2ad449580f90776 0x1864699892d08d6 0x21dc05488890852)) (q (w 0xb1434486c89a67 0x2f942ff819f0182 0x19b43ba805d1922 0x21cc699888b09c2) (w 0x168c43b887f0ac2 0x208c03885990b5a 0x2e7a270c619110e 0x2e7e411877517ca))) (q (q (w 0x21f256bc40f15ad 0x16d456b4be58136 0x17a46868c329a67 0x176c67e86330182) (w 0x21fc2d188730b6a 0x2e6c3138887173e 0x208c270887b0cde 0x34d412486269a6b)) (q (w 0x21ec33788231736 0x5cc58c4d3589c2 0x34e6699822f036a 0x21fc0c685a31a6a) (w 0x21ec445848d173e 0x2e7e443887309c2 0x92c43f8ceb0fc5 0x221c411822f0eea)))) (q (q (q (w 0x33ae2d78a8c8497 0x2f9643e841317c9 0x1f8c05189f11001 0x28e30c839d082e) (w 0xa1425480b918f1 0x1bcc3a186eb1652 0x1cac39a8c9d03ca 0xcf46f78d29036e)) (q (w 0x6342d6888105d6 0x2e4377433d8612 0x2cbc224878b176a 0x190c1848275067a) (w 0x16240ca86450c7a 0x21fc0c685851b8e 0x176431b85e90bfe 0x28c1c385ad1102))) (q (q (w 0x92c270887b17ca 0x21cc5cf8877110e 0x17fc56a40a39116 0x2a9c6bb827a867b) (w 0x2bc31b82b10d12 0x2b5633786cd0d8e 0x30407a8305167d 0x17a43028dc70b12)) (q (w 0xcf443f818d15aa 0x2e6c43b85ad0bb6 0x92c0518b9b0c4e 0x208c4398b9f10ee) (w 0x21ec445866f110e 0xb046fd40a389c2 0x17646eb42438486 0x316c2b88cbf196e))))) (q (q (q (q (w 0x3bc65e81811052 0x121c22d86a901e2 0x302125c4350cd6 0x215a19ec66b15d6) (w 0x1992270c8770b5a 0x324066847b0966 0xcb406886648193 0x32422c845b095e)) (q (w 0x1584338866b086a 0x33633886008193 0x34676585d90241 0x2dfc1928c5706b5) (w 0x21fc2d18856865b 0x138417b87ab065a 0x37ac65e432d8b32 0xcb424284e08c03))) (q (q (w 0x181628a833c865b 0x96a56ac00b0191 0x165c332861503b2 0x32fc19784b31736) (w 0xddc3388435198a 0x96c4e0882884b7 0x19ac21a882315aa 0x32f423e425b8ac2)) (q (w 0x3bc3388829065e 0x11541d485750072 0x96c0608ecb1976 0x2e4c2b0866b086a) (w 0x96e2438671086a 0x3bc0648ecb08b5 0x3263358435090e 0x60425e803908b9)))) (q (q (q (w 0x22242e585db13f6 0x19ac0a381210ae6 0x16bc30c85610af2 0x3246058380828f) (w 0x208c1808ecb197a 0x92a064c671086a 0x16bc33581210bb6 0x92c24380c88497)) (q (w 0x32612d85af019a 0x21ca125cb9b128d 0x33dc199425b831a 0x169c442445d9866) (w 0x10d411644b390ee 0x251e2468e44845b 0x26164fb8c571309 0xe744c2848709e9))) (q (q (w 0x26164fb853706fa 0xf1c4c281d710f9 0x177c1d2498593ee 0x1234325841f0dc2) (w 0x42a4e0c4790902 0xabc1a186190af2 0xc141ee8877083e 0x296455588568217)) (q (w 0x42c192841b10fe 0x7bc16089c1060a 0x5444458089011e 0x1f8c0828b3b029e) (w 0xf74411854902b2 0x12c44fb8c57097a 0xe740608801095a 0x261459e887d1da2))))))) (q (q (q (q (q (q (w 0x385c3f1410b90e6 0xf744be841b8836 0x270643e8801097a 0x13840858985167a) (w 0x174198410b8216 0x107c33d805d9bf2 0x19ee08584f68663 0x19ec270841912f9)) (q (w 0x100454e80c089c3 0x339c20084b2930b 0x13841ce84e50182 0x2cf61ce84f895d7) (w 0x222a59fcaeb0216 0x2cfc1be83311caa 0x21f41ce84bd07ba 0x1384196887b15d6))) (q (q (w 0xcc457589c08663 0x30420084f88663 0x26ea270c10b073a 0x222c163815119da) (w 0x21f44ac85410a0e 0x138421b84e50962 0xf7421f8b7f10f6 0x138619b8c57097a)) (q (w 0x1c443d89850cf5 0xe7419884e110f2 0x2616586841e89c3 0x191c216878704f1) (w 0x21ec33889789383 0x1394256887900e2 0x2bae198839d0182 0x60c2b086e71649)))) (q (q (q (w 0x215c11d806d0372 0xf1c20487e3110a 0x21dc1988aeb0796 0xe74270898509c2) (w 0x1b442b44e18216 0x19c423b8305068e 0x12b443c807110f6 0x339c43b87e309ca)) (q (w 0xf742a68419083a 0x1076270833118ae 0x19ea373c6db1925 0x414685467b883a) (w 0x8b2575c671090e 0x19ec3388c57078e 0x8b457580c0845b 0x8b61ce8c570cf6))) (q (q (w 0x222c27c84af0dcd 0x8b443d85410a0e 0xe7462b84bd07ba 0x42c20e887d09c2) (w 0x192c32b89f2845b 0x12341258d0b1116 0xd2c1a884ad020a 0x315c25e88230ef6)) (q (w 0x39140858889073a 0x53a125cc57091a 0xabc02d834b8112 0x1076173844a86a3) (w 0x121c082835108f1 0x8b40858c5709ee 0x30425885370496 0x2d421a8c39d0816))))) (q (q (q (q (w 0xdf41e384f3020a 0x315c29b83510842 0xd46125810b073a 0x4141578cf90099) (w 0x33e425b440b83ae 0x12c4125840a8843 0x315c2a68cab19ce 0x8b41a8887d0a9e)) (q (w 0x102e21082ae86a3 0x270c672829716c5 0x8bc2058c331116 0x2dbc31a8da70c52) (w 0x139443c880116ae 0x315c25e83dd0932 0x21dc1a888850662 0x2224116887f0496))) (q (q (w 0x1ad2205c54f0216 0x22c43144421815e 0x270c52c8ce5052e 0x2a9c1e584211116) (w 0xf742a7840b0182 0xcc41ce8c57097a 0x21fc1258351110a 0x26140858889045a)) (q (w 0x42c1258351073a 0x102c2a689848817 0x42c1ce824b06a2 0x3041638cf08497) (w 0x21e41ce854f09ca 0xcc4125887b00e2 0xbe4325845a86a3 0x350c5668ced0da2)))) (q (q (q (w 0x124c163815302a2 0x12bc25884ad083e 0x315c1a884f9161a 0x1c443c822d073a) (w 0x1864198824b10f6 0x139467341538216 0x3d46e4885685f3 0x17a4258815110e6)) (q (w 0x1b6c67886cd0182 0x315c0a98885058e 0xcc4116887f073a 0x18a411a8da882a7) (w 0x2dbc3f18a970b9a 0x200465a888514b2 0x395443e84e505f2 0x19d44e189fb03ea))) (q (q (w 0x1c443c81531116 0x8b443f824b10f6 0x220408588890662 0x1082085c4bd07ba) (w 0x221a0a9c3cb078e 0x176c090410b8216 0x8d63b983fe845b 0x28b2125c4ff1c89)) (q (w 0x42c3d542f9831a 0xd465c68c2c8663 0x102e37082c10afd 0x37f40858eef0181) (w 0x90c2058ad70c76 0x175c2cc88230dc2 0x302210c88712fa 0x90a25bc5290a5e)))))) (q (q (q (q (q (w 0x138641182438dc2 0x39da27bc02713f1 0x18ec6fe80c10216 0x1384370840b15ae) (w 0x199c41185d70b6a 0x41425b8af28817 0xb0416786e3084a 0xddc34286b30d56)) (q (w 0x221c4fb882306fa 0x296444542cf8216 0x1dec1e4894689c3 0x221c4fb88230182) (w 0x19ee70988008a9f 0x1034208887d0fc6 0x102c33382cf0a9e 0x42c3d5887907ba))) (q (q (w 0x2962167c88713ee 0x1382355c5e91752 0x188c59d8105109e 0x221c442842113ee) (w 0x221c4fb843b0816 0xb3c2e5839f0a9e 0x71452042cf87ba 0x27dc24486e312a6)) (q (w 0x17944c444e1910e 0x27dc25b89468a9f 0x208c3bd88b1910e 0x1aca4a3c88713ee) (w 0x21a40e2865d05ae 0x2e8a0e2c6670bc6 0x208c1608241011e 0x29ac0958d14930b)))) (q (q (q (w 0x189411784b7134a 0x222c2e585e50d56 0x208c4c2895b0d66 0x199c210840b110a) (w 0x1a1444389f70876 0x1f8c1fb867a930b 0x21f40e28947130a 0x27dc3d5887909c2)) (q (w 0xb3c2058885110e 0x215c3558aaa838b 0x21cc182888b10fe 0x38d40828b3b094e) (w 0x5643f184a7891a 0x12f416784210a92 0x20044fb843b0816 0x129a270c887038a))) (q (q (w 0x10ec20582cf0842 0x365a253c88713ee 0x1f8a33dc6d70cde 0x221427083f7094e) (w 0x346c43f44a78816 0x13d4434855d0ac2 0xcdc2308881087e 0x1aac29b86670842)) (q (w 0xf8c1f6888713ee 0xd6a270c40b110a 0x121466682f70ef6 0x1f8c2468080928f) (w 0x1384179854902b2 0x21e429b84bd09ea 0x221c41189f7128e 0x13dc22340819002))))) (q (q (q (q (w 0x2cec44544e1888a 0x221c4fb84a70102 0x2ae2040c1c5059e 0x20443e84890dc6) (w 0x20644389f7059e 0xd44a98a5f0181 0x221c4fb84890dc6 0x716612835c806b)) (q (w 0x221c4fb831f1161 0x2cec4fb42cf86e6 0x87c43944a7910e 0x3b443d548b18842) (w 0x13824a3c88713ee 0x2b7c6d086430a72 0x4144de44e196a6 0x1f8c22580d9130b))) (q (q (w 0x188c6d0823b0722 0x138429e853b0c52 0x21e445885030a12 0x118444082cf128e) (w 0x21fc42b8421066e 0xd443e80810b62 0x129c44586ab110a 0x1a3c44389f70816)) (q (w 0x157412d8584859f 0x21fc05a87050aea 0x8ec2e587e310ae 0x215c3148623045e) (w 0x140c29e84e084b7 0x332c0ee863d0d7e 0x21e412d83ed07c6 0x12141ab835506b2)))) (q (q (q (w 0x129c44586ab059e 0x16c443f803510fa 0x27dc23088810102 0x108419b868f110e) (w 0xd620588850cce 0x190c23b83050b05 0x8942c94081884e 0x19c419285610b62)) (q (w 0xd72112c6110c2a 0x1ec628425b80ee 0x41425b8478859f 0x92e246824a86ab) (w 0x5f417580250891 0xd661738a2e86af 0x1b0a066c5af0199 0xeec1a1440b9282))) (q (q (w 0x108628483df0d7e 0xc72056c0730159 0x129e1a18349008a 0x138628483df0a81) (w 0x9f434c89631569 0x14f633a892b1386 0x1552042c2030109 0x189a101c5590216)) (q (w 0xb1c59c45938cde 0xcbe1978ca28c23 0x2e0406b84b50ef5 0xbc44118601188e) (w 0x1164329864b08ae 0x392225ac435090a 0x121419380770662 0x3c458a433190ee))))))))) (q (q (q (q (q (q (q (q (w 0x189e16981548c03 0x19c419983d30406 0x121c21a847908f6 0x43401889b28ca7) (w 0x43621a8653197a 0x10d4086851b0c09 0x146c19e410d890e 0x41c029804f15ca)) (q (w 0x14e2438435021a 0x20a40778bf108b5 0x14bc1aa804f060a 0x3b4427888770c02) (w 0x18421a80350cd2 0x20a2086c487065a 0xd1430082e51a6e 0x13c23d83050c96))) (q (q (w 0x121c21a84b706aa 0x1a2c058433d80c2 0x35c44281270296 0x2ad42a086630c3a) (w 0x373c41484ff01de 0x27c43f1807300f2 0xcf41b983ab1002 0x10d4411833713f6)) (q (w 0x25ac08584bd065a 0x121c21f8461020a 0x20a2058c10d1112 0xcc403d80d7903a) (w 0x3bc25a80b110ee 0x21dc198807b1052 0x11f41828344821b 0x116422b864b05ca)))) (q (q (q (w 0x20a4065845a824f 0x1ec1a6864b01e6 0x25e428f807700fa 0x121c21a805303ae) (w 0x45421a812680a7 0x14c43e810d0162 0x221c0308487065a 0x19a44e34053820a)) (q (w 0x1f8c1ee8af48163 0x135419889f10a82 0x46440080ef0292 0x147c43e80b11112) (w 0x121c21a84ff096e 0x1e9a058c10500a6 0x1914414827500ae 0x4642c380f101de))) (q (q (w 0x3ce1828857031a 0x11e4196887300a6 0x2c423d867110fe 0x14e0828487086a) (w 0x296410f8bbd1555 0x121c42b80c910fe 0x21cc0298885020a 0x221c19689491116)) (q (w 0x2c627580c080a7 0xd12064c6e50ad5 0x3072086c34717a6 0x1b6c5d341278d12) (w 0x52e36985dc8293 0x1b2c102822913c5 0x139405842058d06 0x87e036815a8163))))) (q (q (q (q (w 0x36c422c43318372 0x18f41a88ada867b 0x287c06d869d0d42 0xd3615182510b36) (w 0x37c21aac3b312ad 0x1d21d9c42f0862 0x1c941d740758822 0x5bc5d68848875f)) (q (w 0x1f5225ac85102d6 0x5bc42444b78b16 0x181621d8a008bbb 0x2182329c4f10d65) (w 0x15b2331c85f0152 0x29bc405468b9d96 0x1b4e467887b11da 0x1c9645d8c751195))) (q (q (w 0x2a4c43687011191 0x221c5ad89208e03 0x1c443d47a791b6 0x19ac34547d590f2) (w 0x236c05488ea8d17 0xe9c1d083ae90a3 0x1c721d3c3ab075a 0xdea1d6c42b098a)) (q (w 0x125a458c0ef01e2 0x8b24a0c4e509d6 0xd92116c66b05ee 0x9f44ae440f881e) (w 0x1140218a44928f 0x48462c8bac92af 0x191c348495d8bae 0x7f437a827712c7)))) (q (q (q (w 0x1b3c424496b8782 0x16d40ef46cf82de 0x21240b8816b0bae 0x16842fd417182de) (w 0x130469e41df82de 0x21266d785450a8e 0x1bd44fd82e9141d 0x17dc55287490716)) (q (w 0x95c2be81869313 0x234285898908ca 0xc342de892b0782 0x10bc4c4408d8aee) (w 0xacc35e8631124e 0x16f41868577011a 0x27ec1c68d5a811b 0x86455a438b8716))) (q (q (w 0x22a24c4c92b0afb 0x17ea4d9c4e509d6 0x31ac2ee416f82de 0x212e710884a8bf7) (w 0x3a9a4dec6db1c39 0x125462049f189da 0x21a6333886893e7 0x300a0e5c66b0395)) (q (w 0x14b40a949f98912 0x194e334865282a7 0x353a2bfc6e10afd 0x1b844f34a018cce) (w 0x17562dd85d493cf 0x251a084c6710211 0x16f453c49478b76 0xb262ee82c8941f)))))) (q (q (q (q (q (w 0x2f124f5c6e113d5 0x1a8c2e34a2d8dc2 0x1a8e2d18aaa8b8f 0x1aa2136c38504d9) (w 0x19ac30446a98cd6 0x28be2d58e7a8c13 0x17221a9cb5506a5 0x16a448e45c98b56)) (q (w 0x37844d34a4190de 0x1c4054897d1482 0x290642288a0934f 0xe0a522c5db18e1) (w 0x2d9427b43838dca 0x2f7227bc445088e 0x131448c8e431856 0x37e21b4c42906d2))) (q (q (w 0x6400a800f05be 0x1a246334a5f9696 0x12ac4c64a6b8db2 0x383a537c6e50706) (w 0x12f42358445060a 0x1b941c1898d09fe 0x3a4427b4a798852 0x29e653c89a695af)) (q (w 0x1974506821d0b1d 0x104c52f421d8cda 0x17fc5358a09080e 0x74436c86b70b32) (w 0x77c41741d19712 0x2e2436c86b70572 0x29e403881d10a4a 0x7460388a790e02)))) (q (q (q (w 0x19220efc00f096d 0x1c215cce731c0a 0x16b44374a0d8e02 0x94442b4a5f9196) (w 0x2b7e2d6885895b7 0x1a7437581f509f9 0x136c07180dd13f6 0x30c3d644fd8cea)) (q (w 0xcec2628a390572 0x3a44214899f088e 0x2b7c038433b80e2 0x201a4cfc4290d22) (w 0x240474884f709b6 0x28e646683690cea 0x283430c8429133e 0xcea4cfca7903a2))) (q (q (w 0xcee21489010cea 0x1c42d681d110e1 0xcec27e87fe95bf 0x16b42bc861910ce) (w 0x267c33a8e9100e2 0x28e456f8a79141a 0x74450686190852 0x297c03841d194f2)) (q (w 0x74653c80a903a2 0x2e2219dcde1101d 0x7460e8807114f2 0x6d40f581e71c9d) (w 0x7c44e4417782ee 0x27ea27ec2a11c9e 0x19d44a2835f09be 0xd7e3a1879f06e2))))) (q (q (q (q (w 0x27ec72782a512e1 0x2a74179826c89bf 0x18642bc89f9019a 0x234c2d1885e84db) (w 0x19dc24d869c8f3f 0x267e1f38e8692e3 0x283a4fccb870369 0x2a9410c861d076e)) (q (w 0x28364958ab50a82 0x28e62d882fb0ae5 0x9fe13f827d04ed 0x19c42b085b112ed) (w 0x175c4988ace92ef 0x1d52498c6670dc2 0x2ae23aac4e509d6 0x234a148c51f0522))) (q (q (w 0x257a52fc0a9000e 0x10341994adf98f2 0xdcc2a88cd708ee 0x239a572c65f0caa) (w 0xed455a48e78772 0x1c42f4aeb876e 0x8642c44af390de 0x14643ef4af58422)) (q (w 0x15541ce85588a33 0x2c561d580b48fbf 0x24d259cc2970acd 0x20f249ac5a3031a) (w 0x34fa59fc43709ca 0x12346074b4b850e 0x2616246898496a3 0x22225a9c1d11241)))) (q (q (q (w 0x2d4c47d842914d2 0x2d4e58e862294d3 0x1b2a5abc5071ba9 0xcd25adc6890a56) (w 0x1044ab4b638b66 0x272445c898e92af 0x2e0636d8b9896ff 0x19c429480590901)) (q (w 0x2e362b08b878876 0x158475482f70401 0x16bc4bf42018cd6 0x10ac21687ac9727) (w 0x23723d6c44b088e 0x10f45804a319462 0x241a21ec48b0202 0x9860c1818d04c2))) (q (q (w 0xdc4695871501f9 0x2c06323842b085a 0x106a5ccc4191935 0x200426a88a707ba) (w 0xd44448b9910fa 0x1dc06b441b90f2 0x35e43c887700f6 0x15144e181310a79)) (q (w 0x229e28384c11d76 0x15d25cdc5071311 0x10dc0e540398072 0x101408584110182) (w 0x2e7e17b807d06ba 0x80a531ca630a81 0x12f44fd4ba38a4a 0x17bc0c48584974f))))))) (q (q (q (q (q (q (w 0x2ec61838bb08bdf 0x115a524ca4904ed 0xe7c2b842ff85fe 0xdcc1be84f2977b) (w 0x2f163228b4089e7 0x390a5f2c3df0a8d 0x2fc63e083710ba6 0x19d44fd89470d39)) (q (w 0x300e3358a94928f 0x972515c6671455 0xbdc354856d0752 0x25f43ea866b0926) (w 0x28a605c88713ee 0x602051c6b70db6 0x2c6442d81cf839e 0xd541b84c0f8b6a))) (q (q (w 0x82c107858886ab 0x309626e86a0983b 0x13442a0838d0d31 0x244637089109857) (w 0x27da24fc539093d 0x2c46704c2d80a6 0x2c02623c48f0182 0xb94222834907ce)) (q (w 0x6dc0f28173148e 0x7960c685ad1a52 0x3aac05583a70181 0x18403687e3011e) (w 0x208c08281ef03ca 0x21e442b88731102 0xd443b8461110e 0x133c733854f0cce)))) (q (q (q (w 0x1974339868510fe 0x325c50089e71002 0x199c2eb82431322 0x21e4051888b1046) (w 0x262a0f2c6e110ae 0x371c5da8ddb01ba 0x21fc0ca818d0f5a 0x138431b895d0bd2)) (q (w 0x42c33385d70486 0x21dc2d681e5097a 0x220441180350dc2 0x21e4051888b10e6) (w 0x796230888710ae 0x1140358d750895 0xb9c1c5842d0692 0x16b450e835907ce))) (q (q (w 0x22046828bc31612 0x133434e869903ea 0x221c439867510f2 0x161c3218d58874f) (w 0x21fc0c685a3154a 0x1b0c1258305064a 0x221c4398b09162e 0x1a8c43f454f8cea)) (q (w 0x92c35e8305064a 0xff2125c88710e6 0x1be42a0815915d6 0x1d043ca824b1856) (w 0x20045b7854f056a 0x1a640fa888110ee 0x21e426686750d3a 0x4c438e424b90e6))))) (q (q (q (q (w 0x30ac37c8a1d1602 0x19d434e869903ea 0x112a098c4cd09c2 0x133461c82e70272) (w 0xe9c0988503143a 0x1864440824b09c2 0x1a640fa887308c2 0x28c44586750d3a)) (q (w 0x222443c887d099a 0x4c643e885703ca 0x24046ac83691301 0x141c2d185ad0cea) (w 0x27dc3ea8a690852 0x28c445813110f6 0x21e442b887d1102 0x161a051c619110e))) (q (q (w 0x109c3218279180e 0x9c17641318c8e 0x191c21680fc83cb 0x62c0328cde8497) (w 0x112c3d682e705d6 0x37ba1d3c8731102 0x1cbc377818b00ca 0x95c14543fd90e6)) (q (w 0x28bc2a7c67d0566 0x374071812f07fa 0x150428183a70272 0x21cc44084cf09c2) (w 0x25f443c880107e2 0x221443e888710ae 0xc746f8412f8146 0x9641fe800105d6)))) (q (q (q (w 0x1af435c824b0572 0x1c443bf8da10bd6 0x15246088509099a 0x4bc4ed8b33133e) (w 0x1c4439888107e2 0x28c442897d10f2 0x4be443885710fa 0x2ad415a8e8b1875)) (q (w 0x133433a89fb0b9e 0x1aac4448b170d1a 0x22040978877006a 0x25f43ea887910e6) (w 0x221c43e80a3110a 0xbb40ae857a825f 0x6e40da8bdd0042 0x8cc0c2837f14e6))) (q (q (w 0x1a7434c81f516c2 0x133403888731102 0x57643b80351112 0xdfc17687730b01) (w 0x111c22284f7004e 0xc7631f86770cf2 0x305c060870500e9 0x16c42b08b870ae2)) (q (w 0x1a8c3f1887f064a 0xec41bf83b90476 0x1d6443885710e6 0x30663c80d91309) (w 0x8ec3f1888114e6 0x29921d3c85700e2 0xfdc3f185c30182 0xb9403a83a70c52)))))) (q (q (q (q (q (w 0x1a642e5888b0cde 0x22242668881063a 0x22144be8877006a 0x21fa03ac88710ae) (w 0x21cc0c1818d12ee 0x1ba430f80e88183 0x111c222802700ea 0x9d413d864704b2)) (q (w 0x220418e869902ba 0x1334443897d10e6 0x21dc06080351112 0xd4a03ac857110a) (w 0x1a643508a230272 0x133461c8ae10b9a 0x1a6431f84f682bb 0x1ddc723431d9c86))) (q (q (w 0x15ec39587330e86 0x18840dc81b50042 0x1d42a083e3063a 0x222426680c102ba) (w 0x25f44408877006a 0xd64438857110a 0x8cc3ae87270661 0x220463d80fb054e)) (q (w 0x376c13f407590e6 0x1d40c5818501f6 0x25c463c82eb0272 0x1524439888117ba) (w 0x3061f884cd0a82 0x5762a0888114e5 0x16e439086790e81 0x1524440807502b6)))) (q (q (q (w 0x111a03ac3f1099a 0x1d2437a842d01ba 0x1940d4807516de 0xbac11d8233068e) (w 0x574747837f0772 0x150403888810182 0x349203ac3f1099a 0xfc403a80c18b9e)) (q (w 0xd459d88890fd2 0x25f43ea812f1116 0x21f443c80a3110a 0x17f201ac857110e) (w 0x1dcc3e583ff061a 0x14142808ddd0f12 0x18ac311820f14c6 0x1d61f8843f1102))) (q (q (w 0x255c03586310239 0xc1c5d8850507fe 0x4761f88a628147 0x6146e0821904f5) (w 0x11a40c389450466 0x1dcc1ff84630f42 0x28c08e85011bba 0x21cc21f888100ea)) (q (w 0x25aa03ac3f110ae 0x1d240f9839905d2 0xd4c1198745027a 0x1a64350862b0cf2) (w 0x1d426885cd0a92 0x21cc44083f10182 0x17a4351407590ae 0x174366887f116e))))) (q (q (q (q (w 0x21cc27f89bd058e 0x47636d887b110e 0x4be1828df9116d 0x21fc09ec9bd00b9) (w 0x4bc23586431682 0xcdc03a8885023a 0x21ec445885710e6 0xd3c602407580a6)) (q (w 0x1dd45c081810216 0x208c1168ea91bf2 0x35c20d411d8b6a 0x35e21f887712b2) (w 0x302a097c5b10401 0x7120aec5b10ac2 0x26ec5a0810b060a 0x21cc330855d0396))) (q (q (w 0x6d20e2c2f710ae 0xfdc11d862b0e2e 0x11ac27f80f283e7 0x24d45a080f50c86) (w 0x1f8c56e8b9f060a 0x21fc0c681c503e6 0x35c442895902ba 0x19ac03a887705ee)) (q (w 0x215c4398887087e 0xd4029887b1116 0x51c43f407590fa 0x19d44808e67084e) (w 0x1bda06bc05310f6 0xdc40c6857702ee 0x221406b8d2b13ba 0x24ac3188d691736)))) (q (q (q (w 0xbdc33a85071856 0x21cc029887b114e 0x343a06bc8571102 0x21ec06b861902ba) (w 0x30469540d780a6 0x28a079c3f10be2 0x3cc71e89dd07be 0x24ac61580d710ee)) (q (w 0x141c5cd8d69114e 0x1d4029867510f6 0x215c43e88731102 0x221a03ac035087e) (w 0x47444540a3985a 0x21dc4be85a310fe 0x222403a88570b5a 0x35e01a88870146))) (q (q (w 0x141c32c84271591 0x158443d80d7028e 0xcb443f887705ee 0x16642d1897d0b5a) (w 0xd4051888900ea 0xd6443887d10ae 0x317a03ac5031289 0x14142a040a39812)) (q (w 0x74443d40d787c6 0x221c248848b10f2 0x1a244e840f3806a 0x51e28f887a823b) (w 0x24fa0aec4891571 0x1b9407982030192 0x7440a34177806a 0x3cc101817710f2)))))))) (q (q (q (q (q (q (w 0x51e01a88870dca 0xd444580f31745 0x5de44580350dba 0xd2093c37d024d) (w 0x222444389f70056 0x7ce0eb8034838b 0x7143478147025d 0x200426486348403)) (q (w 0x9bc32487910e96 0xe1c1af842f08da 0x13fc49f892b1d62 0x15e433a85371102) (w 0xd40e885f10be6 0x221c0f9887b10e6 0x5dc0e28147110a 0x9be0448626845b))) (q (q (w 0x4bc43b8b250fc6 0x21e4335868f10ae 0x2214443820303a2 0x9fe01a81c5028e) (w 0xba603c80f10231 0x116405882d31d45 0xba441480ef0872 0x2c9443b42e9806a)) (q (w 0xba43f18857025e 0x21e4335868f04fe 0x2214443820303a2 0x80e01a81c5028e) (w 0x19641ed80990b2d 0x115c22d810b0162 0x2b3408180f10602 0x19ac11685e90406)))) (q (q (q (w 0x7cc43d81d110f2 0x12442b08035110e 0x21ec01a81d110f2 0x12ca04cc88703e6) (w 0x74443c80990402 0xd444381f310f6 0x25f44434099828e 0x75c3ea410b828e)) (q (w 0x42c01a81f3887e 0x14342e784de8403 0x14c43d8da91b4a 0x2ad4100820390f2) (w 0x2c5c74582b3056a 0x21cc44080990216 0x51c44280350a6e 0x2660bb81c50cea))) (q (q (w 0xd429b88810405 0xacc33a8e8b0403 0x38ec55a8b17056a 0x5dc0a38a59110a) (w 0x38ec0f9888710e6 0x221c0a380350132 0x2cfc6234099838a 0x7ce01a80990642)) (q (w 0xd7c23282570571 0x7cc43b838b1492 0x21ec3ea81d10a16 0xc1401a85371102) (w 0x17cc33a85790132 0x51c44288730be2 0x5dc443892b09fe 0x3cc082811883e7))))) (q (q (q (q (w 0x3641a380610407 0x257c7218c790c3a 0x17c401a85371102 0x11844958147110a) (w 0x5dc02988790716 0x154a116c099060a 0x95e1ee861d174e 0x7cc192822d10ed)) (q (w 0x4cc22341f38132 0x10ac1d689c30a7a 0x22042e78945172e 0x22140bb85f10be6) (w 0x122c12b4133828e 0x390c4ca81e70c56 0x1f5428f81331c9e 0x17c42f98881087e))) (q (q (w 0xe2c01a8147110a 0x4ce04c830502ee 0xd7c0298e3310f5 0x22041c5813310f2) (w 0x26418280350a6e 0x22140bb85f10be6 0x109c41e4053828e 0x21ec3ea80b108d6)) (q (w 0x14c43b83250642 0xacc04c8305006a 0x5dc43981f30d7a 0x14e0a3888712fa) (w 0x51c44282011569 0xff442b40b182ee 0x173c01380dd0e8a 0x390c63c8bdd128e)))) (q (q (q (w 0x21dc55a8881098a 0x26421f87d5064a 0x2c5c15982b50162 0x21cc08586751d16) (w 0x14c0a3888502ee 0x42432880388267 0x208c07989790406 0x374c2e5867109fe)) (q (w 0x2bac1a3806105ca 0x257c7478561060a 0xd429b81d10266 0xc9443b8ab51102) (w 0xad4058843f0faa 0x19d47458b170566 0x2214443817710e6 0x2640858053028e))) (q (q (w 0x1a8c42b4035838a 0x21fc52c8099060a 0x221c0a38177006a 0xf4c72d403590e6) (w 0xa7c1db8d2a8073 0xe2450f89330d7e 0x280c225863f0856 0x14e267854101ca)) (q (w 0xe8420f83c9012d 0x22403980b30156 0x25e0c289f880c3 0x2665588e3117a9) (w 0x1ab2055c521156d 0x15845c940b193d6 0x2592059c66d0bfe 0x238a079c4e50a2e)))))) (q (q (q (q (w 0x13bc5ea410982ce 0xe3c50d410b89ce 0x19b434486ca8267 0x5de4b18b48828f) (w 0xa1c35d874b1695 0x12e02586fe838b 0xcba0f9c4eb05fd 0x24044c04201820e)) (q (w 0x29a446e42038a0e 0x30fc146422d91da 0x149c09342578a7e 0x2a46b58a6884ff) (w 0xba6462844a850f 0x7bc16185db1071 0x26e440342d185a2 0xfbc0ad42ff8cea))) (q (q (w 0x1d2c37987c10e3e 0xcb65528a0e863b 0x13f44958c2b1a55 0x281410d43318cea) (w 0xad410985f70326 0x1c05488d88327 0x86e14d8b6c8427 0x30a21a7c1c91aad)) (q (w 0x350435083538722 0x275431f80e7088a 0xe3e12884cd0b72 0x99c0b980d9194d) (w 0xe3c46c84931392 0xe6648e8251118e 0x288c22580291851 0x285c1cc43a1931e)))) (q (q (q (w 0x96c25b4399923a 0x96e2468821064a 0xe9e50184271ae5 0x117c13c821119a9) (w 0x14c48f43b784a2 0x11f423c866f09fe 0xf6e50184271216 0xf8e0c98e671329)) (q (w 0x240c1f18b3b123d 0x280c31f842b074e 0x287c0f688150532 0x242c1c383f9131e) (w 0xf8e10988e904a2 0xfbe33786d704fd 0xd44325865718f9 0x3afc27f86f51a16))) (q (w 0xfbc48f819300a6 0xedc07a83db0ef6 0xe9c17280291206 0x10b40b981ed0532) (w 0x263c50f844b0c86 0x177407284cf1406 0x23a424682511216 0x64e1f188150426)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,10847144930335655264275),(3,139102516093015),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,80273342496796),(21,16980386007),(25,8154397711225463095432),(26,52),(27,1335399),(28,126457260597391),(37,232759024621528839717965176836),(38,8191327261155854041236),(39,999917878961578119),(40,9076843046387410083975),(41,314468810091798112895068708893),(42,9408979023553701060770),(44,9076843046387410583703),(46,9408924972110023606472),(48,8855446071660090892423),(56,6980034645),(58,2576175538829759720132764454305838),(64,609133602681357481412095959123),(65,9408924972110828871878),(66,112162870763652),(67,21103786607840336615563641015282843652),(69,542270936400149693301561327748),(70,2576175538225112369901912153579564),(73,1099008065612054692),(74,120960574890132),(75,3837170492802037260324),(76,633901772974213054394032267350),(77,140202833797328),(80,140204713058535),(81,31435871762645741338091575),(82,418865005472260125),(83,972891882211819653),(84,16979255381),(85,9445881516150522314959),(86,114358941220999),(87,1153061708313116883),(88,5192923331761572853469155495108770),(89,140203907670190),(94,980482667327186425950868291625),(96,4612194969170645196841),(98,1787975784867209222),(100,1085491219751674061),(102,132506655056079),(103,4685981958111276752969),(104,73753367367587282646843597),(105,1466523),(106,14161494171),(107,508960090381541455),(116,3837138962656239214599),(118,32039854985043495440580624),(121,1148541614736212181),(125,32038784983802034472189980),(126,10256777048639016419346),(127,34155733495842074677125149),(132,77078356138419077612617814),(133,9335065932723589333078),(134,97926828689894800309157892),(135,65974724632596),(142,140202833830103),(144,1099010816069132484),(146,981899631221940264),(147,77380661402831324217852123),(151,9298240004068071776454),(152,609133602643964089856338354214),(153,68727664648261),(155,1143983581094977621),(158,1148550411634524360),(161,68726725247027),(162,1080922741421121609),(163,9445881510652762874046),(164,1148550411634589886),(165,1148557009375371469),(169,9445881502405955821775),(171,631416523462150734003139920014),(174,1153045214095081673),(175,140200551743650),(176,17614035657403322143307737144580259844),(177,17114833069),(178,9445872500154369015956),(179,1148557009375518910),(180,1153045214430691535),(183,10939777126),(184,16980189347),(187,391853303446970375),(189,1315075283132653572),(190,1315079681447600132),(192,11544076420),(195,563003834994483255),(201,5132043901695716651948050179612725),(202,4058752127207096115207),(203,262460819745340580137078677510),(204,10847144907794660253702),(205,2150158273491089243907087965470759),(206,5152341178370962201361577613508743),(207,11678310534),(208,15436464295),(223,2150173131189928839054456491794476),(225,9445881521099398504638),(226,37481238784529428497416236),(228,1080981018557595760),(229,120960574963913),(230,1806001728584532012),(231,628946386297930151885490397316),(232,123703179010133),(234,102266259734690),(235,15101255878),(237,25389656068923176257732614),(238,807170154911494033511581073480),(239,8855419053362740609158),(240,9445746394416664862917),(242,1459208065542299669),(244,7268634220319900180553),(247,12819202210),(249,8302007727800557142149),(252,10134519848),(253,633901773675207330398156898449),(254,1787976884513071108),(255,139649050722388),(256,1040450275608510599),(257,21104029996760115457125443911306281032),(258,633902378470275654318923940002),(265,1139542655241158743),(269,68725651234869),(270,631425288912419899384035377314),(271,10625653371771702968329),(272,12819161239),(274,9372026984761090752713),(275,1884323),(277,74357461319992925010387087),(278,138552828133500),(280,1135026966690889852),(282,119989724897865631441428550),(283,8818012098223959105577),(287,563000536124137532),(289,139104395600034),(290,1085481871150817416),(293,10256777061285279285303),(294,141304223629352),(299,5192928280498714366085094377594992),(301,72544072541028086879649924),(302,76171329727821077353693380),(304,77078319244881443110068263),(310,1085494518890553545),(311,1157547160092418183),(312,141304357847136),(319,77380661402831324217827543),(320,1085487370991116421),(321,118757189025815),(323,53332153114644),(324,391858251249393671),(326,1080983771162443888),(327,9445746394415523651730),(328,1153045214162247885),(329,9076897086833086128283),(330,9224358429639392583858),(340,1080973868913197153),(343,1035942826683719814),(348,36876001039406278252265522),(350,12818825270),(352,139100905914530),(356,9445881515600564813974),(357,9445881522747994783951),(359,950370033166598281),(360,77380624486820780615131298),(366,887298196832829572),(367,896305396087570564),(368,950348591616016516),(369,124804368744580),(372,110016382146546708460699668),(380,4685936917165052977193),(383,7379269655362483585077),(385,954875284611965060),(395,77380661402821424854696098),(398,18611402986108228020989556141471309852),(406,2576143351783574328584661903982636),(407,8523368657784918950023),(408,2576175536713696800435846708125749),(409,1035941177416278150),(410,1035945575865442438),(412,102266460979345),(413,1035896640617750581),(414,73752592523266991143714902),(421,999883789739106439),(422,2535600816101920712773796196843549),(423,8855405546411947769968),(424,3837386691972967055367),(425,4132561604457372418052),(426,1010191112428476779567883362380),(427,88254721147695765486141477),(428,436895898602676297),(431,172884213875445636268416144114595807051822),(436,4612190471619271630920),(437,9003096603038974320804),(440,1837526928123871308),(442,923326993851793540),(444,122059146608775),(445,932334193106534532),(447,508963938873499696),(448,986377388634980484),(449,132506252460233),(450,119860593524899),(453,4686036001855420047430),(455,309518863323345474196097916981),(457,131948576833616),(459,436895898602479656),(460,76171181577333508002996277),(464,20771459291821579207615637477575196692),(465,1153060606586691772),(466,633901773675279406685503455420),(470,563001636575420442),(471,73753182877629646590550212),(473,18777495591306578706265261281877762054),(478,1134975281522974741),(480,47832917008403),(481,38387453479846891496267846),(482,572019280922140745),(491,140204713033950),(509,1143983580289343509),(511,97926828689898649003040838),(517,110621398517234025747955790),(519,72846340893921841952358536),(526,414377900130246676),(528,38387896246746154290192452),(537,14757823148216879308818),(542,140202833797267),(550,9408947481311798935702),(555,990910679573102740),(558,5172623584951930333818784113606856),(559,34088551882774),(572,999917878962077846),(575,1013428127551529110),(587,119860593524776),(590,314474553079804658284187279415),(591,17614380554937998130765411898324754502),(592,999917328266281095),(594,33249297426088228964261943),(595,807168341448901064183173947460),(602,15503483004),(603,131951194325124),(604,270246217769000979),(611,46732868493333),(617,1315075283132653589),(624,572010485164662857),(625,65894242622850079749456006),(633,1135030266232471759),(635,309512818435992989517056933960),(637,633901470742785174534197248204),(638,572025875844210733),(648,1153061708514443439),(649,866596112242166784197556568142),(652,1153045214363582677),(666,1099010816069132477),(670,38388006936216147407044636),(671,9408920465212465315952),(673,563000534513254429),(677,572019281593229374),(679,571990141984759834),(687,3911169165218134999084),(689,1076479072627450006),(690,9445881522748867059900),(691,382838957366747165),(692,8523409190731657134287),(693,9445818456959042101453),(696,129757942939812),(699,468430991934283783),(702,572025878461538351),(703,1139543210366304418),(709,80273342496881),(712,1071984270166769830),(713,9408924967162288111778),(714,9408924972109419585698),(732,563017030140862524),(737,468412297619251205),(738,16912310364),(739,1157564208026239165),(740,73753329942598503499112465),(745,1639371844329504812),(746,4575283464424686731308),(750,1966243),(752,77380144830927622167199917),(755,1135039063399170220),(759,4169432591651031081001),(764,13503521126143398363182),(765,16980148387),(766,13503584176538181550126),(768,9002984002601855557765),(770,76473634987712128990503090),(771,7423673909982550660257605707481129),(772,71334962276493468129329341),(774,1148557008704086178),(775,1013431976714739920),(776,1148539960837677191),(777,1139543211977023664),(778,1144046262788145326),(779,1144045712428351662),(787,141302143565966),(791,20771337520602607069576071153784602628),(792,51682885427219),(809,9335178530960543686844),(817,139102583947304),(829,9408979025751449460898),(831,4169450606598088368145),(832,1010193228048634083570570797104),(837,8707908162163903733966),(838,69826370822199),(840,391858252457369607),(842,15101190279),(847,1148555359436914863),(849,4464607518426269147177),(850,3099179117818564100100),(851,4464607518428148318249),(852,1044956074326270148),(856,1153060608667254972),(858,9408812373322977894598),(870,1153061708313116862),(871,14295834787),(873,1135024768069320754),(874,1153060607929000143),(883,1148555360108077278),(884,2804229396311381688324),(885,213856219611140),(886,216055242866692),(887,218254266122244),(888,414377898519330836),(889,1751958533056086060),(890,222652312633348),(891,224851335888900),(893,2656412220204165152772),(895,28412966872730374338822148),(896,16107765865),(897,1139538264241766532),(899,544994385696464934),(900,3252501),(901,1148557008301686972),(902,1008875042450939989),(904,3252503),(905,1459209714809741316),(906,3350807),(909,3318043),(914,9298113886226611609650),(915,3318049),(916,3350817),(918,3219749),(919,3252517),(920,4169432591649823129647),(922,3350821),(924,633902377325937933076073472041),(925,1103503968993730758),(926,73752592545788292178264270),(927,17614339990118186069326298220098543622),(928,1769972931565568044),(930,1783483730447679532),(931,1769972933713313868),(932,1819512527466643500),(933,1842030525603495980),(934,33853833920188962826453008),(936,140203907670055),(937,17046528094),(938,8302030245798761529416),(939,414377898989232148),(941,37480611392548597035008028),(943,141304223744096),(944,3187007),(949,342312608973602825),(950,468430992672546863),(952,3219781),(953,3252549),(954,1148550411634221218),(955,3318085),(957,8043748802220925706402),(959,3252551),(960,3285319),(961,3318087),(962,9445746394416597680278),(963,262460819782225059435908317188),(964,1824016129241759820),(965,1783483732595425356),(966,14647120165776485146642),(967,26643054691),(968,27381252195),(969,277330608876325199904686833680),(971,3318097),(972,391843405895991315),(973,26374619235),(974,27112816739),(975,1035944470648791124),(976,3652860698394811244615),(977,1013429776953188487),(979,138552693162034),(980,3318111),(981,120960709206217),(982,32039928803546089866297350),(983,1153060609405583580),(984,831929559901807477600748306448),(985,238715522013962260),(986,3187055),(987,80273342496875),(989,572024230469156911),(990,139104395993301),(993,80273342496808),(996,900800198816596040),(999,954843394345042004),(1000,1134987379439861884),(1001,1143994578694602878),(1003,963850593599782998),(1004,80273342496822),(1005,1035908187637710950),(1007,1153045214564909261),(1011,2150088940083402217067699469697028),(1012,563012081533165641),(1016,4169432579004164341805),(1017,2535563671855190644012429787316228),(1020,1013430327178862800),(1021,1144053409075953751),(1022,74356870735914802328141919),(1026,1008886589873487968),(1033,3837314625584044212231),(1038,14295834771),(1040,127008023060627),(1042,5192923329041194570895913798467746),(1043,1013430876934627473),(1045,65289853454961072554352700),(1046,73752444958323253546483845),(1048,1085494518890438791),(1050,140203907317905),(1056,73753182904654543158083784),(1057,5111771407403501696469086343053508),(1058,68725181431861),(1059,9445872495206566863053),(1060,2535563673064706745946961630036000),(1061,131956831363177),(1063,1040449725517078678),(1064,139102583947384),(1065,9445872500154570481852),(1066,38085074302354262623354902),(1069,132506252288133),(1076,1139538264241840329),(1082,76472860084835697019748486),(1089,490925348289396781),(1094,262461424171356899302904479748),(1101,4685981960860726591535),(1106,262461424171356899304313880582),(1107,38388006936217796607664180),(1108,119860593524856),(1109,1837528577726980174),(1110,9445818464106941522125),(1111,562996688168853544),(1112,959380530956247174),(1113,117107988676648),(1114,80273342496888),(1116,32038784961280736659415046),(1122,1639371844329447468),(1131,9445872500154771120212),(1139,69827377619015),(1146,8154032899861215109193),(1152,572025877991931983),(1158,3910993502292410744876),(1160,9335137973273452036258),(1162,554657587949583221822182842406),(1164,68725584339004),(1171,463922444504809545),(1172,463924093772251215),(1173,69827377741886),(1174,51682885672982),(1175,563009333223923780),(1176,1139543210030760100),(1178,4464575975085928947734),(1179,463922444504735766),(1180,21103644512121195691409274626769993732),(1181,1153060609002791125),(1182,4612100383681993433110),(1184,1013431426489106472),(1185,9445881522748330311893),(1186,37783101318059662709833774),(1188,17114521813),(1189,116558367064148),(1190,77380661434341676591579256),(1191,110621398472192531379150926),(1192,1067469668241768532),(1193,9445872500154771898583),(1194,68010047270111171421732997),(1197,1148557009576755388),(1198,76473561187227784183447752),(1199,32040076422541273759072332),(1200,119303454752808),(1202,1148541614937571544),(1203,140202833838296),(1204,119303454752840),(1206,4464621033075656753200),(1207,119303454769224),(1209,141295700902008),(1210,9335151512112430915780),(1211,127008023060646),(1212,135255031472338),(1213,572017632124526614),(1215,9076870068535266394286),(1217,999917878962102407),(1219,1148549861476073592),(1220,69827377741871),(1221,387322213545590788),(1222,1153054010859290825),(1223,30240126828564),(1224,1153060609002799292),(1225,139104663568468),(1226,32039854985043497118449708),(1227,38386863152496490314113065),(1228,262474420308376188456381071364),(1229,8560262140434176327816),(1230,119305065381960),(1231,436895898267099168),(1232,443746485560885968408930794088100249837640),(1233,10134519928),(1234,9335052421375286984858),(1235,131949516218453),(1236,382843355278901268),(1237,1153045214161248337),(1238,1153061707440652496),(1239,563003286043729937),(1240,123710025072760),(1241,1013431426489106552),(1242,1040445326731427912),(1243,73753035303674857420669061),(1245,972894631594893460),(1246,17114734799),(1247,121504424476732),(1248,2150145892881106406623418683408388),(1249,69827377725500),(1250,9002984002601856082053),(1251,9335151498367663227085),(1252,32989040255012),(1253,5152286701149666042906178862850184),(1254,76775054650753708889129102),(1255,1044959372659425413),(1257,562979093835186205),(1258,563000534983155732),(1259,1153060609002799277),(1260,572010484829143110),(1261,508960090515644448),(1263,1013431426489106595),(1264,34088551882790),(1265,9445881522749001547998),(1266,32039670540121858879045636),(1267,9335151512112028041378),(1268,32039855012066195602448388),(1269,76473450484232698465853602),(1270,140202699489400),(1271,105007051849766),(1272,1139534415615606868),(1273,140752589545673),(1274,572010484829167686),(1277,69827377856604),(1278,508960090515800137),(1279,73753035303663852841246770),(1281,436895898602479645),(1283,140750240481341),(1284,9445818464106941382829),(1285,954831846989602900),(1286,21104030004186244424891751680094715948),(1287,33854018585804027250196524),(1288,4169401049959085973512),(1289,30240126844950),(1290,139104664338552),(1292,8855000172411732328501),(1294,33853944816848729333661740),(1295,32989040254996),(1296,4058752127206357917734),(1297,563009333223923732),(1298,68725651431484),(1299,563003285440069692),(1300,53332555767848),(1301,1139548159443697837),(1302,1139544862318461148),(1303,8032148673972105493696688813457449),(1304,1135023662652203101),(1305,436895898602283028),(1306,122407650351096630683967559),(1307,65977207988309),(1308,9003051563742487937157),(1309,9445881522749001547966),(1310,9371513496329654018101),(1311,53332555767862),(1312,138544169795637),(1313,9002984002601855197205),(1314,77380144830938617283477677),(1315,9445872506202152796324),(1317,609139043474784634827592032327),(1318,572025878662791221),(1319,436900845800628241),(1320,83016819294246),(1321,5387052824449413259317),(1322,572025878662783005),(1323,990910679572709509),(1325,4575283472122610548780),(1326,122058542530583),(1327,1139537157682937943),(1328,1144031959606616104),(1330,309519165997544756919897989124),(1331,574473998380395573308752715798),(1332,138546787311701),(1333,1148550411634614491),(1334,2150192940647671062001428990337028),(1335,132506252435657),(1336,563017031214342189),(1338,4169428079254102941764),(1339,508960090381090833),(1340,1013420425197838421),(1341,38388006895679902000422967),(1342,9335034403677772824780),(1343,1013430876867526857),(1344,140202833838288),(1345,4464621031974131597329),(1346,9002984003701568995476),(1347,572025877857476637),(1348,628947897750361596845895565510),(1349,562997787881807901),(1350,9445818464106941358256),(1351,495453140528291910),(1352,71939609662750368669941926),(1353,131954818097257),(1354,1099010816069132452),(1355,572024230469492830),(1356,563003284902903825),(1357,65799321355020657353699873165383090180),(1358,1040455223679312073),(1359,1143983032882659388),(1360,9076820523440800456902),(1361,1099008066617647141),(1363,8486484173537817460935),(1364,122106193731488467680346156),(1365,4058752127206894788649),(1366,38387564205356125449019433),(1367,9445746394417000456393),(1369,1153045214162190431),(1370,69827377872990),(1372,1153045214162247888),(1373,9445818456959042117839),(1374,9076838540034976899143),(1375,9003002018649834406021),(1376,972894630654484501),(1377,4169432575156343152648),(1378,4169432588350818648072),(1379,36574175502955780122157073),(1381,1035937873579024425),(1383,1153060609606951100),(1384,8855473099851636269140),(1385,9408884439714182652111),(1386,69823546729544850930417811),(1387,2535603285634659092710122863575112),(1388,572025879736934494),(1389,3691405352),(1391,262472306053440099686055247892),(1392,68725181653069),(1393,65287454743161263509250057),(1394,5192918373956085552022920585994445),(1395,4685981958111276490793),(1396,1085494518219325606),(1397,69827377635407),(1398,557138912105542943020330582088),(1399,463918595878494230),(1400,4058752127208035786790),(1401,558512880086581288),(1402,468430990793498671),(1403,562979093835259945),(1404,4685981958661636489264),(1405,123315045764145496264917068),(1406,9445818464105330745520),(1407,70126220906302428157116551),(1408,2576128488947132086508292533575724),(1409,4686017992406793510960),(1410,563003285574426692),(1411,8855391997672062066729),(1412,69825498669118),(1413,572024227046481959),(1414,138553499295951),(1415,77380661402831873436385442),(1416,900773258029867080),(1417,807167736395659413864101257225),(1418,8154397742013869072520),(1419,69827377872958),(1420,132504910110884),(1421,9445881521099733975103),(1422,15053052129185513554001),(1423,1080973869852729385),(1424,139102583947318),(1425,1008928926910283980),(1426,73753329942611697638645777),(1427,4685981958111478079561),(1428,15053020599040051159118),(1429,490942942623146004),(1430,4612240023311276949550),(1431,53332421550148),(1432,572010485097168925),(1434,9408979020803647135934),(1435,309519165997576282116484087837),(1436,851227062508625949),(1437,17114833111),(1438,1135030266232520913),(1439,123709756711113),(1440,3837386691973973729321),(1441,65289669037080275546341511),(1442,572013783632502857),(1443,122609976574072),(1444,391843407506776071),(1446,1139533859148005463),(1447,140754602655920),(1448,1040453574143320214),(1449,1010193228270044560848824574042),(1450,62129588469840),(1451,38387564205356127261220902),(1452,4685981960860727042128),(1453,1153061708849963198),(1454,563015929823682613),(1455,11602063208965522711374057574793126094359455285292),(1456,4649056922774018572332),(1457,72846377778403339872559238),(1458,8389484636),(1459,9335043411426850447508),(1460,68727530496053),(1461,972895730905170070),(1463,68725651234845),(1464,9408965508355497582782),(1465,7969961825925885624440),(1466,69827176046639),(1467,69825297096763),(1468,1148557009576886460),(1469,1044962120633180246),(1470,140203907317936),(1471,32038563600351852614623238),(1473,906210496653181138926179958830),(1474,3837386676580274069545),(1476,126457259958377),(1477,68725651152941),(1478,1044962121841565894),(1479,9408974517205159870566),(1480,3837386691975651647561),(1482,1135029716073300092),(1483,309517049787042102961060036652),(1484,1148550411231887561),(1485,572025878663061551),(1486,12396716470724299653136),(1488,8523702366),(1490,141295700902000),(1491,121504558719084),(1492,130857387614409),(1493,1148550411634532553),(1494,139104396042404),(1495,572024229395554336),(1496,3837359664329499680776),(1497,108312969494662),(1498,468396903785209861),(1499,1040449725718405270),(1500,563009333156831302),(1501,105011884277854),(1502,1044950026273980580),(1503,563003284903239712),(1504,972895723387936791),(1506,3837386676579804274729),(1507,69826370846779),(1508,623995532539951399431013286036),(1509,68727530299445),(1510,1837535725022232626),(1511,33853944816848729333661757),(1512,1143983582973763637),(1513,1459212464192790532),(1514,981902380337037398),(1515,9076798001594171441302),(1516,9408947493957323702462),(1517,138546518663221),(1519,4649056922774018555943),(1520,436899747497435216),(1521,1153054008510218385),(1522,436900846203641888),(1523,554003234286264358),(1524,7674777876554807648392),(1525,122609976647877),(1526,33853944816841031409844268),(1527,77380587633871627650302125),(1528,1010196855121281362285315063852),(1529,941309501624598536),(1530,4169401060405856100425),(1531,14942434715138039472204),(1532,14610393321811267543116),(1533,1004420928631717972),(1534,1004420927826411592),(1535,7423673909982550660257605573017646),(1536,129757943079075),(1537,1085497268072259748),(1542,20771662150582959212592493219796893702),(1543,9372031483413586878665),(1545,90713400713236),(1546,74357498236005667501826182),(1547,9076843046387410583686),(1548,8560262142083443769477),(1549,463901001746030614),(1550,468430990793383983),(1551,69823657410009289765077124),(1552,29140346839060),(1553,3837359659931050475552),(1554,563009332217085981),(1555,77077913376038260135559344),(1557,563017030140936269),(1559,633894821650777292974023311559),(1560,981899631557910648),(1561,1148538315999994054),(1562,42374132388109497791028127430919815206),(1563,1076486768202145926),(1564,563003285440143392),(1566,68725718556712),(1568,1153045214162182345),(1569,1076480171736342663),(1570,127556503502957),(1572,968356942006222888),(1573,1153060607593250989),(1574,25994192765705135744663556),(1575,4169450606599229276177),(1577,563000536660934676),(1578,508963389319012425),(1582,968391031363133587),(1583,3837386689776091471910),(1584,70126220505421030774784055),(1585,1099008067021627556),(1586,1013430876733251732),(1588,140204713058492),(1590,1319612970976264268),(1591,9003002018649968648388),(1593,563003285842878496),(1595,9445818456959444771017),(1596,52232909922324),(1597,33539064520742),(1599,463901001544704022),(1600,549493036112338997),(1601,9445881516150320775343),(1602,1153061707238989974),(1603,990910679573217428),(1604,1013428677710028948),(1605,2150187981331801415933833607741446),(1606,1013431976714756304),(1607,7379260626171318427701),(1608,9408884439714182586569),(1609,9445881521099398504670),(1610,1013431976714764369),(1611,1153060609606951132),(1612,9445881514501254799550),(1615,617050328453922884),(1616,900766659550552085),(1618,1099005867595432068),(1620,1153061708313141438),(1622,1153061708514320574),(1623,9445872513900345131181),(1624,4058752127208774099017),(1625,9335065929974743187604),(1627,9076770979996205965462),(1628,1153060607593390268),(1629,9002984002601856114836),(1631,9076798002144061571207),(1632,999917878962151559),(1633,25995041347460474903633926),(1635,11510719356631177900184534381050001778005132853254),(1636,65289853454939626171441202),(1638,1139528917520589001),(1639,9002997515050206584980),(1640,972895730905194631),(1641,70126220906298579530875015),(1643,1130525566757953671),(1644,69826371149886),(1645,123709488177287),(1646,562980193548083220),(1649,9445881516150522306761),(1650,572025879736934462),(1652,54432000286740),(1653,9445818464106874249392),(1655,1013430876934627529),(1656,1153061706366836926),(1657,7969930299079227113605),(1658,562996686356914205),(1659,9076798003793396162695),(1661,50583239294995),(1662,77380661380308926490812592),(1663,81917643251765),(1664,65289927291497307614773383),(1665,50583239565331),(1667,38085074460002242498510924),(1668,1108005919353659542),(1670,7342299594476929605673),(1672,127557510398084),(1673,72846340934460285912645768),(1675,1139543211977179324),(1676,140204713058524),(1677,1416251146015577968656245512340924377781076040),(1678,860244157368016937),(1679,423386197419933718),(1680,981901280825409620),(1681,1139534415615606904),(1682,4169450593403479105577),(1683,589329584920792348176835461254),(1684,4464575966839121977352),(1685,314468809833471633321831620652),(1686,131400163369054),(1687,1842018980395655174),(1688,1076480171736399992),(1689,1153054009516957872),(1692,77380144709328226694275110),(1693,563017029805056045),(1696,563000534513369133),(1697,131957436235919),(1698,391858251249369095),(1699,37480611392548597034950684),(1701,140750240579633),(1704,4686036006804967399511),(1705,47832447107091),(1707,118211795820692),(1708,563017029335531597),(1710,121502545199184),(1711,508960090515283985),(1712,1153061705090981983),(1713,9261373532570748764310),(1714,631423777755100336306609701014),(1715,1004372544080191591),(1716,572025879535558743),(1718,1035883995092918293),(1719,2576128480483544409433133333757958),(1722,1918587496001439842308),(1724,589329584920792349826102902918),(1725,963883583378350223),(1726,549493036716564530),(1730,3837359656632179826705),(1731,572025878662840349),(1732,1139548160853287132),(1734,140204712648866),(1735,9261364524271848161428),(1738,563003286044188752),(1740,9408852905719624155286),(1741,508963937866604583),(1743,1139534415213011140),(1744,307043285955930541509908742220),(1745,69823657410009289765052548),(1746,69826371084375),(1748,314468810017979606455237853228),(1749,4169401049959085973521),(1752,119311306784854),(1753,1139531116745236676),(1755,9445881522749001294014),(1756,9298059812248247607377),(1759,4169401049959085973511),(1760,4169459613798484222000),(1761,1008926177124515936),(1762,32039854985043494433767428),(1765,77380661434355422500454590),(1766,1153045214430683344),(1768,18135842874295424141901830),(1769,4686022496006420889679),(1770,4685981958661636603942),(1774,14610298741271156154444),(1776,68725181423645),(1777,1067476821644869837),(1778,12684927108),(1779,4169459609948582707241),(1781,120960574890117),(1784,18777495598732707600222072007502741510),(1785,563003285440184340),(1786,1382790499314140931340552006288776257144504326),(1787,572025878663061566),(1788,140203907670214),(1795,122106119944511073196294188),(1796,463904850171043881),(1797,4169459613796068098093),(1798,3837251556495415623687),(1804,9445881521099197178046),(1810,549493036447842323),(1813,1787996129121157170),(1814,954878033323925636),(1815,1013420427144495249),(1816,1153060607929049304),(1820,179771359150084),(1822,31435871762645741338026025),(1824,468400752277233669),(1825,68726725238869),(1831,69827377856572),(1833,4058752127208505663561),(1834,572010485164728400),(1835,4685981954812607651913),(1840,563003286044237904),(1841,9445881522747457839224),(1842,68723436593188),(1843,572024229798355023),(1844,65894242622850078675615876),(1846,549493036112338963),(1847,3837206520499544596488),(1849,7181320242),(1852,68726724976693),(1854,77379554481081215765618885),(1855,4169459613797343174701),(1856,508967238012370989),(1857,14647106647829904506884),(1860,1139532216055480360),(1861,4612235519711716900941),(1862,9408979022453518598306),(1863,468426593351049284),(1864,563017029469773901),(1866,103913848496181),(1867,3136266277794537988117),(1868,138546988802140),(1869,1153054008510218415),(1870,999912929481638033),(1872,4021858607171692167176),(1876,127007888842916),(1877,7637807827212045525128),(1879,1139532216055480440),(1880,69825297080375),(1884,38085074311364760614322205),(1886,382836208453361669),(1887,14905446626656480772125),(1888,32989308690452),(1889,77380661434351572666007672),(1891,4464621033075992297545),(1892,4169459613797142044720),(1893,119861063303365),(1895,17614035657403322253988199937570127876),(1897,51683154124822),(1898,69825095983126),(1899,3099179116718851145732),(1902,279253417023889449),(1903,571987392802971689),(1904,2150175606465544499997794957099037),(1906,314468809722701085341483606036),(1908,5192923329039423368142486027804713),(1915,5192928265382676990855906528378902),(1918,1153054010859258063),(1920,436891499951816733)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2506713 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4040e4882d096d 0xa321d3c48d020e 0xbdc6d9835d0792 0x72403b832708f2) (w 0x19a466683a71aae 0x23a4246819311b2 0x231c48d83990426 0x33d41a788d88327)) (q (w 0xac193891d102a 0x26fc677434f91ee 0x33fc22b4399892a 0xe6414684eb05e2) (w 0x19d440a82a3167e 0x269c46c8495123e 0x25921ccc213123a 0x2abc29f825709ca))) (q (q (w 0x269c46c839904e2 0x23dc24a834f11d2 0x29e40eb88e8869f 0xe9e59f88d90733) (w 0xe6647b834f0731 0x23dc1388aaf04ad 0x33bc25e8a1884af 0x247433a891d092a)) (q (w 0x722138c9f30dc6 0xbc41ae845700ee 0x9c4146840d09d6 0xe6446c8257123e) (w 0x23dc24a834f074e 0xd4463891b0326 0x72661c87b08327 0x1c212bcde11029)))) (q (q (q (w 0x64c44e42719096 0x95612a8e248327 0xa362d983251831 0x572178c2a31c9d) (w 0x17820aec6e50832 0x3784405434f8492 0x25521d3c8cf0733 0x125403d8d1316c6)) (q (w 0x2617a83730012 0xbd62ac84ab0ab5 0xede47781d111bd 0xf6e40581d11011) (w 0xf8e5ea81d11a41 0x2dea17ac2f50709 0x172c17843858b66 0x4cc2158a1c87df))) (q (q (w 0x1a740fa84470896 0x9aa1fcc6751446 0xff61508e4f03e2 0x229c4fd8c2b1419) (w 0x19d44e182a5053a 0x1334505429d89aa 0xb6016837a8837 0x238220fca5f11c5)) (q (w 0x24344954465969a 0x131642288908967 0x210a26fc05b02a9 0x14fe2b0832505f6) (w 0x51a2a9cde11019 0x2a440545178a2e 0xf542c8457b9012 0x16462808ed28b03))))) (q (q (q (q (w 0x16ce15184d50d41 0x173e07c830f08e1 0x9dc13a80471985 0x41c25b45db84a2) (w 0x4be190812e8bc3 0x307a190c60b1931 0xa8431745e18bc2 0x178230fc2650c3b)) (q (w 0x4145b545e19b46 0x37c073861c8c5f 0x1aae0288afe8c6b 0x103420087a309c5) (w 0xca4028836089c7 0xca60078e6880a3 0x77a356c23b0375 0x11e20efc019002a))) (q (q (w 0x1642b146b980b2 0x2a8435c40598656 0x1ae63428a7c8ac7 0x278a1f5c3eb06e1) (w 0x3982361c60b0a5a 0x5419446f98a02 0x13a427881de8653 0x1c5e4f8855a8e0b)) (q (w 0x2afc25d80cb05b9 0x10340ef40cb88aa 0x94430f8278881b 0xa84441869a8977) (w 0x1c7628a84968c3f 0x125a093c66f024d 0x1d0e28c80c91dfa 0xcd23aec9410e79)))) (q (q (q (w 0x2dd4314437986f2 0x1f566f087fe8f97 0x1eb23f1cb3b10dd 0xf444f1480198aa) (w 0x1ad6337852d0d6a 0x81422a85271d95 0x19bc21a86b51d12 0x1b5c003866910c2)) (q (w 0x21c2102c86d103e 0x22cc6ab46b58a62 0x1b2c158893c9047 0x22cc5e48459095e) (w 0x19ac65f85370546 0x19bc21a847b01ea 0x81401a886f09aa 0x20a61808a84895f))) (q (q (w 0xd3443288b30bc2 0x1354436881f006a 0x10d465f820510de 0x12bc36d886b0cde) (w 0x12be43886b50cd6 0x18fc06d8d451ba1 0xa8c6a0869d143e 0x1ad626a803504a2)) (q (w 0x12bc430820510de 0x378442b420590e2 0x20b60548a69095f 0x20b443084af0fc5) (w 0x21c4102885f0fc7 0x21b435a8af2840b 0x217c24388610fc6 0x81643882050fc6)))))) (q (q (q (q (q (w 0x1ffa3f1c42915ad 0x13543ff4205840a 0x20e62998e9c905b 0x218a102c20510b1) (w 0x20f643882050136 0x16dc658855d04b9 0x2174549832110ca 0x13ac4a0845108a6)) (q (w 0x18642ac8557091e 0x744579868f10be 0x1494438425d90da 0x972190c20510c6) (w 0x1b7419086cd0bd2 0x218c41e886110e2 0x14844a0425d840a 0x972190c5590ab6))) (q (q (w 0x125a12ec871058e 0x15341ce8153023a 0x744430825d0dba 0x21c4436820510c6) (w 0x4742458554823b 0x21b40e888610a3a 0x21c410288630dba 0x114e1028960823b)) (q (w 0x25044b34521823a 0x218c36e82c719e2 0x217c290825d040a 0x363a08ec871023a) (w 0x10fc229425d8c9a 0x81443186dd0e86 0x114e08e886b10e2 0x29ac67b82af1865)))) (q (q (q (w 0x26c55d8413092e 0x218428e866f0916 0x21b4229885f03a2 0x21c410288630dba) (w 0xc82157c11d10d6 0x338c4304321891e 0x1064190885f03a2 0x1b7408e886b055e)) (q (w 0x21b4438820510c6 0x217c2478742823b 0x21b4372886114f2 0xc1460c420582ba) (w 0x7e607a81f908e2 0x2443ff81590fc1 0x7e624981f902aa 0xac40fc882d0a89))) (q (q (w 0x100c42f8af31256 0x218435b8a610b32 0x21b41028863023a 0x3a441b484f683f3) (w 0x10a443784cd0cea 0x21840fc82af8152 0x8144318619066e 0x31220fcc3b1023a)) (q (w 0xc7c66084791832 0x166420181f9091a 0x1ffa190c52f03f3 0xd8c03e87e1135e) (w 0x21b442f8af30926 0xf3c1908861055e 0xcdc2cc81f909fe 0x47410288630c32))))) (q (q (q (q (w 0x18ba0fcc4030762 0x2184157c31f091a 0x18ba0fcc1f900e2 0x295418e4321863e) (w 0x39542a28b9b16ee 0xc764e189fb03ea 0x20b418e829d0a79 0xc844308a6115e6)) (q (w 0x219c0fc885f0926 0x81443186190d6e 0x28720fcc11d10da 0x24c218ec61910ce) (w 0xc861728173052e 0x191c22586f104ce 0x295450180e510de 0x218c267811d10ae))) (q (q (w 0x26521b1c7ff040a 0x29845cd8c2b16ee 0x7d435b886710c2 0x47433a86990d3a) (w 0xc760fa831c88a7 0x30ac27f89831045 0x217c2298485063a 0x218c34c869d06c6)) (q (w 0xc7608e8675040a 0x1e545ce81590ffd 0x15045bb82190e82 0x140c5848ab50a8a) (w 0x7d430c833710ce 0x81443186990d3a 0x1502229c11d0cea 0xc74290caeb0a12)))) (q (q (q (w 0x474102886308a6 0x8161028863105a 0x1a1429489830195 0x12146668b67092e) (w 0x3a243348861086a 0x217c40f886f15e6 0x21b40fc8363040a 0x2edc1a688648197)) (q (w 0x32c435810510ae 0x1ad443041f990da 0x21643ff84d503f2 0x22cc4a08c6483f3) (w 0x2192102c1f910c6 0x33bc25e834d025e 0x1a3c065886b006a 0x7e4431848f10da))) (q (q (w 0x4be10287ff10b2 0x46442b80d919b9 0x4bc03b81030ffe 0x21640fc8863091e) (w 0x143415a835e825f 0x2ad458b868d1d16 0x21820fcc6751b4a 0x21b40978af30f56)) (q (w 0x208c4304205887e 0x4bc21f886d15e6 0xc7e18f8d00863b 0x8147448cd10639) (w 0x2bcc430848510de 0x4be21f886d025e 0xc942cc848d0ac5 0x2ea411283d50ce2))))))) (q (q (q (q (q (q (w 0x1adc065886d1096 0x29442c4205823a 0x160c1588cd8814b 0xe443281550bd6) (w 0x11ec23c8671060a 0x186454984ff020a 0xd218ec86d023a 0xc744ed8541014a)) (q (w 0x10d4097885d07e2 0x2e22052c7ff090e 0x3a2c27b431d819a 0x1c443043d5899a) (w 0x2f3c4fd445390be 0x19d4266838b0b72 0x102a242c5090a06 0xf7c29c87470f8a))) (q (q (w 0x14f60388af289ef 0x153624982f70d51 0x2f922b1c531161d 0x149c22e46a98a0a) (w 0x191c30f445d86fa 0x34633580d08c3f 0x7ce24880f103e5 0x235235ac5f30f95)) (q (w 0x379a3cac913000e 0x28ec46c85e91a96 0x20cc30686d702ce 0x20cc6c647cb8cda) (w 0x27c465c81de8fc3 0x36dc3e584650a2e 0x183433687e102ce 0x1c41984610dae)))) (q (q (q (w 0x1f863fd87cb80e2 0x1d6c37f81e71c81 0x3b944cb8edf16fe 0x18c475880351ade) (w 0x1e543f085070b9e 0x1c3e588df0d1e 0x173e347853d00e2 0x14f23e5c6e113ad)) (q (w 0x141c3478891132e 0x1c01a8071052e 0x208e2bf88ba8fc3 0x1c23085cf1641) (w 0x1c400388331046 0xac417c48238fc2 0x5643f58be30a7a 0x1a3c3f0857b0a0e))) (q (q (w 0xbe605484610dc2 0x28c6908d391175 0x14444f084ff0a56 0x14f401a82c1031a) (w 0x5643f589bd106a 0x1a3c17c88df1012 0x28e05488330dc2 0x3d446f85251909)) (q (w 0xd4774853c85f3 0x2a441986e10d1e 0x1f864f989f08a7b 0x27aa416c4610af5) (w 0x16b4469853d12a2 0x101c65688bb0ff6 0x1a3c23289f113e6 0x1b8442f84610c32))))) (q (q (q (q (w 0x18da29ec0a91066 0xf742348243046e 0x15142a4827912a2 0x186434780a3031a) (w 0x94405488330dc2 0x28446f40a3806a 0x1184051841f1046 0x14d2050c4bd0152)) (q (w 0x22ec4a8857f0cce 0x186434785ad0f3e 0x28e054885f1066 0x177c20f85af0c75) (w 0xac40f78e090492 0x101c41986e10a7a 0x28c050846513e2 0x1184054885f006a))) (q (q (w 0x1b842308465131a 0x28e0f88b028143 0x26541af83f10181 0x4cc1f48348846f) (w 0xae4061846e86bf 0xd043778af50766 0x1ad45178e8b067e 0x16b40e385f30f76)) (q (w 0x1ac03283c50cea 0x13fc30788f2838f 0x2d543a9814507ba 0xece30c85ad11aa) (w 0x3ec3a5879104a9 0xfa426e85eb1a4a 0x28bc11b86ef1d16 0x393c4fd84bd0766)))) (q (q (q (w 0x16b435b81c7128a 0x1ac03283c50cea 0x1bd40618e2a838f 0xcfc06087490e8a) (w 0x11ac067898908da 0x71c1b7842f0a16 0x30e03580650cea 0x54a067c2a30069)) (q (w 0x11720a9c09b0dba 0x5cc4e941c78916 0x1ab211bc571006a 0x1ae4357436f8b52) (w 0x39401a43b382d2 0x1b8c620810a88bb 0x62c52887848a17 0x1b8c12588610562))) (q (q (w 0x10ac1b887150c8e 0x1eb4225844705ce 0x42c1d8850b117a 0x233c4728b21097a) (w 0x92e1ed88cf08ba 0x92a285c5611471 0x8cc706424b892a 0x23a40bd85a70a6b)) (q (w 0x265449887330322 0x23943d682e70f12 0x112c172802902e6 0x22f20c8c4470856) (w 0xa5c14c81910496 0x394378856703da 0x42c1ed83b1006a 0x42e4678b21097a)))))) (q (q (q (q (q (w 0x64620085230aad 0x42c0c884950131 0x199c1d940998dc6 0x2fa20c8c10b0dc6) (w 0x2c943f684090672 0x45c53e81d510c2 0x1abc2d386850d0e 0x264433385e511d2)) (q (w 0x26445e88370322 0x178c08586e30d62 0x26608586e30d62 0x26414b856707b5) (w 0x26659088cf006a 0xd444982510da5 0x239c1a3410b8132 0x18d40db419195d6))) (q (q (w 0x292c2b8424b931e 0x18a41a3864f0306 0x6e417281730b96 0xdbc54183f5164a) (w 0x186411d806d1586 0x35ba1b7c5a7066e 0x33fc22c43b38566 0xf6e2488437006a)) (q (w 0xb5e24882d702d1 0x1bdc0bd818b0a69 0x2cb43c483710e66 0x1a8406d86770b9a) (w 0xfd64058d410d3a 0xb5c25e84ed11da 0x239464481df0762 0x36430c810b0922)))) (q (q (q (w 0x287c1288265004a 0x1b8c0b242d79126 0x239425e83f482cb 0x157a1fac02504a2) (w 0x2ec2db854f0af2 0x21843f9856f1dbe 0x192434e85cb0b9a 0xfc33a84fd1c9e)) (q (w 0x10e436e87d711de 0x11640b484270cc2 0x23b4415830107ea 0xb5c0ef83b102ca) (w 0x5cc012866b1912 0x94450f80d904ca 0x224c085849111ca 0x2ee01a83370c32))) (q (q (w 0x2ec272866b07b5 0x77a05dc8930216 0x596371885302d2 0x49a16bc4010819) (w 0x156463b82d7153a 0x19bc5eb41278a3a 0xc94679825a87b7 0x25cc30686b084b7)) (q (w 0xfd635b884d1242 0x182c54882210da1 0x19c423b865f08f2 0x383437a4221864a) (w 0xe74454440d8f0e 0x37942ba45358956 0x115422b866101e2 0x155e0788a568a7b))))) (q (q (q (q (w 0x11fa2d3c2a313a9 0x13ac272801918ba 0x13c01645e58f56 0x10d417b89bb06ba) (w 0x77c16b877b0a36 0x13ac27284890bba 0x2ae2016c5e50f56 0x122401684190dca)) (q (w 0x139c277877a805b 0x347c5338470809f 0x7e66b481f88a37 0x22ec1868bc504e9) (w 0x1c5a2f2c18d0b46 0x235c4f9896905ae 0x236c29b80a08be7 0x23642d4885e8143))) (q (q (w 0x217a305c8db0142 0x236c30588bb0b5a 0x22ec05085f28c17 0x14dc467860b0b9e) (w 0x28637188db11a6 0x2c5a02cc0591511 0x149c36345f39a56 0x393a305c66f0d12)) (q (w 0x5d415081b503d6 0x193e0038b208c1f 0x39f2343c8a108c2 0x367c27686e312a6) (w 0x225444888930906 0x29a2276c6871142 0xac04c46878152 0x22843438895087e)))) (q (q (q (w 0xe8204cc2b509da 0x19d4266844b0266 0x288c59583a089db 0x1ab60ac8a988743) (w 0x10b413c83511315 0x5d475043518c8e 0x26c1ce89648d63 0x16d42b6409b8a3a)) (q (w 0x2c0235cc2f30bb2 0x1b1e223844b0722 0x174a369c655192d 0x2fdc4244395872a) (w 0x1d635a80748e2b 0xd4238bc15914ed 0x8644f043518c86 0x1d9c15d4753842a))) (q (q (w 0x1d4c314477b839a 0x202a3c2c5a90466 0x1eae06c879f99ba 0xe560e083951cf1) (w 0x17fc2958ceb17a9 0x1b6c41b81490eea 0x2bf23fdc9bd058e 0x2f5469c88bd17e6)) (q (w 0x1ce4555852b0bd2 0x2e44c580410092 0xa5c16a8a1f176a 0x63450989bd0db6) (w 0xd43fd88e30b46 0x1e7a411c86111d6 0x19c031898b0172 0x1fb411788ed1a52)))))))) (q (q (q (q (q (q (q (w 0x208c41a8b7d18d2 0x1fec471818d1426 0x224c01a886111d6 0x287c5da898a80cf) (w 0x19e03388e88f3f 0xec447183191559 0x3afc3828ea90f06 0x287c476803f02e6)) (q (w 0x3643d587d704d2 0x26ec0e589c51016 0x19ac19b825111ca 0xec630c8493103a) (w 0xd743bf83dd0179 0x142418280490632 0x2b9c34685891426 0x2f619b85eb031a))) (q (q (w 0xd941ce89b517a9 0x238c2d8854d06c2 0xec421b82cf017a 0x218441b88e51dbe) (w 0x124c40e82f7066e 0x15d4103803c817b 0xb1c368403d82fe 0x6345bf880e82ff)) (q (w 0x94450980970316 0x399469d8b5e840f 0x228423985eb0cea 0x3a641038893112e) (w 0x7fc1418435084e 0x10fc2f3857502e6 0x19ac330803d097a 0x224c05e88ee840f)))) (q (q (q (w 0x2d5a05ec00708ca 0x227c49188f9031a 0x21d405e88eb120a 0xcdc0978193040e) (w 0x10d40bf83050b32 0xb7c04a86590cbe 0xf441e783231162 0x16d42d8837306ba)) (q (w 0x2074167849306ca 0x2f601a86cf05ee 0x16c249844f0231 0xd942d88435066a) (w 0xb3c24982f706ba 0x81e40e80bd0d9e 0x99c45086410d35 0xa8c4504283943e))) (q (q (w 0x2bd476743359006 0x2e1414c83b19aa6 0x23b44838819031a 0xec45c243d182f2) (w 0xa6c151880f031a 0x5e473983d10f56 0xcd40978251131e 0xa0c21a80d9084e)) (q (w 0xebc2e585e301b2 0xca401a8207012a 0x16642d88305017a 0xbdc335836506ba) (w 0xb3c21b86610926 0x169a05ec81d0d9e 0xf1c007420789aa 0x2f42718b3c8507))))) (q (q (q (q (w 0xec640e84370d9e 0x99c45286450bdd 0x203447982a30f66 0xf4643188f111ee) (w 0x5e432285ef1119 0x113e135826702ea 0x2512239c2330e61 0xca22d3c69717c2)) (q (w 0x26543ee8387080a 0x169c31586f90476 0xa84405892908e6 0x109c22782a30536) (w 0x203c3ff881507ba 0xf741e88393040e 0x1fdc08186108bdf 0x39540ac84ff124a))) (q (q (w 0x3b82308c5490a82 0x11cc14c86110986 0x23ec3d98929089e 0x247443789071032) (w 0xfc2f7891311da 0x3642cc85b50b62 0x37ac04a854d05c2 0xf7421a84270762)) (q (w 0x10dc36780bd09c6 0x21a414143b1903a 0xa0e33083611a22 0x1c141cf853d0ca5) (w 0x10dc32f866b0652 0x1b5c2f581fe8987 0x23a43f6823b0c52 0x10fc003841f10c2)))) (q (q (q (w 0x2be40bf892289c7 0x246c48287f50476 0x10d432c84e310da 0x197c330866b0aea) (w 0x1fd411d8af882ff 0x138e436891b120a 0x23a43f685eb158d 0x138c003841f10c2)) (q (w 0x15d40bf89e303fe 0x198432c866b087e 0x19fc3f6417f886a 0x7fe003886111d2) (w 0x21b448d867f0fe9 0xf240bf85cb03fe 0x16c426183cb080a 0xec414185990b6a))) (q (q (w 0xb3c21a849305ee 0x10dc36780bd07ba 0x23ba05ec035103a 0xa5c3148b790bd6) (w 0x1fb42e5844f0476 0x107c0ff886111d2 0xe4c2128b0d000e 0x23b20bfc3dd073a)) (q (w 0x7fe470880b040e 0x8ec23985a70c55 0x20543ee80d707ee 0x81c14d880f0ffe) (w 0x1c5c40c428393aa 0xa0e141891d0fee 0x7fc14183d111f5 0x5fc1ae83230e0a)))))) (q (q (q (q (q (w 0x77a01fc03f097a 0x2cfc27587a31686 0x12dc03b81cb05ee 0x124c05e89c5103a) (w 0x10145a1417f8cd6 0xd7402b803283ff 0x12c4081834a8067 0x1c140198b3d0956)) (q (w 0x364249803f03fe 0x16c4669403380ee 0x1c142558b3c807f 0xc9c18f847906ba) (w 0x40e03b8493020e 0xce081884b0065 0x40e25584b1029d 0xfc4dd80330069))) (q (q (w 0x207425b817f00ee 0x72c3358493138a 0x77a019c2f7017a 0xf1c02d80570206) (w 0x124c4e2881d096e 0x2f40e5839d0cd6 0x12c44d1834a80b7 0xe7421281df0a6a)) (q (w 0x6840ec81568207 0x138c49189a300be 0xdf420283c9079a 0x16c1b085990206) (w 0xcc03b803f07ba 0x271440e84b702fe 0x2f40e5866b0926 0x364103405b85ee)))) (q (q (q (w 0x205c382892100bf 0x16c1ae832311f2 0x12dc03b817f0066 0x271417b8035103a) (w 0x72c24989bb0cd6 0x1dc16f4033817a 0xde202dc36506b6 0xd8425584b1064e)) (q (w 0xe7403b8015007e 0x16d402d84030396 0x1b3c40e866b138a 0xbdc24980bd0066) (w 0xb8c38184f8807f 0xe7420c803f0702 0x271401985b500b6 0x207424980bd0396))) (q (q (w 0xce17b866b0d9e 0xfe21c84370651 0x197434486b91b85 0x1de32b8bd880b7) (w 0x248205ec4d5102d 0x2a3c235410394aa 0x55e28285ed0626 0x2bca0d0c50712f5)) (q (w 0x1b943a141cb8d0e 0xa72141c49103ff 0x474141886314aa 0xa0e0e587ff10ce) (w 0x2e2418e80d1092d 0xe43138c2e853b 0x147c08281d70ce2 0x120c21a802d12f2))))) (q (q (q (q (w 0x1b94559828285ef 0xa0e17b8861080e 0x270c727849d10b1 0x474141886b019e) (w 0x21840e588670ffe 0xfc64340cf85ee 0x1ffa141c4570736 0x72c42c803519ba)) (q (w 0xa0c06c82f710c2 0xeba141c0cf1282 0x19843ff803507de 0xddc33582fd0eba) (w 0x21840e580cf1282 0xbde08e828305ee 0xbdc0ef82830ff1 0x33e24881ff019e))) (q (q (w 0x4720ffc0450ded 0x72c42b87ff14aa 0x21820e5c0cf10c6 0xa0e43881cb1292) (w 0x2a4a17bc66b1975 0x19ac631429d853a 0x2c2218ec1730b96 0x28743798bf70afa)) (q (w 0x174c27087b90f7e 0x374c4ca431f8d2e 0xa0c52a87fe8647 0xa0e42b80cf10c6) (w 0x218218fc1f5063d 0x1aca14ec1cb053a 0x13a4342893b0b8e 0x2e2414e85d70ac2)))) (q (q (q (w 0x21bc33485991526 0x7bc0a6429d8506 0x1b4c083847d00ae 0x76445980ef025a) (w 0x207c3e589e708b2 0x93449d8669086a 0x218c052886b090e 0x21bc0e58861019e)) (q (w 0xc1464f40578506 0xb94082862f0232 0x14bc66088b1150a 0x121c14e80571d12) (w 0x72c430881f10ba 0x4bc141886f0cd2 0xe5c01a405790da 0x2a5c31f802b10c6))) (q (q (w 0x21bc430805710be 0x15c42f8ad90d0e 0x2aec209871c814b 0x1b942458dcd0aaa) (w 0x15e45c48453019f 0x217c052886b06c6 0x2162052c86d00ae 0x219c3ff803500a6)) (q (w 0xc7a096c05710be 0x13344fd8c2b04fa 0x4be33a892b0b72 0x294096c12d10c5) (w 0x1f5442f40a5823a 0x744436414d80ae 0x18aa0e5c05710be 0x33c43041d99a96))))))) (q (q (q (q (q (q (w 0x21b402b885f03a2 0x3652096c11d025a 0x22bc42b428387e2 0xa0c4318979084e) (w 0x21ac38084530ce2 0x15c42f885d025a 0x150214ec0a510ca 0xac43183f11452)) (q (w 0x4b4435870108a6 0x21bc02b885f10ba 0x674250412d853a 0xc9411283d9182e) (w 0x158433186711752 0x15c42f83630b62 0x2ea20cec11d0d6e 0x674437811d1a5a))) (q (q (w 0x27ec30d86be853b 0x114c0e88863099a 0x21bc33a829d10c2 0xd8c08e886b033a) (w 0x67602b885f10da 0x2960528865025a 0x9b416b86ab182d 0x16c42b08a9d0912)) (q (w 0x305a096c3250ce2 0x1092008c6710022 0xf2c140802f177a 0xbec60c8361024a) (w 0x14462186aa824b 0x158400881250f86 0xc945d486710b62 0x16c45c64011825a)))) (q (q (q (w 0x12340084051864a 0x29440aa401180a2 0x31ec4ca83590c8e 0x824161822310b2) (w 0x19d42dc81f510ce 0x217c08e84cd13f6 0x163c4bf818300ae 0x4e43ff40518ac2)) (q (w 0x34ac61c82e70896 0x216402885e9162e 0x14244fd85b903ea 0x133408e86750a06) (w 0x29427f886710de 0x217c008885d0ce2 0xe1c420405180ae 0xfc47638da10b96))) (q (q (w 0x140c284886b0e02 0x2174052811d145a 0x199c347805710da 0x4b61f88ec6824b) (w 0x4402885e90249 0x117422541258ac2 0x15b417287ff099e 0x217c02885610cce)) (q (w 0x9d442c422380ae 0x1814096824f0d7a 0x178c2eb849710d6 0x60c08e82230b96) (w 0x4942c6858f0656 0x158405280510cce 0x21b4008885d0ce2 0x534015886e80a3))))) (q (q (q (q (w 0x218a028c05110c6 0x14401a41258056 0x1e6c6be874680a3 0x9dc02381990e6e) (w 0x1eec1df8adb04ea 0x219c3f48675162e 0x16bc4358579014a 0x217c008885d00a2)) (q (w 0x53642c811d00ae 0x14246cd873f0f59 0x4944f085db07e2 0x215c22f89e1008e) (w 0x294433814d10de 0x16bc435857908c2 0x4442e80510b32 0x216408e805710be))) (q (q (w 0x32042138978829b 0x21bc27e87450f1e 0xd442c88670056 0xad405286710d76) (w 0x47442c814d0566 0x10b473641998af2 0xb9c3be84a68447 0x25140f58da10e82)) (q (w 0x140c284812d1b82 0xacc0cc886307e2 0x21640a686bd056a 0x16642d7886b023a) (w 0x21b4008885d00a2 0x15c42f88670af2 0x1ba008c461014a 0xd0c00f809d0622)))) (q (q (q (w 0x267c37e844b158a 0x36843a084cb05ce 0x4b46e0894503d6 0xfc4281850910da) (w 0x167402b885f10ce 0x1d02028c8650bd6 0x1e94314862303d6 0x219c4af850f07d2)) (q (w 0x1be2f5859d08c2 0x29427f83dd1919 0x6540628856813b 0x1d043a28763056e) (w 0x274314862303d6 0x1bc63c84a30d82 0x218c2f5859d10ce 0x4443280a500a2))) (q (q (w 0x31a028c05710be 0x9cc01a8123018a 0x65c3778719046e 0x172c0e687450baa) (w 0x188c0f580430d82 0xbac322863d0c86 0xdfc2c4834705ca 0xee47478b9107c2)) (q (w 0x16dc028836706da 0x29402b885f10ce 0x17ac2ce8619066e 0x2162021c01110ca) (w 0x21942f580518d1a 0x1ad46cd8be680df 0x17ac2ce83f1018f 0x17ac063412390ca)))))) (q (q (q (q (q (w 0x21942ce809d018f 0x1bc021812310c6 0xad442c40438022 0x21bc33389e680df) (w 0x21ac40f806f162e 0x21942fb82090086 0xf9c1a1409d8022 0x3943ab412385ce)) (q (w 0x1ffc14b8035029b 0x217c12689911452 0x65e021886b00ae 0x11dc2a88ae5154d) (w 0x1ebc342848b0cbe 0x65c43186df1b12 0xcdc05284ff0bae 0x65e008804310d6))) (q (q (w 0x33e02180cf10d5 0x7c37a8e071ae9 0x267c1a4842d0272 0x287417383e71ab2) (w 0x27ec18881f50f5a 0x142426685b9090a 0x66633a85a10a06 0x21bc0cc80cf10c5)) (q (w 0x10c436809d032e 0x29402b885f10ce 0x217a021c01110ca 0x1ffa04ec057187a) (w 0x1d8c15b8857069a 0x9f403788670e82 0x19d434e81f519ca 0x32c435406f93f6)))) (q (q (q (w 0x217404e806f0197 0x1be00888650086 0x1d0431e877d03b9 0x2f9a04ecbc70d82) (w 0x492067cb750416 0x1d043a7823d07ee 0xed4067809d04fa 0x219c581862303ce)) (q (w 0x4962f5886f08c2 0x17543be88ab1341 0x218a0cbc7410e96 0xf741fb81dd94fe) (w 0x1d3c5818623047a 0x21740288741032e 0x118402b885f0bd6 0x1442ea419790ce))) (q (q (w 0x65c1b383b50c46 0x39fc1bf40518bd6 0x7942234197876a 0x346c3b98643088a) (w 0x7962f5853917f2 0x7ac4b683dd03ba 0x217423088670ba2 0x15c42f85eb032e)) (q (w 0x218c1f681e483bb 0x77431183dd14fe 0x21742308867032e 0x65e2f5805710be) (w 0x79425180990d81 0xed4581838d14b6 0x65c02880c7019e 0x217c23088670bd6))))) (q (q (q (q (w 0x219405280cb00ae 0x1bc021885d0022 0x46021885d040a 0x10e2b68bb30add) (w 0x4608e801110d9 0x74443185070239 0x217c0088861014a 0x1a1a008c86d00ae)) (q (w 0x12bc3ff40519516 0x2182037c05710be 0x15c42f81d10056 0x266436806f10de) (w 0x5ec21582e718d9 0x11c22f40a58052 0x1adc08e404793c2 0x1140738e38818f))) (q (q (w 0x112c56284a7085a 0xfc417383590246 0x32e06287ac808b 0x280c22584e10149) (w 0x394378875703da 0x4425e88670ffe 0x217c42e809910c6 0x215c063887100ae)) (q (w 0x18fc6b380808133 0xd8c43583970bd6 0x81402b885f023a 0x162040c099091a) (w 0x15842d88ba9064a 0x26402b885f06c6 0x215a02cc11d0d6e 0x123402c88650102)))) (q (q (q (w 0x1b1c09240598132 0x159c029829f0a12 0x216401a87ff01ca 0x1a3c02c867110ca) (w 0xcdc00884bd10ce 0x21b408e836310d6 0x2184102805710be 0x190c1ea40598132)) (q (w 0x2b647338d1b0a06 0x17345d488650bd6 0x13cc33a89fb044a 0x2184102805910de) (w 0xcdc00884bd10ce 0x2641b1886b0a6e 0x15c42f811d0d6e 0x141c0ce827080b3))) (q (q (w 0xd8c08e886d00b2 0x15e04c805710be 0x218a02cc7e30d0d 0x1f0a040c0570396) (w 0x100423f8101014e 0x13bc273804f092e 0x336c2448011103e 0x204430805710c6)) (q (w 0x1bc43740118132 0x16b470640118022 0x10fc054810a809f 0xb5a02bc0a911d6) (w 0x1b8c4c6855b1c62 0x15c37187e1092a 0x1b8c36a406f8056 0xedc35e89268103))))))))) (q (q (q (q (q (q (q (q (w 0x1a8c5a087390c86 0x168429180110bca 0x42c45d80a1061a 0x1bc371802b00ae) (w 0xac42840998102 0x2bb2040c0810132 0x22f421a848312a6 0x26646486e3000e)) (q (w 0x22ec054802b1179 0x266040806f0132 0x264052c5ad0021 0x246c2d5886c814f) (w 0x28b204cc0a70132 0x2642cc8a151a46 0x26604080a70056 0x1822053c0a911b5))) (q (q (w 0x197432f86851d96 0x29c2eb8d171b12 0x20447580a913e2 0xecc1db40a78056) (w 0x3e44a88dcb16fe 0x17a410c82b101ee 0x443518b85126a 0x28446a88bb061a)) (q (w 0x15c085882d13e2 0x1bc371868f0056 0x29c30c80990102 0x124446d40a78f7a) (w 0x2854357868502ca 0x31e01580570dc6 0x1244357868502c9 0x237a080c6e30cd2)))) (q (q (q (w 0x445558ad10e16 0x22ec05085cf061a 0x1bc0638101119e 0x15c4f880a70132) (w 0xbe204cc0810056 0x441328c7f010e 0x1b8c50f80db01c2 0x1774160829704a2)) (q (w 0x28446a80a711b2 0x15c46780990af6 0x3bc04540a18056 0x77c01f83391966) (w 0x155c4238423010a 0xb0405084910ab6 0x15c4f880990556 0x20405385dd0056))) (q (q (w 0x15e01a806f0dc6 0x1be15a8b0b13c1 0x108a040ca7b0d0d 0xdba042c37d06ee) (w 0x8d2045c5c90c96 0xf0a04cc78b0f26 0x28657585f50a1a 0x7fa053ca430d39)) (q (w 0x31e1a48343003e 0x582080c4cd1445 0x272407081350a9e 0x270c27e806f143e) (w 0x47615182510cea 0x49615a84fd1551 0x22420b2c41b1461 0x2a4477417b947e))))) (q (q (q (q (w 0xdf427a419791be 0x15c449419d86e6 0x1c1429987388397 0x36c467879f0092) (w 0x287c2b3818d04f2 0x186436b889304a2 0x202c14b80670b52 0x77641b860d083e)) (q (w 0x13fc2a3813b0a81 0xfc431185e90d9a 0x202c06c8095117a 0xa5c50f8892812b) (w 0x250c2e580948277 0x77409d80e5119e 0x20dc156815f1016 0x16a40e588e10dae))) (q (q (w 0xfc40ec409580ce 0x20dc6c68033117a 0x72c47080670dae 0x2543348b790b96) (w 0x161209dc0670b52 0x17a4449841f0f0e 0x2c8c27a86cd028e 0x36345bc895b0752)) (q (w 0x10b40bc82990cce 0x1ecc37887570c86 0x239440584cf1466 0x25447086d7106e) (w 0x16a40e5813b119e 0x394405409580ce 0x25609d88cf012a 0x357209dc5211601)))) (q (q (q (w 0x2c4445d414789fe 0x7666c3881682bf 0x1a1a0eec0250365 0xcc40341e5960a) (w 0x1a8406b8b3683d7 0x16a403841ff89aa 0x82601988be840b 0x1374683423591a2)) (q (w 0x190c34e846b0992 0x1a8c2c385ed0c7a 0x232a11bc18d061a 0x169471e423d8066) (w 0x2452127c507049b 0x29c50f426d8066 0x9c6019888e814f 0x16b40c382370f21))) (q (q (w 0x119c6f842378546 0x1dbc50983e117a6 0x3b3c375861d0f0a 0x10c41288b4902f2) (w 0xd12140c29b085e 0x1ac013835f146a 0x263c04b8ed70e92 0x10bc0ed829b0502)) (q (w 0x2d242d6863f0862 0x1e220edc25115ee 0xc1c1f486490cee 0x6341a283490f22) (w 0xa060358bb5004e 0x1a4c3c483e90c0d 0xee45e686750cee 0x7f4318846f15de)))))) (q (q (q (q (q (w 0x1d2c3e682810dde 0x272473287450e92 0x2d242d6898f012e 0x2ffa140c25115ee) (w 0x68c3248675165a 0x1d2c6a9878f0f9a 0x5e41288ecf0e8a 0x173424d87a0853b)) (q (w 0x61c50f869d0dfe 0x2d2414d86791cf2 0xcfc0dc418784a2 0xa743c281850466) (w 0x2bdc2d6830d030e 0x61e0bc81db04a2 0x393c73c82631dc9 0x37e454a88fd0b96))) (q (q (w 0x23cc182830d11e2 0x1ce447842ad82e6 0xecc47e81490db6 0x4340d289e10562) (w 0x13fc07b86eb0ede 0x19ac156846b08de 0x16b446888f302f2 0x18e215bc2511692)) (q (w 0x17fc02e8775078e 0xb0e2d786db1bf2 0x23cc04b8b7f1019 0xbe61288b490b5a) (w 0x27841d982c311f9 0x2d0408688f1034a 0x19ac37582ad0ede 0x5e415b86430862)))) (q (q (q (w 0x1c44688b4905f2 0x94441d88f308c2 0x370a156c5ad066e 0x182c06685af151a) (w 0x20ec3ba86db0bfe 0x2ce16280b2856f 0x16bc1618c9100b5 0x197432682b71076)) (q (w 0x17fc33680b30d92 0x14a46e1405b8db6 0x122c0a942c58a5e 0xbe62ef8cae82a7) (w 0x1a9218fc5cd16b1 0xca60238327804a 0x1eb21a5c64f1125 0x25d21a6c5db008e))) (q (q (w 0x18b460143598cce 0x2ba42c781e11c5a 0x89c24586e50ce2 0x5b45d982e3096e) (w 0x16bc113435d85ba 0xb7425b835d06c3 0x18b46bc822686bb 0xb740b682e31802)) (q (w 0x12dc1b084b70832 0xd8425b436385ba 0x16044ef436585ba 0x12442ad855903c2) (w 0xb740b68365044e 0x7861b184b70dca 0x7843e781d11099 0x78616e835d0fae))))) (q (q (q (q (w 0xb7436780a50f91 0xe12052c2dd109a 0x16b441f882f03ca 0x1f3c45a80110b46) (w 0x201416e82e5014a 0x89a052c4b703c2 0xd8e16e835d896a 0xd8c01a8a53144d)) (q (w 0x78440282e50f9e 0xae405f80c686c7 0x130427b825f06e2 0x172c4fd8e4f09a2) (w 0x5bc60186750842 0x12dc01b8227006a 0x2ecc17287b70b16 0x20141b186cf0f92))) (q (q (w 0x2fe05282dd03c2 0xd0c5cd877f1625 0x13dc4ca878b0692 0x27ec73c84d10982) (w 0x19d41fe84210b96 0xd40b78c030022 0x12dc05f8037044e 0x2ecc17287b70b16)) (q (w 0xd8c36787c9014a 0xd740f0880505ba 0x1f442fd80a585ba 0x175c6098574817f) (w 0x36405282e3096e 0x29424387d9150a 0x22a20f0c7d10cd2 0xdec0f087d7000e)))) (q (q (q (w 0x1f4405f83750702 0x1ff45dd41e1806a 0xbe432a86731222 0x78453e84b70dc2) (w 0xdec1ba87d10702 0x31a43e981d3017e 0x175c2ba8de50302 0x29417184b70cce)) (q (w 0x41422640bf8fa2 0x1a1c3ca41e18cde 0xb5e20c82d684bf 0xb1216ec52f1981) (w 0x5c42bf42c58a3e 0xbe624a8b9882e3 0x71213fc66f04fd 0xdcc06841c58b82))) (q (q (w 0xd8e33686c281a3 0x49a110c52d0441 0x122c04d41278912 0xd9674886868137) (w 0x19ea1b9c66712b9 0x19bc0e343778d06 0xde62ee85e0838f 0x96a1bec66f0ac5)) (q (w 0x16ec5f6425b891a 0xe4e2cf8472870b 0x28721b4c3690d0d 0x83c06743978b76) (w 0xe6e2d8853e819f 0x282058c6e10161 0x5e476740a18626 0x2362d0808c8627))))))) (q (q (q (q (q (q (w 0x2c920fcc07103f1 0x186404543a98c32 0x4bc76f81988117 0x75c0f08dc30fa6) (w 0xb7c05f858b0f6e 0xdec1c0837505c2 0x2fc67a801a825f 0x66601a87d90f9e)) (q (w 0x78615086b11c9d 0x6a1d7c53107b5 0x3d41d787d314aa 0x63405f82df1426) (w 0xebc0eb8804875f 0x1f6c3ec819905be 0xd425b80110b5e 0x1f6409780348333))) (q (q (w 0x1f3c1d78034825f 0x75c6e187d9025e 0xdec1c0837505be 0xb8c3388c16825f) (w 0xe121d7c19905be 0x8641d8c69903ea 0x30ac75884cd0b72 0x13fc1628ab51256)) (q (w 0x30ac1d843b58cea 0x5746e184cd0b72 0x2ad44958eb10432 0xe041ba84b70b16) (w 0xec605f867506f6 0x15b46ac864b0261 0x1a640fa85cb072e 0x13342dc8e670a06)))) (q (q (q (w 0xb5c1ad43c38cea 0xf0c1d8435b8912 0xb8c3ec818d076a 0xebc3ed80bf0b16) (w 0xb7c0cc835b1b86 0xdd41bd8381014a 0xd21adc0330f9e 0x120407a87d91836)) (q (w 0xd6c3e9866f0a62 0xebc3ed812f0f92 0x4be00882e105be 0x1f6c4bb86711829) (w 0x442d685a30f92 0x66416f82e3025e 0x1db4360412f916a 0x168c00841998bee))) (q (q (w 0x4bc3eb835b80e2 0x20c3ed80330f9e 0x20e25b82e305be 0x354c3a98505198d) (w 0x9347048af70c7a 0xc345a0818d0d46 0xb7e12885a10aee 0x19ac09783611949)) (q (w 0x1f5c17180a5096e 0x16b401987c886c3 0x1f6412782de86eb 0x32942d787db0f6e) (w 0x1f2417180a50cd6 0x2fc00884b70066 0x5e4536424f86c2 0x36413582670f66))))) (q (q (q (q (w 0x124400d845b0546 0xb84186824f100a 0x32942d782270fb6 0x1edc019866b0f92) (w 0x2fc17180a5096e 0xd41b0801106ea 0x1f4c0b780828037 0x1d140fe87d68107)) (q (w 0x39c06f812f0976 0x13b40b581731dbe 0xa6c2e585710fb2 0x20c4e189fb0542) (w 0x16642d185ad0f92 0xd4052858b0f6e 0x2fc00d87cf099a 0x16bc62289fa8107))) (q (q (w 0x5ac01b822702de 0x20c03887d7025e 0x2fc05284b7099a 0xbd201bc01b0f9e) (w 0x15c469385d90c5a 0x25dc2d780cd0dca 0x122c0b5816d044e 0x20140e887d7025e)) (q (w 0xb8c05284b7006e 0x22d4008801b0f9e 0x11842e7841e8037 0x20e3408ac4806f) (w 0x11e2052c6b51329 0x264205fc105133a 0x147c467412f8dc2 0x5b61f083fe82d7)))) (q (q (q (w 0x224c44b8937111d 0x270c264894482df 0x22ea113c2a305e2 0x134c133424f800e) (w 0x1d0414d82531cca 0x139464342df8e5a 0x10d407881f303be 0x3bc64481de83e7)) (q (w 0x7cc1bc801b0a2a 0x306400d41f38ad2 0x158411283cb0d56 0xc943388ba90b62) (w 0x896410848d0d6e 0x2dc2171c5b11335 0x2d042f4864513de 0x1fa178c18d1556))) (q (q (w 0x55217ac6011d3a 0xdd623c83618072 0xdee17985b5081d 0x2c5a11ac0710469) (w 0x8d4186808d094a 0x119447d889509fa 0x8d601a88f908c2 0xda4050870d00b1)) (q (w 0x119447d859b0cea 0x22fc01988d108c2 0x16647c82350b42 0xacc14d83c11819) (w 0x8d612886751d62 0x89c3c881db0c91 0x23dc1e282350e96 0x16447982ad02ee)))))) (q (q (q (q (q (w 0x2254037825109fa 0x23e423288fb0cea 0x474406417788c2 0x5dc16f8737000a) (w 0x19d447984fd00de 0x118423288fb112a 0xcc45f805911f2 0x157a002c87d11a2)) (q (w 0x1bc1448c81046a 0x10a4480887d09fa 0x16433a88f3000a 0x118423288fb112a) (w 0x1264765400591f2 0x284c6f880f51072 0x5cc2ba88951aa6 0x6d41a0833f0fde))) (q (q (w 0x6e4027806d07c2 0x19ac0088561117e 0x189431485cb0066 0x23f4479805b11ee) (w 0x8341588035000a 0x1c446882190422 0x234202cc8f90b32 0x164478807104da)) (q (w 0x16610c82110b32 0xcc45f85a115e1 0x2342037c8f111f2 0x23e4478806f06b6) (w 0xd2037c2190422 0x118423288fb0aa6 0xc74312411d91f2 0x234400885a9036a)))) (q (q (q (w 0x1bc02d88f7023a 0x834108821900b2 0x16600288fd11f2 0xd402c8edd1129) (w 0x9c4c740598022 0x119c0b6406f8052 0x8dc3b785cd0fe6 0x1bac37b8e7916de)) (q (w 0x5e41898327117e 0x2d844e48a1f0066 0x2d242d4805911e6 0x118423288fb15ee) (w 0x814468803504a2 0x23f402d88f70022 0x47607b88f9000a 0x19e4145813516dd))) (q (q (w 0x9441518b7f0626 0x5de0ed828082db 0x263c50f829b0625 0x8440b6880c8423) (w 0x16447980f7023a 0x118423288fb1692 0x23e4008803504a2 0xcc0bb88be823b)) (q (w 0x119447d88f316fe 0x9445a4805908c2 0x5b647c820511a2 0x1fcc45f83070219) (w 0x2dbc019876f0b9a 0x6943758ed71cf2 0x23cc0b681790626 0x164230846511f6))))) (q (q (q (q (w 0x23441288b490b52 0x5b647c8a13040a 0x23ec47981870411 0x814468846108ca) (w 0xa04645420991f2 0x11bc1dc82091cca 0x5b406d86310862 0x2bdc5a4805911e6)) (q (w 0x118447c846511f6 0xdfc14e416d84a2 0x68c14d86310862 0x5b44c78a1f0422) (w 0x16a457b811d1426 0x16447982510022 0x119447d8579006a 0x16c47b88f908c2))) (q (q (w 0x3b0202dc00511fa 0xee4236411d8536 0x16c44a416d88de 0x23dc321823680b7) (w 0xc3415686f71682 0x22fc0bc8313064e 0x2d8401989c9143e 0x38245a480f715ee)) (q (w 0x14479889504a2 0x168c03888d100b2 0x23ec02d88f1006a 0x1647c846108ca) (w 0xd40028c1b1129 0x16008805b11e2 0x23dc47e82b711e1 0x16e2b0835880b3)))) (q (q (q (w 0xddc2b285271b85 0x20ec30683630cce 0x2cec232420988ca 0x15633780548433) (w 0x203467a894911a1 0x89e47d8895006a 0xc6211ac05518d1 0x1ba43be858706ce)) (q (w 0x33ec37686431332 0x1bc40bc8a030896 0x3943ab829f0532 0x13fc12642378b46) (w 0x522136c30d0e72 0x33ac1184281858e 0xd743ba81490a5a 0x10fc11685ff0c16))) (q (q (w 0x26440b883728513 0x90c2d785d7104a 0xe941d189308517 0x1d5c378829702e6) (w 0x133c07285d70cce 0xcc46642ad887e 0xc660c68a2085bf 0x3c00a80190035)) (q (w 0x5602b888e801f 0x6a00cc0571121 0x10f418ec85b19b6 0x309c504821c867f) (w 0x26c0ef421d8bfe 0xb1c28b427f84fe 0x77e0a9809b03be 0x3a13fc15304fd)))))))) (q (q (q (q (q (w 0x26e04d8153038e 0x36620a9c689001d 0xc142f480f5015e 0x63439c831904f6) (w 0x3cc00740af8a3a 0x1562079c4910ad6 0x4c00d41c78922 0x3a006c017001a)) (q (w 0x15ac2aa840709ca 0x3a009c491038e 0x120c14885191576 0x1464291800e802f) (w 0x155427282d686b3 0xb5e292848f0ab2 0x23821adc5b51489 0x1c44494005800a))) (q (q (w 0x110c063435d9122 0x79c3f8436381be 0xe0615885da86ff 0x197c66b8c3708ed) (w 0xebe33786cb0d9a 0x206218ac3150b05 0x1b7413f43b1846a 0x8400f898e84ff)) (q (w 0xe82010c06f158a 0x37ca1d0c2511a82 0xc521dac4cd144a 0x299431e86e90bda) (w 0x2464350869d0b9a 0x23ea18ac4cd144e 0x42a1dcc80d1bc2 0x12e437743c383a2)))) (q (q (q (w 0xf1e4ca878b0532 0x34621e4c52b001d 0x104c007437386e6 0x324c32e821d15a6) (w 0x87653586d90a3a 0x13d21e6c5671031 0xddc74685650a4e 0x1b5c006860d0cce)) (q (w 0xc146b186ca86ef 0x306c39c82b101ea 0x36fa1e8c66f1c12 0x2cec04a43d58622) (w 0x2ff2054c0110152 0xf6627f8b950506 0x241a1edc0a91481 0x98c04b43e98676))) (q (q (w 0x2bdc61a8df316c2 0x4c45018819099a 0x19bc12886b707b2 0x3824158818d0e0e) (w 0xc1417841318b52 0x19bc23d84790cbe 0x4c4246853105e3 0x2a42d48c1b01ea)) (q (w 0x2a41f483db0022 0xf54010898a8263 0xd421ecc5a91836 0x6344c78df302f2) (w 0x12457a8b6087d3 0xfa4073898b062a 0x94457b820507b2 0x13346818c1b1c12))))) (q (q (q (q (w 0x8b447188e50b52 0x1adc10283db0262 0x2472098c0a90022 0x2a6054813104ae) (w 0x2a605482190771 0x4c660d80f505e1 0x2a41e1827f0151 0x290410cc3770153)) (q (w 0x194185834684af 0x3ae44f0427f87c2 0x5141f887870f0a 0x2af2178c2990b52) (w 0x6946f38a110ac2 0x330c0c1898f0346 0x2d820c1c9e1008e 0x1e140c183cd06fe))) (q (q (w 0x4145a888cb07e2 0x19b435b82191226 0x442d484610152 0x19e42dc418384ae) (w 0x8cc07442198536 0x2784509877b1316 0x2d9468182190f0e 0x1adc0c18af7099a)) (q (w 0x3af412885a908c2 0x822074c01104ae 0x1d120c1c6b70ebe 0x82668186ef0436) (w 0x2a407481830771 0xddc48e40e98a62 0x13a0c1c0e90152 0x284c3bd898b041a)))) (q (q (q (w 0x8646a0878713c2 0x340c44e82511d7a 0x14c40828b51118e 0x118405480110d6e) (w 0x23dc0c184cd1216 0x1b740ef40e981d2 0x2a607480a90307 0x3a60088205012a)) (q (w 0x8b400882050731 0x64a074c0a901d2 0x3a447480710b5a 0x6da054c0110152) (w 0x2a401a40e980ca 0x2dfa0efc8910153 0xe6a12bc251012e 0x234c19283790e76))) (q (q (w 0x2022185c48d0262 0x2cec01a88dd19ba 0x1f9a18ac0a903be 0x106c5b780db0ef6) (w 0x2bdc46a83151012 0x1e1401088dd04a2 0x2fec18588bb07e2 0x234459d80350d6e)) (q (w 0x2a446c85a903be 0x60c469430b8022 0xc2c28e848b0262 0x4405488d90b52) (w 0x98c03503be 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(2,15034138720),(3,139102516093015),(4,8892344071105665376389),(6,163),(7,14631420108),(8,40),(9,1153054010859307221),(10,139103322046536),(11,1153054010859249877),(12,139103322144852),(13,9798992004),(16,34155991763769905492959237),(21,16980386007),(22,123709488275657),(25,1745097),(26,52),(27,76469022671121575190274103),(28,126457260597391),(30,73752813807614341028053125),(31,117112150016204),(33,9003074085040837247110),(34,153824911881255357140351893032896446406709),(35,34088551882759),(37,232759024621528839717965176836),(38,8191327261155854041236),(39,4464440855001540378631),(40,47834460495901),(41,314468810091798112895068708893),(42,9408979020803177160866),(43,16980385847),(44,8265109688218513358944),(45,1139543212379676868),(46,9408924972110023606472),(47,671105070464933917),(48,8855446071660090892423),(51,140202094755926),(55,37936842579973),(56,6980034645),(58,172884214058004657791356654391719614857274),(59,1148548762098712766),(64,4685909891720541708343),(65,8275502924174410412610116238311432),(66,1080984321119551632),(67,21103786607840336615563641015282843652),(69,4464621016580968751121),(70,2576175541247685173355517024067628),(73,1099008065612054692),(74,77078356016770753403199529),(75,3837170492802037260324),(76,152464114761132892238154662332372550729744),(77,1148544363917926600),(78,172881721430971722680908198335741566500908),(80,572025879065714767),(81,38387859393793699971702821),(82,172883715414947219342815426401808041852972),(83,4949442797771026957728874957824053),(84,1148549860602880085),(85,9445881516150522314959),(86,114358941220999),(87,5192928275964873094176271323553833),(88,626473226745224938659165888674),(89,140203907670207),(93,557137699674391536141433643068),(94,68727530594397),(95,8191322751506630492232),(96,4612194969170645196841),(97,21104030033901640812728881618362900489),(98,1787975784867209222),(99,123616502338691271628070930),(100,1085491219751674061),(101,982956431121395484359771201542),(102,132506655056079),(103,572014334193311791),(104,1085494518420775117),(105,1466523),(106,14161494171),(107,508960090381541455),(116,3837251552646923583495),(118,32039854985043495440580624),(121,9445881516150522290382),(125,32038784983802034472189980),(126,10256777048639016419346),(127,34155733495842074677125149),(128,563009333559468052),(129,9297731036279497728029),(132,77078356138419077612617814),(133,1013427578130604118),(134,97926828689894800309157892),(135,65974724632596),(142,68723436593172),(144,1099010816069132484),(145,3837359663229853835334),(146,122106193817080500637327413),(147,1153061707440644297),(150,4464621033075992436809),(151,139104395952316),(152,1148549860804952185),(153,68727664648261),(155,1143983581094977621),(157,172884213733446484913073925241146419109932),(158,1148550411634524360),(161,68726725247027),(162,1080922741421121609),(163,122610378350672),(164,1148550411634589886),(165,1148557009375371469),(166,414377898989232157),(169,140204578554060),(171,4169432591650964299855),(174,132506252402889),(175,954873078675644488),(176,17614035657403322143307737144580259844),(177,17114833069),(178,138552692973661),(179,1148557009375518910),(180,1153045214430691535),(181,1013432525932642388),(182,47834259382294),(183,8486466154184122482710),(184,139104395796668),(187,1393961290351249271869179418522169631060557852),(189,116554742865974),(190,1315079681447600132),(191,131956496572617),(192,11544076420),(193,1148549861878800599),(195,93547158655446499615967799774044585943688127980019740),(200,4686036001855554265096),(201,16107044936),(202,4058752127207096115207),(203,1144053407936053374),(204,4686022491058282971183),(205,2150158273491089243907087965470759),(206,123160135106767),(207,11678310534),(208,572017632325853206),(223,2150173131189928839054456491794476),(225,9445881521099398504638),(226,4575346525265165926444),(227,1153045214564884688),(228,6815199145690284639452817552310288),(229,139103322161238),(230,1806001728584532012),(231,628946386297930151885490397316),(232,123703179010133),(234,102266259734690),(235,15101255878),(236,572025880206647356),(237,1393961290351249271869179787538116998861234204),(238,1771072099552969424901),(239,1148549860602880054),(240,38388006927186405009727496),(242,53332153114692),(244,7268634220319900180553),(245,14294777884),(247,12819202210),(249,594281042625073005687025057926),(252,314474553079809161884552847415),(253,633901773675207330398156898449),(254,1787976884513071108),(255,37783101264014816705888285),(256,1040450275608510599),(257,21104029996760115457125443911306281032),(258,544997683157966889),(259,563003283292266516),(260,2535563671553217339956758638018564),(264,2535563670040953260794049395326994),(265,1139542655241158743),(268,563003285439995957),(269,68725651234869),(270,77077913376038260135616674),(271,10625653371771702968329),(272,9408879927867479810249),(273,549493036313665555),(274,1080990918591979647),(275,1148556458478723168),(277,74357461319992925010387087),(278,138552828133500),(280,1135026966690889852),(282,1148557009375387810),(283,1349339381350455245240727771898881677616979974),(286,138552760303688),(287,563000536124137532),(289,139104395600034),(290,1085481871150817416),(293,20771337627074517686963335886377615368),(294,3800452665382795665449),(295,9334953287748799856712),(298,549493036447866899),(299,262474722429191160067862536198),(301,8855477605105967636676),(302,1130524467044843668),(303,68177841971287),(304,77078319244881443110068263),(310,633902372972501819285100224553),(311,1157547160092418183),(312,14294777910),(319,4169432578455213776903),(320,140203907670238),(321,4612194978517903646793),(323,53332153114644),(324,633902378433359641024394133589),(325,9445872508951670194338),(326,72846304000439192561197189),(327,9445746394415523651730),(328,1153045214162247885),(329,9076897086833086128283),(330,9224358429639392583858),(334,766332336755281970815627253015385829369235291547774558245),(340,1080973868913197153),(342,633901773564544829220205273117),(343,14430101705),(347,9408924972110694768736),(348,36876001039406278252265522),(350,12818825270),(352,139100905914530),(353,9408924972110023557282),(354,122609976574048),(356,9445881515600564813974),(357,9445881522747994783951),(359,950370033166598281),(360,77380624486820780615131298),(363,1153061707440627913),(366,118761685901447),(367,139652271947848),(368,950348591616016516),(369,8523368652286757224584),(372,110016382146546708460699668),(376,179600831869964239708670826349111908290641994532929540),(378,332152480573246872077466463707978431275142),(379,972894631594926228),(380,140203907621065),(383,7379269655362483585077),(385,954875284611965060),(393,2150150837085366486082543937691666),(395,77380661402821424854696098),(396,4058752127206357917737),(398,1085491219684466834),(399,38388006967746843095203917),(400,1139543201506893861),(401,172883715414952171707952031599181647167532),(403,3099219652964123844614),(404,207992666979528472166406479893),(406,2576143351783574328584661903982636),(407,8523368657784918950023),(408,2576175536713696800435846708125749),(409,1035941177416278150),(410,138542559182901),(412,102266460979345),(413,1035896640617750581),(414,73752592523266991143714902),(415,1148550411231879369),(421,139102583201846),(422,2150163224949346994436955225645109),(423,9445818460806594502829),(424,257522661184437006160059744260),(425,4132561604457372418052),(426,1010191112428476779567883362380),(427,88254721147695765486141477),(428,9445746398265492545740),(429,9445818456958035165357),(430,117661972103222),(431,37783433377475084505653256),(432,8486502182988188991638),(433,1012666387638228292889693560853),(434,67076048461901),(436,504453191883726920),(437,9003096603038974320804),(439,9076343081947317477393),(440,1837526928123871308),(441,9408979020804251091144),(442,69521425955105635021865110),(445,1085486271211053192),(446,9445881516149850865826),(447,508963937866719277),(448,7047043592457938182165),(449,132506252460233),(450,4132561606655657492524),(453,4686036001855420047430),(455,309518863323345474196097916981),(457,508963388110790697),(458,13429792697192867651637),(459,4132561614353581309996),(464,309518863138878033458666840084),(465,1153060606586691772),(466,633901773675279406685503455420),(467,963886876879142965),(468,9002520071907657981969),(470,563001636575420442),(471,633902377621617325143594959038),(472,9408924963310440251420),(473,2576128481994701683951419802140678),(474,563003285440004116),(475,9371959417022582866041),(478,1134975281522974741),(480,47832917008403),(482,572019280922140745),(483,144294678971646621407528254012906568466436),(484,140202699505868),(488,5192928275058178729465298972745769),(490,4169428084751191056391),(491,140204713033950),(492,20106865603577032933510752903809540114),(497,68010121097625910757654649),(501,123314344715804304164331537),(506,9408902454112288735352),(508,314474553042897651640767725588),(509,1143983580289343509),(510,572025875709927444),(511,97926828689898649003040838),(517,110621398517234025747955790),(518,551275048792415816502945971550867828129796),(526,414377900130246676),(527,1139537163924217958),(528,38387896246746154290192452),(537,14757823148216879308818),(542,140202833797267),(555,990910679573102740),(559,34088551882774),(562,1139533865389334624),(572,999917878962077846),(591,17614380554937998130765411898324754502),(595,807168341448901064183173947460),(601,314474552821482660866946351148),(603,131951194325124),(610,116556621594677),(611,46732868493333),(623,999908531435061383),(624,572010485164662857),(630,21104030011613884328472548767173017620),(637,633901470742785174534197248204),(638,572025875844210733),(645,1099005316161634437),(648,1153061708514443439),(649,866596112242166784197556568142),(652,1153045214363582677),(653,70126220505419381507285014),(673,563000534513254429),(677,572019281593229374),(679,571990141984759834),(681,1008875042450874421),(683,120960776315013),(687,3911169165218134999084),(690,9445881522748867059900),(691,382838957366747165),(699,468430991934283783),(701,139102583947292),(712,53332421566486),(713,9408924967162288111778),(714,9408924972109419585698),(729,563009333559205917),(737,468412297619251205),(738,16912310364),(745,1639371844329504812),(746,4575283464424686731308),(749,3173222820734921252885),(755,1135039063399170220),(761,2576175537922954643422806941294636),(764,13503521126143398363182),(766,13503584176538181550126),(768,9002984002601855557765),(770,76473634987712128990503090),(771,7423673909982550660257605707481129),(774,1148557008704086178),(775,38388006927186405009727526),(777,1139543211977023664),(778,1144046262788145326),(779,1144045712428351662),(783,563017029201076269),(791,118761685901510),(792,51682885427219),(794,2535563669436711720926666868187157),(835,8322211925),(837,8707908162163903733966),(840,391858252457369607),(842,15101190279),(847,1148555359436914863),(851,4464607518428148318249),(852,436896997912944672),(854,563003284902879249),(867,21103705478203434309998731612987424788),(870,1153061708313116862),(883,1148555360108077278),(884,2804229396311381688324),(885,213856219611140),(886,216055242866692),(887,218254266122244),(888,414377898519330836),(889,1751958533056086060),(890,222652312633348),(891,224851335888900),(893,2656412220204165152772),(898,1139542661952872654),(899,544994385696464934),(900,3252501),(904,3252503),(905,1459209714809741316),(906,551278538441917069414191875136854539206688),(907,508960090381066257),(909,3318043),(914,9298113886226611609650),(915,3318049),(916,3350817),(919,3252517),(922,3350821),(926,73752592545788292178264270),(928,1769972931565568044),(930,1783483730447679532),(931,1769972933713313868),(932,1819512527466643500),(933,1842030525603495980),(934,33853833920188962826453008),(936,140203907670055),(937,61026586763311),(938,8302030245798761529416),(939,414377898989232148),(941,37480611392548597035008028),(944,3187007),(949,342312608973602825),(952,3219781),(953,3252549),(955,3318085),(957,4649056922773817245740),(959,3252551),(960,3285319),(962,36574175367821401210085417),(963,262460819782225059435908317188),(964,1824016129241759820),(965,1783483732595425356),(966,14647120165776485146642),(967,26643054691),(968,27381252195),(971,3318097),(972,391843405895991315),(974,27112816739),(979,138552693162034),(980,3318111),(982,32039928803546089866297350),(984,831929559901807477600748306448),(985,238715522013962260),(986,3187055),(989,572024230469156911),(997,139104395952301),(1007,1153045214564909261),(1012,563012081533165641),(1020,1013430327178862800),(1024,2292174759634423089817366191833094),(1033,3837314625584044212231),(1040,127008023060627),(1043,1013430876934627473),(1044,9002984003701568602245),(1048,1085494518890438791),(1052,1148531717184864401),(1058,68725181431861),(1059,9445872495206566863053),(1060,2535563673064706745946961630036000),(1063,1040449725517078678),(1064,139102583947384),(1066,38085074302354262623354902),(1069,132506252288133),(1101,4685981960860726591535),(1108,119860593524856),(1110,9445818464106941522125),(1114,80273342496888),(1116,32038784961280736659415046),(1122,1639371844329447468),(1139,69827377619015),(1146,8154032899861215109193),(1158,3910993502292410744876),(1171,463922444504809545),(1173,69827377741886),(1174,51682885672982),(1175,563009333223923780),(1176,1139543210030760100),(1179,463922444504735766),(1180,21103644512121195691409274626769993732),(1181,1153060609002791125),(1188,17114521813),(1189,116558367064148),(1190,77380661434341676591579256),(1191,110621398472192531379150926),(1203,140202833838296),(1204,119303454752840),(1207,119303454769224),(1209,141295700902008),(1212,135255031472338),(1217,999917878962102407),(1219,1148549861476073592),(1221,387322213545590788),(1223,30240126828564),(1225,139104663568468),(1226,32039854985043497118449708),(1228,262474420308376188456381071364),(1229,8560262140434176327816),(1233,10134519928),(1234,9335052421375286984858),(1236,382843355278901268),(1237,1153045214161248337),(1238,1153061707440652496),(1240,123710025072760),(1241,1013431426489106552),(1243,73753035303674857420669061),(1246,17114734799),(1247,121504424476732),(1248,2150145892881106406623418683408388),(1249,69827377725500),(1251,9335151498367663227085),(1252,32989040255012),(1253,5152286701149666042906178862850184),(1254,76775054650753708889129102),(1255,1044959372659425413),(1258,563000534983155732),(1260,572010484829143110),(1261,508960090515644448),(1264,34088551882790),(1266,32039670540121858879045636),(1267,9335151512112028041378),(1268,32039855012066195602448388),(1270,140202699489400),(1274,572010484829167686),(1277,69827377856604),(1278,508960090515800137),(1279,73753035303663852841246770),(1281,436895898602479645),(1283,140750240481341),(1287,33854018585804027250196524),(1288,4169401049959085973512),(1289,30240126844950),(1295,32989040254996),(1298,68725651431484),(1299,563003285440069692),(1301,1139548159443697837),(1303,8032148673972105493696688813457449),(1305,436895898602283028),(1307,65977207988309),(1310,9371513496329654018101),(1315,9445872506202152796324),(1318,572025878662791221),(1319,436900845800628241),(1322,572025878662783005),(1325,4575283472122610548780),(1326,122058542530583),(1335,132506252435657),(1336,563017031214342189),(1338,4169428079254102941764),(1344,140202833838288),(1346,9002984003701568995476),(1347,572025877857476637),(1355,572024230469492830),(1357,65799321355020657353699873165383090180),(1359,1143983032882659388),(1361,1099008066617647141),(1363,8486484173537817460935),(1365,4058752127206894788649),(1370,69827377872990),(1373,9445818456959042117839),(1375,9003002018649834406021),(1376,972894630654484501),(1378,4169432588350818648072),(1381,1035937873579024425),(1383,1153060609606951100),(1386,69823546729544850930417811),(1388,572025879736934494),(1391,262472306053440099686055247892),(1392,68725181653069),(1393,65287454743161263509250057),(1395,4685981958111276490793),(1400,4058752127208035786790),(1403,562979093835259945),(1405,123315045764145496264917068),(1408,2576128488947132086508292533575724),(1411,8855391997672062066729),(1412,69825498669118),(1414,138553499295951),(1418,8154397742013869072520),(1419,69827377872958),(1420,132504910110884),(1421,9445881521099733975103),(1422,15053052129185513554001),(1423,1080973869852729385),(1427,4685981958111478079561),(1428,15053020599040051159118),(1431,53332421550148),(1432,572010485097168925),(1434,9408979020803647135934),(1435,309519165997576282116484087837),(1436,851227062508625949),(1437,17114833111),(1438,1135030266232520913),(1440,3837386691973973729321),(1442,572013783632502857),(1443,122609976574072),(1444,391843407506776071),(1447,140754602655920),(1449,1010193228270044560848824574042),(1450,62129588469840),(1453,1153061708849963198),(1454,563015929823682613),(1456,4649056922774018572332),(1458,8389484636),(1460,68727530496053),(1463,68725651234845),(1465,7969961825925885624440),(1471,32038563600351852614623238),(1473,906210496653181138926179958830),(1474,3837386676580274069545),(1477,68725651152941),(1479,9408974517205159870566),(1483,309517049787042102961060036652),(1485,572025878663061551),(1488,8523702366),(1490,141295700902000),(1491,121504558719084),(1493,1148550411634532553),(1494,139104396042404),(1495,572024229395554336),(1496,3837359664329499680776),(1498,468396903785209861),(1500,563009333156831302),(1503,563003284903239712),(1504,972895723387936791),(1507,69826370846779),(1508,623995532539951399431013286036),(1509,68727530299445),(1512,1143983582973763637),(1517,138546518663221),(1519,4649056922774018555943),(1521,1153054008510218385),(1522,436900846203641888),(1523,554003234286264358),(1525,122609976647877),(1527,77380587633871627650302125),(1528,1010196855121281362285315063852),(1530,4169401060405856100425),(1531,14942434715138039472204),(1532,14610393321811267543116),(1533,1004420928631717972),(1543,9372031483413586878665),(1549,463901001746030614),(1550,468430990793383983),(1552,29140346839060),(1553,3837359659931050475552),(1554,563009332217085981),(1557,563017030140936269),(1559,633894821650777292974023311559),(1560,981899631557910648),(1561,1148538315999994054),(1562,42374132388109497791028127430919815206),(1564,563003285440143392),(1568,1153045214162182345),(1573,1153060607593250989),(1574,25994192765705135744663556),(1575,4169450606599229276177),(1577,563000536660934676),(1578,508963389319012425),(1583,3837386689776091471910),(1584,70126220505421030774784055),(1588,140204713058492),(1591,9003002018649968648388),(1593,563003285842878496),(1596,52232909922324),(1597,33539064520742),(1599,463901001544704022),(1600,549493036112338997),(1601,9445881516150320775343),(1604,1013428677710028948),(1607,7379260626171318427701),(1610,1013431976714764369),(1616,900766659550552085),(1618,1099005867595432068),(1620,1153061708313141438),(1624,4058752127208774099017),(1627,9076770979996205965462),(1636,65289853454939626171441202),(1639,9002997515050206584980),(1646,562980193548083220),(1650,572025879736934462),(1652,54432000286740),(1656,1153061706366836926),(1658,562996686356914205),(1662,77380661380308926490812592),(1665,50583239565331),(1668,1108005919353659542),(1670,7342299594476929605673),(1678,860244157368016937),(1685,314468809833471633321831620652),(1687,1842018980395655174),(1688,1076480171736399992),(1689,1153054009516957872),(1692,77380144709328226694275110),(1693,563017029805056045),(1697,131957436235919),(1699,37480611392548597034950684),(1704,4686036006804967399511),(1705,47832447107091),(1708,563017029335531597),(1710,121502545199184),(1711,508960090515283985),(1712,1153061705090981983),(1714,631423777755100336306609701014),(1716,572025879535558743),(1718,1035883995092918293),(1719,2576128480483544409433133333757958),(1725,963883583378350223),(1730,3837359656632179826705),(1744,307043285955930541509908742220),(1748,314468810017979606455237853228),(1749,4169401049959085973521),(1752,119311306784854),(1756,9298059812248247607377),(1762,32039854985043494433767428),(1765,77380661434355422500454590),(1770,4685981958661636603942),(1774,14610298741271156154444),(1776,68725181423645),(1777,1067476821644869837),(1779,4169459609948582707241),(1785,563003285440184340),(1786,1382790499314140931340552006288776257144504326),(1787,572025878663061566),(1788,140203907670214),(1796,463904850171043881),(1797,4169459613796068098093),(1804,9445881521099197178046),(1815,1013420427144495249),(1824,468400752277233669),(1825,68726725238869),(1831,69827377856572),(1833,4058752127208505663561),(1835,4685981954812607651913),(1840,563003286044237904),(1841,9445881522747457839224),(1842,68723436593188),(1843,572024229798355023),(1847,3837206520499544596488),(1849,7181320242),(1852,68726724976693),(1856,508967238012370989),(1857,14647106647829904506884),(1866,103913848496181),(1867,3136266277794537988117),(1869,1153054008510218415),(1870,999912929481638033),(1877,7637807827212045525128),(1879,1139532216055480440),(1880,69825297080375),(1884,38085074311364760614322205),(1886,382836208453361669),(1887,14905446626656480772125),(1889,77380661434351572666007672),(1892,4169459613797142044720),(1893,119861063303365),(1898,69825095983126),(1899,3099179116718851145732),(1903,571987392802971689),(1915,5192928265382676990855906528378902),(1920,436891499951816733)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2506713 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb1c6e5814707ad 0x313c31485cb0bd2 0x16a43f58b0707ee 0x2a400888d111b2) (w 0x9b401b41478dae 0x291c19c8b14806f 0x15942f182f30556 0xaae33386d70822)) (q (w 0xbce41c83c90591 0x252c60d850b11a5 0x58c15582f301ea 0x202412b81730cce) (w 0xb1c01b88bb00fa 0x3446e86d7028e 0x2d2446c85a911aa 0x233c00881df04a2))) (q (q (w 0x84201bc1310152 0x1f61288b491dae 0x1e1a0a3c1790df5 0x6d47208bdf0782) (w 0x2bdc4c789c91cca 0x1bec0dc42ab84a2 0xc2e054880885e7 0x173418ac6771b89)) (q (w 0x35c34e802501b6 0x135410385b30a86 0x235401b830b0546 0x9445a488d111b2) (w 0x2a4467801103be 0x6401bc0350262 0x35e05488dd0152 0x337406d83150d39)))) (q (q (q (w 0x25a41f088090546 0xe3454089ad097a 0x17a4314862507ba 0xaac1638ca902f2) (w 0x77c1288b490dba 0x14dc2d488d50d6e 0x4c4467803701ae 0x77e00880a911b2)) (q (w 0x188445d82ef0691 0x39e43b78e2f0b9a 0x284c3bd86eb01ea 0x68c0d689e11aa6) (w 0x287c4e480d9004a 0x9445a48b4f052e 0x16a446a86b71122 0x8bc09888cf01ae))) (q (q (w 0x1b7458382390466 0x2a400888d903be 0x26a201bc035006e 0x2a60bc80e70b86) (w 0x8d206bc1090459 0x4264508037001a 0x1864343813180ce 0x77e4398845006e)) (q (w 0x1c411cc22711c1 0x289c46286a08557 0x159c1d8430b899a 0x18643438067001a) (w 0x9245a74315806e 0x3418a829706fa 0x1a1c03386b7174a 0x77c124c0370c32))))) (q (q (q (q (w 0x1044c54315806a 0xdde6818ebd0673 0x16b41c782630741 0x284c1bb81b90366) (w 0x8646818af70f0e 0x13342e28ebd04a2 0xd5c04b43778d1e 0x1f041a986f30e6a)) (q (w 0x390432086790f72 0x289c18586a1144a 0x13342e28c530d3a 0xba408043578d1e) (w 0x18c3d842e9899a 0x4e4375840d1872 0x1d6415382e901ba 0x1cd439787970f82))) (q (q (w 0x6e40be872b0e66 0x13342e28bdf036a 0xd5e1ab827d0d1e 0xde62e18e410895) (w 0x2e612c80b904f1 0x13341bc837706ad 0x1b40ad854884b3 0xbb406e83418682)) (q (w 0x1da43b886ed0e4e 0x6ec0c582bb0ec6 0x1a841c881f1036a 0x13341bc8c53144e) (w 0x144a06ec1bd0382 0x7c6176836715c2 0x1dc439387a90682 0x24bc15d87630ed2)))) (q (q (q (w 0xa940fa81bb1c86 0x13341bc80dd03da 0x37612c81bd0382 0x289c350802706a5) (w 0x7220ddc4cd076a 0xa9c0a08139013e 0x1e5c3e0875905d2 0x5f439987350e5e)) (q (w 0x27e2d684cd0362 0x133408083530895 0x11141a981428283 0x2e419c89c104f2) (w 0x85c04f81b30282 0x13342e28bdf0ef6 0x6ec13e83770d1e 0xba204fc0dd0b5a))) (q (q (w 0x1bcc07d87b901c6 0xa401181b28173 0x112c00f81dc8047 0x27c05c81850046) (w 0x13342e281bb04fa 0x3742d683770d1e 0x1dbc3b082ba803f 0x289c350839105da)) (q (w 0x442d684cd0d6e 0x1dc43d481f08047 0x24bc15d87630ed2 0x1adc01181f51c86) (w 0x442d68461099a 0x289a011c1bd0382 0x24ba04fc3b5004e 0x27c0fa8101004e)))))) (q (q (q (q (q (w 0x118406e801f0046 0x4401b86190d6e 0x7e18a84cd03be 0x150427f86e7101d) (w 0x1ba461c8ae10272 0x1a640a186731692 0x6ec5ef83531aa6 0x171401b86190d6e)) (q (w 0x16b42d1868f099a 0xa1c0f2802700e2 0x19045a440238022 0x5b423783650636) (w 0x1dc43c081fd05da 0xaec3b187670eca 0x9c01181c1037a 0xa1c0f285a30b5a))) (q (q (w 0x7c03380710852 0xdc30c86b7062a 0x238200fc1df0022 0x3434388fb046a) (w 0x135c1c2409f806e 0x1205cc69d0d36 0x23c406ec8bf1756 0xdc00885a30b5a)) (q (w 0x27c34782ab01c7 0x7dc0c0401f803e 0x122c18e83ae813f 0x147436685ff087a) (w 0x74430c80670db2 0xac400f80fb806e 0x4cc3b58586803f 0x111c225863f0c86)))) (q (q (q (w 0x6d40dc8c3504c6 0x340c05482191332 0x446f0880f099a 0x21cc01b81491132) (w 0x424347866f044e 0x3d46b240a98a62 0x2e1413d85e9060a 0x4e6337818d0632)) (q (w 0x2cd409c8b8f0d99 0x59e0b382888283 0x1adc5d285310281 0x50600880370c32) (w 0x278410c8d030f0d 0x5f634784cd0b8a 0x1642668379006a 0xdc30c86b70272))) (q (q (w 0x7c05481410022 0x186403382c70a62 0x4c202cc071006e 0x2a603880370c32) (w 0x186403382c70281 0x2bda098c071006e 0x342c9413984a2 0x14c401b861900ce)) (q (w 0x78c01b861900ce 0x87202cc07100b2 0xb1c07d41418b5e 0xdcc465405980b2) (w 0x168c44b41b19756 0xf3c0a941b38022 0x5242ca8df90386 0x34059888f0db6))))) (q (q (q (q (w 0x6cc01b80110b5a 0x241a0a9c0590293 0x263c14b863502e2 0x2b2c4f081a71392) (w 0xd40d3c5a311fe 0x4402c801f006e 0x1d444f0405982a6 0xdc02c8153003e)) (q (w 0x18c0db401f806a 0x98c062880f1332 0x1ee4174830b01ce 0x18643a286f30e9a) (w 0x2e2c6818de1006e 0x1334008821b003e 0x1a745f3880e80b3 0x1dac0db4063899a))) (q (q (w 0x37cc6ac844504c6 0x16145f38c1d0c86 0x83c10584cd1a06 0x82c1078063101e) (w 0x378444c801f00b2 0x89c08488730022 0x1c403381090d1e 0x1660d980370c32)) (q (w 0x3411a82491111 0xdc30c807100ce 0x8343bd406380b2 0x171475e821902fa) (w 0xd42668b8b0d1e 0x4400f80e78d6e 0x1c4031868f0472 0xa5c4e4406380b2)))) (q (q (q (w 0x4264838c69006a 0xd42938b1b034d 0x34cc00786890cde 0x7c11786db19fa) (w 0x4456580370b32 0xd4c0a1827482a7 0xa1c0f28023004e 0x13345c5815300ce)) (q (w 0x6ac0d780e30212 0x16403185a30b5a 0x7c01b86190022 0x9e05980d68047) (w 0x2e9409882b102cd 0xdc01186190d6e 0xd442280598152 0x4400f805901ce))) (q (q (w 0x8c15b803680b3 0x166038805911c2 0x1a1c0d88579004d 0x1642d68023006e) (w 0x52402c40278022 0x27841068b6080c7 0x17145c581bb006a 0x9c34784cd00c6)) (q (w 0x16b401b86190d6e 0x4400f80590356 0x8c02c85ad01ba 0xeba011c0370022) (w 0x19c28e86d9058e 0x8c0e880370c32 0x2bc15880fa804f 0xcdc245802680b3))))))) (q (q (q (q (q (q (w 0x74401b861900ce 0x16446040278046 0xdc30c80670db2 0x77c008802303a2) (w 0x19c36c8127004e 0x8c0e880370c32 0x1661ad8592804f 0x1864033800d0281)) (q (w 0x18e01181d1006e 0x18c01380591595 0x74436c80670a3a 0x3400f822f0046) (w 0x7e01b86190022 0x1b6c01a8bfb07a1 0x7c00886b70b46 0xdac0ea4023806e))) (q (q (w 0x195c12b812b02e6 0x202464181510c96 0x26f4007852b16b6 0xac407a8d390b6a) (w 0x3401a8e091836 0x7c01b86db11aa 0x22ec008818d0b46 0x8c467826d0aee)) (q (w 0x1b6c46985a31122 0x7e00f8011006e 0x7c2988281006d 0x3c2ca82c28047) (w 0x3864344800d137a 0x7c2ff86db058e 0x252400fc023006e 0x9e274800e8047)))) (q (q (q (w 0xde01c84df0665 0x1660e083971cf1 0x18e078866b1051 0x36c3a4827f0de9) (w 0x81c2d98b6f166e 0x6a054c2a309aa 0xbdc00740af81e2 0x37609b88de81af)) (q (w 0x38e4c78d47143d 0x38c15a87530d89 0xb9c22082b881cf 0x94469780c7032a) (w 0x112c03786ec818f 0x11c07e85db0e1e 0x39a078cd0304a2 0x39e29d84cd1d62))) (q (q (w 0x3c207dc2e71601 0xd8c22441098562 0x1ac4f28371088a 0xd0c1a483870612) (w 0xec1728303165e 0x12a201dc56f0ada 0x2f1c1428503097e 0x175452d89e50cfa)) (q (w 0x6a41a482e705d6 0xec2ae8c550b0a 0x379c0968e810b96 0xfc41ea85eb0726) (w 0xfc403a82828077 0x138444e80758cea 0x4c6266821913f6 0x242467483d51001))))) (q (q (q (q (w 0x233406e83fb123e 0x1a3c333803a826f 0x4c41de87ac8077 0xf5401d816509c2) (w 0xa6417380a48077 0x112c270863f0856 0x133c3d98a030eae 0xfc401d880f1ada)) (q (w 0x265201dc1370b6e 0x10ac14c82e70332 0x1d5c2258ce90c7e 0x3943d98a0309c2) (w 0xec40a8903099e 0x63c2c2403b826e 0x280c11b85eb0c86 0x201c0af88c71182))) (q (q (w 0x118444c81370076 0x29201dc0230022 0x18fc21580450532 0x1ecc50184e10eae) (w 0x200c1f884cf01ca 0x226401d88a30af2 0x2274011801108c2 0x18f4353403b911e)) (q (w 0x29673385f50612 0x4c6032818f036d 0x37844928ba50559 0x4de30c85371036) (w 0x1bc43ab83211141 0x200c2638de10896 0x296a01dc03b02f6 0x28446f3862b0776)))) (q (q (q (w 0xdfc63d81a50346 0x1e1450f898f01c6 0x279415c414187e2 0xacc5d78e09008e) (w 0x94407180e70cfa 0x132c25f84cd1d7a 0x62c07440e79dbe 0x34ac59481750dee)) (q (w 0x1c8a074c4cb097e 0xd240ad8065018a 0x361407483df1846 0x39c06f85db0886) (w 0xb9c0a040e79d7a 0xfc42a0844b18f2 0x36841ec804481d3 0x340c07485db0d7a))) (q (q (w 0xfc42a0850309c2 0x27ec10d8074808b 0xdc2022c4e1008a 0x140c35e86bb018e) (w 0xfcc17384e10a82 0xe4409d40759b0a 0x111c07183fd0202 0x39a063cedf0896)) (q (w 0x118406e84cf1022 0x38e008803b0046 0x1ecc2b382f1123d 0x3af440d83fb026e) (w 0x3a6022881481cf 0x1ecc50180fb0895 0x13a07dc4e101ca 0x6340ba83b30e9a)))))) (q (q (q (q (q (w 0xa2c14b880f1392 0xac476f86e117c6 0x13e00687dd0566 0x206427e874d06ed) (w 0xacc0638075009e 0x340c07d80e9008a 0x116270834d1dbe 0x159c4c783210895)) (q (w 0x51440885c501ca 0x38c68180e7008a 0x4401d802308c2 0x24c431188c6808b) (w 0x5cc17286c70712 0xa5c28486bd17ee 0x3afc4c7844b01e2 0x3b7c3d9856700a6))) (q (q (w 0x201c0af8ca10e4a 0x94402288c3119a 0x4401184610076 0x1ddc17784208077) (w 0x39943df8179072e 0x19d40e08e79072a 0x22a2022c4c109a2 0x80400d404f81a2)) (q (w 0xcf203ac43501de 0x33402740c78cd6 0x102420a800e809f 0xa601482ee81a3) (w 0xda071c057113d 0xb745f58b731a3a 0x11846d8889f120a 0x1d400d82fd0066)))) (q (q (q (w 0xcf455f845501de 0x236c4c984351b62 0x28dc49084bd08c2 0x23e405e88f90022) (w 0xa8c06c810e806f 0xdc01580759242 0x3a6372801681cf 0x236c21a80e7018d)) (q (w 0x248425e846109b6 0xde40b80370056 0x2d2063cb3b1245 0xa843a240b5873a) (w 0x1d340dc40e78536 0x406684800e81f7 0x7ba087c00d03a9 0x341604137801a))) (q (q (w 0x50e00683168283 0x18320a2c00d05c1 0x344f34149801a 0x57e00681fa82a7) (w 0xb3a0b2c00d15a9 0x341214167801a 0x62e00682d082fb 0x152058c00d0161)) (q (w 0x341454055801a 0x6566f088da801b 0x1cf20d3c5eb1bcd 0x10d465b8d090e0a) (w 0x1c145f584548353 0x41421a862f08f2 0x6ac23a83608357 0x19c44828e090562))))) (q (q (q (q (w 0x36c44c981050352 0x6a0d7c46111b6 0x6bc44f41b182ca 0x39420e8994835f) (w 0x140c2848299053e 0x3b7c1f885670a82 0x227c464890f006e 0x31c48d88f9035e)) (q (w 0x23e20d7c81710da 0x248a0d9c8170206 0x6540d981b59292 0x6be40b81af1242) (w 0x118427f8d0d017d 0x227c57385eb0b3e 0x246c48280c7066e 0x89405fc1af10da))) (q (q (w 0xe741fa40c7835e 0x22a41d1825b073e 0x25cc11081491866 0x2fc19280c71246) (w 0x2fe0d7848d0d1e 0x31e40b80330329 0x2fe0d780bf1242 0x248401b809b153d)) (q (w 0x60c54f409b8056 0xac49082a30136 0x26e05f8817006e 0x248a093c6dd024d) (w 0xac4908127150e 0x2fc04d802d11b6 0xb34567409b902e 0x11ec01c865502aa)))) (q (q (q (w 0x11846d8843508f2 0x271c04d8b47020a 0x10d404d86e11326 0x40c23088db1b62) (w 0xb6a01cc8f9102e 0xe7431b86170452 0x175c09783a5033a 0x2fe370866702fa)) (q (w 0xa5c05f82a31241 0x1adc01c843f029a 0xe604d8817006e 0x31a449040bf836a) (w 0x236c0a682970546 0xdc01c8923017e 0x3201bc09b102e 0x24ec0274039887e))) (q (q (w 0x1b8401c809b11b6 0x18c0d840398136 0x11846d88201009e 0x24840ca809b086a) (w 0xde40b80370072 0x1b9400b8b6911b5 0xdc01589210136 0xa4468484fa802f)) (q (w 0xac245851f020a 0x36c0708c4c806f 0xcc00b403984a2 0x236c59c8170809f) (w 0x5c04d8817009e 0x23e440b8103113e 0x1540b840bf9246 0x15467a892080ab)))))))) (q (q (q (q (q (q (q (w 0x2fc44f804f11b6 0x13e00b809b102e 0xdec58c807b039d 0x303c45440558b6a) (w 0x26c53786e51576 0xcfc00b804f091a 0x1ee00b804f0136 0x2084418828d1169)) (q (w 0x1234027841900f6 0x69a00bc09b002e 0x1b84006404f8476 0x62406781b880f7) (w 0x2fe0c785888137 0x33e28f82b106e9 0x140c5fb8b1d063d 0x49e02888168207))) (q (q (w 0x236a097c4911911 0x4f4491414996ba 0x18ec4238d30829b 0x35ea0b8c93b0c66) (w 0x27220c1c9cd07a6 0xc3c13b86310766 0x23ac44f850704a2 0x141c238890f002e)) (q (w 0x67600b88eb1192 0x248c4b982c71d85 0x94463f8905033a 0x5c4908851113e) (w 0x2484428803310da 0x11440a9419d802e 0x16bc31981710c06 0x4860be85d70242)))) (q (q (q (w 0x8aa0b8cc1b113d 0x69e336869f0cba 0x34aa05ec0bd13f9 0x39842688a71078a) (w 0x141c33a892b13fa 0x36c3cc41af87e2 0x1a441c38ddd0dde 0x43c1498427007e)) (q (w 0x54475581a70236 0x69e27f866d02aa 0x12b459e8b15007d 0x44c2ab845b161a) (w 0x74180803d034e 0x19ac2b0868f0a6e 0x9741d580b4807b 0x4a433288a91d96))) (q (q (w 0x544755843901a6 0x18401e89a3096e 0x13fc02f866b121e 0x1a3c44f82510f4e) (w 0x205c26a87170fea 0x232429b85610cda 0xf648d801711d6 0x90412382d90285)) (q (w 0x13fc38b87f5007a 0x19b440b84d513fa 0xb1c1288c7f120a 0x232444f81af1246) (w 0x243c00b88eb1236 0x12dc21c8bc8816b 0x1cc089c079199e 0x1c5c27f87f502a2))))) (q (q (q (q (w 0x45c088811513fa 0x1e9c05a84d50cd6 0x248c34782c7102e 0x944487891b035e) (w 0x5c47588c9113e 0x5c448240b58a6e 0x21b405a819c8223 0x248a05ac19d018e)) (q (w 0x50e27f85070502 0x11c41dd8af7141d 0x24ac15a82b30342 0x50c30c814d04a2) (w 0x227c1288c7f120a 0x317a0a6c01711d6 0x31c0a641718b4a 0x2d60ce886d016a))) (q (q (w 0x5c47585071abd 0x43c14a88a8829b 0x196c3598a2b0bc6 0x18542b085970caa) (w 0x3aac0cf81411d5e 0x264c42880611396 0x60c47586871242 0xb6447a815e8283)) (q (w 0x264c29b814105aa 0x2c9c48286871242 0x232448d88eb1246 0xb3447a8c4a8283) (w 0x1fd40a082d3026e 0x2d407a8817029a 0x5c47589231242 0x11620a0c8c91236)))) (q (q (q (w 0x1e40a2415f9aba 0x53440b407380e6 0x57c21c80730fea 0x141c0a08117022a) (w 0x24844c988511246 0xfc400b88eb0d0e 0xb22039c8c91236 0x1e636b81631cc6)) (q (w 0x214405a80f500e6 0x2412039c0171242 0x4860908141849a 0x264c44f89230a0e) (w 0x214447588c90d0e 0x54a0a2c0171242 0x26f44f68eaf0a22 0x1cc37081450296))) (q (q (w 0x24844c9885110da 0xcc00b88eb0d0e 0x1ce00b892110a2 0x23220a2c4691b55) (w 0x23240a28817149e 0x51600b88eb1236 0x15cc25b81291d95 0x1dc4e48173139e)) (q (w 0x1de33585b71a86 0x52e12382d90591 0x1dc01e81170225 0x1a3c44f853700be) (w 0x205c04484ff0cd6 0x13fc0a881550296 0xb1c0a287f51072 0x246c46480bd01ea)))))) (q (q (q (q (q (w 0xb9c6ee8282807b 0x13344ea80c5088a 0x248c01e88db0852 0x21b4487891b035e) (w 0x1cc05a889f01f2 0xf600b88eb1192 0x2aaa02fc1d91245 0x1b3448285e90b4a)) (q (w 0x1b6c27f814308d2 0x1de00b88eb058e 0x1dc0a080170279 0x23ac464889f00be) (w 0x2d4436803d002e 0x31c039403d80e6 0xc4c132403d807a 0x17e12880f71d62))) (q (q (w 0xfc4283813f0a8d 0x248c48d803d102e 0x395c00b88eb1192 0x23ac49188c91236) (w 0x4dc74d4073802e 0x48203bc7cb02a6 0x236c28389930dc2 0x21b444f88c90102)) (q (w 0x1cc00b88eb1246 0x442039c03d17b6 0x27b4165807901ea 0x1594436801710a2) (w 0x253447586871326 0xf414b86b712e6 0x1cc490801710a2 0x25cc428894d137a)))) (q (q (q (w 0xf414b80171242 0xf45e580730d6e 0x5c49088510066 0x2ba01ec03d1796) (w 0x4ac087407381de 0x5540a888a9011e 0x49c46d40799d3a 0x23e36e82d68103)) (q (w 0x2be01e817f11f1 0x14642ad81691861 0x1fe41378084816b 0xbf405a8ecb1362) (w 0x38c03a40859366 0x24a03ac03d11f2 0x1fc3008031005e 0x19ac09b85e700f2))) (q (q (w 0x35417a88a8805f 0xc608c8151199e 0x13403f800b051d 0xb4c28c855901a2) (w 0x38c01781d30062 0x26c424881190cd6 0x21422b400b825e 0x1d400586951366)) (q (w 0x23e402888db0922 0x205c00b88eb007a 0x23e424889868017 0x26fc2ab402f807a) (w 0x23e424886750546 0x38c4908817007a 0x268c3d3803d11f2 0x23e4071889f04a2))))) (q (q (q (q (w 0xbc0a44031807a 0x248c0718921113e 0xf447c800b0062 0x3244d880128017) (w 0xf447c84910dca 0x5c47580810016 0xbe01f84588017 0x23e40bf8a8711b5)) (q (w 0x2142018c00b007a 0x5c0188921015e 0xc640b89230016 0x60201fc17f10a1) (w 0x242da8b19069e 0x2c1c186e51362 0x5c01e88f90062 0x2c00b803e8013))) (q (q (w 0x65200bc03d11f2 0x205c00b892102fe 0xbe4005803d11f2 0x2401e88f90016) (w 0x99445c82688013 0x296c119889a8017 0xc60688422802f 0x27fa01ec7730219)) (q (w 0x382a01fc6450aba 0x40c56c404d83ce 0x17c428486be80a3 0x1e61c884a680eb) (w 0x1fe004803b1011 0x206004803b11bd 0x216004803b11b1 0x24e1198e6f0f75)))) (q (q (q (w 0x1d2425380291cc9 0x141c26687730efe 0x276c2a48bf917ee 0x241a014c3f1177e) (w 0x1c40540af883e 0x2b0410d40b59032 0x3bdc49b40bd823a 0x61c4e440c7861a)) (q (w 0x3dc0b6846f10aa 0x1e14054807d03b6 0xfc406082510042 0x13045fa40c18012) (w 0x181c2e6874681c7 0x3be38f87b50e42 0x3bc1b3830707fd 0x244a077c7210ee2))) (q (q (w 0x2652087c89900ae 0x28c1354017802e 0x2372051c0091842 0x72c47640198032) (w 0x13602680a28223 0x2fa02bc0571145 0x17ac02640a38622 0xedc0038924809b)) (q (w 0xa8c40740bf88c2 0x1e2c74183448227 0xb1c654411793d2 0x9fc69541218dba) (w 0x192449c80fd0856 0x39c388878f0446 0x29c450f898f023a 0x1fa476f82510cea))))))) (q (q (q (q (q (q (w 0x76c14e40fd9d7a 0x4e466e898f023a 0x49e0048edf078a 0x10c407b8ed50571) (w 0x27242e68179010e 0x4ae33a82511c9e 0x24151826302ed 0x49e1e281270256)) (q (w 0xd7c0498da90965 0x2433a8a710186 0x19e03388ee8127 0x237c47e803b11dd) (w 0x228a061c009003e 0x23b2095c8930046 0x234a097c9250046 0x237209fc0090076))) (q (q (w 0x17ca0a0c0090076 0x2ebc20585f90a06 0x253a0a1c675177e 0x5163c6843306da) (w 0x23ca0a4c03b1121 0x206a0a5c5bd1ad2 0x22820a6c80b0046 0x266407d415f8696)) (q (w 0x2fdc5f2878881f7 0x263a0b1cf011662 0xd0a0b4ca1f03da 0xca413b416d88c6) (w 0x5de12882b31cca 0x17ca0bfc5f517e1 0xc341c580a1011a 0x23600485a1168a)))) (q (q (q (w 0xf9c268823f0685 0x61e2f488ac8307 0x65633a861f13b1 0x86a013c4f1004d) (w 0x11600485ad008a 0x1d045d88721043d 0x35a40228849141e 0x1c45cd8a550a0e)) (q (w 0x1d220cec0090b5a 0x16b40388b9b008a 0x26c4ca419f8012 0xe2c04c805900da) (w 0x1e240cf80090b5a 0x1c45a280a10716 0x26e18680090b5a 0xe141ff8bb906a9))) (q (q (w 0x1d2c3bc830d00e2 0xd1c1518340833f 0xf9c26881830686 0x16b43a48727033e) (w 0x317a0cfc30d0012 0x135424f8327031e 0x47410d8e6509a2 0xc3400485ad00e2)) (q (w 0x2bc46b08170831f 0x65403680988343 0x2841c5809b03c2 0x242d68071168a) (w 0xa641334099861a 0x444470409b84a6 0x44600c88d08143 0x284011805711f9))))) (q (q (q (q (w 0xec45d4057825e 0x1a1c45d41a78012 0x97c47241af917a 0x6ce00f81968363) (w 0x23ca00ac015117d 0x1c00c410f821e 0x6d623280a103a2 0x24343bb87130139)) (q (w 0x93c45e409d8e92 0x23f401688de836f 0x23320ddc023119a 0x237a0dec8bd0046) (w 0x166c02841c1803e 0x134457d40518012 0x238404788ee8387 0x6ee0de81bb0382))) (q (q (w 0x6f6449802d1121 0x70657b864114e1 0xeb40ad83e50659 0x2fdc2a28541156a) (w 0x726379871f0e92 0x2aaa084c4bd0211 0x72e5738c1b1782 0x2ea0e7c02b1141)) (q (w 0x4a05dc80b0546 0x4e37280c906b2 0x326132832704cd 0x12a07cc25101f2) (w 0x9441338265004a 0xfcc0348348804b 0x9c0828cb68097 0x19c4100807308b2)))) (q (q (q (w 0x1a63348487086a 0x141c1438e971259 0x4020e9c89113ea 0x4062468105055e) (w 0x8b20acc15902c5 0xac40c41638af6 0x32dc06b41d5901a 0xcbc0198aca81af)) (q (w 0x41c0088009086a 0x17ac0e58010820f 0x544169818a8397 0x26dc4c1801b0252) (w 0x3c32586570a52 0x8c02a85b50202 0xabc082848d0012 0x1b1c35e8b5280ab))) (q (q (w 0x142428180f10e96 0x14c26781690136 0x4476f880f1ada 0x23c401988d311fe) (w 0x64c24684610396 0xcdc1384129866e 0x40cc809c8317 0x26c225863f0c86)) (q (w 0x131c5198237009a 0x2264230880302f6 0x224419b81930bd6 0x225400480110316) (w 0x602a8129112e 0xfec06e8351088d 0x237c75e818d08c2 0xcc00480110046)))))) (q (q (q (q (q (w 0x447e89090256 0x6004802308c2 0x414427816705c5 0x404192848d1042) (w 0x234a000c0010ce2 0x532026c9070676 0x72c02b81bb19ea 0x24246833708c2)) (q (w 0x73c6f081bc813b 0x64c026809d1006 0x75c016815d064a 0x118400085370056) (w 0x1540c94001866e 0xcdc00480110b52 0x4040b3899a805b 0x19c44108325109e))) (q (q (w 0x4142468599005a 0x2b46dc40018002 0xeac1ce80730a82 0x3c22a8a85097a) (w 0x14bc2948beb11f6 0xac41ba84ff0a3e 0x444838e090cd6 0xb621a81050002)) (q (w 0x1b8422c8e9500ed 0x177c05840558cd2 0x2a9c1ba8655026e 0x9c317852f196e) (w 0x19a449d805509e2 0x421a802d0dc2 0x33c704402d820a 0x440a0890711f6)))) (q (q (q (w 0x3ea02ac1050002 0x36c070817515c6 0xa5c50f89c901b2 0x1fc0be8a4f05b6) (w 0x18641288001034e 0xac40c687070dc2 0x27600880091c12 0x7540be8a070acd)) (q (w 0x13fc04e88d1015b 0x382415882b306ea 0xac0828edf0002 0x4401680550dc2) (w 0x2c609f88f0813b 0xb402a802b013a 0x50447d40558002 0x276243848b0002))) (q (q (w 0x1d1419c83110079 0x36c07081751ade 0x1fc14b8a1f1392 0xac4159817d05b6) (w 0xec60d8e0911aa 0x423081a7027e 0x1b8400480111dbe 0x382415880ac807b)) (q (w 0x1b8401e88f111a2 0x1542458487013a 0x121c016403d8022 0x118401e80570102) (w 0xb600480230002 0x3c4fd83870709 0x1d2c29785290386 0x1c1c15882b306ea))))) (q (q (q (q (w 0x40c68e091cce 0x4476f80090272 0x56a01ec1050cea 0xf440740559b0a) (w 0xe145d340ad94aa 0x3b2c1c3866b08aa 0xdd42978529058a 0x470482b10566)) (q (w 0x4140088edf0272 0x23c2067c0ad086a 0x186405680cf01d2 0x401e813e815b) (w 0x23441c3817e81bb 0x13fc28f82c5156a 0xac415983750e96 0x40c68e090e0e))) (q (q (w 0x4476f80090272 0x3740268101820a 0x1363478619015a 0xe144628055177d) (w 0x1c9c3dc81c313f6 0x23543a486f30e96 0x295401d80a5008a 0x4e400081a7027e)) (q (w 0x1560088edf0012 0x4447385f51555 0x32c1318130814b 0x2e40528b9707f2) (w 0x23c470482b30e8a 0x1544b788d111e6 0x19d4026848b090e 0x4e430c84611dbe)))) (q (q (q (w 0x3322026c011005a 0x14a40618ecb17a2 0x11841ba851f0a5e 0x2b600080090046) (w 0x2b424584870185 0x382407a82b1015b 0xb402689091836 0x44011800108c2)) (q (w 0x31ba016c2510012 0x3c04284f105fa 0xac297852911ee 0xac448e83750cce) (w 0x440008e090396 0x1d2c041404d820a 0x5a404d81a50346 0x11c584803916fe))) (q (q (w 0x4476f854b13c2 0xdd427f80fe8073 0x23c440780390562 0x23fc48389030056) (w 0x1184082804d1182 0x402026c02d0002 0xf60e5803d019e 0x10d43358113014d)) (q (w 0x3f41c083748107 0x4fc46988f10a3e 0x230447f89030106 0x13433a8105007a) (w 0xb4008800108c2 0x22405b8042807b 0x199c0aa85cb0aba 0x4b42c287eb1316))))))))) (q (q (q (q (q (q (q (w 0x13c1ea802109fe 0x69c01d8dd50bd6 0x4140008461010a 0x3824158818d1836) (w 0x2b7a021c0110012 0x754072844709b2 0x2aac2c283090c86 0x44447b8dd50bd6)) (q (w 0x634383804312de 0x122c004801108c2 0x2c2021c09d090e 0x136243848b0002) (w 0x49402a8103152d 0x1c1c09c874b0cea 0x38241598009031a 0x32a027c0111dbe))) (q (q (w 0x23dc5cb85eb0146 0x1d14027896f11a2 0x1c1c1598139014a 0x1340c68e090086) (w 0x3b7c01e848b090e 0x4401685b708c2 0x6a201ec0010012 0x121c0d5837508ea)) (q (w 0x15c09780810cce 0x4004802308c2 0x382407a82b1015a 0xb401e89091836) (w 0x8c000846104a2 0x22016c0090022 0x2fba01ec0010292 0x11ec16681370caa)))) (q (q (q (w 0x912021c6e106ea 0x11640a98417022a 0x293c013800f0fca 0x24ec02184ff0a5e) (w 0x414000888f0dc2 0x9e4018669086a 0x1cc08c81e91509 0x8bc11d87e500c2)) (q (w 0x9c44e85eb1bce 0x228444a803d0cd2 0x8c4518011039e 0x225c000888f0012) (w 0x228a013c105005a 0x240118043949a 0x2272026c027005a 0xdd437282b119ca))) (q (q (w 0x22540eb851f185e 0x8c4518001009a 0x41401688970012 0xb401384c5004e) (w 0x121c01e8894804f 0x9e01680270916 0x1cc0828d0901ad 0x19c424384350402)) (q (w 0xcac317402d804e 0xb4000807e809b 0x9c03d8084809f 0x175202ac02d0002) (w 0x4b4740877f00f2 0x142428186bd145e 0x13c01c80ff0566 0x118446e805507e2))))) (q (q (q (q (w 0x3b7c0d380270af2 0x20401d88d50022 0x240118001005a 0x361409982ee809f) (w 0x50c0a2815b0006 0x1e3c39387c50c92 0x1d243a081cd0ee6 0x15e423080450e8a)) (q (w 0x3b7c0d38251004e 0x19d409c803b11aa 0xb4040804f14aa 0x2400880230002) (w 0x1d040e1821a8007 0xa40ad87210e52 0xc1f880750116 0x13c09c867514aa))) (q (q (w 0x69c01d8edf11aa 0x4401180010102 0xb401385790012 0xac03d88f68007) (w 0xee001802d004e 0x247401bc6e5006d 0x9c338803b11f6 0x112201dc02d0006)) (q (w 0x2064072898f1546 0x194421386611bc6 0x13428f89790462 0x19c404e88fb1a12) (w 0xb40018111004e 0x4244d2404f820a 0x14a430280d302a2 0x15608284610876)))) (q (q (q (w 0x112431f842b0645 0x178c2ea857505ca 0x53a030c667070e 0x24424082bf01aa) (w 0xb14007832b1d3a 0x5cc3f7805500c2 0x263c2b0866706de 0x159c072829f0532)) (q (w 0x13c0158015101a 0x3b7c08781050076 0x423080570222 0x9c33880090022) (w 0x34aa00ac003005a 0x1e3c13f8c810856 0xacc09287450dea 0xdc46c402b81be))) (q (q (w 0xefc56f403791a2 0xee4958b170bb6 0x19c4684804d001d 0x154c01b400f820a) (w 0x9c338802d0006 0x1b9440a404d802a 0x122c28f800f0fbe 0x19c401b8de1009a)) (q (w 0x54001802d004e 0x46c2a78744806f 0xb4c15181510f1e 0x109c14886491012) (w 0x19d42458979001e 0x2354468816b1dbe 0x8c230801111be 0x94433885790012)))))) (q (q (q (q (q (w 0xac01d404d820a 0x19d475e87e901fa 0x23f447988bf1dbe 0x1342bc800108c2) (w 0xc00a8139006e 0x8c0088027005a 0xacc2af402b8012 0x3b7c33a803b1902)) (q (w 0x109c1c38e73029a 0xac2458979001e 0x5409c804d1bc2 0x1184128802d0006) (w 0x19c42bc80090022 0x1a401e4003804e 0x9c0e788a1112a 0x3a4262400f8006))) (q (q (w 0x7ca00ac00f0006 0x122c01384350402 0xc0214015802a 0x8e00780090046) (w 0x8c44a80150989 0x1a2a001c003001e 0x1b842eb800d1276 0x3b2a007c0cd0ac2)) (q (w 0x19ac00d8ca502ca 0x1664243810700c6 0x2b2c58f80cd0ac2 0x400880090006) (w 0x3c64788ca802b 0x22ec2cc8b1f1596 0xc2d68001002a 0x16b444780090022)))) (q (q (q (w 0x2400880010006 0xf4c52e8a128003 0x37e413080b30a66 0x40af801100ba) (w 0x2c6fa40038012 0x18c418989c9131e 0x5604a88ee801f 0x2d242838eb1001d)) (q (w 0x94400480010362 0x2e0a007c0111dbe 0x19cc3e284e11c12 0x2b3c3a084bd0562) (w 0xa7c14c807705b6 0x1b840088edf052e 0x56407d401b82fa 0x382419c82b30e92))) (q (q (w 0x5d45d680af1836 0x272406d80e102e6 0xcc45e801b143e 0x3b7c0d888e91016) (w 0x10fc00788ed0cd2 0x6e00080090022 0x8e00480010169 0x2b1403281ad16fd)) (q (w 0x4b474080170722 0x142428186bd1bce 0x8c01c80ff0566 0x6c01988bd07e2) (w 0x10fc0088edf001e 0x5e00480010362 0x24741368003015d 0x240af8011174a))))) (q (q (q (q (w 0xe492800111da 0x3ae414c83c10625 0x68c6f3401b8022 0x1e1470489e10bfa) (w 0x9e004801107e2 0x16dc5a082e5007d 0x442bc830d14ea 0xe440b6402b8c32)) (q (w 0xac3ce86070c92 0x1bd43e38027038a 0x6c50f80db0dde 0x1e142828501078e) (w 0x19ac00183f101fe 0xcc11e817502f2 0x23b45a4802304ae 0x5c12881b10022))) (q (q (w 0xe000800902be 0x5c00180070029 0x24000815f0022 0x1e24880128007) (w 0x68c0df86bd1d91 0x354c1e086311daa 0x5e41e2808701ee 0x8c12b823d02ea)) (q (w 0x140d88007123a 0x40508b49036a 0x4e004801104a2 0x14642758cf10061) (w 0x259c00382c7135a 0x2fc00ac6dd011e 0x1405084910026 0x24000815f0006)))) (q (q (q (w 0x23141c683488007 0x6440e189fb0ba6 0x56c5df87148027 0x1c9c3dc801300da) (w 0x1143a486f30e96 0xa2009ca550022 0x1d2c393805102b6 0x47200bca550e92)) (q (w 0x4e4009401b82ee 0x5a009c0111dbe 0x4c03a83f10116 0x19d400d8033117a) (w 0x4e421f8edf14aa 0x447280090022 0x117c02380c88027 0x534004401784a2))) (q (q (w 0xfc401087850152 0x4c0338033117a 0x4409c800111ca 0x239c19840138012) (w 0x2ed4139859108e2 0x18c43a282110dde 0x37dc283814b0036 0x14dc09c8edf14aa)) (q (w 0x8600882511692 0x174c10686ad05e5 0x1bdc3c387c113c2 0x36c070821b0626) (w 0x337426a85b304ae 0x4c5a4813903d6 0x1d32011c01104a2 0x8440378e410096))))))) (q (q (q (q (q (q (w 0x39c42a80f703fa 0x4409c82510536 0x86c2688058804f 0x942c8877b0a0a) (w 0x4e401380f9002e 0xdc200bc0210022 0x56c5df86a918e6 0x83438f81b900da)) (q (w 0x27840bc86f70dd6 0x5c0c280971aa6 0x5e00882511692 0xe340c184690a81) (w 0x1e1c3e08a130ba6 0x36c070821b0dee 0x337426a82a30b66 0x2d2409c8023002e))) (q (q (w 0x10fc009801104a2 0x5c06081ea802f 0x10fc00980210022 0xfdc6a981468047) (w 0x1e140c280970372 0x441288b490466 0xa8c0ff40258012 0x5c06080250046)) (q (w 0x10fc00980210022 0x32c409e88fe802f 0x245c01988c30552 0x8400b85bd0b7e) (w 0x4e21f80010026 0x1400380bb11d1 0xcc45e80090026 0x1c0c940178002)))) (q (q (q (w 0xd241f5874c8047 0x1bc0358e410322 0x1924108807d085e 0x1d143a5878f04aa) (w 0x19d476f82510036 0x960088139011a 0x132426e8191022d 0x36c07089c315c6)) (q (w 0x3374151825701b2 0x441288b49004a 0x14248843f0046 0x8e00b80010026) (w 0x1401180071215 0x21a011c0010026 0x337412b80db01c2 0x9e00882511692))) (q (q (w 0x9c0f5808d024d 0xae0088139087e 0x2d5425e84ff1929 0x8c0158b651742) (w 0x400980050922 0x2ac0794023802e 0x1c00a891e8057 0x8c00980050922)) (q (w 0x71a016c0010006 0x1b7404787550796 0xb7c4b385250242 0x5440d40318922) (w 0x1bbc54d40158922 0xdc2e68c24806f 0x1bdc3bc810d060e 0x36406d80e115c6))))) (q (q (q (q (w 0x5466e82a304ae 0x5c5a4843f0062 0x44016802304a2 0x400980050922) (w 0x1b744d540158006 0x5448b8b6516aa 0x142488023005a 0x4e00180010026)) (q (w 0x183c69d84c10335 0x4404c819d032a 0x30ac1388b9b0cea 0x224c44c80050a0e) (w 0xc33a80010026 0x56009889d000e 0x63c3238af7033d 0x5bc4938171042a))) (q (q (w 0x226400180111ca6 0x225c13880051126 0x544518001027a 0x5e009889d0066) (w 0x67c658864515ed 0x1b340c4818f0bd2 0x13fc15e81a1018e 0xcc09e8897002e)) (q (w 0x2264001801104e2 0x5445186db1126 0x40098005113a 0x5c248802a802f) (w 0x227400a88a30db6 0x3b401440158026 0x141c6a880751856 0x70433a8a551736)))) (q (q (q (w 0x1d1a00bc01101c6 0x56c39080ef02ae 0x27f44ed84d109aa 0x8e07183f10022) (w 0x173401b89e91025 0x16cc06d80e1144a 0x200c19a820709aa 0x8c28280e30d1e)) (q (w 0x9c433583a9002e 0x10fc0018899002a 0x4c44980050022 0x209c01740178002) (w 0x2f406c84bd05fa 0x19ac248811d0436 0x26b428c80d08047 0x8c04988a30dba))) (q (q (w 0x9c433583a90fca 0x224c00a80170922 0x10fc00180131132 0x202a001c0110002) (w 0xac416d82970ace 0x5f400680af1c12 0x8b400480110dc2 0x364748001119e)) (q (w 0x4e001800106ba 0x65c0098071001d 0x141ae801f045a 0x4e00480010006) (w 0x724131812309d9 0x104024811f0496 0x1e1c104871b1426 0x3b7c4e18d030e92)))))) (q (q (q (q (q (w 0x378426682191d7a 0x7c47288cf11de 0xd7400280130272 0x2400880010006) (w 0x1c401088de802b 0x7c0028013002a 0x24000800306ba 0x5600080a08027)) (q (w 0x4c29b81b50459 0x5e00080090006 0x24001810b0025 0x61c55a40238002) (w 0x31042da84ff07c6 0x25a445d8a6f0706 0x2400f83b70a6e 0x153a014c6e50002))) (q (q (w 0x36c4e18d6f026a 0x9466e82a304ae 0x23541288b490052 0xd74011807111b2) (w 0x5c00f83b70022 0x2400180010026 0xc00081628027 0xe2435e8622802f)) (q (w 0x112c07886c71602 0x280c2678509053e 0xd74029856701ca 0x233c47280050026) (w 0x24001801f11de 0x320200bc0170002 0x1443c885cd0276 0x8643a4874b13f6)))) (q (q (q (w 0x5c09c8675099a 0x239446788ef1dbe 0x4c1ae801f0022 0x240008003000a) (w 0x237c010800e802f 0x440028017040a 0x4001835d003e 0x42c007c0130012)) (q (w 0x5e00480010006 0x7f412a8c1b0f1d 0x440bc81610043 0x2c1a011c74504a2) (w 0x74720894b1c5e 0x5c00982050c32 0xc004800f0022 0x84075401d81b2))) (q (q (w 0x19d4011898f003a 0x4e400d87450e12 0x5c10288d50032 0x3c1db8edf0026) (w 0x4001835d003e 0xeda00dc0090022 0x6446a801f004e 0x4c0078017040a)) (q (w 0x44000800306ba 0x6c45d401d8012 0x740fc85eb024e 0x5c10288d50032) (w 0xd74009800f076e 0x240088003003e 0xcc0db40038002 0x2400185ad0002))))) (q (q (q (q (w 0x8f2007c43f0022 0xcc2d6800f05fe 0x3e00180110012 0x2b2c007813d05bd) (w 0x16b40008033163e 0x3e00880090006 0xc0198007163d 0x3c00280110012)) (q (w 0x16a400640078002 0x4400080070006 0x78c3ad400d8012 0xbec0c0805f0016) (w 0x18c4758851b0766 0x31845a4805b175a 0x3b7c00682130a0e 0x2bc0d885a90b32))) (q (q (w 0x6cc00880030b46 0x240008007045a 0x27c309400b84a2 0x54109885b175a) (w 0x2bc0af800b000a 0x168c2d48001045a 0x1c00880090006 0x400383a68017)) (q (w 0x1d140628808801b 0x2d243188eb10422 0x3b7c52a850704a2 0x14dc0a581d309fa) (w 0x2c00680070022 0x3c51e88de801f 0x24003801f001a 0x744014400d8016)))) (q (q (w 0x34002810b0326 0x16a42d680010016 0x2400380110006 0x356410180048017) (w 0x10a40e883690cea 0x22f445d88c3119a 0x168c2d485ad035e 0x1c00f80110006)) (q (w 0xd400580010012 0x0 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1.H1 := by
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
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
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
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
  intro h15 h28 h32 h33 h44 h58 h59 h64 h76 h78 h79 h92 h96 h114 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u80 := (R u96 (R u79 (R u76 Z809 76) 79) 96)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u96 (R u92 (R u76 Z1426 76) 92) 96)
  have u90 := (R u96 (R u92 (R u76 Z1432 76) 92) 96)
  have u84 := (R u96 (R u92 (R u76 Z1437 76) 92) 96)
  have u124 := (R u96 (R u92 (R u76 Z1439 76) 92) 96)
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
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2506713 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z3944 u78 78) u90 90),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1109 85),Z2042,Z2838⟩,⟨⟨(R Z270 u5 5),(R Z4044 u90 90),(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1456 21),Z2222,Z3129⟩,⟨⟨(R u76 Z542 76),Z4149,(R u76 Z542 76),(R u76 Z542 76)⟩,(R u114 Z1758 114),Z2383,Z3375⟩,⟨(R (R Z930 u84 84) u90 90),(R u101 Z1898 101),Z2613,Z3647⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3983 u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1166 85),Z2059,Z2875⟩,⟨⟨(R Z375 u136 136),(R Z4063 u91 91),(R Z375 u136 136),(R Z375 u136 136)⟩,Z1518,(R u37 Z2287 37),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨⟨(R (R Z640 u5 5) u15 15),(R Z4165 u124 124),(R (R Z640 u5 5) u15 15),(R (R Z640 u5 5) u15 15)⟩,Z1797,Z2416,Z3470⟩,⟨(R (R Z984 u84 84) u91 91),(R u101 Z1935 101),Z2655,Z3746⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4006,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u96 Z1216 96),Z2126,(R u57 Z2925 57)⟩,⟨⟨(R u1 Z417 1),Z4107,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u96 Z1583 96),Z2332,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z688,Z1831,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3517⟩,⟨(R u21 Z1046 21),(R u37 Z1973 37),(R u37 (R u21 Z2720 21) 37),Z3817⟩⟩,⟨⟨⟨Z141,(R Z4024 u84 84),Z141,Z141⟩,Z1296,Z2170,(R u121 Z2942 121)⟩,⟨⟨Z476,Z4124,Z476,Z476⟩,(R u101 (R u65 Z1703 65) 101),Z2353,(R u96 Z3305 96)⟩,⟨Z830,Z1868,(R u121 (R u114 Z2516 114) 121),Z3606⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2017,Z2795,(R Z3900 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3950 u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1129,Z2046,Z2842⟩,⟨⟨(R u79 Z331 79),(R Z4048 u90 90),(R u79 Z331 79),(R u79 Z331 79)⟩,(R u21 Z1467 21),Z2254,(R u121 Z3143 121)⟩,⟨⟨(R u79 Z551 79),Z4153,(R u79 Z551 79),(R u79 Z551 79)⟩,Z1771,Z2390,Z3415⟩,⟨Z943,(R u37 Z1906 37),(R (R Z2619 u59 59) u179 179),Z3663⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3990,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1170 85),(R u57 Z2067 57),(R (R Z2884 u64 64) u184 184)⟩,⟨⟨Z395,Z4084,Z395,Z395⟩,(R Z1524 u32 32),(R Z2299 u173 173),Z3204⟩,⟨(R u79 Z657 79),Z1801,(R u79 Z2421 79),Z3475⟩,⟨Z995,(R u101 Z1939 101),Z2665,Z3755⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4010,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u96 Z1223 96),(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R u65 Z434 65),(R Z4111 u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u79 Z1595 79),Z2339,Z3259⟩,⟨(R Z696 u142 142),(R (R Z1844 u44 44) u164 164),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3524⟩,⟨(R u21 Z1053 21),(R u101 Z1986 101),(R u101 (R u85 Z2746 85) 101),Z3823⟩⟩,⟨⟨⟨Z154,(R Z4029 u84 84),Z154,Z154⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2188,(R u121 Z2978 121)⟩,⟨⟨(R Z480 u12 12),Z4129,(R Z480 u12 12),(R Z480 u12 12)⟩,Z1725,Z2361,Z3317⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1875 37),(R u114 Z2583 114),Z3611⟩,⟨(R u21 Z1079 21),Z2023,Z2806,Z3906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3955 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1140 21),Z2050,Z2853⟩,⟨⟨(R u79 Z335 79),(R Z4054 u91 91),(R u79 Z335 79),(R u79 Z335 79)⟩,(R u85 Z1490 85),(R u76 Z2262 76),Z3166⟩,⟨⟨(R u92 (R u76 Z599 76) 92),(R Z4157 u124 124),(R u92 (R u76 Z599 76) 92),(R u92 (R u76 Z599 76) 92)⟩,Z1775,(R Z2406 u15 15),Z3425⟩,⟨Z953,(R u37 Z1911 37),Z2643,Z3670⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3995,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1188,(R u57 Z2080 57),Z2906⟩,⟨⟨(R Z403 u80 80),Z4094,(R Z403 u80 80),(R Z403 u80 80)⟩,Z1553,(R u101 Z2311 101),Z3208⟩,⟨Z674,Z1813,(R u79 Z2427 79),Z3493⟩,⟨Z1005,Z1958,(R u114 Z2676 114),Z3767⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4014,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u57 Z1239 57),Z2154,(R u121 Z2933 121)⟩,⟨⟨(R u65 Z446 65),Z4115,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u96 (R u92 Z1637 92) 96),Z2343,Z3263⟩,⟨(R (R u79 Z773 79) u80 80),Z1850,Z2482,Z3547⟩,⟨(R u85 Z1061 85),(R u101 Z1996 101),Z2769,Z3865⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4033 u84 84),(R Z163 u12 12),(R Z163 u12 12)⟩,Z1355,(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z3039 121)⟩,⟨⟨(R u76 Z500 76),Z4134,(R u76 Z500 76),(R u76 Z500 76)⟩,Z1749,Z2372,Z3322⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 (R (R Z1888 u5 5) u33 33) 37),(R u114 Z2590 114),Z3633⟩,⟨(R u21 Z1083 21),Z2028,Z2814,Z3913⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3959 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1144 21),Z2054,Z2859⟩,⟨⟨(R u79 Z346 79),(R Z4059 u91 91),(R u79 Z346 79),(R u79 Z346 79)⟩,Z1506,Z2276,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨⟨(R (R u76 Z613 76) u80 80),Z4161,(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,(R Z1787 u33 33),(R u79 Z2412 79),Z3446⟩,⟨Z959,(R Z1931 u166 166),Z2647,Z3696⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3999,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1195,(R u121 Z2100 121),Z2910⟩,⟨⟨(R u1 Z408 1),Z4102,(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R Z1576 u15 15) u32 32),(R u101 Z2322 101),Z3225⟩,⟨Z683,Z1819,Z2437,Z3501⟩,⟨(R (R Z1014 u28 28) u148 148),(R u37 Z1969 37),Z2700,Z3810⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4018 u84 84) u91 91),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u57 Z1251 57),Z2166,(R u121 Z2937 121)⟩,⟨⟨Z459,Z4120,Z459,Z459⟩,(R u96 (R u92 Z1650 92) 96),Z2347,Z3298⟩,⟨Z792,Z1864,(R Z2486 u80 80),Z3601⟩,⟨(R u85 Z1066 85),(R u101 Z2000 101),(R u114 Z2791 114),Z3871⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z4039 u90 90),(R u76 Z178 76),(R u76 Z178 76)⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2218,(R u57 Z3112 57)⟩,⟨⟨Z532,(R Z4138 u124 124),Z532,Z532⟩,Z1753,(R Z2379 u78 78),Z3328⟩,⟨Z897,(R u101 Z1892 101),Z2594,Z3641⟩,⟨(R u85 Z1105 85),Z2032,Z2829,Z3917⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3945 u78 78) u91 91),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1110 85),Z2043,Z2839⟩,⟨⟨(R Z272 u5 5),(R Z4045 u90 90),(R Z272 u5 5),(R Z272 u5 5)⟩,(R u21 Z1458 21),Z2250,(R u121 Z3132 121)⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4150,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,Z1760,Z2385,Z3384⟩,⟨Z936,(R u101 Z1901 101),(R (R Z2615 u59 59) u179 179),Z3649⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3984 u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1167 85),Z2060,(R (R Z2880 u64 64) u184 184)⟩,⟨⟨(R Z376 u136 136),(R Z4064 u91 91),(R Z376 u136 136),(R Z376 u136 136)⟩,Z1519,(R u37 Z2290 37),Z3197⟩,⟨⟨(R (R Z642 u5 5) u15 15),(R Z4166 u124 124),(R (R Z642 u5 5) u15 15),(R (R Z642 u5 5) u15 15)⟩,Z1798,(R u79 Z2417 79),Z3471⟩,⟨Z990,(R u101 Z1936 101),Z2656,Z3749⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4007,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u96 Z1217 96),Z2135,(R u57 Z2926 57)⟩,⟨⟨(R u1 Z420 1),Z4108,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u96 (R u79 Z1587 79) 96),Z2333,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z689,(R (R Z1839 u44 44) u164 164),(R (R Z2457 u44 44) u176 176),Z3519⟩,⟨(R u21 Z1048 21),(R u37 Z1974 37),(R u101 (R u85 Z2736 85) 101),Z3818⟩⟩,⟨⟨⟨Z147,(R Z4025 u84 84),Z147,Z147⟩,Z1305,Z2181,(R u121 Z2944 121)⟩,⟨⟨Z477,Z4126,Z477,Z477⟩,(R u101 (R u65 Z1704 65) 101),Z2354,(R u96 Z3306 96)⟩,⟨(R u21 (R u1 Z836 1) 21),Z1869,(R u114 Z2577 114),Z3608⟩,⟨Z1076,Z2019,(R u114 Z2796 114),(R Z3901 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3951 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1130 21),Z2047,Z2849⟩,⟨⟨Z332,(R Z4049 u90 90),Z332,Z332⟩,(R Z1470 u157 157),(R u76 Z2256 76),(R u121 Z3144 121)⟩,⟨⟨(R u79 Z556 79),Z4154,(R u79 Z556 79),(R u79 Z556 79)⟩,Z1772,Z2394,Z3417⟩,⟨Z944,(R u37 Z1907 37),Z2626,Z3665⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3992,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1171 85),(R u57 Z2070 57),(R (R Z2885 u64 64) u184 184)⟩,⟨⟨(R Z400 u80 80),Z4086,(R Z400 u80 80),(R Z400 u80 80)⟩,(R u96 Z1530 96),(R u101 Z2304 101),Z3205⟩,⟨(R u79 Z660 79),Z1808,(R u79 Z2424 79),Z3488⟩,⟨Z996,(R u101 Z1940 101),Z2666,Z3756⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4011 u124 124),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u96 Z1228 96),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z2930 121)⟩,⟨⟨(R u65 Z437 65),Z4112,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u79 Z1599 79),Z2340,Z3260⟩,⟨(R u79 Z765 79),Z1845,Z2463,Z3525⟩,⟨(R u21 Z1057 21),(R u101 Z1987 101),Z2753,Z3824⟩⟩,⟨⟨⟨Z157,(R Z4030 u84 84),Z157,Z157⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 (R u114 Z2980 114) 121)⟩,⟨⟨(R Z481 u12 12),(R Z4130 u124 124),(R Z481 u12 12),(R Z481 u12 12)⟩,Z1727,Z2366,Z3318⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1876 37),(R u114 Z2586 114),Z3612⟩,⟨(R u21 Z1080 21),Z2024,Z2811,Z3907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3956 u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1141 21),Z2051,Z2855⟩,⟨⟨Z336,(R Z4055 u91 91),Z336,Z336⟩,(R u85 Z1493 85),(R u76 Z2264 76),Z3167⟩,⟨⟨(R u92 (R u76 Z601 76) 92),Z4158,(R u92 (R u76 Z601 76) 92),(R u92 (R u76 Z601 76) 92)⟩,Z1782,(R Z2408 u15 15),Z3427⟩,⟨Z954,(R u37 Z1912 37),Z2644,Z3689⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3996,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1189,(R Z2086 u33 33),Z2907⟩,⟨⟨(R Z404 u80 80),Z4096,(R Z404 u80 80),(R Z404 u80 80)⟩,Z1566,(R u101 Z2316 101),Z3209⟩,⟨Z677,Z1814,(R u79 Z2428 79),Z3495⟩,⟨(R (R Z1010 u28 28) u148 148),(R u37 Z1959 37),Z2679,Z3769⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4015,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u57 Z1242 57),Z2155,(R u121 Z2934 121)⟩,⟨⟨(R u65 Z449 65),Z4117,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u96 (R u92 Z1639 92) 96),Z2344,Z3292⟩,⟨(R (R u79 Z774 79) u80 80),Z1851,(R Z2483 u80 80),Z3551⟩,⟨(R u85 Z1062 85),(R u101 Z1997 101),(R Z2776 u50 50),Z3866⟩⟩,⟨⟨⟨(R u76 Z172 76),(R (R Z4034 u90 90) u91 91),(R u76 Z172 76),(R u76 Z172 76)⟩,Z1358,(R (R Z2196 u59 59) u171 171),Z3105⟩,⟨⟨(R (R Z510 u78 78) u90 90),Z4135,(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,(R u114 Z1750 114),Z2376,Z3323⟩,⟨Z883,(R u101 Z1889 101),(R u114 Z2591 114),Z3635⟩,⟨(R u21 Z1084 21),Z2029,Z2815,Z3914⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3960 u78 78),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1154 u151 151),Z2056,Z2860⟩,⟨⟨(R Z349 u69 69),(R Z4060 u91 91),(R Z349 u69 69),(R Z349 u69 69)⟩,Z1507,(R u37 Z2278 37),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨⟨Z618,(R Z4162 u124 124),Z618,Z618⟩,(R Z1788 u33 33),Z2413,Z3447⟩,⟨Z962,(R u101 Z1932 101),Z2652,Z3701⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4000,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1201,(R u121 Z2102 121),Z2911⟩,⟨⟨(R u1 Z411 1),Z4103,(R u1 Z411 1),(R u1 Z411 1)⟩,(R (R Z1577 u15 15) u32 32),Z2325,Z3227⟩,⟨Z684,Z1821,Z2439,Z3503⟩,⟨(R (R Z1015 u28 28) u148 148),(R u37 Z1970 37),(R u37 (R u21 Z2710 21) 37),Z3813⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4021 u84 84),(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R Z1282 u90 90) u91 91),Z2167,(R u121 Z2938 121)⟩,⟨⟨Z465,(R Z4121 u124 124),Z465,Z465⟩,(R u96 (R Z1656 u80 80) 96),Z2348,(R u96 Z3299 96)⟩,⟨(R (R (R Z798 u12 12) u15 15) u32 32),Z1865,(R Z2487 u80 80),Z3602⟩,⟨(R u85 Z1068 85),Z2009,(R u114 Z2792 114),Z3872⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z4040 u90 90),(R u76 Z182 76),(R u76 Z182 76)⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2219,(R u57 Z3117 57)⟩,⟨⟨(R (R Z533 u12 12) u15 15),Z4139,(R (R Z533 u12 12) u15 15),(R (R Z533 u12 12) u15 15)⟩,(R u114 Z1754 114),(R Z2380 u78 78),Z3351⟩,⟨(R Z906 u50 50),(R u101 Z1894 101),Z2606,Z3642⟩,⟨(R u85 Z1106 85),Z2033,Z2830,(R Z3941 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3948 u78 78),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1111 85),Z2044,Z2840⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R Z4046 u90 90),(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,(R u21 Z1461 21),Z2251,(R u121 Z3137 121)⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4151 u124 124),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,Z1765,Z2387,Z3385⟩,⟨Z941,(R u101 (R Z1904 u69 69) 101),(R (R Z2616 u59 59) u179 179),Z3651⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3985 u91 91),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1168 85),Z2061,(R (R Z2881 u64 64) u184 184)⟩,⟨⟨(R Z377 u136 136),Z4080,(R Z377 u136 136),(R Z377 u136 136)⟩,Z1520,(R u37 Z2291 37),Z3198⟩,⟨⟨(R (R Z644 u5 5) u15 15),Z4167,(R (R Z644 u5 5) u15 15),(R (R Z644 u5 5) u15 15)⟩,Z1799,(R u79 Z2418 79),Z3472⟩,⟨Z992,(R u101 Z1937 101),Z2657,Z3752⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4008,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1218,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u57 Z2927 57)⟩,⟨⟨(R u1 Z421 1),Z4109,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u96 Z1588 96),Z2335,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z690,(R (R Z1842 u44 44) u164 164),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3521⟩,⟨(R u21 Z1050 21),(R Z1983 u167 167),(R u101 (R u85 Z2742 85) 101),Z3820⟩⟩,⟨⟨⟨Z151,(R Z4027 u84 84),Z151,Z151⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2183,(R u121 Z2945 121)⟩,⟨⟨Z478,Z4127,Z478,Z478⟩,Z1712,Z2356,(R u96 Z3310 96)⟩,⟨(R u21 (R u1 Z842 1) 21),Z1870,(R u114 Z2579 114),Z3609⟩,⟨(R u21 Z1077 21),Z2020,(R u114 Z2797 114),(R Z3902 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3952 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1131 21),Z2048,Z2850⟩,⟨⟨Z333,(R Z4052 u91 91),Z333,Z333⟩,(R u85 Z1475 85),(R u76 Z2258 76),Z3155⟩,⟨⟨(R u76 Z593 76),Z4155,(R u76 Z593 76),(R u76 Z593 76)⟩,Z1773,Z2399,Z3420⟩,⟨Z945,(R u37 Z1908 37),Z2641,Z3666⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3993,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1180,(R u57 Z2074 57),Z2888⟩,⟨⟨(R Z401 u80 80),Z4090,(R Z401 u80 80),(R Z401 u80 80)⟩,(R u96 Z1541 96),(R u101 Z2307 101),Z3206⟩,⟨(R (R Z669 u69 69) u78 78),Z1809,Z2425,Z3489⟩,⟨Z1001,(R u101 Z1941 101),Z2667,Z3757⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4012 u124 124),(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1231 u84 84),Z2144,(R u121 Z2931 121)⟩,⟨⟨(R u65 Z440 65),Z4113,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u96 (R u92 Z1633 92) 96),Z2341,Z3261⟩,⟨(R (R u79 Z771 79) u80 80),Z1848,Z2472,Z3545⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1988 101),Z2767,Z3825⟩⟩,⟨⟨⟨Z160,(R (R Z4031 u84 84) u124 124),Z160,Z160⟩,Z1352,(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z3036 121)⟩,⟨⟨(R Z483 u12 12),Z4131,(R Z483 u12 12),(R Z483 u12 12)⟩,(R (R Z1735 u33 33) u50 50),Z2367,Z3319⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1879 37),(R u114 Z2588 114),Z3613⟩,⟨(R u21 Z1081 21),Z2025,Z2812,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3957 u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1142 21),Z2052,Z2856⟩,⟨⟨(R u79 Z343 79),(R Z4056 u91 91),(R u79 Z343 79),(R u79 Z343 79)⟩,Z1496,(R u76 Z2267 76),Z3168⟩,⟨⟨(R u92 (R u76 Z605 76) 92),Z4159,(R u92 (R u76 Z605 76) 92),(R u92 (R u76 Z605 76) 92)⟩,Z1784,Z2409,Z3430⟩,⟨Z956,(R u37 Z1913 37),Z2645,Z3690⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3997,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1192,(R u121 Z2093 121),Z2908⟩,⟨⟨(R Z405 u80 80),(R Z4098 u124 124),(R Z405 u80 80),(R Z405 u80 80)⟩,Z1571,(R u101 Z2317 101),Z3210⟩,⟨Z678,Z1817,Z2429,Z3496⟩,⟨(R (R Z1011 u28 28) u148 148),(R u37 Z1960 37),(R u114 Z2685 114),Z3773⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4016,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u57 Z1245 57),Z2164,(R u121 Z2935 121)⟩,⟨⟨(R u65 Z450 65),Z4118,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u96 (R u92 Z1643 92) 96),Z2345,Z3293⟩,⟨(R (R u79 Z775 79) u80 80),Z1858,(R Z2484 u80 80),Z3598⟩,⟨(R u85 Z1064 85),(R u101 Z1998 101),(R Z2778 u50 50),Z3868⟩⟩,⟨⟨⟨Z174,(R Z4037 u90 90),Z174,Z174⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2213,(R u57 Z3106 57)⟩,⟨⟨Z512,Z4136,Z512,Z512⟩,Z1751,(R Z2377 u78 78),Z3325⟩,⟨Z894,(R u101 Z1890 101),(R u114 Z2592 114),Z3637⟩,⟨(R u21 Z1085 21),Z2030,Z2823,(R Z3915 u124 124)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3981 u84 84),Z35,Z35⟩,(R u85 Z1156 85),Z2057,Z2862⟩,⟨⟨Z370,(R Z4061 u91 91),Z370,Z370⟩,Z1510,(R u37 Z2281 37),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨⟨Z624,Z4163,Z624,Z624⟩,(R Z1791 u33 33),Z2414,Z3449⟩,⟨Z981,(R u101 Z1933 101),Z2653,Z3703⟩⟩,⟨⟨⟨Z87,Z4003,Z87,Z87⟩,(R Z1203 u32 32),(R u121 Z2106 121),(R u57 Z2923 57)⟩,⟨⟨(R u1 Z414 1),Z4104,(R u1 Z414 1),(R u1 Z414 1)⟩,(R (R Z1578 u15 15) u32 32),Z2329,Z3231⟩,⟨Z685,Z1822,Z2444,Z3505⟩,⟨(R u21 Z1044 21),(R u37 Z1971 37),(R u37 (R u21 Z2716 21) 37),Z3814⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4022 u84 84),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1293,Z2168,(R u121 Z2939 121)⟩,⟨⟨Z466,Z4122,Z466,Z466⟩,(R u101 (R u65 Z1692 65) 101),Z2349,(R u96 Z3300 96)⟩,⟨(R (R (R Z800 u12 12) u15 15) u32 32),Z1866,Z2488,Z3603⟩,⟨(R u85 Z1069 85),Z2011,Z2793,(R Z3896 u78 78)⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z4041 u90 90),(R u76 Z185 76),(R u76 Z185 76)⟩,(R u21 Z1449 21),Z2220,(R u57 Z3118 57)⟩,⟨⟨(R (R Z534 u12 12) u15 15),Z4140,(R (R Z534 u12 12) u15 15),(R (R Z534 u12 12) u15 15)⟩,(R u114 Z1755 114),(R Z2381 u78 78),Z3352⟩,⟨(R Z908 u50 50),(R u101 Z1895 101),Z2607,Z3644⟩,⟨(R u85 Z1107 85),Z2034,Z2832,(R Z3942 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),(R Z3949 u78 78),(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,(R u85 Z1112 85),Z2045,Z2841⟩,⟨⟨(R (R Z326 u5 5) u15 15),(R (R Z4047 u90 90) u124 124),(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R u21 Z1462 21),(R u76 Z2253 76),(R u121 Z3138 121)⟩,⟨⟨(R u76 Z547 76),Z4152,(R u76 Z547 76),(R u76 Z547 76)⟩,Z1770,Z2388,Z3412⟩,⟨Z942,Z1905,(R (R Z2618 u59 59) u179 179),Z3661⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3986 u91 91),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1169 85),Z2064,(R Z2882 u184 184)⟩,⟨⟨Z386,Z4082,Z386,Z386⟩,(R Z1521 u32 32),(R u37 Z2296 37),Z3199⟩,⟨(R u79 Z656 79),Z1800,Z2420,Z3473⟩,⟨Z993,(R u101 Z1938 101),Z2664,Z3754⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4009,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u96 Z1222 96),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u57 Z2928 57)⟩,⟨⟨(R Z429 u137 137),Z4110,(R Z429 u137 137),(R Z429 u137 137)⟩,(R u96 (R u79 Z1589 79) 96),Z2336,Z3258⟩,⟨(R Z695 u142 142),(R (R Z1843 u44 44) u164 164),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3522⟩,⟨(R u21 Z1052 21),(R u101 Z1985 101),(R u101 (R u85 Z2745 85) 101),Z3821⟩⟩,⟨⟨⟨Z153,(R Z4028 u84 84),Z153,Z153⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2185,(R u121 (R u114 Z2977 114) 121)⟩,⟨⟨Z479,Z4128,Z479,Z479⟩,Z1723,Z2358,(R Z3311 u124 124)⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1873 37),(R u114 Z2580 114),Z3610⟩,⟨(R u21 Z1078 21),Z2022,Z2803,Z3905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3954 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1133 21),Z2049,Z2852⟩,⟨⟨(R u79 Z334 79),(R Z4053 u91 91),(R u79 Z334 79),(R u79 Z334 79)⟩,(R u85 Z1487 85),Z2260,Z3158⟩,⟨⟨(R u92 (R u76 Z594 76) 92),(R Z4156 u124 124),(R u92 (R u76 Z594 76) 92),(R u92 (R u76 Z594 76) 92)⟩,Z1774,(R Z2404 u15 15),Z3424⟩,⟨Z946,(R u37 Z1910 37),Z2642,Z3668⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3994,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1182,(R u57 Z2076 57),Z2889⟩,⟨⟨Z402,Z4093,Z402,Z402⟩,(R (R Z1551 u78 78) u90 90),(R u101 Z2310 101),Z3207⟩,⟨Z672,Z1811,(R u79 Z2426 79),Z3491⟩,⟨Z1002,Z1957,(R u114 Z2674 114),Z3765⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4013,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1235,Z2150,(R u121 Z2932 121)⟩,⟨⟨(R u65 Z443 65),Z4114,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u96 Z1636 96),Z2342,Z3262⟩,⟨(R (R u79 Z772 79) u80 80),Z1849,Z2475,Z3546⟩,⟨(R u85 Z1060 85),(R u101 Z1995 101),Z2768,Z3854⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4032 u84 84),(R Z162 u12 12),(R Z162 u12 12)⟩,Z1353,(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z3037 121)⟩,⟨⟨(R u76 Z489 76),Z4132,(R u76 Z489 76),(R u76 Z489 76)⟩,(R (R Z1737 u33 33) u50 50),Z2369,Z3321⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z1885 37),(R u114 Z2589 114),Z3632⟩,⟨(R u21 Z1082 21),Z2026,Z2813,Z3909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z3958 u78 78) u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1143 21),Z2053,Z2858⟩,⟨⟨(R u79 Z344 79),(R Z4058 u91 91),(R u79 Z344 79),(R u79 Z344 79)⟩,Z1500,(R Z2270 u124 124),Z3178⟩,⟨⟨(R u92 (R u76 Z611 76) 92),Z4160,(R u92 (R u76 Z611 76) 92),(R u92 (R u76 Z611 76) 92)⟩,Z1785,Z2411,Z3445⟩,⟨Z957,(R u37 Z1914 37),Z2646,Z3694⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3998,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1194,(R u121 Z2096 121),Z2909⟩,⟨⟨Z406,Z4100,Z406,Z406⟩,(R (R Z1574 u15 15) u32 32),(R u101 Z2320 101),Z3211⟩,⟨Z681,Z1818,Z2435,Z3500⟩,⟨(R (R Z1013 u28 28) u148 148),(R u37 Z1961 37),(R (R Z2698 u84 84) u124 124),Z3774⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4017 u84 84) u90 90),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u57 Z1248 57),Z2165,(R u121 Z2936 121)⟩,⟨⟨Z455,Z4119,Z455,Z455⟩,(R u96 (R u92 Z1645 92) 96),Z2346,(R u96 Z3294 96)⟩,⟨(R u79 Z776 79),Z1861,(R Z2485 u80 80),Z3599⟩,⟨(R u85 Z1065 85),(R u101 Z1999 101),(R u114 Z2790 114),Z3870⟩⟩,⟨⟨⟨(R u76 Z176 76),(R Z4038 u90 90),(R u76 Z176 76),(R u76 Z176 76)⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2217,(R u57 Z3111 57)⟩,⟨⟨Z528,Z4137,Z528,Z528⟩,(R u114 Z1752 114),(R Z2378 u78 78),Z3327⟩,⟨Z895,(R u101 Z1891 101),(R u114 Z2593 114),Z3639⟩,⟨(R u85 Z1103 85),Z2031,Z2824,Z3916⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z3982 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1159 85),Z2058,Z2863⟩,⟨⟨(R Z374 u136 136),(R (R Z4062 u91 91) u124 124),(R Z374 u136 136),(R Z374 u136 136)⟩,Z1517,(R u37 Z2284 37),(R (R Z3183 u58 58) u190 190)⟩,⟨⟨(R (R Z639 u5 5) u15 15),Z4164,(R (R Z639 u5 5) u15 15),(R (R Z639 u5 5) u15 15)⟩,Z1796,(R u79 Z2415 79),Z3469⟩,⟨(R (R Z983 u84 84) u91 91),(R u101 Z1934 101),Z2654,Z3742⟩⟩,⟨⟨⟨Z88,Z4004,Z88,Z88⟩,(R Z1206 u32 32),Z2117,(R u57 Z2924 57)⟩,⟨⟨(R u1 Z415 1),Z4105,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u96 (R u79 Z1582 79) 96),Z2330,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z687,Z1825,Z2450,Z3506⟩,⟨(R u21 Z1045 21),(R u37 Z1972 37),(R u37 (R u21 Z2719 21) 37),Z3816⟩⟩,⟨⟨⟨Z139,(R Z4023 u84 84),Z139,Z139⟩,Z1294,Z2169,(R u121 Z2940 121)⟩,⟨⟨Z469,Z4123,Z469,Z469⟩,(R u101 (R u65 Z1698 65) 101),Z2351,Z3304⟩,⟨(R (R (R Z802 u12 12) u15 15) u32 32),Z1867,(R (R Z2511 u33 33) u50 50),Z3604⟩,⟨(R u85 Z1073 85),Z2016,Z2794,Z3899⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4043 u90 90),(R Z190 u84 84),(R Z190 u84 84)⟩,(R u21 Z1452 21),Z2221,(R u57 Z3124 57)⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4148,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,Z1756,Z2382,Z3372⟩,⟨(R u114 Z928 114),(R u101 Z1896 101),Z2610,Z3645⟩,⟨(R u85 Z1108 85),Z2035,Z2837,(R (R Z3943 u78 78) u84 84)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
