import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1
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
private def s2614024 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359079) (lf 57349) (lf 57349)) (lf 319523) (lf 56630687948871) (lf 2056427)) (node (node (lf 84122371432581) (lf 10200834072) (lf 84122371432581) (lf 84122371432581)) (lf 1433773) (lf 14966972615) (lf 3080313)) (node (node (lf 15944596496389) (lf 117659824472116) (lf 15944596496389) (lf 15944596496389)) (lf 3959857203) (lf 136903762043033) (lf 17249050873)) (node (lf 720660063086346376) (lf 139100906021045) (lf 14967087321) (lf 3178801))) (node (node (node (lf 2483101701) (lf 3506545) (lf 2483101701) (lf 2483101701)) (lf 12148088997) (lf 180325276237832) (lf 69826438291535)) (node (node (lf 112710479126669) (lf 92369446043676) (lf 112710479126669) (lf 112710479126669)) (lf 7315365933) (lf 6107619411) (lf 8255135803)) (node (node (lf 99516339626131) (lf 16643981379) (lf 99516339626131) (lf 99516339626131)) (lf 11363464594523139899412) (lf 14832853147) (lf 3514795)) (node (lf 1286173) (lf 1432213954964701230) (lf 1153043565163249824) (lf 3309885))) (node (node (node (lf 1105927) (lf 3342715) (lf 1105927) (lf 1105927)) (lf 15503532199) (lf 5436448837) (lf 202317387923504)) (node (node (lf 26939175854089) (lf 1597475) (lf 26939175854089) (lf 26939175854089)) (lf 7449485359) (lf 1531274456545656852) (lf 1711436585126035516)) (node (node (lf 7822230218758660702340) (lf 136353804124246) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 135252682260630) (lf 16980353243) (lf 3490073)) (node (lf 8117414155484147122316) (lf 104466222547104) (lf 129757942939812) (lf 3162443))) (node (node (node (lf 13355901063) (lf 85771570872336) (lf 13355901063) (lf 13355901063)) (lf 97318121808009) (lf 15906480269) (lf 1859763)) (node (node (lf 10134659219) (lf 17046683683) (lf 10134659219) (lf 10134659219)) (lf 1450033) (lf 1540282755446259734) (lf 141304358985919)) (node (node (lf 14429659287) (lf 139654889193596) (lf 14429659287) (lf 14429659287)) (lf 16845856923) (lf 1826911) (lf 3211559)) (node (lf 2214830097) (lf 5704884293) (lf 9076843046387410583718) (lf 3473751)))) (node (node (node (node (lf 1106053) (lf 3506535) (lf 1106053) (lf 1106053)) (lf 1368227) (lf 118211393151111) (lf 7315497005)) (node (node (lf 684626317392527492) (lf 10201096216) (lf 684626317392527492) (lf 684626317392527492)) (lf 1532079) (lf 16040714383) (lf 141303956185305)) (node (node (lf 46730922074117) (lf 136351522422836) (lf 46730922074117) (lf 46730922074117)) (lf 12550840499) (lf 16711884953) (lf 3162371)) (node (lf 972865490711134344) (lf 16980091061) (lf 14967054497) (lf 3309875))) (node (node (node (lf 4630814725) (lf 3252619) (lf 4630814725) (lf 4630814725)) (lf 12148056197) (lf 12175328519692063703106) (lf 140203773452463)) (node (node (lf 112711552966797) (lf 116558702215196) (lf 112711552966797) (lf 112711552966797)) (lf 11879686285) (lf 14295916691) (lf 16980598971)) (node (node (lf 99516339658901) (lf 17046683715) (lf 99516339658901) (lf 99516339658901)) (lf 103366241173652) (lf 9224371956933029675162) (lf 3244303)) (node (lf 51131384569877) (lf 2089151) (lf 1859683) (lf 3178821))) (node (node (node (lf 4764852231) (lf 3441021) (lf 4764852231) (lf 4764852231)) (lf 15503515783) (lf 7315497029) (lf 811091)) (node (node (lf 114910844559497) (lf 14228414548) (lf 114910844559497) (lf 114910844559497)) (lf 7449600047) (lf 121510599237781) (lf 1153060609606910172)) (node (node (lf 1677910035) (lf 15772467302) (lf 1677910035) (lf 1677910035)) (lf 4094124083) (lf 139103053766813) (lf 3391773)) (node (lf 2214780943) (lf 140750240481440) (lf 1612349146651181094) (lf 3293515))) (node (node (node (lf 1677795335) (lf 98965710602256) (lf 1677795335) (lf 1677795335)) (lf 1044931881915957412) (lf 6376005711) (lf 16712130791)) (node (node (lf 10403111059) (lf 13087604776) (lf 10403111059) (lf 10403111059)) (lf 26941055115281) (lf 122609976533143) (lf 140203773386943)) (node (lf 1253401) (lf 68723570860085) (lf 69825364418639) (lf 3375401)) (node (lf 88521223381137) (lf 14295867589) (lf 15638257833) (lf 3391835)))) (node (node (node (node (lf 1204359) (lf 3285391) (lf 1204359) (lf 1204359)) (lf 29140078370853) (lf 1035941177349128326) (lf 15906480301)) (node (node (lf 756688309946753156) (lf 126454038577176) (lf 756688309946753156) (lf 756688309946753156)) (lf 1053944579064430754) (lf 663569) (lf 136905708339416)) (node (node (lf 46732801187861) (lf 14228676692) (lf 46732801187861) (lf 46732801187861)) (lf 1482805) (lf 6241869907) (lf 3252619)) (node (lf 3959660571) (lf 103915996946589) (lf 14832836769) (lf 3473717))) (node (node (node (lf 13221568645) (lf 3449251) (lf 13221568645) (lf 13221568645)) (lf 56628003282983) (lf 1925325) (lf 7449976913)) (node (node (lf 918828892453707908) (lf 15771861020) (lf 918828892453707908) (lf 918828892453707908)) (lf 15906218149) (lf 1744981) (lf 2072701)) (node (node (lf 117110136316053) (lf 14227955796) (lf 117110136316053) (lf 117110136316053)) (lf 12819259543) (lf 68725718605853) (lf 3358995)) (node (lf 85837127663781805736230924) (lf 12819341473) (lf 15906709701) (lf 3211591))) (node (node (node (lf 9597689991) (lf 3359103) (lf 9597689991) (lf 9597689991)) (lf 1333091880732508196) (lf 14832771277) (lf 2056439)) (node (node (lf 7674638256168252850312) (lf 15436374118) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 16040468655) (lf 990909030104334484) (lf 1153060608667254972)) (node (node (lf 47830433718279) (lf 16643981419) (lf 47830433718279) (lf 47830433718279)) (lf 8254873627) (lf 16980353229) (lf 3244321)) (node (lf 4228079639) (lf 581699) (lf 13208364209366475784230) (lf 3375445))) (node (node (node (lf 2751537157) (lf 117657408552976) (lf 2751537157) (lf 2751537157)) (lf 1044931881915941000) (lf 5302181903) (lf 17114783959)) (node (node (lf 7748434236364146507923) (lf 11275165736) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11879702697) (lf 9076770979996205891734) (lf 9445881521099197104318)) (node (lf 1261025489527685140) (lf 68723570810909) (lf 14967070935) (lf 3522857)) (node (lf 10805813393) (lf 954875284410613892) (lf 1925227) (lf 3293533)))) (node (node (node (node (lf 1597587) (lf 3408241) (lf 1597587) (lf 1597587)) (lf 99517413531813) (lf 5436399625) (lf 7449927759)) (node (node (lf 9887797121271134789636) (lf 138548666662936) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 7315267629) (lf 1728595) (lf 8389615707)) (node (node (lf 83418980840616371454885892) (lf 15436636262) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 33538661720085) (lf 8255135771) (lf 3326211)) (node (lf 102265051635858) (lf 9298010295745849426076) (lf 14564335777) (lf 3522875))) (node (node (node (lf 11074183301) (lf 3187075) (lf 11074183301) (lf 11074183301)) (lf 11745435815) (lf 1794243) (lf 202317522370640)) (node (node (lf 113809185431687) (lf 11274616867) (lf 113809185431687) (lf 113809185431687)) (lf 1433647) (lf 51132995510293) (lf 1711436586065690716)) (node (node (lf 117110136283269) (lf 139652204838996) (lf 117110136283269) (lf 117110136283269)) (lf 104465551376534) (lf 68725718491165) (lf 3293463)) (node (lf 6936696433977169445004) (lf 17248542881) (lf 129757943185604) (lf 3424585))) (node (node (node (lf 10134610055) (lf 3473791) (lf 10134610055) (lf 10134610055)) (lf 97318121824421) (lf 15906480325) (lf 2056419)) (node (node (lf 3422724115) (lf 16643981347) (lf 3422724115) (lf 3422724115)) (lf 12819226767) (lf 52232641372183) (lf 1720444884832075838)) (node (node (lf 10268893331) (lf 17046683755) (lf 10268893331) (lf 10268893331)) (lf 16845873339) (lf 121510330736797) (lf 3227941)) (node (lf 10551816850932691550222) (lf 1630403) (lf 128108608413863) (lf 3539285))) (node (node (node (lf 2751668233) (lf 136349106503696) (lf 2751668233) (lf 2751668233)) (lf 483375) (lf 14027448519) (lf 2023639)) (node (node (lf 46730922074131) (lf 139649252048936) (lf 46730922074131) (lf 46730922074131)) (lf 11879686289) (lf 136903762043093) (lf 17249067261)) (node (lf 88520954929301) (lf 12685107381) (lf 17114587343) (lf 3260715)) (node (lf 1319065) (lf 5302181895) (lf 1007723) (lf 3162467))))) (node (node (node (node (node (lf 155653) (lf 3408231) (lf 155653) (lf 155653)) (lf 417827) (lf 56630687883271) (lf 1941613)) (node (node (lf 92918464454789) (lf 10939990040) (lf 92918464454789) (lf 92918464454789)) (lf 1417379) (lf 16040714439) (lf 3080313)) (node (node (lf 29139004497941) (lf 126455917625396) (lf 29139004497941) (lf 29139004497941)) (lf 3557187603) (lf 16711885013) (lf 17249050873)) (node (lf 7969714099905612644488) (lf 139100906021021) (lf 14967087265) (lf 3211569))) (node (node (node (lf 4630585349) (lf 3539313) (lf 4630585349) (lf 4630585349)) (lf 11342749829) (lf 180325276221448) (lf 69826438291503)) (node (node (lf 112711552868493) (lf 98966515908636) (lf 112711552868493) (lf 112711552868493)) (lf 90673421238059478307602444) (lf 5839151123) (lf 114248139091603012690067514)) (node (node (lf 117108525670547) (lf 16644595832) (lf 117108525670547) (lf 117108525670547)) (lf 1387141674136010772) (lf 16846151899) (lf 3547567)) (node (lf 51129237069845) (lf 1564859) (lf 1153043565163184288) (lf 3244351))) (node (node (node (lf 1543577607) (lf 3375485) (lf 1543577607) (lf 1543577607)) (lf 127004935774343) (lf 6241787981) (lf 1007715)) (node (node (lf 82209907429028706310520840) (lf 1335363) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 4228243495) (lf 119311307530389) (lf 139105067180253)) (node (node (lf 7822230220957683957892) (lf 138552827412566) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1107989973884518550) (lf 14832853149) (lf 3522841)) (node (lf 8117414157133615890572) (lf 140750240579760) (lf 1892455) (lf 3195211))) (node (node (node (lf 13356032135) (lf 9663963152) (lf 13356032135) (lf 13356032135)) (lf 128104984289445) (lf 8707854109071898083468) (lf 1728691)) (node (node (lf 10403094675) (lf 17046986878) (lf 10403094675) (lf 10403094675)) (lf 26941189333009) (lf 122610110881991) (lf 141304358887615)) (node (lf 14429642899) (lf 9224227824150620029082) (lf 69825364451415) (lf 3227943)) (node (lf 2214797329) (lf 5167947781) (lf 9076870068535266164902) (lf 3490135)))) (node (node (node (node (lf 1204357) (lf 3539303) (lf 1204357) (lf 1204357)) (lf 1466531) (lf 127007486173319) (lf 13429788191944845393964)) (node (node (lf 756683911430455428) (lf 13087473688) (lf 756683911430455428) (lf 756683911430455428)) (lf 1925295) (lf 1712209) (lf 1153058410315186392)) (node (node (lf 46732801155093) (lf 138550545711156) (lf 46732801155093) (lf 46732801155093)) (lf 12148170899) (lf 1117012018962530456) (lf 3187075)) (node (lf 972865490711117960) (lf 12684992669) (lf 17248805025) (lf 3375413))) (node (node (node (lf 9463472261) (lf 3375481) (lf 9463472261) (lf 9463472261)) (lf 6641602578041397330052) (lf 1695949) (lf 131407143362735)) (node (node (lf 774704907479523460) (lf 117658213859356) (lf 774704907479523460) (lf 774704907479523460)) (lf 15906250925) (lf 14698602707) (lf 17114816731)) (node (node (lf 117108525703317) (lf 17047249022) (lf 117108525703317) (lf 117108525703317)) (lf 99517749035156) (lf 1810525) (lf 3457297)) (node (lf 85835946946058649289785356) (lf 17114325167) (lf 13060772241828601151522) (lf 3227973))) (node (node (node (lf 2617434119) (lf 3473789) (lf 2617434119) (lf 2617434119)) (lf 8486285992611741450374) (lf 5167947789) (lf 811059)) (node (node (lf 6493974569610265067656) (lf 14362001443) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 11879702695) (lf 990910679573217476) (lf 1153060609606910140)) (node (node (lf 47830433718291) (lf 136354877866086) (lf 47830433718291) (lf 47830433718291)) (lf 8254890043) (lf 14832804045) (lf 3490077)) (node (lf 4228128791) (lf 140750106263712) (lf 13208364209366475784230) (lf 3342667))) (node (node (node (lf 2751537159) (lf 9664225296) (lf 2751537159) (lf 2751537159)) (lf 8560081976655523119240) (lf 7449747535) (lf 16712130775)) (node (node (lf 14161207443) (lf 116559507521576) (lf 14161207443) (lf 14161207443)) (lf 3288703017) (lf 9076798002144061571270) (lf 9445881521099734106334)) (node (lf 13745439023113) (lf 68723570860061) (lf 6376054863) (lf 3408169)) (node (lf 10805813401) (lf 117111747289221) (lf 136904835915945) (lf 3440987)))) (node (node (node (node (lf 1335431) (lf 3309935) (lf 1335431) (lf 1335431)) (lf 29139809902597) (lf 1035945575395639430) (lf 1135037413930401964)) (node (node (lf 24740957921293) (lf 10201423896) (lf 24740957921293) (lf 24740957921293)) (lf 1417261) (lf 14027448465) (lf 140754200363224)) (node (node (lf 46732801122309) (lf 14362001475) (lf 46732801122309) (lf 46732801122309)) (lf 33538661834789) (lf 8255152219) (lf 3260675)) (node (lf 6107144219) (lf 139100905971885) (lf 17248788689) (lf 3506485))) (node (node (node (lf 10000375941) (lf 3473785) (lf 10000375941) (lf 10000375941)) (lf 56627600613383) (lf 1695939) (lf 7449976881)) (node (node (lf 1140973575) (lf 136349911810076) (lf 1140973575) (lf 1140973575)) (lf 15906349229) (lf 51132995625029) (lf 68727732019293)) (node (node (lf 99516339626117) (lf 15772319828) (lf 99516339626117) (lf 99516339626117)) (lf 12819161239) (lf 68725718556749) (lf 3490067)) (node (lf 88521223348365) (lf 17248542909) (lf 15906709669) (lf 3227975))) (node (node (node (lf 10134560903) (lf 3383707) (lf 10134560903) (lf 10134560903)) (lf 1333088032240467976) (lf 15906513101) (lf 2023651)) (node (node (lf 7674638256168252833928) (lf 1925155) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12819226791) (lf 990910679573102740) (lf 2089087)) (node (node (lf 5838659603) (lf 16644923512) (lf 5838659603) (lf 5838659603)) (lf 94905178124558541550665754) (lf 14832738461) (lf 3326241)) (node (lf 6375563287) (lf 680003) (lf 131407277777095) (lf 3391829))) (node (node (node (lf 22541666230281) (lf 126453501706256) (lf 22541666230281) (lf 22541666230281)) (lf 385069) (lf 7449862223) (lf 2089207)) (node (node (lf 1220629) (lf 15771959336) (lf 1220629) (lf 1220629)) (lf 11879702673) (lf 9076798002144061472918) (lf 9445881518900173848766)) (node (lf 1261021641035644936) (lf 68723570745373) (lf 17114587355) (lf 3162411)) (node (lf 1319069) (lf 1630279) (lf 893035) (lf 3342685)))) (node (node (node (node (lf 873787397950718084) (lf 3441009) (lf 873787397950718084) (lf 873787397950718084)) (lf 95119098552453) (lf 5436383241) (lf 7449927727)) (node (node (lf 86321394720901) (lf 139648178307096) (lf 86321394720901) (lf 86321394720901)) (lf 4094009381) (lf 5839167571) (lf 8389615675)) (node (node (lf 86321931657363) (lf 1925187) (lf 86321931657363) (lf 86321931657363)) (lf 1387141674136125476) (lf 104576584825608357357961242) (lf 3350935)) (node (lf 119857237680274) (lf 1564735) (lf 17248755873) (lf 3178813))) (node (node (node (lf 13221666949) (lf 3219847) (lf 13221666949) (lf 13221666949)) (lf 96218610196615) (lf 1925339) (lf 202317522370608)) (node (node (lf 113811198713999) (lf 11275624488) (lf 113811198713999) (lf 113811198713999)) (lf 3288719399) (lf 1531274456545771588) (lf 1711436586065690684)) (node (node (lf 6641530511650192507012) (lf 126458199326806) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 135252682358950) (lf 12839352759550854397980) (lf 3375385)) (node (lf 8117288054694580748428) (lf 12685025441) (lf 129757943185572) (lf 3457353))) (node (node (node (lf 11208351879) (lf 3506559) (lf 11208351879) (lf 11208351879)) (lf 128104447402149) (lf 13758931085) (lf 2056403)) (node (node (lf 3422740499) (lf 16644333688) (lf 3422740499) (lf 3422740499)) (lf 16040583343) (lf 1540282755446358086) (lf 1720444884831944766)) (node (node (lf 118207768879251) (lf 17047576702) (lf 118207768879251) (lf 118207768879251)) (lf 12819325083) (lf 139103053717661) (lf 3260709)) (node (lf 10551960982613844508686) (lf 1728707) (lf 131407143297191) (lf 3359063))) (node (node (node (lf 84122371432583) (lf 138548129792016) (lf 84122371432583) (lf 84122371432583)) (lf 876591) (lf 14966989007) (lf 2039929)) (node (node (lf 29139004465171) (lf 12080144436) (lf 29139004465171) (lf 29139004465171)) (lf 11879653521) (lf 119311441764505) (lf 17249067257)) (node (lf 119307280507029) (lf 12685107357) (lf 140202699612375) (lf 3309867)) (node (lf 1319057) (lf 6912925767) (lf 1941739) (lf 3228003))))) (node (node (node (node (node (lf 155655) (lf 3424615) (lf 155655) (lf 155655)) (lf 811043) (lf 98531217821735768159698950) (lf 8389501005)) (node (node (lf 92919001325701) (lf 92369177608216) (lf 92919001325701) (lf 92919001325701)) (lf 1532077) (lf 13893165199) (lf 3080313)) (node (node (lf 46731190542357) (lf 12080472116) (lf 46731190542357) (lf 46731190542357)) (lf 11289668610479358230546) (lf 14564368537) (lf 2105597)) (node (lf 972865490711134356) (lf 12685058221) (lf 14967054545) (lf 3227955))) (node (node (node (lf 2483200005) (lf 3359091) (lf 2483200005) (lf 2483200005)) (lf 12148121765) (lf 647245) (lf 110621361574202983892762670)) (node (node (lf 112710479093893) (lf 10469531676) (lf 112710479093893) (lf 112710479093893)) (lf 11879686309) (lf 14430150867) (lf 17114833147)) (node (node (lf 117110136283283) (lf 16912449603) (lf 117110136283283) (lf 117110136283283)) (lf 103915996881045) (lf 14967070875) (lf 3383707)) (node (lf 33537319477269) (lf 17114325179) (lf 1153043564894748832) (lf 3350935))) (node (node (node (lf 2617319431) (lf 3391869) (lf 2617319431) (lf 2617319431)) (lf 15503581351) (lf 7315529805) (lf 1007699)) (node (node (lf 82209907429036952849072136) (lf 1597603) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 3154436111) (lf 117112149942421) (lf 139105067180221)) (node (node (lf 7822230220957885309060) (lf 139652339056726) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 1531963) (lf 139103053766869) (lf 3244315)) (node (lf 2214813719) (lf 140750240579744) (lf 61029808136231) (lf 3244363))) (node (node (node (lf 1122313) (lf 10939924496) (lf 1122313) (lf 1122313)) (lf 128104984289417) (lf 1695823) (lf 1126035161941164210)) (node (node (lf 12013707411) (lf 98967321215016) (lf 12013707411) (lf 12013707411)) (lf 3288719401) (lf 119311441649815) (lf 141304358756543)) (node (lf 14429642887) (lf 1548349) (lf 6376087639) (lf 3309863)) (node (lf 18143888220177) (lf 5704818693) (lf 9076870067985174806694) (lf 3539287)))) (node (node (node (node (lf 1335429) (lf 3309933) (lf 1335429) (lf 1335429)) (lf 1859747) (lf 127008023044231) (lf 16980484301)) (node (node (lf 756688309476966532) (lf 116558433779736) (lf 756688309476966532) (lf 756688309476966532)) (lf 1532067) (lf 663631) (lf 140754200477928)) (node (node (lf 29139004465157) (lf 139650057355316) (lf 29139004465157) (lf 29139004465157)) (lf 1532083) (lf 1794139) (lf 3195139)) (node (lf 1269787) (lf 16980091053) (lf 14832836817) (lf 3391797))) (node (node (node (lf 10000343173) (lf 3408249) (lf 10000343173) (lf 10000343173)) (lf 1368103) (lf 1679555) (lf 1076488969238724782)) (node (node (lf 918828891648401540) (lf 126454307012636) (lf 918828891648401540) (lf 918828891648401540)) (lf 12684992677) (lf 14430134419) (lf 17114816699)) (node (node (lf 99516071190661) (lf 117661971955796) (lf 99516071190661) (lf 99516071190661)) (lf 846776247694688404) (lf 68725718605909) (lf 3490065)) (node (lf 85837127537679366701088780) (lf 17114325167) (lf 1892579) (lf 3293509))) (node (node (node (lf 4764917767) (lf 3506557) (lf 4764917767) (lf 4764917767)) (lf 1384489) (lf 7315628109) (lf 679987)) (node (node (lf 7674566190327676371080) (lf 14362632278) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12819243183) (lf 990910679573217428) (lf 1153060609606779068)) (node (node (lf 1677910023) (lf 138553901154406) (lf 1677910023) (lf 1677910023)) (lf 4228341811) (lf 16980353237) (lf 3522845)) (node (lf 6375612439) (lf 1597507) (lf 1612345298024710182) (lf 3359055))) (node (node (node (lf 22541666164741) (lf 13087408144) (lf 22541666164741) (lf 22541666164741)) (lf 1044928033423917192) (lf 6375989319) (lf 2040055)) (node (node (lf 12013756563) (lf 117659019165736) (lf 12013756563) (lf 12013756563)) (lf 3288670225) (lf 8191327264458147414166) (lf 9445881521099734106302)) (node (lf 10330320810210796666888) (lf 33538661785629) (lf 8523604055) (lf 3457321)) (node (lf 10805813401) (lf 13758931077) (lf 16712016041) (lf 3178845)))) (node (node (node (node (lf 1597575) (lf 3342703) (lf 1597575) (lf 1597575)) (lf 10773096719422698307588) (lf 5436399685) (lf 1957999)) (node (node (lf 42333143965709) (lf 15771828248) (lf 42333143965709) (lf 42333143965709)) (lf 3288703013) (lf 14027432081) (lf 2056315)) (node (node (lf 83417800140907063963435012) (lf 14362894422) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 33538661834773) (lf 6241869851) (lf 3293443)) (node (lf 10404369013426366930962) (lf 139100905971869) (lf 14832771233) (lf 3522869))) (node (node (node (lf 11074117765) (lf 3506553) (lf 11074117765) (lf 11074117765)) (lf 10846892702916925472774) (lf 1794255) (lf 7449747505)) (node (node (lf 9961593105863934074886) (lf 138548935098396) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 15906218125) (lf 51132995624981) (lf 68727731888189)) (node (node (lf 117108525670533) (lf 136353669906516) (lf 117108525670533) (lf 117108525670533)) (lf 16577454231) (lf 51132995575837) (lf 3178773)) (node (lf 121506840682645) (lf 12819243169) (lf 15637979301) (lf 3375433))) (node (node (node (lf 11208302727) (lf 3408255) (lf 11208302727) (lf 11208302727)) (lf 1333091880732508168) (lf 14027432077) (lf 2023635)) (node (node (lf 1204243) (lf 1335403) (lf 1204243) (lf 1204243)) (lf 11745419407) (lf 1761367) (lf 69826438225983)) (node (node (lf 5838659591) (lf 16912449643) (lf 5838659591) (lf 5838659591)) (lf 12819341499) (lf 16980353181) (lf 3178789)) (node (lf 6375858203) (lf 811075) (lf 131407277777063) (lf 3424597))) (node (node (node (lf 1677860873) (lf 9664552976) (lf 1677860873) (lf 1677860873)) (lf 483373) (lf 7449731087) (lf 16577781975)) (node (node (lf 15944596496403) (lf 136350717116456) (lf 15944596496403) (lf 15944596496403)) (lf 11879686313) (lf 9076798001593970114710) (lf 9408965512754617893054)) (node (lf 1261025489527685128) (lf 11658617006051033448476) (lf 14967038159) (lf 3195179)) (node (lf 10805780625) (lf 5839118407) (lf 909419) (lf 3318163)))) (node (node (node (node (lf 1089541) (lf 3457393) (lf 1089541) (lf 1089541)) (lf 11611218085) (lf 180325276237892) (lf 8523735119)) (node (node (lf 112709673787525) (lf 10469269532) (lf 112709673787525) (lf 112709673787525)) (lf 3020201997) (lf 6107603027) (lf 8523833435)) (node (node (lf 99516071190675) (lf 1597547) (lf 99516071190675) (lf 99516071190675)) (lf 1387141674136125460) (lf 14967087323) (lf 3416479)) (node (lf 119859250954395) (lf 8523341883) (lf 1153043565163249872) (lf 3244349))) (node (node (node (lf 13221798021) (lf 3277179) (lf 13221798021) (lf 13221798021)) (lf 127005338443943) (lf 1053962173398220994) (lf 1657385143260282928)) (node (node (lf 113261375774854) (lf 12080021539) (lf 113261375774854) (lf 113261375774854)) (lf 4228259887) (lf 1531274456545771540) (lf 1711436586065559612)) (node (node (lf 7822122132367603810436) (lf 14362173526) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 135252682358934) (lf 12839492372788972978204) (lf 3408153)) (node (lf 8117414157133615939732) (lf 17248526513) (lf 127558517031076) (lf 3490121))) (node (node (node (lf 13355835527) (lf 3539327) (lf 13355835527) (lf 13355835527)) (lf 97318121824393) (lf 15906611405) (lf 2056371)) (node (node (lf 5570224147) (lf 16912449571) (lf 5570224147) (lf 5570224147)) (lf 16040452239) (lf 1540282755446358038) (lf 1720444884026638398)) (node (node (lf 10268893319) (lf 138555109113976) (lf 10268893319) (lf 10268893319)) (lf 16845889723) (lf 139103053652125) (lf 3309861)) (node (lf 1318945) (lf 1859779) (lf 9076870068535266394310) (lf 3408215))) (node (node (node (lf 92918464454791) (lf 139647641436176) (lf 92918464454791) (lf 92918464454791)) (lf 876603) (lf 16040730831) (lf 3080313)) (node (node (lf 46731190509587) (lf 13087703092) (lf 46731190509587) (lf 46731190509587)) (lf 797232803100295312) (lf 16711885015) (lf 17249067257)) (node (lf 88520954929289) (lf 16980091067) (lf 140202699579599) (lf 3326251)) (node (lf 1335331) (lf 5839052807) (lf 1958123) (lf 3309923))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3457383) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1351843) (lf 127008023109831) (lf 8389500973)) (node (node (lf 92919001391241) (lf 98966247473176) (lf 92919001391241) (lf 92919001391241)) (lf 1925293) (lf 16040845519) (lf 3080313)) (node (node (lf 29138736029701) (lf 15772057652) (lf 29138736029701) (lf 29138736029701)) (lf 1482931) (lf 136903762026649) (lf 2105593)) (node (lf 972861642219094152) (lf 12685058205) (lf 17248805081) (lf 3277107))) (node (node (node (lf 4630683653) (lf 3391859) (lf 4630683653) (lf 4630683653)) (lf 11611185285) (lf 876635) (lf 140203773452495)) (node (node (lf 112711552835717) (lf 13087506460) (lf 112711552835717) (lf 112711552835717)) (lf 12685025453) (lf 14698586323) (lf 16980599003)) (node (node (lf 86321931657349) (lf 16913031292) (lf 86321931657349) (lf 86321931657349)) (lf 103366241173668) (lf 14698569883) (lf 3244301)) (node (lf 51131384602653) (lf 1564847) (lf 1153042465383121056) (lf 3547567))) (node (node (node (lf 4764803079) (lf 3416479) (lf 4764803079) (lf 4764803079)) (lf 127005338427527) (lf 6241755205) (lf 1007667)) (node (node (lf 82209907429036952849055752) (lf 14227767331) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 7449468967) (lf 121510599237829) (lf 139104127525053)) (node (node (lf 1237015) (lf 15435915366) (lf 1237015) (lf 1237015)) (lf 4228358203) (lf 121510733455517) (lf 3326235)) (node (lf 6375612443) (lf 1153025970829394080) (lf 1612349146651181126) (lf 3260747))) (node (node (node (lf 22541666164743) (lf 92368640737296) (lf 22541666164743) (lf 22541666164743)) (lf 792726454291169416) (lf 5436465223) (lf 17114800375)) (node (node (lf 14161191059) (lf 11274838056) (lf 14161191059) (lf 14161191059)) (lf 3288719377) (lf 118211661586583) (lf 140204578824383)) (node (lf 963853893275631750) (lf 33539064504349) (lf 8523604059) (lf 3326247)) (node (lf 1297054836503805968) (lf 11953868503918561476612) (lf 16712016103) (lf 3359067)))) (node (node (node (node (lf 1597573) (lf 3342701) (lf 1597573) (lf 1597573)) (lf 1351717) (lf 963883583311200390) (lf 16980484269)) (node (node (lf 756688309946753158) (lf 117657945423896) (lf 756688309946753158) (lf 756688309946753158)) (lf 1925307) (lf 663629) (lf 140754200477912)) (node (node (lf 46731190509573) (lf 14227767363) (lf 46731190509573) (lf 46731190509573)) (lf 1466515) (lf 6376104027) (lf 3227907)) (node (lf 1946378259) (lf 16980091037) (lf 17248788697) (lf 3424565))) (node (node (node (lf 11074084997) (lf 3424633) (lf 11074084997) (lf 11074084997)) (lf 25841275035655) (lf 1794253) (lf 1144045712696787118)) (node (node (lf 918828892453732493) (lf 10469859356) (lf 918828892453732493) (lf 918828892453732493)) (lf 11611185293) (lf 8043744303020015894674) (lf 9372081034554964132026)) (node (node (lf 117108257235077) (lf 126458065109076) (lf 117108257235077) (lf 117108257235077)) (lf 103366241058964) (lf 51133398294557) (lf 3522833)) (node (lf 85837127663781805736280084) (lf 12819341489) (lf 15235326117) (lf 3342661))) (node (node (node (lf 4765048839) (lf 3539325) (lf 4765048839) (lf 4765048839)) (lf 26940786663461) (lf 14027432133) (lf 1666398938913718322)) (node (node (lf 7674638256168252850316) (lf 15435874339) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 11879702671) (lf 972894631594852500) (lf 1139548160517701820)) (node (node (lf 5838675991) (lf 139653412798566) (lf 5838675991) (lf 5838675991)) (lf 8254906427) (lf 14832803997) (lf 3522847)) (node (lf 6375858209) (lf 565315) (lf 1612349146650951718) (lf 3457359))) (node (node (node (lf 1677795333) (lf 116557896908816) (lf 1677795333) (lf 1677795333)) (lf 1044931881915957384) (lf 7449731143) (lf 17114783975)) (node (node (lf 14161240211) (lf 126455112319016) (lf 14161240211) (lf 14161240211)) (lf 11215841098488869093392) (lf 9076798002144061571222) (lf 9445881521099733975230)) (node (lf 10330320810210796666888) (lf 68723570810925) (lf 8523604047) (lf 3506473)) (node (lf 10805813393) (lf 14295801989) (lf 136355080093864) (lf 3277149)))) (node (node (node (node (lf 1335443) (lf 3375473) (lf 1335443) (lf 1335443)) (lf 10773132750418740527108) (lf 4765294601) (lf 8523735143)) (node (node (lf 9887797112474236461060) (lf 136349643374616) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 4094042157) (lf 114912791199888) (lf 8523849851)) (node (node (lf 83418980732527781374738436) (lf 15435874371) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 29140480991253) (lf 6376087635) (lf 3318163)) (node (lf 120409073868947) (lf 139100905906333) (lf 17248755921) (lf 3391803))) (node (node (node (lf 13221601413) (lf 3539321) (lf 13221601413) (lf 13221601413)) (lf 10847144907794593103878) (lf 1925327) (lf 7315529777)) (node (node (lf 96216999387271) (lf 139648446742556) (lf 96216999387271) (lf 96216999387271)) (lf 8707709976289488437388) (lf 46734814781461) (lf 68726792364093)) (node (node (lf 117110136348821) (lf 138552693194836) (lf 117110136348821) (lf 117110136348821)) (lf 16577257623) (lf 68725718556701) (lf 3277077)) (node (lf 103914386137229) (lf 17248542897) (lf 15906414757) (lf 3408201))) (node (node (node (lf 13355786375) (lf 3441023) (lf 13355786375) (lf 13355786375)) (lf 1333091880732491784) (lf 14832738501) (lf 2023603)) (node (node (lf 1543675923) (lf 1925283) (lf 1543675923) (lf 1543675923)) (lf 16040452263) (lf 52232641470535) (lf 1720444884832075870)) (node (node (lf 10256777027746147745798) (lf 16913358972) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 12685107355) (lf 139103053717709) (lf 3195173)) (node (lf 6375858199) (lf 1614019) (lf 135805324288167) (lf 3490133))) (node (node (node (lf 2751602697) (lf 15771762704) (lf 2751602697) (lf 2751602697)) (lf 876589) (lf 100949364644900102929432590) (lf 2023655)) (node (node (lf 29138736029715) (lf 138549740404776) (lf 29138736029715) (lf 29138736029715)) (lf 97318390276241) (lf 14564384981) (lf 17249067261)) (node (lf 1261025489527668744) (lf 11658900734477227884572) (lf 17114587351) (lf 3244331)) (node (lf 10805780625) (lf 6912860231) (lf 876643) (lf 3514795)))) (node (node (node (node (lf 1409359877) (lf 3482023) (lf 1409359877) (lf 1409359877)) (lf 99517145063557) (lf 180324605132808) (lf 8523735087)) (node (node (lf 95118293082253) (lf 10940022812) (lf 95118293082253) (lf 95118293082253)) (lf 7315234853) (lf 5704933395) (lf 8523833403)) (node (node (lf 117108257235091) (lf 1925315) (lf 117108257235091) (lf 117108257235091)) (lf 1387137825643986964) (lf 14832853203) (lf 3449251)) (node (lf 119859250946194) (lf 8523341871) (lf 999920078052524192) (lf 3277117))) (node (node (node (lf 7231862348606289805445) (lf 3309947) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 11342766215) (lf 1679437) (lf 202317522141232)) (node (node (lf 1187857) (lf 12080930868) (lf 1187857) (lf 1187857)) (lf 3288719375) (lf 1531270608053633044) (lf 14020088513050138345532)) (node (node (lf 7822230220957885309074) (lf 15772336214) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 135251876954262) (lf 14832853205) (lf 3473689)) (node (lf 8117414157133615939724) (lf 17248428193) (lf 129757540286628) (lf 3539273))) (node (node (node (lf 11208417415) (lf 83572547584016) (lf 11208417415) (lf 11208417415)) (lf 128104984289447) (lf 14832738445) (lf 1859795)) (node (node (lf 82814444134824463330082835) (lf 16912769148) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 8781505959783715618958) (lf 1540278906820018198) (lf 14093884496544365527102)) (node (node (lf 118207768879239) (lf 139654620758136) (lf 118207768879239) (lf 118207768879239)) (lf 12550824091) (lf 9298154428528259072156) (lf 3326245)) (node (lf 2214830105) (lf 1613893) (lf 9076870068535266394278) (lf 3424599))) (node (node (node (lf 92919001325703) (lf 85772107743256) (lf 92919001325703) (lf 92919001325703)) (lf 10994736881380318609442) (lf 14027448463) (lf 3080313)) (node (node (lf 46732801122323) (lf 116560312827956) (lf 46732801122323) (lf 46732801122323)) (lf 1466419) (lf 14564384921) (lf 2105599)) (node (lf 119307280507017) (lf 103916399665309) (lf 1144036915530088654) (lf 3522861)) (node (lf 303139) (lf 6912794631) (lf 1925347) (lf 3342691))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x136a351c5f90d45 0x195c1a0496387f6 0xc1c19e43398672 0x4cc10f832e8683) (w 0x259e34b86da92cb 0x6e24b4c49b09b9 0x12ea4b5c2ad055e 0xa424b6c6b90c8a)) (q (w 0x1b6a1d2c3a50756 0x1bfc2d3496f8c8a 0x1c943ed84e092e3 0x2b24b9c1750e76) (w 0x42c18e497588b6 0x25e61c3832892ef 0x25ee338857d09d5 0x21124bec8530fb5))) (q (q (w 0x9741e0497f908e 0x195c33085de84bb 0x260e30b86d89303 0x1baa4c2c6730dd5) (w 0x67a4c3c6550cb6 0x26260dd81c306ae 0x13744c5c97d0e75 0x263e32684dc931b)) (q (w 0x12f24c8c6a50d91 0x19c427749938936 0x265e4298850932b 0x13b6276865509e5) (w 0x1ae4279c97f1031 0x40c18e49998c72 0x2676110826c9337 0x20aa3a4c8470e91)))) (q (q (q (w 0x267e340885110a6 0x268635286f90d99 0x1f424d1c1310999 0x25824d2c7db10a6) (w 0x26824d3c6fd0e06 0x226444d89a98712 0x1c94412864e9357 0x26b637f85a0904b)) (q (w 0x1bdc35283930d99 0x26c6418878e935f 0x269c4ae86f912bd 0x201c40f87e0934f) (w 0x26d642387d29367 0x26de38f882f0d01 0x1f52392c7250f15 0x191436b49b99062))) (q (q (w 0x1b2a4dec4db1377 0x195c19449bf8d4a 0x270e17a82909383 0x1a4240bc853102d) (w 0x1c5c39c49c58cda 0x1ce6390874a8e2f 0x1d2e48681311271 0x20d24e3c8471031)) (q (w 0x1f224e4c6810e42 0x9fc214877b0fea 0x2736335868e9397 0x1a3a4e7c23f067d) (w 0xc2c19449d18cda 0x11d44de49d3824a 0x864197447188e2 0x27561c486cc88eb))))) (q (q (q (q (w 0x1df613f871b0ef9 0x275e3c688471059 0x129426649d98d02 0x2776339833c93b7) (w 0xf124efc30f0679 0x1aa414849e18752 0x27962ad84cc93c7 0x1e324f3c2a50521)) (q (w 0x248c00d49e9908e 0x1fdc3c9492391b6 0x178a4f6c7d713d7 0x8e419c45e38cee) (w 0x27c63fb87d693df 0x9b24f9c58b0d99 0x20ba4fac2070412 0x26d441649f79062))) (q (q (w 0x27ee34084bf13f3 0x214c40049fd8936 0x1954331833e93ff 0x280e35385289403) (w 0x12fa502c673067d 0x1dec13f4a078c9a 0x2826333868e8ef7 0x18fc40bc81710a1)) (q (w 0x19f2506c6dd1417 0x19e419f4a0f93f2 0x284e104820b1423 0x24ac0ae81590035) (w 0x7ac1c783ca942b 0x26c64d88848942f 0x16ea50cc8311091 0x114c2dc4a1b8c06)))) (q (q (q (w 0x211c3b54a1d889e 0x49c0c54a1f8f1a 0x288e326831c9443 0x1f7a512c20f0b75) (w 0x136c42b87df9062 0x28a641887b8944f 0x1c3a515c07710bd 0x1c3bb8a2d9052)) (q (w 0x1c2c3d483e6945f 0x184a518c4290f82 0x28ce2dc85bd0562 0x184c15582b104e1) (w 0x28d61c9829084e3 0x28d251bc52b09a1 0x28b43e24a358702 0x28ca516c429000e))) (q (q (w 0xc1c1954a3987de 0x28f630185b89477 0x28fe3e988470f6d 0xc9a520c3650651) (w 0x29161488a43844a 0xe0e1c183970521 0x1c621cbc2d50179 0xc3433247198e36)) (q (w 0x291e4be88428e37 0x1b6a3f1c7f70fc5 0xa42524c39b0d2a 0x1a5c35c4a4b861a) (w 0x293e32484be949b 0x1a32528c6a70cc9 0x212435c4a538cd2 0x295625e87d50e3e)))))) (q (q (q (q (q (w 0x264a52bc49b09b5 0x1ab41484a598216 0x29763fb87bc94b7 0x228a3a1c7230e85) (w 0x26e44244a5f820a 0x1af432284bc94c3 0x1c8442487d714c7 0x1c863c787930e3e)) (q (w 0x1c3e388870f000d 0x193438f87d50979 0x1c8435e831d1092 0xb4c16583c28e23) (w 0xc7c32684bc8e3f 0xb4c16583c68f1f 0x1f5e22486b88fab 0x8241228a4b0679))) (q (q (w 0x299e183832694cb 0xa423b8c7230ee1 0x1e420f423d847a 0xf041cd86d894d3) (w 0x1c8e391879494d7 0xf023cac2fb01a5 0x28bc13f4a6d85f6 0x29be1128a66945f)) (q (w 0x191c538c7210639 0x1dde3bb827e94e7 0x29d625e86450d71 0xa423e2c7c50851) (w 0xdfc1484a7786f2 0x207c40e437f8722 0x1e34423873c903b 0x1f4c503831e94f3)))) (q (q (q (w 0xca23e9c71d0f1a 0xab41944a7b8072 0x29fe085831e94fb 0x1cfc3ddc81f0f75) (w 0x297e0858a5e9503 0x219a541c60f0d9d 0x1a32542c07900ea 0x16ea543c6690e06)) (q (w 0x191c36d4a898c1e 0x2a364da873c9517 0x1c263858709000d 0x1db2385c38514cd) (w 0x2a3e39f876d903e 0xf02548c07902ed 0x1bb2549c2e106ca 0x51c2704a958752))) (q (q (w 0x2a661cd8340952f 0x5c252dc60114b5 0x29fa54dc4bd151a 0xd8a54ec1ff0406) (w 0x1a943764a9f861a 0x2a8e0a781709543 0xf642074aa583ba 0x2a9e0378176881f)) (q (w 0x16e2554c52b0999 0xfbc2de4aab8bf6 0x2abe0838176955b 0x33a558c06501a1) (w 0x191c35e4ab3813e 0x1e344228ab5863a 0x27ac18e471d8e3a 0x9642dd478d8e82))))) (q (q (q (q (w 0x2ade540817493d7 0x199255cc3ef09a5 0x2af62548abb861e 0x2ad255fc6470639) (w 0x1a42560c84d0f26 0x2040664ac38a0e 0x2b1e4298768958b 0x29c61b8811114e1)) (q (w 0xc82564c0f30979 0x129427747218e42 0x2b3629586b89597 0xd7e1b0835f0cc9) (w 0xd86303836f0d75 0x137a567c09b1589 0xe1453b4ad1828e 0x2b4e114832a94ef))) (q (q (w 0x18ea56ac0eb095d 0xb9456bc6d7102e 0x11642dd4ad98c3e 0xf7c2694adb8b7a) (w 0x29c629b8a7095bb 0x2b7e1b885370e21 0x264c570ca610d79 0x2b8e1b881110a6e)) (q (w 0x5da572c4f90d21 0x2b9e03c8255151e 0x1b7a574c07904a9 0xa42575c5c70c86) (w 0x1992576ca7714de 0x10ec2ff891f15aa 0x4c0b34ad58c02 0x7740694aef802e)))) (q (q (q (w 0xfec2b684e095e3 0x2bd632485c695e7 0xbcc53b4af789be 0x264a57cc3c9078a) (w 0x2bf60828afb8a6e 0x1b2c1e2860f0749 0xe9257fc6a50712 0x2c061e283cb05f2)) (q (w 0xc9a4e6c4fd1399 0xaac365865d054a 0x2c1624884209607 0x1a5c29b8ae10979) (w 0x2c1e30b86d695c3 0x272a584c5370979 0xa420c8c1910326 0x282c36b4193844a))) (q (q (w 0x2c2e41888569417 0x1782586c5030d1d 0x2c3e33485e70b5a 0x2c46005800902cd) (w 0xa42589c09f0385 0xa9c17e4b158c52 0x2c5e1e483c505a2 0x273258cca3f0845)) (q (w 0x15d42754b1b8e0e 0xa9c1bd8290963b 0xe6258fc3c9078a 0x299a590c3c903e6) (w 0x2c8e1838a7b94f6 0x2c96255857109d5 0x19e40b184ad09e1 0x2ca60b18922964f))))))) (q (q (q (q (q (q (w 0x2cae1e582a5065d 0x19e41d485770ddd 0x13d42c484f0965b 0x1af434b895e965f) (w 0x15b44af4b318dfe 0x1f6e56387da9667 0x2cd64b489a50979 0x2cde1c4895714ed)) (q (w 0xa4259cc5e70d19 0x16fa59dc37b0716 0x26cc26f4b3d87be 0x19a459c4b3f8b9e) (w 0x1084540816e9673 0xe8c1d38aec9503 0xe8c0c94aed8676 0x184031833e8327))) (q (q (w 0x38401c89229683 0x2d0e183832914ce 0x70a5a2c4830c5d 0x188c4e54b47855e) (w 0x16b42ef46238c42 0x2d2e418881a9693 0xcf45a6c2d30495 0x6225a7c6631402)) (q (w 0x2d045a64b5180aa 0x584278833f067a 0x264c4d284de969b 0xcaa4d2c49b07f6) (w 0x2d4e096818b005e 0xf241e583a71675 0x2d5e0fd85a296ab 0x1af25acc6430b8d)))) (q (q (q (w 0x1c944284b5b8a6e 0x214658588048e4b 0x201a505c6971415 0x7540d74807903e) (w 0x2d760b08a129617 0x2b1c4004b4d969a 0xb2c0ae824a9003 0x2b1e19d833d0412)) (q (w 0x259a5afc3f30bc9 0x15b44b04b618736 0xb40c24b639286 0x179c3484b658312) (w 0x2da62848b678cd2 0x19043dccb4b0f71 0x2dae03b84910846 0xcf25b6c2cb0791))) (q (q (w 0x19741944b6f828e 0x2dce122833a96e3 0x1af450cca19105d 0x2dde34b8b758cfa) (w 0x13845bcc97d1055 0x2dda5bdc3fb0cfa 0x2de426e4b7d8a6e 0x126c5c0c67d16ff)) (q (w 0x15342aa813c9707 0x2400887050d9a 0x2e1e1d18290970b 0x2e2633983a90675) (w 0x13ba5c5c99f12cd 0x13dc5654b8d8b22 0x2cb637f8b2c971f 0x27e633e89f90979))))) (q (q (q (q (w 0x2e2a5c8c6030b7d 0xb344f34b938ada 0x2e5602b85e093cf 0xca4197830913cd) (w 0x1ef42104b978796 0x27243de4b998fee 0x27265078b088f7b 0x133a5cdcb790cf9)) (q (w 0x13cc3204b9d8262 0x16b42f244f38d72 0x2e8601885bc973f 0x2e0a5d1c5371165) (w 0x19643764ba58ada 0xc9a5d3c66f0bca 0xf7c2114ba98cc2 0x2eb624884229757))) (q (q (w 0x1bb25d7c6610655 0x2ec61d283c905a2 0x1a5d9c4530b4d 0x24c0c847198e32) (w 0x24e0f081af0362 0x13b20c8c69709e5 0x2b844af41e18aee 0x2ed615585be89e7)) (q (w 0xcea5dbc0770845 0x24fa5dcc3a716da 0x2eee0a38161174a 0x250a5dec249067d) (w 0x51c0b08b631706 0x2f061fd85ce977f 0xcea059c0b30189 0xeb437680c585ae)))) (q (q (q (w 0xcfa5e1c6730d4a 0x2f16183834105a6 0x185c31f87b90841 0x19dc5b947b98922) (w 0x2f1e33b834096e7 0x136a5e4c82b0cf9 0x126c4e44bcb9736 0x29f653e832a979b)) (q (w 0x2652417cb4b105d 0xe6c19c49958aee 0x185c31d4b4b845a 0x21144e3863a979f) (w 0x271e0968ad2908b 0xd025e8c2cb0671 0x1b425e9c673074a 0x29dc5224bd58562))) (q (q (w 0x29161a08bc50746 0xd025ebc2ed10bd 0x2cfa5ecc3a90ce6 0x1bb259fc61707f6) (w 0x1c1c4e84bdb94b6 0x2f7e176886e97bb 0x2f86082849b15c1 0xcea5f1c5e71121)) (q (w 0x214436e4be580be 0x2016418880497cf 0x1332418c49110bd 0xb4452d4be98a9a) (w 0xe341be829097d7 0x2fbe0888b0897db 0x2fc614082890731 0x2fce5f682d11541)))))) (q (q (q (q (q (w 0xf225fac65d0dd9 0x2cd25e8c3a717a2 0xc42674b358936 0x1d3e3d3874e97ef) (w 0x1b625fcc5b10d91 0x19642df4bfb8d2e 0x1b2a5ffc6c917fb 0xca45cb865d0bf6)) (q (w 0x1bca5cbc389078a 0x259a378c6f10ca2 0xdc4ba46f38ada 0x16e02d839692eb) (w 0x18b21cbc6010d5d 0xf64208462d8bfa 0x12be1ed84ae8823 0x92a1f8c3d707e1))) (q (q (w 0xf64209424b8412 0x18be2fe862e8827 0x8aa309c5fb0c25 0x19b41a0422b840e) (w 0x3006336868c8d5f 0x279a572c66b15c9 0x17f45a249e7840e 0x25e60948978968b)) (q (w 0x8d2305c5f30c15 0x80411b42358402 0xc161018304846f 0x10121f3c3cf07cd) (w 0x17d4312440587a2 0x16ae2fb85aa8c4b 0x85a10ac1ff0429 0x238c50a421783fe)))) (q (q (q (w 0x7a60f48ace942b 0x2c0a567c14f15e5 0x19dc53243938726 0x9c62fd827094cb) (w 0x2d3a56fc11115bd 0x15a42384af38caa 0x2c0e3838b3088e3 0x2fca598c2ed16d5)) (q (w 0x17d431143bd877a 0x1c5638a80068c47 0x1a386c70d000d 0x1cc406f40078e26) (w 0x37e39980de8e27 0x9fa398c77304fd 0x1de413f47338eea 0xa8e3bf82a284ff))) (q (q (w 0xc123b9c7850609 0x1e2418247758f0e 0x1de63cb8352860b 0x10a21a9c79906a5) (w 0x1f0c214477f8f82 0x1e1e3e384288f0b 0x10a23c4c7c90851 0x1f3423b44298f96)) (q (w 0x11de3e784768f2f 0x146a3ccc7e70a35 0x1fac28d47c18fd2 0x1f0e3fd85aa8a37) (w 0x16aa3e3c7ff0b55 0x1fe42d547c98ffa 0x193e413864e8b57 0x1a8a3e5c83d0d45))))) (q (q (q (q (w 0x20fc35147cd9082 0x1c4e42987128d47 0x1e623cbc8530f2d 0x211c3bc479990a6) (w 0x1f0642387c08ef3 0x1caa327c8470c9d 0x207c23b472b903e 0x1cb63fb872c88ef)) (q (w 0x37a3a0c7f70e81 0x1e9c3a640df8fee 0x1cbe3d3872e8e9b 0xd4a151c7a70545) (w 0x20e439843538f4e 0x1dfe41c877e8e63 0x1d5a2d5c8390b55 0x20ec38647579076))) (q (q (w 0x1cce41d87328e1b 0x1d623c2c83b0f09 0x20a43b147599052 0x1e9e41487aa8ec7) (w 0x1dca3d5c8290f65 0x20a43e147739052 0x1d6e408875a8f67 0x9fa003c811000d)) (q (w 0x20443c3427f9022 0x1eb63fa87ac8f0f 0x1c523e1c7f50fe1 0x1fd43c447158fea) (w 0x1d7e3d2875e8f13 0x1d9a3a3c7a50e8d 0x1e943a947678f4a 0x1e9648f801a8ea7)))) (q (q (q (w 0x6a219c4330035 0xf5c00d43db87b6 0x1f3e460801a87af 0x6a3f3c91d0035) (w 0xf6400d43cd879a 0xf761ee801a87b3 0x6a216c42d0035 0x23a400d44398872)) (q (w 0x1fae488801a8fd3 0x6a3f8c9270035 0x245400d47f59256 0x1fe648c801a8fef) (w 0x6a3fdc88b0035 0x21b400d47fd91fa 0x6e453801a8fff 0x10f200cc0190879))) (q (q (w 0x3c21e4811918a 0x5600a843c801f 0x1e9221ec8d71021 0x7f43e747a591ae) (w 0x1f9e46a87e68f9f 0xf721e6c8c30799 0x8143e343dd841a 0x1f2610287c88f8f)) (q (w 0x1eca2d5c2050b55 0x22ec3f447b3840a 0x1fae46487ea8fd3 0x1fd23f8c8df0fe1) (w 0x23343fb47f591c6 0x1fe646887f88fef 0x1ff23fdc8830ff5 0x21943ff47fd917e)))))))) (q (q (q (q (q (q (q (w 0x6e44f801a8fff 0xef2408ca650671 0x1be457f43bd875e 0x209e33c8b4c903f) (w 0x20a61818301145d 0x20e6191831d0426 0x3c00a80191245 0x5641eb483b92a6)) (q (w 0x564491483d82ba 0x19dc2f0483f82ba 0x52423c2411083 0xc72429c5730af2) (w 0x2772432c67f13ae 0x4444fd486d874a 0x47c09787e89117 0x23061fd8902914f))) (q (q (w 0x138425183fd0e1d 0x15943c448c589ba 0x185c48148e98ad6 0x244610f832a91fb) (w 0x2456500823f07b5 0x134c4d184a907ad 0xc0c0c787129233 0x5740ac87e88e27)) (q (w 0x5740ac87fc923b 0x19f44178640923f 0x9042ef482f8922 0x24ae1538bea924f) (w 0x2fb41de83ab0791 0xbcc17c8b86877b 0xf22532c3cb078a 0x2fb41798aff874e)))) (q (q (q (w 0xef41e24b4d94ca 0x2d3e24580d2877b 0x28b624f849d1459 0x2a360bb8a8d0981) (w 0x27a44da8a070639 0x1b3415589e2940f 0x29cc38849e38da2 0x8c41198a2e8e23)) (q (w 0x29ce35286ee945f 0x2dae17c82f30521 0x1baa5c3c39b0781 0x18ea5f9c6150ac2) (w 0x942601c5f30bea 0x208a602c20103fe 0x2dac43c4c078e86 0xa8a604c8db12a6))) (q (q (w 0x20343054097812e 0x127425e42a38f12 0x302e3b68832901b 0x5240b846878d0e) (w 0x1aa43664c0d81f2 0x30460038736981f 0x1332609c45b0161 0x3d438a4c158272)) (q (w 0x305e04d80d281eb 0x256c00780150fe9 0x306e37c8a729833 0x171a60ec6030c71) (w 0xe7436d4c1f8c2e 0x308e0a681749843 0x17d431c4c2580ce 0x1aec4aa4c278be6))))) (q (q (q (q (w 0xdd2614c5f30bf2 0x1a6c35e4c2b8f36 0x2ca2617c36b185b 0xb0436c4b2982ca) (w 0xb0436e4c31857a 0x1be44df42c1857a 0x30d618383289867 0x1fc261bc64b0b99)) (q (w 0x94a61cc16502c6 0x1b0261dc20103fe 0x304408c4c3d852e 0x304602685cc8233) (w 0x30fe036810902ed 0x31061c483871169 0x3042621c3891869 0x1d0c41b4c118096))) (q (q (w 0x311e3418175188b 0x299a624c07904a5 0xea41e14c4b8712 0x313e32e86cc989b) (w 0x17d436b4c51865a 0x31143424c538bf2 0x315e25284d098ab 0x46262cc0790841)) (q (w 0xf41eb411981ae 0x3176122834298b7 0x37607c80dd0979 0xd0261ec2991879) (w 0x2a3c12b4c5f8cf2 0x20d2631c17718c3 0x237c59b4c6594ba 0x15845c54b378712)))) (q (q (q (w 0x31a61cd86da98cf 0x1b6262dc20718b5 0x201c4194c6b8d3e 0x25b2637c68318db) (w 0x1fda638c441088a 0x24fc00c800f002a 0x19e459484ee98e7 0xe1c09b8c3498eb)) (q (w 0x31e630a86d698ef 0x30946068c3f0e1d 0x31ee1178254984b 0x30664ad80191831) (w 0x954547ca8f02e9 0x31fe24186f498fb 0x320630086eb12b5 0x320e1058207064d))) (q (q (w 0x4f2640c5fd1901 0x1ec420241b5836a 0x321e1c38c82990b 0x4941ec4c89913e) (w 0x323616d862c9917 0x1b5a647c4ad07b5 0x11f43174c918d2e 0x325617f88249927)) (q (w 0x325e1e883cf0839 0x3266068802b019d 0x13aa64dc2390675 0x20b43404c9d8af6) (w 0x32863228b74993f 0x14fc070800f07b1 0x18426584cf0a96 0x1204274840e9947)))))) (q (q (q (q (q (w 0x3a40cf44e980c2 0x1b841ae8396994b 0x19ac280868e8dc3 0x34401580b0994f) (w 0x51c19c4ca9819e 0x185c34b8ad69957 0x32b6380868e95af 0x2f2504c6fb1411)) (q (w 0x126c4fc4caf80b2 0xe941c28b2a9963 0x1c145cb4b2b8dfe 0x27ce2c189f29967) (w 0x32b265ac4af0cc9 0x32e62848cb78cda 0x22a65dc54d09a5 0x32f60c481430022))) (q (q (w 0xef265fc2ab05f9 0x1b421dec3a90ce6 0x2ef265fc3cb197e 0x5840c24bbd8cee) (w 0xea45e88b1e9983 0xfec3dc4b1f8dfe 0x15d402b84109987 0x2e52662c4ef09e2)) (q (w 0x14245044b9580aa 0x33260b084ee998f 0x1b42665c60f0d95 0x1be41de4ccd8c1e) (w 0x2a8637c8aa0877b 0x13c2667c97d12c5 0x2cea668c1611402 0x2e425d8c38b1762)))) (q (q (q (w 0x12042084cd387be 0x335e2788cd589de 0x171a66cc0810fd1 0x1b7266dc61907ee) (w 0x14c0c54cdd8c2e 0x2fcc2e34cdf830a 0x2dda670c3fb12c6 0x16dc2684ce386ca)) (q (w 0x197433186cf19cb 0x46c09387e899cf 0x31616d80c499d3 0x13c2675c13915a5) (w 0x4843f44ced894a 0x4e409287e88243 0x19b45f286ae99df 0x2fd45c44be5860e))) (q (q (w 0x92a5fac2450c52 0x156c4d04cf180be 0x17c3f44cf3871e 0x33d619e833b01c2) (w 0x1b5a67bc10b0979 0x54438c4cf98c3a 0x1f1421488c50296 0x11c6238879699f7)) (q (w 0x265c4be861d07ea 0x26ce4d985c68f2f 0x18e267ec7590f89 0x185c5838817902e) (w 0x1bbc0628a5a99ff 0x2b4a680c3a50de2 0xe145214d038266 0x341603a8cc29487))))) (q (q (q (q (w 0x2bda683c0751759 0x279a57bc97d13fe 0x53c5d24d098746 0x34266848a669a17) (w 0x1b42686c7b50841 0x214436c4d0f8a9a 0x344e03a8b049a23 0x29ba5a6c1fb1699)) (q (w 0x126c59f43918722 0x34560b28cec967f 0x1b62090c1330241 0x345e34b8133933e) (w 0x145e28785170979 0xf3c1e9810b13f5 0xf141ad89e693f7 0xec2664d198796))) (q (q (w 0xc2c62d4d1b8996 0x5c268ec32f0652 0x27b418e4d1f8206 0x268e28289a293db) (w 0x137a690c3650d99 0x348e0a38b9b9736 0x167a692c3d307a2 0x2944c44d278916)) (q (w 0x3196632841e9a53 0xf32695c5790de1 0x107a696c019001e 0x13c2697c3cf07a2) (w 0xac41154d318cea 0x34d61c786d09a67 0x107a69bc38f0d99 0x7e40a3818100ca)))) (q (q (q (w 0xf4c1e8891309be 0x2974415897d079e 0x8841974d39906a 0x1ef63de8d2e9a77) (w 0xe343654d2f80f2 0x60a69ec60f0d4a 0x34fe09381c30056 0x3506277848109e1)) (q (w 0x14246a1c1f90309 0x351e334868a9a8b 0x35262668457099d 0x27126a5c6150b8d) (w 0x21442e34d4d8a12 0xf541e88617160e 0x179c6a348518d2e 0x353e0f985a29a8f))) (q (q (w 0x13ba6a8c54b09a5 0x13b26a9c4eb00c2 0x2f9c2e34d558812 0x35661f885bc9aaf) (w 0x12fa6adc05f09e1 0x35761e783d30216 0x21426afc07502e9 0x323437748518ada)) (q (w 0x3cc18e4c8d8dd6 0x358e32d86cc9ac3 0x19926b2c3891a75 0xd5c3664d6785fe) (w 0x2ece5d986d09ad3 0x35ae38281f90b41 0x34b26b6c6171a2d 0xb4c1e44d2d802a))))))) (q (q (q (q (q (q (w 0x246c6964d6f84d2 0x35560af8d549a5b 0x16f26b8c2b50c25 0x15c45014d738b5a) (w 0x35d638289d49407 0x1ef2632cc650cf9 0x15d46964d7780ca 0x11f43784d798ae2)) (q (w 0x354c1ec4d7b88f6 0x132c32d86c89afb 0x360622784531aff 0x354a6c1c2b30c25) (w 0x2141e64d858956 0x13ec4ed4d8780fe 0x12ac2774d898262 0x12ac6bc84ee9b17))) (q (q (w 0x363e0b086791b1b 0x34b423c847b09d9 0x22926c7c1611b1e 0x1dc445886b03d2) (w 0x8a447388fb0f7a 0x16f448783cd0446 0x12942568409090a 0xf4c27784ed0cbe)) (q (w 0x1a444908161079e 0x34b20f4cd790cf2 0x5846c781e91b1a 0x152c26541e98cf2) (w 0x2cb26bcc4a51117 0x3cc0c34d8d8d4a 0x20b46c7c9b5097e 0x243c1e783d30cfa)))) (q (q (q (w 0x24840b081e91af2 0x24846bb86790d22 0x16e20f4c6790d22 0x34ce32f85bd1a66) (w 0x34946c8c1f90311 0x7a66bb81e91226 0x2482692c24104d9 0x24a20f4c1e9138a)) (q (w 0x32e449288511412 0x6241dc833890a3 0x1204208805700c6 0xee60b084f109de) (w 0x158449486171aad 0xcf4276839b0dca 0xee457986631682 0x245c428891302c2))) (q (q (w 0x19b42f68b670d1e 0x7a41ea88c307a2 0x20b40328d8e83d3 0xf3c1e986830f7a) (w 0x14742408d2c8dcb 0x35e426584f109de 0x24960b08679094a 0x34b60c481f710d5)) (q (w 0x248449286e5121d 0x2452492c16103d2 0x133c0c384a9010a 0x12444354d579186) (w 0x20d452e81f7192e 0x47c6c381890cfa 0x1b96372890f1aae 0x1ef403280771a59))))) (q (q (q (q (w 0x7a449086e511ce 0xf4449289131a46 0x7a60f4892107a6 0x51c0b08b9b1225) (w 0x2e6a372c3d307a2 0x2482492c3d307a2 0x7a43728b9b8a12 0x21ac0fb81809a47)) (q (w 0x1ef464b80650922 0x27f441a80f314ba 0x244c69183cf0d02 0x7a4282890f09fe) (w 0x27f62b684da90d7 0x325e33e882b12fa 0x12fc07984ff1a71 0xf4c341882d136a))) (q (q (w 0x31a419c4d23879e 0x348c282890e9a5b 0x7a44358b9a9a47 0x21ae283868e83d3) (w 0xcf25cdc3a90671 0x15342654d398cc6 0x153437b89909aaf 0x35e6120833e9323)) (q (w 0x33426c3c1310655 0x363e33c805500ae 0x2b0a41ec3ef1079 0x35dc0c44d938cda) (w 0x1c1c4354d7783f2 0x35dc4904d958cda 0x2b2a6bbc5051b2a 0xbfc18e4acb8cf2)))) (q (q (q (w 0x36662b0859e9b2f 0x35da6cdc5071959 0x7a60f488c3107a 0x14245b38851122d) (w 0x13b42c58188907b 0x28045798b4100aa 0x1a3c2f683b90cc6 0x5842808b670d22)) (q (w 0x19b4461883d1226 0xee437289208773 0x248469181848b17 0x12fc07981f90772) (w 0x162c341882d136a 0x7a448783cf07a6 0x1baa0f4c3b91242 0xf4460f43b98aee))) (q (q (w 0x1d8c11b458b87aa 0x20f6157822a8dcb 0x2222428c2211475 0x1faa461c1e91a5e) (w 0x24cc00a800f0032 0x47409687ea95e7 0x13bc2068c8e983f 0x1faa647c67509da)) (q (w 0x6ea691c11b024e 0x18ba0ddc5530142 0xc241934d2f85a2 0xbc44e14d778442) (w 0x367633b833a9387 0x10a26cfc66f0bb9 0x1c6a6d0c44d0a1e 0x140c345471b8cee)))))) (q (q (q (q (q (w 0x368e01e822a8d17 0x171c2e682c70469 0x369e2d688469b4b 0x123c35c84470839) (w 0x44c38c4da98c0a 0x643fd4dab81fe 0x36b644a800f002a 0x280e2a084ab1405)) (q (w 0x1b2415983550521 0x77c68f4daf8d9a 0xd401582669a3f 0x20a6414831c8057) (w 0x327633884ab1939 0x2e026d8c36f0d79 0x13b26d9c49b029e 0x16fa6dac16109fe))) (q (q (w 0x36e61f68db78c22 0x1b026d3c5e91b4d 0x12243164dbb853e 0x36ec18d4dbd85ba) (w 0x36ee4bf89e906de 0x2ec46dfc65d1771 0xea437f83c51676 0x46c3e74dc18ce6)) (q (w 0x232a6e1c18516ca 0x31540b84dc582c2 0xca407087ce98ab 0x17b41374dc79646) (w 0x271c3e74dc980a6 0x372e183815d02b2 0x372602f82631b91 0x30ea6e6c5e7119d)))) (q (q (q (w 0x51c0ef8079151e 0x17c6e38387113a 0x234c0fe8aed060e 0x9ba547c66d060e) (w 0x14c02f8dc91a12 0xc9c07087cf17ca 0xc1c4698b230652 0x371e1d38c9a95db)) (q (w 0x2a3c45c8aed14ee 0x19b418388d303fa 0x2bb61ef85c0951f 0x2f1446981fd14ed) (w 0x1aba6e4ca8f0cda 0x2a3c5e281fd0326 0x372419388d30cda 0xfec2e64193860e))) (q (q (w 0x3734547c2050402 0x2f726e7c9ff1b93 0x374e4408dd18a12 0x372c52241938326) (w 0x291618388d303fa 0x17226eac16109e1 0x37664678dd78c2e 0x126c46586791489)) (q (w 0x1a5c33e882d0c9e 0x80c0c988d9040a 0x13442958b76948b 0x361c19485b506ca) (w 0xc1c52288c70262 0x19f4416864f0932 0x64c46c82050d2e 0x8046244a458406))))) (q (q (q (q (w 0x17a46ec4ddb83fe 0x8141008ddb1172 0x20ac4ff88370ee2 0x220446c867d1bbb) (w 0x2442522c193148a 0x5944e749118272 0x377e3438dda939f 0x23626dac5771b69)) (q (w 0xc9a6f0c1931bbe 0x8e412d8de394ee 0x23845c488d303fa 0x22e212dc307148a) (w 0x372c440825b1bc2 0x96e52288e117b2 0x2374522c2211895 0xbb46024de184b6))) (q (q (w 0x7f43828b4d10c6 0x22e43438de591a6 0x23740c988d91bc2 0x1a1446c425b84b6) (w 0x19fc63685c89bc3 0x5643e74c6d8c2e 0x4b43e74de782ba 0x31140bb4de9823a)) (q (w 0x378a6f6c6811bd7 0x2f1446981fd0442 0xb41364de3860e 0xc946844def843e) (w 0x1f3c029826d04de 0x96c46983331bde 0x29dc53d4df181c2 0xcec02f82390f9e)))) (q (q (q (w 0x7f46f180e11be2 0x26726f1c30711a6 0xcdc6f787cf00a6 0x96e6f1825b01c2) (w 0x29dc19bc3a713dd 0x234c0fe8221064e 0x59a12dc25b060e 0x21424cec23f01d2)) (q (w 0x15845c0425b84b6 0x9145a44de38dea 0x8141008c6c9693 0x37c60a38c549bdf) (w 0x17245ec861711c1 0x1a1441589ff040a 0x233c0c988d90402 0xc1c19f8de90492))) (q (q (w 0x7d403b88629bd3 0x94c0328de90302 0x236434288370ee2 0x22e40ff82010326) (w 0x3764470486384b6 0x81443186730cee 0x2364342882b13fe 0x218e6e582010326)) (q (w 0x22024ddc9bb09b9 0x96c45c88631bbe 0x6220c9c19311b2 0x31bc547425b9b1e) (w 0x5400c87ce90c7 0x1a326f4c00f1b97 0x8945444df38bda 0x37de2f488b89beb))))))))) (q (q (q (q (q (q (q (q (w 0x23626fccddb1171 0x814100870318da 0x37ee224841c98db 0x7825f3cbe70b91) (w 0x158437841e187e6 0x1dac6024dfd8c2a 0x37fe2f68690980b 0x2822700c45907e1)) (q (w 0x1bec3464e0389fa 0x126c3274e058cce 0x1da2703c2050406 0x8046eb4dcf9b9e) (w 0xde46bb4dd7840a 0x38260f281769aef 0x4ac19083711139 0x22f40ff820301e6))) (q (q (w 0x120c2074e0b8326 0x1fc0c04e0d8bbe 0xc3c3e74e0f82ba 0x383c0c0833f010a) (w 0x62a708c6770482 0x38560428e138a0a 0x384403282531171 0x38460ff82010302)) (q (w 0x384e61d80651c25 0x379c7098e151171 0x20dc46787711c22 0x379e0f5868110c6) (w 0x22746f38d9511b1 0x7fc705831b06e2 0x64c45e89e9118e 0x153c2664d958406)))) (q (q (q (w 0x40c44e85031c17 0x27a40ff831f01e6 0x64c45e864f0932 0x37a2708c203040a) (w 0x384e46985590a8e 0x9bc68c83b70671 0x1940de806104da 0x120c20f81f3081e)) (q (w 0x13442ef83f307be 0x346612085ad1b4e 0x346270ace0d108d 0x120c2ef4d1991a6) (w 0x346470985ad1b4e 0x22e446782410bd2 0x27fc52e8ddb151e 0x20dc41588350ee2))) (q (q (w 0x193c24c84d50d06 0xc6c1b280f3040a 0x236418f8103113a 0x80c4f488c71c22) (w 0x22f46ca888103fe 0x218c4674d198326 0x384446c8d190cee 0x218e6ca8881118e)) (q (w 0x25f44ff8ce11b99 0x21ac4408ddb0ed2 0x199c3228695040a 0x22e434b88e10dfa) (w 0x199c37e868d0bda 0x2202670c69711c2 0x227418f80f31bce 0x80c0ff831b06e2))))) (q (q (q (q (w 0x23644f48193117a 0x3466463886319c2 0x13742b086ff0ddd 0x34640a783a90ce6) (w 0x1a5433f882b12fa 0x236434b88e10c8a 0x218e463886319c2 0x327a568c3f315a1)) (q (w 0x375c4674ce190c6 0x3466333866911c2 0x200c68c8dc91585 0x231c67088d910c6) (w 0x346428186909587 0x338446c88631006 0x17ac6fc4d19918e 0x220468c8a8f119e))) (q (q (w 0x218c401876b1586 0xcea401cce111b2 0x37044704863861a 0x1a044168e070d2e) (w 0xc7c088889d03d6 0x7fc46981fd0406 0x27644018193117a 0x44429b87209587)) (q (w 0x22f40ff820306e2 0x17b46a647218326 0xf12670cac311b2 0x1a5c47083a91762) (w 0x2ec646981fd0d2a 0xb845d8864f1809 0x1c8444e870716aa 0x234c0fe820303f2)))) (q (q (q (w 0x19b4401849b040a 0x338445c8ac311b2 0x37e42f68e049587 0x22f454e87910eda) (w 0x2a725d8c8810326 0x30160c988bd0f16 0x209434b8bb111c1 0x126c1028203180a)) (q (w 0x2ec64018ac31102 0x2364602c9d91539 0x2b0c4408bb119c3 0x200e0c988bd1006) (w 0x155425e81111139 0x2b0e0c988bd0a56 0x275e34089d7063d 0x20dc3918d210635))) (q (q (w 0x22f40ff82030d02 0x237456187050326 0x80c41286951006 0x275a561c49b040a) (w 0x64c45e81ff0406 0x2f2456188d893af 0x2b0e46c8a0f11b2 0x2a3c40587711bc9)) (q (w 0x179c2f688cf1172 0x1a34561880311ba 0x37ca547cac30cda 0x1db46ed4bb18cda) (w 0x1c0c5474d198f22 0x2a3e40188dd1586 0x2274561c5550d99 0xc7c18d811106ca)))))) (q (q (q (q (q (w 0x64c45e81ff0406 0x23743818c009a43 0x196c2684d4d9006 0x2b760798adc9b2b) (w 0x231a6e4c5ed1a99 0x200c46e8a8f1b36 0x373c6ed4d9b8cda 0x22046a68dc91172)) (q (w 0x276418d4d4d9b36 0x15346b18be89b37 0x11ec2d34d638a0a 0x540fc8d6b1b93) (w 0x1a9c3e78d5708b2 0x1b34097811f0cb6 0x234c1b28d631a1e 0x366c6b1c54d0a0a))) (q (q (w 0x200c46e81ff0406 0x353446c8a8f118e 0x37364408193117a 0x3734401870511b9) (w 0x233c6ee85dc9b9b 0x185430b86510cb2 0x13844dd86cd07e6 0x22744be8997071e)) (q (w 0x275c34081031056 0x353446c8193117a 0x2a3c463854d0e0a 0x53c2b6880311ba) (w 0x19dc5a44dcf9b9a 0x35344ec88d89693 0x40c679889c9a9b 0x373c4708d4d063e)))) (q (q (q (w 0x231c0ff82031b9a 0x22f440188dd151e 0x19ac34648038326 0x353640188cb151f) (w 0x37360c98a9d1179 0x22726e7c0f3099d 0x3cc08184cd0a9e 0x13e42528193117a)) (q (w 0x80c18f88031196 0x34640c988bd03fe 0x200c57288ca9a33 0x346668c88b90bda) (w 0x37626ebc66b1959 0x8043c589ff0bce 0x34646e94dd9840a 0x17b43838d4c9a33))) (q (q (w 0x376e6ed88809a9b 0x1db440188cb0a02 0x37766a688b90f22 0x200c465866b0d21) (w 0x329c6ed4ddd9bba 0x1e443b688031196 0x23823c8cd4d1172 0x37743c886fd1bb2)) (q (w 0x34646e688c68f23 0xce23c8cdd30f22 0x34fc6e54ca7874e 0x234c2aa81ed0ae2) (w 0x62a68cc8031196 0x234c6f44d3f810a 0x1e446f788d89a9b 0x37164018dc49b97))))) (q (q (q (q (w 0x20dc6e6c7911bc1 0x15d45d98d189ba7 0x2274277855503da 0x348408886510cb6) (w 0x200c4658d63118e 0x7fc18d8365063e 0x37141018193117a 0x18ba68ccdd30e46)) (q (w 0x101c4c08d21874e 0x904668833f0672 0xfc2668c1610cf2 0x13fc68c4d63807a) (w 0x231a6e9c8031196 0x23642ad8c05980a 0x37660c988bd0f22 0x7fc10183651b35))) (q (q (w 0x64c45e879111b2 0x101c31585dc9b37 0x183c30682911a9a 0x372c4678d9b0da2) (w 0x1a9435486a711c2 0x234c0fe86510cb2 0x22046ec88031196 0x366c36641fd9ba6)) (q (w 0x374c4408dd903fa 0x1e444eb88d883fb 0x227408189d691a7 0x23646e9888103fa) (w 0x7f60c988bd0f22 0xb8450b4d9b8bd2 0x444128889d1ba7 0x13ec41b88c70ee2)))) (q (q (q (w 0x7fc1008d191b9a 0x200c4658193117a 0x34666cd88b911a6 0x34644408ddf1bed) (w 0x7f60fe879111b2 0x11742bd857d1a99 0x185436689bf0dd6 0x27fc18d85c906ca)) (q (w 0x80441b882b0e46 0x22f410281ff0406 0x200c46586710326 0x1e4446c867f0d4a) (w 0x7f44678dcb11c2 0x8062a88bb283fb 0x81625284f717d1 0x6120fec1fd11b9))) (q (q (w 0x200c4658dc509fe 0x7f41b8889d03e6 0x184a0fec193117a 0x3cc0fe4bb388ba) (w 0x7fc10189d70636 0x1e4446c8193117a 0x236433e88370e46 0x153c4ed41fd8f22)) (q (w 0x42c44e88c71a33 0x232c4eb80f30206 0x23640fe88811006 0x7f60c988bd0f22) (w 0x13fc27b8c051101 0x236440188cb03fa 0x7f60c988bd0f22 0x1c8c54e84f7118d))))))) (q (q (q (q (q (q (w 0x200c4658dcd106e 0x22024ebc193117a 0x200c46589d709fe 0x47c39088c693af) (w 0x363c6e187cf113a 0x7e40c28b650312 0x200c465816113ae 0x334463688ce8e43)) (q (w 0x200c465872111ba 0x1c8636989d703fa 0x33823e7cdcb119d 0x233e0c988bd0f22) (w 0x231c25289d71c15 0x227440188cb119e 0x220446980f30206 0x1c860c988bd0e42))) (q (q (w 0x1c8639085e90f9d 0x1c8447086ff03f9 0x22046e2818683fb 0x30ec03289d71bbe) (w 0x1c8c18f80f30ee2 0x7f445c867f106e 0x22f4101879111b2 0x22220c9c1ff0326)) (q (w 0xf543e441e983d2 0x7fe1ea87b283fb 0x16aa101c3d50f8d 0x11846b843d587aa) (w 0x1c866ae81e88b57 0x307a3c8c6f91a79 0x27ec0f447b38262 0x1f262288d808f8f)))) (q (q (q (w 0x273a3e7c6791a29 0x7c40dd48038cf2 0x22062f98da08377 0x2462389c0fb0e25) (w 0x17cc15148898262 0x22761788d6e8547 0x2d3245cc67717e9 0x7ac6e048bd8e0a)) (q (w 0x232e0f98b1e918f 0x34023cbc5690f2d 0x2404848cf8ce6 0x2c0a2408f811e) (w 0xeb445c4091827e 0x5162998c70827f 0x24523cbc48d0f2d 0x2c9c33c84f11426))) (q (q (w 0x234e10c8c4a9173 0x6d600480110369 0x3d60c9810101e9 0x1b44628865b19c9) (w 0x1e451548d98d9a 0x1a0c503882c91bb 0x245658c84ba91c3 0x137a48cc4590da1)) (q (w 0xfec4e7c4a30296 0x27ee4c5896893af 0x193435e8a611611 0xfec2e34a2b8c8e) (w 0x1a94339866494c3 0x2c7e32489f8953b 0x9b25a6c14b09b9 0x50a5fac07f047e))))) (q (q (q (q (w 0x137a602c0110012 0x4e46454c1f87f6 0x14cc3eb84ba9877 0x452628c97f136a) (w 0x31b60c987090e6a 0x612638c295042d 0x62a645c15b023a 0x2c52668c50503f2)) (q (w 0x2c5633785e50bfa 0x2ece2638bb30b71 0x5400780190ffd 0x37242d04ce190ee) (w 0x13041f28a2c99cb 0x64c35b8605097a 0x34562aa86ce9a03 0x34f6338857709e9))) (q (q (w 0x353615d82c70c7d 0x355a67cc64519f1 0x9045c44d5d89ee 0x14c02b84ec9adf) (w 0x1a742b186d69ae3 0x53c2b689ba9b03 0x53c2b284dc9b37 0x158c2b489ca9b43)) (q (w 0xc044bb4dc18326 0x1254249800e92ef 0x371630786c89b87 0x24a6e4c65f09a1) (w 0x64c31140938326 0x20e60c988388c47 0x1c22517c193145d 0x64c00347098326)))) (q (q (q (w 0x1c360c9870c800f 0x1c62516c1931459 0x64c38747198326 0x1c560c987148e1f) (w 0x1df23bdc1930ef5 0x64c3bb477d8326 0x1cc60c987308eef 0x9fa399c1930e65)) (q (w 0x64c462427f8326 0x272e0c989ca918b 0x462612c1931849 0x64c67d41198326) (w 0x20a60c9882899f7 0x1fa20c9c1931b55 0x17b44e24dab8246 0x225c27d89409b97))) (q (q (w 0x13e4283888e9b9b 0x1c543bd44f99b9a 0x37361ff85cc8a0f 0x137205ac0b503b5) (w 0x260419f4dd982aa 0x9042f485de9bb7 0x8e41484ddd8b5a 0x194432e86a9067e)) (q (w 0x85438a875c9bbf 0x1ddc3b182349bc3 0x379e27e8cac9bcb 0x36b26f4c7190851) (w 0x2a84539851d090e 0x30cc4d4845d0df2 0xe92619c6730712 0x220c44a8c330f22)))))) (q (q (q (q (q (w 0x19e40b184ee9867 0x115c48c4def895a 0x37de3308b909233 0x37e6137802f04d1) (w 0x22a2702c65d0d91 0x38460858e078206 0x2b8e571864714e1 0xad615a82b30385)) (q (w 0x60a11ec2090479 0xcf20c1c15f1ae2 0x35c6331865502c2 0x14ea565c1611595) (w 0x3782709c77f0fda 0x378618d831d004a 0x385e15982ab078d 0x243270cc2270b81))) (q (q (w 0x1af43238697063a 0x1b5c23486389c37 0x207441589970c3a 0xfd426d4e1d9066) (w 0x64c1014e1f8ad2 0x1c3a710c3fb07fa 0x10342f04e23829a 0x31b2712c6750486)) (q (w 0x8e45254e2781ae 0x2ad2436c33910da 0x25fc4f485370222 0x2ad61f08de89497) (w 0xfc4018803b0315 0x35e633b8d789c53 0x2ce2715c22d16bd 0x53c26e4e2d876e)))) (q (q (q (w 0x256c718c56d1c5f 0x38ce3e8897d0752 0x1e3a71ac2410bc9 0x20dc4168723136a) (w 0x17ec30086ca9c6f 0x51c0c288949c73 0x32c45c180f30216 0x38ec2bb8c729c77)) (q (w 0x14ac2b08b8b12b6 0x125c71dc5a70b4a 0x38f621d84370862 0x358e2dc8d630b75) (w 0x254c1da839b1c79 0xebc71c89571c5a 0x10c46b14e3d876e 0x32026b1c5ff0bf6))) (q (q (w 0xccc2f284e91776 0x13a62ff85fd0312 0x17f462c8e2b15d1 0x13a444a4e3f8bfe) (w 0x20dc3b888f31c7e 0x19dc342883514ba 0x38ec170848b0192 0x38e44ab8e3d05f6)) (q (w 0xe6c21d84370862 0x254c1d783b7076a 0x38e44ab40c99c5a 0x38ee1d4895a89d3) (w 0x22c271ec6771bb9 0x25fc35e8e3f86e2 0x168442a852b0a9e 0x256c2bf86970de6))))) (q (q (q (q (w 0xe6c21d84370752 0x13ba720c4d5127e 0xea4198895b18ce 0x31cc33a84a50cca) (w 0x10dc21886011c82 0xed41cd85ff0876 0x38e44ab8e2d12a6 0xedc1d780c91266)) (q (w 0x17f433b89268193 0x38e2493c5e90bfe 0x24fa720c3af076e 0x32042b084e314ae) (w 0x2b342d144e387e6 0x2e2c68b85610c62 0x108424584e30d2e 0x17fc2fe85e507e6))) (q (q (w 0x95411686770736 0x20b44bf88370ee2 0x20d452e882b12fa 0x256a271c9530d06) (w 0x13fc49f83a90de6 0x265c2718079112a 0xe6c17086831056 0x23cc1db80c9076a)) (q (w 0x255c7168953124e 0x319c4ad44e39c82 0x122c1f98b150b46 0xf7c2638423083e) (w 0x8b412b820f0b7e 0x14146d68ae900f2 0x20dc41a877114ba 0xa3c46b82870d0a)))) (q (q (q (w 0x17ec21d84370862 0x138c499839b0bfe 0x249c4798e4112ae 0xedc1da82e10192) (w 0x1992064ce2d12a6 0xc1c61a86770986 0x32448385ff0c02 0x198c5ce44e3875e)) (q (w 0x4c466f83291a3a 0x177c03185dc91af 0x133c62d85b5124f 0xca432b86630616) (w 0x16d62ff85fd065e 0x249e2ff85fd124d 0x19dc1248b410bc9 0x4e409287a5060e))) (q (q (w 0x17fc2fe84e30b6a 0x138e0648907075e 0x1dc4128820f064d 0x97c4798683106e) (w 0x254c48382e1045a 0x17942068cb48b6b 0x180400889270b6a 0x16d62ff843b0bfa)) (q (w 0xca433280e70f49 0x295e2ff860114f6 0x241c71683af0b6a 0x138e33b84e30192) (w 0x138a2dac1ff0f89 0x3260648907060e 0x138e3418c0b04a9 0x24fc2b68b8b09d1)))))))) (q (q (q (q (q (q (q (w 0x5744ad81891b1e 0xedc1da839b0752 0x330c49f44e9875e 0x62403284111172) (w 0x33841d4815912b6 0x10dc21882e105f6 0x3244a483b50876 0x255a45cc4e90f4a)) (q (w 0x209c49f86cb1726 0x5641878a0112b6 0xe6c2fd86010752 0x624070818a904f) (w 0x22e41258826959b 0xedc14584e90f4a 0x1e92274c0c9075e 0x254a413c15902ba))) (q (q (w 0x13a61db84e913a2 0x51c3478b7b12a5 0x256c49f856d16ca 0xedc1d48161066a) (w 0x13a45b280c91292 0x325c4ad4335876a 0x24cc24d83fb0752 0x13fc63944e98a0a)) (q (w 0x10ec21b843109d2 0x13a619a80c91292 0x254a19ac5090669 0x35b219ac33509d2) (w 0x255c06489490736 0xedc1d4895b1c72 0x1a5c4c144e9875e 0x2b3c4e68c729173)))) (q (q (q (w 0x185c36c88570fbe 0x10c41d4895b0d2e 0x255c1cd843b086e 0x36b427489531c72) (w 0xebc0648949066a 0x10ec21b8431076e 0xcd61078b3c8193 0x1dc452e82570846)) (q (w 0x17ec3418837106a 0x78c0ba44e98bfe 0x2e4e0858172967b 0x17ba605c22d0675) (w 0x209a633c5c30cf6 0x624640ce29025e 0x2ba434488950316 0x16ec2df8c6712a6))) (q (q (w 0x94412a820f00ca 0x23cc2ff85fb0862 0x2254640818a98cf 0x10c42f780790d12) (w 0x36b2640c06511e6 0x16ec01e882700f2 0x10ec21b84311902 0xce42e185ff0bf6)) (q (w 0x209a640c22d11e6 0x1a2444a818b0072 0x16e42df85ef00f2 0x17fc2fd80651902) (w 0x8b447983390b86 0x170c38385ee8d13 0x325e3a181729903 0x16ea65ac67f106e))))) (q (q (q (q (w 0x1a2412b820f1902 0x17fc2fd82e118ce 0xefe1df88f30192 0x20cc342870712a5) (w 0x358a1dfc3bf0eda 0x19cc376468995ca 0x2f02572c5fd0c02 0x17bc6b14c678462)) (q (w 0x15343644c818b86 0x2eca68ec5fb0c02 0x122c2d285a30bde 0x207436b863f0ac2) (w 0x19fc4158833132e 0x254c2ff828703f6 0x185c68e89570d2e 0xb846408ae512b6))) (q (q (w 0xa1c17e85c30192 0x272a5d9c3bf0516 0x20045744c818c0e 0x241a400c6170b9e) (w 0x2bdc183873b1726 0x8b46058339028e 0x24cc6d680791002 0x19b43478b0d0a12)) (q (w 0xb844e6893f07f6 0x32421d84370862 0x185c5d983bf11e6 0xc743258a609003) (w 0x1bb2605c72313fe 0x20044ad8d638cce 0x17f430083bf1766 0x1bf46b143bf8192)))) (q (q (q (w 0xcec678833c9003 0x255c59b8e389767 0x4bc6684cf18516 0x219408188b09ac7) (w 0x32437f8ae49c53 0x38b6097818a95cb 0xf7c49f83fb0839 0x17ec2f685b90d12)) (q (w 0x18fc40d8a290bfe 0x1992344c6170922 0x17fc30084a50cf2 0x206a721c3071c83) (w 0x124431f881b936e 0x3384170868912a6 0x10c421d843705f6 0x2b944ad83bf0c2e))) (q (q (w 0xefc2f38948877f 0x103c3838a8e8d13 0x17f434485dd124e 0x252433485ff086e) (w 0x19bc3764927877e 0x1d417d8876936f 0x2a3e62c842111e6 0x2eaa572c07304a9)) (q (w 0x1e42744bab80f2 0xd0c1f98a9689d3 0x107a54bc6770bca 0xcd603c8257066a) (w 0xbec6708491151d 0x391621d84370862 0x23cc2ff85fb0669 0x17941f98e45066b)))))) (q (q (q (q (q (w 0x1dc42ff85fd05c2 0x1a1441a8a5d106e 0x10ec6d6892712a6 0x252433b8431086e) (w 0x2ba44794e45877e 0xb84722822d04be 0x254c34288370ee2 0x10dc21d8dad124e)) (q (w 0xfcc423425f8862 0xbec6708491151e 0x20d452e825f0bfe 0x254c1df89490d0a) (w 0x10dc21d8dad124e 0x289412b4a8f8862 0x1dc454788f300f2 0x17ec1708685106e))) (q (q (w 0x36b449389530bfe 0x97c21884370876 0x249e2ff8aaa84bf 0x28962fd86010d91) (w 0x25243408b6912a5 0x16e2547c25f077e 0xa1c555c5bb1b46 0x178a5b4c5ff0bf6)) (q (w 0x124420e83f313d6 0x17ec2fe892707be 0x29741df89490bfe 0xbec6708a8f106a) (w 0x2da4218843b086e 0x128c32749278622 0x2da60ff864e93d7 0x15842b686f512b5)))) (q (q (q (w 0x5841f9893f09c2 0x19dc19c85e5028e 0x3242ff85fd0c02 0x25f412f83bf1292) (w 0x1bb2722ca8f1056 0x391e2fe86010dfe 0x2eec45881270301 0x1a5c6b1893315be)) (q (w 0x1e9441389de824f 0x6045dd89329c93 0x7d42df803b07de 0x95417e820f00ca) (w 0xa2c143895304a2 0x256c47985ff0bf6 0x20dc3b8822d1c8e 0x92472482e1151e))) (q (q (w 0xefc4a48e450bae 0x1a24064825f124e 0x19bc55045d7924e 0x249c2f485d68d13) (w 0x103a2ebc3bf1292 0x271c413492782ba 0xc1c33b8341151f 0x32412f85d7120e)) (q (w 0x2d6a064c3bf1292 0x97e1b28b370d2e 0x61a1dfc05f16a1 0x6220c3c15b023e) (w 0x12f449945d782c2 0x2d6e2a785a296a3 0x3572722c4fd081d 0x129468d4d5d894a))))) (q (q (q (q (w 0x28042774e478a9a 0x17f433b8e349403 0x15dc37a4e358bfe 0xcea724c5fd0c02) (w 0x19c41dc4e4b860e 0xcfa1dcc5fd0c02 0x2b56336830715aa 0x39361808303145d)) (q (w 0x1ae2727c7590eed 0x25a2728c6990a5a 0x53c4b94e53829e 0x395e0b083389cab) (w 0x32aa72cc07904ad 0x18c6ad4cab8736 0x20563be88149ab7 0xc6a031c0630821))) (q (q (w 0x186c4e54e5b841e 0x397e34b86ba9cbb 0x1d92730c7071801 0x22526d2cda50e2a) (w 0x444081893310d6 0x398e107832290d7 0xf2424d8e331325 0x13f42c88933127e)) (q (w 0x21ac28488950a06 0x1b2429580c90d1e 0xe3c45886010bf6 0x1c0c71c8389120e) (w 0x2c841e1486b8cda 0x2c86064828f050e 0x21da400c3a91001 0x20044ad487785da)))) (q (q (q (w 0x12ba400c5fd0c02 0x2b54332824b0022 0x10ec1458601060e 0x39842f385ed0bfe) (w 0x215c3ef8ace8877 0x10ec590839b1172 0x142449f88951002 0x255c3478b0d139a)) (q (w 0x39842f3894910d6 0x1924530443b8cda 0x1c1c21d480192c6 0x21ae1a389ca8877) (w 0x2c1a56ac20f04ad 0x20145304a27944e 0x2c1c51388570c92 0x1e92513c3fb0c2e))) (q (q (w 0x2c860c48b651b1e 0x1042719c07b0311 0xe3c714405d80ba 0x38a621d895306ca) (w 0x17f430086731529 0x398610785be952b 0xc6a732c0f71bd1 0x1eac2024e678602)) (q (w 0x39ae2b18de89cd3 0x39b6250856309b5 0x3452470c10b11c1 0xe562fd8601072a) (w 0xfcc68ac6770bc9 0x14ac2a68b509cdf 0x22c432681030d92 0x241c71c838f1c52))))))) (q (q (q (q (q (q (w 0x1804358870519e2 0xe744e54b518bf6 0x246c2f8852d1c73 0x10ec27489529ce3) (w 0x1a5c73886bc89d3 0x3962739c61d0c3e 0x17c429689cb0536 0x5ca14dc4431236)) (q (w 0x39bc19a4e7580f2 0x17f44a48ae9045a 0x20d452e87710bfe 0x10ec4a98685106e) (w 0x22e219ac89511e6 0xcd4737cb07039e 0x255c34b882b132e 0x1a1441689b516a2))) (q (q (w 0xcd644a843b12a6 0x1aec296853310d5 0x1b5c30e86330d72 0x254c48d85f11716) (w 0x3162435c6970876 0x14cc35c4e7788da 0x8b468a4e798c0a 0xf7c2df820f04a6)) (q (w 0x1e462c842307e6 0x17fc2fd85fd1292 0x20dc41a8a5d0ee2 0x225421d89530d0a) (w 0x1a5c41589971cde 0x20b44da8b5112ae 0x225421d89530d0a 0x73c36b4d1591e6)))) (q (q (q (w 0xcd468a86351a2e 0x255c34b882b132e 0x1a1441689b516a2 0xcd644a843b12a6) (w 0x1b5c5c5897f1ce5 0x26d45a889570d2e 0x1a144158997105a 0x345621d8953112a)) (q (w 0x34541a38c250eed 0x1d0c48d85f10c0e 0x1a5c36b861f1716 0x20b44da8b5112ae) (w 0x1a144158997106e 0x345621d8953112a 0x1aec32083470535 0x345214dc8950d72))) (q (q (w 0x187c30e829b0c0a 0x25fc3b88b8b0dae 0x20cc40e882b132e 0x26d45a889570d2e) (w 0x254c3428837105a 0x1f1214dc8950876 0x42c1ba4c25984a 0x272c39885170f36)) (q (w 0x309268ac91b0be2 0x309648d85f10ace 0x225434288370e86 0x39be14d843b12a6) (w 0x272c68a81050a2d 0x18fa68ac91b0be2 0x39ba739c4690c3a 0x25fc14d8e731cf2))))) (q (q (q (q (w 0x255c34b8833103a 0x1a1441689b516a2 0xa6e44a843b12a6 0x13a644a863109d1) (w 0x940d483190231 0x5d40bb82570096 0x1ae435d8ae900f2 0x1d0c48d86d709d2)) (q (w 0x20ac4cb897f0ee2 0x26d45a889570d2e 0x254c3428837105a 0x46644a88f30876) (w 0x95c0128103042d 0x384c3af807902ee 0x246c2f8850f1102 0x39e62b389ca9cdf))) (q (q (w 0x2ba273dc91b0be2 0x2ddc1a38e7b0586 0x18142748d171cde 0x255c3b887430c0e) (w 0x20dc41689b516a2 0xcd414d81191ce6 0x22543428833103a 0x13a621d895311e6)) (q (w 0x384c1b583731395 0x1904287861f0886 0x13a435c86bb0c76 0x17c414d81191ce6) (w 0x20cc40e897f1236 0x26d45a889570d2e 0x10ec4a98685105a 0x46619a889511e6)))) (q (q (q (w 0x10ec4a98e7116ed 0xa6c1a38d148537 0x18cc3028d170ade 0x255c17582e510d6) (w 0x20ac4cb89b516a2 0x2254342882d12fe 0x309214dc43b12a6 0xa6c70e86b90a66)) (q (w 0x265c4bf874310d6 0x2d444ab86971056 0x1a1441b882d136a 0xb9444a843b12a6) (w 0x143c71c429b85d6 0xb9448d85f116ee 0x1b5c68b860505d6 0x255c34b81190c66))) (q (q (w 0x265c41689b516a2 0x23cc44a86851056 0x39e2274c43b12a6 0x246c2f884e9068e) (w 0x1b5c30282eb05ca 0x345c41589970d2e 0x2d444ab81190c66 0x23cc342882d136a)) (q (w 0x39dc21d8953112a 0x265c31986370dae 0x1a5c41a8a5d1056 0x20b44da8b5112ae) (w 0x225421d89530d0a 0x3902274c8f30232 0x368449f81ff192a 0x1ae4415897d0a22)))))) (q (q (q (q (q (w 0x25fc35d83470eee 0x26d45a889570d2e 0x10ec4a98685105a 0x108a435c5f1112a) (w 0x1e242238c2580f2 0xd1c31a877b10d6 0x17c45c58b070dae 0x297441589971236)) (q (w 0x387417582e5106a 0x1a5c4bf86bb0d72 0x20b44da8b5112ae 0x23cc21d89530d0a) (w 0xdac709486b912a 0x325648d85f11396 0x325422384431849 0x1ae435d886b0a1e))) (q (q (w 0xa6c49984e91c3a 0xcd408c82e505d6 0x29745a889570d2e 0x20b441a89b512fe) (w 0x254c44a88f30d0a 0xe5448341198876 0xb0c12a429b9162 0xe5603c8ad4866b)) (q (w 0x1ae2274c6ff1529 0x256a435c6990a1e 0x46608c8a9589d2 0x2b560a581510e31) (w 0x1aea5a8c21304a5 0x272c64ac69b06d2 0x347472989329a2b 0x1c14340882b12fa)))) (q (q (q (w 0x255c44a843b12a6 0x39066ee89489c73 0x77417f8b6f02e1 0x19e41e183c91c52) (w 0x20dc3a188950192 0x241c499810b0d02 0xe6c3828cf11a3a 0x255c44a843b12a6)) (q (w 0x38a630f877696df 0xc7429583650da1 0x265c4b78a8b097a 0x20b44158723136a) (w 0x24cc0858681106e 0x33c468e895b120e 0x24fc5b787050772 0x10ec4a985fb1c72))) (q (q (w 0xee25b7c957112a 0xa5c4e54e398dee 0x39be030840e9ca7 0x10dc1208e350672) (w 0x38d634b8b06886f 0x265c21b8949152a 0x2dbc08c867d1056 0x39c621d895309aa)) (q (w 0x2e2c71d4e738736 0x10ec4a98b6f1ce2 0x2c1c7204e3b9ce6 0x17f433e882b132e) (w 0x1a5c21d89530232 0x19e41cd8e4912b6 0x39265b78e3b127e 0x18045c58b2d12b5))))) (q (q (q (q (w 0x24fc21d895316de 0x18e25b7ce491c76 0xa6a71dc63f0532 0x2dba14dc10b020a) (w 0x1bdc4c24e498ada 0x256a4c2c5fd0c02 0x15844ab89851c92 0x113431c498596de)) (q (w 0x15b44ad4e498886 0x39ce1fe870e9ce3 0xf2c1c781df1161 0x225406481dd0e0a) (w 0x1c145124e7792ae 0x6b42258a2c944b 0x130471b88b10052 0x28942958555097a))) (q (q (w 0x33c4483856f03a6 0x5c40bb80430e0a 0x2dbc48d85f11cee 0x20dc3a687430536) (w 0x256c33e882d136a 0x255c4c2893f1c72 0x6b621d8953112a 0x19e46f78d530f49)) (q (w 0x24cc27b84a51c8e 0x15844c2893f035a 0x16820d6c95716de 0x3cc428429b8a16) (w 0x13a62748e708897 0x181435c84430c71 0x20cc40e882d12fe 0x261637f86f0912b)))) (q (q (q (w 0x13a649f84e916dd 0xa2c1c3825f1161 0x19e4401893314ae 0x25fc08c83071c86) (w 0x10ec4a9867f105a 0x1bfc1dc425f89d2 0x97c4ad84e90517 0xee645c8e4084bf)) (q (w 0xe7c1ce88951395 0x1a5c48d85f10daa 0x2dbc2b3856f035a 0x4642fe86790772) (w 0xd844158997035a 0x1a5c33f882d12fe 0x13a421d8953035a 0x256a08cc25f120e))) (q (q (w 0x46627481190516 0x25241fd86170b9d 0x255c3828cf0835b 0x19dc11681ac84bf) (w 0x3142145c3410672 0xe6c37943b98936 0x13a4547828a89d3 0x2c82145c3070232)) (q (w 0x24fc27f81611916 0x265c08c81f90516 0x97c33f882b13fe 0x62a12fc43b12a6) (w 0x292c499428b8062 0x46408d811f1162 0x252601884d28bfb 0x10a24adc5fd0f49)))))))))) (q (q (q (q (w 0x14bc36f871908de 0x136c3238029088e 0x265c18e8323097a 0x54c39189b512fa) (w 0x20b44158a0702aa 0x126c3418b83106e 0x254c48d85f10ada 0x2aea2f8c1110876)) (q (w 0x2d940c28143095a 0x24fc27f867902c2 0xe6c45883650be2 0x18041e48a170796) (w 0x97c48380c90bfe 0x3474499811903f2 0x155469a45f18e0a 0x8ac2df46018e0a))) (q (q (w 0x17ec218828707e2 0x21dc12a44318bfe 0x10c409380650102 0x7e441b877111e6) (w 0x8b412f89070cfe 0x14144998bbb0672 0x10ec4a985f112ae 0x10dc0d641278232)) (q (w 0x2eec19c822d024e 0x13544ff85051266 0x19fc415899709d2 0x17c44ab843b12a6) (w 0xefc4ad41278232 0x46419c8b65030a 0x10c609a8ab8835b 0x6b45dd88271266)))) (q (q (w 0xe6435e852b024e 0xa1c27483c106ca 0x1a5c0fc80c9051e 0x20ac4cb882d12fe) (w 0x241c2f889570cfe 0x46421d895304be 0x17f408d8e3e8193 0x2d940c28d8f0f4a)) (w 0x24fc27f81610312 0x20b408c81f90192 0x241c2f889570cfe 0x32621d895304be))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1805979735667294212),(7,1053962173398220933),(10,1053962173398220935),(12,1053962173398220947),(13,702641815212294172),(21,792726454290980997),(45,13825794191),(46,126457663250575),(49,126457663250599),(71,92369178460297),(72,954862087519273109),(73,386578382959305069783817540949021120692241),(75,589413590835612635616317265528719797256196),(89,82209907429036952849022983),(90,47525377332660032134062993429586116614),(98,135255970693295),(100,1925247),(110,12544200348019135275027),(111,129660319644891343849947155),(122,14942159953224739758086),(144,6678478045741919027240),(153,572024231006421054),(159,140754603008175),(162,14021056788617746849869),(193,67103352950413652806238343),(195,7969961830870668173448),(200,4686036004055449993264),(201,15089819494550180372486),(218,8154415732221512163463),(221,923324245609709713),(240,1148536666664910919),(244,548888),(254,27112816739),(255,26643054691),(256,9445872495206029820064),(257,27381252195),(258,139102651064468),(266,1315075283132653572),(267,1315079681447600132),(277,810742502202318980),(282,1324083581899038726),(283,1324114368627269638),(286,8634116660276118233255),(293,1035923583082487942),(301,7969961801733610061959),(302,7010609517659516305545),(312,9298226493818341236872),(319,1806001728584532012),(325,7969880736940317376645),(333,633900261706276086064218374296),(337,37480722203628425615786028),(346,8744747577974843482260),(352,1720444882952527919),(386,1819486138784964626),(410,10920756244804012417032),(411,11745435798),(412,12752044182),(416,135252682383510),(425,130870721258093759498174490),(431,1108009767241474203),(432,1711436586065240109),(447,8633927506343123763357),(449,9335106447525364908189),(456,12148121757),(457,1153060604975915181),(458,1333156202632519705),(459,1144052860663316666),(466,1148546560659128482),(476,15385147574503235821645),(478,1148557008905191584),(479,972869339471618183),(486,80273342496835),(490,26106183779),(491,887298196832829572),(492,896305396087570564),(493,950348591616016516),(494,124804368744580),(499,1459212463857246212),(504,116561924366468),(514,12027736550504854511622),(519,117661570228358),(520,126457663250566),(521,126458200121478),(532,15053020595190753755202),(534,923326993851793540),(536,990910679572783237),(537,932334193106534532),(540,986377388634980484),(542,119860593524899),(549,12148088853),(568,68629144009654251201440942259461283910),(570,846776247359185044),(571,128452427041132916653998094),(599,981902380739747986),(625,544961945942671368),(628,1720480069539831895),(630,999917878962077846),(633,5152346095370369300684856124219412),(636,977398225181523992),(643,262463237744553761983627837444),(651,1531276106215890964),(653,126941712488478997090025498),(709,196821105041475),(725,16913375373),(730,32040297801484556246286402),(747,972895727750684808),(753,1071984270166769830),(768,16980476061),(773,1639378441399271468),(777,138554371571884),(785,314470321470415540720478142508),(786,13503584176538181550126),(790,131407076245678),(791,139654017433774),(807,1878068121400131634),(835,2433145),(836,1148557009174192318),(837,1153058410315186389),(849,14905536733288342437946),(855,136901949825174),(880,1157563659545428159),(882,1787985130246430726),(888,1153061708313116862),(889,1720444885033214014),(900,1751936540138848260),(901,12148121764),(902,1769950938648330244),(903,1787965337157812228),(904,4612100396326377136148),(905,15237379929192538488851),(906,1823994134176776196),(907,3318039),(908,1842008532686258180),(909,1126026915603955899),(910,15385147558008749203476),(911,140750106255527),(912,186922681524277),(913,3547445),(914,3137845),(917,3481873),(918,3514641),(919,3547409),(920,1751958533056086060),(921,1769972931565568044),(924,3514653),(928,3514649),(929,3547417),(931,3350811),(932,3416349),(933,9371635122109512581172),(934,3547421),(935,3547423),(937,3350817),(939,3219749),(940,3252517),(941,3285285),(943,3350821),(945,3252519),(947,3350823),(950,3481897),(952,3547433),(953,1787960941393371154),(954,1801471740275482642),(955,1783483730447679532),(956,126035017979635242799349786),(957,1819512527466643500),(958,1842030525603495980),(959,14352044320389790793794),(962,14499618272979467206722),(963,14794766178158820032578),(964,14942340130748496445506),(966,1265544484197122068),(967,102770058275970783453151252),(968,17114833069),(970,7674606730970861240456),(971,227057674674255),(972,124826092304153396034289690),(979,3252549),(981,3252551),(982,3318085),(985,815235655193903188),(988,4685936903969973608456),(989,3481929),(990,8120721416),(992,126035018123768025208995866),(993,3318109),(994,14610298737421724516418),(995,66526158282805),(996,9445872495206566863053),(997,14757962780698666025018),(998,15053110685878018850874),(999,972895731307823239),(1001,15384967400829044949012),(1002,1153024870445277344),(1003,14020088513049064480837),(1005,2810153),(1007,3449175),(1009,3514711),(1011,80273342496875),(1012,756685010740740136),(1013,954843394345042004),(1016,1134987379439861884),(1018,1143994578694602878),(1019,963850593599782998),(1020,1035908187637710950),(1021,684627416702812184),(1022,810728206269186100),(1023,657604719426961424),(1024,13209409048328652177495),(1025,118209446748295),(1026,3449191),(1027,3481959),(1030,1531274456948449300),(1032,1053969319149797526),(1034,1652879341253935148),(1035,210563859578960),(1037,3022969),(1038,3481969),(1039,9408979016952604541088),(1042,1860053722890649650),(1044,51177427936563469212387987540404125700),(1047,66527701630993),(1048,83572548050968),(1052,51177427936563469212387987541813526534),(1053,1117012568181407864),(1054,810740302977540228),(1055,1116976830361927800),(1056,1044962122311188646),(1058,209464347951152),(1059,1044962122311188649),(1064,12148088980),(1065,1148546562806874247),(1073,135252682432678),(1074,544968543817842708),(1077,1711436585126060123),(1078,77077654932437604500783254),(1088,15053034108739421585474),(1092,544758907138954726934582444164),(1093,972894631594926276),(1098,1697925787183595597),(1102,9445777897071450554528),(1107,7859069664260307075112),(1116,1720444885033345086),(1118,139103925715089),(1120,1035926876180766772),(1121,8120721449),(1122,119998505593084561080893444),(1123,1148546558712848537),(1125,1148546558712848534),(1127,77380661348778229594685602),(1129,139100369035433),(1131,7969952809929397239961),(1132,77380587498746592842129556),(1134,83572547723273),(1136,4464494909193460293657),(1140,14942340133497879494722),(1150,1035926878865449012),(1160,959366238378991749),(1162,3394583760616229994504),(1164,1153060606586691772),(1166,756688860172288040),(1167,810732055700734004),(1169,1116972980930379896),(1170,66526292500502),(1171,963883583310864535),(1173,9408970012502665863330),(1188,8117540287059636330629),(1201,1540287703718486098),(1202,846776247090651269),(1203,1720444885033271358),(1204,1540282755446382614),(1205,6383316631413488566420),(1206,114860497212369227316109380),(1207,1720444882952806462),(1208,1148538865755750560),(1209,28412966809682178847457288),(1210,108313439240333),(1211,11363577188362718978073),(1212,99517748977817),(1213,9408812373322977894598),(1214,3383639),(1215,3416445),(1216,1071984270166614182),(1217,1720444884832018494),(1218,140203706269886),(1219,1153061708313116883),(1220,66498963579883003948712076),(1221,2810137),(1222,1265563178176757782),(1223,1540282755446104086),(1224,140204713017557),(1225,1531274456680013844),(1226,1148536666665402518),(1227,3383679),(1228,4612235518062315143248),(1229,11363464594523139842073),(1230,7895967663704337744023),(1231,3137657),(1232,140204712886460),(1233,990909030104211609),(1234,3800443658184345960468),(1235,141295700902008),(1236,140204712886453),(1237,8117382627536097214488),(1238,1148539965535879328),(1239,1148557007965823149),(1240,3121461),(1241,1544795152240623686),(1242,3416405),(1243,9445881521099197178046),(1244,3449173),(1245,115465033918161135642271766),(1246,115465033918161135642271814),(1247,1153061709319864508),(1248,135802303979668),(1249,1053944579265732770),(1250,16712007896),(1251,99517748945029),(1252,4612231000717047078932),(1253,262470492037476332793191841836),(1254,17181909207),(1255,1540278906014343187),(1256,17181909208),(1257,117110606307475),(1258,1153060609606779061),(1259,1540287703248216083),(1260,2531449),(1261,990910679707459732),(1262,140200484683926),(1263,135252682129555),(1264,140754602655904),(1265,633901773306272447823716139170),(1266,9335025395928627650708),(1267,1053947328648847525),(1268,3416373),(1269,15385134050510213890067),(1270,1535760461839351828),(1271,104465350074518),(1272,3514709),(1273,1139548159645024417),(1274,127554691555464),(1275,3449209),(1276,544986138151632916),(1277,1265563178176782358),(1278,1540300897388216390),(1279,3383655),(1280,9076798002144061210774),(1281,139102919516314),(1282,140199679279254),(1283,15384967400829514850324),(1284,17114800344),(1285,4686036005155095838768),(1286,4685968442363652587568),(1287,2793593),(1288,118209446723734),(1289,14429741206),(1290,1143998428126150782),(1291,1153060604640207001),(1292,3121529),(1293,127558516768877),(1294,127558517137613),(1295,2531625),(1296,7969714102104837128325),(1297,1387154318989631508),(1299,572024229798330455),(1300,3449161),(1301,37782326446705681365180436),(1302,262468981064678267941168398340),(1303,2150190453584585897409895756611588),(1304,262470492258846274375257702404),(1305,9298212983020935807172),(1306,9335106447525834768546),(1307,959382182505381981),(1308,76170960756907506736398469),(1309,12148048020),(1310,127558517031021),(1311,2793801),(1312,99517748903997),(1313,12148162733),(1314,16980025513),(1315,3121495),(1316,1720513059183648862),(1317,15385147554160458506269),(1318,1711437685778645084),(1319,1531278304836354068),(1320,9335160511064878760114),(1321,140754200363239),(1322,37783433354950489835978772),(1324,12544200349122673680409),(1325,1148555905367113890),(1326,3514697),(1327,810733700538114069),(1328,1612349146651181143),(1329,114860497212360430753120276),(1330,9445786911417061081233),(1331,12617949348),(1332,1477219165248233497),(1333,115459352541690304847102062),(1334,855787294636114065),(1335,12617949357),(1336,562996686222671901),(1337,9445881522749001416894),(1338,114860497212369227316109332),(1339,1053946228801650850),(1340,2531609),(1341,103366241173637),(1342,99517749108884),(1343,11363577184513824161817),(1344,24181099080591836279111688),(1345,1139548159443697837),(1346,92368640614409),(1347,139104932921575),(1348,1139538264241578148),(1349,1720444882952634419),(1350,27808430103891370167140360),(1352,1261030437799796756),(1353,104464342556721),(1354,1925246),(1355,6937173413731375992848760355668055),(1356,135252078149695),(1357,27808430166941764950343700),(1358,1148557008368713906),(1359,1126004373065261210),(1360,1148557009711120574),(1361,1261055726567235604),(1362,1261096412188450836),(1363,1261025489527668741),(1364,972894631594459229),(1365,8707908162161353261224),(1366,1044959372659425413),(1367,10330415389651463372805),(1368,7674638256168252850185),(1369,62870636653085369849487502),(1370,2150158272886700103058918511525892),(1371,1481701871268839432),(1372,990910679572709509),(1374,1126035161941188755),(1375,1387176309222187028),(1376,15790975927630359339028),(1377,1153060609606516893),(1378,62870046267194771252543621),(1379,74357424264355398253084825),(1380,1531305793096949842),(1381,999917878962200729),(1382,972865490711109768),(1383,1540300898461999129),(1384,1540340484101824594),(1385,99517748904069),(1386,15089828501747556081668),(1387,4686036004056188305456),(1388,4686022493256701829161),(1389,127558517104804),(1390,990910679572062229),(1391,563017029335293981),(1392,38388006841633956014825492),(1393,562997787881807901),(1394,10920688686960707051537),(1395,1771072099553707761684),(1396,1333091880732508185),(1397,945894393560854486646461612094),(1398,129757942677573),(1399,117658684162199),(1400,7674638247921580048417),(1401,981901280825409620),(1402,1612349146651058246),(1403,15237506057473788264470),(1404,77379886387346209127006353),(1405,12544348967910376710164),(1406,12544348967910376710169),(1407,140749300949152),(1408,77380661348759536823173265),(1409,14020682989851023999036),(1410,180324604715016),(1411,1720444884832018526),(1412,12544348966810663755796),(1413,703178657696796512912180224020),(1414,140754200477909),(1415,136904701427878),(1416,117657945956485),(1417,66497856833787026402869393),(1418,631419243840446821342454792354),(1419,9445809430515112214672),(1420,187472101801992),(1421,2040023),(1422,9076770979996205965510),(1423,544989986912116756),(1425,12617949317),(1426,1108005919353659590),(1427,118761685827731),(1428,1117010915222388856),(1429,77077654936946151460700308),(1430,17114808535),(1431,9076766473646993842326),(1432,59378191638545),(1433,1144050652847792215),(1434,3468402264857574031380),(1435,103915996954748),(1436,17181909223),(1437,1053946228331790493),(1438,1261021641035620360),(1439,4685936913318305644566),(1440,135253286338695),(1441,9150431836805820104824),(1442,139654017376430),(1443,66497856833789775383339156),(1444,130857454854319),(1445,10066845735),(1446,12617996332616565071891),(1447,6493974569610130817105),(1448,10920711204958843764741),(1449,7969808689242353901701),(1450,9445786904819991314589),(1451,1153043565163184273),(1452,1612356293946564678),(1453,9445732881968514990237),(1454,14429741209),(1455,9076870067985174544455),(1456,1720480069539831902),(1457,1144052858179518559),(1458,972865490711134341),(1459,16711999704),(1460,15386372553602887204914),(1461,1053944579265675409),(1462,1153025969956905120),(1464,138001327235220),(1465,127006345150639),(1466,563017031751532604),(1467,572025880273715260),(1468,3088727),(1469,544992186069606422),(1470,4686036011201805647901),(1471,1697908742404325398),(1472,544987237797478422),(1473,544987237797502998),(1474,9335178504568170520711),(1475,103365905481791),(1476,17114218662),(1477,572025880273731646),(1478,74357129256082150528393366),(1479,1108007568553975958),(1480,124257968619629),(1481,10330559516384411435016),(1482,9076843046387410083975),(1483,9445872475961690423444),(1484,235850613440520),(1485,17114120342),(1486,7969952822025031950489),(1487,1108016365720617126),(1488,1044959369370869893),(1489,9150287690829337960533),(1490,572023678968700950),(1491,77380661366797577248817318),(1492,124807187701924),(1493,1477288985041903641),(1494,180324470497288),(1495,124806717800596),(1496,17181909161),(1497,9076834016644946051240),(1498,1017921279804940452),(1499,1477224662806372369),(1500,1153056756483874976),(1502,127005539614855),(1503,76776087393675866645930069),(1504,1612349146651090982),(1505,1153061709319389359),(1506,135252078354582),(1507,127006345175190),(1508,3375225),(1509,544987237797478470),(1510,4612231001816760033300),(1511,1657394489109307440),(1512,140749233717398),(1513,9408893419422022385814),(1514,9445872497403912102053),(1515,684626311486185496),(1516,17114243222),(1517,633902378211985178799935684770),(1518,2040024),(1519,954842291477291049),(1520,38388006850642804537008153),(1521,1121524410521272344),(1522,136901949825159),(1523,38387453520385336395939878),(1524,1139529467276443796),(1525,9408970012501860516002),(1526,1139539361270186146),(1527,12544348966810663952413),(1528,1135011022027219100),(1529,9445881521099733065823),(1530,1044928033289609351),(1531,7969952822021810364549),(1532,9445872513899606802629),(1533,1720444885033402430),(1534,138004548583588),(1535,9445872506202152796324),(1536,17181909224),(1537,24696938544),(1538,954862087519248519),(1539,3023129),(1540,1116994974048518160),(1541,1072180899670762143335433281556),(1542,1261054627055607827),(1543,1153060607593251003),(1544,1612345298024325127),(1545,887303695062114436),(1546,8117540287063797440645),(1547,62870636594536924620849285),(1548,1144034165945630846),(1549,1148557009710989502),(1550,202326045212752),(1551,1540287703248683030),(1552,1720444884831944763),(1553,1261025489527570439),(1554,1477224662806372377),(1555,24696938576),(1556,208924121587772),(1557,14314948152665208881180),(1558,1711436584052031547),(1559,1711436584052023325),(1560,1720444884831576111),(1561,1148557005348339736),(1562,12617949332),(1563,1612345296145506342),(1564,1135025313731870844),(1565,7859209291242790887558),(1566,1711436584051941421),(1567,10330559509787811454981),(1568,103915996545052),(1569,16980025492),(1570,3088665),(1571,544953148775776264),(1572,1333088032240467993),(1573,16980025508),(1574,140754602655920),(1575,1153060607593250995),(1576,15385147574503101579341),(1577,210015244607582),(1578,544953148775776276),(1579,990910129817288852),(1580,1477224662940590105),(1581,108312969494662),(1582,9076838520244573429910),(1583,118210252152982),(1584,1265537886321934344),(1585,14508622630536774728974344),(1586,66525151657992),(1587,13208364209365737398313),(1588,1720480069539807326),(1589,1720444884026376251),(1590,163423802254450952530827460612),(1591,2941049),(1592,1315079681783144452),(1593,981902380337037398),(1594,74961592143371466978656376),(1595,14295670941),(1596,1720506457818873950),(1597,10920688690259443122183),(1598,14508622639543973983731720),(1599,77078245480477032680317118),(1600,2535571103424878000936832075251758),(1601,12617949347),(1602,14462706768234515324934),(1603,12148039837),(1604,12148039708),(1606,77380661420849021262217422),(1607,69823657410009289765077124),(1608,1720444885033402462),(1609,139654017458350),(1610,1711436585125765173),(1611,1950072384023330824),(1612,7674638256168252850309),(1613,1107989973884592297),(1614,1148538315999994054),(1615,3407993),(1616,563016480049487932),(1617,4746618701734510618323312587325591),(1618,119859250946199),(1619,11745411222),(1620,515044718053547161499015979150),(1621,11140587543),(1622,139104933036248),(1623,113261375840399),(1624,544986138285875220),(1625,1139510222399996052),(1626,544949300283736072),(1627,16980582616),(1628,16980582553),(1629,1139529467276329108),(1630,294039193212828857576277033660397229572228),(1631,633901772789619490874587349136),(1632,972895727750684820),(1633,4685936913315822444552),(1634,74357424381469331744276617),(1635,17114800281),(1636,9076798002144061571225),(1637,1153060609606516909),(1638,1153060607593250989),(1639,1860043277261791314),(1640,117108257226888),(1641,124255820685381),(1642,609136020532996765652402487430),(1643,74357424381469331744276614),(1644,50780529785106249844572200),(1645,196819494387791),(1646,1720444883556876350),(1647,972865490711117959),(1648,981897982155816976),(1649,851250156950986844),(1650,1153042465383112864),(1651,76472675617387814239641748),(1652,6198813158030546354216),(1653,117110136520837),(1654,9076770979996407218326),(1655,7859128219301800099880),(1657,140204712829085),(1658,74355948470780806523027496),(1659,12544200348022960726041),(1660,1720444882952806479),(1661,56826646987983072070380302455355416580),(1662,10810269458237556883522),(1663,4686022493257306194000),(1664,56494725391962349291945290659000385542),(1665,99517748977797),(1666,4685936913315822510097),(1667,180324470562833),(1668,1053947328783098033),(1669,572023678968700953),(1670,226504764604424),(1671,1153060608667197628),(1672,1616862093402554430),(1673,180324604780561),(1674,517249969098023311461261407400700556984364),(1675,572025880273862718),(1676,972895731307487380),(1677,990910679573217413),(1679,1261037034668236822),(1680,139654017433791),(1681,7822126636516986896468),(1682,1044962118485704840),(1683,999920078052130897),(1684,544759511306622050728527675525),(1685,1153061708312993982),(1686,14094060152324136845406),(1687,139654017433777),(1688,8523368657784919343254),(1689,8560239617486827618436),(1690,1153060608667254941),(1691,1153060609606779037),(1692,135254091743382),(1693,103366241099924),(1694,1148536116573946006),(1695,7969754636150751002757),(1696,9076770979996205965462),(1697,118757524684948),(1698,136899466543252),(1699,140754200355032),(1700,972894631594926228),(1701,1612420065151172678),(1702,202315508604967),(1703,1153043565163184285),(1704,972894631259308180),(1705,9076798002144061571207),(1706,8191327264457945718919),(1707,1139529467276443844),(1708,8560307180278941778052),(1709,9076770979996205637767),(1710,139102651064516),(1711,1261025489527685137),(1712,1387190602873348146),(1713,117108257128581),(1714,139100369002644),(1715,1126035161941164083),(1716,9445872513898734117019),(1717,1139532766281138329),(1718,572025880273805374),(1719,140203236147369),(1720,118211661512857),(1721,127558852575396),(1722,139104999932085),(1723,12550840489),(1724,127005539770518),(1725,1153061706366836926),(1726,4990022473165680938140083596443780),(1727,77380587570808037050065092),(1728,1720444884026613847),(1729,138554371571901),(1730,9076798003793396162695),(1731,959366238378950809),(1732,990910129817165977),(1733,9076798003793396162710),(1734,17114833111),(1735,972895727280791687),(1736,118757524684936),(1737,136904768659609),(1738,1130524467044843668),(1739,1387207095547764756),(1740,990910679237263455),(1741,14094852773213029195801),(1742,127006345150630),(1743,9408911461862038323398),(1744,1540281106178916377),(1745,887308094182588581),(1746,7261357683376656222098046144528388),(1747,15503769769),(1748,14021002745424701399110),(1749,64381498707634834069553192),(1750,981897982155882520),(1751,633901773896631326170330546338),(1752,14020088513049064284205),(1753,544987237797503001),(1754,140202162569369),(1755,1017926228882333860),(1756,1017926227338756229),(1757,15385147558008279416877),(1758,16040902799),(1759,1153059509826347168),(1760,2576128491667288936085707345477676),(1761,1053962173599064197),(1762,1153060609606779053),(1763,135251877028009),(1764,1022438075987951764),(1765,16711876777),(1766,1612345298024448007),(1767,972894631594852373),(1768,2039961),(1769,1153060603365105713),(1770,9076770979996205891737),(1771,139104932790487),(1772,1540282755446358023),(1773,9076870068535265902742),(1774,135255904018601),(1775,76473819410087179642486934),(1776,6247145584145743035067464222392326),(1777,5172633493308538060473234124062742),(1778,32038674249289998237229062),(1779,139104933036247),(1780,262470492037476332790507159556),(1781,1697874653382606856),(1782,544953148775759880),(1783,122060287959187),(1784,680110066334113812),(1785,140754200477865),(1786,1139538264241643693),(1787,107764153352301),(1788,1044931881915957381),(1789,1477240606530576454),(1790,1153061705090981983),(1791,136905708208297),(1792,130306356584580),(1793,17114800343),(1794,1153060608667254963),(1795,7822122094977765023765),(1796,10330307299411780313096),(1797,972894631594533012),(1798,609136625549358436973200851078),(1799,761196308224704647),(1800,954848886466486293),(1801,262471399174598936929398964252),(1802,609136625549358436971187585158),(1803,1153051809486839968),(1804,1062977068563013765),(1805,940927526516756041472816939028),(1806,1697926886695206991),(1807,1540300897388216399),(1808,29924124151775902954856469),(1809,14647012045846229434372),(1810,8560329705974398263431),(1811,163423802254450953630540414980),(1812,14610393324560650289196),(1813,9076870067985173766183),(1814,7969952794534355206277),(1815,1540282755446358041),(1816,1540300897388216345),(1817,7969714099905612619911),(1818,1720444885033345118),(1819,13909259409475521249300),(1821,202317522141229),(1822,15973802153),(1826,1121515618052923526),(1827,1139529467410686085),(1828,202317522247757),(1829,135252682383526),(1830,2150190453584401461496005454520324),(1831,1319612968828518444),(1832,1711436585126027349),(1833,2150158270771006118243477641109550),(1834,3468379737510031597576),(1835,118210252030105),(1836,1333091880732491801),(1837,1387199398966370354),(1838,2251609940426824538008949281472556),(1839,1711437685778645052),(1840,129757540286501),(1841,1387199398966370324),(1842,17614096554156082120614521895129235460),(1843,1387141674538803236),(1844,14647174208971610841094),(1845,21103644603738431038246131261432184836),(1846,1540300897656692806),(1847,117661570228375),(1849,14647106646730057334788),(1850,1261030437330010132)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2614024,get4 s2614024 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2614024 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a5208cc0370385 0x190c2e440c98192 0x6b630b8b07024f 0x97e16182c90b91) (w 0x5ca143c1130e1d 0x952147c06702a2 0x11a431f4437809e 0x134713443b88e6)) (q (w 0x25f424d8b8309b6 0x17c60f486831056 0x137a2fdc14f18a9 0x17f656a87190806) (w 0x17fe0a286050c81 0x17e413e87751049 0x1dd628988248dbf 0x15a426d846f1921))) (q (q (w 0x1e1c3f7853c8f4b 0x137c0338436904f 0x1b7a21bcad50e32 0x1a645ba46df8bee) (w 0x22da458c52d10ef 0xaec11b48f397b2 0x4f2483c25304ae 0x246e6218c4b0072)) (q (w 0x95a499c6ff0b45 0x13c129493f80e6 0x54403384df12a7 0x85c13a830492af) (w 0x256e34d86ba84eb 0x85c12a8273046d 0x241a512c90718e2 0x171423784290ece)))) (q (q (q (w 0x53c73a4a578bea 0x1a0c41b8743151f 0x2aee17083c6952b 0x10dc38c8c7112ad) (w 0x85c4ab44378ebe 0x9dc36f875b000e 0x1a8c412475f92fa 0x1d843ae8a248d47)) (q (w 0x1d7a4abc70d0e2a 0x20ac41b87710622 0x2c866208c348ebf 0x10dc3af84290a66) (w 0xc4441b8771124a 0x1a0c415897d1b42 0x42408280f30936 0x31c412a475f81f2))) (q (q (w 0xe1c61a4b6f84a6 0x16842aa89549777 0x1e841ba86ff0d7e 0x9f413b88af12b2) (w 0x1c540ee85f30bf2 0xff428581750852 0x1d7c25d807907c2 0x12c433d856d1b42)) (q (w 0x26d43a1816909aa 0x4142b0882d12fe 0x249421b84df08da 0x20ac4be810901f2) (w 0xc4434188370ee2 0x36cc54a814f0936 0x137c20b817284ef 0x53c1bac49b097e))))) (q (q (q (q (w 0x26d43afc8370e86 0x1a0c415897d105a 0x4145dd88a0952b 0x9de13b8a9501e6) (w 0x253a638c6b70645 0x322e19f86770ce6 0x9fe1bb827f0f3d 0x3244629846f1395)) (q (w 0x7742cf479f87a2 0x316428581770916 0x5a426a84d900f2 0x25f425883750ac2) (w 0x1d0c24d84bd0a56 0x20ac41689b5106e 0x19ec341883514ba 0x1c5418243759b66))) (q (q (w 0x1a5c1dc8428860b 0xa6a678c5630ad2 0xa6e0f987050aaa 0x15ac6d08c510851) (w 0xea433986ef0d2a 0x242c678890d0dfe 0x13542b08a5f0536 0x20ac4be84370962)) (q (w 0x126c07c88370ee2 0x20b46d988fb120a 0x42c33d81690d06 0x241a1bac27706ea) (w 0x1ccc23987610b8e 0x94c12b82bb1396 0x30fc0e68172886f 0x36cc1ba810900da)))) (q (q (q (w 0xdd634188370e86 0x19444f187d50685 0x32438286cd078e 0x2e2c164879e8fab) (w 0x25f43af479f9922 0xdd4472810b1056 0x9dc341882d136a 0x221c5ec889a84ef)) (q (w 0x1d543b18a248ebf 0x8da61fc77f0f8a 0x289211bc2510b8a 0xf5410187550ece) (w 0x20942898c3e87ab 0xf564ab80db07aa 0x1d9e1f283f51bd1 0x126c3418ccf1055))) (q (q (w 0xf941fa83d4987f 0x20dc3b8882b0936 0x105c02684470d06 0x20ac4be84db187e) (w 0xf565c1849b0d06 0xcfc4b086511ae9 0x243261fc30717b2 0xf2a61fcc3f1736)) (q (w 0xf52667c3890e0a 0x4a45dd43d583d2 0x82c4654cf191e6 0x243445183a913ba) (w 0xf52678c0c919e2 0x26d425e84bf04ee 0xf5624d8683105a 0xc9c1e286a913cd)))))) (q (q (q (q (q (w 0xe246ba8705199e 0x25e44578b0912aa 0x241441282ff03f2 0xf542fc85f71126) (w 0x26d425e852b04ee 0x126c341882b105a 0x8c44e543d58192 0x1b943bb4d1d8802)) (q (w 0xd2e1a588248dcb 0x119e233846f1839 0x221c44c8c331135 0x30ce1d4833c983b) (w 0x33760d68b4b19b9 0x6a71cc2490bc1 0x29241e24e3f82ba 0x31a419e4a498d9a))) (q (q (w 0xa42720c6510d2a 0xcfc1d183a70412 0x37a2721c0c9067a 0x14d6087852f0a6a) (w 0x39c600f802504ad 0x209273bc3f50a69 0x324273cc5f90bee 0x2c84299852d14ae)) (q (w 0x94c02680f303d2 0xf542f8801f004a 0x126c4be84db0622 0x20dc3b8882b132e) (w 0x295e13b8b830d06 0x39e436784670a69 0xe2419482ff0cba 0x136c29580f303d2)))) (q (q (q (w 0x39da233c49b12fa 0x295c29b846712aa 0x25f440e84db009a 0x2e0c415883301ae) (w 0x9dc0f4849b0d06 0x2dba233c31107aa 0x1dda52bc7150eba 0x2e2c61783730592)) (q (w 0x1dda590cb7d1922 0x7e46674e7785c6 0x39f60798c429cf7 0x226273fc31107aa) (w 0x241a590c8931642 0x2dbc1278e8187f6 0x51c0fc818100ca 0x136c02688370ee2))) (q (q (w 0x126c341882b12fa 0x83c51d424f9706 0x7e40c0806504ae 0x1a0c41b8771028e) (w 0x1c343b08311049e 0x1c3c59087150eba 0x126c4be84db009a 0x20ac4cb81e91706)) (q (w 0x93e341882d12fe 0x2c862f98a4d12a9 0x1347138e7f049d 0x25f425d84db004e) (w 0x20b441580d7136a 0x7a424d86831706 0xc441ea80f304ee 0xa5c191424f88ce))))) (q (q (q (q (w 0x1a7c61044678422 0x119c16087769843 0x11bc34e84288583 0x95a73fc6dd0db6) (w 0xe7c3bb8211082e 0x1dc461082c11cfe 0x111c4cb88370e46 0x20b44da84bd097e)) (q (w 0x136c02687190e1e 0x126c341882b12fa 0x1b72160c1e91706 0x3a0e3bb839f0c3e) (w 0x1ddc18d839f1515 0x8da3cec79d06ee 0x14f211bc27305d6 0x1e7411b8d811c92))) (q (q (w 0x388434e8824846f 0x3fc24d83e10ece 0x1e76013895684e7 0x17c44518dd31ce1) (w 0xfec3ce84bb0a6a 0x7a40c0806507ea 0x26d441b8771028e 0x25f426d804d105a)) (q (w 0x221c24d86831056 0x2e0c06b80f3120a 0xf5444381f90e0a 0x1f526e9c24f04ee) (w 0x19747214e49989e 0x1b4430786cd0ca2 0xc74738c3650e0a 0x2e0c0a382c10606)))) (q (q (q (w 0x12f429588370e46 0x314c41689b50936 0x3a16341882b132e 0x3a141098e710645) (w 0x2e0c41b8723028e 0x26d424d84bd0a56 0x3a0a738c683105a 0x314c38782111842)) (q (w 0x13407f8113132e 0x1a0c415897d09b6 0x3a02741cb830936 0x20dc3b88e85882e) (w 0x3fc089870d0ec2 0x20ac4be84db009a 0x3a1e5c1849b0d06 0x3a1c25d8c21046d))) (q (q (w 0x1c8c3b88c531d06 0x265c41689b5106e 0x4443588833103a 0x1d840c987f30e1e) (w 0x136c02681130e1a 0x126c341882b12fa 0x7a473880ff1706 0x255a11bcdd304ee)) (q (w 0x8b412983fb004a 0x3cc0c0833900ca 0x35c5c5839b03f2 0x7a41ea88871216) (w 0x1dc40a3824f04ee 0x25f426d804d106e 0x2e0c24d86831056 0x54c5c1424f846e))))))) (q (q (q (q (q (q (w 0x17d4648895492af 0x324429783769ba7 0x1e6c48385c51a3a 0x119c3bb87310ec6) (w 0x94c12b83010576 0x84c011831f0646 0x265c41b87230ee2 0x20ac4be84db009a)) (q (w 0x12f425f84471706 0x1a0c41689b50936 0x17144ab82c08b8b 0x20ac4cb8dd303d2) (w 0x14b43e042c18d06 0x31440e8846f0f8a 0x171634b8b8b1922 0x2094221869d0f89))) (q (q (w 0x9cc71084bb0846 0x7e40c0806507ea 0x1c3c079849b1132 0x255e0f4811301fe) (w 0x22c46108c510f3d 0xc5c18c89570d2e 0x29744da81470422 0xb040268dd3106a)) (q (w 0x20ac4cb897d09b6 0x126c5c18683105a 0x6040328e808f3f 0x1e7c2e2889903f2) (w 0x3fc387870d0ec2 0x7a416080f30226 0x20dc3b88147105a 0x126c4be84db009a)))) (q (q (q (w 0x20ac4cb8dd31706 0x9dc11b824f0d06 0x93e6218886846f 0x1ddc68e8763120d) (w 0xd1c36d42c184a6 0xb1c31e45c58d3e 0x3a1234fc2e504aa 0x30ca3cfc70d0ec2)) (q (w 0x1a7c3bb48b18ce6 0x14b4412860b0602 0x1d9c20a81fd0a26 0x1c5420b880f07f6) (w 0x84c10887190e1e 0x255e22381e90936 0x26d425f87710f3d 0x25f426d804d105a))) (q (q (w 0x20dc5c1849b1056 0x14b41bb479f8d06 0x1cc4160879b0a5e 0x94c12b84670576) (w 0xc8c180879f0046 0x1dc40f48957063e 0x20cc40e88370e46 0x26d425e84bf088e)) (q (w 0x25f426d804d105a 0x2e0c24d86831056 0x1fb41fa877e88cf 0x16d23cdc4470a7a) (w 0x20943cfc3f507f6 0x111c3cd86b512af 0x1e7c3c486a298a3 0x54c23346a387ea))))) (q (q (q (q (w 0xbfc61944679706 0x119c4ac8e790ce6 0x1a0c5c1882b028e 0x8dc13b849b07aa) (w 0x119e339834287ab 0x30ce17582e50eed 0x3476299852d0f89 0x22ba174c2e91ced)) (q (w 0x23544498959118e 0x79c05a4dd38192 0x399e1b48e669ce3 0x1e761fd84170f39) (w 0x1afa3afccf10ebd 0x39c273bc69b06d6 0xd3c221842300ee 0x1f341a8853d04f2))) (q (q (w 0x76a1a7c7f30a26 0x76a162c2c3058a 0xb1412882bf057a 0x2d21a8c74f0ee2) (w 0x2d63a783510742 0x79c05a85150329 0xc0418b890700ee 0x388468e834f104a)) (q (w 0x1d3c3b883f507f6 0x64c24d897d09b6 0x1d443a287290f46 0x44c38687610e1e) (w 0x12e40888dd303d2 0xaf40f381da816b 0x30a0edc2e9057e 0x30e16281e70392)))) (q (q (q (w 0x20d452e80b5106d 0x25f426d804d01ae 0x2e0c24d867d1056 0x76c0618254816b) (w 0x209428c86a10eee 0x1d9c10883170132 0x105471083e11d0a 0x1c9c088849b082e)) (q (w 0x1c343b0870f0ea2 0x7a406b804d0226 0x1d3c3b880b50976 0x20b44da88370e5e) (w 0x20ac4be84db1ba6 0x4445c1849b0cfa 0x2d61ea823704ee 0xfd43ce85350975))) (q (q (w 0x17c400386df0936 0x20dc3b880d703d2 0x136c026882d136a 0x126c33e882b12fa) (w 0x43c3af40079706 0xf5411b8277000e 0x1e05a8b83028e 0xc7205ac6c70b7d)) (q (w 0x1d9c18186a30696 0x228a061c49b0f3e 0x310c48641c991e6 0xff406141db92c2) (w 0x8de7318bfe8187 0x1d9a15fc555115d 0x64a162c3e107fa 0xb1421484df02aa)))))) (q (q (q (q (q (w 0xba607f849b07c2 0x254a1a5c56b0aca 0xd3e0aa84df008e 0x15ac2b284290326) (w 0xa6c43f43518936 0xf5601a883c8743 0xea460d45138b7e 0x55426f45158ce6)) (q (w 0xc0c38c80c30a33 0x126c191831d0426 0xef2061c42912fa 0x224c4ac895503f2) (w 0x209229ec0c911aa 0xb1c0fe82510626 0xa8c172863b0c36 0xd9c1b6877d0f96))) (q (q (w 0x30c21488270f0e 0x111c24d856b11d2 0x126c25e84bf0a2e 0x29ca061c53d03d2) (w 0x17c633982c78752 0xcea350c1e90695 0x231c351c20b0412 0x226445a83a90ce6)) (q (w 0x21f2363c0c912c2 0x17c447188bd176e 0x159425d88270886 0x1b1c38286a10ad6) (w 0x126c29e80c30222 0x3244be856103d2 0x1dc4415800704ee 0x20b44da88370e46)))) (q (q (q (w 0x20cc40e883514ba 0x1ac21040c38d06 0x8441b683228dbf 0x1c2b680c28e53) (w 0x1cbe2b68dd28187 0x1cbc3a2c56b0851 0x1cbe0f483030e32 0x15ac21481530e31)) (q (w 0x39e418e8c5109be 0x12f42998bef0e5e 0x25f44da84bf0a2e 0x20dc391882d1056) (w 0x1cbe24d81e90d06 0x1d4611782e504a9 0x30a23afc9cb00d6 0x10c21047678d62))) (q (q (w 0x11b43cec46909be 0xc4c3b3875f0f3f 0xd3c10881e90602 0x31443ce875e8ecf) (w 0x1d9c73c831d06d2 0x2974397834f0422 0x12f42998bef106a 0x25f44da84bf0a2e)) (q (w 0x1c8c416897f1056 0x7a434188370ee2 0x2e1c68b472f8936 0x17d44498dd303f2) (w 0x1d7c16084368ebf 0xd941b782e10576 0x94c12b864b0602 0x84c011831f0646))))) (q (q (q (q (w 0x145c299872f0002 0x1dc40f484bd097e 0x20ac4ff88370e46 0x1a0c41689b517de) (w 0x11241a842c18936 0x191c25c86bf0be6 0x10de0f48317062a 0xd4629981e906a1)) (q (w 0xc5421b84bb1852 0x25fc41b8771062e 0x26d4358882b12fa 0xb0424d8683105a) (w 0x39e44be86a0886f 0xea437746a18936 0x10dc350472f8ce6 0x30c16086831056))) (q (q (w 0x1d12350c277000e 0x107a3a2c1e90326 0x7623afc3fd00d6 0x65417182bd03ce) (w 0x7fc412869b1396 0x13c201804904aa 0x25f40aa84df008e 0x7a421487530e8e)) (q (w 0x1dc40f48d1d1cf2 0x20ac73c88370e9e 0x14cc287849b0d06 0xd4410887450ad6) (w 0x1a8425d850f0a66 0xb0407f84371cf2 0x20dc3b8800704ee 0x30c5f7882b12fa)))) (q (q (q (w 0x126c341882d136a 0x307c20b8a248093 0x1c6406d80c389be 0x30fc5c48a14832b) (w 0x14ac2b681d9983a 0xa40118253045a 0x1d743b28195003a 0xbfc0f487890852)) (q (w 0x145c41b877112fa 0x26d425e84bf088e 0x15ac24d8683105a 0x79e3ae8274832b) (w 0x1e2423684690dbd 0x14000834f03ce 0x12fc28b8447032a 0x1dc44da8a5d097a))) (q (q (w 0x1a0c41b882d106a 0x9dc4be81e90936 0x14f20cac049000e 0x79e00382770ada) (w 0x6560f381951791 0x37e0c7815301bd 0x137a0c7c3fd0a31 0x79e0358b6f0096)) (q (w 0x1e7c3c4875d07fa 0xb1c48642758002 0xb0632b8705060e 0x76416083071215) (w 0xa40118253045a 0x7a406f8719003a 0x10a4413856d0ac2 0x12f422382750a56)))))))) (q (q (q (q (q (q (q (w 0x20b44da84bf0a2e 0x65473c883514ba 0x20dc3b8882b12fa 0x7a400380490d06) (w 0x1c2b5849b04ee 0x5640ae87f0832b 0x29f41038bd303b3 0x25841838a3b15a6)) (q (w 0xb06064890b1132 0x15942b582751bd1 0x1d743b280c2858f 0xb1c474827501ae) (w 0x2432061c565004e 0xb043828c430be2 0xd3a13ac0f30ac2 0x3641828a3b041e))) (q (q (w 0x3cc0f4827d1cf2 0x3f429a427d92fa 0x9dc2b68274858f 0x6560ca8049000e) (w 0x226c47181f9172d 0x2cac1e242758e0a 0x3982182c0c903f2 0x9d448643518c06)) (q (w 0xe9606483a484eb 0x28e2148c0c90521 0x32440844038192 0xe0e0648382886f) (w 0x28ca1bfc0c906fd 0x32453b45178192 0x14d60648b3a8a33 0x2d5229ec0c9103d)))) (q (q (q (w 0x3244f345f18192 0x1b7e0648bec8d43 0x2f4a3a3c0c91469 0x32457c474f8192) (w 0x3e064800e8ea7 0x2c023b2c0c914c9 0x3244f147678192 0x1e7e0648b6a8f3b)) (q (w 0x6200ac0c90029 0x32442940198192 0x1f2e0648b2a8f47 0x232a3e6c0c91945) (w 0x3241de47f38192 0x204606488ce877b 0x342240fc0c91179 0x32446348278192))) (q (q (w 0x214e0648dae907b 0x370a45ec0c91385 0x32411e48c78192 0x21b6064886c847b) (w 0x85a064c0c91bbd 0x9f448248cb853e 0x9f41f080c284fb 0x1c0f4849b004e)) (q (w 0x20ac4be88370ee2 0x124341883514ba 0x79a013c24d06ea 0x1cdc3bf875b08da) (w 0x408a827d0e6a 0x164be81e9000a 0x18e431282e50c81 0x137c41286b30832))))) (q (q (q (q (w 0x31b47138a2501b2 0x374c3c4881312fa 0x94483411583d2 0x1d8c0ff8115003e) (w 0x15ac6e98d1d0eb2 0x143c29980050ada 0x207401384bb0a6e 0x20ac4198771136a)) (q (w 0x6543418837105a 0xdd40f480490936 0x1462002c24d000e 0x7e418283c905a2) (w 0xbfc52040278dfe 0x17e44828e790d7e 0x20b44bf882b0be6 0x14dc4bc88ae822b))) (q (q (w 0x2ee45d941e785fe 0x9f618386730752 0x1d643878217069d 0x126c2ff8c3d1866) (w 0x9341ba81e90092 0x25fc4da88370ee2 0x2074415897d105a 0x112473b86831066)) (q (w 0xdd40f480490186 0x20dc3b8824d000e 0x2974415897d12fe 0x12ec08780fd106a) (w 0x1a0c41689b50a6e 0x2eec45b40c38936 0x43e01386f081fb 0x85e37f81f90f96)))) (q (q (q (w 0x3f410b8bbb10fd 0x197456340fd9912 0x19cc1d4872f0792 0x221c0fc890d0dfe) (w 0xdd4061856d01fa 0x93400385610092 0x1600285c301e6 0x241473c81e70229)) (q (w 0x1a0c41580051126 0x93402483750936 0x16126819501e6 0x4a4096811d1c7d) (w 0xe4440840c399e2 0x226c43f86ff060e 0x30e07e8c890186 0x33c441e800d123d))) (q (q (w 0x30c443890d1146 0x1a0c41689b515f6 0x1c2b0804906ea 0x1ff2002c005049a) (w 0x140ca4049801e 0x934003856d049a 0x1e3988c2a800b 0x1fc2061c2c7097d)) (q (w 0x5ec2d040fd82b2 0x8241958a0502f2 0x1bdc4d78811040e 0x543fc4115860e) (w 0x22120cac00f0032 0x1c2a0f3c00504ee 0x2bbc18388110432 0x8245c4427797b2)))))) (q (q (q (q (q (w 0xc1608589f8858f 0x14d21bac90d1136 0x1bbc178865d058e 0xea437f83c9078a) (w 0x112652f81f30ce6 0x22ec3e586ff021d 0x43c4da8ac8821f 0x126c34181f9105a)) (q (w 0xe141d2410f800a 0x1ace1e483cb0bff 0xbd428c83a50789 0x1b02359c6b305e2) (w 0x8841b2832b1bee 0x41462046bf9a76 0x1afa385c8991a76 0x26d44bf84bb07be))) (q (q (w 0x79c24d867d105a 0x79c079870b01e6 0xd2c25d470b9962 0x20b441589b512fa) (w 0x126c0f488870cfa 0x5402447378e16 0xbd41d240498032 0x1cda3adc3c50796)) (q (w 0xdd40f385610892 0xdd6658849b0e16 0x2282087c561021d 0x23940888449907a) (w 0x20b44da84bd021e 0x126c45d88f90d06 0xcaa087c375000a 0x85c385c20b040e)))) (q (q (q (w 0x1cba10bc56101e6 0xd944bf86bd0d2a 0x1bfc33e875b105a 0x1cde2b0890b117e) (w 0x26d44be82e90975 0x126c33e882d1056 0x5a40f485650ad6 0x43c10b81f90e6e)) (q (w 0x36ec4e5421786ea 0x1afc1a5890c85d3 0x25fc4be84bb07be 0x19f4416882b136a) (w 0x126c079821712c2 0xdd4087816903d2 0x85e10582c6821f 0x3072087c10f1961))) (q (q (w 0x1ac425883a10222 0x12c414d8a5e858f 0x27e407982c71aca 0x158433d849b09aa) (w 0x1fa2163c1e7021e 0xf221a5c00f0032 0xdf41bac3a5117a 0xe8637c875b071a)) (q (w 0x268235fc8bf03f2 0x228439bc38f0aaa 0x3cc01388e50222 0xe944da86f1097a) (w 0x22ec3418791105a 0x9e37c80050936 0x1e4445e83a50785 0x1be41c48d771906))))) (q (q (q (q (w 0x4c39b801a8f97 0x4441d08017001a 0x1f2c4fc86bf03f2 0x43c2b0849b004e) (w 0xd6c45e4027858e 0x155450b83c5037a 0x9d408888b7071e 0x1c14471816901e6)) (q (w 0x35dc45e427583f2 0xe8c45e435b999e 0x2bfa1d0c3cb078a 0xe841be86df117a) (w 0x23e413a89f88d7f 0x1424d82c7004e 0x267419d4027821e 0x21b4148830d06c6))) (q (q (w 0x191c18d410f8ce6 0xb1e2f48d7284eb 0x137a13ac2750d79 0x444443473787fa) (w 0x299a3e5ca5f10fe 0x77c62a48138442 0x23a611082c6919f 0x2472479c6ff0d65)) (q (w 0x22841c8874f1a06 0xc1c00288bb03ce 0x824577833e92a7 0x9de37f8276933b) (w 0xeb41d2837f08e9 0x9de26a827688eb 0x1584013853712a6 0x25941fd87f8935f)))) (q (q (q (w 0x8e412084df06fe 0xd0419d814702b2 0x4a4339830708ea 0x19f4415897d0e16) (w 0x126c09481ed1c1e 0x57411f8a0486ff 0x474096801b08eb 0x254c4d7837f10a2)) (q (w 0xdfe18380270a6e 0x1447b811503cd 0xb0213bc27712a7 0x11d43f842c182d2) (w 0x454160811d025a 0xc1c1bf895304ee 0x456013852b0ac2 0x1d6c1bd838b06e9))) (q (q (w 0xb060f982778dfe 0x228c45f800511ca 0xdd608a80270a6e 0xdfe37783ad10a5) (w 0xdd448586a50dee 0x158408a88bf0ce6 0x347a08ac0270a56 0x85c1de4375829e)) (q (w 0x19cc351827688eb 0xb0443f42778752 0x42c54a475b9106 0x79c3ad811512a7) (w 0x26be28a889892cb 0x26bc4e1c14f119d 0x15844b281110a6e 0x11224b2c115004e))))))) (q (q (q (q (q (q (w 0x1413b84499176 0xbd452d49af83f2 0xe8439783c917e2 0x227c4f1c6ff0752) (w 0x45418886b1135e 0x7e400284490ac2 0x145436349af92ca 0x25940b48561135e)) (q (w 0x25960fc89648d8f 0x278a4d7c51511ed 0x144d7851511be 0x4540d083110ac2) (w 0x259401386c70a6e 0x1b1e1c38812822b 0x24340138537116e 0x259608a800511f2))) (q (q (w 0x369c4a7495392a6 0x137c60f83f3135f 0x24a41f2870f02a6 0x12fa4f1c49b031e) (w 0x25f44f1818f0e8a 0x19f4416882b136a 0x126c4a9856b1a3a 0x24a400288f90a1e)) (q (w 0x259408a80270a66 0x7cc070891a8e8b 0x234c6ba835b0192 0x14ac258890d03b6) (w 0xe82064c96111c6 0x22da0edc1f3071e 0x42c38281db1386 0x1447c80270192)))) (q (q (q (w 0x226c3a2896111c6 0x7e435f4027822a 0x9c47187050193 0x1447c874512c2) (w 0xbd40874027822a 0x43e1d483c305e2 0x2e0c08ac14717b1 0x254e00288e50e8b)) (q (w 0x6a436c3a510d9 0x25960078019002a 0x221a3adc14f0eb5 0x9c5c18115029e) (w 0x21b40a38b82822b 0x1bfc1d483c905ea 0x1d144a981f9117e 0x281208ac027022a))) (q (q (w 0x22623a2c20b0412 0x1a643e04953829e 0xfd416280c28f83 0x1d6a061c52f0936) (w 0x1a0c41689b517de 0x79c24d80271706 0xe34087475b822a 0x53c44c86ff0d4a)) (q (w 0x51c26a874510da 0x79c0138b830eb6 0x278e6d3894c8eb7 0x369c45688d11079) (w 0x11245e583f307f6 0x9c224c0050936 0x4563ad81150222 0xf224f3c30f1af1))))) (q (q (q (q (w 0x27e637f83a905ea 0x1d6c0138bcd0891 0x7e423a4115822a 0x27e4436444991ee) (w 0x7e45c181470e8a 0x9c08a80050892 0x54c06141158eb6 0xd2e00a834a8893)) (q (w 0x26ba3a2c3a30521 0x1b7a3adc3f307f6 0x136a4d7c3a117a2 0x1a0c415897d0eb6) (w 0x126c013811511f2 0x4562b68027800a 0x23ba3adc52d12ad 0xe6c0a383fb178e))) (q (q (w 0x45436d8b8309b6 0x7e465988f70d2e 0x265c0f388bb01e6 0x1a0c415897d0936) (w 0x30a4abc027000a 0xe6c4508a8b01be 0x239c1838bc712f2 0xfec477849b097a)) (q (w 0x2e0c26d8147009a 0x25f44cb89570ada 0x20b44158835136a 0x126c0f388e50d06) (w 0x2262061c027000a 0x9046ce40df849e 0x255e07087fc849f 0x28161038c4b11bd)))) (q (q (q (w 0xd0411c85191381 0x3cc0a788830672 0x2e0c0a38b8b0736 0x36cc06f4a17804e) (w 0x30c08a8a1701e6 0xf3c0a982c481bf 0x126c4be8a1789b6 0x20ac29689b5097e)) (q (w 0x19f46588b83105a 0x2dc44ea4a258936 0x291444c4a338712 0x37c51280c31b66) (w 0xd8c14840df822a 0x76e38281da946b 0x9c06f8d0b110d 0x1d161d3874481bf))) (q (q (w 0xf0251cc1f901bd 0x2eb2130c32f04c2 0x2ddc4308a418972 0x9841b2838716fa) (w 0x29740c08065010e 0x2e0c1cd8835028e 0x9c5c58a250cfa 0x30c06f81151472)) (q (w 0x383c07e8e4284c3 0x8644e08c43060e 0x27ba07ec32f043e 0xe2459b83a7177e) (w 0x9c369826101fa 0x3f606180df1472 0x9861f983fb13c5 0x136a1adcc8306b5)))))) (q (q (q (q (q (w 0x19f4415897d04c2 0x99a130c35b0936 0x1fc445e823b00fe 0xde459b832511be) (w 0x4b451282610712 0x28e407e80f3023a 0x3f608a80df0186 0xf0412e82650bc5)) (q (w 0x2e2c648839b0c2a 0x242c38283a08477 0x2dda11dc8bf0476 0x20d452e8a251482) (w 0x97608a867d004e 0x9744858705135d 0x2304434823b06ca 0x136c032808707e6))) (q (q (w 0x51c4be89970302 0x126c33e8b831056 0x37c08a81f9117e 0x8ee07e80270186) (w 0x2e9445f8147135d 0x3cc512890b0e0a 0x45407e81f90476 0x30e01380c301be)) (q (w 0x1c6206fc3e51569 0x1b6207ec0f90212 0x17a4136423b8c3e 0x110c21142438486) (w 0x126c34b875a84bb 0x2d146ee426187a2 0x982132c6771b4e 0x9861e782c50606)))) (q (q (q (w 0xf12162c61f0c75 0x1c3c68e43258dbe 0x12fc25d80ff0226 0xee429682608bc7) (w 0x11bc130c5e30d2e 0x136c02689971922 0x126c3e389b512fa 0x3fc08985068773)) (q (w 0x2ddc25e8db10b8a 0x324402682c90772 0x25fc4be899709b6 0x2e0c416882b136a) (w 0x1a5c5c5867d0f8e 0x45406180270936 0x22b40ed894c8773 0xfec3adc2410412))) (q (q (w 0x39fa3e3c39b0672 0x60403287c704ba 0x44c026871903f2 0x136c07980ff0222) (w 0x25f44cb8a5d097e 0x20ac41a8147136a 0x126c33e8b83105a 0xee408a80c3004e)) (q (w 0x76a12ec16903d2 0x42c3e588991106 0x19f441689b5097e 0xee406183110936) (w 0x1a74696425d84ba 0x11241e7879b0eb6 0x1340a383cf07f6 0x25f44cb849b09b6))))) (q (q (q (q (w 0x2e0c416882b136a 0xee408a80270cfa 0x76c43f425d84ba 0x1e621dcc8991106) (w 0x37c73f864703a2 0x12ec1f08e1f04e6 0x1340c9899701fe 0x126c25e897d09b6)) (q (w 0x19f45c1882b0327 0xc140f48115004e 0x30c12e849b141e 0x387c4da826084bb) (w 0x32fa130c97d0936 0x1c145e882738dbe 0x7e413088f7103e 0x22ec47380c3004e))) (q (q (w 0x1340a3882d03ce 0x1a0c415897d09b6 0x1412e8b830936 0x9c0c9852b022a) (w 0x20b44da88e70186 0x9745c186831056 0x1072013c115000a 0xe6c12740c38886)) (q (w 0x265c53086d9128e 0x17e433e882b13fe 0x251a08ac5f70bea 0x17244a341939b4e) (w 0x17dc2fa822d0482 0x17d4530819283cf 0x1401388f10bee 0x64c5688c8a8327)))) (q (q (q (w 0x25f42fa811514c2 0x20b432781e705fe 0x27fc2fb849b0bf2 0x14478867d1056) (w 0xbc429a4005804e 0x22fa013c3a10be2 0x178208ac2071476 0x2d142ef41939c1a)) (q (w 0x41444b41e78bc2 0x1c045d8425d9166 0xc1c53e8e4284c3 0x7cc3838026860b) (w 0x1d6e15080068893 0x34fc48f479b8592 0x1f2c6a2850903f2 0x45422589090892))) (q (q (w 0x371c28c444981e6 0x11223e3c3290897 0x14dc4d24449800a 0x26be00d87f90fe2) (w 0x384004815d0279 0x1a5c5c4895e9383 0xd9428c86bd0472 0x34ec4f1c8db060e)) (q (w 0x14dc58489f1109a 0x204a512cc4312ba 0x2c244f8884d13c6 0x4b448d895d0a6e) (w 0x12c407089c11246 0x126c00288b3144a 0x28e63a289ee93c7 0x248a520c3850a32))))))))) (q (q (q (q (q (q (q (q (w 0xa4411f836301c6 0x1d1432889ef0672 0x29ec53382191c86 0x22cc51289e31482) (w 0xc1c002849b11b6 0x19b418387c693c7 0x112e183844a8f8f 0x32b434885eb135d)) (q (w 0x112c591813d02f6 0x12c43e380e11382 0x1a460a389e30cda 0x4f41d9817b0d1d) (w 0x3438586a31906 0x19b42588691002e 0x864533417b93c6 0xcfc104844b1c86))) (q (q (w 0x1b1c4f1866d02f6 0x2b0a0bdc449060e 0x1c1c5d844498e02 0x5ee0bd80051212) (w 0x2a22348c5eb14a5 0x125441d46c7843a 0x25f44b4470b8926 0x1e5c1fa8d0c8f8f)) (q (w 0x270630b8b58935f 0xf024f1c60f0521 0x2e541214a2583de 0x290603f87f48487) (w 0xb12529c5091959 0x325c3f24a659862 0x16ec01d8e0094ef 0x195c1958a898b7a)))) (q (q (q (w 0x18146404a958ca6 0x150c2a98018956b 0x2b1e1708d049587 0x2b26320846b0c75) (w 0x1a32568c1f3004d 0x2a562f68221152a 0x2bbe2b985791075 0xc7257cc627081d)) (q (w 0xa45034aff931e 0x2cae5a083d89603 0x38f259dc64b0639 0x2c1c648894b0c2a) (w 0x15b44b487e310b6 0x9925aac697028e 0x289c4a58241194e 0x257c34b8b550ada))) (q (q (w 0x2d5638380050dfe 0x34325acc5e91a49 0x2dae30b83fb15ee 0xe7c5b8c61d1395) (w 0xd8437986d71842 0x14cc296897f10b6 0x25a459a87dd0fc6 0x257c34b810b0ada)) (q (w 0x14cc29689ca966b 0x2d54383895c9707 0xc3c4914b55800a 0x258c32189b2970f) (w 0x218a4d9ca2707f6 0x18b21dbc8bd076e 0x1cbc3768d6f0af2 0x27e41cc8a5b061a))))) (q (q (q (q (w 0x2b844af86730752 0x22cc5f883650222 0x236c1888ad10742 0x225c24d81f912ba) (w 0xe660028b5502f6 0x2a6a1d0c1e310f1 0x218e459853703be 0x2a6e0a789211669)) (q (w 0x126c43188db0581 0x257454d814f0216 0xe660bd8399000a 0xcfa2f5c5eb0d25) (w 0x2d545d84a9b82b2 0x14dc43f43998732 0x7ac29a83ca95c3 0x2d563828398966b))) (q (q (w 0x2e5e2a085511075 0x2d5446d80c90731 0x257a064c005112e 0x2e962b0856d0a2a) (w 0x1f943a1807502dd 0x2efe0a7810b12d2 0x207c43c80c902f6 0x2e945aa86bf03ba)) (q (w 0x326002839911b6 0x26ca087c6a5021d 0x2d545d843998c2e 0x32b428488829367) (w 0x1b3416686510f3a 0xd9429583cb078a 0x1e725aac31d097a 0x2f361e28bcb859a)))) (q (q (q (w 0x1a325e9c38f0891 0x17c25f1c66d17c6 0xe3c0f98555179a 0x2f3644183110f96) (w 0x265c26e814719b9 0xa8a5f6c97d13fe 0x8441f085690ac6 0x95c25f84db0c7a)) (q (w 0x1dc44da897d1042 0x1efc3db87b514ba 0x2f5c41886170842 0x2f3440f83fb11ba) (w 0x126c441888517c6 0x245231ec1e90d62 0x2eb25e6c5bf07be 0x32e431e4c2b80ee))) (q (q (w 0x192c2e3463d9366 0x1c8c4da880716aa 0x2d563f287dd0fc2 0x1f2c1c786a50891) (w 0x1e441d24c3d8622 0x16245aa84da987f 0x1bb453986150ac2 0x2f8c1fd8791074a)) (q (w 0x1a943338c3d1412 0x18f424d88831136 0x121c539463d9972 0x392a5aac6a50dda) (w 0x173c575822d0736 0x1f843f1880710b6 0x185c1fd856d09b6 0x19b434685e71122)))))) (q (q (q (q (q (w 0x32e43588c1d110e 0x18f6381863d0936 0x30ca403ca7712d1 0x2bae48382570ec6) (w 0x5ca53bca77183d 0x15b44034be398c2 0x1a8c1924807829e 0x37e1e780de864b)) (q (w 0x42c1e7c079100d 0x219c03a8806987b 0x42c61e88bb103e 0x314603c8a76900f) (w 0x17c432e8bb90f39 0xe3c224855503e6 0x41462181151146 0xf3e1e7870301e6))) (q (q (w 0x2c8c67a82250e89 0xe241838c431896 0x201c1e788e51176 0xf3e336863d1366) (w 0x1c8c224c7291071 0x24341c48328900f 0x297a591c65d0d4a 0x122630c38f0712)) (q (w 0x297c1d2854916aa 0xcba2a4c90d117e 0x183c2a4868d0b66 0x1c0c36686cb08ba) (w 0x152663080f31646 0x253c53bc14f14ed 0x1c0c34685e700f2 0x14542c0868e9647)))) (q (q (q (w 0xef22c0c7031342 0x14541d485890d46 0x126c0858b230d1e 0x1a8e1e787030c7a) (w 0xef229ec5910a79 0xe2428a88bf0b12 0x1a3c2a48b230b02 0xf3c381863d0936)) (q (w 0x2f0a2a4c66d0d46 0xd9436f831d05fe 0x126c25e852b1342 0x1cf44da89e91176) (w 0x228408281df02e2 0x1c0c352814f17a6 0x26a429e868e8b03 0x22ec333858111ca))) (q (q (w 0x1c0c1e7854911f2 0x39d21e7c63d1366 0x53c449453d8e86 0x160616b862c8a93) (w 0x179c4788c51128d 0x126c3468df30c7b 0x294c449810b0e06 0x152652985488d47)) (q (w 0x3cc08282bf1465 0x28cc54a863c9467 0x1c0c24d84b10d1a 0x18f62a48a531126) (w 0x152431e86a31209 0x5ca1e7c66d079e 0xab4115454994f2 0x117428e883a8c7b))))) (q (q (q (q (w 0x18a436f89bf1342 0xe94539868916aa 0x1a8e33788db0f22 0x183c152852b1799) (w 0xf2c16687450f3a 0x15b43e349bf878a 0x51c17f831d0f16 0x22cc5e88bb90222)) (q (w 0x26fc1b2838f0dbe 0x19dc43c80770922 0x16b446d849b103e 0x32447a86a312be) (w 0xf123c5c1f9000a 0x1f1e1c48e7b104e 0x225c0fc878b1212 0x1e2e1e780051296))) (q (q (w 0x1e2a4dfc8db0e89 0x22f4137478b8e0a 0x18a434449f593ea 0x177a344cc3f0dbe) (w 0x144a84a338c52 0x6b23c5c3cf0f16 0x24a0d6c9ff132e 0x2452049c1b1012a)) (q (w 0x1dc248852b15da 0xa941558c090da2 0xf2c2f789bf050a 0x170c24d81f9078a) (w 0x32447a4095849a 0x25443c580950363 0x2f4204ac3cf112e 0x1dc2488b6b028e)))) (q (q (q (w 0x24564df83c91812 0x236c48a83bd12bd 0xdf436f81b103f2 0x25443c58095071a) (w 0x1c141e788db112e 0x1aa454f4095800a 0x24561688b488f17 0x7ec2b68bbf10f1)) (q (w 0xc8a4dfc6bf03ba 0xae42244a5394f2 0xf3c61e890894e7 0x26fc47a4a79812a) (w 0xf3c46d890914f2 0x26fe3828005012a 0xf1417081dd18c5 0xe2411287450786))) (q (q (w 0x312c107807911b6 0xf3c4df80951cfa 0x1c141e789510362 0x29dc4a549bf800a) (w 0x42c24d80790d46 0x6c64a881b11212 0x2f641de81b51685 0x26a41c488db1886)) (q (w 0x12c44d3895f0362 0x2540b483cf0d62 0x28ca04ac005137e 0x6c63378291047a) (w 0xc7a0dac6771bb5 0xfec4fe43bd9516 0x1a8e3ed8256879f 0x1b223edc6a913c5))))))) (q (q (q (q (q (q (w 0x2aaa2aec60d0aba 0x1b424d3c6c90cb2 0xe0e1c186cd0fb6 0x32623edc22d15d1) (w 0x15541c148c7918e 0x278e30c8e5c937f 0x3be0778527095d 0x304a293c07b1245)) (q (w 0x4ac6914037806e 0x2446183891093fb 0x2b2a519c66b1bcd 0xc1c4e34a7789f6) (w 0x29e627b8e46938f 0x9da0c3c4fb030d 0xf4c516427783e6 0xebe1d78826945b))) (q (q (w 0x2802413c4a11b41 0x82c4ce4a018cf2 0x28ae29b8a2a933b 0x278a54ac5f31569) (w 0x197472049e38bea 0x2aae08189c2953f 0x43a4d7c48d135d 0x16c4349410f8df2)) (q (w 0x1b2428186550996 0x1c0458686510a9a 0xd6e1c4835a8d27 0x3402525c3711495) (w 0x1c46f44ab58be6 0x19741a14acb891e 0xa8431d4aed8ca2 0x1074565841e961b)))) (q (q (q (w 0x189640a86249597 0xc7a1dec9e90779 0x265c1de48158426 0x22821dec76b0ed2) (w 0x260a591c885020a 0xa4c3bb4983824e 0x2f0e4ba81c2977f 0xa425e6cc4502e1)) (q (w 0x1b325e9c747181e 0xc340d84c0f8cb2 0x9041d28d9d0cc2 0x99616d82649827) (w 0x2792345c7010d15 0x2d5261ec1230952 0xd3c5754b558752 0x2bae34988fe869f))) (q (q (w 0x34d2543c5e7150d 0x1a244d04c3f8ab6 0x311601c84d29343 0x1e72628c3ef155a) (w 0x2ffa630c3c705e6 0x19041ef820f0c06 0xbb42488c2b18c6 0xd946304c6380f2)) (q (w 0x13744b7831d0736 0x7ec2b6814f131e 0x26844af8c6310f2 0x265c4be89e911b6) (w 0x1cfc40e87bb0e76 0x24d42a687050e7a 0x23d44848aa3012a 0xe0c1d38c609547))))) (q (q (q (q (w 0x21e44598383871e 0x153446d81e303be 0x25449a81dd0e0a 0x2a8e54388971546) (w 0x1b7a636c0791bd9 0x82419f4a7394e6 0x1e7c0674c818416 0x91417f83429913)) (q (w 0xe3436f831d0e8a 0xa4264bc67706ca 0x155c6d64c99848a 0x241a651cb550a8a) (w 0x4d40e14ca78426 0x15445794cb18136 0x2a3c4754cb38a82 0x25434088370e86))) (q (q (w 0x18341f485be997f 0x33763078744999f 0xe3c4b7839b18c1 0x15b443388a109ba) (w 0x53c0b881e303be 0x2a3c45d89a111f2 0x265c4be88370e86 0x1c142a686811056)) (q (w 0x20dc3a18cbf154a 0xf2a552caa30d02 0x2a5a5e5c3c51796 0x36b4122862b0ada) (w 0x183c30687450522 0x1b3432e86a90d4e 0x226c3828d0f181e 0x22342a688831342)))) (q (q (q (w 0x1cdc2244cbf812a 0x21fc0a382b90c9a 0xe3c64b86df063a 0x1c8c4be8cbf06ca) (w 0x224c34088371056 0x7a444388851106 0xa4239bcaa3154a 0x11e42f24aa3859a)) (q (w 0x19dc70a4aa59926 0x1c0c3484c938482 0x1c0e4138cfa8d23 0x177c42380c51689) (w 0x19dc3668c0f0cba 0x14c5c34cbf8482 0x27d44f7833b1bf2 0xdf436f83b10776))) (q (q (w 0x26841208677197e 0x236c38286bf0a9a 0x1a4449a85e90d22 0x2ab25c3c737012a) (w 0x22a265fc5ad0446 0x324a678c54d0aaa 0xf644234d01972a 0x99471e484787ba)) (q (w 0x3416181831c84cb 0x158c250869d0a35 0xd9c1b6877a8a37 0x1afc0ee85fa9a13) (w 0x1a2408745fb8e0a 0x17ea087c677133a 0x1cdc26a8677133a 0xc0418e45fb970e)))))) (q (q (q (q (q (w 0x17943308d9c8d13 0x25bc1f986150736 0x265c26e84e11376 0x2f244ddc67712fa) (w 0x904685c56d170f 0x343626a810f1136 0x25bc30a8b5f09b5 0x25f44cb8b5f8dba)) (q (w 0x19842b6867d1056 0x51c19c833f0736 0x1354087889b1a1a 0x1cdc2fd82410cee) (w 0x43c3488896821f 0x1ff2087c7370bf6 0x124c57945fb8246 0x1cde2a689a08d23))) (q (q (w 0x197434a8c79152d 0x25f44cb8c690cb2 0x18544de4a978d2a 0x26f66d38e3d07e6) (w 0x2b42498c250695 0x183c2d181c30916 0x26ea634c54d1a1e 0x641eb4c79828e)) (q (w 0xfbc1f4843d002a 0x348e0b589249a1b 0xf461e883d309b5 0x9040a7856d1375) (w 0x13442478baa87a7 0x231424c84a10f8a 0x2eae2b6814f09ba 0x22bc4528cf10f2e)))) (q (q (q (w 0x20ac4be80951142 0x2296340883514ba 0x31a424084870bb9 0x7cc68683ef0b62) (w 0x1a9c26883df1232 0x30fc3668c0f0cb6 0x2974452838f0ab6 0x1a0441583d3106a)) (q (w 0x7cc5e543d38cee 0x40c07983d2914b 0x33921e9c10f020e 0x14942308af30a16) (w 0x180414d81bd0386 0x22a41c78cf103e6 0x3cc04a84d507a6 0x318214dc10f0206))) (q (q (w 0x70c15a89750e8a 0x196c26881f3071e 0x156c1e9cc3f0d9a 0x236c49a88b3071e) (w 0x40c07980950536 0x2d2a14dc705021e 0x53c5c34525828e 0x2eaa4bac56d0482)) (q (w 0x23fc2a68079135e 0x239404a88fb120a 0x20ac41a897d14ba 0x3cc08089750d02) (w 0x40614d8909021e 0x156c1c7870507a5 0x25d61228a9687a7 0x3cc08083d31145))))) (q (q (q (q (w 0x25445f88ff021e 0x1c1445241018536 0x2a1c080429b871e 0x2324678829a8203) (w 0x227c39b48a59152 0x238c1e9489f916e 0x404079889f19e6 0x229244fc10f0206)) (q (w 0x227c04a810f0206 0x25439b88fe913f 0x227c080890d117e 0x158c25084dc8203) (w 0x1c2439a81168e6f 0x1824714411783d2 0x30cc24786410c7e 0x55446246098f8a))) (q (q (w 0x26f444241558e1e 0x25f444981e90c12 0x10da39ac797132e 0x51c1cd87770526) (w 0x360426e86db0c3e 0x55439a84a10d3a 0xf4c43f810d01f6 0x25f44cb881d1842)) (q (w 0x3cc33e882b1066 0x224c44181e9021e 0x15b404a888d110e 0x225c080889b0202) (w 0x268207dca870202 0x19bc44186f91946 0x40404a888d01f6 0x4060ac89e681f7)))) (q (q (q (w 0x1c145e886df1795 0x320436f8a48821b 0x35ac382856117a2 0x2f2a087c7f503f2) (w 0x1c8c0798705192e 0x265c0878013106e 0x47c09786811056 0x7e433b854d0a0a)) (q (w 0x4360fc810c821f 0x43e2a6810f11b6 0x26ec2bf82090871 0x1a042b68ce51056) (w 0x20fc50a8d6b0e0a 0x13540a3817902ba 0x153408f812f021e 0x350a087c0fb0a0a))) (q (q (w 0x15846b541798a0a 0x20fc0fc828a8e6b 0x13744be882b0d02 0x12640bc81470e6a) (w 0x14140878be91976 0x952087c0fb0a9a 0x43407d417985da 0x436087854d117e)) (q (w 0x19f424c856d16fd 0x4340a3891f1a36 0x2434484854d0a0a 0x32a086c0fb021e) (w 0x1c145e5410f816e 0xf6c1eb8d568517 0x1cd60078019087a 0xc8a452c745086d)))))))) (q (q (q (q (q (q (w 0x364a4d0c257143e 0x43607d810d0bce 0x1c1404a88c90d7d 0x279e03b8256937b) (w 0x16b44178cd31855 0x21bc5ef89e7041e 0x1dc447588c9103e 0x1a0441a8a5d106e)) (q (w 0x43449a8095137a 0x26f607d81f9012a 0x26f428487011a8d 0x129c266470181f6) (w 0x279e3398b54937b 0x29262a284a70995 0x2bfa543caab1159 0x1cf439d89e912fa))) (q (q (w 0x53c0818d1f152f 0x2a5e54b817095ff 0xcea5a5c14f0206 0x11225aac6550cc6) (w 0x21e25bfc10302a2 0x4ec2684b8780ea 0x64007801507b6 0x2eae3068d0d087a)) (q (w 0x34da529ca5302ed 0x2adc2104c3f8ab6 0x40c1e988b6956f 0xa3c2244c6981e6) (w 0x40c41b87430e46 0x196c265428f8d06 0x328e0988328992f 0x2bda65dc1e51abd)))) (q (q (q (w 0x2aac4504cd39bfa 0x15cc3d187349a4b 0x18342a685051ad6 0x15cc28a47359322) (w 0x33cc4c887351756 0x43a39ac54d1352 0xae4147410f80f6 0xd9436f88b7121a)) (q (w 0x15343668c3f1aea 0xa3e471892912b2 0x1e8e28281f919c9 0x5cc0ee81470fa9) (w 0x102c2f247d582ee 0x5ca123c62b048e 0x20dc3a1872316fe 0x243415c81030d06))) (q (q (w 0xe3c1c486df116e 0x238c494895906ca 0x1d1463487d48817 0x243434188370e86) (w 0x343c307865d11c6 0x153414780790816 0x22da147c8f91136 0xc9a205cad106ea)) (q (w 0xe244ea82210cba 0x2dfe070813a8fab 0xf5a0d8c5e90361 0xdc08f82f3021e) (w 0x30fc2668d1b0dbe 0x129c52486cd1b8a 0x1f2424b883b0d4e 0x14140fc87a30b4e))))) (q (q (q (q (w 0x355a01bc8db0a9a 0x1944345410f8cb6 0x1a9c5fc8a488d17 0x1b342d8810e97f3) (w 0x35fa087c54d1a1e 0x16c62a68d0d1756 0x54634c43d07b5 0x30f4218865b0aba)) (q (w 0x153468685b11aae 0x1b34087868a8abb 0x307a087c5030a9a 0x381c43245b18c9a) (w 0x32a2345c365071e 0x33cc4b24c3d8176 0x2c1c3228bec9953 0x289c322839897db))) (q (q (w 0x289e64b86cc8733 0x134264bcc83117d 0x15b45834d2d8262 0xbfc0a389dc9a6b) (w 0x23140a981549a77 0x350e0368aae82ab 0x17ba6a2cc5312b1 0x83c2df85c10b5a)) (q (w 0x190412b83df0c06 0x2ede1768077176e 0x357e61081550c11 0x99a384c7090f51) (w 0x5543e24d6585f6 0x35ce10e87449adf 0x108420e802307cd 0x9601282149aff)))) (q (q (q (w 0x364e08380f70e31 0x171a5f6c99717d9 0x2f226d0c64909ae 0x12645c04daf97da) (w 0x36c607d88909703 0xe62534c3fb14d1 0x15841cc4db38ada 0x141439a85a111f2)) (q (w 0x1c142a681f90f46 0x33ce6798d249b77 0x22146798acf11f1 0x19f4415897d1b76) (w 0x355a679c8ef11ca 0x10744b183df0932 0x169c2d0848b0ac2 0xfec2a681f90a0a))) (q (q (w 0x1cd64f387349a4b 0x29746928db3051d 0x1a14415883512fa 0x207c24b428f8e6a) (w 0x14142d387c91a4b 0x23442a681f90f46 0x5cc0838d5e8f93 0x15b403c814f104e)) (q (w 0x265c40e87c91b62 0x20cc3cb874312fa 0x1a144a788371056 0x245c4a389030e6a) (w 0xa3e3828cf3051e 0x33ce47c8acf1109 0x2f5c1cd81fb078d 0x185c5e786d905c2)))))) (q (q (q (q (q (w 0x81c5e549ab9356 0x31b41ef81dd0b7a 0x3cc1c48c0f14d2 0x1ac446c8cf31356) (w 0x1a544d4867b0bde 0x25f41c48d0f0c06 0x20d452e882b132e 0x268c3428833103a)) (q (w 0xa3c2a68d750cb6 0x51c3a283409353 0x236430780f302e6 0x23bc468889100f2) (w 0x1a1441b87431352 0x343c328865b1346 0xa3c2a683891aea 0x14142cf428f8e0a))) (q (q (w 0x26a61ef8bfe9347 0x326a3a5c74b1135 0x198c32a86df0762 0x102e471840a9357) (w 0x31525ffc56d16f5 0x47c5204c9b8206 0x2d32520cb650312 0x275c6d24b4d8946)) (q (w 0x16dc36449d787f6 0x1a9c5fc8a49113a 0x35ac145857f0dbe 0x238c28281f90f46) (w 0x1c142a687351136 0x2fb2145c28f09aa 0x227633e882b0ada 0x1c143ea428b8516)))) (q (q (q (w 0x2aac2b98ca88fab 0x264430689e70e5e 0x1c1420587050d4a 0x2b3c34188370e86) (w 0x102e341882b12fa 0x153439a87d51219 0xa3c145840b0e0a 0x1c143e4428b9b66)) (q (w 0x2a1a205c28b1122 0x1f5448188d103b6 0xa3c145840b0a9a 0x53c0ef817483b7) (w 0xa3e176893e8517 0x2f4a123c2471b59 0x1c52205c74717aa 0x324a07ac0f5154e))) (q (q (w 0x1dea3e4c013041a 0x339c19747d581ea 0x31b249fc3891946 0x1be439a4a4983be) (w 0x24fa37cc1db021a 0xa2a39ac54d0262 0x1e434288370e86 0x91e12387fa927f)) (q (w 0x1be42a6838911b1 0xe9c20548d98e0a 0x19dc1838c4b19ea 0x2a9e0a78172950f) (w 0x183c1488a8f048d 0x194435486a70c1a 0x16b41c48d750da2 0x91e34288370e86))))) (q (q (q (w 0x2a1a5e9c0790515 0x4e438280f3048e 0x1cd42a688d9024a 0x1ac450281db0df2) (w 0xb4413541398df2 0x8f41488b951302 0x91e33b8664847b 0xc2c184823d07ad)) (q (w 0x1b14123423d8cae 0x884474823d0b76 0x204c2d685e90d8e 0x23a465f88d9098a) (w 0x76c09c86f90bd2 0x4e42f484d50f92 0x27fc4eb413983b6 0x120c31641db92fa))) (q (w 0x2bb427a82d70bb6 0x19cc37786f10cb6 0xf1c1b28c28847b 0x15dc37f81fb0a2a) (w 0xb841d4849110ea 0x25fc40e8c03184e 0x2564342882d1066 0x247927a)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,8120885333),(3,32038784983802034472189980),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(18,1315075283132653589),(19,1153014424212340893),(21,792726454290980997),(27,9445872512798752448632),(36,981897982156111924),(45,13825794191),(46,126457663250575),(49,126457663250599),(71,92369178460297),(72,954862087519273109),(73,386578382959305066761281567925472304726033),(74,16979255381),(75,589413590835612635616317265528719797256196),(89,82209907429036952849022983),(90,9335070436322008604836),(97,1477231810236170308),(98,135255970693295),(100,1116985623434682453),(110,12544200348019135275027),(111,32039855016569794759639046),(119,117661972979867),(122,1002816059063645395572853194758),(125,1139537711398584407),(126,15089819494548301324294),(128,127004935659667),(134,9372085527158065627223),(135,1153060609539612860),(138,10939957300),(139,25388475337673277540712452),(140,66498188942734347585355909),(144,6678478045741919027240),(147,1612356293946564646),(153,572024231006421054),(156,139102516093015),(159,140754603008175),(162,14021056788617746849869),(170,14648255077280830210052),(188,1333088032240312328),(189,92914571714612),(193,67103352950413652806238343),(195,968391028141875336),(199,188022327492615),(200,4686036004055449993264),(201,74357498236005668575559814),(202,1035947774888738918),(214,1860056472005361702),(216,77077544414110445611589794),(218,1071984270166507670),(221,923324245609709713),(228,702644013698023452),(236,1134991228871409788),(237,8376890211578125284713651559776260),(240,1148536666664910919),(243,76775866388575340004229286),(244,548888),(254,27112816739),(255,26643054691),(256,9445872495206029820064),(257,27381252195),(258,139102651064468),(266,1315075283132653572),(267,2089123),(277,810742502202318980),(282,1324083581899038726),(283,6247616059698094550004262144221204),(285,1720444884831682607),(286,9445881505704490549398),(289,74357498236005665555644551),(291,69277353599062),(293,1035923583082487942),(295,127006345150633),(301,7969961801733610061959),(302,9150287705672744869909),(303,1612345298024652847),(304,16980582569),(306,139653480439977),(312,9298226493818341236872),(313,633901772789556437180866625680),(314,114859316620739711664037924),(315,17114144925),(318,9445881510100255178912),(319,37480611392548597035008028),(323,119989023840511190087385094),(325,1261055726365909000),(327,1333088032106160145),(328,102266259734690),(333,139102986191005),(337,37480722203628425615786028),(346,8744747577974843482260),(351,139103052849180),(352,140199075266717),(354,1657394489108856879),(355,127006747730084),(372,4649875532691232542928384145858649373337337902),(386,135252078149780),(402,9445872511697697489056),(410,10920756244804012417032),(411,11745435798),(412,12752044182),(416,135252682383510),(421,981897982156013608),(423,56830500675521953608086827419430060040),(424,124257968168997),(425,130870721258093759498174490),(429,139100369002656),(431,1108009767241474203),(432,1711436586065240109),(442,1261055727976554521),(447,633902378470293669816945049762),(449,77380587498718553416376465),(456,12148121757),(457,1153060604975915181),(458,1333156202632519705),(459,1144052860663316666),(460,69825901346903),(464,1116971880478416921),(466,140200551743650),(471,12819275953),(475,9482734436713164488866),(476,761191908231053336),(478,89767428002753391838396436),(479,972869339471618183),(486,80273342496835),(487,1540300898461999186),(488,188022797295683),(489,1139527814586015892),(490,98967322140813),(491,887298196832829572),(492,896305396087570564),(493,950348591616016516),(494,124804368744580),(499,1459212463857246212),(504,116561924366468),(513,9298203972522273767557),(514,12027736550504854511622),(517,77380587498728999716429986),(519,117661570228358),(520,126457663250566),(521,126458200121478),(532,15053020595190753755202),(534,923326993851793540),(536,990910679572783237),(537,932334193106534532),(539,127006345101462),(540,986377388634980484),(541,202316515500080),(542,119860593524899),(548,51177427936563469212387985891740778502),(549,1107989424330055842),(563,1148522370530853014),(568,68629144009654251201440942259461283910),(570,17114833056),(571,128452427041132916653998094),(599,981902380739747986),(625,544961945942671368),(628,1720480069539831895),(630,999917878962077846),(633,5152346095370369300684856124219412),(636,977398225181523992),(643,262463237744553761983627837444),(649,8707881124070914588813),(650,17114833118),(651,1135034664614461636),(652,103915996954786),(653,15495837029652341907482),(658,4228177943),(659,74959046177398833338679416),(666,103915527094429),(670,1950081180317696020),(676,1391626030229389320),(686,633901772715958636812342558872),(704,131407076245671),(709,196821105041475),(725,16913375373),(728,1540287703248429078),(730,32040297801484556246286402),(738,1720444882952626235),(747,972895727750684808),(753,56494725384528362084999568864028565510),(757,1153058409308422313),(760,1153018272503038109),(765,64381941429492603098791988),(766,8296352310013454361379438493581316),(767,1148522921024987298),(768,16980476061),(772,8032745365302281415640391833042985),(773,1639378441399271468),(777,138554371571884),(785,314470321470415540720478142508),(786,311994441502579288907440308268),(790,131407076245678),(791,139654017433774),(798,851279296895164548),(807,1878068121400131634),(835,2433145),(836,1387141674538803220),(837,626461739920256236045384171545),(840,8043735294171023548500),(841,16980582613),(847,111232096363470263503101960),(848,105015844151461),(849,1544761063218905096),(855,136901949825174),(857,9445881483161414942880),(863,1153060604170485920),(867,1139538264241578153),(879,139100905914530),(880,1157563659545428159),(882,32040297616812779986280454),(888,1153061708313116862),(889,1720444885033214014),(896,1144053409076641879),(897,6936846556150166631343406427873284),(900,1463706163987136516),(901,1117012568382251128),(902,1769950938648330244),(903,1787965337157812228),(904,4612100396326377136148),(905,15237379929192538488851),(906,1823994134176776196),(907,3318039),(908,1842008532686258180),(909,1126026915603955899),(910,15385147558008749203476),(911,140750106255527),(912,186922681524277),(913,3547445),(914,3137845),(916,11363433064927097757716),(917,3481873),(918,3514641),(919,140754603163870),(920,1751958533056086060),(921,1769972931565568044),(923,1540300897656692758),(924,3514653),(928,3514649),(929,3547417),(930,12819202210),(931,1139514621721690274),(932,3416349),(933,9371617095063800545304),(934,3547421),(935,1148517422325842070),(936,1333091330976448519),(937,9445588749185166082193),(939,3219749),(940,3252517),(941,32947139568993738032529436),(943,1477228511097069575),(945,3252519),(946,1153024869572804753),(947,9445881487009235861649),(950,3481897),(952,3547433),(953,1787960941393371154),(954,15237452008780970213426),(955,1783483730447679532),(956,126035017979635242799349786),(957,1819512527466643500),(958,1842030525603495980),(959,14352044320389790793794),(962,14499618272979467206722),(963,14794766178158820032578),(964,14942340130748496445506),(965,1139515171947372698),(966,1265544484197122068),(967,102770058275970783453151252),(968,17114833069),(970,7674606730970861240456),(971,227057674674255),(972,124826092304153396034289690),(973,274855635860932423614562992156),(974,77380587498732848208527522),(975,102266460979345),(977,1153042465181786265),(978,115465033918169381509677135),(979,3252549),(981,3252551),(982,3318085),(985,815235655193903188),(988,4685936903969973608456),(989,3481929),(990,8120721416),(992,126035128804232467466305562),(993,3318109),(994,14610298737421724516418),(995,1153060604975775897),(997,810733705034899477),(998,534854480019739119655786397847),(999,972895731307823239),(1001,15384967400829044949012),(1002,381133864561177878004133271037390616674310),(1003,14020088513049064480837),(1005,1333157302144147481),(1007,3449175),(1009,3514711),(1011,80273342496875),(1012,756685010740740136),(1013,954843394345042004),(1016,1134987379439861884),(1017,140198605463702),(1018,1143994578694602878),(1019,963850593599782998),(1020,1035908187637710950),(1021,684627416702812184),(1022,810728206269186100),(1023,657604719426961424),(1024,13209409048328652177495),(1025,118209446748295),(1026,3449191),(1027,71946615370702779726509971208621162502),(1030,1531274456948449300),(1032,9445881505702007373986),(1033,12617949353),(1034,11363433067675876753413),(1035,210563859578960),(1037,3022969),(1038,3481969),(1039,16979869841),(1042,1860053722890649650),(1043,188022595969049),(1044,51177427936563469212387987540404125700),(1047,66527701630993),(1048,83572548050968),(1052,51177427936563469212387987541813526534),(1053,1117012568181407864),(1054,140198605463705),(1055,1116976830361927800),(1056,1044962122311188646),(1058,209464347951152),(1059,70126220694607953212260484),(1064,12148088980),(1065,77380587633858430155210914),(1073,5030423856781230768170588828778516),(1074,544968543817842708),(1077,1711436585126060123),(1078,1148512474322190486),(1083,563016480049553468),(1088,15053034108739421585474),(1092,544758907138954726934582444164),(1093,972894631594926276),(1098,1697925787183595597),(1102,69827109380183),(1103,76473081297118850762317849),(1106,127005137059990),(1107,7859069664260307075112),(1112,17114218646),(1116,1720444885033345086),(1118,102266461036706),(1120,1035926876180766772),(1121,8120721449),(1122,119998505593084561080893444),(1123,8043573137642443882629),(1125,1315111018065862660),(1127,544951499508334612),(1129,139100369035433),(1131,7969952809929397239961),(1134,83572547723273),(1136,4464494909193460293657),(1140,127006747828393),(1145,1148517422124515488),(1150,1035926878865449012),(1155,89471357796387604540751878),(1160,117110136447109),(1162,127558852419759),(1164,1153060606586691772),(1165,9335007363934308204690),(1166,756688860172288040),(1167,810732055700734004),(1169,1116972980930379896),(1170,66526292500502),(1171,963883583310864535),(1173,9408970012502665863330),(1177,1148539965535813792),(1183,544983386419339289),(1188,8117540287059636330629),(1193,1134990677303287831),(1195,6641507992001781465140),(1197,1711436585125773371),(1201,1540287703718486098),(1202,981897982155915292),(1203,1720444885033271358),(1204,1540282755446382614),(1205,6383316631413488566420),(1206,114860497212369227316109380),(1207,1720444882952806462),(1208,1148538865755750560),(1209,28412966809682178847457288),(1210,124830852181163194196934743),(1211,11363577188362718978073),(1212,99517748977817),(1213,9408812373322977894598),(1214,3383639),(1215,3416445),(1216,1071984270166614182),(1217,115465624213971494951698470),(1218,140203706269886),(1219,1153061708313116883),(1220,66498963579883003948712076),(1221,2810137),(1222,1265563178176757782),(1223,1540282755446104086),(1224,140204713017557),(1225,1531274456680013844),(1226,1148536666665402518),(1227,3383679),(1228,4612235518062315143248),(1229,11363464594523139842073),(1230,135254292848792),(1231,3137657),(1232,18135842865286575351300104),(1233,8191345277757010739353),(1234,3800443658184345960468),(1235,633901773380113484906470146216),(1236,9445872506202152534085),(1237,9335002864733599842465),(1238,1148539965535879328),(1239,69824827482120),(1240,3121461),(1241,1121489223062052949),(1242,3416405),(1243,9445881521099197178046),(1244,3449173),(1245,124830114018639879542071318),(1246,990912329042010260),(1247,1153060604506030237),(1248,1612358493842235462),(1249,544983385614000148),(1250,16712007896),(1251,12147957893),(1252,4612231000717047078932),(1253,262470492037476332793191841836),(1254,17181909207),(1255,1540278906014343187),(1256,17181909208),(1257,117110606307475),(1258,1153060609606779061),(1260,2531449),(1261,990910679707459732),(1262,140200484683926),(1263,135252682129555),(1264,140754602655904),(1265,33551491928950896100589612),(1266,9335025395928627650708),(1267,140754603188431),(1268,3416373),(1269,15385134050510213890067),(1270,1535760461839351828),(1271,104465350074518),(1272,3514709),(1273,1139548159645024417),(1274,1044937379474096264),(1275,3449209),(1276,140199343759520),(1277,1265563178176782358),(1278,707149264137011284),(1279,3383655),(1280,999917878961815702),(1281,139102919516314),(1282,12148039804),(1283,15384967400829514850324),(1284,17114800344),(1285,4686036005155095838768),(1286,4685968442363652587568),(1287,2793593),(1288,118209446723734),(1289,14429741206),(1290,1143998428126150782),(1291,6936846556150277352345194207944727),(1292,3121529),(1293,127558516768877),(1294,127558517137613),(1295,2531625),(1296,7969714102104837128325),(1297,1387154318989631508),(1298,855787295105851537),(1299,77380587498748243787415740),(1300,3449161),(1301,4612068857384486019092),(1302,32039670540121858879045636),(1303,2150190453584585897409895756611588),(1304,262470492258846274375257702404),(1305,16980582615),(1306,619027450555899340452879679642),(1307,959382182505381981),(1308,788224504132550806),(1309,12148048020),(1310,127558517031021),(1311,2793801),(1312,5152266893806031186597338716217470),(1313,12148162733),(1314,16980025513),(1315,3121495),(1316,544958096846561300),(1317,1878069769794920477),(1318,1711437685778645084),(1319,1531278304836354068),(1320,9335160511064878760114),(1321,18135842811238431282331656),(1322,37783433354950489835978772),(1323,6003756666483628574835578501120004),(1324,12544200349122673680409),(1325,1148555905367113890),(1326,3514697),(1327,810733700538114069),(1328,1612349146651181143),(1329,114860497212360430753120276),(1330,14094969866804146307119),(1331,12617949348),(1332,12101528030948404568089),(1333,115459352541690304847102062),(1334,855787294636114065),(1335,12617949357),(1336,562996686222671901),(1337,3434659157735337366759192435423951702510960646),(1338,114860497212369227316109332),(1339,122060220833945),(1340,139102651064453),(1341,103366241173637),(1342,99517749108884),(1343,11363577184513824161817),(1344,24181099080591836279111688),(1345,1139548159443697837),(1346,92368640614409),(1348,1044959372592316565),(1349,1720444882952634419),(1350,27808430103891370167140360),(1351,1261055727171215380),(1352,1261030437799796756),(1353,104464342556721),(1354,37782953658532082238308398),(1355,232759023736076107084845989908),(1356,135252078149695),(1357,1107983376009339027),(1358,1148557008368713906),(1359,1720513056432185438),(1360,1148557009711120574),(1361,860289795288826018),(1362,628947897418293169825456177318),(1363,1261055726097432584),(1364,972894631594459229),(1365,544983387224645657),(1366,1044959372659425413),(1367,10330415389651463372805),(1368,7674638256168252850185),(1369,62870636653085369849487502),(1370,6896328783197754171519024765239302),(1371,2951794321361308139528),(1372,990910679572709509),(1373,1153025970829262897),(1374,1126035161941188755),(1375,1387176309222187028),(1376,15790975927630359339028),(1377,121509860581523),(1378,62870046267194771252543621),(1379,6530719415876544831505),(1380,202317387915312),(1381,54500497985452321573822414011513323526),(1382,972865490711109768),(1383,1540300898461999129),(1384,140748831080605),(1385,99517748904069),(1386,15089828501747556081668),(1387,4686036004056188305456),(1388,4686022493256701829161),(1389,127558517104804),(1390,990910679572062229),(1391,563017029335293981),(1392,5756068766866458976280),(1393,562997787881807901),(1394,10920688686960707051537),(1395,1771072099553707761684),(1396,1333091880732508185),(1397,1139547607002677300),(1398,138001461330070),(1399,1148554259388268664),(1400,7674638247921580048417),(1401,981901280825409620),(1402,1612349146651058246),(1403,15237506057473788264470),(1404,9408915964910768808070),(1405,12544348967910376710164),(1406,12544348967910376710169),(1407,3468379732013882777625),(1408,126033652911562739270451205),(1409,14020682989851023999036),(1410,180324604715016),(1411,1720444884832018526),(1412,12544348966810663755796),(1413,703178657696796512912180224020),(1414,1657385140105904173),(1415,136904701427878),(1416,117657945956485),(1417,66497856833787026402869393),(1418,631419243840446821342454792354),(1419,9445809430515112214672),(1420,187472101801992),(1421,2040023),(1422,9076770979996205965510),(1423,544989986912116756),(1424,1711506405389590620),(1425,6198808653876867432469),(1426,1108005919353659590),(1427,118761685827731),(1428,1117010915222388856),(1429,9076694398458353827972),(1430,17114808535),(1431,9076766473646993842326),(1432,59378191638545),(1433,1144050652847792215),(1434,9445525694942092173465),(1435,103915996954748),(1436,17181909223),(1437,1387163115082653716),(1438,1261021641035620360),(1439,4685936913318305644566),(1440,135253286338695),(1441,9150431836805820104824),(1442,139654017376430),(1443,66497856833789775383339156),(1444,130857454854319),(1445,28412966764657727915663385),(1446,1540282755445891091),(1447,6493974569610130817105),(1448,10920711204958843764741),(1449,7969808689242353901701),(1450,14161526950),(1451,1153043565163184273),(1452,127004935749768),(1453,9445732881968514990237),(1454,14429741209),(1455,63477573991950504935607605853692813374),(1456,1720480069539831902),(1457,1144052858179518559),(1458,972865490711134341),(1459,16711999704),(1460,15386372553602887204914),(1461,4685936913317969969160),(1462,1153025969956905120),(1463,89471283784231328468238340),(1464,2576140874392338474293128824471596),(1465,127006345150639),(1466,563017031751532604),(1467,572025880273715260),(1468,3088727),(1469,544992186069606422),(1470,4686036011201805647901),(1471,6641530511650326749316),(1472,950326048137601046),(1473,2535563671855448907461402672087084),(1474,9335178504568170520711),(1475,1116971880478351369),(1476,17114218662),(1477,572025880273731646),(1478,74357129256082150528393366),(1479,1108007568553975958),(1480,124257968619629),(1481,10330559516384411435016),(1483,1139547059999326328),(1484,235850613440520),(1485,17114120342),(1486,7969952822025031950489),(1487,1108016365720617126),(1488,1044959369370869893),(1489,9150287690829337960533),(1490,1139547053220421719),(1491,77380661366797577248817318),(1492,124807187701924),(1493,5132036479801457706109681142038680),(1494,180324470497288),(1495,124806717800596),(1496,17181909161),(1497,9076834016644946051240),(1498,1017921279804940452),(1499,911223011752837758626069553169),(1500,1153056756483874976),(1501,12147990676),(1502,127005539614855),(1503,1783520567308533806),(1504,1612349146651090982),(1505,544753163818933820264635596944),(1506,135252078354582),(1507,127006345175190),(1508,3375225),(1509,9445872497403912011936),(1510,1697874653382623252),(1511,1657394489109307440),(1512,140749233717398),(1513,1261055727171248153),(1515,684626311486185496),(1516,17114243222),(1517,633902378211985178799935684770),(1518,2040024),(1519,954842291477291049),(1520,38388006850642804537008153),(1521,14508622630532926236950536),(1522,136901949825159),(1523,38387453520385336395939878),(1524,1139529467276443796),(1525,9408970012501860516002),(1527,12544348966810663952413),(1528,1135011022027219100),(1529,9445881521099733065823),(1530,1044928033289609351),(1531,7969952822021810364549),(1533,1720444885033402430),(1534,138004548583588),(1535,572023680042459158),(1536,17181909224),(1537,24696938544),(1538,954862087519248519),(1539,3023129),(1540,1116994974048518160),(1541,1072180899670762143335433281556),(1542,1261054627055607827),(1543,1153060608063275196),(1544,1612345298024325127),(1545,9408884439710558396578),(1546,8117540287063797440645),(1547,62870636594536924620849285),(1548,1144034165945630846),(1549,1148557009710989502),(1550,684616420914790424),(1551,1540287703248683030),(1552,210015244501051),(1553,1261025489527570439),(1554,1477224662806372377),(1555,24696938576),(1556,208924121587772),(1557,180324470693905),(1558,1711436584052031547),(1559,1711436584052023325),(1560,1720444884831576111),(1561,1783483730447704105),(1562,12617949332),(1563,1612345296145506342),(1564,1135025313731870844),(1565,7859209291242790887558),(1566,4219253766397522438099373705625745),(1567,1153060609606721693),(1568,103915996545052),(1569,16980025492),(1570,8117540287062857785477),(1571,544953148775776264),(1572,1333088032240467993),(1573,16980025508),(1574,140754602655920),(1575,1153060607593250995),(1576,8560307184677793996933),(1577,210015244607582),(1578,544953148775776276),(1579,990910129817288852),(1580,1477224662940590105),(1581,108312969494662),(1582,9076838520244573429910),(1583,118210252152982),(1584,633901772789628505770020831377),(1585,61151141070357900690431563125758263313),(1586,66525151657992),(1587,13208364209365737398313),(1588,65894242622850078675615876),(1589,1720444884026376251),(1590,544958097047887892),(1591,2941049),(1592,93091900287288364071419924),(1593,981902380337037398),(1594,74961592143371466978656376),(1595,14295670941),(1596,124830114018653075896254551),(1597,10920688690259443122183),(1598,14508622639543973983731720),(1599,77078245480477032680317118),(1600,16510115990),(1601,12617949347),(1602,14462706768234515324934),(1603,12148039837),(1604,62871005538427247334113420),(1605,801732003204415590),(1606,77380661420849021262217422),(1607,69823657410009289765077124),(1608,1720444885033402462),(1610,1711436585125765173),(1611,12617801780),(1612,1040433780048060578),(1613,4464350774212094533654),(1614,1148538315999994054),(1615,3407993),(1616,563016480049487932),(1618,119859250946199),(1619,732949363068061302342146899973),(1621,11140587543),(1622,139104933036248),(1623,113261375840399),(1624,66498779238544706290983045),(1625,1139532215988371540),(1626,544949300283736072),(1627,16980582616),(1628,16980582553),(1629,1261023840260243473),(1630,294039193212828857576277033660397229572228),(1632,972895727750684820),(1633,4685936913315822444552),(1634,74357424381469331744276617),(1635,17114800281),(1636,9076798002144061571225),(1637,1153060609606516909),(1638,1153060607593250989),(1639,1139534964834541732),(1640,117108257226888),(1641,8377269068684285226894576910385174),(1642,609136020532996765652402487430),(1643,74357424381469331744276614),(1644,50780529785106249844572200),(1645,196819494387791),(1646,139104127279266),(1647,972865490711117959),(1648,981897982155816976),(1649,851250156950986844),(1650,1153042465383112864),(1652,6198813158030546354216),(1653,117110136520837),(1654,9076770979996407218326),(1655,7859128219301800099880),(1656,139103052660764),(1659,12544200348022960726041),(1660,1720444882952806479),(1661,56826646987983072070380302455355416580),(1662,10810269458237556883522),(1663,4686022493257306194000),(1664,74357498236005668575584393),(1665,99517748977797),(1666,1387141674135879699),(1667,180324470562833),(1668,14905446626656480772125),(1669,8523143429419065597974),(1670,119861063303365),(1671,1153060608667197628),(1672,1616862093402554430),(1673,180324604780561),(1674,517249969098023311461261407400700556984364),(1675,572025880273862718),(1676,972895731307487380),(1677,990910679573217413),(1678,119688268305299409180672066),(1679,1261037034668236822),(1680,139654017433791),(1681,4464503915840610148361),(1682,1139525618515935394),(1683,999920078052130897),(1684,544759511306622050728527675525),(1685,1153061708312993982),(1686,8117526774614708363417),(1687,139654017433777),(1688,8523368657784919343254),(1689,8560239617486827618436),(1690,1720444884832018519),(1691,1153060609606779037),(1692,135254091743382),(1693,140200483643415),(1694,1148536116573946006),(1695,7969754636150751002757),(1696,9076770979996205965462),(1697,10330415394599735599109),(1698,210023767433310),(1699,140754200355032),(1700,972894631594926228),(1701,1612420065151172678),(1702,202315508604967),(1703,1153043565163184285),(1704,972894631259308180),(1705,9076798002144061571207),(1706,8191327264457945718919),(1707,1139529467276443844),(1708,8560307180278941778052),(1709,9076770979996205637767),(1710,139102651064516),(1712,1387190602873348146),(1713,117108257128581),(1714,761199607497760904),(1715,1126035161941164083),(1716,9445872513898734117019),(1718,572025880273805374),(1719,6936846556150277352341345514569732),(1720,118211661512857),(1721,105014703202466),(1722,139104999932085),(1723,12550840489),(1724,127005539770518),(1725,1153061706366836926),(1726,4990022473165680938140083596443780),(1727,12102523324817591599174),(1728,1720444884026613847),(1729,138554371571901),(1730,9076798003793396162695),(1731,959366238378950809),(1732,990910129817165977),(1733,9076798003793396162710),(1734,17114833111),(1735,972895727280791687),(1736,118757524684936),(1737,15089733919008555704326),(1738,1130524467044843668),(1739,1387207095547764756),(1740,990910679237263455),(1741,14094852773213029195801),(1742,127006345150630),(1743,9408911461862038323398),(1744,13208364209366274596947),(1745,887308094182588581),(1747,15503769769),(1748,14021002745424701399110),(1749,64381498707634834069553192),(1750,981897982155882520),(1751,572023680042516567),(1752,9334863232799689334808),(1753,8523669591),(1754,140202162569369),(1755,1017926228882333860),(1756,1017926227338756229),(1758,16040902799),(1759,1153059509826347168),(1760,2576128491667288936085707345477676),(1762,1153060609606779053),(1764,1022438075987951764),(1765,16711876777),(1766,1612345298024448007),(1767,972894631594852373),(1768,2039961),(1770,9076770979996205891737),(1771,139104932790487),(1772,1540282755446358023),(1776,6247145584145743035067464222392326),(1777,5172633493308538060473234124062742),(1778,32038674249289998237229062),(1781,1697874653382606856),(1782,544953148775759880),(1783,122060287959187),(1784,680110066334113812),(1786,1139538264241643693),(1789,1477240606530576454),(1791,136905708208297),(1793,17114800343),(1794,1153060608667254963),(1795,7822122094977765023765),(1796,10330307299411780313096),(1797,972894631594533012),(1800,954848886466486293),(1801,262471399174598936929398964252),(1803,1153051809486839968),(1804,1062977068563013765),(1805,940927526516756041472816939028),(1806,1697926886695206991),(1809,14647012045846229434372),(1810,8560329705974398263431),(1813,9076870067985173766183),(1814,7969952794534355206277),(1815,1540282755446358041),(1816,1540300897388216345),(1817,7969714099905612619911),(1818,1720444885033345118),(1819,13909259409475521249300),(1820,9076843046387410583687),(1821,202317522141229),(1822,15973802153),(1825,135251877003414),(1826,1121515618052923526),(1828,633901772789628505770020831382),(1830,2150190453584401461496005454520324),(1831,1319612968828518444),(1832,1711436585126027349),(1833,2150158270771006118243477641109550),(1834,3468379737510031597576),(1835,118210252030105),(1836,1333091880732491801),(1837,1387199398966370354),(1839,1711437685778645052),(1840,129757540286501),(1842,17614096554156082120614521895129235460),(1843,1387177408666705956),(1844,14647174208971610841094),(1845,21103644603738431038246131261432184836),(1846,1540300897656692806),(1847,117661570228375),(1849,14647106646730057334788),(1852,227056332455986),(1853,139100369059993)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2614024 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb464ac86fd1671 0x251c168824712a1 0xb4650c867e848f 0x28041168c6f0ba1) (w 0x17dc2fa83f309ce 0x196c59643098aee 0x326c28c89048ba3 0x27e44578c4d03ba)) (q (w 0x51c5d982c1117a 0x1ab4408833d0502 0xea459686ff0cba 0x170c33c88d50aee) (w 0x195e1238959127a 0x24f432b8e0312a1 0x643f3465792b2 0x214a37cc015001e))) (q (q (w 0x13dc27546f78dee 0x195c4494735894a 0x254418489948caf 0x58470184ff1b6a) (w 0x24f44ac82470cae 0x46c6c787e6848f 0x7e40c28b650312 0x13fc0b08371115e)) (q (w 0x195e69c84ee8613 0x198c2b084ff09dd 0x1f260b08679067a 0x1b4c3e4899f1a89) (w 0x1f241cd81328f93 0x1b72099c5f50bf2 0xce4500839b0ac2 0x214e2808dd68f93)))) (q (q (q (w 0x356c24085d90821 0x198c4e284ef09e2 0x14040b08679067a 0x2f9c5b3894691ab) (w 0x8b428085f50bee 0x172a46cc8d50736 0x27142ec89471a22 0x23642b084ed07e6)) (q (w 0x5842fb85f50bf2 0x23541cd822d0a02 0x25fc1848c288b97 0xc1c48287c910aa) (w 0x214c4aa85cb067e 0x58433c85f50a02 0x14062568cc48613 0x4ce184813312a1))) (q (q (w 0x22bc25284f713c9 0x3cc08581031262 0x13d40a381728613 0x106c2e38947080e) (w 0x12f431c8499082a 0x26d44ff881d0982 0x20b441588330e86 0x17d42f98683106e)) (q (w 0x172e08286790bee 0x24c42e589cd12a1 0xafe29582bf0a9a 0x25442e5c81b0c71) (w 0x16842d184fd0916 0x1c142fa85f3057e 0x21d424885ca857f 0xafc519895103f6))))) (q (q (q (q (w 0x4cc44985f50be6 0xf0215fc93d048e 0x1244170887503f6 0x18e460183650736) (w 0x265c40e86bb0db2 0x20b4415883312fe 0x17d42fc85f30cfa 0x2c6c4a845cb92aa)) (q (w 0x24f412382bf0b96 0x7cc07981c2857f 0x1f9c0e780a502e2 0x134a052c14702ca) (w 0x22bc09a81f30232 0xd9460a890506e2 0x24141838d028b97 0x14dc0b888af0216))) (q (q (w 0x1f9c0e785cb1262 0x14ac0a3816509ce 0x324436c839b0cae 0x25fc4cb86bb1642) (w 0x20dc416882b0e86 0x17d42fc85f30d02 0x255458d89510cf2 0x29445744e79bde)) (q (w 0x32441b2852b0a6e 0x25fc4cb86bb1642 0x20dc416882b0e86 0x12ac37c86811a2e) (w 0x1cd427584ed1262 0x17d42fc85f309ce 0x255458d89510cf2 0x75c0b840a59bde)))) (q (q (q (w 0x172e08584e7839e 0x24f412381331126 0x59468187e68caf 0x24141838a9902c6) (w 0x324429b88af0cae 0x1d0c4bf89971642 0x345c41b882d1056 0x24f433c85f50d02)) (q (w 0x13dc4988955048e 0x224c58d8951014a 0xafc49e82470266 0xafe12c83c2814b) (w 0x20ac4cb8a990db1 0x19e42fa85f90d02 0x58c53d87e68caf 0x195c0b28389060e))) (q (q (w 0x1b642738d448caf 0x20dc4158743132e 0x195c48283090d02 0x224c36985f50bf2) (w 0x29449e82470266 0x4cc51989508267 0x314a052c93d014a 0x32dc4a84133933e)) (q (w 0x343426543098266 0x195e4cf8c908bf3 0xc244aa8bdd12a2 0x4cc4a843098bea) (w 0x2942b0830909fa 0x171a052c93d048e 0x12f2099c5f70bea 0x14c408b42479446)))))) (q (q (q (q (q (w 0x7a438787c51a3a 0x4444f68bee822f 0x17de1698b6c8613 0x20a237cc28d0331) (w 0x7ec24b47c99a12 0x16842ce842f086a 0x53c64d481b8a82 0x214e446892d1152)) (q (w 0x235635385411a6d 0xe9c03c89ef11d9 0x6640ef80e91bda 0x1b2415982911156) (w 0x14a43668357119a 0x223c48084a70206 0x1504353892d1156 0x2aac454452991aa))) (q (q (w 0x4e444688ff11b3 0x1a9c6ba88d50a52 0xa740d545298a82 0x1c8c3a688290646) (w 0x37b441b804300de 0xae408186831936 0x23fc36683650dbe 0x243c464893113aa)) (q (w 0x63444688a903be 0x23542948a0309ee 0x10e40d85410d4e 0x6ae21784351a49) (w 0x150446481f90b46 0x10e40d80430a0a 0xa76105820d0cc9 0x226c44886170c71)))) (q (q (q (w 0x21a40fd86be8a53 0x37b403c807511ca 0x1c1445f88a303be 0x1be600b86f891ab) (w 0x1a9c4cacd690331 0x1d1462e8290938b 0x13d42088dc513af 0x44074819701da)) (q (w 0x10d40f986f9138a 0x1a9c33c8a030a82 0x1be638285710956 0x65c07689d70821) (w 0x3922076c4350022 0x1d14076819906ae 0x1a9c33c84e51b8a 0x15043828a031036))) (q (q (w 0x58c4ca40ed8ae2 0x280c35380ed09ea 0x15c42a084ab0cf2 0x1c143538d370e0a) (w 0x19e4353829d0a82 0x2402076c6f90956 0x99a0cbc8ff012a 0x1e320ccc26f0b66)) (q (w 0xcec0b6835785fe 0x16ce4528245028e 0x4e40cb88d91119 0x15cc39746f9812a) (w 0x8b41768ae68f1b 0xbfc2f6833b11da 0x5dc39e89e9063a 0x1a3436683650762))))) (q (q (q (q (w 0x1d46f689410cda 0x22ac438888f0206 0x3b42a089d51202 0x7ec0ee87050d4e) (w 0x1d4437481b83f2 0x22cc34988a891b3 0x225c349888c932b 0x2d2c5758908938b)) (q (w 0xd944ca856d138a 0x1a9c2a089d50d9a 0x2540fc81dd0e0a 0x1a4c49c49959036) (w 0x25437c899512be 0x3b42a089d51036 0x7e438286a70f1a 0x4e404a87ea9037))) (q (q (w 0x1b341b28a72932b 0x37b441b80670e46 0x40c48988cd0d06 0x23b40f289d51202) (w 0x19e38286a70a82 0x1c142a081ab0b4d 0xa8a0d5c0ed119a 0x44431f846f0e52)) (q (w 0x1244417842107c2 0x1414615892d00ee 0x2074033888f0356 0x20d4419872314ba) (w 0x1434358867f106e 0x27544808913014a 0x23b417686a70a82 0x207c43887050d7e)))) (q (q (q (w 0x5da033c0ed119a 0x1f2c0f28bb906ae 0x237444783650dbe 0x19b465c86cd125a) (w 0x21c403389410d26 0x22ac35f88ed103e 0x15044ea88cd1202 0x206c07687050d4e)) (q (w 0x2f7c46e8cc280cf 0x24bc49c881f10de 0x330a0d5c0951192 0x207c1e4887905c2) (w 0x252c4af80790e8a 0x1c140d5869311b6 0x2e941cc42a382d2 0xa8a1abc94b12be))) (q (q (w 0x1b341c6881b0f1a 0x15044ea816901f6 0x279603387050d4e 0x27b646d86bf11e9) (w 0x140c4ce86bf11d5 0x1c144f6866d195a 0x206c076816913ca 0x24d2076c067012a)) (q (w 0xde3828897006e 0x3b401b8cb91389 0x24ba076c067012a 0x4e449c87011b5e) (w 0x10c2b0881b812a 0x2754033809501da 0x1c14353878d0a82 0x1c1435385411a6e))))))) (q (q (q (q (q (q (w 0x2bac09c89088087 0x279c0d5406791fe 0x1c1435f88eb1966 0x2aac15140ed81f6) (w 0x18344548af313ce 0x1b34364838d071e 0x10c07d806701da 0x1c1435f88eb111a)) (q (w 0x8943a283c481db 0xd5a151cc4b0712 0x2eac4f38ce50a06 0x4e42a68c3f0d92) (w 0x10c15180fb01da 0x2ee436f40ed8e0a 0xd5e382865d0ca2 0x31841e38ac710f1))) (q (q (w 0x225c4a5895f0e8a 0xd5c368810f0c1e 0x3ec35281390a9a 0x6aa087c7050546) (w 0x3ec08788eb0d4a 0x3b438286bf0546 0x4e434988da81db 0x25d4205410f9192)) (q (w 0x252c0868d751896 0x32ec4b9873b07f6 0x162428a895f00ea 0x21e42a681dd0e0a) (w 0x53c0f988b303f6 0x1a4c09c8ba5112e 0x343c2db8a26821b 0x15343828c4b0712)))) (q (q (q (w 0x1d41fd89728357 0x225c0d580fb1296 0xf0a0d5c1390d26 0x4340d542a3917a) (w 0x225c43c814f174a 0x7ec0ee81390d26 0x19a086c10f01da 0x2ec449a8a451556)) (q (w 0x434454888d0e0a 0x6ae08780ed03e6 0x16443dd881d18c5 0x5b43368cad0e7e) (w 0x19c37c8103126a 0x22a40ee84d50e0a 0x23ac039814f03e6 0x3b40fd886f0356))) (q (q (w 0x19e086888d021e 0x5b439f876d051d 0x310c62580f3041e 0x6ac475807300ce) (w 0x434446886f029e 0x43c07681dd03f6 0x3845c287f680cf 0xcec19c86510cf2)) (q (w 0x1d141e182fd0e3e 0xc1c1c48705044a 0x207c6218c4b0072 0x19c076c6b1140a) (w 0x29e409d8be8821b 0x10f2087c4a509ee 0xe3c0f9891919ca 0x13dc6ae810f0a9a))))) (q (q (q (q (w 0x1c1400b88cd1192 0x40c1e988aa821f 0x77c6f641ab81e6 0x21ba1abccf10206) (w 0x168c2458493176e 0x37b21e9c8eb0cf6 0x102e0ee81f31c0e 0x24ba1e9c57507a5)) (q (w 0x11240a38c1113ae 0x40c15c864b02e6 0xd941c686df0d16 0x180436886a91152) (w 0x2bcc30686c91c0a 0x20741ab840b07a6 0x1dc439189ff14ba 0x20ac41a88330e86))) (q (q (w 0x1c1403c8683106e 0x23fc475890f0086 0x273449a43578cf2 0x1c14496888d06ae) (w 0x19c086810f014a 0x15d42ae43578086 0x129427b8a7918ea 0x37bc6be43d39282)) (q (w 0x29e42ae85750e6a 0x102e33c84a509ee 0x78c455838310e1 0xe0e3828ded03be) (w 0x15341c181dd1bd9 0x223c0d5869307a6 0x1c14021840b1202 0x102c44788ed00f2)))) (q (q (q (w 0x43c1ab87050086 0x4360338043021a 0x1b7c4f781471935 0x77456888ab0762) (w 0x291448087050d7e 0x1aa43a282a28357 0x6ac68786cd0c1e 0xf4c087840b111e)) (q (w 0x19c0218705148a 0x43e349854d021a 0x77440f88d91bd9 0x40c51989350d7e) (w 0x232456888a911fe 0x58c72141ab8e0a 0xd5e18388d31236 0x223433c8ad10356))) (q (q (w 0x434087892d1192 0xd5a033c70500ce 0xe8c0ce410d8cf2 0x12b40b1833d01e2) (w 0x3332078c679061e 0x18c2ba84ef0b22 0x1c1435f8679165e 0x18c32d8cca80c7)) (q (w 0xcf4721833f0762 0x1c1435f86791af2 0xec44f786de80c7 0x27cc5c686cc821f) (w 0x18c32e8663021e 0x18e38286bf0cf2 0x67618683310545 0x33741e183631179)))))) (q (q (q (q (q (w 0x10c568819b0d96 0xada0cec705033a 0x13ac1ec821b0056 0x196c2c185910d86) (w 0xf0c3a28333199a 0x19e40ce86a9117a 0x3c40b287050d7e 0x18c021870515a2)) (q (w 0x121424182de833b 0x164427583d9001e 0x3a0d5c5510b06 0x13ac2ce847908a6) (w 0x1d443288688547 0x183400742df970e 0x662151c2a30aea 0x6ac15181998112))) (q (q (w 0x12cc38980de8547 0x2a0404983ff0a5e 0x3c2488bad08ca 0x21e46d3894b0c1a) (w 0x1a0c49089091166 0x1d243dd88350332 0x1cf439d873f0e82 0xa8c27282df02de)) (q (w 0xcec17f81ab1c0a 0x1b7c4d582b90472 0x6741b283b10776 0x3c4031814702ca) (w 0x774086809114be 0x1c1456886bf103e 0x25405284b10086 0x18e519867900ce)))) (q (q (q (w 0x81c13380651969 0x1d46f640938412 0x1a040f18bcc8333 0x51c04982fb0ffe) (w 0x22fc50988db0216 0x5c0068013140a 0x28cc03386b100c6 0x22f41dd878a80c7)) (q (w 0x183c15b4093876a 0x260a015c21b0056 0x8b412088910c2e 0xf0c1cd87450056) (w 0x1644500402b9106 0x43c32e89f30d9a 0x1afc0b28803047e 0x265c015410f8e0a))) (q (q (w 0x226c33e882b13fe 0x24c51988971b1a 0x1fec38286bf0336 0x2440788883021e) (w 0x68403384b1021a 0x10c35880630772 0x20c416385288057 0xc8410782670062)) (q (w 0x20dc4198723103a 0x381417f86030cfa 0x26ac11c81ab0676 0xac1b283b10dbe) (w 0x28cc44b8d8d0cf2 0x24c443881f0f96 0x1fec38286bf0336 0x2440788883021e))))) (q (q (q (q (w 0x68403384b1021a 0x10c35880630772 0x223c08281988057 0x1afc0ee80951282) (w 0x2b44455881f10e2 0x25446682610e0a 0x30da015c02b00ce 0xc8c0148e4d07fe)) (q (w 0x27fc3948449063a 0x1cec49d89e9140e 0x7940bb85b30e7a 0x22ac4808a5f0572) (w 0xe3c1c486df0e8a 0x244c4668365071a 0x16446274063812a 0xe9c38f83c50676))) (q (q (w 0x16443ce40938e0a 0x24c38283c3064a 0x37c24880b28127 0x127c24e846505c2) (w 0x130425e8c730796 0x1c1429585510b22 0x207c43880a50086 0x3332059c095119a)) (q (w 0x1cac05980f18e0a 0x5dc39e873f136a 0x21c403180930e8a 0x223c4768079103e) (w 0x1c144e880a50056 0x19c04a88cd0cda 0x42c621890080c7 0x2502049c09501e6)))) (q (q (q (w 0x223c049806318da 0x19c04a802b11da 0x207c0f1887080c7 0x254466888f00c6) (w 0x1c144df406380ce 0x1b7c07887448127 0x83c3c740b3874e 0x196407685bf1212)) (q (w 0x2a341ef860f0d96 0x27a44da80b30a56 0x24c12e81770e7a 0x25438281e3139a) (w 0x1d14031802b00ce 0x24e03983a70dbe 0x37c4e582e318f5 0x127418e836707c2))) (q (q (w 0x1ca425e864d093e 0x1cfc4f489b50eda 0x7940bb8a8d0e7a 0x15545cb88b308ca) (w 0x42c03989210a56 0x1e7438f833a8167 0x3c636683c30cba 0x11244a5823302f1)) (q (w 0x19c04a80a50b66 0x18c51989210cf2 0x1db439e89e90126 0x1cc0f281770e7e) (w 0xe24484410d8572 0xd941c686df021a 0xa6c459825d01e2 0x28cc33c80670e0a)))))))) (q (q (q (q (q (q (q (w 0x2422049c09300c6 0x29404980b301da 0x21e40158067012a 0x236c40f80631466) (w 0xac47a80631466 0x28cc44b80631466 0x32940de409380c6 0x3c3a281411c92)) (q (w 0x12c4021843d0032 0x19c04a802b01da 0x1804307860d03e6 0x1c141c786cd0d52) (w 0x6f401980ac8167 0x11e427a8ca5037e 0x2cc2ba85a30926 0x1834307865b0d52))) (q (q (w 0xe3c30081f30d9a 0x18c33c80430e0a 0x78c68f8860815b 0x1a0c41b874318aa) (w 0x20cc40e85290167 0x8245e540f18d06 0x13d40a380f10bca 0x303c36686030cb6)) (q (w 0x3262086c6790da2 0x43e2d685e50412 0x34cc27a814701e1 0xc8c1ef820f007e) (w 0x20dc4168723140e 0x17bc4d386830c06 0xdf41c680af021e 0x11e4047810d06ca)))) (q (q (q (w 0x168c245849308fa 0x28cc6c686790e0a 0x1f2c25880910126 0x25401580ed015a) (w 0x18c2ba842b00ce 0x23e5428dec807f 0x221442f8831176d 0x297440e808f0123)) (q (w 0x20dc41a88330ee2 0x7740fd808f8d06 0x24c0318a33007e 0xac07680ad0f96) (w 0x26a201fc067012a 0xd941918a07041e 0x20dc41686d10e46 0x2be6d686830c1a))) (q (q (w 0x20dc1ef8723046d 0x1b441b2868311c2 0x33840f2808e81e3 0x2bc078860d12ca) (w 0x359c432408f8f96 0xf7463083650d8a 0x64007874507b6 0x1834307843d002a)) (q (w 0x23c0fd80af01e2 0x19e40218705007e 0x1f2c04980631466 0x25401580ed015a) (w 0x2354443403f80ce 0x2b43e5803f00c7 0x25401580ed0126 0x18c049403f80ce))))) (q (q (q (q (w 0x3b401f85550f96 0x18e03380950056 0x852047c39f0475 0x1f14432875906da) (w 0xf941f0864d093a 0x38dc4da84c1097a 0x239c2328683105a 0x20da056c34b1142)) (q (w 0x2b2057c6830a7a 0x2942a8806318da 0x15543e5852b0086 0x25401580ed007e) (w 0x37a078c0670126 0x77c0a6896508ca 0x12f406e849d01e2 0x2bc41689b50982))) (q (q (w 0x29402180ad0d06 0x1f2c2a8852b0126 0xac076803f0aaa 0x2b60318067012a) (w 0x1e2403587511a11 0x193424e8a2d063a 0x84c26084bd07c2 0x20b471b8723136a)) (q (w 0x21fc2328683106e 0x1a1c0f488851b5a 0x15543e58063015a 0x3b401f852b0aa2) (w 0xac04a80a50086 0x2cf2015c0670126 0x2d74466403f80e6 0x233404a88c880c7)))) (q (q (q (w 0x24e33c8dd480cf 0x1b7c5e881610afd 0x33942d384970402 0x11d402187050b42) (w 0x10e015881f03f2 0x2b6639809515e5 0x2544a0882f10e1 0x24b42b6881a815f)) (q (w 0x11d465c89351272 0x2ee206ec02b03f2 0x180c70286c90ca2 0xe2417080dd015e) (w 0x9cc1d383c50792 0x1afc40f804309fe 0xac0fc8cb90e0a 0x19e5ae8066815f))) (q (q (w 0x18a057c02b015e 0x141401b80430272 0x32e40b480af0962 0x20745db40378056) (w 0x20d4419877114ba 0x10e2488683106e 0x254476894110e2 0x19c35f881f1972)) (q (w 0x7e438280370a9a 0x1c143e340638056 0x24ba057c02b03f2 0x21bc03b87011986) (w 0x25449c88eb17be 0x374031892c81bb 0x1c1435f881f015e 0x11d401b854d00ce)))))) (q (q (q (q (q (w 0x32f2031c02b03f2 0x13fc0b0818516ca 0x1afc40f80af00c6 0xdc2a6855500ce) (w 0xde382802b03f2 0x18e23c80150821 0x19e0b2816307ad 0x2be0ba801f02e1)) (q (w 0x37633885771835 0x222a076c1fb01a1 0x198c6a440f19a1a 0xf641ed84ea821b) (w 0x5e639286d88283 0x182a0cdc491176d 0x6d20cec77d101e 0xa04122843705b6))) (q (q (w 0x2bdc5f984e08357 0x14d41e241b592fa 0x8ce07081668403 0x17544db8a5b14fa) (w 0x1abc5f2833b048a 0x1bec60083070cda 0x12842b18962846f 0x9c6018827084c3)) (q (w 0x9b45fa8085108d 0xc8a080c1010482 0x8342f042739cc2 0x15ec024429b8412) (w 0x4e40cb42a38afa 0x13fc2d242c79202 0x824009819285bf 0x111c0614193841a)))) (q (q (q (w 0xb8e30685be8187 0x1c3a143c0ff050d 0xdc400d432587fe 0x12445cc88088663) (w 0xd8e208873486af 0x220a1b3c4790821 0x32ac57b436d9ba2 0xdf64cb86171172)) (q (w 0x13a419c814717fd 0x237c33e882b132e 0x23341b68923132a 0x5c10b88e316ba) (w 0x220c1048013001a 0x12f41b28ca086db 0xe3e65084bc8707 0xcac64b80f30705))) (q (q (w 0xe0e45f82070416 0xb7e37f857705bd 0xe8e106820715b5 0x220a1d8c5bb0c26) (w 0xfd427043b596ba 0x81c14183b08773 0x18144b6420d841a 0x1e43f4428387c2)) (q (w 0xeee5c886b88763 0x20b44da897f14e9 0x153c26943c38d02 0x102e2bb8b8e87a7) (w 0x5a458d866d1339 0x4c00687f906da 0x101c722443d802e 0x179c5878d470326))))) (q (q (q (q (w 0x4c383843d0cd2 0x283c1c741938412 0xc445078382871f 0x232429b81931246) (w 0x3400b80130036 0x1fa21c1c03711be 0x3cc10685e91492 0x14ac6c484cd0ff6)) (q (w 0xd9446f801b16ea 0x64c491803709ee 0x1a540098017001a 0xe0c2528675053a) (w 0x10d42b88362841b 0xd8c5c4839686c7 0xa34104820b0ca2 0x83433c829d0026))) (q (q (w 0x83601b8383094a 0xd8e103820b1b0d 0xcac07989c30035 0xd8c3fd82070416) (w 0x64c491820d119a 0xe0e00b8013001a 0x3cc3d989c30ff5 0x143f58383065a)) (q (w 0x248c00d82070416 0x4c00b800d0326 0x1fdc1068c828707 0x4c00b800d0706) (w 0x14dc65089c8841b 0x836643820c8707 0x10f610482071ac9 0x13a4104820b1b39)))) (q (q (q (w 0x19fc415899711c6 0x64c491899511be 0x82e0098017001a 0x82c3fc83fb06f9) (w 0x238c104867f1056 0x64c491899511be 0x82e0098017001a 0x22546e082c31781)) (q (w 0x112630b88b91c6a 0x1bc2105c2170415 0x15dc20884830752 0xed43fb44758dfe) (w 0x4c00b800d0416 0x7cc693841c876b 0x132c1f9813b07be 0x15c429f8735099a))) (q (q (w 0x13dc252829d072e 0x5a4146800d002e 0x42c0f18198851b 0x248c1da820d0ffa) (w 0x4c00b800d0326 0x1e421e88ba853b 0x284c0a3817300ca 0x20dc3a1829d0ffe)) (q (w 0x42c10587f70cfe 0x248c1da820d0ffa 0x4c00b800d0326 0x10f62738e34853b) (w 0xa7446444e59172 0x19fc41a8a5d051a 0x64c491820d042e 0xed40b4802b0cf2))))))) (q (q (q (q (q (q (w 0x5c009820b0fee 0x13f42754013801a 0x14b435e41938cd6 0x6360c681bc8417) (w 0x5020dec5330505 0x336c4e5420d89fe 0xf6433c84f0842f 0xa360b0801307b6)) (q (w 0x2a5435c429d89fe 0x13a627b84ce876b 0x4143fe8bbb12c9 0x3cc27487eb0216) (w 0x5cc0e58c6c89df 0x1a0441b874309de 0x17a449187e900f2 0x10cc1ed83d70bce))) (q (q (w 0x1fec009842d0872 0xb5c3174515853a 0x145416bc5e10bba 0x4c21983d907ba) (w 0x17ba28ac6790da6 0x3242294c5151636 0x51c3f88175039e 0x1d0c4cb83410056)) (q (w 0x1e433e88371056 0x19e414e87fb0736 0x14543fc87e90c2e 0x20ec383868c8a5f) (w 0x10e421985290a5e 0x14a633c8013085a 0x22f42df8d830781 0x5042cd8d770442)))) (q (q (q (w 0x20ac4cb8c910ac2 0xe6c1eb83dd0cfa 0x14543fc86170cf2 0x2c6c49187050fe2) (w 0x506009842d0a52 0x112c19d82bf14cd 0x4c2948141060e 0x1faa0a0c6790736)) (q (w 0x32442b087350b96 0x185c33c801307b2 0x20ac4cb88370e86 0x1ff414e87fb0cfe) (w 0x50628a87f90282 0x5060a080370fe1 0x20ea14ec0791725 0x10e421981411636))) (q (q (w 0xb5a0a0c013085a 0x184c2df42bf8bce 0x2c6c5bb89228897 0x14a627b84ca8a2b) (w 0x145429585370fd6 0xe241c387f10036 0x4c1ed83d706ca 0x19d46b687f88a2b)) (q (w 0xf645c5856109d6 0x248c0a0801307b6 0x1fa2297c7f11636 0x16fc110820f04a2) (w 0xf7435c86030c66 0x2ba229ec01307ae 0x9041e087e905c2 0x14dc4b281f30666))))) (q (q (q (q (w 0x1fec27b87eb0a7a 0x179410684f5045a 0x22e430a87f90cea 0x1dc44bf89970db2) (w 0x158441b882d1056 0x1a5c2978b8b0cfa 0xf6c1ec83dd0fe2 0x4c21684390866)) (q (w 0x145458d89230282 0xec40b94333806e 0x1fec0a382410216 0x1fe410684f50bca) (w 0x345c45c85610c2a 0xf7401b87f11716 0x50400983db07b2 0x1ff441b87430cf2))) (q (q (w 0x19fc41589970666 0x1fc2106cb1b1246 0xf5c2b08b8b1aba 0x2c6c491820d0fd6) (w 0x1fac39a80130282 0x4c1ec8679041a 0xf642bb81928283 0x5043fa801307b6)) (q (w 0x5042bb87f48327 0x259413b87e8841b 0x31540b981df00f2 0x13fc3fd814709de) (w 0x10b421c843307ae 0x13ac27a81931246 0x4c1ed83d9041a 0x1d0c0a087f50ce2)))) (q (q (q (w 0x64c4918681106e 0xf2449583c48283 0x153c26541938de2 0xcce2818dca841b) (w 0x504639817b0fd6 0x4c21c842d0866 0xa245d943b18622 0x282433286e1072e)) (q (w 0x170c336830713a2 0x2d9c3fc44eb87ba 0xec42818d5709d6 0x4c21c83d707b6) (w 0x316062810e89d7 0x13be144835d1765 0x29f228ac1670e9d 0x331c28a8391027a))) (q (q (w 0x2b41d884ef072e 0x10b421c814109d6 0x19b418386650866 0x2b61ee801307b6) (w 0x50466383a9046d 0x2b415f80ad0026 0x10cc1ec83dd0cda 0x36cc3fa40ad8026)) (q (w 0x10cc0a08c730fe6 0x4f60098439085a 0x2d1a11bc22b0895 0xad615a85bf055a) (w 0x1ff4571813d12c9 0x31cc04a87f1015a 0x10e421684330282 0x145a09ec1470026)))))) (q (q (q (q (q (w 0xf7409e87f90bce 0x504639809507ae 0x4c21c842d0866 0xafe1528bb4827b) (w 0xa0400987071669 0x259415f829d1b5a 0x1f743a189b517de 0x1fa411b8c1f0fca)) (q (w 0x145c2f385ed0ff2 0x1ff424d83d707ba 0x31cc04a87f1015a 0x10e421684330282) (w 0x4ea09ec13d0026 0x83405684cf198e 0xf6c09e87eb0a06 0x210a11bc01307ae))) (q (q (w 0x185c35e884f1816 0x1fe411b87f50d2e 0x1fc41b885170bce 0x355c00d852b01e6) (w 0x140c10684cb099e 0x31cc1ed83d707ba 0x10e421684330282 0x1fac05687fd0026)) (q (w 0x191c5ba40ad827a 0x4f61b8810310ca 0x836295854f0036 0x1aea11bc2c10fd1) (w 0x29821a8c32306a2 0xe9c1e043918c2e 0x19dc2f283b70c5e 0xf743fc8ad10482)))) (q (q (q (w 0x10cc11b87e907b2 0xda422481f30026 0x1a5c1b0835106ca 0x3cc09d82370fea) (w 0xf74188820d09a2 0xf6c1eb83cd0fce 0x20dc39180050fd6 0x265c4ff882d12fe)) (q (w 0x26543f8867d1056 0x10b4219814118e6 0x2b449180130872 0x149445c420d8ff6) (w 0x2c1c6d08c1f0b9e 0x27fc4be83fb0c2e 0x1a5c33e882b132e 0x248c4ca87f1046f))) (q (q (w 0x10cc0a08c73015a 0xd460098439085a 0xf5c1a888e90ff1 0x59c5ec43518026) (w 0x8343fe83510fea 0x2dd2106c1410fd2 0xafc1e341a5834a 0x13440798aa686a3)) (q (w 0x1fac1ed83d70a9e 0x19f441b8743000a 0x10b4219814118e6 0x2b449180130872) (w 0xa2c00d439780f2 0x1fec1068079072e 0x31cc33e88370e86 0x10e421684330282))))) (q (q (q (q (w 0x83605689230026 0xe5e250886b09b5 0x8341ed85050995 0x2b449180050fd6) (w 0x10b4219814118e6 0xec600983d70872 0x14ac2a783310d79 0x14145ce87fd0762)) (q (w 0x143f583db07ae 0x1fc433e882d12fe 0x10cc0a08c73132a 0x248c0098439085a) (w 0x16fa198c20d015a 0xdc436086031cb6 0x1c8c1eb83dd0036 0x19f4416897f106e))) (q (q (w 0x50463989950fe2 0x4c21c842d0866 0xcc432380ad1246 0xec628283d28037) (w 0x1fac1eb801b13fa 0x31cc0568923000a 0x10e421684330282 0x2e7200dc20d0026)) (q (w 0xf5c00d87fd0a0a 0x83400287eb07b6 0x50463980ad1246 0x4c21c842d0866) (w 0x143f58a370037 0x50463980ad1246 0xf6c21c842d0866 0x1ff46b0801307ae)))) (q (q (q (w 0x6c29586b51a5a 0x1c8c10683310c8e 0x1433e87eb106e 0x2b449189950fe2) (w 0x10b41ed814118e6 0x4c21c83d70866 0x2b62b88d528037 0x137a106c1f91359)) (q (w 0x8fc13343318c8a 0x10ec30e8c90879b 0x2a541b986ba87a7 0x17c5c443dd8efa) (w 0x1fda02fc30717b2 0x1fda216c15902ba 0x1c3221cc08100f6 0x25fc13a444981ee))) (q (q (w 0x125460c427593d2 0xdc4184444b8926 0x1bc03481da8613 0x13ae2818bdc83b7) (w 0x3112277c93912be 0x129c0cf4515807a 0x32a0e0c4d10382 0x7bc23fc0d308fe)) (q (w 0x14be17985348a4b 0x14f6721830d0521 0x14542958275193d 0x30622aec505041e) (w 0x15d42b88d0d1116 0x1a042774583894a 0x22dc52484ee8b23 0x24e4110813711f2))))))))) (q (q (q (q (q (q (q (q (w 0x12046f7459b81e6 0x156c60c813b164e 0x151626485570a8a 0x1fd460c84090f9d) (w 0x22dc09185590a8e 0x13242a2896106e2 0x148c60c44c9921a 0x16bc1f484090cca)) (q (w 0x12942658d530f9e 0x48c3fa84f70cf2 0x243401c8371116e 0x148e01b89608813) (w 0xc8c17f84c90812 0x164441b8723063e 0x24e444d859b121a 0x102601c80f3041e))) (q (q (w 0x102427d858314ed 0x238c03344099272 0x102425284cf007a 0x19e45c7403d9272) (w 0x24e401e85830813 0x32a01ec93909ee 0x101c58e44c983ba 0x14fc26645458cea)) (q (w 0x29040c2455b894a 0x274c11f87f48b07 0x31dc49f88b68b23 0x2514110859b91f2) (w 0x167649c84ef007a 0x93a2d7c5ad1081 0x93e12089f5061a 0x3a607080e90371)))) (q (q (q (w 0x6e608183710645 0x32ba2d9c1691621 0xa9415780cb0a4a 0x29b411542a58502) (w 0x78c43e82a50e8a 0x5cc0ee80650b66 0x1d0c0a388e318aa 0x20dc39181b9116e)) (q (w 0x4e44b0890d0d06 0x1342152c20f128a 0xedc32a854f1786 0x9c1e082fb04b2) (w 0x8ac0f982598e8a 0x1c8c0dc88b711c6 0x83c09c8961106e 0x67a1dbc90d0d06))) (q (q (w 0x25ac07481c30a42 0xedc14282af03e6 0x20dc39181b9116e 0x251409c89610d06) (w 0x243415280f3041e 0x1aea074c1691622 0x67e4bf82751102 0x11b428782b91529)) (q (w 0x263c29a86bb09be 0x22dc323864d0602 0x9d44be81b90636 0x20b4415872312fe) (w 0x24a44718681106e 0x251409c8961041e 0x3a41b2890d028e 0x24e4277803d0b3a))))) (q (q (q (q (w 0x17f4236819e81d3 0xc0c4c7810709be 0xc6c19186470c9a 0x20b4415872312fa) (w 0x9620cfc681106e 0xce212cc1c3055e 0x48c3fa823f1ae6 0x153c0f982590072)) (q (w 0x1c8c0dc88b711c6 0x25844868681106e 0x96610789450272 0x9641568a390a69) (w 0x1c8c0dc88b711c6 0x25844868681106e 0x96610789450272 0x253c129816b033d))) (q (q (w 0x19541a189d7045a 0x14ac17f80f309a2 0xc6c19187451b46 0xd94156837b04ea) (w 0x20b43b8892911c6 0x20dc39181b9116e 0x4e44b0890d0d02 0xfa0b5c8f9041e)) (q (w 0x67e0f7887d029e 0x22dc0cf854f0385 0x4e44b087230372 0x1a0441b8743041e) (w 0x67c0798a8e833f 0x96447c83d502d6 0x243434088370e86 0x166c4a2416b928a)))) (q (q (q (w 0x14642c8419f82d6 0x87c3a289ef0672 0x3a40b5819f0432 0xf4277893911c6) (w 0xdcc30386c081d3 0x3cc191874a82d7 0x34fa0cfc0e9041e 0x28542c140398072)) (q (w 0x24e428281f90072 0x30f201cc0e91136 0x22c60c844b05e6 0xbc444854b0a7e) (w 0x337c1568519070e 0x24343a588d719a2 0x24e4282803911c6 0xe6074889b03f2))) (q (q (w 0x7e42828a150309 0x22dc1b8855c8433 0x258410c85150a9e 0x86628289450272) (w 0x22dc1b889d9033d 0x226c01c82190256 0x251409c896101d2 0xe649c84ef007a)) (q (w 0x133201ec44107cd 0x26f468640e98932 0x8662b88d8a833f 0xec210fc5470999) (w 0xa5419142598256 0x11440244275852e 0x354214ac51d08f6 0x124c02442a587d2)))))) (q (q (q (q (q (w 0x154c694431b892a 0xb7405e43b1885e 0x5ee0bd88fe85bb 0x2e0a1dbcb170dd9) (w 0x2409d44418c3a 0x5940b187fc8277 0x242c34981968897 0x24020cbc90b1466)) (q (w 0x11b64818b1b1b66 0xdf62e7822d06f9 0x11ee4cb856d1c69 0xf7454a853b0d71) (w 0x1e1c3f7839f073a 0x15bc2b386970852 0x145601b890a89df 0x2402290c39d1705))) (q (q (w 0x5ee27e850302f6 0x17ac504846d1219 0x9c20bdc17b0e0e 0x88c2dd85bd08b2) (w 0x116620687ce84e3 0x242437e81f313c1 0x2adc59c88c08abb 0x53c43481e30922)) (q (w 0x23941e480790f3e 0x374416081f3110e 0xeac1bd89090dfa 0x240445f855d0a6a) (w 0x15766bd85a48757 0xeae4848b1b0755 0x228a2c1cb1b1211 0x160c48083ab17a6)))) (q (q (q (w 0x16440bd88e48b23 0x65c57e87d90e86 0x24041d588a31212 0x221a0bdc8ff0b06) (w 0x140c484817b1ba2 0xbb4572417b9212 0x24240bd8a088757 0x160e175864082f7)) (q (w 0x11b42c8c7071671 0x5ee484817b121a 0x11b62f8852f0ec9 0x14be68b81d71921) (w 0x15c42cdc0f10091 0x133468d89568b3b 0x166c29f8219015a 0x13dc33a84a50a8a))) (q (q (w 0x16de3558abc8b67 0x179e64e8d850821 0xb722f5c2d11499 0x1a438742dd8912) (w 0x1447f448980de 0x17f627f85051202 0x38f2300c6791991 0x51c623460b88fa)) (q (w 0x311a276c88709da 0x78c2768901029e 0x11e4249886900ea 0x13b62c68887052a) (w 0x240433a8df11b15 0x228c3e5800503be 0x12429f854311fe 0xa54443858d09da))))) (q (q (q (q (w 0x180448044ed88a2 0x14fc28f88ff000a 0x13b422882950092 0x10c47244ed8b1a) (w 0x124c434860b0cf6 0x30140c1404389da 0xffc1fb80de8307 0x60c3e58b1e89db)) (q (w 0x60e1f983670b8e 0x22e41b2839b078d 0x60c64e890d16ee 0x5ac4f1863f05c2) (w 0x23fc4518283185e 0x23ec286853f0a86 0x26d414a852b0916 0x265c4ff882d12fe))) (q (q (w 0x19f4419881d1056 0xdc48580431206 0x25ea0c1c5950b26 0xe6c55d451f930e) (w 0x23f445c83650c7e 0x11f428f890d16ee 0x16540c1804900c6 0xa54295848b0b26)) (q (w 0x2074415899708a2 0x10c481867d1066 0x18e2c680371216 0x164c29f8d7b0091) (w 0x1447f84510752 0x37020c1c0631202 0x2c1c302863f05ce 0xc6c47e8c2f10d2)))) (q (q (q (w 0xa842a7853f1146 0x25fc4cb881d149a 0x19f4416882b1066 0x60c486869716ee) (w 0x18c480800511fe 0xdc48580431206 0x14ac245890511f6 0x11e428f404382f6)) (q (w 0x278c2e3406388fa 0x108c02384048307 0x1e6c6484047883a 0xd1c4bf89970d72) (w 0x2e2c5bb882d1056 0x305a14ac6970cfa 0x17a4712431b8106 0x10c2d044798b5a))) (q (q (w 0x28b425d40438b4a 0xe6c5c5447d8212 0x16562068d308b27 0x19e41878163067d) (w 0x183e0978bf68c17 0x1672317c12f1291 0x13ec2528a770aea 0x10e37f80428b3b)) (q (w 0x17ea328c67b02f5 0x152c02445fb826a 0x1294266851d0aea 0xfbc03384088cab) (w 0x129432a88bf09d2 0x19560fd879489d3 0x10bc21584a50b35 0x4ee008813a8b37))))))) (q (q (q (q (q (q (w 0x19a62b885750091 0x3154204c1470811 0x3cc484888703be 0x19a427486510b3a) (w 0x19e46a946878b36 0x19a434388a30bf6 0x13a625284e90b36 0x13a22cdc7a707cd)) (q (w 0xf420f44e989ee 0x14d41e045fb8842 0x1a1e3558c8c8cd3 0xdfa345c3ef18ad) (w 0x7c42cf437f8d4a 0x1aa627c84cc8d4f 0x1abe2d685e90d8d 0x1ad65e78a931cbd))) (q (q (w 0x1faa224c1070891 0x1afe070802d00a6 0x19cc37a865d0675 0x5740ac87ea8d87) (w 0xd541538aa28d8f 0x12842518aca8d9b 0x9541168b9e8da3 0x309420f863507e6)) (q (w 0x79454b463580f2 0x5ec44b810306e2 0x21e44ae88b31282 0x144e289846282f7) (w 0x22aa36fca8502e5 0x1b86480888f0206 0x2974419881d0121 0x1a0c41b8771106a)))) (q (q (q (w 0x2462828503112e 0x180c3d483970efd 0x83c01485c1007a 0x20ac4be882d12fe) (w 0x120463f439787be 0x27423146f9881e 0x52471146fb87d6 0x2d2416d83428dfb)) (q (w 0x30d2380c677048a 0x3ac5e3435586aa 0x2f1a075c0e706aa 0xd641ae8c3501c2) (w 0x16b433b80eb0cca 0x49454440eb860e 0x8942dd82b3065a 0xc1c2d682450522))) (q (q (w 0x34821aac0eb002e 0x39c1a186650dce 0x2104241830701c2 0x19dc2d683550bbe) (w 0x16ec159832c81cf 0x58c20742b3844a 0x39c15982910e02 0xd5442085df0906)) (q (w 0x19dc008801701d6 0x2b4a00bc3070b5a 0x10ca073c2291512 0x2cac2f082d70492) (w 0xc1c2d6867701ce 0xa42073c013002e 0xacc19686130702 0x16f42dd8a8907da))))) (q (q (q (q (w 0x82412483d90452 0x19dc2ef85dd1692 0x3ae00b83070b5a 0xe9407787471469) (w 0x39c54e86a50c52 0x3ac18385ad1bea 0x16ec11483f081cf 0x12bc21786130a2e)) (q (w 0x16b433b8a5b0cca 0x3be0738017060e 0x16b41128a890565 0x2d144204209860e) (w 0xd5607585ad0492 0xd541ec843305ad 0x3bc00b85ad0cee 0xfb430940ef8412))) (q (q (w 0x3bc11485bd0b76 0x39e10480e70b5a 0x18ac3808e6f1081 0xc1c2d680e7048a) (w 0xf5a073c01301d6 0x8a4075c5bd155a 0x177c2ee824907b2 0x39c00980170b5a)) (q (w 0x8a400d40ef8cee 0x13142de40eb81d6 0xe9433282250566 0x1c041a18b450dce) (w 0x3ac124884100c2 0x4c00b83070b5a 0x39e077867701ce 0x3ae2d6801701d5)))) (q (q (q (w 0x3aa077c07918c9 0x103471c40eb8026 0xe0430942b38cee 0x316c1f6832d0b76) (w 0xb5e2d683d70076 0xb5c2de82290281 0xa6c12282090522 0x5c18386770bc2)) (q (w 0x16b407382b301d6 0x199436286128537 0xfb4196800f0956 0x8a42de85bb1512) (w 0xc1c33b820907b2 0x16b415980eb002e 0x5e073829b080e 0x3410383a31ab1))) (q (q (w 0x39c15980eb002e 0x12ac528400d8b5a 0x3c1f682e2802f 0x182c0a040e78452) (w 0x19dc00b80e701d7 0x342ec83070b5a 0x367200bc407081a 0x39e00685d9060e)) (q (w 0x89430880a7056d 0xebc3058b2b0a32 0x39c18383a70e8a 0x342ec80130cee) (w 0xec6c185be814f 0x2cac1148ad314f6 0xc1c2d686770c16 0x29c00685d90026)))))) (q (q (q (q (q (w 0x59c19f4017802e 0xee18386771682 0xc1c4e38a9b1655 0xc1c53e8744814f) (w 0x38401d40e78026 0xc1c6ce833f01ce 0x3400985d9014e 0x241a006c0170cee)) (q (w 0x1ea41f380010052 0x5e3c2877f0ec2 0x29f41bc80c50a31 0x4c1838677186a) (w 0x1ab458a403b801a 0x39e2ab86ce814f 0x29ba0a0c2251b6d 0xb6c103c7450a32))) (q (q (w 0x19dc12485e50026 0xc1c19d800d0b5a 0x2ef2104c6770492 0x2f14103422582ba) (w 0xa6e0098677178e 0xde428c83850189 0xa6c070801b14f6 0xc1c33b803b0412)) (q (w 0x23b2006c00d0026 0x1b3a01dc8eb012a 0x2d2062c6cb0b1e 0xdfc36584570c7a) (w 0x183435286e90dc6 0x333c31e80e6816b 0x2d42f2840d095e 0x2a741a183a50d5e)))) (q (q (q (w 0x92400685ad0cee 0x1bda05ac60d0d4a 0x31431e85bf08ae 0x16b41d683a50d5e) (w 0x38630686a5001a 0x16b42dd85d31541 0x1a9406240e78c1a 0x18f415681b0818b)) (q (w 0x19dc07080e7018a 0x316306800d0b5a 0xc3406287911629 0x5412485ad016a) (w 0x2c3c4c8850a816b 0x2d4030815d02ca 0x2d600a82490c1a 0x2dfc268865b0e5d))) (q (q (w 0x165c2c28ca5037e 0x8ac23182850b32 0x152c2df863d07aa 0x5740b2850b1a1a) (w 0x2c3c6d38015001a 0x2e6a062c2490b5a 0x1b9c1a140e18492 0x31407040e78cca)) (q (w 0x44451540c58036 0x137437041b194e2 0x20ac3a1897d0dbe 0x2440bd8685106e) (w 0x15842c48989019a 0x12bc37f84c30e5e 0x5740b2805300b2 0x1c6c1a18499028e))))) (q (q (q (q (w 0xa441d280a7061a 0x16ac308845d08a6 0x2c3c2f28629018a 0x342d686771b4e) (w 0x6c05a80150492 0x34342dc40598026 0x38205ac6110123 0x6c02c80c580c2)) (q (w 0x3862fe890880b3 0x23fc48480051201 0x116c22a851282f7 0x4ea104c45f08c2) (w 0x198c08684cb0ab2 0x127429687c08537 0x47c0978432855b 0x14fc2a5834a85af))) (q (q (w 0xb8e18686a085b7 0x3822196c3470eb5 0x19c420543558206 0x35e420884f086b3) (w 0x23921aec8030cf2 0x34721bcc0791c7a 0x37c35c841f1cd2 0x5340e882ad152a)) (q (w 0x23f41bc81750292 0x38d430a861d0c3e 0x241434b8c9112ce 0x20dc3a1800511f6) (w 0x20d452e882d12fe 0x1a0c41589971842 0x5a436a802b1216 0x20dc3a18c228057)))) (q (q (q (w 0x347414143798d06 0x10143d887ab0f0a 0x23ec482856706f2 0x20b44bf89b5000a) (w 0x265c4b386170c3a 0x31b2141c6831056 0x38f435c88e50972 0xa0c20f84210c62)) (q (w 0x2974416897f0d2e 0x23f430a8683106a 0x1302015c02b0a2a 0x72c36c428388fa) (w 0x5cc0a38d3d121a 0x20ac3a189971bda 0x191424c8683106e 0x1a0c41689b5097e))) (q (q (w 0xde633d84b102f6 0x185c48685771265 0x12c40bd81fb06f2 0xfcc29588870cf6) (w 0x21a420a84190916 0x42438743798922 0xa0c1bc8d1d01f2 0x23ec482848f082a)) (q (w 0x4261fb83ff110e 0x1a543218d4b0de9 0x331425687fc8507 0x29342228dfa86f3) (w 0x2974416897f0186 0x3242061c67d106a 0x20ea1bfc9670592 0x10b21c0c53f0a96)))))))) (q (q (q (q (q (w 0x7e416f43a382c2 0xeb6355878c85bf 0x156a056c4ab0159 0x15f403143af89ee) (w 0x81e1d3820680c7 0x672070cdd101c1 0x19dc087419d8be6 0xec600583b0821f)) (q (w 0x147a1eac15d04b5 0x196405343d78afa 0x6c61b881b0814f 0x2312196c5f30659) (w 0xf440aa43f187a2 0x76e03c81da82ab 0x66a205c4750825 0xb3c05e419b849a))) (q (q (w 0x1dea167c0d3019a 0x104e3c484118476 0x6a216c6ff1a9d 0x16d43274433801e) (w 0x14ec52644459cf2 0x10a434b8a9507ba 0x24a1eec77f0fda 0x2a52049c3d907b6)) (q (w 0x143c35e43d9985e 0x1d1419d43db8d32 0x117e1b8899a88b7 0x354a23ac09f037d) (w 0xf1223ec6710aee 0x24ba241c3870e0e 0x167a255c0950272 0x3242257c4930aea)))) (q (q (q (w 0x16f2234c46b08d2 0x4e447544c59b92 0xb242e744f191ee 0x25544d942c98586) (w 0xccc4a1893711ee 0x13f46ff433391ee 0xcce47b83330cd6 0xca2287c62914b5)) (q (w 0x5cc07981051882 0x254c60f897d0e76 0x65c183800d129a 0x374444c833300f2) (w 0x24dc27e89430936 0x262c14e41978a06 0x147e0a7849b183e 0x13f44a18333129a))) (q (q (w 0x140c49b8dd11132 0x17ea0cbc1970b22 0x65c5ee43338e12 0x65c002895c832f) (w 0x93e132824e8aaf 0x996096811d0fe1 0xa9c1db8dbf05f9 0xede1d483c9078a)) (q (w 0x2d4a2acc2130e31 0x7642adc60f0cc6 0x299a0ecc1850316 0x4c40ec457d966e) (w 0x37a0ecc1f90a0a 0x130425e849d093e 0x57c27f825a8b1f 0x24dc2ab894304b7))))) (q (q (q (q (w 0xc1c508459983b2 0x58433c83048b6b 0x155c4a1859904ca 0x7660fc81d9126e) (w 0xcdc3f880530799 0x14dc507858e84cb 0x10e0fc8042866f 0xf3630d82310b91)) (q (w 0x168c451852b0349 0x5cc0ba81dd16b6 0x6963758695029e 0x39521f5c3eb09a5) (w 0x9c43fe45998ac2 0x293419686bc8b77 0x3404127432d8d2e 0x93e33b85ad0bd2))) (q (q (w 0x3643b945dd89aa 0x1f142228173069a 0x1b6444a84d709b2 0x179430a8c911b02) (w 0x170c47d890507e6 0x5a407d890b0d2e 0x265c41b8743105a 0x5a06cc5ad1056)) (q (w 0x1e407780c31cda 0x18d40148a56802f 0x23ec5a68c910c2a 0x2974415899712fa) (w 0x1dc403c8253106a 0x3ec485867d106e 0x15b4328890902d2 0x5c1fe80d9045a)))) (q (w 0x1e5c2ee88e500f2 0x20dc415877112fa 0x170c47d89050cfa 0x5a407d890b0cee) (w 0x24343288909000a 0xdc30585ba802f 0x9042d685e908f2 0x6cc0171202))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,8120885333),(3,32038784983802034472189980),(6,1892533),(7,119860593524869),(9,163),(10,119860593524871),(11,9371986419920260202521),(12,119860593524883),(13,9798992004),(18,1315075283132653589),(19,1153014424212340893),(21,3651148202001380766261783440859144),(27,253),(28,139649050722388),(29,1139528367697362984),(30,1459212464192790532),(31,1261030437330010129),(33,9408839395468484223028),(35,99143944944950097314693188),(36,981897982156111924),(44,77077544378098693304369284),(45,13825794191),(46,126457663250575),(47,17114243207),(49,9445881502405955821775),(51,968382232652865668),(71,210015244730415),(72,8707908162163903733966),(73,65289927088808932613865604),(74,16979255381),(75,589413590835612635616317265528719797256196),(82,876630),(83,77078282306397989200248994),(86,1108005919353659527),(87,1261025489527685125),(89,47153420172228459812274196),(90,70126036447871639431520429),(97,572025880273592390),(98,140203236319367),(100,1116985623434682453),(108,9371986419925763129369),(110,140204712845502),(111,32039855016569794759639046),(112,119309092462644),(115,631423777792011836102416842902),(116,990910679572709459),(117,118208641155204),(118,936845489248256136),(119,544974042382540825),(120,8043753310768959439053),(122,1002816059063645395572853194758),(125,1139537711398584407),(126,15089819494548301324294),(128,8560329674634894262425),(132,56495841030959137238282654632200691764),(134,972894631259168916),(135,1071983718196265132),(138,10939957300),(139,20771337599837721755763337266649415684),(140,66498188942734347585355909),(144,6678478045741919027240),(147,1612356293946564646),(153,196819762864198),(156,139102516093015),(157,810733705035423879),(158,4612231004563391619097),(159,140754603008175),(160,1017926228882399405),(162,14021056788617746849869),(170,1788117074863382532),(181,1711436584051908637),(188,1391682112034029630),(189,1117010369560608820),(193,7261357683377394136913486696366124),(195,968391028141875336),(198,8117414157133615890459),(199,188022327492615),(200,4686036004055449993264),(201,77380661425339424065208480),(202,1035947774888738918),(203,16913473660),(204,544953148775759889),(205,13578280981672371757073),(206,4575283464424686731308),(207,8117540287063529136276),(210,1716586591007829418075031695589107662092575609683651534856),(213,127558852403350),(214,1860056472005361702),(216,68725181423645),(218,8377269068686499480202566817071126),(220,11363757328497979400217),(221,923324245609709713),(222,1711554783766814797),(224,4462657534504405039909898948853900),(228,702644013698023452),(236,138550613057660),(237,124825391345890243123552265),(240,1148536666664910919),(243,76775866388575340004229286),(244,548888),(254,27112816739),(255,26643054691),(256,9445588745336875384989),(257,27381252195),(258,139102651064468),(259,12819275938),(260,1017926227808551053),(261,14020088513048997437500),(262,1148539965535879321),(266,1315075283132653572),(267,59485103001838242485635442527357485100),(268,1108005919353659542),(271,8080646798916378140820),(274,127005539639431),(277,810742502202318980),(281,963853893275656326),(282,1324083581899038726),(283,572025880273805399),(285,1720444884831682607),(286,9445881505704490549398),(289,74357498236005665555644551),(291,102770058275970783923052564),(293,1035923583082487942),(295,139653480628393),(300,117111142981785),(301,118208238657671),(302,9150287705672744869909),(303,1612345298024652847),(304,1540300898462031959),(306,623974978993016326537966813308),(312,1135034664614174853),(313,93095995991450509312958484),(314,1387137825576951828),(315,17114144925),(318,9445881510100255178912),(319,37480611392548597035008028),(321,886442146226130697281895981126),(323,14647097636781151133702),(325,1261055726365909000),(326,7969961797884849471620),(327,1333088032106160145),(328,102266259734690),(330,314474553374939046067520831516),(333,534854479835226632475915780231),(334,10330559516385485201430),(337,9408843898519966613556),(338,118761551667348),(342,15385147559110341468186),(345,1044962122311327879),(346,68312426258419626032734356),(351,124257968726189),(352,140199075266717),(354,1657394489108856879),(355,1139528365549494324),(356,1612345296145604655),(359,62871743399174749788635270),(360,3121273),(363,7859245309593845407878),(365,995412629463040040),(366,16040190086),(367,140202162651289),(369,105015374389413),(372,4649875532691232542928384145858649373337337902),(386,135252078149780),(388,4612068869479248314397),(397,62870636635070971340005509),(402,14647178704324095262724),(406,940872817863762157630843633692),(408,1540298698364862486),(409,812114055796262785337379569668),(410,10920756244804012417032),(411,309521583738481003734967156742),(412,12752044182),(416,135252682383510),(421,981897982156013608),(423,56830500675521953608086827419430060040),(424,77379591266467577085665440),(425,130870721258093759498174490),(426,10330415388002196004872),(427,197367034945544),(428,140202162692246),(429,139100369002656),(430,65289927305010853933555862),(431,1108009767241474203),(432,1711436586065240109),(433,117110136397977),(435,126457864577158),(438,10939588632),(442,1261055727976554521),(444,40878426359450086351581621851062829108),(446,1022646675996615621533512687686),(447,1720444885033271343),(448,1117014217918627960),(449,4612231000715570683924),(455,4612231004565539356692),(456,1612358492500017239),(457,1153060604975915181),(458,1333156202632519705),(459,34439219386211227058649757809121477373403035353125),(460,69825901346903),(464,1116971880478416921),(465,84122774044758),(466,140200551743650),(469,1333088032240377873),(470,17181958363),(471,120410953392276),(472,923325895078477957),(474,7707625171273088210691284502265902),(475,9445881518895475720336),(476,1540282755446333462),(477,114856291674506783622119516),(478,89767428002753391838396436),(479,972869339471618183),(481,4612231013362102345748),(486,1612345298024521769),(487,1540300898461999186),(488,188022797295683),(489,14094969866804347396144),(490,972895727750684807),(491,77380661366789332052598982),(492,7707625167344079296943739684372509),(493,1711436584253612092),(494,517250301749823220952529400501151098945582),(499,1459212463857246212),(501,8117540287063461625989),(504,14648255077280829849604),(513,9298203972522273767557),(514,12027736550504854511622),(516,122060220833815),(517,140203169210502),(519,117661570228358),(520,1000371008844382951359719620652),(521,519972560624343499849060016147181894844460),(532,15053020595190753755202),(534,1148539965535813789),(536,990910679572783237),(537,981897982155833478),(539,127006345101462),(540,7895895594564756512854),(541,202316515500080),(542,945870819507439555369884655636),(544,21104030009140724628202379155176013868),(546,69294386217543248529812264674453372978),(548,14499438108649850052614),(549,968372886065676340),(556,1040450275608535175),(557,1107983376412098722),(559,11363757328498918924313),(563,1148522370530853014),(564,1720444885033164879),(566,1153010575787401361),(568,68629144009654251201440942259461283910),(570,66497856833787026402918545),(571,128452427041132916653998094),(573,1860056473481830487),(574,1148536666665402503),(575,7637744768020833730696),(577,1121500772967907485),(580,1787965337627672585),(597,1139537157682937943),(599,8117540288163107569809),(610,8560280159230396498068),(612,6493907013966452817953),(625,544961945942671368),(626,115462746521904242598551572),(627,1261060126694121492),(628,118211795648564),(629,2040021),(630,32040334654437557770166290),(631,7707630123940456248278717190127679),(632,6198664521646495924264),(633,5152346095370369300684856124219412),(636,977398225181523992),(640,74357424381469327717720201),(643,262463237744553761983627837444),(647,9408970012505484394658),(649,584376010969011970168549965992),(650,12080611380),(651,1135034664614461636),(652,103915996954786),(653,15495837029652341907482),(655,3800421139084550152217),(656,21104029996757394931255398484958101548),(657,17046683772),(658,7637744766371566289032),(659,74959046177398833338679416),(660,990910129817403588),(663,14093884498194371297303),(666,103915527094429),(670,1107981177388810390),(674,1040450275608510671),(676,1391626030229389320),(683,138546787311701),(684,123615100264526885496700934),(685,65289853387404879456182405),(686,77380661294731737477660832),(702,99517480599676),(704,131407076245671),(705,1657384041869320233),(709,196821105041475),(711,102762605791365006471888902),(712,2040039),(713,860257356205727838),(714,8523368657784918950023),(716,8227639708527095914504),(717,1787975236655292420),(718,968391029953863732),(725,16913375373),(727,127558852591782),(728,1540287703248429078),(729,1040449725718233140),(730,118209648050326),(731,9408947487359716991123),(738,1720444882952626235),(741,10330604569975421575193),(744,17114521811),(747,972895727750684808),(753,56494725384528362084999568864028565510),(755,631423777459952433327488295118),(757,572025880273846364),(760,1153018272503038109),(763,140749233774752),(764,8117549295912521187534),(765,12102523324816919953412),(767,1148522921024987298),(768,999917878962176153),(772,8032745365302281415640391833042985),(773,14429765779),(775,7969952822022145908869),(777,138554371571884),(785,314470321470415540720478142508),(786,311994441502579288907440308268),(790,131407076245678),(791,8117540287059971874949),(794,6653363284858724441048760076017689),(807,1878068121400131634),(808,16711581748),(810,936841640957542536),(811,572025880273862750),(820,7010555477212431384733),(835,77380661402825826122817742),(836,1387141674538803220),(837,990910129816895621),(840,8043735294171023548500),(841,16980582613),(847,111232096363470263503101960),(849,1544761063218905096),(851,8191345279406278156433),(852,66498779337617298539855896),(855,139103724478633),(857,9445881483161414942880),(858,940945658042776948584794128487),(863,954846144130785364),(865,1148548761762906278),(867,954847243776589908),(870,105016045478050),(872,54500497978026192790541564128384065542),(879,10330933365181262250004),(882,32040297616812779986280454),(888,1153061708313116862),(889,1720444885033214014),(892,77078245480472634096861318),(893,71334740884036637108084869),(894,1787965337627713540),(897,6936846556150166631343406427873284),(901,1117012568382251128),(902,1769950938648330244),(903,1787965337157812228),(904,4612100396326377136148),(906,1823994134176776196),(907,3318039),(908,1842008532686258180),(909,1126026915603955899),(910,15385147558008749203476),(912,186922681524277),(913,3547445),(914,3137845),(918,3514641),(919,140754603163870),(920,1751958533056086060),(921,1769972931565568044),(922,1108007568553976006),(923,1540300897656692758),(924,3514653),(928,3514649),(929,3547417),(930,12819202210),(934,3547421),(937,9445588749185166082193),(939,3219749),(940,3252517),(943,1477228511097069575),(945,3252519),(946,1153024869572804753),(947,9445881487009235861649),(950,3481897),(952,3547433),(953,1787960941393371154),(954,15237452008780970213426),(955,1783483730447679532),(956,126035017979635242799349786),(957,1819512527466643500),(958,1842030525603495980),(959,14352044320389790793794),(964,14942340130748496445506),(971,227057674674255),(972,124826092304153396034289690),(975,102266460979345),(977,1153042465181786265),(978,115465033918169381509677135),(979,3252549),(981,3252551),(982,3318085),(985,815235655193903188),(988,4685936903969973608456),(989,3481929),(990,8120721416),(992,126035128804232467466305562),(993,3318109),(994,14610298737421724516418),(996,549947482372173118310147305839199252430852),(997,810733705034899477),(998,534854480019739119655786397847),(999,972895731307823239),(1001,15384967400829044949012),(1002,381133864561177878004133271037390616674310),(1003,14020088513049064480837),(1005,1333157302144147481),(1007,3449175),(1009,3514711),(1012,756685010740740136),(1019,963850593599782998),(1021,684627416702812184),(1022,810728206269186100),(1024,13209409048328652177495),(1026,3449191),(1027,71946615370702779726509971208621162502),(1030,1531274456948449300),(1032,9445881505702007373986),(1033,12617949353),(1034,11363433067675876753413),(1035,210563859578960),(1038,3481969),(1042,1860053722890649650),(1043,188022595969049),(1044,51177427936563469212387987540404125700),(1048,83572548050968),(1052,51177427936563469212387987541813526534),(1053,1117012568181407864),(1054,140198605463705),(1055,1116976830361927800),(1058,209464347951152),(1064,12148088980),(1065,529902415638651097669916074016),(1073,5030423856781230768170588828778516),(1074,544968543817842708),(1077,1711436585126060123),(1078,1148512474322190486),(1083,563016480049553468),(1088,15053034108739421585474),(1098,1697925787183595597),(1102,69827109380183),(1103,76473081297118850762317849),(1106,127005137059990),(1107,7859069664260307075112),(1112,17114218646),(1116,1720444885033345086),(1118,102266461036706),(1120,1035926876180766772),(1121,8120721449),(1123,8043573137642443882629),(1125,1315111018065862660),(1127,544951499508334612),(1131,7969952809929397239961),(1134,83572547723273),(1145,1148517422124515488),(1150,1035926878865449012),(1155,89471357796387604540751878),(1160,117110136447109),(1162,127558852419759),(1166,756688860172288040),(1167,810732055700734004),(1169,1116972980930379896),(1170,66526292500502),(1171,963883583310864535),(1197,1711436585125773371),(1201,1540287703718486098),(1203,1720444885033271358),(1204,1540282755446382614),(1207,1720444882952806462),(1208,1148538865755750560),(1211,11363577188362718978073),(1212,99517748977817),(1214,3383639),(1215,3416445),(1216,1071984270166614182),(1218,140203706269886),(1220,66498963579883003948712076),(1222,1265563178176757782),(1223,1540282755446104086),(1225,1531274456680013844),(1227,3383679),(1228,4612235518062315143248),(1231,3137657),(1232,18135842865286575351300104),(1233,8191345277757010739353),(1234,3800443658184345960468),(1239,69824827482120),(1240,3121461),(1242,3416405),(1243,9445881521099197178046),(1244,3449173),(1245,124830114018639879542071318),(1248,1612358493842235462),(1249,544983385614000148),(1251,12147957893),(1253,262470492037476332793191841836),(1254,17181909207),(1255,1540278906014343187),(1261,990910679707459732),(1262,140200484683926),(1263,135252682129555),(1265,33551491928950896100589612),(1268,3416373),(1269,15385134050510213890067),(1272,3514709),(1275,3449209),(1277,1265563178176782358),(1279,3383655),(1283,15384967400829514850324),(1285,4686036005155095838768),(1286,4685968442363652587568),(1291,6936846556150277352345194207944727),(1293,127558516768877),(1294,127558517137613),(1295,2531625),(1296,7969714102104837128325),(1298,855787295105851537),(1300,3449161),(1302,32039670540121858879045636),(1303,2150190453584585897409895756611588),(1304,262470492258846274375257702404),(1309,12148048020),(1310,127558517031021),(1311,2793801),(1313,12148162733),(1315,3121495),(1316,544958096846561300),(1317,1878069769794920477),(1318,1711437685778645084),(1319,1531278304836354068),(1321,18135842811238431282331656),(1322,37783433354950489835978772),(1324,12544200349122673680409),(1325,1148555905367113890),(1326,3514697),(1327,810733700538114069),(1328,1612349146651181143),(1329,114860497212360430753120276),(1330,14094969866804146307119),(1332,12101528030948404568089),(1333,115459352541690304847102062),(1339,122060220833945),(1341,103366241173637),(1343,11363577184513824161817),(1344,24181099080591836279111688),(1345,1139548159443697837),(1346,92368640614409),(1349,1720444882952634419),(1350,27808430103891370167140360),(1351,1261055727171215380),(1352,1261030437799796756),(1354,37782953658532082238308398),(1355,232759023736076107084845989908),(1359,1720513056432185438),(1362,628947897418293169825456177318),(1363,1261055726097432584),(1364,972894631594459229),(1365,544983387224645657),(1366,1044959372659425413),(1367,10330415389651463372805),(1368,7674638256168252850185),(1369,62870636653085369849487502),(1370,6896328783197754171519024765239302),(1371,2951794321361308139528),(1372,990910679572709509),(1374,1126035161941188755),(1375,1387176309222187028),(1376,15790975927630359339028),(1377,121509860581523),(1378,62870046267194771252543621),(1380,202317387915312),(1381,54500497985452321573822414011513323526),(1382,972865490711109768),(1383,1540300898461999129),(1385,99517748904069),(1386,15089828501747556081668),(1387,4686036004056188305456),(1388,4686022493256701829161),(1390,990910679572062229),(1391,563017029335293981),(1392,5756068766866458976280),(1396,1333091880732508185),(1398,138001461330070),(1399,1148554259388268664),(1400,7674638247921580048417),(1402,1612349146651058246),(1403,15237506057473788264470),(1404,9408915964910768808070),(1405,12544348967910376710164),(1406,12544348967910376710169),(1407,3468379732013882777625),(1408,126033652911562739270451205),(1409,14020682989851023999036),(1410,180324604715016),(1411,1720444884832018526),(1412,12544348966810663755796),(1413,703178657696796512912180224020),(1414,1657385140105904173),(1417,66497856833787026402869393),(1418,631419243840446821342454792354),(1420,187472101801992),(1421,2040023),(1423,544989986912116756),(1425,6198808653876867432469),(1426,1108005919353659590),(1427,118761685827731),(1428,1117010915222388856),(1430,17114808535),(1432,59378191638545),(1433,1144050652847792215),(1437,1387163115082653716),(1438,1261021641035620360),(1439,4685936913318305644566),(1441,9150431836805820104824),(1446,1540282755445891091),(1447,6493974569610130817105),(1448,10920711204958843764741),(1450,14161526950),(1451,1153043565163184273),(1452,127004935749768),(1453,9445732881968514990237),(1454,14429741209),(1455,63477573991950504935607605853692813374),(1456,1720480069539831902),(1457,1144052858179518559),(1458,972865490711134341),(1460,15386372553602887204914),(1461,4685936913317969969160),(1463,89471283784231328468238340),(1464,2576140874392338474293128824471596),(1465,127006345150639),(1466,563017031751532604),(1467,572025880273715260),(1468,3088727),(1469,544992186069606422),(1470,4686036011201805647901),(1471,6641530511650326749316),(1472,950326048137601046),(1473,2535563671855448907461402672087084),(1475,1116971880478351369),(1476,17114218662),(1477,572025880273731646),(1479,1108007568553975958),(1480,124257968619629),(1481,10330559516384411435016),(1485,17114120342),(1488,1044959369370869893),(1489,9150287690829337960533),(1491,77380661366797577248817318),(1492,124807187701924),(1494,180324470497288),(1495,124806717800596),(1503,1783520567308533806),(1508,3375225),(1509,9445872497403912011936),(1511,1657394489109307440),(1512,140749233717398),(1515,684626311486185496),(1516,17114243222),(1517,633902378211985178799935684770),(1518,2040024),(1519,954842291477291049),(1520,38388006850642804537008153),(1521,14508622630532926236950536),(1522,136901949825159),(1523,38387453520385336395939878),(1524,1139529467276443796),(1525,9408970012501860516002),(1527,12544348966810663952413),(1528,1135011022027219100),(1533,1720444885033402430),(1534,138004548583588),(1539,3023129),(1540,1116994974048518160),(1542,1261054627055607827),(1544,1612345298024325127),(1545,9408884439710558396578),(1547,62870636594536924620849285),(1550,684616420914790424),(1551,1540287703248683030),(1552,210015244501051),(1554,1477224662806372377),(1555,24696938576),(1557,180324470693905),(1558,1711436584052031547),(1559,1711436584052023325),(1560,1720444884831576111),(1561,1783483730447704105),(1562,12617949332),(1564,1135025313731870844),(1565,7859209291242790887558),(1571,544953148775776264),(1572,1333088032240467993),(1576,8560307184677793996933),(1578,544953148775776276),(1580,1477224662940590105),(1583,118210252152982),(1587,13208364209365737398313),(1588,65894242622850078675615876),(1589,1720444884026376251),(1590,544958097047887892),(1592,93091900287288364071419924),(1593,981902380337037398),(1594,74961592143371466978656376),(1595,14295670941),(1596,124830114018653075896254551),(1598,14508622639543973983731720),(1600,16510115990),(1602,14462706768234515324934),(1604,62871005538427247334113420),(1605,801732003204415590),(1606,77380661420849021262217422),(1607,69823657410009289765077124),(1608,1720444885033402462),(1610,1711436585125765173),(1616,563016480049487932),(1618,119859250946199),(1619,732949363068061302342146899973),(1624,66498779238544706290983045),(1629,1261023840260243473),(1632,972895727750684820),(1634,74357424381469331744276617),(1640,117108257226888),(1641,8377269068684285226894576910385174),(1642,609136020532996765652402487430),(1643,74357424381469331744276614),(1644,50780529785106249844572200),(1645,196819494387791),(1647,972865490711117959),(1649,851250156950986844),(1650,1153042465383112864),(1652,6198813158030546354216),(1653,117110136520837),(1654,9076770979996407218326),(1655,7859128219301800099880),(1659,12544200348022960726041),(1660,1720444882952806479),(1661,56826646987983072070380302455355416580),(1662,10810269458237556883522),(1663,4686022493257306194000),(1665,99517748977797),(1666,1387141674135879699),(1667,180324470562833),(1669,8523143429419065597974),(1670,119861063303365),(1673,180324604780561),(1674,517249969098023311461261407400700556984364),(1675,572025880273862718),(1676,972895731307487380),(1677,990910679573217413),(1678,119688268305299409180672066),(1679,1261037034668236822),(1681,4464503915840610148361),(1685,1153061708312993982),(1687,139654017433777),(1690,1720444884832018519),(1692,135254091743382),(1693,140200483643415),(1696,9076770979996205965462),(1697,10330415394599735599109),(1698,210023767433310),(1702,202315508604967),(1705,9076798002144061571207),(1706,8191327264457945718919),(1709,9076770979996205637767),(1710,139102651064516),(1713,117108257128581),(1718,572025880273805374),(1719,6936846556150277352341345514569732),(1720,118211661512857),(1723,12550840489),(1725,1153061706366836926),(1727,12102523324817591599174),(1728,1720444884026613847),(1729,138554371571901),(1735,972895727280791687),(1736,118757524684936),(1737,15089733919008555704326),(1738,1130524467044843668),(1739,1387207095547764756),(1740,990910679237263455),(1741,14094852773213029195801),(1742,127006345150630),(1743,9408911461862038323398),(1747,15503769769),(1748,14021002745424701399110),(1749,64381498707634834069553192),(1750,981897982155882520),(1752,9334863232799689334808),(1753,8523669591),(1755,1017926228882333860),(1756,1017926227338756229),(1758,16040902799),(1764,1022438075987951764),(1766,1612345298024448007),(1767,972894631594852373),(1768,2039961),(1772,1540282755446358023),(1776,6247145584145743035067464222392326),(1777,5172633493308538060473234124062742),(1778,32038674249289998237229062),(1781,1697874653382606856),(1782,544953148775759880),(1784,680110066334113812),(1797,972894631594533012),(1800,954848886466486293),(1801,262471399174598936929398964252),(1803,1153051809486839968),(1804,1062977068563013765),(1805,940927526516756041472816939028),(1806,1697926886695206991),(1813,9076870067985173766183),(1814,7969952794534355206277),(1815,1540282755446358041),(1816,1540300897388216345),(1817,7969714099905612619911),(1818,1720444885033345118),(1819,13909259409475521249300),(1821,202317522141229),(1822,15973802153),(1825,135251877003414),(1831,1319612968828518444),(1832,1711436585126027349),(1833,2150158270771006118243477641109550),(1835,118210252030105),(1836,1333091880732491801),(1839,1711437685778645052),(1842,17614096554156082120614521895129235460),(1843,1387177408666705956),(1845,21103644603738431038246131261432184836),(1849,14647106646730057334788),(1853,139100369059993)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2614024 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x324429781cf188d 0xdc485834d9a2e 0x1a0c415899700f2 0x2394484890d0c2a) (w 0xd3223cc65101b2 0x2394415899700f2 0xd3632889090d06 0x193c35e83490ee5)) (q (w 0x7f407c84b9096e 0x7343c487c502e6 0x170c47d89050ace 0x6f434b88370e86) (w 0x1a0c41689b512fe 0x1944484802b0c3a 0x243427488ff069a 0x240406c88e500f2))) (q (q (w 0x12e414a40f9802e 0x24140e581df02e6 0x3e44b386511212 0x265c3a180790056) (w 0x23941a686351056 0x20dc3b8883514ba 0x23fc23c86770d06 0x243400b890109d2)) (q (w 0x145432880d91212 0x15845b0833c802f 0x2d943fe8c8f061e 0x19dc45f81f907aa) (w 0x221c27f8161121a 0x1a0c4158997002e 0xdc48586511212 0x36612487fc8057)))) (q (q (q (w 0x1ff412485930671 0x242448f8185023e 0x221c282890d0ca2 0x51c5c040f9802e) (w 0x4bc1f78b65099e 0x14140fc856d01f2 0xac480800511fe 0xdc4858017110e)) (q (w 0x5e48686511212 0xae2f4821d0201 0x9c410e82430ff9 0x198418785e90d5e) (w 0x170c45f8c8b10da 0x90400b86d30cee 0x2240188e1881f3 0x9a45ac82f70556))) (q (q (w 0x184609821d0056 0x3e41208da70bd2 0xe5a015c017117e 0x3bc129848d091e) (w 0x1dc4002807918b2 0x8b441a8a5d106e 0x24146cf85df07e6 0x239400b867711f6)) (q (w 0x19fc163890b0b5a 0x19444808909110e 0x1bfc1d640318056 0x5c062840e8113) (w 0x34342db87fc818b 0x94c10785bd155a 0x3142d7822d0492 0x19dc018862700f2))))) (q (q (q (q (w 0x5ec00b85ad11ca 0x221c33f88370ee2 0xc601586511212 0x5d405e82090991) (w 0x1aac0a3879f0092 0x12a455e80e70d5a 0x22fc3fe808d061e 0x239403c85ad0cee)) (q (w 0x189c31488870056 0x3cc15240e7802e 0xa6c1a1814702e6 0x19dc02c8d0d0092) (w 0x1660088887002e 0x3cc29a85471625 0x5d40b988a303ba 0x3e645f814f0516))) (q (q (w 0x129c355871b0522 0x18a431380e700b2 0x1e43a185ad0baa 0x2074018819b10d2) (w 0x297441b87711066 0x2424443867f106a 0x5ec45f80171202 0x16601588e50ca2)) (q (w 0x39e6868db70091 0x228c0d381a918d9 0x16ac35c86bb0a4a 0x242c32889090c06) (w 0x1bfc2bc81a48203 0x16fc1ef8c250916 0x1aac52d80e70202 0x83c1708abd0d2a)))) (q (q (q (w 0x94c57487fd011a 0x179411682450492 0x1d0c2d6867700b2 0x21a403c882d12fe) (w 0x1dc4419881d0336 0x19fc41a8a5d106e 0x242444382c71216 0x5ec45f80171202)) (q (w 0x16601588e50ca2 0x14ac01681c11145 0x256c35c810106d6 0x16ac6c183450d36) (w 0x1d542df87310c06 0x83c17082e505d6 0x8b41298ae916de 0x241421586270bca))) (q (q (w 0x2c03c890b0b5a 0x1bb2005c3ef003a 0x7ec37f80cf05ba 0x5da080c4d10cb6) (w 0x404079802d15e2 0x1bfc5d341018012 0x2ba431d822d0c2a 0x1174229810105c2)) (q (w 0x1dc43a1817b0c06 0x19fc419881d106e 0x221c03c86511212 0xd1424c834e8203) (w 0x8b40538b150e36 0x170c107822704a6 0xa0407c40a78b5a 0x16ac08080490c26)))))) (q (q (q (q (q (w 0xfbc00580a70b7e 0x16b433b890500b2 0x25f4416897f0e86 0x66c43480791056) (w 0x20dc3b88833103a 0xb1c33f883514ba 0x5c4808909110e 0x2394328817b117e)) (q (w 0x12044c2400b8056 0xc400585d3018a 0x296c38d400b802e 0x159426d40318522) (w 0x3543af86d11596 0x100c28b87fd07be 0x924207842b08ca 0x24146cf85df07e6))) (q (q (w 0x239400b867711f6 0x25f4015817b0b5a 0x19f441a8a5d1056 0x19444848901058e) (w 0x176424086c280b3 0x2e6a053c01700b2 0x1764053840f02ba 0x166005801700b2)) (q (w 0x1ff4053c30f1161 0x5c00580c5923e 0x19dc02c85e50492 0x89c07340f98b5a) (w 0x22fc3558a5b01cf 0x378c0a388b08203 0x43c018830d0932 0x40445f890101ce)))) (q (q (q (w 0x1642f2824501f2 0x1944484817b0cee 0x1342073c0170b5a 0x1bd407384a70a3a) (w 0x3e409783ef0202 0x19440bd800b002e 0x19dc02c85e5048a 0x14ac1dd40e78b5a)) (q (w 0x1a5452d84d1044e 0xfbc2bc86f50cb6 0x19f4416897f117e 0xb5c06286511212) (w 0x1794122824901ce 0x5c33b88bf00b2 0x2c2d682c71216 0x166328890902f6))) (q (q (w 0x2af435580b50091 0x19dc12485d50ffa 0x2e6c00b86270b5a 0x5ec2d688bf0062) (w 0x194400b80590c52 0xd0a05ac00b123e 0x2d433184a901b2 0x5ec0058677123e)) (q (w 0x38462840b58ca2 0x3161f785b908ba 0x12406285d51711 0x2c2d68663094e) (w 0x189c05a865102f6 0x133a02cc01700b2 0x4bc1f7805901c2 0x1944005817b016a))))) (q (q (q (q (w 0x3cc0dd8a5e8017 0x66c0b9804910d2 0x1ab40a38ca50c4e 0x2cb41d6823d0de2) (w 0x221c03c85770dfe 0x297441b87710e86 0x1a0c419881d106a 0x5c00585b311fe)) (q (w 0x1944484802b11ca 0x13d42ed86f48057 0x1246dc82a28093 0x2e6c452865d044e) (w 0x19dc45f88b11ae2 0xac0b085ad002e 0xc3c06c402b8016 0x112c00b88b11736))) (q (q (w 0x5c1d4800b0056 0x5d40a680fc8017 0x10a43e2848902ee 0x1cd44804017981a) (w 0x1382015c3f31182 0x2de460f4049829e 0x8b45c440598cfa 0xac30a865d0b9e)) (q (w 0x19cc1d486f10e5e 0x240c33e882b13fe 0xae32889090016 0x13a447e8d9b1201) (w 0x19f4415899712fa 0x2d632889090016 0x15dc48088c10091 0x1bfc01540c58ac2)))) (q (q (q (w 0x25f405a890d018a 0x2424005867d1056 0x18b45ed402b8ca2 0xf242bc8bf1054e) (w 0x1bfc41e8043078a 0x2c45f86730752 0xdf2021c1f9006e 0x27fc021890d11fa)) (q (w 0x2404460867d1056 0xac44385050b3a 0x2c01b890b1206 0xde2015c6511212) (w 0x5841ea818916ca 0x5ec33c80e103f2 0x10e328800b0056 0x7ec3e5819910d1))) (q (q (w 0xac47f81dd03e6 0x10c44386511212 0x30bc24e8182816b 0x14dc5848b1f02d6) (w 0x27fc47d88a30f96 0x26d44bf81bd1056 0x1944484867d105a 0x1bfc06286f081b3)) (q (w 0x185447e890d0752 0x2c33e882b12fa 0x10c44386511212 0xb0423683b6818b) (w 0x15bc29040e18dfe 0x1ad4303832d01cf 0x38d445c839b0592 0x3640d080e1121a))))))) (q (q (q (q (q (q (w 0x242c47d8905117e 0x25fc0bd8679006e 0x20ac4cb89ff105a 0x23fc33e8833103a) (w 0x242400589030056 0x36605a80430ca2 0x22e429681cf002d 0xd944868b771c6a)) (q (w 0x24141e483c10dfe 0x265c41b874311f6 0x221c4bf81bd1056 0x18fc17083f7016a) (w 0xdc48580d90212 0x207441689b50086 0xac47f867d1066 0x242400580c51206))) (q (q (w 0x345c486400b8ca2 0x242c005839b0752 0x3143288909006e 0x5e30385828017) (w 0x311a015c06f0845 0x1a9a021c07503c6 0x10d434340b58a9e 0x176242805c818b)) (q (w 0x24b449e861d066d 0x10ec19b40d98082 0x3cc49e80d90dae 0x47409687f70082) (w 0x20ac4cb82e10d2e 0x24b43418833103a 0x3e609488ab0262 0x1af406c836514d5)))) (q (q (q (w 0x14dc0fc882d12fe 0x3e43418697125a 0x47409687f701e6 0x267c09488ab0262) (w 0x2e421c80cc81b3 0x31cc05882fd0926 0xe4c2a88541059a 0x39ec5e5835b078a)) (q (w 0x3640ec83890e0a 0x4b43fb8129119a 0x2a06cc1f9023a 0xe2400540f98a32) (w 0x40622387d681fb 0x24442be812504c9 0x237c6bb88bd10a2 0x270a084c1390442))) (q (q (w 0x237c28c8c3501e6 0x76444c8c77116a 0x2e2444e89608253 0x1dc4624416b860e) (w 0xcac1078683106e 0x8b40ec889901e6 0xc1c5b9894d02d6 0x270c09488f7074e)) (q (w 0x31dc45a81d91132 0x4a40cb895c8253 0xc1c6758c388253 0x81c62f416b9286) (w 0x237c094894302d6 0x19bc35586ee8253 0x1b64239841282d7 0x34005417b92ce))))) (q (q (q (q (w 0x60e2ca801a801b 0xfaa0d2c9c1160d 0x57c2ca41a78a96 0x5fc0be855a8353) (w 0x250c2ab893682fb 0x3162bd80c482ff 0x6ee09a81230035 0x7060f9854f0b41)) (q (w 0x27aa104c30f0035 0x58c00d42438606 0xb4472f426582ca 0x24e214ac37104e3) (w 0x37aa14dc89b1726 0x21c4340810500e6 0xa8e49688ed1156 0x24e2155c10b1c6d))) (q (q (w 0xb1e4a282c1800a 0xb3645580051151 0x14e02a80530671 0x15649d8005125d) (w 0x2a168c6030529 0xa7c19142f798ee 0x272a196c36f1cbe 0x4a219bc39d073e)) (q (w 0x4264a1817f0212 0x3992094c4ab1275 0x28fc2604343820e 0xd366e8888c8693) (w 0xd3e18e80f71bc1 0xf5a0b5c57302d5 0x169a1adc627080e 0x7cc0704379892a)))) (q (q (q (w 0xe261d38b7286fb 0x2b120c1c2650305 0x20400d439383ea 0x6140c58cdf02b2) (w 0x5160a289ca872f 0xeee0b687411581 0x34521dcc3b919f5 0x1c3464243d786c2)) (q (w 0x100e3138d2a87d7 0x1d4a209c6b71661 0x87a21dc7670bfe 0x3c634421f894e) (w 0x33415480b0801f 0x5421940b181a2 0x154c56185430553 0x6600c82a88867))) (q (q (w 0x3a154c1f106f1 0x187454a400f802a 0xde61fe85fa802b 0x112e081854908bd) (w 0x339422ec5730031 0x1172239c2a90b42 0x7ec2d385a1092a 0x190422189e288bb)) (q (w 0x12744e544798c76 0x25457d85568903 0xaa62a982a8890b 0x17e21c3c3870015) (w 0xdf445044ab85b6 0x137c3ee89b515fa 0x23b40a783fb0936 0x1a3c28484fd110a)))))) (q (q (q (q (q (w 0x1c1c2c888ef1176 0x12de33384eb11d6 0x12dc47b89cd0075 0x23da01dc4eb0e0e) (w 0x36cc47644b7806e 0x23bc01d88f91636 0x235c005403b8b22 0x136609a868a899f)) (q (w 0x23b2274ca7b0015 0x41c0b944fd800a 0x19cc070450980de 0x3860f988f91176) (w 0xd940a08beb078d 0x2c8c22b800b071e 0x1aac475855f15be 0x13dc29586590d2a))) (q (q (w 0x168c37886ef11ee 0xb7c33880dd0b4a 0xec47a88bb0aee 0x38445088f90dfe) (w 0x29842d4851681bb 0x131c20188ef0bde 0x16942d1854b05b6 0x1427886b111d6)) (q (w 0x50641589ff11ea 0x53c21f80af0771 0x15e41a581df104e 0x23c447385610ae6) (w 0x18540a040af91f2 0x1d0c4be80af0de2 0x1bfc34088371056 0x23b407088a111f2)))) (q (q (q (w 0x2be01d88f501ba 0x16942d3857905b5 0x23ac05788850a0a 0x23d406e88ed000a) (w 0xea447c86ff0076 0xeb41a540af91f2 0x1bfc2c6845100c6 0x23d400288ed015e)) (q (w 0x8f206ec8f90076 0x23d40ef83a91be2 0x38445086ff0076 0x2c8c0a0c8f90aee) (w 0x3742d084ff110a 0x23d400288ed0aee 0x38447c86ff0076 0x18fc17083c881bb))) (q (q (w 0x23e437f86f10c2a 0x207405785850916 0xec47a867d1066 0x10a1dcc8f90752) (w 0xeda22bc8ed029e 0x1bfc16d845d0ce6 0x37447583b911f2 0x3741d48d7a81bb)) (q (w 0x2be47c86ff015e 0x14591814111d9 0x2214070803b11ea 0x23b206ec0af03f2) (w 0xa2c210814703c2 0x20d43a18a5d1976 0x19f45428491106e 0x228447c803b11ea))))) (q (q (q (q (w 0x219c0fc888501c2 0x115a070c0af03f6 0x37447580e109ee 0x7e40fd888510ce) (w 0x2be01d88f5015e 0xec47a8d6d11dd 0x15c1b340dd815e 0x17404f8ab30196)) (q (w 0x17627e88ea80af 0x13c2065c1351b55 0x4dc00540e1800a 0x337c0ad8cd8826f) (w 0x5060fa81850316 0x78621a857b0bcd 0x38ca185c30b0015 0x2214453850502ba))) (q (q (w 0x141409781a686cf 0x13844e78e6a8773 0x30c431f44358186 0xc041a744578c3e) (w 0xd3e34b836106d2 0xd3c3bb856d07e1 0xd8421a841908ae 0x1c8c49280690d2e)) (q (w 0x25f4416897f106e 0x1e5c419881d132e 0x2f3a1a7c6831056 0x1254348429f853e) (w 0x404247842287e3 0x111406d84de8203 0x106c38782c90da2 0x115c30488950832)))) (q (q (q (w 0x1a5c13d861f0476 0x265c4ff897d105a 0x20d452e882b0f2e 0x1ac33e8833103a) (w 0x9ee03c81e900e2 0x7d424585611345 0x24c461388751a8a 0x207441589971126)) (q (w 0x10d603b80791066 0x1c3be82030485 0x123c29c86170b06 0x18241ee870f112a) (w 0x397c526852b086a 0x1a5c369827b152a 0x20ac3cb882d12fe 0x1ac33e8833103a))) (q (q (w 0x1e03c81e900e2 0x1ddc38a80db16d1 0x137420c80170ef6 0x158c26d839906fe) (w 0x1a5c00384270942 0x20ac4cb897d105a 0x1ac33e8833103a 0x1e03c81e900e2)) (q (w 0x22ac2a7811904b1 0xd9446b800b06e2 0x19fc416897f0d7a 0x133a06dc12f0a0a) (w 0x1bfc031411986e2 0x213c531406385be 0xc9c00542038fb2 0x9ee195800a8487)))))))) (q (q (q (q (q (q (q (w 0x2a193c3410015 0xe1400543298652 0x4c6098800a8657 0x50a197c32f0015) (w 0x47400541438622 0x496092800a823b 0x2a096c12d0015 0x8840054307860e)) (q (w 0x8a6114800a8443 0x2a115c3110455 0x2f6400543419476 0x109e5a1800a870b) (w 0x2a21acad30015 0x2ea400544c78ea6 0x13865d7800a89bf 0x2a278c31117e1))) (q (q (w 0x30d400544fd98be 0x1466677800a8a2b 0x2a28ecbe50015 0x340c00541218242) (w 0x14963d9800a8a43 0x386a2a0cc3b0015 0x271c00545478622 0xc16182800a8aa3)) (q (w 0x2a13ec27d0015 0xc443e5455b92f2 0x15ce409800a8abf 0x2a2bdc8f30015) (w 0xc4444f457d8d66 0x16361888db08b07 0x3ea1b1c3630015 0xc445bf40fb8622)))) (q (q (q (w 0x17e02f800a8b27 0x144a103c2070015 0xc4409d45138622 0xc46675800a8277) (w 0x2a241c4830015 0x76400545958b6a 0x36606c800a83b3 0x2a084c1090015)) (q (w 0x10ec005417d82fa 0x2e521800a8877 0x8425f864d14fd 0xe8c0c040238046) (w 0x24d42c8892e8303 0x78627f81e08b3b 0xb1a2d2c0870ca9 0xa8a2d9c2cd16fa))) (q (q (w 0xe3a151c87103ca 0x223c29b810506ca 0x7cc166892d03f2 0xa8a1c7c03702fe) (w 0x7e444781fb0ae6 0x7cc166892d0362 0xa8e1c7803702fe 0x15ca1c7cce30ae5)) (q (w 0xe3c29b82cd070e 0x24b4466857b058e 0xe3e151803702fe 0xcde2b78567066d) (w 0x15ee1b283870b65 0x2074415899707a5 0x2f4410043d39066 0x44c58083228403))))) (q (q (q (q (w 0x16d641b8723105a 0x24f41a3839f0ef5 0x16de466883d058e 0x16d42db83690821) (w 0x1a0434b882b132e 0x55c41e8717058e 0xb34466893d111e 0xc01b817f0362)) (q (w 0x259a001c92d0002 0x84c12b4157839a 0x9dc1e388ed05c2 0xb3415186ff0752) (w 0x1dc401b817f0362 0x26d401185b506ca 0x20dc3918113105a 0x72c0ab4411925a))) (q (q (w 0x8c5578411058e 0x1d0c39189b5132e 0x5fc41b882d1056 0xc4968113006e) (w 0x1f6c57640038d02 0x8e33981470dda 0x12c4b8852b0b1d 0x18fc2458ae90a16)) (q (w 0x5a449e80230c2a 0xea437f892d0216 0x12e246863e8047 0x12c235846f18b1) (w 0xa8c33d82e10046 0x20b44da88370ee2 0x20cc40e883514ba 0xb3413b88ed0d02)))) (q (q (q (w 0xdc0bf892d0362 0x3044122893a8047 0xbfc325882908ce 0xd9429a831d0572) (w 0x233449e8023078e 0xc0a382a31226 0x27fc41b87230216 0xea437f86811056)) (q (w 0x5fc49681b1059a 0x53455a4003806e 0x10cc35e8a4d08ca 0x2e2a011c6970a56) (w 0x16842b0804b8396 0x19ec636850b0046 0x5a40d882cd1226 0x9c476892d0216))) (q (q (w 0x6c416682a3119a 0x26d4496803702fe 0xb1c340882d12fe 0xafc1e040038006) (w 0x8e2d688a50716 0x31b414e81cd0095 0x20dc496810b0e86 0x9e01b817f0cfa)) (q (w 0x23b412784e51275 0x265c41b8743004e 0xdc0bf810b1056 0x9e369892d0cfa) (w 0xdbc1088275012d 0x78c00187270c0e 0x23b4636829d0dfa 0xb1c37f82770822)))))) (q (q (q (q (q (w 0x6c408582cd004e 0x20dc39187431226 0xdc0bf897f037a 0x24b433e882d136a) (w 0xea426383b68007 0x20f444740278ce6 0x9c0d88003059a 0x5fc49688cd0dfe)) (q (w 0x66a013c2a3006e 0x297441b87710cf6 0x12e419881d106a 0x38ac21040978cfa) (w 0x16b42df415784aa 0xafc1ef85e2857f 0x16b40ab806b145a 0x185430b86311276))) (q (q (w 0x83c3018913127a 0x28b42f142bf8426 0x305a17fc06b0836 0xc341d184390f3e) (w 0x8b419d8339061e 0xe6c24582ff04aa 0x84c15f8d170c7e 0x1dc448988cd127a)) (q (w 0x207441a8a5d106e 0x26d44bf81bd1066 0xafe33e83d3105a 0x115c31f86170dc9) (w 0x95c022807105fe 0x11634b8e6704a2 0xafc72882c507ad 0x1c8c3b883d3008a)))) (q (q (q (w 0x20744158997106e 0x21c434b83611066 0x26d44bf81bd012e 0x24f4489867d105a) (w 0x394470e83d684a3 0xafe34b882d12fe 0xe6c1e080e719c5 0xafc3198c911a2e)) (q (w 0x244c49e82e11862 0x6f4073c82b132e 0x25fc34b8361136a 0x2f3a162c67d105a) (w 0x83c49d85ef1436 0x94402286530cee 0xb3444782c507a6 0x19ec0d8800306c2))) (q (q (w 0x1dc41518913127a 0x20ac4cb88370e46 0x25fc0de8833103a 0x24b433e882d136a) (w 0x93401382c70d2e 0x223a022c03702fe 0xe1c2ad8243072a 0x36472c888e84a3)) (q (w 0xd941218329041e 0x5fc49682510b66 0x36618382c7006e 0x364170857b0781) (w 0x9340138045040e 0xdc0bf892d119a 0x19f441b87710546 0x9c1c788ec804f))))) (q (q (q (q (w 0x1a5c1b080e6808b 0x60206cc82d12fe 0x21c18d83c1036e 0x124443885a505f6) (w 0x22e431f839b0916 0x93c49d80d90c2e 0xb344478277058e 0x23b402281b10006)) (q (w 0x265c40e81bd004e 0x20ac41989b512fe 0x5fc496867d105a 0xc8a001c2a3006e) (w 0x41446740278422 0x21e03a8354808b 0x157206cc1071029 0x39e2bc83a90dfe))) (q (q (w 0x61419c83bf05ad 0x18bc29580da8303 0x6041d1812f19a2 0x250c34b88cd0006) (w 0x250206dc945006e 0x6060fc80db17ba 0x14ac45583d90bd5 0x119448987a30382)) (q (w 0x6de4a280030a0a 0x153c35e83711155 0x16b455242438a56 0x1dc1768255045a) (w 0x90c2cf849310e2 0x19dc0db83b3099e 0x25fc2b085671276 0x2e2c30b861f0ee2)))) (q (q (q (w 0x1a0c68b8837105a 0xe6c001850511da 0x250c4a28697074e 0xea46e88941006e) (w 0x14140fc8181049e 0x185c49d86d30006 0x22ac095821e80ef 0x2a5421f829518e6)) (q (w 0x12c4489893d07ba 0x19fc416897f0a0a 0x384a0c0c61f0c3a 0x1af418e86050346) (w 0xda41808c950ef2 0x24f436a80770302 0x20dc39184b11226 0x185c49d800d0c3a))) (q (q (w 0x1a5c33f882d12fe 0x1de01b89430006 0xe6c06d839d0301 0x14140fc807712ce) (w 0x19fc41589970da6 0x3400180371286 0x34e203bc6171276 0x34341dc84cb0746)) (q (w 0x259c1cd80db0032 0x90c03b850d0ace 0xc28281f9001a 0x20b44bf86970da6) (w 0x250c33f882b132e 0x185c49d8677006e 0xd1c6188e5280ef 0x9c470e863b10d6))))))) (q (q (q (q (q (q (w 0x20cc40e882d12fe 0x20ac4cb8c911a2e 0x36e34b867f112a 0x32440c0c89509dd) (w 0x25fc4cb80771a2e 0x1a5c33f882d1056 0xdc4a18913127a 0xeda03bc0030962)) (q (w 0xee422e83a310da 0xeb415380190a96 0x1bfc07383c50792 0x68e28286730752) (w 0xc0d180771289 0x250203bc8cd03f2 0x24ea03bc0771ba2 0x22ca0d1c59d012a))) (q (q (w 0x14ac29b85a103e6 0x13dc25285f8836f 0x181c72788ca843f 0x9460978ab88487) (w 0x32204ac0950aad 0x1ac351427792a2 0x7fc38a8c33031e 0xc6418a864f03fa)) (q (w 0x63e4bf86bd06d2 0x1bcc0a3839b0045 0x63c3ee885512d2 0xe6424d84bb07be) (w 0x44c04a86970ada 0x3084304402381fe 0x206442a81550f4a 0x45a0c7c56d0fba)))) (q (q (q (w 0xa8e6ec84db07ea 0x1d7c648861d022d 0x1f843f187bb10b6 0x8c29984b90546) (w 0x25424d811301fe 0xdfc5b840238ada 0x3fe2b68c911842 0x215c3ef8a1712d1)) (q (w 0x63c4bf836101fe 0x12fc299852d07ca 0x15b424d80231326 0xed2011c0950d2e) (w 0xd840e88b830a36 0x25a43798c2106fe 0x25f44cb8797109a 0x8c3e889f11372))) (q (q (w 0x1a5c4a5824f11ea 0x20f44af856d0732 0x24844a8809509aa 0x8e0fc816911b6) (w 0xdc424d811109e5 0x263c1844111812a 0xf14153853d028e 0x4441d4813f0792)) (q (w 0x236c4b1894b0cee 0x2c0c3e8897d03f2 0x126c5f789f1109a 0x8c45983710a6e) (w 0x64c3974111812a 0x15842b6895f0752 0x27c44268b030222 0x22cc29b8bef06e2))))) (q (q (q (q (w 0x236c04a849b0046 0x36cc4af402383f2 0x252c41f88b10223 0x8c183800d0aa2) (w 0x23d44fd829c8047 0x6dc37f895e8227 0x264c08985610ada 0x23d414e873d136a)) (q (w 0x324085814f012a 0x8c285889712a2 0x1452064c4b109aa 0x5cc079825d070e) (w 0x252c60f87e50e86 0x9dc47a8079001a 0x8c44b814f0192 0x3222011c49b000a))) (q (q (w 0x20ec04584950146 0x6246a080bd06ba 0x236c0fc84ff0432 0x390c1428281095a) (w 0x58433c8923061e 0x3240fc825a8193 0x58427f8b648193 0x91a064c1f90192)) (q (w 0x2502089c9e9136a 0x832011c0230192 0x3262bb82df08a2 0x45e21584930161) (w 0x84c32583cd1051 0x63e191831d0422 0x64e1b881e514a5 0x3a0dbc3a50dd9)))) (q (q (q (w 0x22ca007c4a9094e 0x81c19c420d83be 0x93e13284fc848f 0x225a12dc1250035) (w 0x344774277829e 0x229c16d84cc850b 0x265c0d288ef08b2 0xfcc33f882b13fe)) (q (w 0x15dc2ba8ced11f2 0x29dc33c81610ac2 0x2282151c4f7094a 0x1fa40a381351a3e) (w 0x1f3c5938ced0a32 0x23c3bd42c58cf2 0xdc47b8697065a 0x5340a4806f0e2a))) (q (q (w 0x22840ef8d1f1bda 0x23bc20685410196 0x308416283f3034a 0x13dc47388bb11e2) (w 0x25fc41b87230e86 0x20ac4cb89ff105a 0x3cc15188850d0a 0x354c33a80dc834b)) (q (w 0x228438280cb11ee 0x5c40ee81df0b42 0x6942b084e70812 0x20dc3a184f7094a) (w 0x3cc15188850d0a 0xb6c26682db015e 0x38d2065c4f7094a 0x37434b86170302)))))) (q (q (q (q (q (w 0x25fc47388f1015e 0x23bc4158997105a 0x1a142588be911ee 0x129427b80cb0a8a) (w 0x2bc21e80dc8303 0x20ac4cb88370e86 0x221407988ef0d0a 0x129427b85450546)) (q (w 0x5c206ec1810196 0x219c25781dd0812 0x35742a683df1a0e 0x60407980dd11ee) (w 0x1d0c52e80cb0aea 0x22143428837106a 0xd3a065c4f70546 0x5cc05781370a12))) (q (q (w 0x23c44e1814f1142 0x38433f88370e86 0x32c47680dd81e6 0x1ec05c80b08303) (w 0xb5c0fb812b025e 0x10ac45d8181110a 0x7dc0c580b18926 0x20448e8184834b)) (q (w 0x6960fb80b1034a 0x15e447c80e91c61 0x23b4249854f016a 0xd413d40e98196) (w 0xc1c24980cd022e 0x2ec07c8514819b 0x1940fd88bb019a 0x20dc3a183750516)))) (q (q (q (w 0x69444280e91142 0x19fc415897d0162 0x32ea058c0cb11da 0x1d0c05dc867029e) (w 0x32c476867f106e 0xd9408c40cd9142 0x14c430380fe81d3 0x3a45bb82710a72)) (q (w 0x33444280af03f2 0x265c47388f11142 0x23b4070867f1056 0x3342066c0b10196) (w 0x9641ef8bad00ca 0x2b740b941178256 0x2214542814f1a0e 0x297441b8743022e))) (q (q (w 0x32c476867f106a 0x3342a780b110ce 0x113c00784cc8163 0x6041b3400f89a6) (w 0x336058849703f6 0x113c05882db0995 0x3a41394119819a 0x7e408b81311142)) (q (w 0x20d452e88370e46 0x32c47680e10cfe 0x219c229844f01e6 0x46432f80cd092a) (w 0x22140a786de81d3 0x3cc066849501d2 0x23b433f88370e86 0x2c416d800f0196))))) (q (q (q (q (w 0xb6c0cf84d2801f 0x158471740cd8162 0x7cc095859f110a 0x13740fd8d9881d3) (w 0x144a05dc14f0176 0x2ec442813105a2 0x126432f80e91142 0xb6c21783e90956)) (q (w 0x25f441b87430162 0x23b4070867f1056 0x334057800f0196 0xa5430280fe801f) (w 0x239c478813106c2 0x20ac4cb882d12fe 0x38405786970cfe 0x143406680cb11da))) (q (q (w 0x3e058800f0032 0x3c058c0dd1109 0x3e06680cb11da 0x3c450812b0161) (w 0x3e06588ed019a 0x2c61b981df0fa9 0xbdc1b785090a0d 0x1241fe80b11142)) (q (w 0x15b41cf839d0946 0x23c4379814f1c62 0x1d0c282888511ce 0x20ac4cb897d106e) (w 0x23b4070800f0d02 0xf72058c0af0196 0xe7c1ce804907ea 0x113437988270ada)))) (q (q (q (w 0x1a5c0588e5f0d7a 0x25fc4be8997015e 0x1a04442882d1056 0x23b4070800f0a0a) (w 0x12c447388f10196 0x3c01d88f4801f 0xec33e88f4801f 0x38d4058c85713ee)) (q (w 0x32e0278de48177 0x2ee05780bb096d 0x3364e58b8310ed 0x33206ec6d3015d) (w 0x203400a40cd92ee 0xafc06685c50d6e 0x6f4196861f0c3a 0x26d441b87231922))) (q (q (w 0x20ac4cb882d12fe 0x3425b810b0cfa 0x23ac44288e711e2 0x23bc2c888f5001e) (w 0x38634b84b6819b 0x2ec06e80cd11f1 0x2d940728182819b 0x35c40b08185067a)) (q (w 0x7e45c5839b0cea 0x17406684ff015e 0x23bc2c888f5001e 0xe3454140dd8176) (w 0x58405788a5153e 0x20ac4cb80dd11ee 0x22ec066867d00ba 0x23bc2c888f5001e))))))))) (q (q (q (q (q (q (q (q (w 0x123431c405d8176 0x33627f86008177 0x1c8c0858c710555 0x16d410a40dd906e) (w 0x2a543ae83691cce 0x15bc04783d70f12 0x6f434b83610ace 0x239c478803711ee)) (q (w 0x25fc4da88370e46 0x1a144158997105a 0x164447a800f11d6 0x396057805d001a) (w 0x1244433870516ad 0xa6431f80e98916 0x19f4419881d0c2e 0x7c24f832481ff))) (q (q (w 0x130425d8423083a 0x67444083e1091e 0x23dc07f87770efa 0x158447388f1152a) (w 0x20d452e882d136a 0x7e00788eb0cfa 0x36c31c80e911ed 0x158447388f1003e)) (q (w 0x19f4419881d0c2e 0x23bc47a805d0ace 0xec02e856f01ca 0x185c0588c6a803f) (w 0x49a02ec39d11de 0x27fc30b84571a9a 0x20cc40e882b132e 0x265c07086d88163)))) (q (q (q (w 0xec47a867d1056 0x7c1cf88ef0c2e 0x10a200fc0e500ba 0x2ba02ec5670ade) (w 0x301c0bb401f803e 0xa1412f821681c3 0x192424e83e102f6 0x27fc4cb8b090982)) (q (w 0x20ac1b9836b136a 0x1a5c3408b75105a 0x14ac47388f1015e 0x23d445081b1003e) (w 0x39600788eb0076 0x62c66f82290115 0xd9419781f90282 0x13fc07988a10362))) (q (q (w 0x1447680e51646 0x3c475803b11ea 0x3945bb80ae81cb 0xec47a801f0a56) (w 0x1042c740e5896e 0x23ac47880f30242 0x58c27a40e9801e 0x145207fc679095a)) (q (w 0x26d400f852b01d2 0xec47a8681105a 0x12741f08cfc81d3 0x12f42608029042a) (w 0x20b44da810b0556 0x239c47880e9022f 0x1a5c5ba82a106ca 0x1a0400f852b0bd6))))) (q (q (q (q (w 0x23d400788eb015e 0x33a466040af8076 0x2bc44284ff1aaa 0x23d400288ed0aea) (w 0xd2c232803b03e6 0x15542a9854311ee 0x7c00788eb01ca 0x19fc525882c801f)) (q (w 0x20ec2c88194803f 0x2be2b8883a8077 0x396708855f1119 0x11a4310856908e1) (w 0x992074c99712fa 0x2e3c39a87cd07de 0x223c25284f70a8a 0x220c5c585610ada))) (q (q (w 0x164444b86771136 0x13ac6b688968233 0xdc44c81191122 0x4661d4889b0736) (w 0x11c41284b30d79 0x7f43d5830106d2 0x1e243e289cb0c62 0x22e411d86d907ae)) (q (w 0x25fc4cb8a5d037a 0x20d42b78567136a 0x19f45c5882d1056 0xa4c44981e9000a) (w 0x81c44c888d0d2e 0xea444d80370232 0x11e1cd88830e8a 0x2c6c4488db3111d)))) (q (q (q (w 0x226c02388970b22 0x38f400740478752 0x4861328b8e8233 0x82a093c573001d) (w 0x28bc6e641418d32 0xc041818213031e 0x60618e83230c96 0x60e2ef8af90bc1)) (q (w 0x1b620c5c221001d 0x81c127418f902e 0x6761b688d0832b 0x2d740b0820709f9) (w 0x1d1427e419f80ee 0x7de3968820834b 0x9f20fec3631191 0x67a105c6ff0afa))) (q (q (w 0x82c4af894b1b66 0xc1c28a80f90712 0x4566e881f9022a 0x57400d817d19a1) (w 0x265c69a417d82b2 0x4540cf86831056 0x145407e81d90d2e 0x14140be818481fb)) (q (w 0x3f449c417d83f2 0xe24105817d125e 0x45400281fd01f2 0x67c28a830703f2) (w 0x76411b893881fb 0x170c09880370416 0x140fc816906da 0x6a08ac0fd033e)))))) (q (q (q (q (q (w 0x3f4096811d00be 0x5f46e8895e82fb 0xe640cf4115822a 0x67c08a856d022a) (w 0x1fe03f800e822b 0x252c0bec3070449 0x4b40cf80051246 0x47608a80fd023a)) (q (w 0x149408a817d125d 0x374407e8131023a 0xee078803a81fb 0x3642078c5ed001d) (w 0x5a40ce809302be 0x61c14681a9030e 0x456136800e8127 0x18a08ec34718d5))) (q (q (w 0x4141c1406389fe 0x5f6037834e825b 0x160a0c3c0fd1839 0x4a40d1419d82d2) (w 0x68e0f98482833f 0x322062c6710189 0x2f8404a40c989fe 0x7f60f7846c83b3)) (q (w 0x14f210bc30708b5 0x19c40f042219902 0x8962fa862483c3 0x11ca114c673036d) (w 0x187c00a424f83e2 0x90e2f98242802b 0x3a20c1c66f0305 0xbd400740e98802)))) (q (q (q (w 0x86e10d800e84b3 0x3a12fc2f1001d 0x17a4007426d85f6 0x98e131800e84e7) (w 0x3a042c085001d 0x1f400740838106 0x8e611c800e80fb 0x3a120c241001d)) (q (w 0x88c007421d843a 0x8fe11f800e8447 0x3a134c269001d 0x9bc007426784ce) (w 0x3e135800e84df 0x8aa125c24d0495 0x93417e422b849a 0x9f612685ee84d7))) (q (q (w 0x232045c24d0115 0x17cc0bd408d849a 0x936103832682f7 0x16f42dc82b10455) (w 0xa3612085e0850b 0x19a2149c1490911 0x19dc14642958e8a 0x15dc2058734851b)) (q (w 0x8418f42998ce2 0x3aa010c10702e6 0x374444840eb810a 0xfec02442a18b22) (w 0x15d405742a39282 0xaae1208b88815f 0x10da158c4a50a51 0xa343a2840f00c2))))) (q (q (q (q (w 0x257c30a81b6857f 0x6de46d839114c2 0x22cc1b281b30795 0x1c8c07981b90646) (w 0x1b244ae81b71016 0x196432988971282 0x1bfc08841b38b52 0x2e1c58242c59296)) (q (w 0x9b452e82cd90f2 0xb140db81b31012 0x19642d48dc9043a 0x10ac04885c10ca6) (w 0xfec2828897085e 0xfa415889411296 0xb4628184610a96 0x6dc43c8b8706ad))) (q (q (w 0x194c1fd825904da 0x64a16bc5a90cb2 0x28c4598879170e 0x257416b81b30152) (w 0x19646e486c901e6 0xac44a08505112e 0x140c230854b07d2 0x12440f18ab68327)) (q (w 0x15fa0d9c879170e 0x7ec2d183c9074a 0x98c10e814f0366 0x10bc21581930b7e) (w 0xfec282889711b6 0xfa415889411296 0x140c23084550a96 0x36cc4a5419385a2)))) (q (q (q (w 0xac4131c9410367 0x1bfc4af854b07d2 0x2a020c9c5030326 0x2e1c0f28491029e) (w 0x2a405188b310f2 0xa8a054c0f3112e 0xb340fd85a30ac2 0x6dc4048a5d0fc6)) (q (w 0x16a46e480a9058a 0x83c2df8bfd0ca6 0x225c23084550326 0x25044a583fb0a0a) (w 0x140c2a583e90562 0x13c416c83c08153 0x12a42688123017a 0x20c03e860d0036))) (q (q (w 0x125406980cf08c6 0xfa421581fb04da 0xe944c240bd8a96 0x2bdc4af85610c2a) (w 0x236c0a78acf0092 0x252c0c9c97d07f6 0x32341c8895e836f 0x165c2c286530b52)) (q (w 0x87423185bf17fa 0x1ed44ff81b70c22 0x252c1fd842b059a 0x2dc03e80ec836f) (w 0x49412f80ab0036 0x2c18880f9070e 0x16fc33084df09c2 0x152c23180a90316))))))) (q (q (q (q (q (q (w 0x2a628188db07d2 0x2a43858455036d 0x25042828897085e 0x140c2a583e90562) (w 0xb340c987b48153 0x2de4a583fb0157 0x6c254812509a1 0x2f4069808300fa)) (q (w 0x184405b81fb04da 0x2a4229860d0b56 0x152c1f482b11282 0x2a62818505112e) (w 0x252c46d820b0221 0xb3a05bc1fb0a06 0x1cec0b9408d811a 0x3724079814f0326))) (q (q (w 0x1e41588941050a 0xb426240bd912e 0x2f400482cf005e 0x252c28281fb016e) (w 0x2ac28182b11282 0x114c2d5861104fa 0x2a401b83fb0856 0x25044a58505112e)) (q (w 0x140c2a583e90562 0x1dc4107828e8157 0xb3413e87bf0b82 0x225c05483fb10f2) (w 0xac44a0894b0a0a 0x2ac281854b07d2 0x140c13e85c0817b 0x3b411580b681db)))) (q (q (q (w 0x125437d84630146 0x250405480ab017a 0x140c2a583e90562 0x2ae30c80ba8153) (w 0x210c05bc97d104d 0x1ebc2468d7e8177 0x1a424487190f8a 0x4dc0e140bd80de)) (q (w 0x34c02880ce81db 0x44600680a880a3 0x1844397850f0de1 0x83c54b85bf0ac2) (w 0xfa40dc810306e2 0xa420dbc3a90b5a 0x1ab4314853506a2 0xea42d6872f0de2))) (q (q (w 0x128406c8d6e850b 0x166426e898f07ea 0x22cc0f982850ac2 0x1cec4f4897d036e) (w 0x254421f81750e7a 0x257403c892111b6 0x2a44a08897033a 0xfa415885050222)) (q (w 0x53c28186ff0a96 0xac42828941112e 0x6de281854b07d2 0xac44a0850504ed) (w 0x9de281854b07d2 0x111467d84d70bf5 0x25f44f4807901b2 0x31f2142c7c50f4e))))) (q (q (q (q (w 0x1dec11d82bd0586 0x1cdc3c482850602 0x25f44cb87bb06c2 0x1cf439d873f12fe) (w 0x1a5c4d7827702ea 0x12c421f81b712be 0x1e42e1892112a2 0x141444b819d12ba)) (q (w 0x152c1f482b11282 0x44608885030152 0x9cc0488611057d 0x236c21581110123) (w 0x140c2a583e90562 0x44605485ad085e 0x10bc46d842b0121 0xdec0df40918b5a))) (q (q (w 0x6c0288c0906be 0x130c0ef88b30246 0x7742818505112e 0x262410640bf817e) (w 0x7746ca8abd0247 0x2fc1d0419d8cee 0x44421785ad033a 0x152c1f48505112e)) (q (w 0x2fe05486770a06 0x11842df82af0455 0x2a404885ad017e 0x152c1f482b10a06) (w 0x22cc09a83b08123 0x4440ee809103be 0x2462818505112e 0x10bc048870b0741)))) (q (q (q (w 0x140c28288970222 0xabc01a822a8123 0x83201ac5bf08c6 0x48a05fc897026e) (w 0x16ac05f84d10952 0x4440ee842f0c1a 0x140c0488505112e 0xe8205fc54b07d2)) (q (w 0x141444b81110142 0x152c05f84630a06 0x225c088820d07d2 0x3b205fc5030a0a) (w 0x21e40f288b3070e 0x24405f870b08aa 0x10bc44b811103ba 0x24628185050a96))) (q (q (w 0x17242e382c30195 0x265c4ff86171172 0x2fe2f9836906de 0x358a076c11f0309) (w 0x57400d4111810a 0x3b2091cacd0312 0x14c00d40ed82b2 0x740aa41358246)) (q (w 0x30841cd8777026a 0x1414076856d0de6 0x12343e2419d83f2 0x8e404f8294836f) (w 0x6fe136826701a6 0x1822106c09f0e89 0x3514610815519f2 0x1cdc4cb856d1c62)))))) (q (q (q (q (q (w 0xda45bb422b92fa 0xd840808e131396 0x142411542778d2e 0x20cc40e88370e86) (w 0x9da142c67f1056 0x15b43cb8c21000e 0x25fc14288991126 0x20d452e8997105a)) (q (w 0x19fc415897d0e6e 0x2262142c8c30572 0x15b430b8e351b36 0x53c4528890851f) (w 0x4c1478285028e 0x20ac4cb897d0502 0x5f413b42858cfe 0x53c4138797050a))) (q (q (w 0x22444a68947122e 0x25f4416897f0572 0x19f441a8a5d1056 0x25f44cb828e82fb) (w 0x5f213bc67d1056 0x5f613b88911556 0x1e0008007194d 0xe9c2b68c790671)) (q (w 0x1a04415817d048a 0x198413981e682fb 0x9de33b8d9d048b 0x342c0a38245067d) (w 0xe644a642458cee 0x552142cb631286 0x1d0c0a7898f0042 0x1ddc4be88370e46)))) (q (q (q (w 0x25fc34b836106fe 0x30843698d45105a 0x1a0441589970ada 0x9040be8276851f) (w 0xa3c4488155000e 0xd841cd87770ec6 0x1a5c3798e3506fe 0x25fc3b880050d62)) (q (w 0x351441b897d105a 0x265c2b68c210da6 0x2232003c6811056 0x67a13bc8990272) (w 0x3ee26a80fb0272 0x8ac0be82410489 0x185c01080fb050a 0x9dc0a78d9b131e))) (q (q (w 0x20742b683d1000e 0x1d0c391897d132e 0x1441b882b1066 0x1e26a86d30d02) (w 0xcfc1cd866116bd 0x9044dd81470672 0x2f244cb897d0cee 0x48c03f801a8043)) (q (w 0x862b6802082fb 0x5540008071194d 0x187c5df40718ec6 0x360439b8147114a) (w 0x30846a280710c12 0x8400986d30ada 0x20dc3b8816903d2 0x20ac3cb899712fa))))) (q (q (q (q (w 0x1c33e8833103a 0x24bc4a3819c8043 0x20ac4cb897d000a 0x20b44bf8361073e) (w 0x15b45c586970cfe 0x8426a8129129a 0xc72003cdb3000e 0xda41808e67004a)) (q (w 0x6a010c7570e66 0x33045b283d50236 0x2a52012c16103d6 0x356c66b41298ade) (w 0x58433c83391ae2 0x67610d826682ab 0x67e29f854b1b59 0x38d444a80a509dd))) (q (q (w 0x20b44bf86171ada 0x1a5c33f882b132e 0x8fc0b283388457 0xa160cf8d1a848b) (w 0x347a147c1ab03cd 0x74c36d4295828e 0xc740d7864703a2 0x74e1d483c883a3)) (q (w 0xabe0ae823f1735 0x2ab2158ccd519d9 0xb0e13985ad0446 0x24a162cd1b0b25) (w 0x2625280091b1e 0xac2049ce2d0245 0x9040754123894a 0xcf4169824a81d7)))) (q (q (q (w 0xac618781630c16 0xce419f82e304dd 0x3c6078868c84df 0xd02168c649079d) (w 0x2140ce42d38316 0xc3c018801b04b2 0xabc12086610cc6 0xda4344419d8556)) (q (w 0x399c2ac842885af 0x18e216cca950c0a 0x1d7a112c017044a 0xb643e280010b36) (w 0x1be458a42d98c0a 0xa04144865d0cc2 0x67415582af0482 0x29a0cec3a90cde))) (q (q (w 0x1ebc01e40a782b2 0x90413985ae807b 0x456137811482b3 0x2682137c5490645) (w 0x85a036c06d0426 0x85e19580f90472 0xd6a144c3a90489 0x32400c42af89ee)) (q (w 0x7ec21d42db818a 0x89c1f68bfc85bf 0x99431480310c22 0x1bc432c865b0032) (w 0x1cbc044823d0806 0x18c16d42278752 0x4d41dc801885b7 0x14140fc80a701ce)))))))) (q (q (q (q (q (w 0x62053c0890752 0x4320b5c40302d6 0x59c1e4813b0b12 0xa443778b2d04b2) (w 0xce432e830f061a 0x904155813f06fa 0x5ac053866f0026 0x78400c410d8752)) (q (w 0x2cf2031c0c900c6 0x1d6448887300ea 0x5f2064c1470369 0x14140fc80ed0222) (w 0x4ee10b81268223 0x6209fc3111871 0x6a073c08901ce 0x99a03fc07f010a))) (q (q (w 0x1652042c23f00fa 0x1dd20b3c23f02ca 0x336c3bf417d8a22 0x192c1b082150eaa) (w 0x50418e83230c8e 0x27fc41b87230b6a 0x26d40de87211056 0x2c7a0dac82d12fe)) (q (w 0x78666d80ab0d6e 0x62148ca4f0b91 0x14406880a10172 0x125424980188173) (w 0x4ea05cc0b901a3 0x2262171c0130ce2 0x51c02242f1806e 0xea41be823d116a)))) (q (q (q (w 0x4c2bb8671006e 0xbd637f82db05e2 0x2ca17dc37d10fd 0x31541b281dd0eca) (w 0xdf411e8147036a 0x1bfc338867d0752 0x135405280130aee 0xdf445640b38216)) (q (w 0xbd400f82fb0166 0x1bfc16d80130ce2 0x2e0c08b401f85c6 0x8f414a88a88167) (w 0x232433883a906fa 0x20dc3a185770dfe 0x7c031888d0cfa 0x7ac510401f85c6))) (q (q (w 0x88452d80c8822f 0xea41e4825904be 0x4c0fc80c98ce6 0x6d600183fb0dfe) (w 0xdf406481dd10a5 0x1bfc00981b50ce6 0x20ac001800507f6 0x32600f80550cfa)) (q (w 0x232409dc6730275 0x7c0648003000a 0x14b435b8478803f 0x2b240a286408193) (w 0x181436041459ca2 0x6d668e81410f8a 0xa0f5c26d1449 0x4c09d4295800a))))) (q (q (q (q (w 0xc7469d8c548277 0x584075811485b7 0x9cc2d682b30482 0x96410d8268822b) (w 0x9cc4c086290062 0x182c5aa86610036 0xea412082ab0512 0xa32018c01f0026)) (q (w 0x60a10dc2ab0cc2 0xea419c821b00c2 0x9cc15586610482 0xc6018801f00c3) (w 0xea41208e570339 0xb845a741838026 0x217a10dc63b0c72 0x1d0c46e8b93012e))) (q (q (w 0x231a12cc683106e 0x964155c1fb0f3e 0x1bc40a382651b7a 0x2cb41d486ad047a) (w 0x1bfc06285770026 0x33212cc03100c6 0xa52171c5770ba2 0x92400d425984b2)) (q (w 0x1ac1fc84208493 0x1bfc113406b891a 0xa542bb82590026 0x6212cc0fd044f) (w 0x4c10542f58a8a 0x82e113800d044e 0x19046a680290485 0x30bc12a82571856)))) (q (q (w 0x2f5c42f88310a6e 0x61e46e818710fe 0x5dc0a381050391 0x7ec46e818702ea) (w 0x25fc52e881d03e6 0x20d441987430ee2 0x1b4c3428837105a 0x77412c8031044e)) (q (w 0xaac43741878416 0x59413282dd007e 0x8f437886ad028e 0x1bfc59680890752) (w 0x20dc3a182e3111a 0xc40c380130d0a 0x1c98aee 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,117661972242518),(2,8120885333),(3,69827109249077),(4,972895731307454599),(5,11946795060),(6,1892404),(7,8560081975006121230376),(9,163),(10,38388006958742391747002426),(11,1657393387718156329),(12,14631420108),(13,9798992004),(15,1148544363044741160),(16,973113962778582651645198696488),(17,136349710483541),(18,118761685491865),(19,11363464594522804396052),(21,1477224662806241285),(24,140201960611880),(26,584376010969011970168548925481),(27,253),(28,139649050722388),(29,65894427121819315724025958),(30,1837514832891912196),(31,1261030437330010129),(33,66522131382289),(34,544982286102372374),(35,12819038232),(36,1540282755446259737),(37,207266062344209),(40,7674638256168252833927),(41,12751806599),(42,1035945576267456614),(43,69520577224711166858862737),(44,544992185599803414),(45,13825794191),(46,15053115179580162408514),(47,17113866292),(48,140203236442152),(49,140203169341593),(51,968382232652865668),(53,180325208891399),(54,18135842865286574613102597),(56,983027765271100899545273770025),(58,10331212592764192342038),(59,14362550358),(62,79723788034088),(63,84122438541352),(65,79723788017704),(66,792723704102576168),(67,1261037034668236817),(68,2089179),(69,648593671881523241),(70,4219251277218374272736782174945321),(71,210015244730415),(72,119311307481208),(73,972894628239057032),(74,8322211925),(75,8120508433),(82,876630),(83,17114505369),(84,1035947225602695288),(85,202317388111951),(86,1108005919353659527),(87,1117015317564457080),(88,1697926885419909167),(89,4203860628720478073516255834263403980982124569),(90,8191327263358501232785),(91,227055258755097),(92,65892951143573497557614727),(93,209463072710681),(94,54500497985454135183921772037971001353),(95,8376949640861072088769911333494824),(97,572025880273592390),(98,1153061707776221399),(100,61147023362350345366716258581865693228),(101,32039153918680209994088487),(102,122060220809369),(104,14631444625),(108,11363433067675876794373),(109,38388007003778938984808514),(110,113945870675636319288590361),(111,32039855016569794759639046),(112,1661845856363642888),(114,954848893110493205),(115,140202229727392),(116,15237582630763155349583),(117,8523364120095532040232),(118,972894628239057043),(119,544974042382540825),(120,140754200477736),(122,1002816059063645395572853194758),(124,103915527094324),(125,9334737114967692730421),(126,1253428),(127,122060220711059),(128,14021002745424701399048),(132,1135024762164027444),(134,9445881510652157534248),(135,1071983718196265132),(136,14295441448),(137,15384998935372755279892),(138,1108012516355809320),(139,972863841443577989),(140,15973802024),(142,1720444884026368059),(144,1108007568553975940),(145,74357424381469331945603206),(146,117107988783156),(147,12616892456),(148,314474552932167646501822480430),(150,4612231000715570683929),(152,117108257234996),(153,196819762864198),(154,7969849211742925766788),(155,117108525670452),(156,139102516093015),(157,17113186344),(158,4612231004563391619097),(159,76170259695037920412926004),(160,1711436583985127484),(161,7822122130718134927413),(162,4237642539859651407796473772545810763698520108),(170,1035946675980976281),(171,54504352029562670621589363097424175112),(172,15503769640),(179,118206560108584),(181,1153061707843207358),(188,1391682112034029630),(189,519972560685230348484112524615078029770796),(190,1860040528415645746),(191,138552828133500),(192,59489200056007330630532099528118837268),(193,140203235942440),(195,140201960611925),(197,11073388584),(198,8117414157133615890459),(199,4686022494357153251390),(200,4686036004055449993264),(201,124830741234956135744331801),(202,118208372703284),(203,16913473660),(204,544953148775759889),(205,13578280981672371757073),(206,9408879926764410970152),(207,995412629462908952),(209,136901949628468),(210,968368488757510196),(211,972894631258914949),(212,8523368657784918974599),(213,127558852403350),(214,1860056472005361702),(216,68725181423645),(217,1117019159948886103),(218,980563363679048014214071861308),(219,14610298737421925843010),(220,11363757328497979400217),(221,117108525670534),(222,1711554783766814797),(223,515032628278788136297867313192),(224,1153043564894789789),(228,140202162684025),(232,520002637693550483447703782852096910614548),(233,140754602557600),(236,4685864854623078293529),(237,124825391345890243123552265),(240,7464813136995339487229911832698900),(243,76775866388575340004229286),(244,548888),(245,855787293830684712),(251,3023121),(254,140748361277585),(255,26643054691),(256,9445588738739671376022),(257,15938549880221713530900),(258,139102651064468),(259,12819120180),(260,12013584516),(262,860276599806894221),(266,1315075283132653572),(267,1107989423054028840),(268,1108005919353659542),(269,111227079015748392039858284),(270,11611185192),(271,990911779219087566),(272,135251608567958),(273,11074052136),(274,61147043699233844846019327730840354857),(276,9445881521099196694690),(277,38388007003775089217536066),(281,963853893275656326),(282,1324083581899038726),(283,572025880273805399),(284,11745419304),(285,1720444884831682607),(287,11208286248),(288,15503515688),(290,118210251776040),(291,91270337970228),(292,127004801384580),(293,1035923583015108649),(294,135250803081268),(295,9445881504605045760145),(296,990910679572750469),(301,959348643239854132),(302,9150287705672744869909),(303,11879702568),(304,1540300898462031959),(305,1117019165787414648),(306,14429642884),(307,792724804889280552),(308,1044931881714614312),(309,797232803100098601),(310,11879456808),(311,18135842811234582790307848),(312,572025880273846332),(313,15638257704),(314,1387137825576951828),(315,5608368711287790272536),(317,97867541938228),(318,136355080093737),(319,37480611392548597035008028),(321,886442146226130697281895981126),(322,65289853518034557350223896),(323,14647097636781151133702),(324,140202162053160),(325,1261055726365909000),(326,1044962122311188520),(327,76775866388575340004163734),(328,886467830881747134019151380500),(329,1787965337627713545),(330,117661972242517),(332,1148544363246821510),(333,693323196611462586565103108104),(334,10330559516385485201430),(335,13577375652030976466981),(336,16710942744),(337,103372308125947652242915353),(338,118761551667348),(340,1153040265621250193),(342,15385147559110341468186),(343,9445881510652293062863),(344,9076834030386760695849),(345,1044962122311327879),(346,68312426258419626032734356),(351,574474002033391397286249250856),(352,1144030862041358423),(353,127007888285736),(354,4462664967283387007182228157538357),(355,1144031967324389497),(356,1612345296145604655),(358,12102181084233944580121),(359,62871743399174749788635270),(360,1540300898462097495),(361,9932537896),(363,1387177408666705940),(364,245466874267266087986867488957545039177445969991376914),(365,6247613564773190848521792307535892),(366,16040190086),(367,1153061703212212276),(372,4649875532691232542928384145858649373337337902),(376,10201563160),(378,8523377665534265540812),(379,14295474228),(386,135249997758516),(387,1466420),(389,12013690932),(392,117109934825524),(403,135252682129460),(406,114859316629765052390809620),(408,1540298698364862486),(409,812114055796262785337379569668),(410,10920756244804012417032),(411,38387305910391853193617452),(412,12752044182),(416,11007066164),(417,2150158270771006118239077379776518),(420,1481734860644581396),(422,136903425425432),(425,130870721258093759498174490),(428,140202162692246),(432,1711436586065240109),(442,1261055727976554521),(444,99143871090418703721881604),(446,140204242649245),(447,1720444885033271343),(448,1117014217918627960),(450,17113989172),(451,12684861492),(456,1612358492500017239),(457,7674534665130284777605),(459,972865490711117969),(469,1333088032240377873),(471,120410953392276),(472,923325895078477957),(477,2535528999559530106184172130435080),(478,89767428002753391838396436),(481,4612231013362102345748),(489,1697926886896295984),(490,972895727750684807),(491,517249969381982002508687944186045084901422),(493,1711436584253612092),(499,1459212463857246212),(501,252565762797351157964002607108),(504,981901281026252884),(513,1153061707843231934),(514,12027736550504854511622),(517,140203169210502),(521,4612104890580222681105),(531,9150431820312004722740),(532,15053020595190753755202),(534,1148539965535813789),(536,990910679572783237),(538,97866468073524),(544,21104030009140724628202379155176013868),(546,69294386217543248529812264674453372978),(548,14499438108649850052614),(549,37780887443024900887068680),(556,1040450275608535175),(559,11363757328498918924313),(563,1148522370530853014),(570,66497856833787026402918545),(571,128452427041132916653998094),(573,1860056473481830487),(574,1148536666665402503),(575,7637744768020833730696),(576,2150145892881844370974055009206316),(578,1531271707766267924),(580,1787965337627672585),(612,6493907013966452817953),(620,990910129816969349),(625,544961945942671368),(627,1261060126694121492),(628,103366039478324),(629,2040021),(630,32040334654437557770166290),(632,1135011021691519029),(636,977398225181523992),(640,74357424381469327717720201),(644,1261037034399776773),(651,1135034664614461636),(654,136901949448244),(655,3800421139084550152217),(656,97867072053300),(657,17046683772),(659,74959046177398833338679416),(663,14093884498194371297303),(666,103915527094429),(674,1040450275608510671),(675,940927526516508325349222162452),(704,131407076245671),(709,196821105041475),(710,9334737104521325355032),(711,102762605791365006471888902),(712,2040039),(728,1540287703248429078),(730,1697903792789823493),(741,10330604569975421575193),(747,972895727750684808),(760,1153018272503038109),(763,140749233774752),(765,12102523324816919953412),(772,8032745365302281415640391833042985),(773,14429765779),(775,7969952822022145908869),(785,314470321470415540720478142508),(790,131407076245678),(791,8117540287059971874949),(807,1878068121400131634),(811,572025880273862750),(841,16980582613),(847,111232096363470263503101960),(852,66498779337617298539855896),(863,954846144130785364),(867,954847243776589908),(870,105016045478050),(882,32040297616812779986280454),(888,1153061708313116862),(889,1720444885033214014),(894,1787965337627713540),(897,6936846556150166631343406427873284),(901,1117012568382251128),(903,1787965337157812228),(904,4612100396326377136148),(906,1823994134176776196),(908,1842008532686258180),(910,15385147558008749203476),(912,186922681524277),(913,3547445),(914,3137845),(919,140754603163870),(920,1751958533056086060),(921,1769972931565568044),(922,1108007568553976006),(924,3514653),(928,3514649),(929,3547417),(930,12819202210),(934,3547421),(940,3252517),(943,1477228511097069575),(945,3252519),(950,3481897),(952,3547433),(955,1783483730447679532),(957,1819512527466643500),(958,1842030525603495980),(964,14942340130748496445506),(971,227057674674255),(972,124826092304153396034289690),(975,102266460979345),(979,3252549),(982,3318085),(988,4685936903969973608456),(989,3481929),(990,8120721416),(992,126035128804232467466305562),(993,3318109),(994,14610298737421724516418),(996,549947482372173118310147305839199252430852),(1001,15384967400829044949012),(1007,3449175),(1009,3514711),(1021,684627416702812184),(1024,13209409048328652177495),(1026,3449191),(1027,71946615370702779726509971208621162502),(1030,1531274456948449300),(1032,9445881505702007373986),(1038,3481969),(1042,1860053722890649650),(1043,188022595969049),(1044,51177427936563469212387987540404125700),(1048,83572548050968),(1052,51177427936563469212387987541813526534),(1053,1117012568181407864),(1054,140198605463705),(1055,1116976830361927800),(1058,209464347951152),(1073,5030423856781230768170588828778516),(1074,544968543817842708),(1098,1697925787183595597),(1102,69827109380183),(1116,1720444885033345086),(1121,8120721449),(1127,544951499508334612),(1134,83572547723273),(1155,89471357796387604540751878),(1162,127558852419759),(1169,1116972980930379896),(1171,963883583310864535),(1201,1540287703718486098),(1207,1720444882952806462),(1208,1148538865755750560),(1214,3383639),(1215,3416445),(1220,66498963579883003948712076),(1222,1265563178176757782),(1225,1531274456680013844),(1227,3383679),(1228,4612235518062315143248),(1234,3800443658184345960468),(1239,69824827482120),(1240,3121461),(1242,3416405),(1243,9445881521099197178046),(1244,3449173),(1249,544983385614000148),(1253,262470492037476332793191841836),(1261,990910679707459732),(1262,140200484683926),(1263,135252682129555),(1268,3416373),(1272,3514709),(1279,3383655),(1283,15384967400829514850324),(1285,4686036005155095838768),(1286,4685968442363652587568),(1294,127558517137613),(1295,2531625),(1300,3449161),(1304,262470492258846274375257702404),(1310,127558517031021),(1315,3121495),(1316,544958096846561300),(1322,37783433354950489835978772),(1324,12544200349122673680409),(1325,1148555905367113890),(1326,3514697),(1330,14094969866804146307119),(1332,12101528030948404568089),(1339,122060220833945),(1349,1720444882952634419),(1350,27808430103891370167140360),(1351,1261055727171215380),(1352,1261030437799796756),(1354,37782953658532082238308398),(1355,232759023736076107084845989908),(1363,1261055726097432584),(1364,972894631594459229),(1365,544983387224645657),(1368,7674638256168252850185),(1375,1387176309222187028),(1376,15790975927630359339028),(1383,1540300898461999129),(1386,15089828501747556081668),(1387,4686036004056188305456),(1388,4686022493256701829161),(1392,5756068766866458976280),(1396,1333091880732508185),(1399,1148554259388268664),(1402,1612349146651058246),(1403,15237506057473788264470),(1407,3468379732013882777625),(1411,1720444884832018526),(1413,703178657696796512912180224020),(1414,1657385140105904173),(1420,187472101801992),(1421,2040023),(1426,1108005919353659590),(1427,118761685827731),(1428,1117010915222388856),(1430,17114808535),(1433,1144050652847792215),(1437,1387163115082653716),(1439,4685936913318305644566),(1446,1540282755445891091),(1448,10920711204958843764741),(1453,9445732881968514990237),(1458,972865490711134341),(1461,4685936913317969969160),(1466,563017031751532604),(1467,572025880273715260),(1469,544992186069606422),(1473,2535563671855448907461402672087084),(1475,1116971880478351369),(1476,17114218662),(1477,572025880273731646),(1479,1108007568553975958),(1480,124257968619629),(1488,1044959369370869893),(1489,9150287690829337960533),(1518,2040024),(1519,954842291477291049),(1521,14508622630532926236950536),(1523,38387453520385336395939878),(1533,1720444885033402430),(1539,3023129),(1540,1116994974048518160),(1551,1540287703248683030),(1552,210015244501051),(1554,1477224662806372377),(1555,24696938576),(1558,1711436584052031547),(1561,1783483730447704105),(1571,544953148775776264),(1578,544953148775776276),(1580,1477224662940590105),(1587,13208364209365737398313),(1590,544958097047887892),(1594,74961592143371466978656376),(1598,14508622639543973983731720),(1608,1720444885033402462),(1610,1711436585125765173),(1616,563016480049487932),(1624,66498779238544706290983045),(1632,972895727750684820),(1634,74357424381469331744276617),(1640,117108257226888),(1641,8377269068684285226894576910385174),(1647,972865490711117959),(1654,9076770979996407218326),(1659,12544200348022960726041),(1661,56826646987983072070380302455355416580),(1663,4686022493257306194000),(1666,1387141674135879699),(1667,180324470562833),(1673,180324604780561),(1675,572025880273862718),(1676,972895731307487380),(1677,990910679573217413),(1678,119688268305299409180672066),(1679,1261037034668236822),(1681,4464503915840610148361),(1687,139654017433777),(1697,10330415394599735599109),(1702,202315508604967),(1718,572025880273805374),(1725,1153061706366836926),(1737,15089733919008555704326),(1738,1130524467044843668),(1739,1387207095547764756),(1748,14021002745424701399110),(1753,8523669591),(1758,16040902799),(1767,972894631594852373),(1768,2039961),(1797,972894631594533012),(1801,262471399174598936929398964252),(1803,1153051809486839968),(1816,1540300897388216345),(1818,1720444885033345118),(1821,202317522141229),(1825,135251877003414),(1836,1333091880732491801),(1843,1387177408666705956),(1849,14647106646730057334788)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2614024 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x89209acb650269 0xdc49b420b8d3e 0xe4a113c187044b 0x121c16e8019013a) (w 0x1bbc1f8815d0d8e 0x296c13582210452 0xf141e484f1054e 0x1bfc044883d0752)) (q (w 0xc4009867303f2 0x61c44682270d62 0x1bfc15480e6813b 0x21bc28580e783e6) (w 0x53c1ba803f1152 0x1a0c41b87430cf6 0xc40c381c9125a 0x3f401fc09d02d2))) (q (q (w 0x138a04ec187111a 0x8b44378bdf00e6 0xc1c37f8b8905be 0xfc01881870026) (w 0x3344484031813a 0x1ce1b48c2c807f 0x1f603e80830035 0x27601882890531)) (q (w 0x822066ce1305d1 0x99427a8467081a 0x107a0aec2410ce2 0xb0c0ae41878912) (w 0xc404e84a50752 0x3dc0a68332813b 0x1d0c6368d4302ea 0x1a1441a8a5d106e)))) (q (q (q (w 0x1514142415d80f2 0x58c00d8a77007e 0x13dc252847d06b2 0xfc2e1840a807f) (w 0x129423e86710e6a 0x5ca01fc03109ee 0x1a0c41b87431b9e 0xfc077807907be)) (q (w 0x51c27b809d094a 0x19c439a83f306b2 0x4bc00d403f8062 0x9944ef801a813b) (w 0xfe2bb803e825f 0x9fa0e4c21d056d 0x11243d8411d823a 0x6a400d4209880a))) (q (q (w 0x2a520d4c4a5023e 0x185c56b8a0b091a 0x8f60dd84cc844f 0x24541118ba1001d) (w 0x16b415981e70036 0x3e120867904e6 0x11fc05c809b0035 0x6204dc07d03e2)) (q (w 0x1c2c04d80d30142 0x133204dc07d03e2 0x13dc1ac80d3858a 0x7c629b8935094a) (w 0x9a0c7c617031d 0x15bc4e5402786de 0x208c06481808487 0x2ba43b4877113fe))))) (q (q (q (q (w 0x9c12182e50462 0x8c6299852d05ae 0x1d0414e81cd02ed 0x1082118c2310f26) (w 0xfdc23b82ef0182 0x1cc44e58781091a 0x28a442c8617044e 0x70a060ce3510ae)) (q (w 0x9d442240e381c6 0xa420e1c60706c2 0xf944da8805046a 0x85442a88570002) (w 0xda41ce83210db2 0x272c3ac87630602 0x14cc29686971a3a 0x89c1ce8178844f))) (q (q (w 0x14cc29686971396 0x70c16b80c082f3 0x185c71a885d0e46 0x160437640c18d2e) (w 0x70e4ee83390cba 0x89e1fb83ff0685 0x3e00782410c15 0x11d2014c02907cd)) (q (w 0x31d20f7c38b03de 0x13dc252852b1a36 0x25744598537126a 0x15d410f4235806e) (w 0x24d4295821f8ae2 0x8d401b895d0a6e 0x136463a42359166 0x14ac121c4f7094a)))) (q (q (q (w 0x139a12ac52b043e 0x185c0c78639180e 0x8ec3928322831f 0x181c0bc8215073e) (w 0x42c34b818f0d6e 0x15bc68e87590c2e 0x1c8c59d8be682f3 0x1adc42e839f0576)) (q (w 0x33fc71a80c11416 0x42c34b861702f2 0x34ba060c5330a5a 0xa342ef8269080e) (w 0x252c2d682730482 0x19e400e82230182 0x764a8892112be 0x20840bcc6b70c71))) (q (q (w 0x108c3db8a5d140e 0x185c06083e500de 0x90414740c18216 0x3044a585ad04e6) (w 0x257c33c801d1652 0x6fa00ec9511242 0x20e00982230106 0x9b4122820d00a1)) (q (w 0x90402b40518026 0x4bc07f860b0e8a 0x9b404180510036 0x74245849110f2) (w 0x7cc00989350cf2 0x8d401b895d04aa 0x9046624057912e 0x161c25680c18c16)))))) (q (q (q (q (q (w 0x28402882cf1652 0x9b404181fd0136 0x7cc245849110f2 0x19e405785710aea) (w 0x95449a801d0026 0x8d402b803712ba 0xf94015401d912e 0x14ac0f888b28057)) (q (w 0xdf2028c03712ba 0x20e33880578026 0x18fa00ec01d00a2 0xbb424881e301c2) (w 0x2b645c1409b80f2 0xb5c0c086b70156 0x1c8c402881d004e 0x2c1c42e885710b2))) (q (q (w 0x42c11880e18d2e 0x14ac03c8243126a 0x257444b892112a2 0x252c11a801d006e) (w 0x27a416b89ca81ff 0xa745f1873d0422 0x55a097c0790216 0x11020abc76d0f76)) (q (w 0x55c39f418f8c3e 0x26c0f1861502ee 0x55e03c82ed0922 0x18cc4bf8c95031d) (w 0xa74097873d05d6 0x187c30e8d1d0dfa 0x1daa0dfc5330a5a 0xf943b189070fa6)))) (q (q (q (w 0x6fc68e80010426 0x603c810b0c3a 0x272c35b806b1051 0x207416b802b0c72) (w 0x1cf439f89e90f76 0xb94299852d0216 0x5e441c41bf85d6 0x217442c8723103a)) (q (w 0x5340e681cb0dba 0xbac0df829d1522 0x42c490895105ca 0x7340e58a0c82f3) (w 0x208c3a1829d1522 0x5e608581790c7e 0x272c1eb89b105ad 0x1a5c17282eb0c6e))) (q (q (w 0x1adc6828718837f 0x18ec5c1822f0426 0x9c16b8ae904ae 0x1cfc4f4876d103a) (w 0x10a403c810b0e7a 0x241a0f8c5330a5a 0x8360e58213077a 0x2a440a686fd039a)) (q (w 0x1d8c0df81f1053a 0x40bc848d1a3a 0x74490895100f2 0x14b444b810b0b86) (w 0xdc4ae89350a66 0x8d429580ff0486 0x83437e40ff92be 0x7c414e8a91029a))))) (q (q (q (q (w 0x123468e81bf0ec6 0x1e4070800102f2 0x14b4085892112a2 0x2bc10f843f126a) (w 0x225c29580ff0ac2 0x257c01b895d003a 0x196450e84968003 0x1c2c1d4872f1af6)) (q (w 0x1bfc2bb827d018a 0x21e4044870a815f 0x16b40ab8577085a 0x13dc49a810b015e) (w 0x1440f9842d0b42 0x433885770dfe 0x644b852b003a 0x200ecae11119))) (q (q (w 0x2400d40019636 0x13e43548d1b023e 0x14ac26a8935094a 0x2004c00102d2) (w 0x2622004c0090046 0x374400440118022 0x127427640018002 0xdbc3bb4009893e)) (q (w 0x2c2c583405186d2 0x3c4a581df1172 0x213c421874d132e 0x44af86970d7a) (w 0x25741b888970206 0xabc14c40af806e 0xd6423e80d30702 0x129445980af0dfe)))) (q (q (q (w 0x58c06040af89ee 0x19e427b84a500fa 0x25740d888b28183 0x2be0578935006e) (w 0x3162a7821f0485 0xd2401540d3815e 0x192405f402b87ca 0x26d44bf84bd0d72)) (q (w 0x80c34b873d0e76 0x105c2e340bf8e86 0x75c0e7864902de 0x1b6458384bd0982) (w 0x21244ff89971372 0x31a070c6171086 0x264173863f03ee 0xac37e872700a2))) (q (q (w 0x2e1c0f1849102de 0x42c490895110f2 0x1d1404f81c88133 0x181404c826d03d6) (w 0x1af435c83650c06 0x185c05f80e106c2 0x257c34b800f1296 0x68401b895d0002)) (q (w 0x34c49a810b015e 0x2bc0418013112e 0x77c0e8816c8107 0x1ce442a884f0e46) (w 0x2b0438e86bd0e82 0x1a5c44b800106e2 0x2be06288b28133 0x26601b895d0132))))))) (q (q (q (q (q (q (w 0x1e404c8103015d 0xdc41dd4099912e 0x51c45981df0206 0x15dc37f83590382) (w 0x2574000809912be 0x13dc44b8079006e 0x32441cf81288133 0x1ae424e801502f6)) (q (w 0x25fc4cb84bd037a 0xda439e873b136a 0x1a5c085871106de 0x52057c0011242) (w 0x1b744b786b90f32 0x1f444f88997109a 0x30cc50640bf8d2e 0xf9430e848d0e1e))) (q (q (w 0x53405f84c10b1e 0x7340e581c50292 0x25440578a91053a 0x42c38883691242) (w 0x26449a8001112e 0x3022057c03712ba 0xf1c35686150136 0x1bfc1d48b2d0de2)) (q (w 0x7cc057895f0aee 0x6c438888b306ca 0x42c01b895d0002 0x20c44b8099126a) (w 0x2660098a5a8107 0x14d2057c01301f1 0x4c2f840bf8026 0x31e009879e818b)))) (q (q (q (w 0x1d12069c0131021 0x4c03340e18026 0x3e600981fc80cf 0x1b3207fc013040d) (w 0x4c11441298026 0x5e6009824682db 0x6920d0c0130401 0x4c12641a58026)) (q (w 0x676009819c837f 0x6520e4c013057d 0x4c16f41958026 0x4e0098216839f) (w 0x265c45c839b02a9 0x257c34b86bd1086 0x13fc000894b00c6 0x6041803712ba))) (q (q (w 0x24d2031c26d04cd 0x2d940d481558046 0xdc400081611982 0x13fc01b81f912ba) (w 0x1fa000c8b30106 0x46e0c481850236 0x9404184fb02a9 0x1302000c0010106)) (q (w 0x2bd425e40259632 0x1cf439d89b513fe 0x20e5468177082a 0x1eec25e800918b1) (w 0x9439e873f136a 0x2004c08300f2 0x240bb40019636 0xa40c3400980f2))))) (q (q (q (q (w 0x1e9c22f81b90606 0x722012c5390f8a 0x79c2ef82810c56 0x16b413986770482) (w 0x44a081b30107 0x7940b7415592be 0x98a0c3c879170e 0x40c0ab41a98002)) (q (w 0x7cc0fd88b310f2 0x1c3c3dd875e8367 0xc0c39f82130052 0x1e4225817304de) (w 0xa63d383710206 0x84c0dc8a1f120d 0x1d8c014815115aa 0x14c429c87c50852))) (q (q (w 0x15b4038402980f2 0x1a7c1b08c950eee 0x1dc44bf897d1042 0x1efc3db87b514ba) (w 0x113422384430846 0x1a5c000894112a2 0xde438a41b992be 0xdfc07b877b0f5a)) (q (w 0x5cc28483611842 0x1d0c4bf87bb10b6 0x1f943ee87e10fc6 0x158c288814f1c62) (w 0x12c401481b91c26 0x170c03c89af0d2e 0x24844a880011282 0x187c0f8402992be)))) (q (q (q (w 0x14b4299829d025e 0x37c209806c825f 0x4bc0a8814b15aa 0x14b4214810b05da) (w 0x1b62998079135e 0x63c5c182e503e1 0x1cf44f482d7004e 0x53c14e40df8216)) (q (w 0xa449a80df025f 0x26bc4a889210352 0x25044af803712ba 0x225c0aa80790002) (w 0x459989408053 0x215c3ef8e3081bf 0x52e24d856d1c6a 0xee01d80911075))) (q (q (w 0x14220a8c03712b9 0x1d0c2b68cfb029e 0x2544490897d109e 0x25044af88430f2e) (w 0x1a5c35e88970002 0x556014895f02a2 0x341c13983df0a2d 0x28a442787710336)) (q (w 0x16b4425881d1092 0xad41a2810e8353 0x1c54459877b0a9e 0xf7c1f180f30206) (w 0x30941f983fd1072 0x7ec0418c59002e 0x18545a681a910f2 0x2484532863901be)))))) (q (q (q (q (q (w 0x213c39186b112a2 0x28a4421899712fa 0x1af4425881d1092 0x44a0895f0d2e) (w 0x16b42478605087e 0x54444b894b02aa 0x296449a40178052 0x1af442489b9002e)) (q (w 0xa444b80011282 0x5e4af81510d2e 0x1c2087c0010105 0x217442b87710fbe) (w 0x26bc4e587c506fe 0x248406f810f00f2 0x252c4af894112a2 0x225c1b783690002))) (q (q (w 0x252a06fc01702a2 0x354124410f821e 0x19dc3878cb10bca 0xff41f188790c2a) (w 0x30940cd899907e6 0x2484087860918b2 0x10941b4836512a2 0x28a44278771091e)) (q (w 0x7cc425881d1092 0x1a5c30286b90a9e 0x22cc000894112be 0x225c4a585ad06e2) (w 0x5c06f81510052 0x20c1898e5881ab 0x1f1415e81ff104a 0x265c3cb8bfb1396)))) (q (q (q (w 0x1f4430280150ee2 0x126c4c98a550fb2 0xdbc06a89350216 0x2544490801706d2) (w 0xa40008941112e 0x252c4af81510d2e 0x405d8940802b 0x3cc0c687c0802f)) (q (w 0x53c41381730fba 0x2ee03c84a10a9e 0x6cc05d8cf71269 0x20c05b873b0fa2) (w 0xdc42d688b30cee 0x225c00b86bd06ca 0x252c0a886970052 0x54250895f0ac6))) (q (q (w 0x250200ac0011282 0x257c00a80011b66 0x5e32d803a802b 0x344079815710f1) (w 0x2440d98971054a 0x2240b5810d0b5a 0x14ac33788970dfe 0xa64a580150752)) (q (w 0x1dc40b983191cb1 0x5ba01dc0790e86 0x15840a781e3131a 0x93c2d08879170e) (w 0x14dc45986ff03e6 0x24d4285810b0936 0x225c00089410052 0xa6295801502a2))))) (q (q (q (q (w 0x250200bc0170e5d 0x39a05dc00115fe 0x2a5c0f188790122 0x3560008941029e) (w 0x35407980910549 0x5a048c0bb1166 0x252c37f80890806 0x5e2b080150752)) (q (w 0x225c37f809102d5 0x22ca048c0150752 0x5c048837100ae 0x5e00a894b0cde) (w 0x1f643a1812f00c1 0x5c49a810b1326 0x225c00080151282 0x5e014894b02a2))) (q (q (w 0x7ec06880c71561 0x2bdc39d818702de 0x22cc081814f03be 0x224000894107f6) (w 0x185433986ef0d5a 0xa61d486ff0de2 0x1c2c6bd80a9092d 0xa40f981c116b6)) (q (w 0x170c44b86f11b7a 0x5c04486ff0752 0x2a42d34029802a 0x1eec16681fb01a2) (w 0x2bbc1c082a30fc2 0x22401485610af2 0xfec2e188970dfe 0x5400b80011282)))) (q (q (q (w 0x269402b8ba28053 0xa449a810b029e 0x25040a880170ce6 0x5600a88970002) (w 0x12841ed8a47183d 0x25f42d8831c802f 0x5cc39e873b13d2 0x1860c180828053)) (q (w 0x149a048c11f0139 0x44449a40818102 0x8c00a409d802a 0x201a04ec09d0047) (w 0x1bcc506885d0c3e 0x3cc1cd80410ada 0x2d940c281350116 0x44a089511242))) (q (q (w 0xdc4ae837103f2 0x21e4248809d05da 0x642020c0150102 0x183c295865f1722) (w 0x20fc1f78251005e 0x21e417684910082 0x3b4049895d0102 0x141404e81f9006e)) (q (w 0xbe4af8935002a 0x334466f862f1245 0x153c0f6850501da 0x5401788b30256) (w 0x5449a80a7126a 0x18b40b640158046 0xbe6e8889a8047 0x44c39e81df02ed)))))))) (q (q (q (q (q (q (q (w 0x24b429b80f100f2 0xdc4383866d09d6 0x5400080371286 0xdc0cb40418206) (w 0x19b438380f08103 0x4ba054c015013b 0x24bc29b81130e7a 0xa205dc3710206)) (q (w 0x164403c80bb029e 0x20427583710206 0xa600a80410152 0x365a020c077111d) (w 0x51c3ec833d0e46 0xd3407289a5090a 0x13ac0238371003a 0x19b41508dd105e2))) (q (q (w 0x5400080290082 0xa603d8090803b 0x21fc2c8851f1159 0x13ac454809d1ba2) (w 0x7400a80011156 0x1ee01b8942803b 0x52040c0810029 0x1ee449c409189d6)) (q (w 0x3e402b886f17be 0x24bc1fd80790cda 0xd3405487070b22 0x7400a8001125a) (w 0x185c04d40918122 0x3e402b8871128a 0x449d87070cda 0x542c880a9003a)))) (q (q (q (w 0x10a204dc0910216 0xec3028ad5016e 0x295401587d90fa2 0x124403689930e22) (w 0xb844398697135e 0x15c06280f9129e 0x1e40f987070cda 0x42c2c88917128e)) (q (w 0x5404d851f0936 0x2a40488081003a 0xbc0a38b6a8057 0x15c0d0883111ba) (w 0x7cc383804701f2 0x10433682a11ba2 0x7400a80010056 0x13c2fd40018152))) (q (q (w 0x7614b8b0c802b 0x20a015c0831275 0xee4a7800f801e 0x822036c5cb0455) (w 0x1bf4304404d809a 0x308430e869d01b2 0x73436e86db1516 0x20e14e80818396)) (q (w 0x24600081031491 0x5740a6861d0411 0x54129409b8a5e 0x1dec18c87ad0e2a) (w 0x1dc4461807316ea 0x2974416897f106e 0x560008683106a 0x1ce17283350475))))) (q (q (q (q (w 0x1c8c3a188c30105 0x20ac4cb8833103a 0x20e0008683106e 0x27645a81391155) (w 0x2a61fa848d18b1 0x4081837105b5 0x19340a78058816f 0x334c5bd40bb8002)) (q (w 0x92062c3fb0002 0x96000813d0a62 0x5d407b806907d5 0x20dc3a1850918aa) (w 0x19a063c0010cfa 0x152c07984d3034e 0x15d40a3801918aa 0x4592873519da))) (q (q (w 0x1340bb406789ee 0x20dc3a18419018e 0x13624680010cfa 0x31e1028e0b1169) (w 0x3c4a640d581e6 0xf407740d9806e 0x5341f98d9318b2 0x350c6368c4700ce)) (q (w 0x20d452e88370e86 0x1e400088c30cfa 0x153c11e403d8962 0xf40ef88b500cf) (w 0x19d427b84a508b2 0x31b201ec94d1286 0x24dc085829d0102 0x20dc3918743007a)))) (q (q (q (w 0x25844618833103a 0x20ac4cb80a501b2 0xf601b80010cfa 0x14c467683f30179) (w 0x19e418181470a72 0x117c68f81770a8e 0x1c8c3a1810306e2 0x2974416897f106e)) (q (w 0x12c4000867d106a 0x5c41498776817b 0x1c8c3a182d702ee 0x13dc70588ac81b3) (w 0x3cc00780df894a 0x1a5c047836101b2 0x265c416897f106e 0x2f4000867d1056))) (q (q (w 0x245a05ec03b09ee 0x2e205ec0bd001e 0x6ec13680c1015a 0x13dc45680df10e6) (w 0x78c0ef800f0cf2 0xae01580bd03ba 0x42c056c00f125d 0x265c41b808f01b2)) (q (w 0x1a5c1b0802b1056 0x19f4416897f007a 0x1c8448740b98002 0xf401580b9017b) (w 0x433e882d136a 0xf4c05940b98076 0xb5c010878305de 0xd8441b87230216)))))) (q (q (q (q (q (w 0x19f4416897f0d2e 0x78c04780ad0002 0xac05e882b132e 0xf434b80b9136a) (w 0xec000867d105a 0x152c17a88ac8043 0x12941d789db0a9e 0x26c49c402b89ee)) (q (w 0x3cc08581030056 0x20dc3a18c6d02ea 0x230c33e882b132e 0x52015c0790002) (w 0x5cc07980f71552 0x129425880790a12 0x1a5c03983610102 0x20dc39187710e86))) (q (q (w 0x2074415899712fe 0xac03c88c31066 0x19f4416802109ee 0x22da04dc001007a) (w 0x253c22c81df00ce 0xac27b84a50136 0x5f2033c03d0042 0x13c29d8253062e)) (q (w 0x7fc38787c30bf6 0x20ac3bb877b0f4e 0x20d452e88370ee2 0x1e400088c30cfa) (w 0x71c1a9404f81ee 0xda41808c21073a 0x1a5c4158997106e 0xd8402780148137)))) (q (q (q (w 0x1e4416897f0202 0x433e883514ba 0x5cc04d801581ee 0x13e04180810a12) (w 0x1d0c34b809100e6 0x265c41b87230ee2 0x19f4419881d1056 0x20e03c80011186)) (q (w 0x1ddc3728b510df9 0x1bf40db409b829a 0x396457482131a9a 0x714156809b05ca) (w 0x6f401382d7039a 0x20c49c829b0216 0x1dc43a1802b00ce 0x25fc4da88370e46))) (q (q (w 0x19f4419881d105a 0x1e400088c3007a 0x134612402b8042 0x180c2df83df01de) (w 0x16b47338c95041e 0x350c636810b002a 0x25fc41b87230e86 0x19f441a8a5d105a)) (q (w 0x13c49d80011186 0x251434b809100e6 0x8446180790056 0x20dc39187710e86) (w 0x20cc40e882b132e 0x29401e80010cfa 0x1bc07a87c8802b 0x347c0bb8149029a))))) (q (q (q (q (w 0x8639187430206 0x5dc034806f1051 0x354015c7230e86 0x20ac4cb8021023a) (w 0x433e88370c2e 0xc8a01ec4a509ee 0x2d2026c275053e 0x22d443d854f043e)) (q (w 0x1340798103040a 0x38ec00e848b0922 0x20cc40e88370e46 0x13dc30b80010cfa) (w 0x10641138176809f 0x123c321869d0b8e 0x20dc3a180b1011e 0x19f4415899713fe))) (q (q (w 0xaa033c6170002 0x84112811d0216 0x20ac4cb8837007a 0x19c00086170cfa) (w 0x13408582248043 0x1c8c010801d009e 0x19f4419881d106e 0x162c03d86170002)) (q (w 0x433e882b13fe 0x32c2e44021802a 0xc7432583010b8e 0x1e841bb402b823a) (w 0x191c34e88650f12 0x2c4047848d091e 0x27fc391802b04f2 0x20dc30b882b132e)))) (q (q (q (w 0x31a015c0010cfa 0x13201ec4f7094a 0x20dc391802b003a 0x433e8833103a) (w 0xf4112401d8c2e 0x1ec00e80f30216 0x27fc2c5802103be 0x54000867d1056)) (q (w 0x1b46b6401d8a46 0x162c010ce350002 0x265c4ff88370e86 0xae000867d1056) (w 0x48a026c4f71a31 0x24e401c84f7010a 0x37410d404f8cf2 0x186c1108215013e))) (q (q (w 0x20cc40e80d90572 0x1c543ae814700ca 0x1bc0b8814900d2 0x19f441b874302ee) (w 0x2ac0da40678002 0x22dc033836f0c0e 0x9b433c804f0362 0x1bc0a386fd03f6)) (q (w 0x6640bb817110fa 0x20b44bf88370e86 0x170c33e8833103a 0x22da033c0011252) (w 0x42c0818939009a 0x2514033804d81e6 0x10c413240678056 0x24e402784f70a9e))))))) (q (q (q (q (q (q (w 0x16d406484c0809f 0x51406e821507ca 0x1ccc3ac878305de 0x20744bf89b50eee) (w 0x20dc39182d71066 0x1a6000867d105a 0x14ac03e80e303dd 0xadc30183c30436)) (q (w 0x7ac070809f043a 0x9b415c861b017e 0xdbc55f836080db 0x9b4027806d00d2) (w 0x78c0ef887d116e 0x2514026806703ba 0x1c8c00e802b1252 0x2074416897f106e))) (q (q (w 0x170c000867d1066 0xf403d401d802a 0x3cc0858103044a 0xf2015c00118da) (w 0xa740b9822501e6 0xac0ef808100f6 0x265c41b87230e86 0x19f4419881d1056)) (q (w 0x148c03c80011186 0x1d0c010402b803a 0x230c4158997106e 0x87a010c0010cfa) (w 0x32201ecb8f0a9e 0xab42c789cb05ca 0xf449c81bd03c2 0x7340e2814d0cf2)))) (q (q (q (w 0x6040a38371116e 0x9c63682d702e6 0xac0108945009a 0x1d0c00e88c300f2) (w 0x25fc4da88370e46 0x207441589ff105a 0x54000867d1066 0xfc03d4015814a)) (q (w 0x1bfc086401d8002 0x232015c0310043 0x77c05b40118022 0x19cc02b83a91156) (w 0xfc33e88370e46 0x8a00ec001003a 0xbe417985790132 0x8e06883c716b6))) (q (q (w 0x15a00ac01d0029 0x1c4b0401d8ce6 0xf6000801501f6 0x1354163813912c1) (w 0x20ac4be803d159e 0xf600080150cfa 0x21f4032824100c5 0x10c0b98039129e)) (q (w 0x20dc3a1814f000e 0x2a3c00080050cfa 0x433e88370e86 0x5cc32481da8073) (w 0x2b3c0a7892900b2 0x1d0c01c897d0002 0x5433e882b106e 0x39cc20f40398002))))) (q (q (q (q (w 0x404021ca310f8a 0x1ef2026c001000a 0x2027c0011a46 0xee01d8057800e) (w 0x1a6c24786050415 0x20dc3b8804d0086 0x20cc40e882d12fe 0x29740548079000a)) (q (w 0x209c000867d106a 0x19f4415897d0087 0x256402780f7020e 0xf402b803b0002) (w 0x13201dc0150072 0xcc42b5864903b6 0x25fc0a7804900b2 0x20d452e897d105a))) (q (q (w 0x20ac4ff83fb0266 0x25f441380010cfa 0xec000867d1056 0x41c07b803d009e) (w 0x201cc0150072 0x7404e403b9556 0x401884d50076 0x21ca01dc0150072)) (q (w 0xc401088ad010e 0x9b40e940218002 0x1d0c010803d83f6 0x1bfc000867d106e) (w 0x8601c801d0072 0x126613849110e9 0x19f441b8743154d 0x10a026c0790002)))) (q (q (q (w 0x2074415897d0092 0x19f446186d31066 0x8402680f7020e 0xe400a80010076) (w 0x25f44a380428093 0x19f446186d31056 0x402680f7020e 0x13e45787028087)) (q (w 0x13c05083b10021 0x10fc2a585a30ac2 0xea4068816b0806 0x1240fd80430112) (w 0x230c415897d0dfe 0x19f441a8a5d0152 0x134081810701e6 0xe4018803b0042))) (q (q (w 0x2182008c0150002 0xf400e80bb08be 0xe441b87230dfe 0x441fd8d130076) (w 0x19f441a8a5d002a 0x36a4709401d8002 0xcc400b8ca10c32 0x25f45bd805915ee)) (q (w 0x27fc1fd8133000a 0xda406640178002 0x128430c861b1b52 0x2bdc19880170c9a) (w 0x25f4416897f00b2 0x4cc002883514ba 0x19f441589ff07f6 0x2a4012814f0002)))))) (q (q (q (q (q (w 0xfec099801d1186 0x54002803b0022 0x20d439189ff14ba 0x433e88371056) (w 0x272c1648d168023 0x984061832d0c46 0xfec4ff897d01d2 0x3a00ac00105ae)) (q (w 0x3e00888910da6 0x4007802b1135 0xbc2007c0111122 0xd8419b40178022) (w 0x1a5c45c801d912a 0x224c0f480171c6a 0x20ac4cb882d12fe 0xfc44d86170cfa))) (q (q (w 0x3c0088001111e 0x1411b82768043 0x840008011001e 0x19742bc872e804b) (w 0x3140a389dd0386 0x19f441585c30dfe 0x84000800f008e 0x44012889b0ce6)) (q (w 0x87c68d8120801f 0x13dc2528545033e 0x20344e540218cea 0x17432b861d031e) (w 0x9600082d70efa 0x5ec2b783010889 0x1a5c00089971716 0xcdc0c786568057)))) (q (q (q (w 0x50425a802b073a 0x1a5c1b08b7704e2 0x193a015c00112fe 0xa1c0ff806b0902) (w 0xac1b48051062a 0x20dc391808f004a 0x20d452e882b132e 0x25fc0de869706c2)) (q (w 0x4341882d136a 0x226c00b8021111a 0x224c0f4888f007e 0x44448800f0002) (w 0x26430a89b68043 0xd43018e170c76 0x1ddc15c85ad07d2 0x224c01382d71866))) (q (q (w 0x20cc40e88370e46 0x1854619863a804b 0x365430189b7192a 0x25fc2d683e9006a) (w 0x3cc419881d105a 0x168c2b08071004a 0x2240b580d10a96 0x1dc444986ff03f6)) (q (w 0x1a0c415897d106e 0x25c42f8005111a 0x3c44880071136 0x163444c8001008e) (w 0x38d2010c0110042 0x1a5c30b8d6d003a 0x7a4447803f1136 0x20b44bf80111126))))) (q (q (q (q (w 0x84341882b132e 0xb6200ec0170002 0x36c57b82c901ae 0x98400a86171ada) (w 0x25fc41b87230f2e 0x20ac4ff897d105a 0x14341883514ba 0x8a00ac3fb0002)) (q (w 0x21fc37f81fb0112 0x8e023836506e2 0xa0c012c2d90d75 0x1c8c2b085650ad6) (w 0x27fc416897f106e 0x1a0c41a8a5d1056 0x9e1fd8001000a 0x191425086190049))) (q (q (w 0x1c8c01389631002 0x25f4416897f106e 0x20d452e882b13fe 0x9600080050d06) (w 0x54c012861b18cd 0x19cc01186ff018a 0x217c02380151136 0x74002888d0336)) (q (w 0x207401085c3002e 0x20cc3b889ff14ba 0x1a0c41b882b106a 0x4444981e90cf6) (w 0x390a007c001001e 0x4633c8163061e 0x5645b803f1155 0x6a00bc0311271)))) (q (q (q (w 0x56c0af807f022e 0x3ac2eb401d8236 0x3c27f81f907aa 0x18ac49381aa8043) (w 0x90408c815903ce 0x16b4139800f0cee 0x2512011c93b0da6 0x3c49d8023033a)) (q (w 0x7600e800e8047 0x50a010c0210045 0x33042eb8b650a02 0x7433c81610222) (w 0x8400784ff03f2 0x1354030401d8046 0x152010c00f003a 0x7426a80210222))) (q (q (w 0x18200ec00f0002 0x860078677022a 0x3a011c111001d 0x7c160402580ee) (w 0x227400080210046 0x200ec001003a 0x7600e80230006 0x19e4010850100fd)) (q (w 0x175c00e800f02c2 0x13fc00e800f03f2 0x33a00ec01d001e 0xbe402d80190146) (w 0xac4008860b080e 0x22c00d80d1164e 0x8645b2818907aa 0x19e400e81f909fe))))))))) (q (q (q (q (q (q (w 0xe5a00cc00f02c2 0x64012401f83ea 0x7c01480928033 0x7e282887d03f2) (w 0x8600080070031 0x66c01080a7003d 0x20d452e88370ee2 0x19fc419881d0cf6)) (q (w 0x3e007801d0002 0x3c01880071271 0x60008019000a 0x3f2003c1610609) (w 0x4fc0df400f8002 0x44a18679060e 0x6426a81088033 0xc4412d40198002))) (q (q (w 0x4183816705a6 0x54401b8018803b 0x6434981970033 0xc2c092827a8033) (w 0x1bfc0e7401f8002 0x4c400340218002 0x1fea003c0010cf2 0x11c193816302ca)) (q (w 0xc1c33c8311000e 0xbda003c0010082 0xb442e640238002 0xe140bc889b045a) (w 0x1a0441589ff12fa 0x4006889107f6 0x2e242b6889a804b 0x16432485cd045a)))) (q (q (q (w 0xfec012814716f6 0x20ac4ff800f1122 0x1c00683070d02 0x16a451e40078002) (w 0xe4413e83df01b6 0x27fc2e18a690c2e 0x1a0441a8a5d1056 0x9e489822a804b)) (q (w 0x24ec013813b1289 0x6400e800d0962 0x4a419d401d8002 0x22dc4308673010a) (w 0x22b41fd847b1a26 0x270c000823f060e 0xb4c09b80f3003a 0x1a0441a8a5d1056))) (q (q (w 0x7c00d8019001a 0x62c09383070622 0x59400d401d8002 0x2c0d280110622) (w 0x2512013c001060e 0x12c43880210456 0x1a0c46180271276 0x7400680190962)) (q (w 0x22da013c001000e 0x22bc43080250042 0x66c461800d115a 0x20dc3b8883514ba) (w 0x433f8833103a 0x1d0c03c80230516 0x64013867f106e 0x99a003c007003a))))) (q (q (q (q (w 0x3fc057805304be 0x411f81270316 0x1c07e88968033 0x64491401d8002) (w 0xc1c0c5801f0622 0x2ca200cc001000e 0x19e40058e430622 0x400383071282)) (q (w 0xa2c0c9873a803f 0x7c17b800b1166 0x252c183801900f2 0x400e8007001a) (w 0x4183400789d6 0x7600083408033 0x109a00fc001015d 0x421a40218002))) (q (q (w 0x9600083268047 0x13a2013c0010a39 0x429040298002 0xd6000805e8057) (w 0x3201cc00101fd 0x40d1400d8002 0x2e000800a8077 0x5e201ec001070d)) (q (w 0x40c5403f8002 0x11e00081be8087 0x49a024c0010275 0x4169404b8002) (w 0x13e0008194809b 0x24d2000c0010025 0xc44a24013802e 0xc444d40179282)))) (q (q (q (w 0x78c63e4051912e 0x14dc004405385da 0x12c33c80008013 0x99c35f803e80af) (w 0x1c00f825f0472 0x7e026804b0086 0x22ca01fc00f00a1 0x25044af889703b2)) (q (w 0x12414a800f007a 0x15c0258365000e 0x19b4000401f803e 0x257a000c04b003e) (w 0x7e0038013000a 0x2232002c005112d 0x6b2021c007001e 0x8b444a8607066e))) (q (q (w 0x35b434b80db1056 0xbc430b867f0676 0x3c44888970072 0x6402080a50cf2) (w 0x12024c1e9001a 0xfa002c043001e 0x160028049000e 0x8c45480f3119d)) (q (w 0x51c0b2801b0056 0x2c0088679004a 0x1c49689350072 0x22d201fc0050032) (w 0x13c0a3802b008a 0x19e400c8037008e 0x315426488608087 0xeac16582d5025a)))))) (q (q (q (q (w 0x8b4125836501e6 0xa40118033005a 0xcec0a381650056 0x10c01c8047009e) (w 0x1a0433c88370ee2 0x3400c80070006 0x75445c40038002 0x1d344cb81ad035e)) (q (w 0x14dc35e884f1086 0xd9412e88b303be 0x8b434b80210056 0xcec4ae81651652) (w 0xe401b8679004a 0xfc001894b1282 0x140b4800d0032 0x3444e80548007))) (q (q (w 0x252a011c00709aa 0x5fc01189350296 0x1c00184d5006e 0x52001c005001a) (w 0x15dc0694015808a 0xac00a895f0dfe 0x11c0a381650036 0x5c33c800b0022)) (q (w 0xc00980050032 0x9744314011800e 0xd40a78021007a 0x126c0188673008e) (w 0x4c008801f012a 0x140b480070006 0x4140ef80088007 0x24b449d88ab0c2e)))) (q (q (q (w 0x2c6c03d803b0082 0xc000800d000e 0x17da002c0a50072 0x1c1c4a280d30b12) (w 0x92c0058b1b17ba 0x3400c866d0676 0xc01c80270002 0x2cfc1a64005800a)) (q (w 0x1dbc3a0817500ea 0x7740fd88dd04a6 0x7410787070bee 0x51c00780070466) (w 0xcec125822d008e 0x400680190cda 0x13540018039004e 0x14c43e4005800a))) (q (w 0x162446e80d3005e 0x2f7438385f703f6 0x51c116824b000a 0x2c02380270676) (w 0xc336800f0072 0xc800d0002 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h28 h36 h44 h52 h56 h58 h59 h64 h91 h92 h96 h112 h114 h120 h122
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u48 := (R u112 Z2435 112)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2614024 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3784,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 (R u1 Z842 1) 21),Z1782,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z178,Z3920,Z178,Z178⟩,(R u85 Z1060 85),(R u101 Z1995 101),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z470,Z4040,Z470,Z470⟩,(R u57 Z1242 57),Z2259,(R u112 Z3302 112)⟩,⟨(R Z612 u92 92),Z1533,(R u112 Z2462 112),Z3545⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3831,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u114 Z924 114),(R (R (R u36 Z1843 36) u44 44) u52 52),Z2823⟩,⟨⟨Z288,Z3943,Z288,Z288⟩,(R u21 Z1085 21),(R u57 Z2076 57),(R u57 Z3124 57)⟩,⟨⟨Z491,Z4097,Z491,Z491⟩,(R Z1313 u58 58),(R u101 Z2311 101),Z3337⟩,⟨Z671,(R (R Z1575 u27 27) u32 32),(R u112 Z2484 112),Z3603⟩⟩,⟨⟨⟨Z88,Z3872,Z88,Z88⟩,(R u91 Z971 91),(R u37 Z1906 37),(R (R u56 (R Z2885 u52 52) 56) u64 64)⟩,⟨⟨Z359,Z3990,Z359,Z359⟩,(R u21 Z1133 21),(R (R Z2143 u44 44) u58 58),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z509,Z4130,Z509,Z509⟩,(R (R u91 Z1392 91) u92 92),(R u112 Z2358 112),Z3437⟩,⟨Z722,(R u96 (R Z1653 u92 92) 96),(R (R u114 Z2593 114) u122 122),Z3661⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3896,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1027,(R u101 Z1941 101),(R u121 Z2943 121)⟩,⟨⟨(R u65 Z434 65),Z4015,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1182,(R (R Z2195 u44 44) u59 59),Z3241⟩,⟨⟨(R u91 Z548 91),Z4167,(R u91 Z548 91),(R u91 Z548 91)⟩,(R u85 Z1493 85),Z2382,Z3500⟩,⟨(R u15 Z779 15),(R u36 Z1723 36),Z2644,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3791,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 (R u65 Z868 65) 85),Z1809,(R u56 Z2769 56)⟩,⟨⟨(R Z189 u100 100),Z3926,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u85 Z1066 85),(R u101 Z2000 101),Z3095⟩,⟨⟨Z474,Z4047,Z474,Z474⟩,(R u121 Z1268 121),(R u112 Z2268 112),Z3317⟩,⟨(R Z616 u92 92),(R u96 Z1539 96),(R u112 Z2468 112),Z3560⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3854,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u114 Z929 114),(R u37 (R Z1888 u5 5) 37),Z2850⟩,⟨⟨Z293,Z3950,Z293,Z293⟩,(R u85 Z1105 85),(R u121 Z2100 121),(R u121 Z3138 121)⟩,⟨⟨Z497,Z4101,Z497,Z497⟩,(R (R Z1337 u92 92) u122 122),Z2325,Z3385⟩,⟨Z690,(R u96 (R u91 Z1586 91) 96),Z2488,Z3632⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3876,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u91 Z982 91),(R u37 Z1911 37),(R u57 Z2926 57)⟩,⟨⟨Z398,Z3996,Z398,Z398⟩,(R u21 Z1144 21),Z2156,(R Z3205 u122 122)⟩,⟨⟨(R u15 Z513 15),Z4149,(R u15 Z513 15),(R u15 Z513 15)⟩,(R u21 Z1452 21),Z2365,Z3452⟩,⟨(R u15 Z729 15),(R u96 (R Z1657 u92 92) 96),(R (R Z2616 u52 52) u59 59),Z3668⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3901,(R u36 Z150 36),(R u36 Z150 36)⟩,(R Z1037 u92 92),(R u37 Z1960 37),(R u121 Z3027 121)⟩,⟨⟨(R u65 Z443 65),Z4021,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1194,Z2214,Z3257⟩,⟨Z565,Z1507,Z2399,Z3508⟩,⟨Z814,(R u114 Z1755 114),(R u114 Z2677 114),Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3823,(R u65 Z25 65),(R u65 Z25 65)⟩,Z894,(R Z1814 u100 100),(R u114 Z2798 114)⟩,⟨⟨(R Z193 u100 100),Z3933,(R Z193 u100 100),(R Z193 u100 100)⟩,(R u85 (R Z1075 u69 69) 85),(R u56 (R u36 Z2030 36) 56),(R (R Z3102 u92 92) u122 122)⟩,⟨⟨Z478,Z4082,Z478,Z478⟩,Z1288,(R u37 Z2281 37),Z3322⟩,⟨(R u15 Z621 15),Z1543,(R u112 Z2474 112),Z3568⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3861,(R u65 Z65 65),(R u65 Z65 65)⟩,Z943,(R u101 Z1892 101),(R u56 Z2862 56)⟩,⟨⟨(R Z298 u69 69),Z3956,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1109 85),Z2117,Z3158⟩,⟨⟨Z501,Z4118,Z501,Z501⟩,(R u91 Z1379 91),Z2339,Z3401⟩,⟨Z697,(R u96 Z1635 96),(R u114 Z2579 114),Z3644⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3880,(R u65 Z115 65),(R u65 Z115 65)⟩,(R (R Z1011 u28 28) u52 52),(R u101 Z1933 101),(R u121 Z2935 121)⟩,⟨⟨Z404,Z4004,Z404,Z404⟩,(R u85 Z1159 85),(R Z2168 u122 122),(R Z3210 u122 122)⟩,⟨⟨Z521,Z4156,Z521,Z521⟩,(R u21 Z1467 21),(R u112 Z2369 112),Z3471⟩,⟨(R u15 Z736 15),(R u37 (R u1 Z1672 1) 37),(R Z2620 u59 59),Z3707⟩⟩,⟨⟨⟨(R u36 Z157 36),Z3908,(R u36 Z157 36),(R u36 Z157 36)⟩,(R Z1041 u92 92),(R u37 Z1971 37),(R u121 Z3037 121)⟩,⟨⟨Z455,Z4028,Z455,Z455⟩,(R u96 Z1213 96),Z2220,Z3261⟩,⟨(R (R Z588 u28 28) u44 44),Z1519,(R u112 Z2409 112),Z3515⟩,⟨(R u112 Z818 112),(R Z1760 u100 100),Z2700,Z3747⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3827,(R u65 Z32 65),(R u65 Z32 65)⟩,Z920,(R u36 Z1825 36),(R u56 Z2812 56)⟩,⟨⟨(R Z272 u5 5),Z3938,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u21 Z1080 21),Z2064,(R u57 Z3111 57)⟩,⟨⟨Z484,Z4090,Z484,Z484⟩,Z1305,(R u37 Z2296 37),Z3327⟩,⟨(R (R Z665 u69 69) u79 79),Z1551,(R u112 Z2479 112),Z3596⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3866,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u91 Z967 91),(R u101 Z1898 101),(R (R u56 (R Z2880 u52 52) 56) u64 64)⟩,⟨⟨Z333,Z3981,Z333,Z333⟩,Z1129,Z2135,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z505,Z4123,Z505,Z505⟩,(R (R u91 Z1388 91) u92 92),Z2349,Z3428⟩,⟨Z718,(R u96 Z1642 96),(R (R u114 Z2588 114) u122 122),Z3654⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3884,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1016,(R u101 Z1937 101),(R u121 Z2939 121)⟩,⟨⟨(R u1 Z414 1),Z4011,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u85 Z1169 85),Z2188,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u91 Z541 91),Z4160,(R u91 Z541 91),(R u91 Z541 91)⟩,(R u85 Z1482 85),Z2373,Z3491⟩,⟨(R u15 Z745 15),(R u101 (R u65 Z1698 65) 101),Z2630,Z3715⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3915,(R u36 Z161 36),(R u36 Z161 36)⟩,(R u21 Z1050 21),(R u101 Z1985 101),(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z463,Z4033,Z463,Z463⟩,(R u96 Z1222 96),Z2252,(R u96 Z3294 96)⟩,⟨Z592,(R u96 Z1527 96),(R u112 Z2416 112),Z3522⟩,⟨(R u112 (R u96 Z822 96) 112),(R u36 Z1772 36),(R u37 (R u21 Z2720 21) 37),Z3765⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3786,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 (R u1 Z847 1) 21),Z1785,Z2753⟩,⟨⟨Z179,Z3921,Z179,Z179⟩,(R u85 Z1061 85),(R u101 Z1996 101),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨Z471,Z4043,Z471,Z471⟩,(R u57 Z1245 57),(R u112 Z2261 112),(R u96 Z3303 96)⟩,⟨Z613,Z1536,(R u112 Z2465 112),Z3546⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3832,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u114 Z925 114),(R (R (R u36 Z1844 36) u44 44) u52 52),Z2824⟩,⟨⟨Z289,Z3944,Z289,Z289⟩,Z1102,(R u57 Z2080 57),Z3129⟩,⟨⟨Z492,Z4098,Z492,Z492⟩,(R (R Z1314 u28 28) u58 58),(R u101 Z2316 101),Z3339⟩,⟨Z678,(R u96 (R u91 Z1580 91) 96),(R u112 Z2485 112),Z3609⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3873,(R u1 Z90 1),(R u1 Z90 1)⟩,Z972,(R u37 Z1907 37),(R u57 Z2923 57)⟩,⟨⟨Z376,Z3991,Z376,Z376⟩,(R u21 Z1140 21),Z2147,Z3192⟩,⟨⟨Z510,Z4131,Z510,Z510⟩,(R u91 Z1393 91),(R u112 Z2359 112),Z3439⟩,⟨Z723,(R u96 (R Z1654 u92 92) 96),Z2594,Z3663⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3898,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1028,Z1957,(R u121 Z2944 121)⟩,⟨⟨(R u65 Z437 65),Z4016,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1188,Z2201,Z3246⟩,⟨(R u91 Z554 91),Z1496,Z2394,Z3501⟩,⟨(R u15 Z782 15),(R u36 Z1725 36),Z2645,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3792,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 (R u65 Z873 65) 85),Z1810,(R Z2778 u50 50)⟩,⟨⟨(R Z190 u100 100),Z3927,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u85 Z1068 85),Z2011,(R Z3099 u122 122)⟩,⟨⟨Z475,Z4048,Z475,Z475⟩,(R u121 Z1271 121),(R Z2273 u100 100),Z3318⟩,⟨(R Z617 u92 92),(R u96 Z1540 96),(R u112 Z2471 112),Z3563⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3858,(R u65 Z62 65),(R u65 Z62 65)⟩,Z930,(R u101 Z1889 101),Z2851⟩,⟨⟨(R Z294 u69 69),Z3951,(R Z294 u69 69),(R Z294 u69 69)⟩,(R u85 Z1106 85),(R u121 Z2102 121),(R u121 Z3143 121)⟩,⟨⟨Z498,Z4102,Z498,Z498⟩,(R (R Z1338 u92 92) u122 122),Z2329,Z3395⟩,⟨Z692,(R u96 Z1588 96),(R Z2511 u50 50),Z3635⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3877,(R u1 Z102 1),(R u1 Z102 1)⟩,Z985,(R u37 Z1912 37),(R u57 Z2927 57)⟩,⟨⟨Z400,Z3997,Z400,Z400⟩,(R u85 Z1156 85),(R Z2164 u122 122),(R Z3206 u122 122)⟩,⟨⟨Z516,Z4151,Z516,Z516⟩,(R u21 Z1456 21),(R u112 Z2366 112),Z3456⟩,⟨(R u15 Z730 15),(R u96 (R Z1658 u92 92) 96),(R Z2617 u52 52),Z3670⟩⟩,⟨⟨⟨(R u36 Z151 36),Z3904,(R u36 Z151 36),(R u36 Z151 36)⟩,Z1038,(R u37 Z1961 37),(R u121 Z3028 121)⟩,⟨⟨(R u65 Z447 65),Z4023,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u56 Z1195 56),Z2217,Z3258⟩,⟨Z567,Z1510,(R u15 Z2400 15),Z3509⟩,⟨(R u96 Z815 96),Z1756,Z2682,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3824,(R u65 Z26 65),(R u65 Z26 65)⟩,Z897,(R Z1815 u100 100),(R Z2803 u120 120)⟩,⟨⟨Z261,Z3934,Z261,Z261⟩,Z1076,(R u112 Z2046 112),(R (R Z3104 u92 92) u122 122)⟩,⟨⟨Z479,Z4083,Z479,Z479⟩,Z1293,(R u37 Z2284 37),Z3323⟩,⟨(R u15 Z622 15),Z1544,(R u112 Z2475 112),Z3569⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3862,(R u65 Z66 65),(R u65 Z66 65)⟩,Z946,(R u101 Z1894 101),(R u56 Z2863 56)⟩,⟨⟨(R u15 Z305 15),Z3958,(R u15 Z305 15),(R u15 Z305 15)⟩,(R u85 Z1111 85),Z2122,Z3166⟩,⟨⟨Z502,Z4119,Z502,Z502⟩,(R u91 Z1384 91),Z2346,Z3408⟩,⟨Z708,(R u96 Z1636 96),(R u114 Z2580 114),Z3645⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3881,(R u65 Z116 65),(R u65 Z116 65)⟩,(R (R Z1013 u28 28) u52 52),(R u101 Z1934 101),(R u121 Z2936 121)⟩,⟨⟨Z405,Z4006,Z405,Z405⟩,(R u85 Z1166 85),(R Z2169 u122 122),Z3211⟩,⟨⟨(R u15 Z525 15),Z4157,(R u15 Z525 15),(R u15 Z525 15)⟩,Z1470,(R u112 Z2370 112),Z3475⟩,⟨(R u15 Z737 15),(R u37 (R u1 Z1677 1) 37),Z2626,Z3708⟩⟩,⟨⟨⟨Z158,Z3911,Z158,Z158⟩,(R u21 Z1044 21),(R u37 Z1972 37),(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z459,Z4029,Z459,Z459⟩,(R u96 Z1216 96),Z2221,Z3262⟩,⟨(R (R Z589 u28 28) u44 44),Z1520,(R u112 Z2411 112),Z3517⟩,⟨(R u112 (R u96 Z819 96) 112),Z1765,(R u37 (R u21 Z2710 21) 37),Z3749⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3828,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z921,(R u36 Z1831 36),(R u56 Z2813 56)⟩,⟨⟨Z284,Z3939,Z284,Z284⟩,(R u21 Z1081 21),(R u57 Z2067 57),(R u57 Z3112 57)⟩,⟨⟨Z486,Z4092,Z486,Z486⟩,(R (R Z1310 u28 28) u58 58),Z2299,Z3328⟩,⟨(R (R Z666 u69 69) u79 79),Z1553,(R u112 Z2480 112),Z3598⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3868,(R u65 Z70 65),(R u65 Z70 65)⟩,Z968,(R u101 Z1901 101),(R (R u56 (R Z2881 u52 52) 56) u64 64)⟩,⟨⟨Z336,Z3982,Z336,Z336⟩,(R u21 Z1130 21),(R (R Z2138 u44 44) u58 58),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z506,Z4126,Z506,Z506⟩,(R (R u91 Z1389 91) u92 92),(R Z2351 u48 48),Z3432⟩,⟨Z719,(R u96 Z1646 96),(R (R u114 Z2589 114) u122 122),Z3656⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3885,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1019,(R u101 Z1938 101),(R u121 Z2940 121)⟩,⟨⟨(R u1 Z420 1),Z4012,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u85 Z1170 85),(R (R Z2191 u44 44) u59 59),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z542,Z4161,Z542,Z542⟩,(R u85 Z1487 85),Z2374,Z3493⟩,⟨(R u15 Z748 15),(R u101 (R u65 Z1703 65) 101),Z2639,Z3716⟩⟩,⟨⟨⟨Z172,Z3916,Z172,Z172⟩,(R u21 Z1052 21),(R u101 Z1986 101),Z3052⟩,⟨⟨Z465,Z4036,Z465,Z465⟩,(R u96 Z1225 96),Z2253,(R u112 Z3296 112)⟩,⟨Z595,(R u96 Z1529 96),Z2420,Z3524⟩,⟨(R u112 (R u96 Z823 96) 112),(R u36 Z1773 36),(R u101 (R u85 Z2736 85) 101),Z3769⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3787,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 (R u1 Z849 1) 21),Z1791,(R u56 Z2767 56)⟩,⟨⟨Z181,Z3922,Z181,Z181⟩,(R u85 Z1062 85),(R u101 Z1997 101),(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64)⟩,⟨⟨Z472,Z4044,Z472,Z472⟩,(R Z1256 u27 27),(R u112 Z2262 112),(R u112 (R u96 Z3306 96) 112)⟩,⟨(R Z614 u92 92),(R u96 Z1537 96),(R u112 Z2466 112),Z3557⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3833,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u114 Z927 114),(R u37 Z1873 37),Z2832⟩,⟨⟨Z291,Z3947,Z291,Z291⟩,(R u85 Z1103 85),(R u121 Z2093 121),(R u121 Z3132 121)⟩,⟨⟨Z495,Z4099,Z495,Z495⟩,Z1331,(R u101 Z2317 101),Z3341⟩,⟨Z683,(R u96 Z1583 96),(R u112 Z2486 112),Z3613⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3874,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u91 Z980 91),(R u37 Z1908 37),(R u57 Z2924 57)⟩,⟨⟨Z378,Z3992,Z378,Z378⟩,(R u21 Z1141 21),Z2152,Z3193⟩,⟨⟨Z511,Z4132,Z511,Z511⟩,Z1447,Z2361,Z3445⟩,⟨(R u15 Z725 15),(R u96 (R Z1655 u92 92) 96),Z2613,Z3665⟩⟩,⟨⟨⟨Z141,Z3899,Z141,Z141⟩,Z1034,Z1958,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u65 Z440 65),Z4017,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u56 Z1189 56),Z2205,Z3247⟩,⟨(R u91 Z558 91),Z1500,(R u15 Z2395 15),Z3505⟩,⟨Z788,(R u36 Z1727 36),Z2646,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3816,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 (R u65 Z875 65) 85),Z1811,(R u114 Z2796 114)⟩,⟨⟨(R Z191 u100 100),Z3929,(R Z191 u100 100),(R Z191 u100 100)⟩,(R u85 Z1069 85),(R u56 (R u36 Z2017 36) 56),(R (R Z3100 u92 92) u122 122)⟩,⟨⟨Z476,Z4049,Z476,Z476⟩,(R u121 (R u91 Z1274 91) 121),Z2276,Z3319⟩,⟨Z618,(R u96 Z1541 96),(R u112 Z2472 112),Z3564⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3859,(R u65 Z63 65),(R u65 Z63 65)⟩,Z936,(R u101 Z1890 101),(R Z2855 u120 120)⟩,⟨⟨(R Z296 u69 69),Z3954,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1107 85),(R u121 Z2106 121),(R u121 Z3144 121)⟩,⟨⟨Z499,Z4114,Z499,Z499⟩,(R Z1339 u122 122),Z2335,Z3397⟩,⟨Z693,(R u91 Z1597 91),(R u121 (R u114 Z2516 114) 121),Z3639⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3878,(R u1 Z103 1),(R u1 Z103 1)⟩,Z989,(R u37 Z1913 37),(R u57 Z2928 57)⟩,⟨⟨Z401,Z3998,Z401,Z401⟩,(R u85 Z1157 85),(R Z2166 u122 122),(R Z3207 u122 122)⟩,⟨⟨(R u15 Z517 15),Z4152,(R u15 Z517 15),(R u15 Z517 15)⟩,(R u21 Z1458 21),(R u112 Z2367 112),Z3458⟩,⟨(R u15 Z731 15),Z1659,(R (R Z2618 u52 52) u59 59),Z3680⟩⟩,⟨⟨⟨Z155,Z3905,Z155,Z155⟩,(R Z1039 u92 92),(R u37 Z1969 37),(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u65 Z449 65),Z4024,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u56 Z1201 56),Z2218,Z3259⟩,⟨(R Z586 u28 28),Z1517,(R u15 Z2401 15),Z3512⟩,⟨(R u112 Z816 112),(R u114 Z1757 114),(R u114 Z2688 114),Z3742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3825,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z906 u50 50),(R u36 Z1819 36),Z2806⟩,⟨⟨Z262,Z3935,Z262,Z262⟩,(R u21 Z1077 21),(R u112 Z2052 112),Z3105⟩,⟨⟨Z480,Z4084,Z480,Z480⟩,Z1294,(R u37 Z2285 37),Z3325⟩,⟨(R Z643 u5 5),Z1545,(R u112 Z2476 112),Z3570⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3863,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z957 u27 27),(R u101 Z1895 101),(R u56 Z2869 56)⟩,⟨⟨(R Z323 u5 5),Z3959,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1112 85),Z2124,Z3168⟩,⟨⟨Z503,Z4121,Z503,Z503⟩,(R u91 Z1386 91),Z2347,Z3412⟩,⟨Z710,(R u96 Z1640 96),(R u114 Z2583 114),Z3652⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3882,(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R Z1014 u28 28) u52 52),(R u101 Z1935 101),(R u121 Z2937 121)⟩,⟨⟨Z406,Z4007,Z406,Z406⟩,(R u85 Z1167 85),Z2170,Z3231⟩,⟨⟨(R u15 Z530 15),Z4158,(R u15 Z530 15),(R u15 Z530 15)⟩,(R u85 Z1475 85),(R u112 Z2371 112),Z3488⟩,⟨(R u15 Z740 15),(R u37 (R u1 Z1678 1) 37),Z2627,Z3710⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3912,(R u36 Z159 36),(R u36 Z159 36)⟩,(R u21 Z1046 21),(R u37 Z1974 37),(R u121 Z3039 121)⟩,⟨⟨Z460,Z4031,Z460,Z460⟩,(R u96 Z1219 96),Z2222,Z3263⟩,⟨(R (R Z590 u28 28) u44 44),(R Z1521 u32 32),(R u112 Z2413 112),Z3519⟩,⟨(R u96 Z820 96),(R u36 Z1770 36),(R u37 (R u21 Z2716 21) 37),Z3756⟩⟩⟩,⟨⟨⟨⟨Z35,Z3829,Z35,Z35⟩,(R u114 Z922 114),(R (R (R u36 Z1839 36) u44 44) u52 52),(R u56 Z2814 56)⟩,⟨⟨Z286,Z3941,Z286,Z286⟩,(R u21 Z1082 21),(R u57 Z2070 57),(R u57 Z3117 57)⟩,⟨⟨Z488,Z4093,Z488,Z488⟩,(R (R Z1311 u28 28) u58 58),(R u101 Z2304 101),Z3331⟩,⟨(R (R Z668 u69 69) u79 79),(R u15 Z1569 15),(R u112 Z2482 112),Z3601⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3870,(R u65 Z71 65),(R u65 Z71 65)⟩,Z969,(R u101 (R Z1904 u69 69) 101),(R u56 (R Z2882 u52 52) 56)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z3983,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u21 Z1131 21),(R (R Z2140 u44 44) u58 58),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z507,Z4127,Z507,Z507⟩,(R (R u91 Z1390 91) u92 92),(R Z2353 u48 48),Z3433⟩,⟨Z720,(R u96 Z1647 96),(R (R u114 Z2591 114) u122 122),Z3658⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3886,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1021,(R u101 Z1939 101),(R u121 Z2941 121)⟩,⟨⟨(R u1 Z421 1),Z4013,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u85 Z1171 85),(R (R Z2193 u44 44) u59 59),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u91 Z546 91),Z4165,(R u91 Z546 91),(R u91 Z546 91)⟩,(R u85 Z1488 85),Z2375,Z3495⟩,⟨Z777,(R u101 (R u65 Z1704 65) 101),Z2641,Z3718⟩⟩,⟨⟨⟨Z173,Z3917,Z173,Z173⟩,(R u21 Z1057 21),(R u101 Z1987 101),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z466,Z4037,Z466,Z466⟩,(R Z1231 u120 120),(R u112 Z2255 112),(R u96 Z3297 96)⟩,⟨Z596,(R u96 Z1530 96),Z2425,Z3525⟩,⟨Z830,(R u36 Z1774 36),(R u101 (R u85 Z2742 85) 101),Z3773⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3789,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 (R u65 Z862 65) 85),Z1808,(R u56 Z2768 56)⟩,⟨⟨Z184,Z3923,Z184,Z184⟩,(R u85 Z1064 85),(R u101 Z1998 101),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z473,Z4045,Z473,Z473⟩,(R u121 (R u91 Z1265 91) 121),Z2265,(R u112 (R u96 Z3309 96) 112)⟩,⟨(R Z615 u92 92),(R u96 Z1538 96),(R u112 Z2467 112),Z3559⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3835,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u114 Z928 114),(R u37 Z1885 37),Z2849⟩,⟨⟨Z292,Z3948,Z292,Z292⟩,(R u85 Z1104 85),(R u121 Z2096 121),(R u121 Z3137 121)⟩,⟨⟨Z496,Z4100,Z496,Z496⟩,(R (R Z1336 u92 92) u122 122),(R u101 Z2320 101),Z3375⟩,⟨Z687,(R u96 (R u91 Z1584 91) 96),(R u112 Z2487 112),Z3620⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3875,(R u1 Z92 1),(R u1 Z92 1)⟩,Z981,(R u37 Z1910 37),(R u57 Z2925 57)⟩,⟨⟨Z379,Z3995,Z379,Z379⟩,(R u21 Z1142 21),Z2154,Z3204⟩,⟨⟨Z512,Z4148,Z512,Z512⟩,(R u21 Z1449 21),Z2362,Z3449⟩,⟨(R u15 Z728 15),(R u96 Z1656 96),(R (R Z2615 u52 52) u59 59),Z3666⟩⟩,⟨⟨⟨Z149,Z3900,Z149,Z149⟩,(R Z1036 u92 92),(R u37 Z1959 37),(R u121 Z3026 121)⟩,⟨⟨(R u65 Z441 65),Z4020,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u56 Z1192 56),Z2211,Z3252⟩,⟨(R Z560 u79 79),Z1506,(R u15 Z2398 15),Z3506⟩,⟨(R (R Z803 u32 32) u48 48),(R Z1737 u50 50),(R u114 Z2675 114),Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3817,(R u65 Z23 65),(R u65 Z23 65)⟩,Z883,(R Z1813 u100 100),(R u114 Z2797 114)⟩,⟨⟨(R Z192 u100 100),Z3930,(R Z192 u100 100),(R Z192 u100 100)⟩,(R u85 Z1073 85),(R u56 (R u36 Z2023 36) 56),(R (R Z3101 u92 92) u122 122)⟩,⟨⟨Z477,Z4081,Z477,Z477⟩,(R u121 (R u91 Z1277 91) 121),(R u37 Z2278 37),Z3321⟩,⟨(R u15 Z619 15),(R u96 Z1542 96),(R u112 Z2473 112),Z3566⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3860,(R u65 Z64 65),(R u65 Z64 65)⟩,Z942,(R u101 Z1891 101),(R Z2856 u120 120)⟩,⟨⟨(R Z297 u69 69),Z3955,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u85 Z1108 85),Z2112,Z3155⟩,⟨⟨Z500,Z4117,Z500,Z500⟩,(R (R Z1340 u92 92) u122 122),Z2336,Z3399⟩,⟨Z694,(R u96 Z1634 96),(R u114 Z2577 114),Z3641⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3879,(R u1 Z104 1),(R u1 Z104 1)⟩,Z990,(R u101 Z1932 101),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z403,Z4003,Z403,Z403⟩,(R u85 Z1158 85),(R Z2167 u122 122),(R Z3209 u122 122)⟩,⟨⟨(R u15 Z519 15),Z4153,(R u15 Z519 15),(R u15 Z519 15)⟩,(R u21 Z1462 21),(R u112 Z2368 112),Z3467⟩,⟨(R u15 Z734 15),(R u37 (R u1 Z1666 1) 37),(R (R Z2619 u52 52) u59 59),Z3684⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3907,(R u36 Z156 36),(R u36 Z156 36)⟩,(R Z1040 u92 92),(R u37 Z1970 37),(R u121 Z3036 121)⟩,⟨⟨(R u65 Z450 65),Z4027,(R u65 Z450 65),(R u65 Z450 65)⟩,(R Z1203 u32 32),Z2219,Z3260⟩,⟨(R Z587 u44 44),Z1518,(R u15 Z2402 15),Z3514⟩,⟨(R u96 Z817 96),(R u114 Z1758 114),(R (R Z2698 u100 100) u120 120),Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3826,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z908 u50 50),(R u36 Z1822 36),(R u56 Z2811 56)⟩,⟨⟨(R Z269 u5 5),Z3937,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u21 Z1078 21),(R (R Z2060 u100 100) u120 120),(R u57 Z3106 57)⟩,⟨⟨Z481,Z4089,Z481,Z481⟩,Z1296,(R u37 Z2287 37),Z3326⟩,⟨Z663,Z1546,(R u112 Z2478 112),Z3591⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3864,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z962 u27 27),(R u101 Z1896 101),(R u56 Z2875 56)⟩,⟨⟨Z332,Z3960,Z332,Z332⟩,Z1128,Z2126,Z3178⟩,⟨⟨Z504,Z4122,Z504,Z504⟩,(R u91 Z1387 91),Z2348,Z3417⟩,⟨Z714,(R u96 Z1641 96),(R u114 Z2586 114),Z3653⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3883,(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R Z1015 u28 28) u52 52),(R u101 Z1936 101),(R u121 Z2938 121)⟩,⟨⟨(R u1 Z408 1),Z4008,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1168 85),Z2181,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R Z536 u27 27),Z4159,(R Z536 u27 27),(R Z536 u27 27)⟩,(R u85 Z1481 85),Z2372,Z3489⟩,⟨(R u15 Z743 15),(R u101 (R u65 Z1692 65) 101),Z2629,Z3713⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3913,(R u36 Z160 36),(R u36 Z160 36)⟩,(R u21 Z1048 21),Z1983,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z462,Z4032,Z462,Z462⟩,Z1220,(R u112 Z2250 112),(R u112 Z3293 112)⟩,⟨(R (R Z591 u28 28) u44 44),(R Z1524 u32 32),(R u112 Z2414 112),Z3521⟩,⟨(R u112 Z821 112),(R u36 Z1771 36),(R u37 (R u21 Z2719 21) 37),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3830,(R u1 Z37 1),(R u1 Z37 1)⟩,Z923,(R (R (R u36 Z1842 36) u44 44) u52 52),(R u56 Z2815 56)⟩,⟨⟨Z287,Z3942,Z287,Z287⟩,(R u21 Z1083 21),(R u57 Z2074 57),(R u57 Z3118 57)⟩,⟨⟨Z489,Z4094,Z489,Z489⟩,(R (R Z1312 u28 28) u58 58),(R u101 Z2307 101),Z3333⟩,⟨(R (R Z670 u69 69) u79 79),(R u15 Z1573 15),(R u112 Z2483 112),Z3602⟩⟩,⟨⟨⟨Z87,Z3871,Z87,Z87⟩,(R u91 Z970 91),Z1905,(R (R u56 (R Z2884 u52 52) 56) u64 64)⟩,⟨⟨Z353,Z3984,Z353,Z353⟩,(R u21 Z1132 21),(R (R Z2141 u44 44) u58 58),(R Z3183 u58 58)⟩,⟨⟨Z508,Z4128,Z508,Z508⟩,(R (R u91 Z1391 91) u92 92),(R u112 Z2356 112),Z3436⟩,⟨Z721,(R u96 Z1652 96),(R (R u114 Z2592 114) u122 122),Z3660⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3895,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1022,(R u101 Z1940 101),(R u121 Z2942 121)⟩,⟨⟨Z429,Z4014,Z429,Z429⟩,Z1180,(R (R Z2194 u44 44) u59 59),(R Z3237 u59 59)⟩,⟨⟨Z547,Z4166,Z547,Z547⟩,(R u85 Z1490 85),Z2380,Z3496⟩,⟨(R u15 Z778 15),Z1712,Z2642,Z3719⟩⟩,⟨⟨⟨Z175,Z3918,Z175,Z175⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1988 101),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z469,Z4039,Z469,Z469⟩,Z1235,(R u112 Z2256 112),(R u112 (R u96 Z3300 96) 112)⟩,⟨Z600,Z1532,(R Z2434 u79 79),Z3534⟩,⟨(R u21 (R u1 Z836 1) 21),(R u36 Z1775 36),(R u101 (R u85 Z2745 85) 101),Z3774⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
