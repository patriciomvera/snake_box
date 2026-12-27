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
private def s2508838 : Store4 := (node (node (node (node (node (lf 57349) (lf 3288719401) (lf 68725987057741) (lf 3227943)) (node (lf 112709673787525) (lf 17114325167) (lf 141302345474265) (lf 3293533)) (node (lf 13745439023113) (lf 5436448837) (lf 140203773452463) (lf 13087408144)) (node (lf 29140078370853) (lf 14698569875) (lf 139104127525053) (lf 16912449576))) (node (node (lf 2483200005) (lf 29140480991253) (lf 123709890928797) (lf 3391797)) (node (lf 7674638256168252833928) (lf 1613893) (lf 129757943185572) (lf 3457383)) (node (lf 119859250946194) (lf 8707854109071898083468) (lf 811091) (lf 14227767320)) (node (lf 1333088032240467976) (lf 990909030104334484) (lf 140203773386943) (lf 14362894422))) (node (node (lf 4764852231) (lf 8254873627) (lf 6510338135) (lf 3162439)) (node (lf 29139004465171) (lf 6912794631) (lf 9076870068535266394278) (lf 3391859)) (node (lf 4228128791) (lf 16040714439) (lf 16577781975) (lf 123155772080156)) (node (lf 4094042157) (lf 9076770979996205891734) (lf 3252619) (lf 14227955796))) (node (node (lf 22541666164743) (lf 12685107357) (lf 140202699612375) (lf 3359055)) (node (lf 85771907383428) (lf 180325276237832) (lf 7315497005) (lf 3441021)) (node (lf 53328528777233) (lf 123709085556881) (lf 114248139091603012690067514) (lf 1335403)) (node (lf 4228259887) (lf 14967087323) (lf 3408153) (lf 138553498501216)))) (node (node (node (lf 1335429) (lf 3288670225) (lf 68725718491165) (lf 3408169)) (node (lf 112710479093893) (lf 2105521) (lf 123709622460577) (lf 3408225)) (node (lf 10330320810210796666888) (lf 7315497029) (lf 7449976913) (lf 126453501706256)) (node (lf 11611185285) (lf 51132995624981) (lf 1139548160517701820) (lf 14227767348))) (node (node (lf 10000343173) (lf 1387137825643986964) (lf 139103053717709) (lf 3391803)) (node (lf 5570207763) (lf 11953868503918561476612) (lf 1892455) (lf 3211631)) (node (lf 51131384602653) (lf 7449747535) (lf 2056439) (lf 876568)) (node (lf 483375) (lf 52232641372183) (lf 9445881521099197104318) (lf 15436636262))) (node (node (lf 9597689991) (lf 12550824091) (lf 69825364451415) (lf 3375433)) (node (lf 46731190542357) (lf 127008023109831) (lf 1925227) (lf 3424633)) (node (lf 6375563287) (lf 1712209) (lf 3080313) (lf 10469965852)) (node (lf 7315365933) (lf 123159866687700) (lf 3350935) (lf 139652204838996))) (node (node (lf 1677795333) (lf 16980091053) (lf 1843297) (lf 3490133)) (node (lf 1237015) (lf 12175328519692063703106) (lf 15906480301) (lf 3359103)) (node (lf 123705863938193) (lf 123159329734800) (lf 17114816731) (lf 16912769148)) (node (lf 3154436111) (lf 16846151899) (lf 3522841) (lf 15436021862)))) (node (node (node (lf 1597575) (lf 1466419) (lf 123709890978005) (lf 3162411)) (node (lf 113261375783055) (lf 565315) (lf 9445746397716005126304) (lf 3514795)) (node (lf 1261025489527668744) (lf 15906513101) (lf 202317522370640) (lf 139647641436176)) (node (lf 56628003282983) (lf 1531274456545771540) (lf 1720444884832075870) (lf 876596))) (node (node (lf 13221601413) (lf 1107989973884518550) (lf 9298167940976811344076) (lf 3326269)) (node (lf 12013707411) (lf 14295801989) (lf 1612345298024710182) (lf 3375473)) (node (lf 8117288054694580748428) (lf 7449862223) (lf 2056403) (lf 17046683672)) (node (lf 1532077) (lf 1540282755446259734) (lf 17249067261) (lf 1597560))) (node (node (lf 10134610055) (lf 68723570860085) (lf 6376054863) (lf 3490121)) (node (lf 29139004465157) (lf 1035941177349128326) (lf 1007723) (lf 3539321)) (node (lf 1318945) (lf 6510223437) (lf 3080313) (lf 1335336)) (node (lf 12684992677) (lf 1794139) (lf 3547567) (lf 15772336214))) (node (node (lf 2751602697) (lf 8523341883) (lf 1585320401457348688) (lf 3424599)) (node (lf 5838675991) (lf 1925325) (lf 7449927759) (lf 3473791)) (node (lf 319523) (lf 5704933395) (lf 68727731888189) (lf 1597480)) (node (lf 11879702671) (lf 53332555817045) (lf 3522847) (lf 1925240)))) (node (node (node (lf 1089541) (lf 1532083) (lf 121510733455517) (lf 3309867)) (node (lf 6493974569610265067656) (lf 1614019) (lf 13060772241828601151522) (lf 3309923)) (node (lf 120407060603027) (lf 13758931085) (lf 202317387923504) (lf 327704)) (node (lf 15503581351) (lf 121510599237829) (lf 141304358887647) (lf 17046683700))) (node (node (lf 1105927) (lf 8254890043) (lf 69825498701915) (lf 3178821)) (node (lf 1220629) (lf 6912860231) (lf 131407277777063) (lf 3482023)) (node (lf 8117414157133615890572) (lf 14966989007) (lf 1126035161941164210) (lf 10469531676)) (node (lf 1532067) (lf 122609976631447) (lf 3162371) (lf 17047249022))) (node (node (lf 13355901063) (lf 68723570810909) (lf 140202833862875) (lf 3244363)) (node (lf 83418980732527781374738436) (lf 5436399625) (lf 2056427) (lf 3342715)) (node (lf 6509830169) (lf 6510223377) (lf 8389615675) (lf 14228414548)) (node (lf 15906218125) (lf 6241869851) (lf 3522833) (lf 126458870415456))) (node (node (lf 9664798852) (lf 17114325179) (lf 141302345490653) (lf 3359067)) (node (lf 14429642899) (lf 1794243) (lf 69826438291535) (lf 85771570872336)) (node (lf 1368227) (lf 14698586323) (lf 1711436586065559612) (lf 15435874344)) (node (lf 16040452239) (lf 68725718605853) (lf 3227941) (lf 17047576702))))) (node (node (node (node (lf 9518817198302440767492) (lf 3288719377) (lf 68725987057693) (lf 3309863)) (node (lf 95118293082253) (lf 1564849) (lf 141302345474257) (lf 3342685)) (node (lf 18143619768329) (lf 6241787981) (lf 131407143362735) (lf 116557896908816)) (node (lf 29139809902597) (lf 8043744303020015894674) (lf 1153060609606910172) (lf 17046683688))) (node (node (lf 4630683653) (lf 33538661720085) (lf 139103322218701) (lf 3424565)) (node (lf 1204243) (lf 5704884293) (lf 127558517031076) (lf 3178861)) (node (lf 1286173) (lf 1695823) (lf 811059) (lf 14362001432)) (node (lf 1333091880732508168) (lf 990910679573102740) (lf 9445881521099734106334) (lf 15033172035))) (node (node (lf 2617434119) (lf 94905178124558541550665754) (lf 69825498701903) (lf 3211591)) (node (lf 46732801122323) (lf 56630687948871) (lf 9076843046387410583718) (lf 3252619)) (node (lf 6375612439) (lf 13893165199) (lf 2023655) (lf 126454307012636)) (node (lf 7315267629) (lf 9076798002144061472918) (lf 3260675) (lf 15772319828))) (node (node (lf 1677795335) (lf 16980091067) (lf 140202699579599) (lf 3375445)) (node (lf 116558702747794) (lf 180325276221448) (lf 13429788191944845393964) (lf 3473789)) (node (lf 53328528744465) (lf 123159329751244) (lf 17114833147) (lf 1925283)) (node (lf 3288719375) (lf 16846135515) (lf 3424537) (lf 139653010145376)))) (node (node (node (lf 1597573) (lf 11879702673) (lf 105180088500219139439820828) (lf 3424553)) (node (lf 918828891648401540) (lf 2105505) (lf 9445746397716005191888) (lf 3440993)) (node (lf 1261025489527685140) (lf 7315628109) (lf 7449976881) (lf 9664552976)) (node (lf 94569074278532) (lf 46734814781461) (lf 1153060608667254972) (lf 14362001460))) (node (node (lf 11074084997) (lf 1387141674136010772) (lf 121510330736797) (lf 3522875)) (node (lf 3422740499) (lf 14295867589) (lf 61029808136231) (lf 3285391)) (node (lf 51131384569877) (lf 6375989319) (lf 2023651) (lf 1925144)) (node (lf 876591) (lf 1540282755446358086) (lf 9445881518900173848766) (lf 1925187))) (node (node (lf 10134560903) (lf 16845856923) (lf 6376087639) (lf 3408201)) (node (lf 29138736029701) (lf 118211393151111) (lf 893035) (lf 3449251)) (node (lf 6375858199) (lf 6510223439) (lf 3080313) (lf 138548935098396)) (node (lf 90673421238059478307602444) (lf 14564376788) (lf 3416479) (lf 123159664394326))) (node (node (lf 2751537157) (lf 16980091037) (lf 53332690051153) (lf 3539285)) (node (lf 1677910035) (lf 1695949) (lf 1135037413930401964) (lf 3383707)) (node (lf 15100813469) (lf 1728595) (lf 17114816699) (lf 17046986878)) (node (lf 7449468967) (lf 14967070875) (lf 3244315) (lf 138553901154406)))) (node (node (node (lf 1335443) (lf 3959857203) (lf 139103322218715) (lf 3195179)) (node (lf 113261375774854) (lf 581699) (lf 9445746397715736690848) (lf 3539297)) (node (lf 1269787) (lf 14027432077) (lf 202317522370608) (lf 10469212184)) (node (lf 56627600613383) (lf 1531270608053633044) (lf 1720444884832075838) (lf 1925172))) (node (node (lf 13221666949) (lf 1531963) (lf 8265136760400524181660) (lf 3244351)) (node (lf 10403111059) (lf 954875284410613892) (lf 1612349146650951718) (lf 3408241)) (node (lf 8117414157133615939732) (lf 7449731087) (lf 2056371) (lf 10940022812)) (node (lf 1925293) (lf 122610110881991) (lf 17249067233) (lf 16912449603))) (node (node (lf 11208351879) (lf 68723570860061) (lf 8523604055) (lf 3539273)) (node (lf 46732801187861) (lf 1035945575395639430) (lf 1941739) (lf 3187075)) (node (lf 2214830105) (lf 663629) (lf 2056315) (lf 1335348)) (node (lf 11611185293) (lf 6376104027) (lf 3383707) (lf 14362280022))) (node (node (lf 2751668233) (lf 8523341871) (lf 1585320401457348640) (lf 3473751)) (node (lf 47830433718279) (lf 1695939) (lf 7449927727) (lf 3506559)) (node (lf 417827) (lf 6107619411) (lf 68726792364093) (lf 14227767336)) (node (lf 12819226791) (lf 68725987057755) (lf 3244321) (lf 16912449643)))) (node (node (node (lf 1409359877) (lf 1466515) (lf 139103053766813) (lf 3326251)) (node (lf 7674566190327676371080) (lf 1630403) (lf 1892579) (lf 3342691)) (node (lf 120409073885339) (lf 15906611405) (lf 1007715) (lf 426008)) (node (lf 15503515783) (lf 990910679573217476) (lf 141304358887615) (lf 14227767363))) (node (node (lf 1543577607) (lf 4228341811) (lf 6510338139) (lf 3227973)) (node (lf 15944596496403) (lf 5302181895) (lf 128108608413863) (lf 3506545)) (node (lf 2214813719) (lf 16040730831) (lf 17114783975) (lf 13087506460)) (node (lf 1053944579064430754) (lf 9076798002144061571270) (lf 3187075) (lf 117661971955796))) (node (node (lf 13356032135) (lf 68723570745373) (lf 123710025162959) (lf 3260747)) (node (lf 83418980840616371454885892) (lf 5436383241) (lf 1941613) (lf 3375485)) (node (lf 6509830161) (lf 663569) (lf 8523833435) (lf 14362632278)) (node (lf 8707709976289488437388) (lf 6376087635) (lf 3178773) (lf 15033262176))) (node (node (lf 9887797112474236461060) (lf 1564847) (lf 123710025179345) (lf 3391835)) (node (lf 14429642887) (lf 1925339) (lf 69826438291503) (lf 10939924496)) (node (lf 1466531) (lf 14295916691) (lf 14020088513050138345532) (lf 876584)) (node (lf 8781505959783715618958) (lf 53332555767885) (lf 3309861) (lf 16912449656))))) (node (node (node (node (lf 1106053) (lf 26941055115281) (lf 68725718556749) (lf 3326247)) (node (lf 112710479126669) (lf 2105535) (lf 123709890896033) (lf 3318163)) (node (lf 18143619751945) (lf 7315529805) (lf 140203773255855) (lf 117657408552976)) (node (lf 10773096719422698307588) (lf 1744981) (lf 1153060609606910140) (lf 548916))) (node (node (lf 4630814725) (lf 1387141674136125476) (lf 123709890863261) (lf 3506485)) (node (lf 1543675923) (lf 5167947781) (lf 129757540286628) (lf 3309933)) (node (lf 33537319477269) (lf 5436465223) (lf 679987) (lf 15033171992)) (node (lf 1333091880732491784) (lf 1761367) (lf 9445881521099734106302) (lf 15033983072))) (node (node (lf 4764917767) (lf 12819341499) (lf 6510338127) (lf 3227975)) (node (lf 15944596496389) (lf 56630687883271) (lf 9076870067985174806694) (lf 3375481)) (node (lf 6375858209) (lf 16040845519) (lf 2023639) (lf 10469859356)) (node (lf 4094009381) (lf 9076798001593970114710) (lf 3293443) (lf 14228062292))) (node (node (lf 2751537159) (lf 139100906021021) (lf 1008928926708973774) (lf 3391829)) (node (lf 116558232961156) (lf 647245) (lf 16980484301) (lf 3506557)) (node (lf 10625756950164750401552) (lf 114912791199888) (lf 16980599003) (lf 983075)) (node (lf 7449485359) (lf 14832853147) (lf 3473689) (lf 15435915366)))) (node (node (node (lf 1204359) (lf 11879686289) (lf 105181121531399715726917660) (lf 3457321)) (node (lf 918828892453732493) (lf 1153025970829394080) (lf 8302034753247350751392) (lf 3473761)) (node (lf 1261021641035644936) (lf 14027432133) (lf 7449747505) (lf 15771762704)) (node (lf 1368103) (lf 51132995510293) (lf 2089087) (lf 15033172020))) (node (node (lf 10000375941) (lf 1564823) (lf 139103053717661) (lf 3178813)) (node (lf 5570224147) (lf 117111747289221) (lf 1612349146651181126) (lf 3309935)) (node (lf 85837127663781805736280084) (lf 7449731143) (lf 2023635) (lf 983064)) (node (lf 10994736881380318609442) (lf 1540282755446358038) (lf 9408965512754617893054) (lf 1597547))) (node (node (lf 11208302727) (lf 1548349) (lf 8523604059) (lf 3424585)) (node (lf 46730922074117) (lf 127008023044231) (lf 909419) (lf 3473785)) (node (lf 10551816850932691550222) (lf 663631) (lf 3080313) (lf 139648446742556)) (node (lf 11879686309) (lf 15034163414) (lf 3449251) (lf 126458199326806))) (node (node (lf 22541666230281) (lf 139100905906333) (lf 53332690051105) (lf 3359063)) (node (lf 47830433718291) (lf 1679555) (lf 1957999) (lf 3408255)) (node (lf 15100813457) (lf 5839167571) (lf 9372081034554964132026) (lf 426024)) (node (lf 7449600047) (lf 9224371956933029675162) (lf 3326235) (lf 139653412798566)))) (node (node (node (lf 1597587) (lf 3557187603) (lf 123709890977949) (lf 3244331)) (node (lf 1187857) (lf 680003) (lf 9445746396616225063072) (lf 3162467)) (node (lf 10404369013426366930962) (lf 14832738501) (lf 1657385143260282928) (lf 286744)) (node (lf 10846892702916925472774) (lf 1531274456545656852) (lf 1720444884831944766) (lf 983092))) (node (node (lf 13221798021) (lf 4228358203) (lf 1826911) (lf 3350935)) (node (lf 12013723795) (lf 1630279) (lf 13208364209366475784230) (lf 3441009)) (node (lf 8117414157133615939724) (lf 100949364644900102929432590) (lf 1859795) (lf 10469310492)) (node (lf 1532079) (lf 122610110881943) (lf 17249050849) (lf 16913031292))) (node (node (lf 13355835527) (lf 33538661785629) (lf 8523604047) (lf 3162443)) (node (lf 46732801122309) (lf 5436399685) (lf 1958123) (lf 3219847)) (node (lf 6509830173) (lf 6510223437) (lf 8523849851) (lf 1335363)) (node (lf 15906218149) (lf 6241869907) (lf 3244301) (lf 138552827412566))) (node (node (lf 9195012228) (lf 1432213954964701230) (lf 1585320401457250336) (lf 3490135)) (node (lf 5838659603) (lf 1794255) (lf 8523735119) (lf 3539327)) (node (lf 811043) (lf 5839151123) (lf 1711436586065690716) (lf 14362001448)) (node (lf 16040452263) (lf 68725718605909) (lf 3326241) (lf 16913358972)))) (node (node (node (lf 2483101701) (lf 33538661834789) (lf 123709890928845) (lf 3522861)) (node (lf 7674638256168252850316) (lf 1728707) (lf 15906709701) (lf 3359079)) (node (lf 120409073868947) (lf 14832738445) (lf 1007699) (lf 548888)) (node (lf 26940786663433) (lf 990910679573217428) (lf 140204578824415) (lf 14228676692))) (node (node (lf 2617319431) (lf 4228341787) (lf 53332690001999) (lf 3293509)) (node (lf 29138736029715) (lf 6912925767) (lf 131407143297191) (lf 3539313)) (node (lf 6375612443) (lf 14027448463) (lf 17114783959) (lf 116558702215196)) (node (lf 1417261) (lf 8191327264458147414166) (lf 3195139) (lf 123159530176596))) (node (node (lf 7305658333200028598407) (lf 11658617006051033448476) (lf 140202833862871) (lf 3293515)) (node (lf 117108525670547) (lf 180325276237892) (lf 8389501005) (lf 3391869)) (node (lf 18143888220177) (lf 6510223377) (lf 8523833403) (lf 15033720928)) (node (lf 1433647) (lf 8255135771) (lf 3277077) (lf 15772418144))) (node (node (lf 9887797121271134789636) (lf 2089151) (lf 123710025179297) (lf 3178845)) (node (lf 117657878806662) (lf 1053962173398220994) (lf 110621361574202983892762670) (lf 9664004112)) (node (lf 1859747) (lf 14698602707) (lf 1711436585126035516) (lf 1925160)) (node (lf 1450033) (lf 68725987057749) (lf 3326245) (lf 17046683768))))) (node (node (node (node (lf 1204357) (lf 3288703017) (lf 68725718556701) (lf 3375401)) (node (lf 112711552868493) (lf 2105533) (lf 141302345441489) (lf 3375457)) (node (lf 10330320810210796666888) (lf 6241755205) (lf 1076488969238724782) (lf 123154966773776)) (node (lf 10773132750418740527108) (lf 51132995625029) (lf 1153060609606779068) (lf 1597492))) (node (node (lf 9463472261) (lf 1387141674136125460) (lf 139103322218653) (lf 3522869)) (node (lf 3422724115) (lf 5704818693) (lf 129757942939812) (lf 3342701)) (node (lf 51129505521685) (lf 6376005711) (lf 1666398938913718322) (lf 15435874328)) (node (lf 385069) (lf 52232641470535) (lf 9445881521099733975230) (lf 15435874371))) (node (node (lf 4765048839) (lf 12685107355) (lf 8523620447) (lf 3342663)) (node (lf 29139004497941) (lf 98531217821735768159698950) (lf 1908966) (lf 3408249)) (node (lf 4228079639) (lf 16040714383) (lf 3080313) (lf 15771861020)) (node (lf 7315234853) (lf 123709622509781) (lf 3326211) (lf 138552693194836))) (node (node (lf 22541666164741) (lf 12684992669) (lf 1144037465621479630) (lf 3424597)) (node (lf 116558702747780) (lf 876635) (lf 16980484269) (lf 3539325)) (node (lf 10805813393) (lf 123159329751184) (lf 16980598971) (lf 1335416)) (node (lf 4228243495) (lf 14967070931) (lf 3490073) (lf 15772467302)))) (node (node (node (lf 1335431) (lf 97318457409680) (lf 105181121517887267174711324) (lf 3522857)) (node (lf 9961593105863934074886) (lf 1597507) (lf 9445746397716005191840) (lf 3490145)) (node (lf 1261025489527685128) (lf 14832771277) (lf 7315529777) (lf 9664659472)) (node (lf 25841275035655) (lf 1531274456545771588) (lf 69826438225983) (lf 15435874356))) (node (node (lf 11074117765) (lf 1368215) (lf 139103053652125) (lf 3277117)) (node (lf 10134659219) (lf 13758931077) (lf 1612349146651181094) (lf 3342703)) (node (lf 6936696433977169445004) (lf 5302181903) (lf 2056419) (lf 16912449560)) (node (lf 1433773) (lf 1540278906820018198) (lf 141304359002337) (lf 983107))) (node (node (lf 13355786375) (lf 33539064504349) (lf 69825364418639) (lf 3457353)) (node (lf 46732801155093) (lf 963883583311200390) (lf 876643) (lf 3506553)) (node (lf 10551960982613844508686) (lf 6510223439) (lf 3080313) (lf 327715)) (node (lf 15906250925) (lf 15034163412) (lf 3514795) (lf 14362173526))) (node (node (lf 1677860873) (lf 1564735) (lf 53332689952801) (lf 3408215)) (node (lf 1677910023) (lf 1794253) (lf 8523735143) (lf 3441023)) (node (lf 303139) (lf 6107603027) (lf 2072701) (lf 548904)) (node (lf 11879702695) (lf 1810525) (lf 3490077) (lf 983147)))) (node (node (node (lf 873787397950718084) (lf 11289668610479358230546) (lf 139103053766869) (lf 3260715)) (node (lf 82209907429028706310520840) (lf 811075) (lf 1859683) (lf 3228003)) (node (lf 102814874558611) (lf 15906480325) (lf 202317522141232) (lf 1335320)) (node (lf 10847144907794593103878) (lf 119311307530389) (lf 1720444884026638398) (lf 16912449588))) (node (node (lf 7231862348606289805445) (lf 4094124083) (lf 53332690034775) (lf 3547567)) (node (lf 12013756563) (lf 5839118407) (lf 131407277777095) (lf 3457393)) (node (lf 8117414155484147122316) (lf 14027448519) (lf 1728691) (lf 10469408796)) (node (lf 1925295) (lf 119311441649815) (lf 141304291885280) (lf 17046683715))) (node (node (lf 11208417415) (lf 68723570810925) (lf 123710025195735) (lf 3195211)) (node (lf 83417800140907063963435012) (lf 4765294601) (lf 1925347) (lf 3309947)) (node (lf 2214797329) (lf 794705) (lf 8389615707) (lf 1597603)) (node (lf 15906349229) (lf 8255152219) (lf 3244303) (lf 139652339056726))) (node (node (lf 9664798854) (lf 1564859) (lf 1585320401323032608) (lf 3539287)) (node (lf 5838659591) (lf 1925327) (lf 8523735087) (lf 9663873040)) (node (lf 1351843) (lf 14430150867) (lf 1711436586065690684) (lf 15033172008)) (node (lf 16040583343) (lf 51133398294557) (lf 3178789) (lf 17046683755)))) (node (node (node (lf 4630585349) (lf 33538661834773) (lf 139103322218709) (lf 3227955)) (node (lf 7674638256168252850312) (lf 1859779) (lf 129757943185604) (lf 3424615)) (node (lf 102265051635858) (lf 15906480269) (lf 1007667) (lf 1597464)) (node (lf 1333091880732508196) (lf 972894631594852500) (lf 140204578824383) (lf 14362001475))) (node (node (lf 4764803079) (lf 8254906427) (lf 69825498701911) (lf 3342661)) (node (lf 46730922074131) (lf 5839052807) (lf 9076870068535266394310) (lf 3359091)) (node (lf 2214780943) (lf 14966972615) (lf 2089207) (lf 117658213859356)) (node (lf 3288703013) (lf 9076798002144061571222) (lf 3227907) (lf 126458065109076))) (node (node (lf 1122313) (lf 11658900734477227884572) (lf 140202833862863) (lf 3342667)) (node (lf 117108525670533) (lf 180324605132808) (lf 8389500973) (lf 3416479)) (node (lf 53328528777241) (lf 123709085573265) (lf 8255135803) (lf 15436374118)) (node (lf 3288719399) (lf 104576584825608357357961242) (lf 3375385) (lf 15033368672))) (node (node (lf 86321394720901) (lf 17114325167) (lf 123709890961617) (lf 3277149)) (node (lf 18143619768341) (lf 1679437) (lf 140203773452495) (lf 9664102416)) (node (lf 1351717) (lf 14430134419) (lf 139105067180221) (lf 983080)) (node (lf 26941189333009) (lf 53332555767837) (lf 3211559) (lf 139654889193596))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xeaa2b0c4d10ac1 0xee42324801857a 0xee629b83e70462 0xf9e2f186cb0d15) (w 0xeb22f1c5550b29 0x14741c7480386da 0x9fc0dd48058aea 0x14742ca427984f2)) (q (w 0x20262d98494900f 0x177c2e9866d0761 0x2036220880b821e 0xec2407c3190115) (w 0x33c11348118882 0x14f423183ba9027 0x205e375866c902b 0x1a2440cc6df0db9))) (q (q (w 0x164a40ec5751037 0x14c42d1481f89de 0x91c09048218a5a 0x177a411c1310272) (w 0x209e1d68825902e 0x160a414c5250759 0xdb41c8482b8ac6 0x20be29e83be905b)) (q (w 0xf0a418c6eb0dd1 0x1aca1dec3bd0a5a 0x14442ba83c39032 0x20ce06382268d67) (w 0x1b12408c0f11021 0x20d62a586e90dd6 0x20de2b185b10b0d 0x149a41cc6eb0d0d)))) (q (q (q (w 0x188a35fc5d30d7e 0x16c43fe483b8d96 0x1ae4339483d8ff6 0x1b7c332483f8d42) (w 0x1734364854a9083 0x20e641c866c9087 0x199a422c6910d1d 0x14742c848478d96)) (q (w 0x1612425c3ab1093 0x136c2c4484d8ac6 0x1bac358484f87de 0x17be2e785ee8d63) (w 0x21462a585cf0d9d 0x1a1432e468f8d1e 0x214e0d682e90c32 0xcbe19783331095))) (q (q (w 0xcce0d685c90c35 0x186e31086df0d8d 0x6ea425c3770739 0x10b41ce48558ace) (w 0x216636f862090af 0x1ec63b387b1002d 0x1b1a42dc6910cd1 0x1bac34e485d9082)) (q (w 0x217e2ad85948d3b 0xe4a430c56507d9 0x18640d648638a4a 0x1ac635886e88c33) (w 0xfb2374c5970a2e 0x1b8208cc3810232 0x1b2c37043819076 0xc34188849e9077))))) (q (q (q (q (w 0x188436f860890cb 0x21a6292822690cf 0x1bbc338c6cb0ce1 0x1b2c326486b8756) (w 0xb84437c68b10db 0x158c2d1487188ea 0x21d603886f690e7 0x185443bc6c30b7d)) (q (w 0x18e415448798006 0x21ee17486550b76 0x127c25181d509d5 0x1ad4365860a90fb) (w 0x21fe1f783a08c17 0xba400188770cb1 0x100440e847090ef 0x206c2bc481d89ba))) (q (q (w 0x21f2440c4771037 0x10fc1d548838562 0x221e2238474910b 0x6ea444c0850135) (w 0x171a132c26504da 0x86429c426d8b92 0x172640b86da8b8f 0x15d233ac6910ce9)) (q (w 0x34c1c8488b8aaa 0xd5c23a488d87fe 0x17343708574911f 0x11da448c3910cce) (w 0x33c416489386ae 0x225e2b581ba912b 0x174e2e9866d1021 0x19b60ac80f11019)))) (q (q (q (w 0x17a2406c6910ca1 0x226608885e98ba2 0x1cda44dc35d08e9 0x211c370489d8192) (w 0x15e428e8390913f 0x17342e786e10cd2 0xa2e7c6230c4a 0xe422dfc5c10b7e)) (q (w 0x1b8429285cd0cce 0x17062e78579044e 0x188e11485250721 0xa32333c18d0341) (w 0x15d20f7c1f303de 0x174430741f38612 0x19a603982de8c1f 0x1cc450c35705c1))) (q (q (w 0x22960ac84769147 0x174431348a786ae 0x189e43c81ac8ba3 0x89a43cc86f08ed) (w 0x22a628f85cf8b9e 0x6b2455c35705b9 0x14742ba46158c2a 0x196417448ad8722)) (q (w 0x1ade35c86b68cb3 0x21e445048af8d1a 0x1b7c2f048b186ae 0x218c11448b38c42) (w 0x19962e586210cca 0x193a45ac0cf0451 0x22de2f2864f8d72 0x221a44ec0cf1139)))))) (q (q (q (q (q (w 0x1734345888782b2 0x1bc37e45cd8c9a 0x139c25048b980e6 0x22f628f85949177) (w 0xe3a45fc8410bc1 0x16e400148c187f6 0x1ae430645b98b76 0x442306c5e50b77)) (q (w 0xffc23948c380e6 0x231e13e85a4918b 0x225a464c0e90761 0x564087489789b2) (w 0x23362b185a49197 0x544467c0f10215 0xb3e14d82ce91a3 0xe722e9c5d30d0d))) (q (q (w 0xac425148d387de 0x235e065811091ab 0x15e202fc05f013d 0x1b7446cc2270a3e) (w 0x11d22e5c5cb0c42 0x43a310c3b11072 0x2f408546dd916e 0x236e15883a2916f)) (q (w 0xe82310c3570c41 0x1e0a46ec2270172 0x14e246fc775087e 0x1a4a470c37b0436) (w 0x189446c48999132 0x34c2e748d98dca 0xddc1df45cf84b2 0x92c124853891c7)))) (q (q (q (w 0x137c12b85768493 0x164435885128497 0xe8a358c4f70402 0x101c2e748e58542) (w 0x96420385c08b9f 0x23a603981a291cf 0xec2475c1510141 0x12b2476c2bd08a6)) (q (w 0x23c61d788ef8a42 0x1642479c35b05c1 0x101c1c848f589de 0x23e6041813891ef) (w 0xeea47dc5010375 0x115c1dd48fd88b6 0xdfc1e048ff86fa 0x1ec2480c54501f2))) (q (q (w 0x11742d3490381f2 0x1ff2482c54504fa 0x99c0dd490788a6 0xa84252490984c2) (w 0x24360e981389217 0x13ee27c84fb10a5 0x12b2487c6cb0d69 0x1ae435049118a36)) (q (w 0x1ae615a84c48d43 0x243c326491389da 0x1b2641d86c88c9b 0x155441dc5470af2) (w 0x245640b86c4921f 0x245e15e85470762 0x24662a389150759 0x20d42f1491b86da))))) (q (q (q (q (w 0x238e1e388e2923b 0xe42482c5b31209 0x129242ec54710ba 0x13bc3df491f89b6) (w 0x194642886509243 0x1312428c9150a8d 0x131426349238936 0x131429785a4924b)) (q (w 0xa8417149278a76 0x24ae1ad82e29253 0xef2136c26d0005 0x73c252492d88ba) (w 0x24c603882e2925f 0x12ca499c2090e21 0x19341704935857a 0x19361ad84ef0a2e))) (q (q (w 0x144a417c45d105d 0x154c2c4493789de 0x14c04c493989b6 0x1b2c34f404d809a) (w 0x1a7e1ad86f680a7 0x6ea365c41f0739 0x23da49dc26904c6 0x18dc2f8493d81a6)) (q (w 0x24fe2aa85928be3 0x160c4a0c52f0949 0x16a429485aa9287 0x16ae22985e28b53) (w 0x15b2018c031101d 0x1354283456d89b2 0xb4614d82d08a0f 0xaca1c1c29d0705)))) (q (q (q (w 0xa6c16942b38532 0x13ae26984ea85a7 0x138a0c5c1770315 0x5c40ca44e38996) (w 0x65e0b88196832b 0xaa20b9c173042d 0xa4c16342178522 0xb1e26684fc8553)) (q (w 0x61224cc4cf0931 0x5bc0c3418582de 0x13f607888ec830f 0x239a1dcc52d0771) (w 0x113c197452d81a6 0x13ee26684fa865f 0xa2e2c5c50005 0x170c00145bd8b7a))) (q (q (w 0x170e30881ac8007 0x6b2308c6130359 0x18740e541ad8c2e 0x5ce30f81728397) (w 0x90a309c6290485 0x195417442438c56 0x187632b82e88c2f 0xba230fc65b05d1)) (q (w 0x197c17446298cba 0xcd6330833485d3 0xf7a315c67907bd 0x1a5c24c43df8cf6) (w 0x195e34d84988cab 0x126232dc6990931 0x1b0429344998d2a 0x197636c85608a4f))))))) (q (q (q (q (q (q (w 0xcd22b0c6d70ac1 0x1bac31543358dd6 0x184e36f86128c57 0x149a1efc6df07bd) (w 0x1a442f345278dbe 0x176631b85d88bcf 0x90a0e5c6370395 0x1b4c32042438c6e)) (q (w 0x170e36985c28c6f 0x126230bc6d30c2d 0x1b542de44998da6 0x184636a86108b7b) (w 0x17e230ec6d50c39 0x1b0c30045f98d86 0x18ee361863a8c03 0x5ca320c6c30c89))) (q (q (w 0x1b0c32a41738d86 0xe35580028c8b 0x187a0d6c6ab0359 0x1a1431e461f8d56) (w 0x195634286808c7b 0x18a22e2c6850b89 0x18d42fe46298d0a 0x17b631a85ec8bfb)) (q (w 0x18c2302c6350c09 0x18d42fa46318c6a 0xbce17980168beb 0x5a14ec29d002d) (w 0x1eb400b42998532 0xa3e14780168c6b 0x5a14dc29b002d 0xbb400b429f853e)))) (q (q (q (w 0xbe617c801685db 0x5a32fc771002d 0x1ed400b46618f3a 0x19ee3dc80168cf3) (w 0x5a340c7a1002d 0x1c7c00b46858f52 0x1a563d280168d23 0x5a34bc787002d)) (q (w 0x1cec00b46998e02 0x5600a82fc802f 0xbf234dc75705f9 0x4417e400b8016) (w 0xbf63b1869a8023 0xa3a31ac7610c69 0x5f414f428f8eaa 0x195e0ba8656853f))) (q (q (w 0x126232dc1750cb5 0x5d4322449982ea 0x19163a8865e82eb 0x19e232fc7590cc1) (w 0x1dac33d46618ed2 0x19ee3ad86808cf3 0x1a42340c75f0d09 0x1d7434a46858e2e)) (q (w 0x1a563a986968d23 0x5a34bc6fb0d31 0x84c31340178e66 0x89c0c18699842a) (w 0x543d8469b8456 0x1aae3f8800b0022 0x89a261c5430985 0x1e3a30dc5490c36))))) (q (q (q (q (w 0xafc2df46c1857a 0x1b0e1d683b106ea 0x1462369c4ef0f1d 0x1b41ae81a50c16) (w 0xa841d0460b8412 0xdc41b788768dab 0x1b661ab82e28daf 0x1b7e08888bf0729)) (q (w 0xb8a375c3ff0192 0x218c11346fb90f2 0x2152380c8591082 0x1c7e2c58587039e) (w 0x189a2e0c8a90b81 0x169a313c1910326 0x82c0dd473b8ac6 0x10e442f4757841a))) (q (q (w 0xd3c1aa82e88ec7 0x11dc42785188ee3 0x1e7621d84728f0f 0x1e8626584cd0a25) (w 0x1c3a3d2c5e90d79 0x1ea63b387f10eae 0x138a03dc07b0395 0xe420e5c6290d4a)) (q (w 0x16ec36646a586de 0xfc41c745518aa2 0x1ed629e873a8f5b 0x42a3dcc3f10f39) (w 0x1aaa407c0bf01d6 0xc2ee484f88c2 0x177649c85908007 0x144242ac5b10e75)))) (q (q (q (w 0xd5423b485f89b6 0x21de138859490c7 0x18443cc0ef021d 0x132c26685109153) (w 0x239e039810e917f 0x1fca43fc0b910fd 0x23b626584d10aee 0x16b249cc62d04b9)) (q (w 0x15642bc494584fa 0x240a4a4c253128f 0x7942c9490381f6 0x7942cb494b83c2) (w 0x16c4426494d83c2 0x25460bf81a0929f 0x36a4a9c1c10af9 0x11425840038006))) (q (q (w 0x19c066811081b7 0xcac19884ac92ab 0x36e02180da92af 0x43c4acc5e90da1) (w 0x1cc0d0495b8a9a 0x2fc05d840e92bb 0x196430f85bf0cfe 0x257e29985868177)) (q (w 0x258626884cd0b21 0xe824b1c9590a9d 0x1cc170496586ee 0x25a60e0857692cf) (w 0xa4b5c34b05c1 0xd641714003814a 0x25be0cc823092db 0x2b605f80ad0721)))))) (q (q (q (q (q (w 0x25924a9c1c312a5 0x111c48e49718542 0x25d630681a492e7 0x203436749778222) (w 0x25c605c897092f3 0x164a4bdc26f0b29 0x1a84366497d8aba 0xc1440246a18a9a)) (q (w 0x4433d497f8602 0x26063e880150016 0x21be23a886f05c5 0xefa4c1c52f0b59) (w 0xf12481c5451206 0x193c171498586ee 0x5fc33349878bca 0x262641885948ccf))) (q (q (w 0x16fa4c5c07f0139 0x22a6454880f12aa 0x18a24c6c18f0345 0x19624c7c4430872) (w 0x1eb24c8c4430872 0x183408747ad86de 0xa8443749938346 0x265619b836290df)) (q (w 0xaa24cbc3fd08e5 0xad41e249998c86 0xf9c23a499b81d2 0x16424cfc111133b) (w 0x7dc28349919322 0x26861bf829c83ef 0x4e24d1c5550b21 0x1bc4b649a5810a)))) (q (q (q (w 0x255e4ab847492db 0x255c19483250959 0x269e347847292af 0x2724d4c2110d7d) (w 0x11d2013c09f004e 0x11841dd49ab888a 0x26be28e883a935b 0x1044057800b0535)) (q (w 0x1641cd839f083a 0x26ce05981209363 0x1b3a4dac35708e1 0x155435949b7908a) (w 0xaf432649b989de 0x11cc41c83ac8c9b 0x151c4db84749073 0x26f6273858a9377))) (q (q (w 0x26ea4dfc5b11199 0x205c40049bb86ae 0xd761ae85189383 0x12b248fc2a1123d) (w 0x11c24e1c4f10572 0x11044e2c547136e 0x27261bb83c0938f 0x272e135842d106d)) (q (w 0x16424e6c0cf0721 0x3cc13649cf89ea 0x196417486c301da 0xcbe197833493a3) (w 0x20c440b84f5056e 0x20fe41f84ac866b 0x24aa326c06f0c99 0x1a7447849d380de))))) (q (q (q (q (w 0x192417048f1902e 0x275e20f858a93ab 0x164a4ecc0fb1391 0xe424edc555106a) (w 0x14e21edc3d307b6 0xcc1ce49dd8936 0x57c37540338736 0x277e063810a8dd7)) (q (w 0xeba4f0c15b1135 0xd24246485190a2 0x2796044882293c7 0x16a24bcc97905bd) (w 0xa4c16f49e788be 0x7540c549e98522 0x27ae135858a83ab 0x16c44f6c26b0b0d))) (q (q (w 0x194632889e893df 0x10b42c449e980e6 0x158c134858493e3 0x1a8425649f389ce) (w 0xefc19f83c08d43 0xe7418a839e93eb 0x27e60ac847293ef 0x12424fdc4ed0959)) (q (w 0x10741d149fd82d6 0xeec02c83be93ff 0xa5406783929403 0x1bc0874a038522) (w 0x168c0fb85a6940b 0x281e108853883ef 0x276a504c2470b0d 0x7642754a0b89de)))) (q (q (q (w 0x218622b8860941b 0x16a24bcc9790a8d 0xa6a507c3390676 0x14c42c14a119402) (w 0x28560eb84ea9427 0x11ca50bc43508e9 0x9bc1184a198882 0x28761be83be9437)) (q (w 0x127a50fc5631209 0x14d40eac4a303aa 0xa5414988509443 0x288e2a2823090a3) (w 0x20aa512c41f0735 0x119a513c41f0b5e 0x18040cb4a2985de 0x74e0e9818a9457))) (q (q (w 0x197a4f4c9e90e39 0x1f0c008800b002a 0xefc16689a0945b 0x4c24d0c541077a) (w 0x12fa517c425010a 0xf4c1744a318a76 0x150c2e34a338616 0x28d601a818a8b8f)) (q (w 0x12b425881eb0329 0x15d418382dc946f 0x11d251cc4dd06a6 0x9b2081c2e10206) (w 0x1a1251dc0c301aa 0x1cac0058011002a 0x104c1be8860947b 0x75c12281ba90c3)))))))) (q (q (q (q (q (q (q (w 0x277a122c5870b06 0x1a6411349df82a6 0x14f41be89ac8d33 0xdb40788918935b) (w 0x290627484a4947f 0x141a521c1c70af9 0x892522c1f9068e 0x206442c82571486)) (q (w 0x291e22089ba9487 0x19b2524c9630215 0x2572336c073057a 0x1d942a8816f02e2) (w 0x5c64ac811082df 0x3a452447658a96 0x212642483ac92b3 0xb724aec06d0221))) (q (q (w 0xad44964a4b8612 0x13b421a85a8925b 0x293e16a8470949b 0x1d3a528c4ed0a21) (w 0x28620b7c71502de 0xfec431471582b2 0x218e29883a08e9f 0x27e2529c3390929)) (q (w 0x27e62a586cf108a 0x295629f827d137d 0xaca52bc0b9073d 0xf1c3654a59806a) (w 0xc6c2754a5b86ee 0x297e210884a94bb 0x26ea530c4210739 0xa5c32d4a63886a)))) (q (q (q (w 0x5d614b81748cb7 0x126232bc2970cad 0xc7c5064297852e 0x280e501871c8933) (w 0x27624f9c5b113e5 0x5a451749d98a8a 0x28be2658a32941b 0xcd20e5c4cb0395)) (q (w 0x1403c4335889e 0xbac1b3407780ee 0x1c073407986d2 0x10144bf40e381c6) (w 0xcd61a6833481cf 0xd9e1f883fb05d1 0x1b1a1b4c07310e9 0x162a43ac54d0e02))) (q (q (w 0x3b41d74317862e 0x23da4bfc2bd06ea 0x147c2928579113e 0x23de15e84ac913f) (w 0xeac16e836b0da9 0x1b3c40686c5102e 0x158c29f85388dab 0x2176290885c9467)) (q (w 0x11da532c0ed0759 0xeba4dbc547136e 0xdf41e24a67857a 0x7cc1c74a698a7a) (w 0x29ae40c8841080a 0x5bc2dc85db01ad 0x29b60df818681af 0x26ea1acc359136d))))) (q (q (q (q (w 0x135447d4a6f82aa 0x127a47dc53b098a 0x1a5a52ec39914ba 0x1c34008800b002a) (w 0x294e529848e94e3 0xe441ca82a70dad 0x29ce0b7857309ba 0x29d629e845d0789)) (q (w 0x29de0ef81eb0a2d 0x28924e7c51d139d 0x70c0e54a79878e 0xef253dc5110a2e) (w 0x164202bc05700b6 0x212202dc55b0892 0xeb253ec0f108a6 0x214a53fc0f10896))) (q (q (w 0x2a060b78449089e 0x2a409c2131025 0x160a541c36106be 0x14d41d04a8589ce) (w 0x11d41818472950f 0x13ee0b784fa9513 0x189a34dc16f0d35 0x5bc2dc462782de)) (q (w 0x16f60b785bc8b73 0x9b236bc16f0dad 0x5bc2df426d82de 0x17160b785c48b7f) (w 0xcca30cc16f0c31 0x5bc30a433382de 0x170e0b785c28c2b 0x6b2308c16f0c21)))) (q (q (q (w 0x5bc36141ad82de 0x214e0b788528d87 0x2ea454c16f1151 0x5bc00140bb82de) (w 0x27460b789d08007 0x28ea34cc16f0d31 0xf84232416f82de 0x2a2e1a588529477)) (q (w 0x19fa546c0dd0c89 0x171430c4a8f8c3e 0x2a4e16084b09523 0xba2047c08f029d) (w 0x48409b4a9582de 0x18543008194952f 0x2a661ab8516832b 0x5400580110d21))) (q (q (w 0x9b417446918fba 0xd2c15b82dc9537 0x269e0aa89a6953b 0xefa54fc9cb0e25) (w 0x2a861bf854501f2 0x160a18bc315062d 0x31c39e4aa38a66 0x7640eb8138954b)) (q (w 0x185c33e840a83b3 0x75c0e7828c954f 0x16441938510839f 0x1adc362883109ea) (w 0x5bc32b41d78d9a 0x16fa554c2bd057e 0x29406b4aab81de 0x2ab61518a9a81af)))))) (q (q (q (q (q (w 0xeb2557c18d0d71 0x188a558c45301e2 0x1b4436385d11082 0x134c26c85849567) (w 0x127c52c84a0956b 0x296626b84d305e2 0x13544b38aaf11d1 0x5d432c4ab789ae)) (q (w 0x2aee0ab81109573 0x1a4240fc555103d 0x5fc4854abd888e 0x20340d282e31217) (w 0x153436886cf0c1e 0x43a55fc4d709a6 0x15440d24ac182ae 0x2b16067810c9587))) (q (q (w 0x1642563c5e90219 0x2b262778555088e 0x135426c853f0b49 0x2b360c889349597) (w 0x296625484c714b1 0x135c26984c70941 0xd542df8990959f 0x145c0c980c10a3e)) (q (w 0x1adc0cf822b044a 0x1b3430785d11062 0x1a442a486d10d8a 0x1e4c0c5841f0032) (w 0x9ac2c1824d0e8e 0xbc426c81b3156a 0x134c26482fb05ee 0x13bc0bf877d0f56)))) (q (q (q (w 0x1b144188ac89323 0x12442638a5c9593 0x145c21a83490926 0x1b3441886b70b22) (w 0x6cc0b685490d8a 0x1fd42aa87f109ae 0x2b26564854894bb 0x26443fa8a5d0d22)) (q (w 0x2b3c56587f909de 0xbc40fe87f114b2 0x12a414182fb05ee 0xa240db81b3041e) (w 0x6de26f88528367 0x83e30d80c70e8d 0x14e2141c2bd05b9 0x135c26c83770a8a))) (q (q (w 0x1ad642186b49323 0x24a2421c53b0b49 0x1cc55f4a5980e6 0x8c415a88c894bb) (w 0xb7a464c543098a 0x134c03981a51216 0xad4485c77d09ae 0x135c26a81fd098a)) (q (w 0x1b3c40686d10c1e 0xbec51e87f10a9e 0x1f9c2a182f105ee 0x23a43be41b38366) (w 0x183c0fe81b3031a 0x28f43f8854f0da2 0x6ce17882f705f6 0xbc62508a35093d))))) (q (q (q (q (w 0x149a17bc3750a4d 0x14ec4df42fb82ea 0x28d61c887c2937f 0x29e255fc4210921) (w 0xddc0194a7986ee 0x7b44294acb883e 0x84c10a8626959f 0x2b4e136864695a3)) (q (w 0x2b562ab83f50ae9 0x69256bc0f11015 0xccc3574ad980e6 0x2b6e27988528d5f) (w 0xec256ec5550aed 0x40e1ab82bd0206 0x180e51b85c50c05 0x23da51bc17f0455))) (q (q (w 0x214a56fc8010a42 0x10fc2384ae1846a 0x23d2572c35715c7 0x14c47b486b90d6) (w 0x23d443586ef0a42 0xb42435c2bd09de 0x9ac1074ae780aa 0x231a107c7f1049a)) (q (w 0x231e26a84d90a7e 0x892574c0bd1535 0x19041544aeb8426 0x110c27c859095db) (w 0x2bc6011800295df 0x2bce136863f042d 0x2bd61b984490755 0x11da351c5c30d45)))) (q (q (q (w 0x2bde1a882e3060e 0x131243ac0cf10e9 0x2bee15a8af98a86 0x28d255bc541156d) (w 0x31c2c183ef083e 0x9ac10787470a4a 0x13642da8793156a 0x9c44294a3589a6)) (q (w 0x1eac26483f5156b 0x297652e87f095fb 0x13dc2aa8afd0af1 0x71456c4aff89ea) (w 0x1eac26483f510a6 0x1cc0864b018606 0x242a582c1431607 0x1f9c474818d15f6))) (q (q (w 0x203430784d709aa 0x1fc42a786d10d9e 0x207a485c72b0efa 0x242c57dc8f5028a) (w 0x1fd42aa86c51062 0x153c3638841146a 0x242e39587f10fba 0x15dc1fa840515c1)) (q (w 0x164427a850b0aea 0x1fc43d584c9123a 0xcac4b34b078aaa 0x137420285749613) (w 0x6840c68af89617 0xad415084a502fe 0x1f9c039896705c6 0x183c26b84d309aa))))))) (q (q (q (q (q (q (w 0x153c36886cf101a 0x20c457d872b0fe2 0x28d43fa85550d8a 0x1f742a786c71082) (w 0x2be63be872b0fe2 0x14344ed81450b21 0x1b14418890b15f2 0x210451a87f50aaa)) (q (w 0x1fc43ee854f0d8e 0x206457f490b8e56 0x1fd42aa8591123a 0x20c43638841146a) (w 0x1fc4395854f0d8a 0x8d4454861495f3 0x1eac26484df15f2 0x164427b891d0bd2))) (q (q (w 0x210451a87f50aaa 0x1b1441886d10d8e 0x2be63f8872b0a9e 0x15dc28c82351601) (w 0x2be257dc72b0aea 0x13dc27a8afb09ba 0x2064307891d0b22 0x1b3435b86c51062)) (q (w 0x210451a87f50aaa 0x1fc42a786d10d8e 0x22a432c4af98e56 0x18b4067825c9153) (w 0x132442985c307b6 0x1134454425d8f56 0x17a4454c7ab0992 0x1fc4395854f0da2)))) (q (q (q (w 0xf6a57dc7dd15f2 0x1324429825d0192 0x13d428b425d8f56 0x2c2c57d4aff864e) (w 0x1adc40c8af915fe 0x28d43fa85550d9a 0x1f742a786c71082 0x297257cc72b0fe2)) (q (w 0xa57dc72b0a12 0x10c010812b0446 0x1cc0878111034a 0x2bec2ba857711d2) (w 0x183c2f487ab0b22 0x155436288311032 0x1b1c4208a350fea 0x1df43f8854f0da2))) (q (q (w 0x31c0c340038e56 0x1cc08881a50042 0xf4c5178aa70bfa 0x214a580c7ab0992) (w 0x1eac2648b0b889a 0x2c340f388e8961b 0x276c580890f046a 0x17a426f84dd15f6)) (q (w 0x210451a87f50c1e 0xc57f86d10d8e 0x1adc3ee890b15f2 0x1df4395854f0d9a) (w 0x96c4294b018fe2 0x13dc1818aa704a6 0x15dc289851907a6 0xc57f8b010aea))))) (q (q (q (q (w 0x20643d584c915f2 0x1fd42aa86cd0d6e 0x153c3638841146a 0x1cac3be87f10fba) (w 0x2bf448740039216 0x8d412e4af98fe2 0x13744ed845515f2 0x81c1008b070a16)) (q (w 0x20c44208a350fea 0x153c36388190d8a 0x22a212ec7f10e56 0x9740eb8575080a) (w 0x20c440c85e9160e 0x28d43fa85550d8a 0x153c36886c71082 0x81c100872b0fe2))) (q (q (w 0xf4c55a425d8fba 0x8043d584c9121e 0x16444ed84dd040e 0x1fd42aa80030a16) (w 0x1f743638841146a 0x1cac2a786c51062 0x2c2a454c7f10efa 0x1eac26488a9046a)) (q (w 0x164426e82070402 0x276c36288310aaa 0x28d43fa80030a16 0x1f742a786c71082) (w 0x2c243f8872b0efa 0x20c4285850f0b22 0x1554367880d0d8a 0x1b1c4208a350fea)))) (q (q (q (w 0x1cac3f887dd0a9e 0x2642454c77d0006 0x29fc3e881751352 0x15d4362881707aa) (w 0x20642bb82350c2a 0x210451a87f50aaa 0x1cac3f8854f0d8e 0x1cc17149918992)) (q (w 0x264431483071353 0x164411a850d0c32 0x1eac264891d11ea 0x1b3c40686c51062) (w 0x15d40eb82070402 0x1fd42aa88190aee 0x153c3638841146a 0x2646395877d0fe2))) (q (q (w 0x13244298253154d 0xc0c4d44ab58f56 0x26441e98ab5060e 0x22a40eb85750aee) (w 0x804103825d0f86 0x1fd42aa890b0006 0x210440c880d146a 0x1df42a786c70d9e)) (q (w 0xe3ee87f10e56 0xfbc4da846f14b9 0x57c3a3826b0b12 0x1b3c42284d309b2) (w 0x9763f8872b0a9e 0x1622237c1e70345 0x22a61f7874704d6 0x26dc13583ff0e8d)))))) (q (q (q (q (q (w 0xd5c3f884d90f0e 0x1adc367884504ba 0x1fc43fa854f0d9a 0x1cac0ac800284bb) (w 0x153c367884508ea 0x1e4a3c3c7f10006 0x242e2368395019e 0xc24485830b136d)) (q (w 0x1e1c21c844314f6 0x1eac12e850b0a1e 0x1b3435b86c71082 0x1df439580030a9e) (w 0x9ac4f8425d8fe2 0x134c26c815f0e8e 0x147c10787928f0f 0xfbc28485890b22))) (q (q (w 0x134c26c847308ea 0x242e39587f50f0e 0x145c2778ab70fcd 0x1b3c40686d10c1e) (w 0x1cac2a786cd0d6e 0x10fc3e883570fe2 0x20c436788451216 0x1f0c3f8854f0d8a)) (q (w 0x1e4c11d820e9323 0xc2c2c4885312fa 0x142c287847707de 0x110c4c88201040e) (w 0x1f0c3c3890b0872 0x134c26484d904ba 0x211436288310f56 0x1cac001854f0d9e)))) (q (q (q (w 0x83e3fa87f10efa 0x1b3435b83570a31 0x214a12ec7f10a9e 0x14342c8855b0aba) (w 0x1eac2648355069e 0x11c40af88a886ab 0x134c26c835508ea 0x1b3c42286c51062)) (q (w 0x1fd43f8872b0a9e 0x97612e82070402 0xa8426286670949 0x1cc4b389a9056a) (w 0x144427787e70a82 0x183c26b84d309aa 0x1adc367880d0da2 0x1fc4395854f0d9a))) (q (q (w 0x83c223825c86ab 0x26d2107c77d0006 0x1b3c42283fd088e 0x142c57d425d8a9e) (w 0x153c36288310b22 0x134e22385550fe2 0x182c14681670e19 0x9bc11a8853038a)) (q (w 0x1eac264891d0d62 0x16342b785b70366 0x10041f981d708d2 0x100c3a38577049a) (w 0x1b1c40c84d30aea 0x1fc42aa872b0a9e 0x11ac1aa87d08367 0x134c2ba81b3087e))))) (q (q (q (q (w 0x1b1c40c820f0aaa 0x1fc43be80030a9e 0x6ce2d988c68007 0x83e2ab83d30ae9) (w 0x1f7400181b30ff1 0x21140ac888e8367 0x1cac1aac54f0d9e 0x9b2264c7f10366)) (q (w 0x2512076c0ed01e6 0x10d422087d10a7a 0x1fe426a84d90992 0x682001c1b30006) (w 0x9442bb41b38306 0x134e42984c98ab2 0x185226ac3f31515 0x70442944d789ee))) (q (q (w 0x16de2aa88f489b3 0x70e28b81c30a21 0x16fa305c3fb10a5 0x84c3094667857e) (w 0x1c361e5848e8c27 0x13742ba83030a21 0x1b3435b86c71032 0x1d1e2d985a88e57)) (q (w 0x16aa3bec36d14d5 0x109c4f5478784de 0x37c46d47938b6a 0x23d428d84ae8f57) (w 0xfcc42947c389de 0x1f760aa88c48fa3 0x14623f3c3ff134d 0x3542df47f18392)))) (q (q (q (w 0x184079810c8feb 0x223e02381a28ff3 0x246c1d5804501ad 0x1534362881706da) (w 0x3c452440d78e3a 0x23162d7873a9153 0x223a463c3d70d7d 0x3b413683af00c2)) (q (w 0x236e2ab883a911f 0x6840d281df032d 0x251603681a49217 0xebc4c8c0470341) (w 0x15da4d3c0f300c2 0x69c0cb49f18ab2 0x242c53681870346 0x69e0788b02830f))) (q (q (w 0x269a51ac1fd0519 0x17f4447826d14da 0x15862b086be911f 0x17142ff85fb030d) (w 0x12343ed49a78b7a 0x68453681a294bb 0xebc16b810c94db 0x3c453dc36d0726)) (q (w 0x18ba545c6d10bd2 0xba20d6c25f035a 0xd24193815114ba 0x1cc4b383cb0222) (w 0x10d41d283a901da 0x205c1c28a7b0522 0xe4c18383ef07b6 0x1b442f4836d0722))))))))) (q (q (q (q (q (q (q (q (w 0x203436286c71082 0x18be51f854d0d9e 0x113c2aa877d05d1 0x109c386477d8892) (w 0xba2386c16b0b6a 0x154c2288a7f14d6 0x16cc13e853f0b4e 0x1c343cb877d0f32)) (q (w 0xe141d28435113a 0x183c3628817111e 0x1e441b680bf0da2 0x15343638a3f0f0a) (w 0x18be31780cf0f1a 0xcc42ff84ad1215 0x6940ef88530c22 0x50c08646118342))) (q (q (w 0x33403389550efb 0x1b442f48a3f0c5e 0x110451f462f8a9a 0x7bc118462f8c5e) (w 0x161c14685290e3e 0x2a2a0f7c0030b6a 0x1db406786c5102e 0x153436388410c5e)) (q (w 0x17dc30081868c5f 0x61a447c6170cb2 0xa5c32b85f70c0a 0x1afc1eb888e830f) (w 0x61e4d380ab030e 0x223e15382b71535 0xdb42a689c10d89 0xa9c15b8186934f)))) (q (q (q (w 0x1b4430786c506da 0xb5c02283070a9a 0x1b1440b83ab134e 0x61e48d836d0a9a) (w 0x61a4d3c0f50b71 0xe441c9862f0e3a 0xdb42a686c71082 0x214a0c3c62f0e52)) (q (w 0x18524e0c2c30322 0x8e435f4a2b9456 0x27be2b189ee8473 0x28fe00d80210349) (w 0x297626884cf0d7d 0x144253dc5ff1215 0x29b2545c325065a 0x185255ac5c50bf6))) (q (q (w 0xaf44854ab783fe 0x132c44587f295f3 0x6040e0822a95f7 0x21de2ae887695fb) (w 0x2bfe57e894d0c29 0x1654196855b05d1 0xb5c0d24b018b2e 0x2c0413986150302)) (q (w 0x183c57fc87715fe 0xc1c41886d10ba2 0x1b1c42083910726 0xeac022826d0b7e) (w 0xdb42a686c5102e 0x242a583c71d1236 0x77c30a860111ea 0x68428f82130382))))) (q (q (q (q (w 0x7c114822b034a 0x18bc38d4b098306 0x9b42df8afe9617 0x1b442e8860f0e3a) (w 0x205c1d580451062 0xc1c394891b0d8a 0x21041b683910726 0x7ba57fc54d0d8e)) (q (w 0x2c2457f495f92be 0x1b442e8860f01ea 0x205c1d580451062 0xe4c394891b0d8a) (w 0x1534363884106da 0x154c4bd81ee95ff 0x1c5c2da85870a66 0x1c4c213826b02d6))) (q (q (w 0x3a43178aff01a6 0x246c2a686c51062 0x2be616b8af892f7 0x18bc392897b1615) (w 0x2bfe07a891a92f7 0x2c2626689a30fe5 0x27044d183f704bd 0x1804316890b0956)) (q (w 0x77c57e86150b86 0x8ac0d081a50426 0x183c0c1801f0452 0x11441886d10ba2) (w 0x246c36288170756 0xdb41c88393060e 0x12ae2a686c71082 0x1c742558aff160d)))) (q (q (q (w 0x153436288311612 0x19641fa83de95ff 0x268c5358147065a 0x16fc3978555123a) (w 0x1c7457f80d50186 0x205c1d580450d8e 0x20c4584891b06da 0x25ec585854d0d8a)) (q (w 0x1804485497b8c5e 0x27060d086151382 0x2c04192814108e9 0x21dc10389c094d7) (w 0xe3c3d6894d07f6 0x6c0118021147e 0x183c38e87dd01ae 0x211436388410da2))) (q (q (w 0x11441889610d9e 0x151c36288170756 0x18bc0c3891b06da 0x8d42ca402192f6) (w 0x18c412f40238aba 0x8c1fe896106ce 0x2c1c10a8227056e 0x174438e81830302)) (q (w 0x223440b83ab0da2 0x1b1c420836d0722 0x151c362883112c2 0x8542558b0681af) (w 0x174438e80d70452 0x1b1441889610da2 0x29ac1b340d78a8e 0x2c02255c96107f6)))))) (q (q (q (q (q (w 0x11cc23881410602 0x35c0b784ab071e 0x211436388410e3a 0x11441889610d9e) (w 0x151c36288170756 0x18bc010891b06da 0x7ac28a402192f6 0x2be206bc2010346)) (q (w 0x18520f5c5bd0bfe 0x1afc271821301ae 0xb5432d83d707ea 0xb5c35382bd111e) (w 0x60413685bf0b8a 0xc1c38e836d0306 0xe4c30781ea8957 0xeac02286c71082))) (q (q (w 0x246c1b686c5102e 0x97a0f5c54d0da2 0x270431683f707ea 0x69457e81df0b86) (w 0x84c0f5801f0342 0x1c7425582290456 0x1adc36885d10c1e 0xe441c983070d9a)) (q (w 0xeac02286c71082 0xdb42a686c5102e 0xadc30b41eb9236 0x97e183840d0cfa) (w 0xfde15b82bd1571 0xc1c12f85710d7e 0xfdc314856084bf 0x3d40f544ab856e)))) (q (q (q (w 0x18bc0c387291236 0x7ae29f8230830f 0x158629f827d1199 0x18b610382010c29) (w 0x18c620283f50cb1 0x2ada3eec27d03d5 0x5940474205840a 0x28fe1288aea92f7)) (q (w 0xc0c171807112f5 0x90420681a9047e 0x6a634183d70cba 0x7a60f381e9029d) (w 0x67c0f181e1029d 0x8fe2f8860f03d2 0x17c411f8275011d 0x23c1ec8114811f))) (q (q (w 0x884485807102ca 0x18c40d486bf0426 0x183c15b82bd1552 0xdb440b83ab0be2) (w 0x17ac2eb863302de 0x16f42ff85bf0be6 0x34c394871d01aa 0x5940a7408f871a)) (q (w 0x53e10281e303c2 0x7a40b2813f012d 0x203404786d0812f 0xeac02280a50d9e) (w 0xdb42a386c5102e 0x25c0d1408f9236 0xf742af8615029e 0x604110807d0d7e))))) (q (q (q (q (w 0x2aa41518af9111e 0x34c1b682d705aa 0x17fc2df85f30baa 0x29402280d50b7a) (w 0x183c047838f0e3a 0x210436885d90be2 0x205c1d587290d8e 0x246c1b685470d8a)) (q (w 0x1f60c380210c5e 0xaf41748605032d 0x1f4585408f856e 0x25e2c084a480fb) (w 0x89a09fca4f071d 0x223c10a84ab0472 0x5bc1c9836d07ee 0xdb41f883fb06ce))) (q (q (w 0x1c74394813f056e 0x1b3c42286d10ba2 0xeac02286c71082 0x153436288171236) (w 0xff409f414f86da 0x21143638841029e 0x1b1440b83ab0d9e 0x84317836d0a9a)) (q (w 0x250a010cb0b00fa 0x109c3a2407d946e 0xafc447413f8fb6 0x3dc0b7414f8546) (w 0xa8c0a782e9075e 0x114422580c306da 0xebc01f8990829f 0xba40b7818781ee)))) (q (q (q (w 0x6a61b684510896 0x1294017c02f03a5 0x14fc13e885483c7 0x81607b83ae83d3) (w 0x1cea11cc5b50fc5 0x53a11fc53f04fa 0x16c411c414f8e3a 0x8e411f87308473)) (q (w 0x18bc22084350e5e 0x954115423f8042 0x114c11f42418302 0x1144174423f8042) (w 0x854136872904eb 0x3d413643d78e3a 0x97c1d7845105d2 0x24f41eb8a5d044e))) (q (q (w 0xf6c1c8840507fa 0x1b1440b88410726 0x153436885d10d8e 0x68a1ebc36d0e3a) (w 0x1941ecc18f0402 0x15bc47643dd90a6 0xebc01d82e087ef 0xf74195840d864e)) (q (w 0x1c74109821d07ee 0xf721fbc1870302 0x89c128825f081a 0x61c0c083f714ba) (w 0x24f4367880d07ae 0xf6c1c8840507fa 0x1b1440b88410726 0x183c2e886c71032))))))) (q (q (q (q (q (q (w 0xdb438e854d0da2 0x1ca44e0861084bf 0x148c109825703be 0x8a411581a1034a) (w 0x97c0008183003e 0xe441c983db080a 0x1b442e8860f0e3a 0x1b1c42086c50d3a)) (q (w 0x6a20efc36d0a9a 0xe342bd84cb0612 0x1c74110821f0a3e 0x101438e81a884bf) (w 0x97c1c788ed0353 0x1b443078221043e 0x15bc36288171032 0xdb42a686c71082))) (q (q (w 0x205c0a7425f83be 0x169a0a7c36d14ba 0x53a184c53f04fa 0x77c2a686c504be) (w 0x53e3178021047e 0x5be38e816f04e9 0x9d615f806505bd 0x7fc0f081650299)) (q (w 0x1afc2ac8853022a 0xb1402081a302ea 0x3dc1d7803f008e 0xba42fa85ed102e) (w 0x1c743188a5d0e3a 0x297436885f10c1e 0xff41b6854d0d8a 0x5bc228840507a6)))) (q (q (q (w 0xf4c20281a90302 0x97c52e814f071e 0x8431781df0186 0x1b1440b86d10c1e) (w 0x1b1c420823f127a 0x86585836d0a9a 0x9e2020c2bf0409 0xc0dd41158006)) (q (w 0x53e0018882829b 0x21f20b2c00304c9 0xc484416f8006 0x6ee001893a8353) (w 0x1c7a005c0030015 0xc3ab41df8006 0x460018010840b 0x26c200ac0030029))) (q (q (w 0xc122423f8006 0xe0018a82848b 0x144428c81e5058d 0xb1c100851883cb) (w 0x2c34a425f8a22 0x9e62e1893884cb 0x86010862f0e31 0x99600a801104c9)) (q (w 0x19121ebca4310a5 0x8921edc00b002a 0x33c3c642258a3e 0x8942bc43dd8e4a) (w 0xfde15f83ae844b 0x227438980d30e35 0x12ae0a98a48881b 0x157e2d382810489))))) (q (q (q (q (w 0x12aa2bdc0f113bd 0x4400b44ab81e2 0x162a2c0c00b002a 0x155c1ef45d783a2) (w 0xf6e00883da8bb3 0x1d3213bc2770299 0x13cc28b45eb87fe 0x17c605786948bdb)) (q (w 0x2ab213bc27b04ed 0x33413645f3854e 0x13dc2c940cd817e 0xebc01d82de8beb) (w 0x20343628817057e 0x13dc28946058d9e 0x18be18182dc8c23 0x18ce3a480c90e59))) (q (q (w 0x19760f681c904f1 0x1a0e1af83610d55 0x275238fc1591071 0x24423abc335056e) (w 0x139c0a6483989de 0x21f62d788cc90ab 0x19da308c94b0c21 0x13740db4883958e)) (q (w 0x10542128014836f 0x24260fe864c911f 0x1cda38fc4410e3d 0x261c087491184d6) (w 0x116422f86aa9237 0x24ee1f084329273 0x24f6209842304c9 0x1c024bdc829044d)))) (q (q (q (w 0xfd44294987804a 0x146c41f4991880a 0x20fe43582bd1002 0x1a8e271855d0d45) (w 0x2a6a4d8c1570e1d 0x1f7a162c2c50586 0x15bc41e85b5087e 0x104c21186aa9383)) (q (w 0x114c0f487fc93ab 0x13bc41f4a37886a 0x14444578474907f 0xcfc19b8490915f) (w 0x293e038892a9487 0x169c535c9f30229 0x16941a2873a9507 0x16fc3164aa98ac6))) (q (q (w 0xf9c0b1895c955b 0x200a1f3c1631136 0x180431648039106 0x145244dc90b034a) (w 0x220c533495d89da 0x25d64ba810c9107 0x200e07884531005 0x200a148c2910be5)) (q (w 0x1a6a2f9c0cf00e6 0x3c444148038482 0x2ade2f48b029107 0x432563c34f0175) (w 0x7440c548b39166 0xc6c1f086aa95d7 0x14040dd884d106e 0x45439d89bf1552)))))) (q (q (q (q (q (w 0x1cee29d876713e6 0x11c257cc0210e59 0x14044df434f869e 0x1f0a4dfca6b0376) (w 0x21323e1c69d1062 0x11043ef4afd89ca 0x2c060ee880295ff 0x1dfc57c85f30f29)) (q (w 0x220c3f445f38042 0x33c1b680730e76 0x20f43fe877f0f2a 0x842f98af90ade) (w 0x1cee45e82288be7 0x220e17881cd0941 0x2152466c5071199 0x10bc2c148558ace))) (q (q (w 0x14bc1784af989ca 0x18408742f18b06 0x161c42a858a9607 0x2aa4466416582ca) (w 0x23360c688e890ab 0x175e27385d71175 0x228245dc003004d 0x20c44b04b0780ca)) (q (w 0x2c2e21381649613 0x48256dc4f115b5 0x11845344b0d87d6 0x2b2e1e38aca94d3) (w 0x29fa36bc2950dad 0x111c4f04a7f86e6 0x227e203889e93c3 0xb120dbc4cb036d)))) (q (q (q (w 0x133456d42c58526 0x12ae06384aa95b7 0x23a3abc34d0ead 0x3c438f408f857e) (w 0x23e149808e8e3f 0x2a6a539c4cb14e5 0x8c254dc35300d6 0xb7a294c5290a66)) (q (w 0xb1a54dc2dd1536 0x216439d42c78d5e 0x1cee0c182288d5f 0x182430388310d5d) (w 0x1c6406487348d5f 0x2c460678790961f 0x161a589c30d0565 0xf40cb4b158a5e))) (q (q (w 0x3741bd8856807b 0x2c661f78892962f 0x226a58dc27d1551 0x7a43984187830e) (w 0x27aa58ec435087e 0x26fc41b49eb885a 0x1cc1ab899e963f 0x1104396877f133f)) (q (w 0x77a590c72d02b2 0x250a0efc28d0416 0x1464150817f09b6 0x8241ad8a4f12ee) (w 0x9340ef497780e6 0xeb4403822704de 0x5b422980f11052 0x2c7c3fe89770e1e))))) (q (q (q (q (w 0x20c440b88590ece 0x179435b864f0bbe 0x1f7c20f85b50bc2 0x1e5446785f30f8a) (w 0x9ec0ef48cf8efe 0x1d24135816512ef 0x1d9c0ab81530e1e 0x5443ef85b5083e)) (q (w 0x2c8446785f30f8a 0x1cc44c41658e5a 0x233e03987649133 0x592527cb010375) (w 0x8a2454c1591152 0x8c244dc89b0426 0x9dc0cc8b018422 0x93413481bb044e))) (q (q (w 0x6640a64b218a86 0x9bc11884e71647 0x14cc2a985670b2a 0x150c38b85870b16) (w 0x2c9e58e89ba964b 0x10b4594c1550e25 0x2c8458e8b251657 0x2c962f987210e2e)) (q (w 0x2c6c20b84291479 0x2c943988837165b 0x2c842f987210a86 0x2cac3904b258e2e) (w 0x244c4424b2b8be6 0x66c0a088070b2e 0xf343d58b170d0a 0x150c23483a50936)))) (q (q (q (w 0x1cc458e85f30e42 0x2c942d88b2b1652 0x174438d80e9164e 0x1b1441888170da2) (w 0x221645481650a96 0x21244038023159d 0xfbc1928b1f0e62 0x1c742398a8908ea)) (q (w 0xeb41b987290e2e 0x13b40fe8a989227 0x8bc11684c5051a 0x54424d8543164a) (w 0x7b43618614845b 0x1cc442488070046 0x934489822d0b62 0x8a411381810306))) (q (q (w 0xeb41d88829056a 0x211435b8b1d110a 0x1b342e888171062 0x152c36886c50d9e) (w 0x1c7438d87190e52 0x242a116c1651152 0x183c44d48498306 0x37c09c48858ba2)) (q (w 0x69c3b9489b80fe 0x17cc2a586d10bd2 0x139415584a49153 0x17a40d387769227) (w 0x594116854b0da2 0x201c13781de959f 0x1bf439a83ad04d6 0x42c0ab815308a6)))))))) (q (q (q (q (q (q (q (w 0x1d4458f878301e2 0x205c36885e9034e 0x107c2a586c51062 0x22a456788d10b6a) (w 0x5942a586d10bd2 0x140c22988c89153 0x9dc0a68a3d0332 0x159c2b284e709ca)) (q (w 0x275c58a85870a66 0x1c5c58f87310b6a 0x17cc3908725083e 0x14941fb88028a07) (w 0x89c38980e903ba 0x9341358b210376 0x1b142e888170a06 0x1c5c394854b0da2))) (q (q (w 0x22a438e871b0e32 0x235a0b2c165045a 0x29fc4e8422d8bd2 0x105c214858087ef) (w 0x22a621f89ba8a07 0x1cf2464c3ef0e29 0x89a468c41f084e 0x95430c4acf842a)) (q (w 0x84c1134b1d849e 0x2c9606e86949643 0xbc2593c41f163d 0x26a41ed45d78bae) (w 0x4e41a4808b06be 0x107c4eb84e70922 0x4400a82989657 0x2cbe15882ab05fa)))) (q (q (q (w 0x2142598c43f06a9 0xa541d548518202 0xafc40542938526 0xd4c52c429580c6) (w 0xdac1b986590742 0x3c452cc3ad0d86 0x234419a8b3388a6 0x1cd43a087450e72)) (q (w 0x203436288170be6 0x12fa59ac54b0d9e 0x1274595833f068a 0xf340b58b2f0562) (w 0xe8442b82a1062e 0x161c58a85310aca 0x2cd4135842d13d6 0x152c367880d074a))) (q (q (w 0x32c06380b90a86 0x16f453d434582ca 0x3fc1f78a58893b 0x2e44dd833515ca) (w 0x20c421f8961102e 0x32c06387350e72 0x1b3c422880d0d8a 0xf3442b44bf8a96)) (q (w 0x10b42c385310e73 0x2e41d284bf04d6 0xd160b2834508d2 0xc7c51683cb14a5) (w 0x1c34099813907d6 0x9ac468816b0f26 0x2cc43de43eb8e7a 0x17cc1d2834507d6))))) (q (q (q (q (w 0xd160b280c70172 0xc4386c27703bd 0xc6135813903b2 0x215c018816b0799) (w 0x27ac2c385310742 0x1f143a4826b085a 0x17cc1d283450ece 0xd160b280c70172)) (q (w 0x114c53e84f514b1 0x1d04216877701e2 0x17cc3de87a30fb6 0x59406580c70172) (w 0x20c440b83450b6a 0x152c367880d0d8a 0xa8408282e293d7 0xf341d189bb06ae))) (q (q (w 0x1b3c40683a50172 0x16d4216843f0a96 0x18e410b44bf897e 0xafc4d485b9060e) (w 0x32c451835715ca 0x1b3c422880d017a 0x12fc3cd87730a96 0xd140b285f313d6)) (q (w 0xeb41b58738897f 0x205c2f987c5074a 0x1b641e688e48e73 0x1ce432488e580e6) (w 0x1f7c216877f01e2 0x12fc3e287491382 0xe9406383450b6a 0xd160b280b90be6)))) (q (q (q (w 0xa5225fc0f31605 0x1d5c599429581e6 0x1e443c4841f00e6 0x1ce63b685f30f0a) (w 0x1e34220815f1375 0x1b3c40b880d0e72 0x2e4062854b0d8a 0x3161a2879502ca)) (q (w 0x218a39cc1590f19 0x5ac3c985870062 0xc6216826b0b6a 0x203401888e50f19) (w 0x10b43b6854b0d9e 0x2e41d280c50e6e 0x17cc3a9878902ca 0x1d02062c3450f2a))) (q (q (w 0xd163a68733164e 0x272c3f1876b0061 0x31c06280b9068a 0x16bc1f5434582ca) (w 0xe941a287c90f7a 0x31c06280b90be6 0x28bc0f2434582ca 0x9b41d688930d52)) (q (w 0x181408081050b7a 0xdac15086d9153a 0xd5c1e688570746 0x2f406580b9074a) (w 0x1b1440b842d08d2 0x1adc3678845101a 0x1edc3a6854b0d9a 0x31c06284a90ffa)))))) (q (q (q (q (q (w 0x2c7a080c34502ca 0x211446480c70e66 0x31c3a4854b0d9e 0x5941a281011396) (w 0x2a2401f8ac68203 0x29fc38a810f08ea 0x3c40ac84411022 0x1b3c2f48817108a)) (q (w 0x1f142a586d10d8a 0x15bc080879b0f82 0xd140b280cb0be6 0x7964ce810e8203) (w 0x564220807306ae 0x2c9c3c4434581e2 0x3143cc87530be6 0x26ec3ca40c58202))) (q (q (w 0x1e34220815907d7 0xeb2062c101018a 0x362302c44906e6 0x36638e85b90bb6) (w 0x146428b84e109ad 0x135e32c862d06a6 0x3de2df80f70d85 0x1ca438e84d70e31)) (q (w 0x6040cf44e1866a 0x17fc0cb87190c5a 0x10427b85bd0c2a 0x3dc270837300b6) (w 0xc438980d10182 0x205c41886b710ee 0x1b4436286cd0c1e 0x59405c84a90a8e)))) (q (q (q (w 0x1c6c39487170e3a 0x31422985f30e42 0x1cb439280c50e62 0x6c06c4041818a) (w 0xa8448c86d9014a 0xe741d182bf06d6 0x2b941f781270daa 0x1534367880d108a)) (q (w 0xe941ab89bb079a 0x11a439687210172 0x5943988041087e 0x2c7a020c0c50be6) (w 0x14ec38b85b1165a 0x3142f987210082 0x31629f8b1a8183 0x25ea068ca6b1551))) (q (q (w 0x17842ef8859102e 0x3c406389df02cb 0x5960b2810a832f 0x138606380f31005) (w 0x14e22edc06f0e1d 0x5ec0be82fd06f2 0xa7407083a08dab 0xbf400a800b0022)) (q (w 0x27b2399c4e5165e 0x1b741704919885a 0x31c018874c8dbb 0x1fe4401497b8172) (w 0x31c36885e90ba2 0x114c0cb47f98a9a 0x27062558724933b 0x27ae20b84290d21))))) (q (q (q (q (w 0x281213fc27f13cd 0x13b456f4a0582ba 0x1f640f48561086a 0x1a7440b875d163e) (w 0x1f8c4f5854d0d8a 0x23c24f5c7e3018a 0x12ac39a4a2f949a 0x1ccc22c81e8949b)) (q (w 0x296620f89cb144e 0x1d343cc81dd0ff1 0x161c48c824d0376 0x1dac3db87f7083e) (w 0x9fe282827e8ff3 0x4340a880e903dd 0x138408641ef8222 0x153436885e90ba2))) (q (q (w 0x1d343cc81dd018e 0x1fdc126826b0376 0x7ba270c76b0f6e 0x1b442f4827712f6) (w 0x14cc3b587990a9a 0x1cc27089d709ce 0x1e0c398841f0ff2 0x138605780e083df)) (q (w 0x2cbc3998a131449 0xbf414e4505883e 0x1eac2988af90022 0x2cbc2828a25162e) (w 0x2e40864505883e 0x9ac552861a8ff3 0x1c54594497b849a 0x5543a6471588e6)))) (q (q (q (w 0xf601e819e93af 0x153c36788451431 0x284e1ab8510833f 0x1b3435b856109da) (w 0x158641584db0a9e 0x15862b0826b13ad 0x10b40aa80c50a05 0x158421689d70a07)) (q (w 0x5540cf4561948e 0x272c41b873507de 0x140c2c34a198f06 0x161c1f7819f0ac6) (w 0x1c420cfc5610ac6 0x139c386893306ba 0xd763b5858b09b6 0x5441ae842d13ad))) (q (q (w 0x291c2a586cd0d6e 0x67e2b08a19033e 0x9ac0aa81590e25 0x20fa1aec19f1152) (w 0x67a281c86b0a3a 0x77c38445619152 0x1c9c3af826f02c6 0x161c2a988f50b2a)) (q (w 0x10b438a416382a2 0x1634020816307de 0x1b3c422843f1062 0xd740cf854f0d8a) (w 0x58e4f580418ac2 0x1c920cfc4c705e1 0x9ac3a0878d133a 0xd76020824d02c6))))))) (q (q (q (q (q (q (w 0x3043ec845311e9 0xd7402085870aa6 0x1044e0416382c6 0x58a1aec0410f1a) (w 0x10b42a486c51062 0x106020835d0e82 0x3de36180f501ed 0x3b20b1ca8f081d)) (q (w 0x19c46b435d80ce 0x103e4b087f680cf 0x131a2b0c0c10ef1 0x5fc25284a70936) (w 0x14640d282a109b6 0x1c610480711262 0x1b0e43b80f709ad 0x1582384c5b90c71))) (q (q (w 0xe9438c88df0206 0x211440686c5102e 0x3043f645618d9e 0x1b1440b87310206) (w 0x40e3678845101a 0x2882386c0c10e4d 0x3043a184c70f56 0x1c344d482a10736)) (q (w 0x11c41f781030a06 0xd5c3678845101a 0xf3402085b10ac2 0x2392081c469074a) (w 0x228c21683a90ff2 0x10fc398874d00e6 0x16c42b081550206 0x1b442f48a470082)))) (q (q (q (w 0xe942a786cf101a 0x3dc32c410388d2 0xb7400f82168ac3 0xc2c0b1471185c2) (w 0x32c05e826c8e2b 0x19a615e86688ff3 0x8e441fc4530a05 0x40c3ec81030082)) (q (w 0x40e4e58a4c8083 0x1c6408184fd0f05 0x1db42a386c5102e 0x31452c41038ef2) (w 0x21ac41f81ee90d7 0x43406586c283df 0x114c03980f114fe 0x205c41886b70e1a))) (q (q (w 0x1b1436683350bd2 0x21ac2a787ed0da2 0x7bc3d387e50f1e 0x1042da81030082) (w 0x64c0128af28083 0x259c47481a506a6 0xaf44bf80730cd2 0x7be15089428207)) (q (w 0x2992361c0c71491 0x25fc301486b86ea 0x54c0874603857a 0x8244a248a981e2) (w 0x23964c486c491bf 0x233a020c0c10081 0x3c4086493182a6 0x205c34e86029267))))) (q (q (q (q (w 0x12f41a085068c07 0x14c429483c503ea 0x12f629f85a70b52 0x7a4146824d11d9) (w 0x1c2c22e85b302da 0x9f41ab835b0fb6 0x1adc3d088bf03fa 0x153c36386cd1032)) (q (w 0x22fa3d0c7cf0fee 0x1e843f748ed86ae 0x1b2636485488f43 0x4400580150c69) (w 0x9162d78244928b 0x16be1bb83c70775 0x1d141bb83c710ad 0x2e406780c70f82))) (q (q (w 0xf14074810c90af 0xb6c25687e50592 0xe44288836b05aa 0x210434e86b7072a) (w 0x1b1c36286cd0bd2 0x1334265854d0da2 0x1fbc0648545099e 0xfbc09f841f0f82)) (q (w 0x1ad4288413f88d2 0x12441a487ef0d6b 0x16d426684cb027e 0x1c2c1ad86b4827f) (w 0x132c09f87ef02da 0x4fe3e78729099a 0x33c039877d119d 0xf1c3c8877b0f82)))) (q (q (q (w 0xd6c385816d091a 0x268c28883ef0692 0x206441886b715f6 0x1b1c36286cd0bd2) (w 0x133426585470da2 0x1ca409f87ef0fe6 0x254209fc7cf0f42 0x12ec3bd84a300e6)) (q (w 0x8c40c684b50fca 0xef41df82b50a6e 0x12d62a284cf099a 0x42c0b580b90271) (w 0x3ec31a81450112 0xabc31a408981d2 0x14d411884b500ae 0x151404483bf0a6e))) (q (q (w 0x42a02bc26f1542 0x22607481451622 0x22450e80571289 0x9341f784070e8a) (w 0x20c42bb8afb1346 0x17a430788190d3a 0x276c36886c70d8a 0x133426884cb0a96)) (q (w 0x15e3f987ef0a8a 0x239c36281451611 0x276a044c77b0a9a 0x1eac3a244b5899a) (w 0x15dc57d825907de 0x2242f088190f22 0x28040748635096a 0x15c3e0837711c6)))))) (q (q (q (q (q (w 0x1fbc2a284d10996 0x42a02bcaa10fe6 0x33c044c1450296 0x268c3c88729096b) (w 0x1b4436285e91062 0x1e84266854b13b6 0x15c1e387c10fe6 0x1f3c3d087290fde)) (q (w 0x2242074057827e 0x1b142f488310b26 0x1e4442b854b0da2 0x1ca42c684cd09a2) (w 0x1fbc02b87cf0f42 0x1fbc41a896080af 0x12ee597839a827f 0x4fa268c8351345))) (q (q (w 0x15e3d08057086a 0x20c42c68447081d 0x12b209fc54b0d8a 0x1f6a267c4cf099a) (w 0x4fe3d08057027e 0xe4229ac0cf133d 0x33c08546b590d2 0x4fe09f87ee8efb)) (q (w 0x47a3d0c4970941 0x5b41b247ab8372 0x123c24582ef05ea 0x3c436148358826) (w 0x1b0e39087bb0e7a 0x2034087899b05c1 0x215e36886cf0bd2 0xba407580ef04d9)))) (q (q (q (w 0x2516255873c90d3 0x25460bd817d0a71 0x1cc439384ef0a21 0x25fe039876c92c3) (w 0x1cdc0a989898eca 0x1eae00987aa9337 0x15944ceca09023d 0x9dc4b7814c9383)) (q (w 0xf141688a8512df 0x34059811d016e 0xbd40b587ab1382 0x15942a288610826) (w 0x2ce2da845706fa 0x47405b896f05a1 0x257a05bc2f5001a 0x9dc05b811f048e))) (q (q (w 0x15942a283b7150a 0x104c2da8861106a 0x3e44ce40b788ae 0x21842b280b7078a) (w 0x115c209837d0a8a 0x16d42b289ed0b6a 0x15142b289510826 0x1e2a059c0b306fa)) (q (w 0x1c8205bc7890be6 0x17cc02080b7128a 0x47e22c8308823b 0x91e02085f30cbd) (w 0x17442c3824d149d 0x15343b286d100c2 0x1e2c063879f0eb6 0x104c39187d302a6))))) (q (q (q (w 0x16d43ba856500ae 0xdf6059873f0166 0x1fa43fe8a370a05 0x1594060811f076f) (w 0xdf408e837d0b6a 0x159420989ed0166 0x1043ca40b38b6a 0x12ac3e2437d8f12)) (q (w 0xdf439088d10827 0x9ac209873c8acb 0x1c841be85650b0e 0x3141db44138b6a) (w 0x107c48c85830e66 0x2cc06084130082 0x131c2eb43b78b6a 0x107c2da852f0afe))) (q (q (w 0xa34484870e8827 0x1fa43fe827703be 0x104c2c584e70e5a 0x3042b18041083e) (w 0x193438144138b6a 0x159614681fd040a 0x12ac2b2826b0e79 0x20c4490859304de)) (w 0xdf43df85490d8a 0x104c39087c90f8a 0x158c2a985b50182 0x1bec3b70ace))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1013429776952729733),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(16,8120885333),(17,1720444882952626235),(19,7674638256168252850309),(23,1351821),(24,9335065928322052759700),(25,990910679573217413),(30,732949363068038787095003955209),(32,139102516093015),(38,6494006103054195196039),(41,3449191),(43,15100371030),(45,1720444884026613847),(47,7674638256168252850185),(51,10330415394599735599109),(56,13578280981661097467921),(59,1179785),(60,15034097808),(61,589413590835612635616317265528719797256196),(62,6247616059698094550004262144221204),(68,1261060126694121492),(71,32039855025575894637199399),(75,9335070436322008604836),(86,12544200348019135275027),(89,16980386011),(91,139102583947316),(93,168797668150216573936684183442075429158916),(96,16980435031),(98,140754603188431),(102,15089819494548301324294),(104,9445881522749001293986),(107,111232096363470263503101960),(108,25388475337673277540712452),(109,1612345298024325127),(113,14228357269),(115,14021056788617746849869),(118,15089828501747556081668),(123,14648255077280830210052),(128,1139537705156648985),(129,56831150183046787621448813448203149337),(138,140200551743650),(140,9224371956933029240979),(142,1139528363938881623),(143,1153061709118447835),(159,876630),(166,102266259734690),(167,9298203972522273767557),(177,2515281262251981731506388558430236),(178,232759023736076107084845989908),(183,1135034664614461636),(184,1697874653382606856),(185,1787960941393371154),(186,26643054691),(194,1315075283132653572),(195,56830500675521953608086827419430060040),(197,11544076420),(202,32038674249289998237229062),(203,3468379732013882777625),(207,9445872506202824081580),(211,1261055727171215380),(212,103915527094429),(214,37480611392548597035008028),(217,10920711204958843764741),(219,37782953658532082238308398),(221,139100905914530),(225,202317522141229),(229,37480722203628425615786028),(231,1153051809486839968),(233,11074117764),(234,127558517031044),(235,1697926886695206991),(236,8744747577974843482260),(239,633901772789628505770020831377),(241,129757540286605),(242,29319919473846178935914504),(244,17114833118),(245,1148522370530853014),(247,9445872506202152534085),(249,14020088513049064480837),(251,77380661420849021262217422),(258,102266460979345),(263,1711436585126060123),(267,1459212463857246212),(274,114859316620739711664037924),(278,15975119076206586167301),(284,141304223744096),(287,4564077015301645584507787325751447),(288,11363433064927097757716),(289,130870721258093759498174490),(290,631425893818020033223885963426),(291,9334710100518767632471),(292,1108009767241474203),(293,1711436586065240109),(302,572025880273756245),(303,911234490275600572310266429481),(306,119860593524788),(310,1842008532686258180),(314,1477228511097069575),(315,12819202210),(316,32038784983802034472189980),(319,1153061707440578735),(321,1477237308465479748),(327,80273342496835),(328,32039855016569794759639046),(329,188022797295683),(330,423386195876323335),(331,26106183779),(332,887298196832829572),(333,896305396087570564),(334,950348591616016516),(335,124804368744580),(340,12027736550504854511622),(345,116561924366468),(354,262474421489161483201370275844),(355,311994441502579288907440308268),(359,117661570228358),(360,126457663250566),(361,126458200121478),(372,15053020595190753755202),(374,923326993851793540),(376,9445872506202958299308),(377,932334193106534532),(379,15385134050510213890067),(380,986377388634980484),(381,15386372553602887204914),(382,119860593524899),(388,140754603163870),(395,1153060606586691772),(407,68629144009654251201440942259461283910),(409,1842030525603495980),(410,227057674674255),(418,53332152754201),(423,1585320401457348687),(426,66526963810329),(428,544988887400054801),(430,123615875086324775648419849),(435,123314344747336099095494722),(436,9664012297),(446,9335065900284371460180),(448,3121461),(449,981902380739747986),(476,8265145763751085457574),(478,999917878962077846),(481,3121521),(491,4649875532691232542928384145858649373337337902),(492,1333091330976448519),(493,119860593524776),(494,123151745458197),(495,126035018123768025208995866),(499,3579091711206292094993),(501,53332622606368),(507,6936846556150166631343406427873284),(518,10469679125),(519,210023767433310),(567,10920756244804012417032),(588,16913375373),(590,6003845802397697481859374094794756),(597,544983387224645657),(602,10330604569975421575193),(605,8117549295912521187534),(606,9445881505704490549398),(607,10330568516987066195975),(609,1044962122311188646),(612,1711436585125765173),(615,196819762864198),(616,572025880273862750),(617,517249969098023311461261407400700556984364),(618,20771337609745775726571586984662646828),(619,8032745365302281415640391833042985),(620,2150158270771006118243477641109550),(624,85772041625732),(625,1639378441399271468),(629,138554371571884),(637,314470321470415540720478142508),(638,1540300898461999129),(641,69825901346903),(642,77380587521267341637361870),(643,131407076245678),(659,1878068121400131634),(660,138001461330070),(662,563017029335293981),(666,29319919496375723018682393),(680,2433145),(687,633902378470293669816945049762),(688,6936846556150277352341345514569732),(694,1144052860663316666),(701,1261055727976554521),(704,981897982155915292),(724,1153061708313116862),(725,1720444885033214014),(727,9076811516241478590662),(731,1720444885033345118),(732,1751936540138848260),(733,3481897),(734,1769950938648330244),(735,1787965337157812228),(736,4612100396326377136148),(737,1751958533056086060),(738,1823994134176776196),(739,1126026915603955899),(740,3121495),(741,15385147558008749203476),(742,1481754102903472153),(743,562996686222671901),(744,3547445),(745,1589824000614776857),(748,126035128804232467466305562),(749,79172890468361),(750,945862662689535294306750668894),(753,1720444885033271358),(755,3514649),(756,3547417),(757,9371648620262064889941),(758,1657381293090275375),(759,3514653),(760,680125466342883380),(761,16979255381),(762,1720444884831682607),(764,3252517),(766,3350821),(768,3252519),(769,8376890211578125284713651559776260),(770,1540300897656692758),(773,17614238568165740802326436309092384812),(774,2433305),(775,3547433),(776,14094969866804146307119),(777,126035017979635242799374362),(778,1783483730447679532),(779,14352044320389790793794),(780,1819512527466643500),(781,544968543817842708),(782,14499618272979467206722),(783,14794766178158820032578),(784,3579091736498079531030),(785,102770058275970783453151252),(787,2150190453584585897409895756611588),(788,14942340130748496445506),(789,124826092304153396034289690),(790,1783483730447704105),(791,1477231810236170308),(792,119688268305299409180672066),(793,85769960726549),(794,80273342496875),(795,3187015),(797,3252549),(798,3318085),(800,3252551),(802,80273342496808),(807,3481929),(808,8120721416),(810,3318109),(811,27381252195),(812,14610298737421724516418),(813,27112816739),(814,274855635860932423614562992156),(815,954843394345042004),(816,1134987379439861884),(818,15384967400829044949012),(819,14647106646730057334788),(820,12101528030948404568089),(822,463924093771915289),(824,3449175),(826,3514711),(828,1143994578694602878),(829,963850593599782998),(832,1035908187637710950),(833,1013429776952729720),(834,80273342496792),(839,2891897),(840,1008926177124515936),(842,80273342496820),(843,657604719426961424),(844,51177427936563469212387987540404125700),(845,51177427936563469212387987541813526534),(846,3383655),(847,9664339992),(848,544996034964373574),(849,314474251217284636099943448620),(850,1531274456948449300),(853,119860593524856),(855,89767428002753391838396436),(856,4686022493256701829161),(857,4612235518062315143248),(858,102770058275970783923052564),(859,3481969),(860,9076870067985174544455),(863,1860053722890649650),(864,126449676247092),(865,64685353471497981657522208),(868,3121273),(869,9335065929974743187604),(873,126452360929332),(874,9224480039474923405475),(875,32039670540121858879045636),(876,180326417072136),(878,2951794321361308139528),(879,27808430103891370167140360),(884,4685968442363652587568),(885,3579051193653321211912),(893,3579082725450399875080),(896,15384967400829514850324),(900,1463706163987136516),(902,139095066730520),(904,12102523324817591599174),(906,2515288693821337065024921461604380),(911,436899747228958745),(917,1697925787183595597),(921,76473302838228012712444060),(924,123148792242201),(925,11363433067675876753413),(931,1148548761964495038),(935,1585320400853245984),(939,69824827482120),(945,1720444883154198590),(946,544953148775759880),(952,15053020599039849799746),(958,10330559516384881221654),(963,1720480069539831895),(969,139104060448925),(974,1585320401323122720),(976,129757942677603),(978,3023129),(980,102266460635152),(982,1531277205727518788),(984,80273342496888),(986,9445881522747390746814),(988,1585320401255964704),(993,1860056472005361702),(1000,20771337609745775615891122542405337132),(1006,140199679279254),(1011,544988887534706717),(1016,1657368647431487533),(1018,119989023840511190087385094),(1020,15089733919008555704326),(1024,1540287703718486098),(1025,51177427936563469212387985891740778502),(1026,114860497212369227316109380),(1027,1720444882952806462),(1028,9408852908468805959840),(1029,28412966809682178847457288),(1030,3514697),(1031,1261054627055607827),(1032,1540284404713701401),(1033,11363577188362718978073),(1034,9408812373322977894598),(1035,3383639),(1036,3416445),(1037,1589839396126556220),(1038,4612235510914549940301),(1039,1720444885033345086),(1040,1153061708313116883),(1041,66498963579883003948712076),(1042,2810137),(1043,1265563178176757782),(1044,1540282755446104086),(1045,1153061709319864540),(1046,1531274456680013844),(1047,9408852906269715611798),(1048,3383679),(1049,11363464594523139842073),(1051,140204712886460),(1052,1612358493842235462),(1053,563017031751532604),(1054,141295700902008),(1055,8523669591),(1056,3416405),(1057,9445881521099197178046),(1058,3514721),(1059,3449173),(1060,732949363068061302342146899973),(1061,990910679707459732),(1062,1153061709319864508),(1063,9408843898520101027960),(1064,4464503915840610148361),(1065,262470492037476332793191841836),(1066,77380661434359820144066734),(1067,7647077554179324191286882767937544),(1068,3416373),(1069,3514709),(1070,544989986912116756),(1071,202326045212752),(1073,1130524467044843668),(1074,127558517137613),(1075,2531625),(1076,262470492037476332790977060868),(1077,1540282755445891091),(1078,3449161),(1079,7268454065887833751560),(1080,3579091732649788833800),(1081,9445881522749001547998),(1082,4464494909193460293657),(1083,210015244501051),(1084,1261025489527570439),(1085,262470492258846274375257702404),(1086,9408979023553500029118),(1087,959382182504931349),(1088,37783433305410893599178784),(1089,129757943185585),(1090,8782545832499065733899672862392326),(1091,1585336894332993561),(1092,62871706505693199774892168),(1093,1711437685778645084),(1094,12544222866021097578525),(1095,1013431426018943123),(1096,37783433354950489835978772),(1097,193520556802080),(1098,12544200349122673680409),(1099,1148555905367113890),(1100,1589793210597842964),(1101,66498779238544706290983045),(1102,85767611424789),(1103,4612068857384486019092),(1104,180326417088520),(1105,1477234008789426201),(1106,1585320401323032601),(1107,193520556802073),(1108,1261055726365909000),(1109,180326417088580),(1110,114860497212369227316109332),(1111,4058770138308480204832),(1112,436899746087698440),(1113,1391626030229389320),(1114,11363577184513824161817),(1115,10330415389651463487507),(1116,9663881225),(1117,68010120926460533521105029),(1118,1720444882952634419),(1119,24696938576),(1120,12544222866021097775172),(1121,1261030437799796756),(1122,9408979023552627589310),(1123,15237452008780970213426),(1124,1585388571379556377),(1125,1261061223655587848),(1126,1333157302144147481),(1127,544958097047887892),(1128,1139534415614607388),(1129,972894631594459229),(1130,1044959372659425413),(1131,10330415389651463372805),(1132,15790975927630359339028),(1133,563016480049553468),(1134,762637562979131893020652642354),(1135,1333088032106160145),(1136,1126035161941188755),(1137,9076811516241478590614),(1138,1697926886695092286),(1139,1261030437799796758),(1140,1333091880732508185),(1141,7674638247921580048417),(1142,24696938593),(1143,1612349146651058246),(1144,15237506057473788264470),(1145,180324604715016),(1146,1720444884832018526),(1147,1612349146651181143),(1148,66497856833787026402869393),(1149,631419243840446821342454792354),(1150,74357239914028594649227462),(1151,9076811514592278274246),(1152,118761685827731),(1153,8191327264458146873464),(1154,140204511600855),(1155,139646030569559),(1157,89471357796387604540751878),(1158,66497856833789775383339156),(1159,572025880273715260),(1160,139100904914972),(1161,1139534964834541732),(1162,3088727),(1163,544992186069606422),(1165,2951785314162053398536),(1166,572025880273731646),(1167,124255820685381),(1169,1108016365720617126),(1170,9076870069084686434470),(1171,77380661366797577248817318),(1172,180333128056840),(1173,180324470497288),(1174,9408852906269715120199),(1175,1017921279804940452),(1176,544958096846561300),(1177,1261055726097432584),(1178,1612349146651090982),(1179,1657394489109307440),(1180,1148541615004549240),(1181,8265145769249046364316),(1182,1139534415615606836),(1183,1720444885033402430),(1184,138004548583588),(1185,9445872506202152796324),(1187,1711436584052031547),(1188,1711436584052023325),(1189,1720444884831576111),(1190,1720444882952527919),(1191,140204713017532),(1192,137455463973027),(1193,1711436584051941421),(1194,10330559509787811454981),(1195,108211847827261846859669536),(1196,680110066334113812),(1197,544953148775776264),(1198,1657456061760274480),(1199,5192923324204900807452212732362902),(1200,13577947679006667702296),(1201,2302073),(1202,990910129817288852),(1203,1477224662940590105),(1204,14020088513050137993261),(1205,1477234009393643528),(1206,1477234008655077393),(1207,74357461139829146827112598),(1208,990910129816248341),(1209,572025880273756222),(1210,14508622630532926236950536),(1211,633901772789619491423940509841),(1212,66525151657992),(1213,626461739920256236045384171545),(1214,1720444884026376251),(1215,3489865737),(1216,981902380337037398),(1217,9408947493957323702462),(1218,9076798001594171441302),(1219,126033652911562739270451205),(1220,544964144361840660),(1221,62870636594536924620898437),(1222,10920688690259443122183),(1223,122408425186410819356295234),(1224,2535563671855448907461402672087084),(1225,14508622639543973983731720),(1226,123159329734855),(1227,12987070831177568526368),(1228,14462706768234515324934),(1229,702628065813143572),(1231,3579091711206761898004),(1232,69823657410009289765077124),(1233,1720444885033402462),(1234,66498484090639526938181777),(1235,14351958738799039660036),(1236,1477224662806372377),(1237,1585320400517718048),(1238,1148538315999994054),(1239,563016480049487932),(1240,79172890533913),(1241,119859250946199),(1242,193520556818524),(1243,544988887400448032),(1244,4686036004056188289104),(1245,66526963810336),(1246,1153060607593250989),(1247,1148557008704086178),(1249,196819494387791),(1250,544988887534764112),(1251,544988887400505424),(1252,9076770979996407218326),(1253,140204712829085),(1254,12544200348022960726041),(1255,1720444882952806479),(1256,56826646987983072070380302455355416580),(1257,180324470562833),(1258,1139534415615606904),(1259,1144000075715584033),(1260,972895731307823239),(1261,572025880273862718),(1262,1126035162276708530),(1263,1261037034668236822),(1264,193522570108945),(1265,8302034753247350358097),(1266,544759511306622050728527675525),(1267,9445881514501254799550),(1268,8120721449),(1271,140204712886429),(1272,1711436585125773371),(1273,17114833069),(1274,9076770979996205965462),(1275,972894631594926228),(1276,544988887534764057),(1277,1612420065151172678),(1278,9445746397716005126301),(1279,8302007727800557535380),(1280,9076798002144061571207),(1281,186922681524277),(1282,1261023840260243473),(1283,1126035161941164083),(1285,572025880273805374),(1286,8301958157414907936913),(1287,1153061706366836926),(1288,4990022473165680938140083596443780),(1289,202317522370657),(1290,138554371571901),(1291,1585389670891126816),(1293,1107983376009314367),(1294,9076798003793396162710),(1295,140204712927447),(1296,127557510398084),(1297,968378385436033174),(1299,1148557009039925461),(1300,1144037465621381325),(1301,32040297616812779986280454),(1302,981901280825409620),(1303,8377269068684285226894576910385174),(1304,9408911461862038323398),(1305,1148557008368713906),(1306,1153025970829262897),(1307,139096274755671),(1308,14021002745424701399110),(1309,1008928926910300366),(1310,119860593524760),(1311,1387177408666705956),(1312,1017926228882333860),(1313,9445746396615621009568),(1314,16040902799),(1316,544953148775776276),(1317,1477240606530576454),(1320,202326179414096),(1321,9445746396616225054880),(1322,17114833134),(1323,972894631594852373),(1325,1139534415213011092),(1326,227056332455986),(1327,8302007728900605714580),(1328,8302007727800892760212),(1329,122603667464224),(1331,1540287703248683030),(1332,1148538315932745878),(1334,89471283784231328468238340),(1335,66526963810333),(1336,981897982155816976),(1337,6896328783197754171519024765239302),(1338,9408852905719624155286),(1339,202315508604967),(1340,1139534415213011140),(1342,14094852773213029195801),(1343,188022595969049),(1344,2576128491667288936085707345477676),(1345,77380661434362020241326242),(1347,1022438075987951764),(1348,1585320401457225760),(1349,202317387915335),(1350,7859020122464376094760),(1352,262463237744553761983627837444),(1353,1612345298024448007),(1354,2150158272886700134584118252052486),(1355,544759510679549845812714553484),(1356,202317522280496),(1357,54500497985452321573822414011513323526),(1359,1148557007494807576),(1360,122060287959187),(1361,1153060608667254963),(1362,7822122094977765023765),(1363,2150173130585465956269840052797468),(1364,9445881522749001294014),(1365,14647012045846229434372),(1366,262463237744567271133242507268),(1367,9076870067985173766183),(1368,1540300897388216345),(1369,13909259409475521249300),(1370,6003756666483628574835578501120004),(1371,1950081180317696020),(1372,32040297801484556246286402),(1373,1261021640901402632),(1374,8265123243004034801759),(1375,77379554490085665703985309),(1376,1261021641035620360),(1377,544961945942654984),(1378,10330559516384411435016),(1380,572025880273805409),(1381,1139534415213011077),(1382,13208364209365737398313),(1383,1387141674135879699),(1384,2150190453584401461496005454520324),(1385,1472713363241877508),(1386,1711436585126027349),(1387,3468379737510031597576),(1388,1333091880732491801),(1389,33551491928950896100589612),(1390,1711437685778645052),(1391,13209409048328652177495),(1392,2150158270771006118244577354039340),(1393,12987079838376689066064),(1394,1585336894333091927),(1395,126457663250575),(1396,17614096554156082120614521895129235460),(1397,12684927108),(1398,14647174208971610841094),(1399,14093884496543895789647),(1400,207994783005536658841307095046),(1402,1540300897656692806),(1403,12987985061900783452168),(1404,1153060609606656157),(1406,1153061709319610556),(1407,123153356152919),(1408,1107989973079081011),(1410,10330604545784152268820),(1411,1477234008789426183),(1413,9445872500151751557277),(1414,122608030015634),(1415,85767611547669),(1417,116562259910788),(1418,1153060608063275196),(1420,193528878342176),(1422,14905446626656480772125),(1423,1148557008704340130),(1424,1387141674538803220),(1425,1040433780048060578),(1426,7859020122464376094772),(1431,119861063303365)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2508838,get4 s2508838 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2508838 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xede3ac80410ecd 0x202c15e80c10fd1 0x5b4387815100de 0x10451b872d01e2) (w 0x1f12209c3b706fa 0xdf40b583a5023a 0x1b2a08ec413076e 0xddc1e38acb01c2)) (q (w 0xc5c52982fc86fb 0xdf420f826b02d6 0x1d6c3ac83c714f2 0x1cfa18bc5b50026) (w 0xc605c80c70062 0x234406381530ec9 0xd7c038870286fb 0xede3b984910692))) (q (q (w 0x5440b58aa50ec9 0xede22d83b68827 0x3a406d896f0f7d 0x774291810d1006) (w 0x9a40dd897b018e 0x162c2b3873d049a 0x13942c18aa30f26 0xdf420983b7145a)) (q (w 0x174434e880d0d6e 0x1b3c36685e90c1e 0x1cc2a686d10d8a 0x1dcc3cd80b30b6a) (w 0x1c843e285450f12 0x47418b80570f76 0x116c282437d8166 0xddc1e38acb1206)))) (q (q (q (w 0x2a8450843b78fa6 0x2b2c282845b0b5e 0x104e2a28377078e 0x1c1413589771615) (w 0x1d940a981570e7e 0x5443b245058b6a 0xc41db841f0a0a 0x2cc209878b0e46)) (q (w 0x1c8c3ba80730b6a 0xdf42da80b30826 0xc608e80b3062e 0x26f208ec06f0ec9) (w 0x33c3c543178b6a 0x233c3e9437d8be6 0x17cc3ba872306fa 0x54c39f43b78062))) (q (q (w 0x17cc39187930827 0xeda282c3b70062 0xc42f987230826 0x3a4036810c8827) (w 0x9ac0ef895f0e0a 0x139c13b8413084e 0xedc0a887750eb6 0x1c8c1be89630a0a)) (q (w 0x1f4c2da80310be6 0x2c2a1bec0310be6 0xc5c13b43b78b6a 0x188a18bc27b0376) (w 0x14bc252879502fe 0x1b7c15084e70b0a 0x2164420831707de 0xedc31981110bc2))))) (q (q (q (q (w 0x9dc01885b502ae 0xc5e036827b0376 0xa4442981ff1319 0xdbc113824f0546) (w 0x9041c8852506e2 0x179442c88410b76 0x57408886df0bc2 0x109c4ea87490646)) (q (w 0x33c03687af07de 0xad4276892483ff 0xa844b385150946 0x68c0c6892b06b6) (w 0x162c58a84db0412 0x89c45a824d02fe 0x16d4067885900da 0xede35b864f0b76))) (q (q (w 0xb24262835b12b9 0x136c272849b0d56 0x63456889430fd2 0x68c0bf81810306) (w 0xe4c150820911be 0x16ec35b83b70a4a 0x33c420806d0f5e 0x257a1dbc1ff0b6a)) (q (w 0x574074874904d6 0x1794088810d02a2 0x1b405985b5076e 0x1e540ff80cf062e) (w 0x17cc02b837d0a8a 0x178455d41ff8062 0xc43ca80cf03fe 0x67a0ffc70f00da)))) (q (q (q (w 0x2a8c131826912de 0xed435584e50b16 0x16d4248849508b6 0x2cc341816d0a8a) (w 0x67e1be876703fe 0x2c740c7894b0345 0xdbc36b82270c52 0x16ec1c885250a3a)) (q (w 0xa8c42c88411062 0x17842ef85e5054e 0x1cc06781110dbe 0x27543a4832302a6) (w 0x1e540cf83ef084e 0x1ebc01885f300ae 0x1dfc1be8a1f0ffa 0x26cc099419f8e5a))) (q (q (w 0x2c13b80e512be 0xe1405982fd002a 0x139c272816b0062 0x9ac2c385670f26) (w 0xb404541ff8b6a 0xf144d981350266 0x116c248835f066e 0x139c298856703fe)) (q (w 0x1e4c0b5858709ca 0x151405985b504d6 0x277c37c402d86fa 0x1b442f48a4902ae) (w 0x1b3435b89610a9a 0x8bc262408b8a9a 0x14c41e280e90116 0x162c58a858709b6)))))) (q (q (q (q (q (w 0x5e459141ff8a8a 0x22a117c49b098a 0xdc51083c501d2 0x1c0411582a102fe) (w 0x136c36886c70ba2 0x8bc26382f10a9a 0x9341318269011a 0xcec19b807703fe)) (q (w 0x16d4248834906be 0x38c0cf8a1f0a8a 0xc4016840d070a 0xde1be845b05d6) (w 0x1c2045c8b90ec9 0x23638c86f70d3e 0x183c40686b70116 0x153436886cf0d9a))) (q (q (w 0xdc0a8816d0117 0xc4016840d033e 0x1c040bf81ee806f 0x162c2e8824d0456) (w 0x153427286d10d8e 0x174403e40e3947a 0x153443a86d10542 0x22a03ec58b049a)) (q (w 0x13942c08a7102ba 0x22e20680e300fa 0x9342bf8a070c35 0x9dc14e829f03be) (w 0xbf400880150016 0x38c03e84e509ce 0x16d401b808b02da 0x67c1be85450166)))) (q (q (q (w 0xde018802d081a 0xdc03ec99b0e35 0xc40cf802d081a 0x103403e819e805b) (w 0xde018802d084e 0x61203ec2730be9 0x196430d85f904aa 0xa9c151852506de)) (q (w 0x2acc42083950722 0x1dbc191854d0d8e 0x1b42045c3db0e6a 0x22a071c54d156e) (w 0x15c2118037119e 0x109c20683ef0166 0xc40cf85f3005a 0x1604191829083df))) (q (q (w 0xdbc0f7815301de 0x21041ca8391015a 0x22c2a680e30d8e 0xfbc0cf80570166) (w 0xb4213840d0846 0x22e01b80310be6 0x18a403283d91639 0x14941b786d7044e)) (q (w 0x60c1ca83910546 0x1b1c55985d11082 0x1c4c191854d0da2 0x154438e8719147a) (w 0x109c20680370116 0x2cc01683ef0846 0xc40cf85f300ae 0xc60368ac0805b))))) (q (q (q (q (w 0xde19b801105a1 0x15e22184f50b2d 0x22e07d80f90531 0x2b6087801b0215) (w 0x2ce29e845d1189 0x38e597841d0735 0x1b5a0cfc53713ed 0xe541c8803b003e)) (q (w 0x1c201dc10b0222 0x1a9c271407186b6 0x10fc28141ef8666 0x15642ab81b683ff) (w 0x98e15e862084ab 0x2002178cadb0a21 0x1ef218bc3730892 0x9921bec5f30082))) (q (q (w 0x2da1dac46308c2 0x256a05bc78b0082 0x110413143b780e6 0xf66183862e84c7) (w 0x1fd2209c5690da9 0x5144db44238186 0x9344d7442788e2 0x19140ac83b6887f)) (q (w 0x288c07486850f62 0x3c004817b0026 0x217c25244e382f2 0x1d7c2a184c509da) (w 0x26a415a82bd0542 0x5dc34286451146 0x20341ab817d02f2 0x151c36686b70d9e)))) (q (q (q (w 0x4c00487b10eb6 0x1c5a271c4e3001e 0x1dac22389bb02b2 0xec2271c4e304fa) (w 0x138c3b34505856e 0x414494896489c7 0x2cbc25241058172 0x145628884ff09b6)) (q (w 0x104e17a82ef0825 0x5f40bb84ed0a29 0xa8c26e88048a2b 0x159603986448aa3) (w 0x186a2bfc5450775 0x22b22b8c51f0ae2 0x152c36388411032 0x161e22e88e28b03))) (q (q (w 0x276c02d81e7011d 0x143c28481a305be 0x191434289a900e6 0x2034368860f0ec2) (w 0x129415084dd0d9e 0x1dac26d817d02ee 0x1da42a486c51062 0x4c00487b1048e)) (q (w 0x1b1c40c8577001e 0x1da43b585550a92 0x4c00487b1048e 0x3f41184177801e) (w 0x5e40bd87870a86 0x1b14418876b074a 0x1ec412387690a92 0x1d7c00780130012))))))) (q (q (q (q (q (q (w 0x2a040f3893481fb 0x13bc40f85b70e56 0x94434e883101fa 0x15240bb86c504ae) (w 0x1d843aa876b0aaa 0x1ec412387690d2a 0x3f600780130012 0x40c4b3850d11e1)) (q (w 0xaf43ee864501d2 0x1b3c3078817101a 0x1c5c2a686d10d8a 0x1ec43aa817902f6) (w 0x3f40048013001e 0x5de52182ce8207 0x1b3435b84130a29 0x5dc26287b10a8e))) (q (q (w 0x14ec1d285b30842 0x1d740b581030ebe 0x4c007800909c6 0x5e40be80fd070a) (w 0x2a9c21f81348827 0x3c453f8085075a 0x116458682fd0d0a 0xd6c55f8697086a)) (q (w 0x104c1a48353069a 0x205c0bb84c509fe 0x151c3af86c50a76 0x48c0b584210206) (w 0x1d540dc817d02f2 0x91c3b483a50ec2 0x3c00980090f62 0x138c3ae80fd0b66)))) (q (q (q (w 0x12ac34240fd870a 0x107420882fc8207 0x3c00481028247 0x1a5407e80170026) (w 0x3c00980090f62 0x3f4010875881fb 0x4c004800f0f62 0x43407487dc81fb)) (q (w 0x17a434280cf00e6 0x5ec32285470da2 0x2434a87b102f2 0x40e3ac800f0026) (w 0xb441a0827d0b51 0x5a0bbc5b308ba 0x48c247816b13be 0x1b442f481770592))) (q (q (w 0x16bc1e386950a8e 0x14f422e88e301d2 0x1ec407e867b0206 0x16cc00780130012) (w 0x40e38b84e30eba 0xa840b589e305b9 0xe741cd82b501c2 0x15b422b84110b5e)) (q (w 0x4c1e3837712a2 0x1d42091c1b90012 0x2c1448e417d919e 0x1514118826f0c8a) (w 0x4c007817b02f2 0x1cc3a841798012 0x5f40bc80e9021a 0x1dac2a486d10bd2))))) (q (q (q (q (w 0x1da407e867b0206 0x33c271875d005a 0x243d887170d2a 0x16da0bcc00f0026) (w 0x5e43ac417b8112 0x1524367880d0246 0xb42a287b10206 0x3f433d84e30eba)) (q (w 0x260048013001e 0xf12007c3f50af1 0x2414e829b14c6 0x3f608981328027) (w 0xaa2081c4050aa1 0x136c31c8a8b0c6e 0x5fc01284a5042e 0x11c407f8307110a))) (q (q (w 0x10d434a83850026 0x1141e083c5079e 0xa6431a829f01d2 0x241d2829d0536) (w 0x11a434287b100e6 0x228c36c88cb06ae 0x1b442f480730a8a 0x1adc3678845101a)) (q (w 0x1ec4342854b0d9a 0x3fe1e3839e8027 0x3fc32f80cf0d29 0x50446741138172) (w 0x4c3488113021a 0x1cc2a586d10bd2 0xa7414c87b10c8a 0x2417682f905e6)))) (q (q (q (w 0x1a02009c4a90d0a 0x197a091c0131592 0x1a4421a85af096a 0xbcc14d81231346) (w 0x151400482ed05f2 0x20c436885e909de 0x1a5434285490d8a 0x1982091c0130d02)) (q (w 0x2af40bcc123005a 0x2417c82ed05e6 0x255c05680ba82fb 0x56408584731512) (w 0x146c2ad84ad008e 0x3a40be87c311ea 0xa6c1478635078a 0x17a42778545053a))) (q (q (w 0x1b14418869d0da2 0x1a142a486cf108a 0x1a4409180130d02 0xbe417682f302f2) (w 0xbe40bc84670012 0x4e2c6800905e6 0x14d205dc0731589 0x4c355412382b2)) (q (w 0x2417682f905e6 0x5e61e3839a8027 0x182a0bec1fd11d1 0x159408641b9838a) (w 0x1a1407480cf038b 0x198448e8435078a 0x2414e829b005a 0x1b442f485450026)))))) (q (q (q (q (q (w 0x91e3d885490d2a 0xf1407481590ef9 0x17a42a2829d0536 0x1a442a486950da2) (w 0xbe417682f3048e 0x89a14fc7b10012 0xe4427b88b50372 0x201c2cb88bd0aba)) (q (w 0x33c14f84350b2a 0x1b442e8828f0c6a 0x15c34a86c71082 0xbcc12386910ec6) (w 0x4c00482f905da 0x1ec42a486c51062 0xbb417982f9147a 0x29e433040578012))) (q (q (w 0xa6421a891d08ce 0x197c2c682f905e6 0x2400987b100ae 0x6e622383548027) (w 0x1a1400985af0d22 0xbe42a280570cbe 0x2417682f30536 0x10d41aa40138f62)) (q (w 0x117434887b10d0a 0xbcc17c80130cf2 0x1a5202bc00905da 0x2c641d042478efa) (w 0xa3e004829d0532 0x2e414782470cbd 0x15c1e280e90216 0x14f4004829d0536)))) (q (q (q (w 0x1b442f480130cf2 0x28f40ac86cf108a 0x2417682f905e6 0x3a408981c4848f) (w 0xa6412386910d0a 0xf1417682f905e6 0x2414e829b00ae 0x17a400986790a7a)) (q (w 0x4e3d8854b0da2 0x76425281d11219 0x44e0e6892e80af 0x1a441e688c90735) (w 0x8432f829d0532 0x26042a386cf108a 0xbe417682f30026 0x71634287b10012))) (q (q (w 0x31c30d851f1075 0x49441d41cd84b2 0x746089828c824b 0x10841d080b91265) (w 0x8432f829d0532 0x26042a386d10bd2 0xbe417682f30026 0x76603987b10012)) (q (w 0x7140ec88a9002d 0x17a4342864500e6 0x4c4c085470da2 0x2417c82ed05e6) (w 0x83c1d540138f62 0x10dc238401786e6 0x115c50041c586ae 0x91e28e83ae83b3))))) (q (q (q (q (w 0xa3e0878af10221 0x1cb43ca80cf0f89 0x6dc12d85768533 0x2f42de429b8666) (w 0x216440c8224853b 0x1a40318602844b 0xbb62008476853f 0x1cc0f242f386a2)) (q (w 0x48217cc15903cb 0x4de1d0813706f2 0xbf6050833d0131 0x894344433d82ce) (w 0x56413143419126 0xf8419f8b2e84c7 0x15041bb89a10782 0x10fe2a288e28827))) (q (q (w 0xd5c36788451149 0x1cc42b44678a8e 0x138e0a880988957 0x14562a082c911f9) (w 0x14d61bb84110739 0xb5c16a8a1710ad 0x130a16ac6cf108a 0x96411542d78936)) (q (w 0xf9409044c3818e 0x15f21f2c1390243 0xd6212dc25b09be 0x85a0b0c1610806) (w 0x115c50e43018602 0x7040df822a86b3 0xff407389b6837f 0x15962a5879481cf)))) (q (q (q (w 0xf8419c830f04c9 0x15b615589fe8673 0x162e1b0835f04c9 0x175e177842513c9) (w 0x26420fcc1f90125 0x156c47a45f989ea 0x38600280e08c07 0x182e07d80f90d29)) (q (w 0xd6c249816d0dfd 0x55c48d46218692 0x102c2ba462386b6 0x9cc138829b036e) (w 0x1554174861f0cfe 0x24da30fc455089a 0x11540db885312d2 0x16dc1398271089a))) (q (q (w 0x1cac40c88310d6e 0x276c36386c50d9a 0x1e443c285550a9a 0x18be3ca86d30f1e) (w 0x18bc319c02d0f2d 0x18d616689d88c5f 0xa3231bc81b08e1 0x283c249464d8352)) (q (w 0x198644c88928cbf 0x146233cc4470f31 0x52c4d1467b840e 0x38c132414b93b6) (w 0xefc1f485388cff 0x14e2057c0af0162 0xe7c1f18413016a 0x15041bb80af073a)))))))) (q (q (q (q (q (q (q (w 0xcc2f840af8936 0x10441ac81d9073a 0x15041bb85150cfe 0x2be00380ae8163) (w 0x1cdc38d815f1311 0xe7c20c80b9016b 0x18d434a82b10066 0x1e341bb8753015e)) (q (w 0x10ac05a40af8162 0x2cbc4fb839b0172 0x1e341bb80af04ca 0xbe438d40af8162) (w 0xeec21a83570eda 0x2bc4fa82c901d2 0x15041bb80b10f1a 0x1b640ac82d4815f))) (q (q (w 0x151c367880d1146 0x15041bb876d00e6 0x2bc1e3878d0e36 0x2c62b488e0815f) (w 0x7e205ac4471375 0x18c2df41d9868e 0xb5642b81f980d2 0xcec19c85b110e5)) (q (w 0x1b3c42284710cf2 0x1e341f783490a9e 0xd2422389c485f3 0xd1e016878d07de) (w 0xd1c3cc853d05f1 0x26da17cc0b7005a 0x5544db434782be 0x24f4187836286b3)))) (q (q (q (w 0x56438d42f985f2 0x1e2c0578430873f 0x1e341b189c705ea 0xbe418783ef0692) (w 0xef4074895a8777 0x3c44ad43e38e36 0x1bc0ab83e30f16 0xce419b835f0dfe)) (q (w 0xcde1dd847f0e36 0x1e2c2a089591439 0x1cdc206802102a6 0x99420884150f12) (w 0x1c6c1dd847f066e 0x217219bc30f0672 0xeee15a84ad081a 0x207c126826f0519))) (q (q (w 0xeec4d68799121e 0x96c56d851703fa 0x1e2439b85511292 0x1e141e88411082a) (w 0x206442083ef0692 0x1b14418869d0d8e 0x1e3c2a386cd0d6e 0x120c17c8797066e)) (q (w 0x208440a425b890a 0x145c1378a348777 0x243c369881f049a 0xdc19d83bb0f32) (w 0x120c242825b04ca 0xc3c19c83ef0692 0x1b3435b86c51062 0x1e5c19b878f0a8e))))) (q (q (q (q (w 0xddc2bf403785f2 0xd8c4ca82f50862 0xbe41878339006e 0x1e341cf89b6806f) (w 0xfbc1a4803708fe 0x96e1f789c6806f 0x120c2088a0f04c9 0xd2413e825b0f1a)) (q (w 0x1e2c0108789061e 0x80c540425b806e 0x1bfc47a84dd0a2e 0x1cdc2c586d31292) (w 0x2b8c3c684210822 0x211435b888b0392 0x1b3c36688191062 0x243c2a386c70d8a))) (q (q (w 0x1e2412d87990aaa 0x1e3c01b878b0042 0x1e1417c8797066e 0x1e541f783490f22) (w 0x34629e80d0806f 0x80e2d8853d1505 0x28a2068c5b101a1 0xa8c460425b85d6)) (q (w 0xb8c01f82a885f3 0x110c1a7430f85ba 0x15d432e89a2866f 0x1b1411a88191062) (w 0x151c48e890f0d8e 0xdc24743398aaa 0xa3c4b640378926 0xe43c285e7101a)))) (q (q (q (w 0x1b3c1c2816100de 0x16cc01b40398a8e 0x10ec429416188ba 0xeee2238a6e851f) (w 0x1e521e8c0df1649 0x27e438d43e3815e 0xfa61f784350f2a 0x1e3422d841d04c9)) (q (w 0xddc1ce83e107d2 0x1cdc1ab834687c3 0xfbc38d8797085a 0x10e40f08ae0868f) (w 0x16dc54c881f09ba 0x243c44581c90da6 0x2bc3c78337068e 0xfbc3ca87910f0a))) (q (q (w 0x20c436388190f1a 0x1adc36788450d8a 0xe743ca85470d9a 0x57c19c41c986ee) (w 0xac4045843e868f 0xddc1f0875301fe 0xd1c23940ff8392 0x7262a386cf108a)) (q (w 0xddc2a2825b077d 0xbac1bb867f0b1a 0xddc33f425b85de 0x29221a3c2ef05d6) (w 0x3a41a3878d073e 0x2e43ca871b04b6 0x6e438d425b81fe 0x3821f0c795068f)))))) (q (q (q (q (q (w 0x116c13240e1801a 0x3a421f43e988ae 0x1c6c0a98a490827 0xfa407f80b90f2a) (w 0x10c612d83e10f1a 0x1cdc1e885451401 0xf843c683e90862 0x3fe1bb80ff04b6)) (q (w 0x1e3212dc63b042d 0x3fc3ca83c7068e 0xb8418082de81ff 0x1e641e38160868f) (w 0x1c6c0a8873901fe 0x2aa4230873282c3 0x160c13481150f6a 0x1e5c2b188370b62))) (q (q (w 0x1e6429e87530806 0xf8639b83ef01fe 0xad438d806f0db9 0x7da1f4c6ff0692) (w 0x5b41f441f78ad2 0x16bc01b80e90916 0xf1c417845d0b66 0x3fc3cc853d06ee)) (q (w 0xb5432c403782c2 0x464132854b0646 0xddc3c887850146 0x3fc3cc853d0e36) (w 0xfa6158896485ab 0xd5c16a84318d2a 0xdc3c6879502c2 0xf4421842d587a2)))) (q (q (q (w 0x28c0fc895a887f 0x9941918659087e 0x1e1407482d50ad2 0x1e6438d81610f22) (w 0x228216ac79501fe 0x7e42a386cf101a 0x1e443c283230cb2 0x1e5438d80370f1a)) (q (w 0x15a408c443f856a 0xf14051843f04ca 0x3fc3cc853d05aa 0x4661e8843106ee) (w 0x1c6c07483b70ed9 0x81404f42d58f2a 0x215c37f834902ce 0x1cc2a780390236))) (q (q (w 0x9943b6856907da 0xf1402a82cb009e 0xddc3a9811905aa 0x1e5c38d81610a7a) (w 0x1e5407f87991396 0x222208cc0370f1a 0x215c37f834902ce 0x1db4039854f0072)) (q (w 0xb541e28055009e 0x1e5c38d853d06ee 0x1e5407f87991396 0x1e5405782d08073) (w 0x3e4218411b85d6 0xe41e8811b078a 0x58429e83770232 0xdc3c680ff0f32))))) (q (q (q (q (w 0x1e340b083ea8073 0xfcc01c8435006e 0xf844e587970802 0x3fc3cc80370f1a) (w 0x158c2af403787de 0x4661a589aa8073 0x2a6a08dc0cb0539 0x248a0b0c37306ea)) (q (w 0x143415a81a3031a 0xa7603989a905be 0x54421283611011 0xc4087873d0e06) (w 0x1eec1e580f11152 0x116422f845d145a 0xb2c1aa87bc8597 0x1b442f48073086a))) (q (q (w 0x221c3e442cb8a9a 0x1ef442283570596 0x1642165c54d0d9e 0x592168c9a30d46) (w 0x1cb4063825902ba 0x1fec3a487d30f2a 0x78c19042d58e1e 0xd2e45c810c83c7)) (q (w 0xede39180c70e7d 0x1adc04643d18f16 0x183c367880d0d9a 0xf86396854d0da2) (w 0x136c31c80170c2d 0x5fc01284a70602 0x1b1440b86c71032 0x20419040178542)))) (q (q (q (w 0x3ac5554081855a 0x1ecc020879a87d7 0x1f2c1b486ea87db 0x1dd439187bb0e7e) (w 0x10fe03989788863 0x85c00080251215 0x187430b85ff0c72 0x120e2b588fa88ff)) (q (w 0x1622242c4290b11 0x25a240c5850902 0xe42c2831515d6 0x13942b185a10b36) (w 0x244c5758484812f 0x25c26282cd0706 0x126c2a18a330462 0x25e27285630336))) (q (q (w 0x120624084850791 0x12941e483150489 0xa042408aeb1226 0x91627285630936) (w 0x244c25b887d0791 0xa06272849b0942 0xa0457585630901 0x13942a182cd048a)) (q (w 0x9144f988fa848b 0x66c24d80970432 0x289c1e640978022 0x139404b80fb0796) (w 0x14c418440978022 0x26cc09a84e10742 0x6c4244848708f6 0x2bac017818b0642))))))) (q (q (q (q (q (q (w 0xf34597841d094a 0x126c00880fb0796 0x1dc048805c848b 0x17620e832106c2) (w 0xc84070816700f1 0x31c3a0407792ca 0x211411484730e4a 0x153c36886cf0ba2)) (q (w 0x9641a04091815e 0x1e543fd87490fbe 0x1dc1f7842b0122 0x14e4108828d02a2) (w 0x10d42ce85a10b32 0x1741e68377078a 0x66c2a184c50a02 0x126c252802f02fe))) (q (q (w 0x14e42cf8230805f 0x62c089802e80bb 0x4459784a515d6 0x2404b82450936) (w 0x34c44f402f8026 0x29d41e740778b9e 0x9f411885370796 0x66c2a18245005e)) (q (w 0xeb41e8402f8026 0x1b142f488170696 0xf8416a854f0da2 0x10d423e88230136) (w 0xe0c2d983970612 0x3ec0258051079a 0x171c118836b01d2 0x53408a84830432)))) (q (q (q (w 0x1264274831b0622 0x150c2628501005e 0x25c008819b0936 0x127a017c0090026) (w 0x5341e584e9165e 0x169410c84b70a02 0x9f42d985290462 0x1cfa025c49b0a86)) (q (w 0x1eec3c587d50b9e 0xda4078862280a3 0x2463b987210e06 0x24008819b0095) (w 0x4c0178059059a 0x4c01782cd079a 0x1fec2e78748805f 0x1e2a025c7c50f2a))) (q (q (w 0x25e3c487950042 0x2be3e285f30fa5 0xa2c0b684650611 0x264189809e8227) (w 0x78a04cc2050226 0xc7418f83190626 0x169414481fa813f 0x12dc42141138a02)) (q (w 0x126c144888303f7 0x1b0c0108050848b 0x54454b80970096 0x12dc2508aeb051a) (w 0x844072849b1086 0x14a412282cd0432 0x9f41188009163e 0x4c02c85430336))))) (q (q (q (q (w 0x10c4010809080a3 0x16cc14381390096 0x78c15080510516 0x84407282cd163e) (w 0x534274849b013e 0x86402a85290226 0x150c0cd827d0462 0x12e004801300b2)) (q (w 0x23406782cb0ee5 0x174440686b70452 0x1b4436786cd0c1e 0x1c3a028c0970a9e) (w 0xa6439687df07ce 0x10d423c80510efe 0x12dc0bf85ad0b4a 0x126c18a849f094a))) (q (q (w 0x127c2d981fa80a3 0x1440258b1300f2 0x264089814d09d2 0x14a411882110432) (w 0x2424d854304fa 0x13c16680110336 0x12e009805500b2 0x67c1cd842b01c1)) (q (w 0x9f4118404f8a6e 0x150c0258b2f009e 0x16401780110336 0xfd42ec404b8026) (w 0x10741ed405186de 0x14f42c340558822 0x11cc26a847480b3 0x2bb431840799512)))) (q (q (q (w 0x6dc148857505be 0x3ac077814700a2 0x13d427b897f021e 0x15544d185e30b6e) (w 0x17a401087850f22 0x203436388190da2 0x1b1441888770d9e 0x163c01687970a9a)) (q (w 0x1b442f48878811b 0x18c42a840918a9a 0xaa432186410c3a 0x1e143c8844d0122) (w 0x1b1c40c88410042 0x20c42f184ef09ea 0x233a048c54d0d8a 0x14242ba876d071a))) (q (q (w 0x155404882df05c2 0x1b3c40686c71032 0x23604686330a9a 0x154c28d89fb0b59) (w 0x222c1828a4a8123 0x2034363881907b2 0x268a04cc5470d9e 0x312070c5e303da)) (q (w 0x16cc13f40c58b62 0x44e2b4811e81cb 0x7ba08fc3c70a69 0x150c117419f8996) (w 0x7ee00385d683df 0x1da117c52f0905 0xa4c07b407784b2 0x916039829e81ef)))))) (q (q (q (q (q (w 0x24a0bbc17705a5 0x7c6050809b03e2 0x9fe31485f50c31 0x4a140c5b313f9) (w 0x2ae4293400b8016 0x102c445428794ba 0xba42aa81b70536 0x15e214cc6170cfa)) (q (w 0x20ca14dc55707a6 0x1174500429f84b2 0x1043df42cb8a7a 0x116c24642d38be6) (w 0xc9c4d142d586be 0x2a1c25143058652 0xc6607d8a22862b 0xc763c080410ee5))) (q (q (w 0x7b60f381ed0965 0x2ea193c501112d 0xd061b68a67104a 0x1fea1a5c709068d) (w 0x60c13643838042 0xdbc1b882908793 0x4421e8c3950722 0xbb21aec10b06ba)) (q (w 0xe7c44942ed8ee2 0xde3ca868f006e 0xe439b843514dd 0x16c43ca875313de) (w 0xc6c1da82028073 0x24421cfc5630ea6 0xd5c1cf884d06b2 0x1e542d8803907de)))) (q (q (q (w 0x11141a740398a7a 0x14640bf891e869f 0x126c1ab8ad91352 0x1b3c40686d10c1e) (w 0x7f43b686cd0d6e 0x64425743598e36 0xfbc092439f89e6 0x54455f84910e6e)) (q (w 0x154c078810d021e 0xadc4b541258b46 0xab615683a2876b 0x5ca1ecc43515ad) (w 0xa1c086823b014e 0x1cac1d383a90cb2 0x13b44d1805b0b26 0x1e143c882b5098a))) (q (q (w 0x3043cb85550952 0x20c436885e90d8e 0x11fa02dc49b0d8a 0x1cc21f809915ea) (w 0xa740128ab4814f 0x1e1443589a309da 0x20343628831102e 0x183c03981a10d9e)) (q (w 0x3043cb85470da2 0x16c0c684530f2a 0x1db403980a7057e 0x1b143078817066a) (w 0x1e143c885470da2 0x3043cb85430952 0x16e3cc87950042 0x268c0a5814512b5))))) (q (q (q (q (w 0x8ee3cb80a793b6 0xb421d4c2011321 0xa8c1008207088e 0xd5c36c8a990a22) (w 0x3fc3c487910f1a 0xb411d42d180e6 0x203435b807305a2 0x1b1436786cd1062)) (q (w 0x16c3c584ed0a9a 0x8ee3b687950f32 0x1b144188073014d 0x29e3ca854d0eda) (w 0x149c2bc823702e5 0x196c05f838d0716 0x50c3148659021a 0x12a43c28791089a))) (q (q (w 0x40c2aa86d10bd2 0x153436388411032 0x29c3ca808d09ea 0x1cc3cc80ff0f12) (w 0x2fe02d878b0eda 0x54c086838d0671 0x178c3ca87910282 0x17a4039808d017e)) (q (w 0x29c14e86c51062 0x183c367880d0eda 0x8ec2a1854d0da2 0x16c3c580ff0f12) (w 0x722046c7950f32 0x2343c683fd088e 0x1e2c07f87890f22 0x2363ca879900b6)))) (q (q (q (w 0x11c453685fd06cd 0xa9c2628447031a 0x228c36c84f5056a 0xb43c682d106ae) (w 0x1e143c8808d0f2e 0x1db4039849b0a86 0x1b1441886d10c1e 0x1adc3678845101a)) (q (w 0x1e2411d854d0d9a 0x1e6402d878b01fe 0x16b202dc71b0f2a 0xd4c00b408d8a52) (w 0x259c21f81a1069a 0x1b44307802100e6 0xad40c686cf101a 0x1e143c88a310982))) (q (q (w 0x126c3b6805b0a86 0x1c6c2a480b70f2e 0x44a00bc78b0f2a 0x1e3402580a78b66) (w 0xb3c451800d000a 0x12e02d876d056a 0x235459780b10d29 0x66c0d0817f0946)) (q (w 0x1cc02582d7031a 0x1db42a1801709fe 0x183c04b805b0936 0x1524367880d0da2) (w 0x138a00bc7950e36 0x9940878093013e 0x15ac2b480e9040a 0x86c1bd88e100ba))))))))) (q (q (q (q (q (q (q (q (w 0x150c3a9869500ea 0x1c6c3b680730936 0x17602d84ff0a02 0x56405c856d0f19) (w 0x8c4074810f021a 0xbc5978265009e 0x3438d805b0a86 0x6a420c88f8805f)) (q (w 0x43439b81510172 0x1d4c07888a9021e 0x15a42e3814d009f 0x13fc02e802f06f2) (w 0x17a424d84b90a02 0x5c03886ff00e6 0x1b4430786cd0d6e 0x1c6c2a486cf101a))) (q (q (w 0x1d4c02d878b0f2a 0x992017c76d012e 0x233a02ecb2f1482 0xcf439b81290256) (w 0x136c24c85750aee 0x492049c7970f2a 0xd243c685b308be 0x129415089a90db2)) (q (w 0x15a444b805d0126 0x5fc0fe88e10aa6 0x684474869500ea 0x13140c681990336) (w 0x17a424d8543005e 0x1bfc03986c71032 0x183c36686b700e2 0x1524367880d0da2)))) (q (q (q (w 0x1e5438d80b70f2e 0x25c3a9805b0f16 0x4dc39b402f8eda 0x24c12983ef0052) (w 0x8cc2ac89f10aea 0x170c26d8499142a 0x80410385f7094a 0x23a4536817f03fa)) (q (w 0x13fc262818d0342 0x1e5c24d879105d6 0xac400c800700e6 0x2740ec85a480bb) (w 0xf34298816d0b66 0x442049c3a30742 0x24c05c802911d6 0x16cc4934093800a))) (q (q (w 0x144c3c6818d09da 0x24c0fe835911d2 0x25c26d831b0622 0x1adc368860f0bd2) (w 0x1cc3ca85490d9a 0xdac0c340938e36 0x8bc47d85c70466 0x5fc0c481a1031a)) (q (w 0x13a04fc49b0952 0x24c13284eb035e 0x17404f84a50932 0x150c3c8802f0562) (w 0x1b1c40c85e90936 0x1bfc03986c5102e 0x183c36686b700e2 0x1524367880d0da2))))) (q (q (q (q (w 0x1e2c3ca871b016e 0x1db404b875300b6 0xcfc3a3878c805f 0xad425b804b1146) (w 0x1b3c4068017005e 0x1e5438d876d0a92 0x225c2e3401780b6 0xe43c6402f829a)) (q (w 0x283444e4039805a 0x43413286ff0172 0x3a44d984ff00e2 0x44c25e85a90ad6) (w 0x1cc22e85b3120a 0x1b4430785e90e36 0x1b3435b86cf101a 0x5c1f187890a9a))) (q (q (w 0x12e3ca876d00b6 0x12c3c683fd114d 0x1e5c2a686cf108a 0x1e243ca871b0072) (w 0x9f402d801707c6 0x3bc066401780b6 0x19640fc8111021e 0x1d3c08c880f05d2)) (q (w 0x16bc3c540398f72 0x232025c2b50d82 0x12b425884ed031a 0x3c41d8404f8a7e) (w 0x17605682c480b7 0x2362a3891514cd 0x5c3c7866d0e35 0x3c4435805c8127)))) (q (q (q (w 0x17622081591022 0x26d2049c0930ed9 0x56401c409f87fa 0x17a4422871b0073) (w 0x1e442b286d10d9e 0x1e2c01b87890f0a 0xf1c31040378126 0x1db453389670f16)) (q (w 0x14840c6823101d2 0x13b429984ad0966 0x9f42d483090096 0x1b1434e88170a7e) (w 0x1e3c2a386cf101a 0x1e5401b878d002e 0x1b4c53e878a8097 0x1b14418881701fe))) (q (q (w 0x24e3ca80170a8e 0x11743c586c100b5 0x16cc02540b1886a 0x205c04987990162) (w 0xdc3c685470d8a 0x12e38d8795002e 0x5b4206811d0dfd 0xdc3c6815102d6)) (q (w 0x1c6c3ca804b0f12 0xc102898a8127 0x1c408686ff081a 0x15ac52280e90c16) (w 0x2c448285a9097a 0x1e6413e85b30226 0x24c3b680730c5e 0x205c40686b70e36)))))) (q (q (q (q (q (w 0x1b3c36685e90c1e 0x25c2a386d10d8a 0x1e343a9804b0f12 0xe3ca8017006e) (w 0xb8a00bc4df0cf5 0x55c4ad403780d2 0xbd40fb404b80de 0x24e1a18ae680df)) (q (w 0x260204bc30703e5 0x169a058c45908be 0x79205bc53b0ad2 0x9fa05fc1590882) (w 0x3362f185930662 0x23d207fc463109d 0x1074156411d9072 0x1f541c187c6824b))) (q (q (w 0x1be230806e8253 0x4ae06f80dd0025 0x4de0b58421091d 0x265c07384450075) (w 0x17a40ac80cf07fa 0x1b1c40c88410da2 0xbda01dc6cf108a 0x3e400940e7842a)) (q (w 0x1b2456e417381f6 0x1cc456287c8830f 0x3240368170835f 0x1dd439f87050a96) (w 0x843e4406d8f76 0x8439e40c98fae 0xf9409741718e7e 0x71c11541c984ce)))) (q (q (q (w 0x214a0e3c25715ba 0x1f320f2c27104e6 0xdf43e541f385a6 0x8be0658ae883ef) (w 0x125205bc459016d 0x3c405f423186c2 0x486090812e817f 0x4be08385e711b1)) (q (w 0x18da11bc50513a1 0x134a11dc3f30aae 0x16f44cc42538496 0x99e27f89e684cb) (w 0x1054005c0110015 0x2a008c425111e 0x5a4118400b802a 0x13fc2318872802b))) (q (q (w 0x9fe27a81b68463 0xa7620d842f0015 0xab620b84290015 0xa7a162c2bf068d) (w 0x2a167c0c71166 0x123c52982d188b2 0xd8416842d3802a 0xb460b68495091e)) (q (w 0x144c28c830315b5 0xbd61b7885285af 0x1e0200ac4250029 0x2a541e842f7805a) (w 0xce606f83e88663 0x196413683eb116d 0x18c2f4844505d2 0x153c42b86d100d2))))) (q (q (q (q (w 0x11043ba83770e32 0xff420087730006 0x11b41e981e90f02 0x1dec3b7843508d6) (w 0x1c6219ec77f0a7e 0xcf44dd833f82b2 0x119c3bf433d8efe 0xcf63c1833d0e32)) (q (w 0x208c3b9837b0741 0x22e43b280b9019e 0xc3418986fd02ae 0x283c00883db06c2) (w 0x9f42d981130efe 0x5ac3c180030e32 0x432186c33d0eee 0x8dc189c0690196))) (q (q (w 0x1b142f4881714fe 0xbfc078854b0da2 0x117c22e83db0eea 0x1dfc3bd876f086a) (w 0xd0e19e87770f06 0x136c14684c71105 0x39413385810352 0x1dcc1f78011019e)) (q (w 0x169c55f84910a5e 0x1c64001830d0686 0xb4089827d0f02 0x16cc3bf87510a7e) (w 0xcf43bb816b0f06 0x1dcc296800281cb 0x169c3c083c70aa6 0x117429e80b30926)))) (q (q (q (w 0x1e0c19e87770b66 0x5ba059c0e50e6a 0x1de426388f7092e 0x107402a839904ce) (w 0x15bc3b984930922 0x1a743bf8021063a 0x2b411b416f8d8a 0x54c53f80f105fe)) (q (w 0x10d422c845f07b6 0x1ddc3c1877b0ede 0x13b40b740ad867a 0x17a440b80ad0b52) (w 0x16cc2a586d10d8a 0x1dd407287350f06 0x1dfc19e87770166 0x2b63c1827d0e32))) (q (q (w 0x54c13e89590979 0x39439a85b30efe 0x1e0c19e877708ba 0x843ba8719161e) (w 0x2502059c0e50efe 0x44c184817f165e 0x144426d80030986 0x16cc50785a909da)) (q (w 0xd2407287350f06 0x174438c80ad08f6 0x151c36686b70da2 0x1dfc1e38775063a) (w 0x2cc3b9833d0eee 0x12a089c78304fa 0x1bf4025c77501e2 0x15424782d108ba))))))) (q (q (q (q (q (q (w 0x1ddc2d9827d141e 0x1dcc08980ad067a 0x1c643bf87830166 0x3a44968774815b) (w 0x203450288a905c2 0xd6c36886cf0bd2 0x1e0c3bf85471172 0x1bf438c80e50e6a)) (q (w 0xcf43bb80ad02da 0x3941e3804a81cb 0x1c6437e80b30ee6 0x1ddc3bf80ad02da) (w 0x282c3bc404b867a 0x145a056c04b0efe 0x2a32059c4f7129a 0x8418e40e581be))) (q (q (w 0x5be2ac80e68227 0x8de27b894b0a2d 0xb463f980410f81 0x214c14c8357002d) (w 0x25c1a982e2861b 0xa1c05583ae812f 0xb6c2df81ed02c2 0x8dc26b872b05b2)) (q (w 0x15540d584f70bea 0x20c434e88170d8e 0x1b3c40686c5066a 0x1942a386cd0d6e) (w 0x586039871d00d6 0x39a0d5c0730e51 0x19ec13c83330cae 0x1cac1a9840909de)))) (q (q (q (w 0x6ac26b830d0b7e 0x5840db8add1116 0xcd436388190aaa 0x151c36686b70d8a) (w 0x1cc38e806b00ca 0x171405582fa81cf 0xb6400b86190c2a 0xeac28180e1075a)) (q (w 0x39c17383730892 0x20c440b86c70aaa 0x151c36686b70d8a 0x1cc38e806b00ca) (w 0xe4c29288b48157 0x1b2073c01f003a 0x1c8c0b6870502ba 0x792036c16b02e2))) (q (q (w 0x8aa0b0c455089a 0x174436380d5130e 0x50c2f141ab8da2 0x7f40c181a483cb) (w 0x16cc13e828d0eea 0x6ac126860f00da 0x354363884101ce 0x9e63dd86d10ba2)) (q (w 0x9e4064814103c9 0x210441880e711ae 0x1b1c36285e90ba2 0x35401681290da2) (w 0x39e2a587230f76 0x3a42d288cd0a51 0xfbc1e841e58a7e 0x23a41e580431012))))) (q (q (q (q (w 0x79427685170692 0x16cc3dd80cf0f9e 0xd3428b41e584fa 0xca4196896685b7) (w 0x1b40fe81e505b6 0x1b1c42086d10c1e 0x1b3435b86cf101a 0x1f320f2c7750a96)) (q (w 0x1a640f580db0332 0x89c0ee82110a46 0x794146824d0352 0x1b43cf875b0f9e) (w 0x174406780e701d2 0x152c362869d0da2 0x1dc0b8827d0b66 0x36e01681290f76))) (q (q (w 0x222c19180ef14e5 0x15541f780110af2 0x39e0a0891c8023 0xf2c008848f086a) (w 0x1dc0b8879f119e 0x1b43ba87bb019e 0x2064420802d0252 0x36c064854b0d8e)) (q (w 0x2ec0a180e68023 0x1eec06785e9119e 0xb409485470da2 0x6fc03d406d8eea) (w 0x175426f82570302 0x2ec1f581570022 0x16cc13c8775119e 0x1dc067806d0192)))) (q (q (q (w 0x1b442e885e90f3e 0xb409488190206 0x1eec2a386c71082 0x1c2008c0030e46) (w 0x1b3c40686d10c1e 0x151c036c6cd0d6e 0x68c55782e080f7 0x2b540eb825281b7)) (q (w 0x39e2aa86c71032 0x2a0b8c1810455 0x1cea0dfc4190856 0x16cc32f41e58196) (w 0x13620f5c45f04fa 0x144c10782351296 0x1b1c40c818703ae 0x268c4ed86cd0d6e))) (q (q (w 0x152439586c51062 0x1cac30f41d78aaa 0x1f142f987cc841f 0xf1c1bb84ba846b) (w 0xb6e29e898484f3 0x722173c5f30705 0x210435a41b18362 0xe7c34c41c990b2)) (q (w 0x89c0c081830a46 0x8042f642fb8456 0xc7608a85a4861b 0x1d22191c52b1305) (w 0x12fc3fc432982a6 0x29fc02e432d86ba 0xcf628e871e80bb 0x205c34e88ef0755)))))) (q (q (q (q (q (w 0xd0e21e84f10586 0x1cd21acc0f10e59 0x191407480df13be 0x276448089c90006) (w 0x1f430c435d8a8a 0xb43c08555038e 0x3bc07580690b8a 0x1cd40a989df0eca)) (q (w 0x1de4166800301ca 0x21dc1ae82b5023a 0x17a41e3876f0ef6 0x1b1c40c86d10ba2) (w 0x153c36288310d3a 0x2b2034c0b90e32 0x3943c08a010a82 0x54c24787350b6a))) (q (q (w 0x224209810b02a2 0xf1c1bb8069086a 0x1c642a786d10bd2 0xe7402a804b0172) (w 0x1561e3837700aa 0x1554277820f0b6d 0x1dbc3bd804b015a 0x20c4363881908d2)) (q (w 0x1b2c3c087790d8a 0x15428a854f070a 0x2b2034c377078e 0x1b442f4804b02f6) (w 0x1de42a786c51062 0xf1c28a87190172 0x226034805506ee 0xb540a884130215)))) (q (q (q (w 0x107c15089d30dfa 0x2e4044878114f2 0x203402a845b00d2 0x153c36886cf0bd2) (w 0x2a4202ac3c70e32 0xafc00182570626 0x9cc138837500b6 0x16ac0788ab108a6)) (q (w 0x17a438c876f0ef6 0x1b1441888170da2 0x1543ba81130a96 0xadc14c40698096) (w 0x114c139827100b6 0x15e418585ab14fe 0x12c2aa806915ba 0x1b1440c88171062))) (q (q (w 0x44c2a587190d8e 0x1dec23480550eea 0x1dda02ac3850ede 0x15602580550372) (w 0x1c62034c03f04d9 0x111c43b405580aa 0x2b621589a48113 0x10b413581671135)) (q (w 0x15602a877e81cb 0x42e429899111b5 0x42a089c58d0095 0x1a9413f410b9026) (w 0x39c08580230ae6 0x40c0e384f709ea 0x210436885d11346 0x1b1441886c71032))))) (q (q (q (q (w 0xc17b80cf0a8e 0x1dcc38c876f0ef6 0x44c3c1877f00aa 0x8c01c87768047) (w 0x1b4436785e9108a 0x1dfc3b7877b0a8e 0x8e38c80550ee6 0x1dda073c34d0a21)) (q (w 0x6ac0c2410b888e 0x6dc2fd8251147e 0x115403e82530c52 0x40c2aa824b089a) (w 0x1dec085802d0f02 0x210436885d10ede 0x1b1441886c71032 0x1dfc02a87730a9e))) (q (q (w 0x8e02580230006 0x12e151835105b9 0x156226845505d1 0xf12085c7a50221) (w 0x44e2a2837f01f2 0xdc401f80d515a5 0x12c1ca86d9061e 0xfe1ab82a305f2)) (q (w 0x1aaa025c42307a1 0x139400540d588ae 0x13e4227832e823b 0x5ee4188817060a) (w 0x154c39688e50a95 0x6ec13782850b0a 0xb4392844704f6 0x9dc273827d0e62)))) (q (q (q (w 0x25cc39641858e2e 0xac40b941ab8e62 0x145447185af047e 0x114c3918377078e) (w 0x1cc438b891d086a 0x6ac392872d0a86 0x1c9c505872c8357 0x9bc0c2872f0356)) (q (w 0x15e20d5c27d0e62 0x94418786bf070e 0x142432d86410426 0x94c314865910a6) (w 0x40c40f85f50b26 0x210440c8831101a 0x1b143678455089a 0x842a3891d0d8e))) (q (q (w 0x15540de87290e3a 0x6ac001872f0e42 0x9dc13e8731030a 0x616396826f0e2e) (w 0x3a0d5c17311c5 0x464147400f8aae 0x189c549407980f2 0x84c10a818305f6)) (q (w 0x6f6113822b0a46 0xb8c16e801b00d1 0x1fec1fe87c48037 0xc240628a3a80d3) (w 0x83e2d8802d0ac6 0x10d423a812708e1 0xd5c28884ed0b52 0x13b452a41278e7e)))))))) (q (q (q (q (q (w 0x200c2918193095e 0x9343cf87cf044e 0x9ac39f81bb03ba 0x1a7436885d103e6) (w 0x1d6c4df85490d8a 0x20ac26d81268327 0x83c42286b70326 0x4542a486cf0d9a)) (q (w 0x16c43ad826904d6 0xab2093c02d0f96 0x64e0938837018a 0x20dc18d893b03d1) (w 0xb40c98127129e 0x27bc062829c824f 0x11043de4127824e 0x38e07186aa8327))) (q (q (w 0x26e201ec03d1585 0x26a0ddc4dd0802 0x118c005409b8056 0x151450d420f88c2) (w 0x9a617383ec847f 0x2c2137c2e705a1 0x7cc11a40b188ba 0x1be29e806e846b)) (q (w 0x80a118c53b0461 0x133416342038ac6 0xa1629f831c84f7 0x9fa147c16905a5) (w 0xb0c0bd427f89ee 0x33626580cc82f7 0x36214cc3f30f39 0x2a605489af0806)))) (q (q (q (w 0x366112887f0455 0x15dc1f7851f11b9 0x5fc25284db0afa 0x8a206cc81901b2) (w 0x76065810d003a 0x352112c23710a5 0xddc0bc40d588b6 0x1c3c2ed88f282f3)) (q (w 0x1f4c41f87e8846f 0x13b408a87468587 0x16c47887fd086a 0xaf43b380f109fa) (w 0x8dc3248115902e 0xb4603a81f0858f 0x3c408a85df0219 0x1f4c0ea8a870172))) (q (q (w 0x456396807302f2 0x7c401580290629 0x1fa40b68115000a 0x126427484c7058e) (w 0xb415e82eb0622 0x1f4c3f4872d0046 0x1620e82ab02f2 0x129c307817f11bd)) (q (w 0x1c3c11b84c70ca6 0x1fa43968023057a 0x107415581790fa6 0x131c2534029800a) (w 0x20419080870316 0xaac002802906c2 0x13c40734005883a 0xae40b8a7e8053))))) (q (q (q (w 0x12404e40818db6 0xc9c2d440498142 0x129421a84e90612 0x31c12c817f02ca) (w 0x9f424d82ab0986 0x6a40e8814c810f 0xc242d4856b0a02 0x158204ec27d0936)) (q (w 0xadc073c37303ca 0x10d41ec83ad1052 0x21c3a4816b013a 0x17842ef8859102e) (w 0x1d9c3f782ff021e 0x4043fd80730f5e 0xc00287d30e5a 0x16cc20e82ab02f2))) (q (q (w 0x5e43e9872d01e2 0x1f4a043c41d0556 0x1074155817906b2 0x27441d38346813b) (w 0x216403981e5050e 0x45632c863b102e 0x17d40f081e71325 0x18a408a82130c32)) (q (w 0x20c4327824b0c0a 0x177c2f28819102e 0x1d5c04e810f0bc2 0xbfc04387fd0aaa) (w 0x12a43d787ef070a 0x1cb408087fb00e6 0x107415581790fa6 0x21e0118003000a)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,52),(2,1035951623649206392),(4,163),(5,14631420108),(7,1711436583985127484),(8,1013427578130604118),(9,9798992004),(10,9445746394416463192209),(11,1657393387718156329),(13,123624766480033544593907730),(14,93097618525725993520513029),(16,8120885333),(17,40),(19,7674638256168252850309),(20,202317388111951),(21,227055258755097),(22,2072801),(23,77077544414123639885365410),(24,1261030437330010129),(25,990910679573217413),(27,1477224662806241285),(28,106395802780203537243062297),(29,933444573017629185165880631321),(30,732949363769258257375692136484),(31,462838519429349459609537343178629831999541),(32,139102516093015),(36,7674638256168252833927),(37,8052958443916356020440079561826310),(38,6494006103054195196039),(39,886442145340542844564186873926),(40,15385147559110341468186),(41,3449191),(42,15053115179580162408514),(43,68312426258419626032734356),(44,1148541614467752086),(45,1540282755446259737),(46,846835615589746799793427546137),(47,7674638256168252850185),(51,10330415394599735599109),(52,1135023662383767645),(54,25300377617),(55,1153061707776221399),(56,1657505002643857425),(59,68725181423645),(60,58488567378209362450399145763029745696),(61,8120508433),(62,210015244730415),(64,209463072710681),(67,1013427027905019936),(68,210015244525627),(69,968382232652865668),(70,544992185599803414),(71,32039855025575894637199399),(72,886442146226130697281895981126),(73,15436669071),(75,14021002745424701399048),(76,572025880273592390),(77,62870230766160705739653253),(79,1585335794821480533),(83,17114603739),(84,20771641845887110492248708886361587716),(85,314474553374853472174760861705),(86,64382863906313925882445969),(87,139102583947384),(88,1148541615004549206),(89,14094969866802267029551),(90,69827109330976),(91,9445881510652964200638),(93,10330559516385485201430),(95,436896997979791385),(96,16980435031),(98,17114833103),(100,1144031967324389497),(102,519972560685230348484112524615078029770796),(104,1148557007630491810),(106,1013432526134935672),(107,111232096363470263503101960),(108,8458527444099114428100972563103797),(109,54504352029562670621589363097424175112),(112,1720444885033271343),(113,68010121106633660036661368),(114,1139527814250373253),(115,31243031957003967360771098210976375537078190284825),(118,15089828501747556081668),(123,1788117074863382532),(126,8117414157133615890459),(127,1148540514956050552),(129,1711554783766814797),(130,812155164624347527336851349525),(133,1661845856363642888),(137,122060220711059),(140,193520556695584),(141,14499438108649850052614),(142,139104127500494),(143,1013430327111753876),(144,547226323740569426758552666252),(145,3579091735397427126297),(146,8302007727800557142149),(147,77078356016770753403199529),(148,138552828133500),(149,117108525670534),(151,2535528999559530106184172130435080),(155,9445746397715736731805),(159,876630),(165,14093884498194371297303),(166,102266259734690),(167,9298203972522273767557),(176,38387305910391853193617452),(177,2515281262251981731506388558430236),(178,232759023736076107084845989908),(183,126035128822244115048996883),(184,11363464594522804396052),(185,14429642884),(186,26643054691),(187,1148544363917795462),(189,15237582630763155349583),(190,1333162799232499737),(194,1564696),(195,572025880273846332),(201,1008922871139590228),(202,32038674249289998237229062),(203,3468379732013882777625),(207,4575283464424686731308),(211,1261055727171215380),(213,9076811516241478590596),(214,37480611392548597035008028),(215,84634179273845880473698312),(216,6383294111765480226956),(217,10920711204958843764741),(219,37782953658532082238308398),(220,69827109330969),(221,4686036001307006468173),(222,59489200056007330630532099528118837268),(223,121510330744989),(225,202317522141229),(226,1585320401323122775),(227,114859316629765052390809620),(228,15384998935372755279892),(229,37480722203628425615786028),(230,4612231004563391619097),(231,1153051809486839968),(233,11074117764),(234,127558517031044),(235,38388007003778938984808514),(236,16040190086),(239,633901772789628505770020831377),(241,8707881137266933473476),(242,11363433067675876794373),(244,17114833118),(245,1148541614534811808),(246,1612345296145604655),(247,1071983718196265132),(249,1139537163924217958),(251,1139533865389334624),(252,1787965337627672585),(253,8301958159064376705157),(255,69825901371479),(257,1148557008100319394),(258,102266460979345),(263,140202699579596),(267,1459212463857246212),(274,4259943249667425790979217374909957042436784172),(278,15975119076206586167301),(279,2150158270771006118239077379776518),(280,9445881522747994726607),(282,1139537163924963430),(284,141304223744096),(285,4612122919274396909628),(287,968371787560828991),(288,11363433064927097757716),(289,130870721258093759498174490),(290,124825391345890243123552265),(291,1540298698364862486),(292,1108009767241474203),(293,1711436586065240109),(297,517249969381982002508687944186045084901422),(298,4612240021110173220910),(301,1787975236655292420),(302,572025880273756245),(303,911234490275600572310266429481),(305,463924093771784214),(306,252565762797351157964002607108),(307,9445881510652964102334),(308,68177841807427),(310,1842008532686258180),(311,68177841971287),(314,1477228511097069575),(315,12819202210),(316,8302025744948517314766),(317,38085258954455229361668140),(319,38388006958742391747002426),(320,9408852909568586023069),(321,1477237308465479748),(322,9445881521099196694690),(323,69294386217543248529812264674453372978),(327,77380661308244735986737297),(328,32039855016569794759639046),(329,188022797295683),(330,423386195876323335),(331,26106183779),(332,1585335794821455904),(333,1711436584253612092),(334,139103053660317),(335,11363757328498918924313),(340,12027736550504854511622),(342,139103053717710),(345,116561924366468),(353,126458199531640),(354,99143871090418703721881604),(357,9408852906269715611783),(359,37780887443024900887068680),(360,62871743399174749788618884),(363,7464194160325571712986632149139500),(365,9408839394920943370390),(372,15053020595190753755202),(374,8276094665860381450283442688770080),(376,7464194160325460987491691713216556),(377,1585335794821341216),(378,2150145892881844370974055009206316),(382,7637744768020833730696),(384,1459212464192790532),(386,1720444885033164879),(388,140754603163870),(390,1657381293090267177),(391,99143944944950097314693188),(393,1261037034399776773),(395,1540300898462031959),(396,968378385436033159),(401,1148548762098712766),(404,85769960300569),(406,1012719580152844824450391343129),(408,56494339984085082871225853295850856454),(409,1842030525603495980),(410,227057674674255),(411,1585336894333091919),(412,990910129816969349),(414,553996086655246361),(415,6509887521),(416,31133049971380634846961686),(417,1860043277463117903),(418,53332152754201),(419,12102523324816919953412),(421,812114055796262785337379569668),(423,193520556802127),(426,66526963810329),(436,9664012297),(446,1139533859148005463),(448,3121461),(468,20771337599839837449923810689938718761),(474,1477234009930588168),(475,963856087936049173),(476,8265145763751085457574),(477,69827109330973),(478,999917878962077846),(481,3121521),(484,123615100264526885496700934),(488,102762605791365006471888902),(491,4649875532691232542928384145858649373337337902),(494,123151745458197),(495,126035018123768025208995866),(500,990910129816895621),(501,1787965337627713540),(507,6936846556150166631343406427873284),(519,210023767433310),(529,14647097636781151133702),(531,12987052816778924785727),(543,544974042382540825),(567,10920756244804012417032),(590,6003845802397697481859374094794756),(597,7647077554179324191286883371974681),(602,10330604569975421575193),(606,9445881505704490549398),(607,10330568516987066195975),(609,11363757328497979400217),(612,1711436585125765173),(615,196819762864198),(616,572025880273862750),(619,8032745365302281415640391833042985),(624,85772041625732),(629,138554371571884),(637,314470321470415540720478142508),(638,1540300898461999129),(643,131407076245678),(650,8523409190731657134287),(659,1878068121400131634),(694,1013428677710028948),(696,4612240027708249514004),(701,1261055727976554521),(724,1153061708313116862),(727,9076811516241478590662),(731,1720444885033345118),(732,1751936540138848260),(733,3481897),(735,1787965337157812228),(736,4612100396326377136148),(737,1751958533056086060),(738,1823994134176776196),(740,3121495),(741,15385147558008749203476),(742,1481754102903472153),(744,3547445),(745,1589824000614776857),(748,126035128804232467466305562),(749,79172890468361),(750,945862662689535294306750668894),(755,3514649),(756,3547417),(757,9371648620262064889941),(759,3514653),(761,16979255381),(762,1720444884831682607),(764,21104030009140724628202379155176013868),(768,3252519),(769,1720444883556876379),(770,1540300897656692758),(774,2433305),(775,3547433),(776,14094969866804146307119),(777,126035017979635242799374362),(778,1783483730447679532),(780,1819512527466643500),(781,544968543817842708),(782,14499618272979467206722),(783,63140905975320217622842283363563749439),(788,14942340130748496445506),(789,124826092304153396034289690),(790,1783483730447704105),(792,119688268305299409180672066),(794,1040450275608535175),(797,3252549),(798,3318085),(800,3252551),(806,77378263010813479612579997),(807,3481929),(808,8120721416),(810,3318109),(811,27381252195),(812,14610298737421724516418),(816,3579082704007507157012),(818,15384967400829044949012),(819,14647106646730057334788),(820,12101528030948404568089),(824,3449175),(826,3514711),(833,1013429776952729720),(844,51177427936563469212387987540404125700),(845,51177427936563469212387987541813526534),(846,3383655),(848,544996034964373574),(850,1531274456948449300),(853,119860593524856),(855,89767428002753391838396436),(856,4686022493256701829161),(857,4612235518062315143248),(859,3481969),(860,9076870067985174544455),(863,1860053722890649650),(875,32039670540121858879045636),(876,180326417072136),(878,2951794321361308139528),(884,4685968442363652587568),(893,3579082725450399875080),(902,139095066730520),(904,12102523324817591599174),(906,2515288693821337065024921461604380),(917,1697925787183595597),(935,1585320400853245984),(939,69824827482120),(958,10330559516384881221654),(976,129757942677603),(980,102266460635152),(982,1531277205727518788),(988,1585320401255964704),(1000,20771337609745775615891122542405337132),(1006,140199679279254),(1011,544988887534706717),(1016,1657368647431487533),(1020,15089733919008555704326),(1024,1540287703718486098),(1027,1720444882952806462),(1028,9408852908468805959840),(1030,3514697),(1035,3383639),(1036,3416445),(1038,4612235510914549940301),(1041,66498963579883003948712076),(1043,1265563178176757782),(1044,1540282755446104086),(1045,1153061709319864540),(1046,1531274456680013844),(1048,3383679),(1053,563017031751532604),(1054,141295700902008),(1055,8523669591),(1056,3416405),(1057,9445881521099197178046),(1058,3514721),(1059,3449173),(1060,732949363068061302342146899973),(1061,990910679707459732),(1064,4464503915840610148361),(1065,262470492037476332793191841836),(1066,77380661434359820144066734),(1068,3416373),(1069,3514709),(1070,544989986912116756),(1073,1130524467044843668),(1074,127558517137613),(1075,2531625),(1076,262470492037476332790977060868),(1077,1540282755445891091),(1078,3449161),(1079,7268454065887833751560),(1080,3579091732649788833800),(1083,210015244501051),(1085,262470492258846274375257702404),(1088,37783433305410893599178784),(1094,12544222866021097578525),(1096,37783433354950489835978772),(1097,193520556802080),(1098,12544200349122673680409),(1099,1148555905367113890),(1101,66498779238544706290983045),(1104,180326417088520),(1105,1477234008789426201),(1109,180326417088580),(1111,4058770138308480204832),(1112,436899746087698440),(1113,1391626030229389320),(1117,68010120926460533521105029),(1118,1720444882952634419),(1119,24696938576),(1121,1261030437799796756),(1123,15237452008780970213426),(1127,544958097047887892),(1129,972894631594459229),(1132,15790975927630359339028),(1136,1126035161941188755),(1137,9076811516241478590614),(1139,1261030437799796758),(1140,1333091880732508185),(1142,24696938593),(1144,15237506057473788264470),(1146,1720444884832018526),(1151,9076811514592278274246),(1153,8191327264458146873464),(1154,140204511600855),(1155,139646030569559),(1157,89471357796387604540751878),(1159,572025880273715260),(1163,544992186069606422),(1166,572025880273731646),(1176,544958096846561300),(1177,1261055726097432584),(1180,1148541615004549240),(1183,1720444885033402430),(1184,138004548583588),(1187,1711436584052031547),(1193,1711436584051941421),(1194,10330559509787811454981),(1197,544953148775776264),(1202,990910129817288852),(1203,1477224662940590105),(1208,990910129816248341),(1210,14508622630532926236950536),(1214,1720444884026376251),(1223,122408425186410819356295234),(1224,2535563671855448907461402672087084),(1231,3579091711206761898004),(1232,69823657410009289765077124),(1233,1720444885033402462),(1235,14351958738799039660036),(1236,1477224662806372377),(1239,563016480049487932),(1240,79172890533913),(1242,193520556818524),(1243,544988887400448032),(1245,66526963810336),(1247,1148557008704086178),(1249,196819494387791),(1252,9076770979996407218326),(1253,140204712829085),(1254,12544200348022960726041),(1255,1720444882952806479),(1256,56826646987983072070380302455355416580),(1259,1144000075715584033),(1261,572025880273862718),(1262,1126035162276708530),(1263,1261037034668236822),(1264,193522570108945),(1268,8120721449),(1271,140204712886429),(1281,186922681524277),(1285,572025880273805374),(1287,1153061706366836926),(1289,202317522370657),(1297,968378385436033174),(1301,32040297616812779986280454),(1303,8377269068684285226894576910385174),(1308,14021002745424701399110),(1310,119860593524760),(1311,1387177408666705956),(1314,16040902799),(1316,544953148775776276),(1320,202326179414096),(1322,17114833134),(1323,972894631594852373),(1325,1139534415213011092),(1327,8302007728900605714580),(1328,8302007727800892760212),(1329,122603667464224),(1331,1540287703248683030),(1332,1148538315932745878),(1339,202315508604967),(1343,188022595969049),(1347,1022438075987951764),(1348,1585320401457225760),(1356,202317522280496),(1359,1148557007494807576),(1363,2150173130585465956269840052797468),(1366,262463237744567271133242507268),(1368,1540300897388216345),(1375,77379554490085665703985309),(1378,10330559516384411435016),(1382,13208364209365737398313),(1383,1387141674135879699),(1388,1333091880732491801),(1390,1711437685778645052),(1391,13209409048328652177495),(1394,1585336894333091927),(1399,14093884496543895789647),(1403,12987985061900783452168),(1404,1153060609606656157),(1406,1153061709319610556),(1407,123153356152919),(1408,1107989973079081011),(1411,1477234008789426183),(1414,122608030015634),(1423,1148557008704340130),(1424,1387141674538803220),(1431,119861063303365)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2508838 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ea412482610269 0x1d2406e80130092 0x544396839702a6 0x208c1944049812a) (w 0x150c0a8886311c2 0x25402489b0812b 0x1cb404382ef0936 0x142a1841d0556)) (q (w 0xc7c0e984a48093 0xaac002849b0092 0x1d2406f81fa8093 0x21c0a8804902a6) (w 0x1a0c4d840498e5a 0x1cb404382ef0092 0x21e1a686588093 0x9d417185bf06a6))) (q (q (w 0x2e405e83a30542 0x2561898073021a 0x66c0a681170025 0x273c26b409d8332) (w 0x2ac4207887701ee 0x205c302883108a6 0x405588488203 0x4561b985268157)) (q (w 0x180407b80ab0045 0x16dc070824b0c2a 0x206430780210aaa 0x103c36888170d8e) (w 0x20c422988770b1a 0x1c82055c54b0d8a 0x8d208bc72f0082 0x5e61d280c10082)))) (q (q (q (w 0x20a400e81010045 0xa4c055811701e2 0x174440b86b708a6 0x1b4436286cd0bd2) (w 0x762c6854b0042 0x3dc000806b1091 0x11540db40ab8c02 0x104420e8a3c81ef)) (q (w 0x1cac09f861e8203 0x20642778a0b0b6e 0x152436288310d8e 0x404019418b8aaa) (w 0x51c0a485948353 0x4b6113812d0a3e 0x2c820a3c03309c1 0xf24174414984a2))) (q (q (w 0x7460db84dd147e 0x74e00b827b0a21 0x1964000825b04e9 0xc020e8c4dd03a2) (w 0x22cc11541e78c7e 0x186c0748b0083e3 0x9ac3a080c713be 0x153436885e9049a)) (q (w 0x295442a81f515fa 0x7dc001853d04fa 0x2cbc215896483eb 0x118408e882a846b) (w 0x4760688203055a 0x13a40c482af1281 0x2c0b98501005e 0x99c2d4852f0a62))))) (q (q (q (q (w 0x9f418480a7097a 0x99c05b800a8313 0x8de0b5864c816f 0x39e400852501cd) (w 0x7ae05381eb0015 0x1e9c3df80390e4d 0x30c1c6801a84f7 0x30e0e087f08037)) (q (w 0x21720e0c3d5118d 0xa4e4e180290ae6 0xab61b0835f0015 0x2a157c29307a1) (w 0x1c942d880c503ea 0x23b401c40c58fc2 0xb1e016872e83eb 0xfcc200857305e1))) (q (q (w 0xfd42b982d685a7 0xb5e0ac872e85ab 0x3440378af90015 0x34600485b10ac6) (w 0x1df408c87b910d1 0x211436885e902b2 0x843e542e78d9e 0x46010801085d7)) (q (w 0x64c0ac8a8900b9 0xd8a02ec7bd0f82 0x28417e81db0622 0xa7421940a18106) (w 0x80c58f8afd08c2 0x16c41188009137e 0x76e1608b068327 0x34601c80d10e25)))) (q (q (q (w 0x80e0ac895505cd 0x7a421a87e701a1 0x1b3c42286d10bd2 0x153c36388411406) (w 0x80a068c5f3027e 0x210450186d10bd2 0x34409342038d8e 0xcc2068c0230be6)) (q (w 0x40c0ed834f0876 0x8c61fe8a03013e 0x17a411880390e5d 0x211440688190da2) (w 0x1b1c4208a030d9e 0x8c010813f0a9e 0x1d3c101403981a2 0x1b3c42282d70e5e))) (q (q (w 0x1fac01d87268407 0x84068813f0072 0x1bc06240398a9e 0xee2c6856f0472) (w 0x6f414983a905a9 0x1b1c40c85710496 0x1b3435b86c50d3a 0x153436885d10292)) (q (w 0x31415785c0818b 0x1b442f480bb01de 0x1b1434e86c71082 0x1e8c2a686cd0d6e) (w 0x1f841ee87250fb6 0x8c3ec82eb0076 0x1ec37b40398072 0x1b442f48369158a)))))) (q (q (q (q (q (w 0x81445d403b8a9a 0x291401d80c582da 0x12f42d480e902e6 0x24482827d0ad6) (w 0xe42d9806f08ba 0x4401c403b8046 0x94430940398076 0x68c10081b704aa)) (q (w 0x97c03288a1008e 0x18a432c86ad0096 0xd3c213843b027a 0x1adc40686d10c1e) (w 0x21040818a030d9a 0x211404f86c71032 0xd5c4db854f0d9e 0x12e10c87dc8077))) (q (q (w 0xea04fc19b0025 0xaec170403b87fa 0x80a032c34d00ca 0x8c2a780390326) (w 0xea068c3a5027e 0xe401dc4a90b1a 0x34401183a5027e 0x64e0c9803881a3)) (q (w 0x259c1c8834d0c61 0x6415a836b07d6 0x3a44d083bd077e 0x280c00483cf0176) (w 0x6629d83dd0e4a 0x259c21f834d0521 0x23a41f5862c8347 0xee41c9818d054e)))) (q (q (q (w 0x68c15a83c106d6 0x3ac077813b00a2 0xf3c05d88cf01d2 0x1b3c406860f0bd2) (w 0x1c9436388411406 0x1b442e883dd0292 0x6423184350a9e 0x17a401c853b04fa)) (q (w 0x1b1c42086cf101a 0x153c36883a5027e 0x34401181930fc2 0x242d981888033) (w 0x6600c845d0072 0x3460118021024e 0x843e587cf0075 0xe406881290046))) (q (q (w 0xc00c80110032 0x6628a800a8023 0x20aa01cc2f300f1 0x11cc1f784e50b62) (w 0x1b3c422872102b2 0x7a421a80110a9e 0x196201dc1e9041e 0x2f42df826d05da)) (q (w 0x19c0878a4900c2 0xa6408c86d10bd2 0x21a42a786cf108a 0x17a403381190532) (w 0x1b3c42282f30da2 0x1f04030c1590a9e 0x1c8401d87c70f36 0xc01180110f7a))))) (q (q (q (q (w 0xc406287028077 0x3a407d817303b2 0x9f425e85a90ad6 0x1c842d98905014e) (w 0x242a786d10bd2 0xec22e80230022 0x17a402e81788077 0x211436288170da2)) (q (w 0x1eec390854b0d9e 0x8ea02ec0110076 0x28ac0478251086e 0xafc15e835714ee) (w 0xa5c0b785b880f3 0x60c10b86390b86 0x1e447481a10402 0xaf41ab801700e6))) (q (q (w 0x35c0e94079857e 0x1e426e84c9011f 0x228c4d483b5057a 0x1e640c835700e6) (w 0x1c8402e80610f8d 0x8c3de879b0f82 0x1f1a02ec0030022 0x4439040c5805a)) (q (w 0x16cc00a81ea81a3 0x1c0c1e5801582d6 0x3c42bd80310e7a 0x1eec2a686d10bd2) (w 0x17401180110076 0x251a008c00301a2 0xbcc434403184a2 0x1b442f488e70232)))) (q (q (q (w 0x1b3c42281590532 0x5643688073045a 0x100c19c87128077 0xce4009405d87de) (w 0x4a655383d681a3 0x12aa0b7c1f905bd 0x7a4397835705ae 0x442a783770a7a)) (q (w 0x7a43f041898046 0x1e8429341898312 0x5fc0c180a909b6 0x156410984c904a2) (w 0x1b442e88a3f0292 0x2a62a786c71032 0xe1438880911471 0x294419141938022))) (q (q (w 0x10ac21d814f036e 0x55438980df07d2 0x11c41ab856f0072 0xae41e2817300ba) (w 0xccc31f8193056a 0x1c9c0ed830d0152 0xddc1c2853d098e 0x20644f483a5027e)) (q (w 0x2034362869d0d8e 0xd5c00b86cf108a 0x442a786cd0d6e 0x126c06c40398046) (w 0x97c150857300bb 0x187432086a9061e 0x26dc14c81190cb2 0x1b442e886c705e6))))))) (q (q (q (q (q (q (w 0x1adc3678845101a 0x12a41ab854f0d9a 0xa8409589648233 0xb3416488ab037e) (w 0xddc29e83c5056a 0x9340da81208327 0xfa415880d9005e 0x174436383770936)) (q (w 0x1fc0d880090da2 0x5cc07c812b005f 0x1c4c37b819301f6 0x4640a8815502b6) (w 0xe9409f83770b1a 0x153c367880d13d2 0x9f401c80110046 0x6241d2813f00c2))) (q (q (w 0x75201cc02313d2 0xd241508497004e 0xa2c4b3843f009e 0x12f415a80930512) (w 0x131c1bb853d078a 0x9e13e80110046 0x129c522833b0135 0x6c40a784eb0646)) (q (w 0x1d0403f81bf0856 0x2e44b282b113be 0x256c08682b102a2 0x9c074817301f2) (w 0x1f6403d870704fa 0x17a40c4856f098e 0x2034362869d0da2 0x8c039854f0d9e)))) (q (q (q (w 0x9e00880390e4a 0x43c05e80ef0695 0x1b442f488cf00ce 0x1cc2a786cf101a) (w 0x4ac0df8964809f 0xddc1e282c9059a 0x96402e40618a7a 0x10fc15080610e82)) (q (w 0xddc29e83c5056a 0x1b1c00887250312 0x8c2a786d10ba2 0x1d0202ec0270072) (w 0x2e40638707005e 0x43c086815102ae 0x174074817301f2 0x1c940c48073004e))) (q (q (w 0x153c36885e90022 0x9e00180390046 0x4c39385150351 0xddc165805901f2) (w 0x12a40bb4013878e 0xb2c29e85af0026 0x4401383c706ee 0x17a452b810c8027)) (q (w 0x1cc150854d0da2 0x8c1bb8013087e 0xad402c80e9078e 0x9c008853d0b5e) (w 0x9e0aa8a9e8027 0x2e4017cb2f12c9 0x17653180128073 0x4402e80270e5d))))) (q (q (q (q (w 0x5c16981bc804f 0x2942030c14906ae 0x66c06c84c50ae6 0xecc03087270936) (w 0xbc1cd80b90256 0x11841bb853d165e 0x1b442e886c713d2 0x1adc47686c50d3a)) (q (w 0x55438981bf0d9a 0x118c008802700ba 0x1b3c422835708e2 0x4c21a80230a9e) (w 0xc009843506aa 0x4c22e8725004f 0x31c11a874080bb 0x2c00888cf0172))) (q (q (w 0x8c02e846308c2 0x186009845d004e 0x1360c6817d0099 0x89c586824d0269) (w 0x13418c82110432 0x2e409580dd04fa 0x118400580850856 0x1c1c215802f08c6)) (q (w 0x5440a981570e82 0x1184005801100c2 0x1b442e8860f08c6 0x9c011805d0a9e) (w 0x4e001801308ba 0x1cc2013c5eb0f91 0x1f22017c013016a 0x17a400987b703ea)))) (q (q (q (w 0x1adc36788450da2 0xbc0dc854f0d9a 0x1b1441880b2805f 0xba026c6cd0d6e) (w 0x6c1c9402f867e 0x1ac36b82e9071e 0xb7417182ff0572 0x6e15082b30f5a)) (q (w 0x17a44f481f50e61 0x1b3435b88450da2 0x4c017854f0d9e 0x127c01a801a80bb) (w 0xfc41ef401b8942 0x15744be823d0872 0xa9c0cf81cb0dae 0x12bc0ce82e30546))) (q (q (w 0x136c00d84971386 0xc3454c8a130386 0x21044f481db09de 0x1b14418869d0d8e) (w 0x1b3435b86cf101a 0x17a413d83570a9e 0x153c36788450da2 0x131c1d2813f005e)) (q (w 0x6e02e825d00ba 0x1b1441885dd1425 0xf201ac6cd0d6e 0x214c30082070302) (w 0xfec01a84f509ae 0x11c402683ef07e2 0x1b4430784470112 0x1b3c42286c51062)))))) (q (q (q (q (q (w 0xd5c2a786cd0d6e 0x8fc45e403d84d6 0x27a401e404d8422 0x6c25483a5027e) (w 0x80a01ec02f00ba 0xbc2a7803d04ba 0xf602e83a5027e 0x211401389d708ed)) (q (w 0x93c11240278d9e 0x72428e836f007e 0x34c120888d066e 0xfe1ab884107fe) (w 0x12a401f81b90e25 0x203442286cd0d6e 0x174436288310d9e 0xd5c01386c70da2))) (q (q (w 0x4fc2a7801b007a 0x4c01789e9074a 0xae428d86a08037 0x2a62013caef09f2) (w 0x190a017c4f70402 0xe7201ec2a90236 0x51c1ce403f8256 0x1f141bb83c700b2)) (q (w 0x5644cf405d880e 0x95c0b84061888e 0x26e22a88528127 0x1a7435e82d50379) (w 0x64447486070c1e 0x524049809b0402 0x44204dc40507ea 0x18942f380bb0286)))) (q (q (q (w 0xb04117409b8136 0x173436c40b38572 0x18405c89650542 0x1f7c1ab807307de) (w 0x9410b40d38e5a 0x34e0698022804b 0x34c3fe883d0239 0x1f7a069c0090ade)) (q (w 0x48c3e240d9888e 0x8c06c87df0e5a 0x27bc3fe40dd81a6 0x1f141ff874901ba) (w 0x34e3ef83ef01a6 0x1cc1ab886f12c9 0x3640ac80610172 0x1fec1fe87c507de))) (q (q (w 0x1f7c39680d30046 0x984586813080c3 0x1c0b3889b00fe 0x32c114400781be) (w 0x44203fc217004a 0x11142f482e90ff2 0x1b74438865301de 0x5641ab80731146)) (q (w 0xb6c07d80d081b3 0xe44cf40d18226 0x34421a846108c6 0x1fbc0ac80d9056a) (w 0x10041f787c50f5e 0xff4201874907e6 0x1ff439680230ff6 0xe63ef80d300c2))))) (q (q (q (q (w 0xddc1f780331205 0x1d2420387c5078e 0x18601c802d0ff6 0x34622b845b04f1) (w 0x1fec20387c507de 0xe43a48061005a 0xddc19c890280c3 0x15cc28840d3878e)) (q (w 0xde153803681b3 0x1fec1f7805d0e91 0x145a02ec039005a 0x8241ad81570216) (w 0x1ac44c840dd80e6 0x5240de85730052 0x174402986b70126 0x23d437a86ef0de2))) (q (q (w 0x33c04d80298aaa 0xfbc03980d30f8a 0x1fec39687af0fde 0x1840118039005a) (w 0x52442940538fd2 0x25d42f0818110b2 0x26e03980cf0176 0x37e2dd864f01b5)) (q (w 0x179207cc4f70bf1 0x55c276811101be 0x1cc104835b01ba 0x206426480f881bf) (w 0x26c2f082070a16 0x13d431883eb0176 0x26e20283f509ee 0x180448586650c11)))) (q (q (q (w 0x18c40008183054e 0x1cc06784f50136 0x15cc03286988003 0x52401b851110a6) (w 0x179442c864f0d6e 0x10141fa80cf0bc2 0x1a6a01bc2070402 0x1bc42e886b701b2)) (q (w 0x50c0a085970dea 0xdc05d88c301de 0x1ebc3f78201040e 0x5043744037819e) (w 0x17a405d88c30286 0x33c01b85170d7a 0x94c1c08148806f 0x804103850f10a6))) (q (q (w 0x2b3c136409b8aaa 0x26440c781830ae6 0x52447481a50a26 0x21642dd86b70126) (w 0x1cc06785e10bca 0x36620283f505d2 0x5040c186af1215 0x3bc1f5814301f7)) (q (w 0x26c06c80bb1186 0xdc1a686310c02 0x1ebc3f780730002 0x1cb406784a90046) (w 0x1fec3e2840507ea 0x14c0698039005a 0xe43fe806107de 0x3bc07d83ea80a7)))))))) (q (q (q (q (q (q (q (w 0x180406c80bb1186 0xdc1a686310136 0x1fbc03980290002 0x1f141fa80cf0f5e) (w 0x10d406a80d105fe 0x8c39683ef00a6 0x1ff401c802d0ff6 0x14bc43283648003)) (q (w 0x1a0c13e8309141e 0x16cc22e84c700de 0x1c3c05386828053 0x126c06f845d0502) (w 0xf1c3e280cf0052 0x1740b58281091e 0x429e845d0b66 0xe439683ef0046))) (q (q (w 0x3600688228003 0xa612882570c29 0x1d240af80c70cc1 0x8c3ef872d0002) (w 0x19844b886fa806f 0x10b40ac835700e6 0x8c3ef872d0002 0x25c12d862c8073)) (q (w 0x183c40c886d15b2 0x1a2434582510446 0x1bec44080cb0d26 0x1cc3f786611126) (w 0x1fec2aa815906ae 0x8c00087fd0072 0x1cb43ef8037070a 0x3fc23182348073)))) (q (q (q (w 0x239c07482db14d2 0x2e434982b50bd2 0x433088931162 0x1cb401c815900e6) (w 0xde01b80230fbe 0x8c00081590cc1 0x1cb43e280cf0fbe 0x3440694037806e)) (q (w 0x4b408340398842 0x1bb437385d102a6 0x172c2bc85e70bde 0x1cb4000825911b2) (w 0xe43a440538aaa 0xb43fd80530073 0x31c01c4053806e 0xdc396807300a6))) (q (q (w 0x31c12c812e8073 0x4dc074874902a6 0x1ff422e85b300b2 0xb43fd80010072) (w 0xdc1e3872d00e6 0x268c13980f68073 0x15d41b7827f019a 0x206441883910206)) (q (w 0x9442f085df1082 0x155406785c104ae 0x9fa029c0010f5e 0x165c40385750c56) (w 0x198c42d88310dca 0x18b437440598aaa 0xa9c27a834d0b7e 0x3bc02c839507a2))))) (q (q (q (q (w 0x50c0a0813b01d6 0x1fbc02988c30176 0x33c2e082510f5e 0xe43e280010e5a) (w 0x14e01b802d0ff6 0x15ac27680dd0f51 0x9f448285a9051a 0x14c3fe845d0b66)) (q (w 0x17043a4824d02d6 0xb43fd800100ee 0xe43e280cf006e 0x532000c0230e5a) (w 0x2444b40378012 0x14e00482048073 0x77a02cc00904ed 0x24045405d8012))) (q (q (w 0x1be004828480c3 0x27203bc009046d 0x54c3a040098012 0x854012816e8117) (w 0x196431d829f0986 0x574084409b8812 0x1f7a04ec70f0bb6 0x30401687e903fe)) (q (w 0x35600087d301a7 0x1f4a06ec0010585 0x3ae3968001068a 0x1d2438780c701bd) (w 0x3de3ef816b02da 0x942df864f04e9 0x7c410a85e50306 0x31c03982cf021a)))) (q (q (q (w 0x242a012c63b04b2 0x3b40c184c310ce 0xba4300802501e6 0x1cc1fc84090cb2) (w 0x185422980aa804b 0x1aec06b824b0992 0x20343078819102e 0xb8c329864b0c92)) (q (w 0x1fbc18583070606 0x1ff42aa80010fa6 0x18f416285c481af 0x21dc07080bd0c32) (w 0x1bcc08683130496 0x19d42f488190c9e 0x2ac433b866f0ce6 0x2a9c22483d501e2))) (q (q (w 0x15541c2802501ae 0x1f4c25480730eae 0x1ff43d787ef0002 0x264410080d881af) (w 0x21640a4809301f2 0x2ea06cc0cf0bc2 0x1f1406c80ed81e2 0x1ebc06e80eb01ae)) (q (w 0x3543fd87570fde 0x1cc00087d30ffa 0x1f4a06ac72d0046 0x1aaa06bc001120e) (w 0x1fea06cc0e30092 0x43e987fd01a6 0x2744078831281a7 0x205c37385e908a6)))))) (q (q (q (q (q (w 0x1b6c19a87ef0f5e 0x1cb400087d30ffa 0x1ff406985550af2 0x1c401140dd81aa) (w 0x1b8443686e70c1e 0x7ba071c6e30d6e 0x186421080570466 0x2e406385c50e92)) (q (w 0xafc34d82a1054a 0x259c00b89a9056a 0x38c387816d0046 0x144406b84ed10d6) (w 0x17443f787af0c22 0x1b6c41888170dce 0x1b8c35b86e110da 0x1b944228ae50fbe))) (q (q (w 0x1f4c3fe85550af2 0x126c1a984dd0002 0x34c39687e901ba 0x22543e2405781aa) (w 0x15e4370884700ae 0x35439680010fa6 0x15e3fe80d30aaa 0x1bbc30786710155)) (q (w 0x214c32c80e10dea 0x35c01180730eae 0x1ff43e987ef0f5e 0x1cb412b82510002) (w 0x27a06bc05701a6 0x16fc44d84c50146 0xa9438784ed0a86 0x1c435982b5057e)))) (q (q (q (w 0x8c26b89671352 0x94412687ef0f5e 0x1b9c307835305ca 0x1b8c35b86e110da) (w 0x2b943ef842102d6 0x13742ba86e5108a 0x43e987fd0aaa 0x1fa424d82590e92)) (q (w 0x35c06980d50e5a 0x87456c409f80ae 0x7840ba86bf0046 0xcd449f88530cb2) (w 0x137413f860f1062 0x20b4448866b0cc6 0x27c3e280cf06da 0x1ebc02b825104ae))) (q (q (w 0x43e9872d0fde 0x1ff4069855501aa 0x404087d280af 0x2e407e85d88103) (w 0x3c453f810d0cde 0x27e03983730842 0x3dc04f89cd0f89 0x198c3438ae50fbe)) (q (w 0x150c011802b0bbe 0x93412c849b0e92 0x35439680810af2 0x11243f480d30aaa) (w 0x1f4c02b83730ffa 0x20fc3e9402b8002 0xae3fe802b0002 0x295421a84ed115d))))) (q (q (q (q (w 0xfbc41584db03d2 0x2bc4e5874902be 0xb43ef83570002 0x15c2e9889280af) (w 0x1d243ef82bd02be 0x2bc4e5802d0fd2 0x1f4c3fd883d0182 0x1cb4000802b0b1a)) (q (w 0x20629880d880af 0x1f4c1ab80bf0045 0x1c3a04fc72d0002 0x15b415680b901be) (w 0x126c02480f71012 0x16cc05380b70046 0x14ec396809f0fbe 0x1fa4015827d07de))) (q (q (w 0x4341118ad8813f 0x28e03985e90c1e 0x3c40ab88270211 0x123c38785db086a) (w 0x1d242d9816b051e 0x33c1b684070fbe 0x27c3e283cb00d2 0x15bc39680010fa6)) (q (w 0x1a61f7802b00ae 0x1f4a040c0810611 0x5204fc001032e 0x5940ab870f0092) (w 0x2be00087d301e2 0x127205fc0490ad9 0x1cc14a810f0c1a 0x2bc05c80be8183)))) (q (q (q (w 0x1f4a04fc09f0e92 0x202057c00115fe 0x2bc2d980a704ce 0x10d4015827d0fd2) (w 0x206419e85788103 0x1f4c1ab84710d12 0x2da057c72d0002 0x2bc3ef85b3013e)) (q (w 0x27e015827d0e5a 0x21b435b80790045 0x1a24345868d0c1e 0x1f7c1ab84710d26) (w 0x16343e987ef0f5e 0xe1439680010056 0x1c400a870e80f3 0x4342f285bb0092))) (q (q (w 0x26c4060401580e6 0x32c05e8223015a 0x194c35e80150172 0xa340fe80f10146) (w 0x16cc05b802302d6 0x93412c874900f2 0x1f4c3d78081013e 0x9f43f4872d0002)) (q (w 0x3b401140158056 0x33c416866b0bd2 0x43e980150f8a 0x5603480570e5a) (w 0x1f4c3ef80f104c5 0x17a024c72d0002 0x4240b682ad00a6 0x54c47885df013a))))))) (q (q (q (q (q (q (w 0xaf43a480c701e2 0x15ac05380010fa6 0x16a4276853f0b4e 0xd9202bc27d0b66) (w 0x2afc3418a0f000a 0x16a4522805702d6 0x16cc13e84a90e5a 0xac00a8049014e)) (q (w 0x15c002893880af 0xac00a84a90092 0x3c41a08022800b 0x1f4c00a80050f8a) (w 0x299a000c72d0002 0x161b9829b0b92 0x5612583c3002d 0x1ba00bc0c30359))) (q (q (w 0x11c1a3402b8a0e 0x13d422185908093 0x17e216810480af 0x58a034c4b50315) (w 0x33c06383d30656 0x233c4dd889315ee 0x228c039884513d2 0x42a686cf101a)) (q (w 0x27a401d815900df 0x153436686b711da 0xf203cc0010046 0x26a41928081808a) (w 0x10b44b282a1087e 0x33c06387bd0e82 0x27a4467895b0172 0x1cc2a686cf101a)))) (q (q (q (w 0x27600081f706fa 0xfac26b408b8116 0x21dc27a855b03ca 0x50c2cb8595117a) (w 0x2c341e2409f8282 0x10fc51182b50436 0xa84124800900b2 0x4e44b281330106)) (q (w 0x126c04f810d0172 0x10b41bb80e502e6 0x1b442e885e913d2 0x1b3435b86c51062) (w 0x1c1c3ed80730a9a 0x1f640fb854100f6 0x9ac000809d02a2 0x2b604f80ba80b3))) (q (q (w 0x22c02c80af8f7a 0x1b442e885e913d2 0x1b3435b86c51062 0x1f8404e87db0a9a) (w 0x1e43f180230002 0x4063893080b3 0xba421a86028117 0xae41a983c50ff2)) (q (w 0x10fc4d482b50582 0x10b41bb89650542 0x2e406780e90f7a 0x1b1441888cf12b6) (w 0x1cc2a686cf101a 0x1d044f487db0a8a 0x27600081f70116 0x10fc059844d0c05))))) (q (q (q (q (w 0x17c4b283530542 0x10b404f810d0172 0x20c436885d10bd2 0x1adc367880d0d8a) (w 0x1d04039854d0d9a 0x1f6c04e81f70116 0x1f8402c800113d2 0x2bc01180790fc6)) (q (w 0x27a43f08059013a 0x20c436885d10bd2 0x153436686b70d8a 0x1e43f187db0046) (w 0x13d401e40598002 0xf60a5804f01de 0x33c3628831074a 0x27a4039895b119e))) (q (q (w 0x45202fc0010a9a 0x127432b82e90442 0x1f2c19a84bf065a 0x19c46780bd00be) (w 0x183c2f486c513d2 0x20642aa80970da2 0x1b3c40680730d8e 0x17e00087db0a9a)) (q (w 0x142428680a315b9 0xad41e2843509a2 0x259408282a1087e 0x1b3c40686c71032) (w 0x17a408680b906ee 0x4039854d0da2 0x171402481a0813b 0x20ec30c82230c7a)))) (q (q (q (w 0x1b4430789e90062 0x1b3c40686c71032 0x272024c0010a9a 0x1241f7833902e6) (w 0x1f4189810d017a 0x17a44f48385013e 0x1b1441886d10ba2 0x92c03986cd0d6e)) (q (w 0x153436388190aaa 0x17c3ed808b0e82 0x27600087d90a86 0x28e100846f0be9) (w 0x17442f489e90159 0x1b1441886cd0d6e 0x2b6000854d0da2 0x1ef404e801d0f95))) (q (q (w 0x43ed805f015a 0x2a9c182896680bf 0x2f402483d30166 0x27a403388cf019e) (w 0x1b1441886d10bd2 0x1cc2a686cf101a 0x16dc0a285550002 0x22c051805f1416)) (q (w 0x1642aa824b012e 0x1cc03c87e30fb6 0x1b1c40c86d10c1e 0x1b3c40686c51062) (w 0x16600080230a9a 0x6e000801b0e41 0xda02fc0b50001 0x66c2b380750142)))))) (q (q (q (q (q (w 0x1340bf89dd0332 0x1504113822b0422 0x1ae201bc17306ee 0x20c455849b0012) (w 0x259409c81330542 0x13b400b80370172 0x9ac02e80350512 0x1bdc38983ef01ca)) (q (w 0xeec0448185136a 0x17c0a8844713c2 0x1c3439185410036 0x20c436885d10e5e) (w 0x1b3c422880d0d8a 0x1cc401783570e52 0x153436686b70e4a 0x16439380010046))) (q (q (w 0x26d440e87d08013 0x5402b84470112 0x20c44f480090aaa 0x1ca436788450d8a) (w 0x1c94398802f06ae 0x8c2a686cd0d6e 0x1c52004c0590002 0xeec47a89b50ab6)) (q (w 0x1b3c42289e9088e 0x1b1441880270e52 0x1b3435b84ef1426 0x1c8c00d83850a9a) (w 0x1c94398800903fe 0x56000802300b2 0x16dc4c780a90c31 0x6c1c280150376)))) (q (q (q (w 0x7fc26381c30e46 0x2425481db09de 0x1c943988357005e 0x203435b80590e52) (w 0x1b1436786cd1062 0x401189e90a9a 0x560f987ea8013 0x5e3a580410e7d)) (q (w 0x40098041024d 0x24008806f05ae 0x153436686b711da 0x27a401d80010046) (w 0x153436686b711da 0x259a00dc0010046 0x732013c2b7069a 0x2ab2012c001004a))) (q (q (w 0x1cc4b380db057e 0x21ec13a826c805f 0x13fc017835305d2 0xfbc0df80bd0062) (w 0x3c404a8313021a 0xe14012874114fe 0x183c2f487a30fb6 0x1b1440b88190da2)) (q (w 0x14ec363849b00e6 0xf340fb87e10fb2 0x203401180270022 0x4c3e585470d9e) (w 0x96000801b0012 0xaf40008a2f122d 0x7341fc809a805f 0xdcc43d40358002))))) (q (q (q (q (w 0x3c40008313011a 0x19a4013896706a6 0x203401282bd0046 0x151c36886cf0bd2) (w 0x6c3ed87a30f96 0x240098011070a 0xfcc0e2401b8002 0x1ac4d38638804b)) (q (w 0x1941da87110762 0x2ac2008659056e 0x1b443078441136a 0x211401286c5102e) (w 0x45c2a486cf101a 0x1ca4009872306ae 0x8c00083850e3a 0x6c00480110e4a))) (q (q (w 0x7c43d40378002 0x6740ca401f85c2 0x13cc4a984b10086 0x144428c851b048e) (w 0x100426e8a390062 0xaf414182e1003e 0x1adc01280370686 0x205c34e880d108a)) (q (w 0x1b1436786cd1032 0xd5c08b85490d8e 0x1c7439487250e46 0x4400983850036) (w 0x992004c0010012 0x292408780bd00c6 0x151c36885e90626 0x494030401b8002)))) (q (q (q (w 0x292420e80b90746 0x272422d80e90016 0xf1c00088ff0b5e 0x6c04081108017) (w 0x151c36885e905b2 0x1d2a00dc34d0002 0x2200fca5b14c2 0xb43ea4025805a)) (q (w 0x259c0f3843e8063 0x2c07782b50ff2 0x17a403388cf12b6 0x151c367880d0da2) (w 0xe14039800113d2 0xde210803e8017 0x18d400581530e96 0x1f542a083c706ee))) (q (q (w 0x27c467400b8fd6 0x2c3e380cf0176 0x1adc36885d10bd2 0x8c3ff89e90d9a) (w 0x151c3628831027e 0x2e01280010012 0x108420e80190e85 0xf1c1bb811f1096)) (q (w 0x6401e87c88033 0x43c05c80cf018e 0x20c436885e9119e 0x44f485470d8a) (w 0x234c024401980e6 0xc4c08680b9017a 0x27c1bb838500e6 0x17a42aa80a30496))))))))) (q (q (q (q (q (q (q (w 0x206436885d10c1e 0x1b3435b86c51062 0xf1c00c807313d2 0x151c36380230012) (w 0x1d32012c0010016 0x1fb431a8153006e 0x641e38377004a 0x96004800b0046)) (q (w 0x102c0d082210381 0x16fc32a8347008e 0x185430c863b02ea 0x2034368860f0d8a) (w 0x44f485470d9e 0x90a01bc0bd00e6 0x84c43b8271027a 0x1b1441886d104a2))) (q (q (w 0xdc024403b8aaa 0x1b1c40c80970496 0x151c367880d00e6 0xec01bc0bd0002) (w 0x2b404f8313021a 0x155404580a30077 0x183c2f4800908d2 0x1b1441886d10ba2)) (q (w 0x27a42a386cd0d6e 0xfaa01ec0730002 0x3bc30a8a2b0366 0x29dc1f58086807f) (w 0x80456c88e90306 0x50c09d8051007e 0x33c08180930292 0x9401e87c9035e)))) (q (q (q (w 0x183c2f480090032 0x206442086d10ba2 0x151c36686b70d8e 0x1cc00089e90016) (w 0x6c4d440198046 0x136c25282a1087e 0x126c51f84c902fe 0x19c46780cf006e)) (q (w 0x206436885d10bd2 0x151c367880d0d8e 0xec3e6800113d2 0x1f5c2aa808b0146) (w 0x8c4f480730032 0x183c2f4800908d2 0x1b1441886d10ba2 0x42a386cd0d6e))) (q (q (w 0x7a005c13f0016 0x1ffa00cc3c706ee 0x1a4505401b805a 0x297a00fc5b70002) (w 0x31c3e4874d078e 0xc2012c0b9019e 0x33c06380c50032 0xb600088cf0172)) (q (w 0x43406280b90031 0x54c04f80310176 0x1b442e885e9005a 0x1b3435b86c51062) (w 0x1cc00089e90a8e 0x6601180090036 0x20c436885e9003d 0x42a389e90d8a))))) (q (q (q (q (w 0x238c21080d08037 0x214c10082d4803f 0x40c149805107a2 0x3bc2a2801f0f92) (w 0x9643a681430276 0x52408681bd01d2 0x1f5c0128093119e 0x27a403980190036)) (q (w 0x17a400484690046 0x206442086d10ba2 0x1adc362869d0d8e 0x2c00085470d9a) (w 0x4c018400b827e 0x63402540198002 0x80403b88e900a6 0x9f401f85b303ba))) (q (q (w 0x55c39f80e90e0a 0x233c0498931021a 0x17a40a4802300e6 0x151c36885d10c1e) (w 0x4009879f0f9e 0xaa41a689a88037 0x18fc323822100fe 0x43c02287f9093a)) (q (w 0x174430785e9009e 0x1cc05e86cf101a 0x42a386d10196 0x3600682d0803f) (w 0x55c38282ad010a 0x99c17f81fb003e 0x5ac13e80a7016e 0x108405c83850b66)))) (q (q (q (w 0x6400d83b70046 0x1e7c00480110f9a 0x6e000800b0026 0x82c22f80390055) (w 0xab41468abf041a 0x16cc053827d003f 0x93412c87050e7e 0x24c0a881bd00da)) (q (w 0x2400c8023119e 0x1b1434e86d10ba2 0x1e7c3e780110a8e 0x6c254800b0026) (w 0x2a1c0ea40198002 0x2afc05880070556 0x10842d980a7055a 0x131c036870502d2))) (q (q (w 0x6405c83b70046 0x44009801b0952 0x42a380090016 0x5e400e87fe800f) (w 0x1ffa005c001000e 0x13f41d280c90082 0x151c36288170016 0x8a005c001000e)) (q (w 0x151c36885e9034e 0xb7a00cc0070002 0x6e43d86590cce 0x960008021012e) (w 0xae00088510ca1 0x23a016c01d0001 0x6c2ac835309ba 0x2064368860f004a)))))) (q (q (q (q (q (w 0x8436686b70d8e 0x1b3c406802700e6 0xc653f80010a8e 0x32c2a386c5102e) (w 0x43fb802b017a 0x64005802d0046 0x914012402d800e 0x23412384510a42)) (q (w 0x1b1c40c80f100b6 0x133c367880d102e 0x151c362869d057a 0x1b1440b8a7f0002) (w 0xac01680010a8e 0x6406580bd0016 0x29fc00d400b800e 0x16cc13e80b705fe))) (q (q (w 0x9bc01086c5102e 0x1cc05e80cb04d2 0x151c367880d004e 0x5400480190046) (w 0x4003800b074a 0x39c21a8280802b 0x9c4b3834906a6 0x108400a82bd0046)) (q (w 0x9a400c80c7002e 0x1b442e8800904de 0x1b3c40686c5102e 0x2c00883a50a8e) (w 0x1c2a00ac001000e 0x24ca00bc8bf06b6 0x42a386d10bd2 0x5c018401980e6)))) (q (q (q (w 0x1b3435b86c5102e 0x32c2a389e90b1a 0x540118019017a 0x5e00580070002) (w 0x1b1440b87e50061 0x32c2a389e90b1a 0x6e0008019017a 0x32012c74507ed)) (q (w 0x10d4012808503f6 0x99c17f841d0922 0x29c13e82ad016e 0x16cc00b816d0036) (w 0x9c4f486c5102e 0x2e42a386cf101a 0x8c00c80c70196 0x40058011002a))) (q (q (w 0x2a9a005c009000e 0x144d784f11472 0x245c04688f1048e 0xaf42678021102e) (w 0x4a2002c0010d3a 0x13c42798a3904a2 0x91c002852506e6 0x1b1c40c808d11e2)) (q (w 0x84367880d102e 0x1b1434e82bd099e 0xd407880010a8e 0x133c01189e9004e) (w 0x8400a800b057a 0x174434e880d000e 0x151c36886c50d9e 0x16000800908d2))))) (q (q (q (q (w 0x13ec42981ed13b5 0x5ec18b8099038e 0x52415e869d102e 0xb1c00440078002) (w 0x92c0b0400b800a 0xcc0d5400d8e56 0xddc28a810101a2 0x214a008c541078e)) (q (w 0x134427a80f90d4a 0x40a4833300aa 0x11541098286802b 0x4418891d019a) (w 0x3e426840178aaa 0xe2400b827102c2 0x92c4878187001e 0x3e00088190aaa))) (q (q (w 0x5d403282f50a4d 0x944014821f0846 0x174403e8015001e 0x203436288310da2) (w 0x40c2aa824b0d9e 0x153436388411032 0x2c00887210002 0x2439180130e62)) (q (w 0x8c00087290e3a 0x210a007c0050e4e 0x73c289803909da 0x126c15581e309b6) (w 0x524316861503ba 0x1b442e887290126 0x144a008c6cd0d6e 0x210c26484ed0c5a)))) (q (q (q (w 0xaac0f1886309b6 0x1adc36388190936 0x2ac00880b90d9a 0xab420e8491086a) (w 0x16cc0b680a7016e 0x205c368860f0e52 0x84390854d0d8a 0x1cc403d86f70012)) (q (w 0x6140118727003a 0x3c386872f0002 0x342db400f800a 0x1cc42aa84ef1416) (w 0x1ca438e87230026 0x20c43638819000a 0x4007854d0d8a 0x2940e8400d8016))) (q (q (w 0x282c0eb88f103da 0xcd418b800709de 0x1b1c40c86d10ba2 0x2034362869d102e) (w 0x4010854d0d9e 0x29c00f4007857a 0x96438985b302da 0x15da008c185049a)) (q (w 0x1144048801383a2 0x1b442e884350896 0x1b1434e86c71032 0x842a686cf101a) (w 0x4a00ac2bd0002 0x2b7c28e837309e2 0x1b442e880151002 0x1a7440b86c71032))))))) (q (q (w 0x1534367880d0d8a 0x2b32009c0010042 0xbc07a801309e6 0x1cc429f80110b66) (w 0x1c437b8185000e 0x2c00680210e42 0x203435b800f0952 0x1b3c366860f0d3a)) (q (w 0x242a686d10d8a 0x8c00287290e3a 0x30002 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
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
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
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
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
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
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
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
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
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
  intro h15 h28 h36 h44 h52 h56 h58 h59 h64 h91 h92 h96 h114 h120 h122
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
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u90 := (R u96 (R u92 (R u91 Z1421 91) 92) 96)
  have u84 := (R u96 (R u92 (R u91 Z1425 91) 92) 96)
  have u76 := (R u96 (R u92 (R u91 Z1426 91) 92) 96)
  have u124 := (R u96 (R u92 (R u91 Z1427 91) 92) 96)
  have u32 := (R u96 Z1606 96)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2508838 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u56 Z1189 56),Z2343,Z3501⟩,⟨Z286,(R u91 Z1597 91),Z2473,Z3747⟩,⟨Z567,(R u37 Z1906 37),Z2850,Z3905⟩,⟨Z894,(R u121 Z2109 121),Z3204,(R Z4032 u84 84)⟩⟩,⟨⟨(R u1 Z43 1),Z1296,Z2368,Z3564⟩,⟨Z405,Z1712,(R (R u114 Z2589 114) u122 122),Z3789⟩,⟨(R (R Z670 u69 69) u79 79),Z1957,(R u57 Z2926 57),(R Z3929 u76 76)⟩,⟨(R (R Z1013 u28 28) u52 52),(R Z2168 u122 122),Z3257,Z4084⟩⟩,⟨⟨(R u1 Z101 1),(R u21 Z1467 21),(R u15 Z2389 15),Z3642⟩,⟨Z465,(R u36 Z1775 36),Z2642,Z3835⟩,⟨(R u15 Z730 15),(R u101 Z1996 101),(R u121 Z3039 121),Z3952⟩,⟨(R u21 Z1078 21),Z2220,Z3322,Z4118⟩⟩,⟨⟨Z149,(R u96 Z1529 96),Z2420,Z3680⟩,⟨(R (R Z506 u76 76) u90 90),(R (R (R u36 Z1843 36) u44 44) u52 52),(R u56 Z2769 56),Z3876⟩,⟨Z792,Z2052,Z3129,Z4007⟩,⟨(R u21 Z1131 21),(R u101 Z2304 101),Z3433,Z4139⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u56 Z1201 56),Z2349,Z3509⟩,⟨Z291,(R u96 (R u92 Z1650 92) 96),Z2479,Z3759⟩,⟨(R Z587 u44 44),(R u37 Z1911 37),(R u56 Z2862 56),Z3911⟩,⟨(R u114 Z928 114),Z2124,(R Z3209 u122 122),(R Z4039 u90 90)⟩⟩,⟨⟨(R u65 Z63 65),(R (R Z1312 u28 28) u58 58),Z2372,Z3591⟩,⟨(R u1 Z415 1),(R Z1737 u50 50),Z2594,Z3820⟩,⟨Z687,(R u37 Z1961 37),(R u121 Z2935 121),(R Z3934 u76 76)⟩,⟨(R u21 Z1050 21),Z2188,Z3261,Z4090⟩⟩,⟨⟨(R u65 Z115 65),(R u85 Z1490 85),Z2394,Z3652⟩,⟨Z472,Z1808,Z2700,Z3860⟩,⟨(R u15 Z737 15),Z2011,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),(R Z3958 u124 124)⟩,⟨(R u21 Z1085 21),(R (R Z2270 u100 100) u124 124),Z3328,Z4123⟩⟩,⟨⟨(R u36 Z156 36),(R u96 Z1541 96),Z2435,Z3713⟩,⟨Z512,(R u37 (R Z1888 u5 5) 37),(R u114 Z2798 114),Z3880⟩,⟨Z818,(R (R Z2063 u100 100) u120 120),(R u121 Z3143 121),Z4014⟩,⟨(R u21 Z1141 21),(R u101 Z2316 101),Z3439,(R Z4151 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1235,Z2356,Z3517⟩,⟨(R (R Z350 u69 69) u79 79),(R u37 (R u1 Z1666 1) 37),Z2485,Z3763⟩,⟨(R (R Z591 u28 28) u44 44),(R u101 Z1934 101),(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3917⟩,⟨Z943,(R (R Z2140 u44 44) u58 58),(R (R Z3232 u59 59) u64 64),(R Z4044 u90 90)⟩⟩,⟨⟨(R u65 Z68 65),(R u91 Z1393 91),Z2376,Z3604⟩,⟨(R u65 Z440 65),(R u114 Z1758 114),(R (R Z2618 u52 52) u59 59),Z3826⟩,⟨Z719,(R u37 Z1972 37),(R u121 Z2940 121),(R Z3939 u76 76)⟩,⟨(R u85 Z1062 85),(R (R Z2195 u44 44) u59 59),(R u96 Z3294 96),(R Z4098 u124 124)⟩⟩,⟨⟨(R u65 Z125 65),Z1507,(R u15 Z2400 15),Z3658⟩,⟨Z476,(R Z1814 u100 100),(R u37 (R u21 Z2720 21) 37),Z3864⟩,⟨Z777,(R u36 Z2022 36),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z3982 u84 84)⟩,⟨(R u85 Z1107 85),Z2276,Z3339,Z4128⟩⟩,⟨⟨(R u36 Z160 36),(R u15 Z1569 15),(R (R Z2456 u44 44) u64 64),Z3719⟩,⟨(R u15 Z519 15),(R u101 Z1892 101),(R u56 Z2812 56),Z3884⟩,⟨(R u21 (R u1 Z842 1) 21),(R u57 Z2074 57),Z3168,(R Z4021 u84 84)⟩,⟨(R u85 Z1158 85),Z2330,Z3467,(R Z4157 u124 124)⟩⟩⟩,⟨⟨⟨Z35,(R u121 (R u91 Z1274 91) 121),Z2362,Z3524⟩,⟨Z400,(R u101 (R u65 Z1692 65) 101),(R Z2511 u50 50),Z3773⟩,⟨Z651,(R u101 Z1938 101),(R (R u56 (R Z2885 u52 52) 56) u64 64),(R (R Z3922 u76 76) u84 84)⟩,⟨(R u91 Z980 91),Z2154,Z3245,(R Z4049 u90 90)⟩⟩,⟨⟨Z88,(R u21 Z1456 21),Z2385,Z3632⟩,⟨Z459,(R u36 Z1771 36),Z2627,Z3830⟩,⟨Z723,(R u101 Z1986 101),(R (R u121 Z2945 121) u122 122),Z3947⟩,⟨(R u85 Z1069 85),Z2209,Z3317,Z4102⟩⟩,⟨⟨(R u65 Z129 65),Z1519,Z2411,Z3665⟩,⟨Z481,(R u36 Z1825 36),(R u101 (R u85 Z2746 85) 101),Z3872⟩,⟨(R u15 Z784 15),(R u36 Z2029 36),(R u57 Z3112 57),Z3996⟩,⟨(R u85 Z1112 85),(R u37 Z2285 37),Z3399,Z4134⟩⟩,⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),(R u96 Z1583 96),Z2464,Z3733⟩,⟨(R u91 Z554 91),(R u101 Z1898 101),Z2823,Z3896⟩,⟨(R u85 (R u65 Z868 65) 85),(R u121 Z2096 121),(R (R Z3181 u58 58) u64 64),(R Z4027 u84 84)⟩,⟨(R u85 Z1171 85),Z2339,Z3491,Z4161⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u56 Z1192 56),Z2345,Z3505⟩,⟨Z287,(R u96 (R u92 Z1637 92) 96),Z2475,Z3749⟩,⟨Z570,(R u37 Z1907 37),Z2851,Z3907⟩,⟨Z897,Z2112,(R Z3205 u122 122),(R Z4033 u84 84)⟩⟩,⟨⟨(R u1 Z44 1),Z1305,Z2369,Z3566⟩,⟨Z406,(R u36 Z1723 36),(R (R u114 Z2591 114) u122 122),Z3810⟩,⟨Z671,Z1958,(R u57 Z2927 57),(R Z3930 u76 76)⟩,⟨(R (R Z1014 u28 28) u52 52),(R Z2169 u122 122),Z3258,Z4085⟩⟩,⟨⟨(R u1 Z102 1),Z1470,Z2390,Z3644⟩,⟨Z469,Z1782,Z2644,Z3854⟩,⟨(R u15 Z731 15),(R u101 Z1997 101),(R u121 (R u91 Z3040 91) 121),Z3954⟩,⟨(R u21 Z1080 21),Z2221,Z3323,Z4119⟩⟩,⟨⟨(R u36 Z150 36),(R u96 Z1530 96),Z2425,Z3707⟩,⟨(R (R Z508 u76 76) u90 90),(R (R (R u36 Z1844 36) u44 44) u52 52),(R Z2778 u50 50),Z3877⟩,⟨Z795,(R (R Z2058 u100 100) u120 120),(R u121 Z3132 121),Z4008⟩,⟨(R u21 Z1132 21),(R u101 Z2310 101),Z3434,Z4140⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u96 Z1216 96),Z2351,Z3510⟩,⟨(R Z296 u69 69),(R u96 (R u92 Z1651 92) 96),Z2482,Z3760⟩,⟨(R (R Z588 u28 28) u44 44),(R u37 Z1913 37),(R u56 Z2863 56),Z3912⟩,⟨(R (R Z930 u84 84) u90 90),Z2126,(R Z3210 u122 122),(R Z4040 u90 90)⟩⟩,⟨⟨(R u65 Z64 65),(R (R Z1314 u28 28) u58 58),Z2373,Z3596⟩,⟨(R u1 Z420 1),(R u114 Z1755 114),Z2613,Z3823⟩,⟨Z690,(R u37 Z1969 37),(R u121 Z2936 121),(R Z3935 u76 76)⟩,⟨(R u21 Z1052 21),(R (R Z2191 u44 44) u59 59),Z3262,Z4092⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1493 85),(R u15 Z2395 15),Z3653⟩,⟨Z473,Z1809,(R u37 (R u21 Z2710 21) 37),Z3861⟩,⟨(R u15 Z743 15),(R u36 Z2016 36),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z3959⟩,⟨Z1102,(R (R (R Z2273 u76 76) u100 100) u124 124),Z3331,Z4124⟩⟩,⟨⟨(R u36 Z157 36),(R u96 Z1542 96),Z2437,Z3715⟩,⟨(R u15 Z513 15),(R u101 Z1889 101),(R Z2803 u120 120),Z3881⟩,⟨(R u96 Z819 96),Z2064,(R u121 Z3144 121),Z4016⟩,⟨(R u21 Z1142 21),(R u101 Z2317 101),Z3445,Z4152⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u57 Z1242 57),Z2358,Z3519⟩,⟨(R (R Z352 u69 69) u79 79),(R u37 (R u1 Z1672 1) 37),Z2486,Z3764⟩,⟨Z618,(R u101 Z1935 101),(R (R u56 (R Z2881 u52 52) 56) u64 64),(R Z3918 u76 76)⟩,⟨Z946,(R (R Z2141 u44 44) u58 58),(R (R Z3233 u59 59) u64 64),(R Z4045 u90 90)⟩⟩,⟨⟨(R u65 Z70 65),Z1447,Z2377,Z3609⟩,⟨(R u65 Z443 65),(R Z1760 u100 100),(R (R Z2619 u52 52) u59 59),Z3827⟩,⟨Z720,(R u37 Z1974 37),(R u121 Z2941 121),Z3942⟩,⟨(R u85 Z1064 85),Z2201,(R u96 Z3300 96),Z4099⟩⟩,⟨⟨(R u65 Z126 65),Z1510,(R u15 Z2401 15),Z3660⟩,⟨Z478,(R Z1815 u100 100),(R u101 (R u85 Z2736 85) 101),Z3866⟩,⟨(R u15 Z778 15),(R u56 (R u36 Z2023 36) 56),Z3105,(R Z3984 u90 90)⟩,⟨(R u85 Z1108 85),(R u37 Z2278 37),Z3341,(R Z4130 u124 124)⟩⟩,⟨⟨(R u36 Z161 36),(R u15 Z1573 15),(R (R Z2458 u44 44) u64 64),Z3721⟩,⟨Z521,(R u101 Z1894 101),(R u56 Z2813 56),Z3885⟩,⟨(R u21 (R u1 Z847 1) 21),(R u57 Z2076 57),Z3178,(R Z4023 u84 84)⟩,⟨(R u85 Z1166 85),Z2332,Z3471,Z4158⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u121 (R u91 Z1277 91) 121),Z2365,Z3525⟩,⟨Z401,(R u101 (R u65 Z1698 65) 101),(R u121 (R u114 Z2516 114) 121),Z3774⟩,⟨Z654,(R u101 Z1939 101),(R u57 Z2923 57),(R (R Z3923 u76 76) u90 90)⟩,⟨(R u91 Z982 91),(R Z2164 u122 122),Z3246,Z4081⟩⟩,⟨⟨(R u1 Z90 1),(R u21 Z1458 21),(R u15 Z2386 15),Z3635⟩,⟨Z460,(R u36 Z1772 36),Z2630,Z3831⟩,⟨(R u15 Z725 15),(R u101 Z1987 101),(R u121 Z3036 121),Z3948⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2217,Z3318,Z4114⟩⟩,⟨⟨(R u65 Z130 65),Z1520,Z2413,Z3666⟩,⟨Z484,(R u36 Z1831 36),Z2753,Z3873⟩,⟨(R u15 Z786 15),(R u56 (R u36 Z2030 36) 56),(R u57 Z3117 57),Z3998⟩,⟨Z1128,(R u37 Z2287 37),Z3412,Z4135⟩⟩,⟨⟨(R Z269 u5 5),(R u96 (R u91 Z1584 91) 96),Z2466,Z3735⟩,⟨(R u91 Z558 91),(R u101 Z1901 101),Z2824,Z3899⟩,⟨(R u85 (R u65 Z873 65) 85),(R u121 Z2100 121),(R Z3183 u58 58),(R Z4028 u84 84)⟩,⟨Z1180,Z2340,Z3495,(R Z4165 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1194,Z2346,Z3506⟩,⟨Z288,(R u96 (R u92 Z1639 92) 96),Z2476,Z3756⟩,⟨Z576,(R u37 Z1908 37),Z2852,Z3908⟩,⟨(R Z906 u50 50),Z2117,(R Z3206 u122 122),(R Z4036 u90 90)⟩⟩,⟨⟨(R u1 Z45 1),(R (R Z1310 u28 28) u58 58),Z2370,Z3569⟩,⟨(R u1 Z408 1),(R u36 Z1725 36),(R (R u114 Z2592 114) u122 122),Z3816⟩,⟨Z683,(R u37 Z1959 37),(R u57 Z2928 57),(R Z3931 u76 76)⟩,⟨(R (R Z1015 u28 28) u52 52),Z2170,Z3259,Z4086⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1475 85),(R u15 Z2391 15),Z3645⟩,⟨Z470,Z1785,Z2646,Z3858⟩,⟨(R u15 Z734 15),(R u101 Z1998 101),(R u121 (R u91 Z3041 91) 121),Z3955⟩,⟨(R u21 Z1081 21),Z2222,Z3325,(R Z4121 u124 124)⟩⟩,⟨⟨(R u36 Z151 36),Z1536,(R Z2430 u79 79),Z3708⟩,⟨(R (R Z509 u76 76) u90 90),(R u37 Z1873 37),(R u114 Z2796 114),Z3878⟩,⟨(R Z803 u32 32),(R (R Z2060 u100 100) u120 120),(R u121 Z3137 121),(R Z4011 u124 124)⟩,⟨(R u21 Z1133 21),(R u101 Z2311 101),Z3436,Z4148⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u96 Z1222 96),Z2353,Z3512⟩,⟨(R Z297 u69 69),(R u96 Z1656 96),Z2483,Z3761⟩,⟨(R (R Z589 u28 28) u44 44),(R u101 Z1932 101),(R u56 Z2869 56),Z3913⟩,⟨Z936,Z2135,Z3211,(R Z4041 u90 90)⟩⟩,⟨⟨(R u65 Z66 65),(R u92 (R u91 Z1373 91) 92),Z2374,Z3598⟩,⟨(R u1 Z421 1),Z1756,(R (R Z2615 u52 52) u59 59),Z3824⟩,⟨Z694,(R u37 Z1970 37),(R u121 Z2937 121),(R (R Z3937 u76 76) u124 124)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R (R Z2193 u44 44) u59 59),Z3263,Z4093⟩⟩,⟨⟨(R u65 Z117 65),Z1500,(R u15 Z2398 15),Z3654⟩,⟨Z474,Z1811,(R u37 (R u21 Z2716 21) 37),Z3862⟩,⟨(R u15 Z745 15),(R u56 (R u36 Z2017 36) 56),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z3960⟩,⟨(R u85 Z1103 85),(R (R (R Z2274 u76 76) u100 100) u124 124),Z3333,Z4126⟩⟩,⟨⟨Z158,Z1546,Z2439,Z3716⟩,⟨Z516,(R u101 Z1890 101),Z2806,Z3882⟩,⟨(R u96 Z823 96),(R u57 Z2067 57),Z3155,(R (R Z4017 u84 84) u90 90)⟩,⟨(R u21 Z1144 21),Z2325,Z3449,Z4153⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u57 Z1245 57),Z2359,Z3521⟩,⟨Z353,(R u37 (R u1 Z1677 1) 37),Z2487,Z3765⟩,⟨(R Z643 u5 5),(R u101 Z1936 101),(R u56 (R Z2882 u52 52) 56),(R Z3920 u76 76)⟩,⟨(R Z957 u27 27),(R (R Z2143 u44 44) u58 58),(R (R Z3234 u59 59) u64 64),(R (R Z4047 u90 90) u124 124)⟩⟩,⟨⟨(R u65 Z71 65),(R u21 Z1449 21),Z2382,Z3613⟩,⟨(R u65 Z446 65),Z1765,(R Z2620 u59 59),Z3828⟩,⟨Z721,Z1983,(R u121 Z2942 121),(R Z3943 u84 84)⟩,⟨(R u85 Z1066 85),Z2203,(R u96 Z3306 96),Z4100⟩⟩,⟨⟨(R u65 Z127 65),Z1517,(R u15 Z2402 15),Z3661⟩,⟨Z479,(R u36 Z1819 36),(R u101 (R u85 Z2742 85) 101),Z3868⟩,⟨(R u15 Z781 15),(R u56 Z2025 56),(R u57 Z3106 57),Z3991⟩,⟨(R u85 Z1109 85),(R u37 Z2281 37),Z3375,Z4131⟩⟩,⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R (R Z1575 u27 27) u32 32),(R (R Z2460 u44 44) u64 64),Z3722⟩,⟨(R u15 Z525 15),(R u101 Z1895 101),(R u56 Z2814 56),Z3886⟩,⟨(R u21 (R u1 Z849 1) 21),(R u57 Z2080 57),(R (R Z3179 u58 58) u64 64),(R Z4024 u84 84)⟩,⟨(R u85 Z1168 85),Z2335,Z3475,Z4159⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1293,Z2366,Z3534⟩,⟨Z403,(R u101 (R u65 Z1703 65) 101),(R u114 Z2579 114),Z3784⟩,⟨Z663,(R u101 Z1940 101),(R u57 Z2924 57),(R Z3926 u76 76)⟩,⟨Z995,(R Z2166 u122 122),Z3251,Z4082⟩⟩,⟨⟨(R u1 Z91 1),(R u21 Z1461 21),Z2387,Z3639⟩,⟨Z462,(R u36 Z1773 36),Z2639,Z3832⟩,⟨(R u15 Z728 15),(R u101 Z1988 101),(R u121 Z3037 121),Z3950⟩,⟨Z1076,Z2218,Z3319,Z4115⟩⟩,⟨⟨Z139,(R Z1521 u32 32),Z2414,Z3668⟩,⟨Z492,(R (R (R u36 Z1839 36) u44 44) u52 52),(R u56 Z2767 56),Z3874⟩,⟨Z788,(R u56 Z2031 56),(R u57 Z3118 57),Z4000⟩,⟨Z1129,(R u37 Z2296 37),Z3417,Z4136⟩⟩,⟨⟨(R Z272 u5 5),(R u96 (R u91 Z1586 91) 96),Z2468,Z3742⟩,⟨(R (R Z560 u76 76) u79 79),(R u101 (R Z1904 u69 69) 101),Z2832,(R Z3900 u84 84)⟩,⟨(R u85 (R u65 Z875 65) 85),(R u121 Z2102 121),(R (R Z3184 u58 58) u64 64),(R Z4029 u84 84)⟩,⟨Z1182,Z2341,Z3496,(R Z4166 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u56 Z1195 56),Z2348,Z3508⟩,⟨Z289,(R u96 (R u92 Z1645 92) 96),Z2478,Z3758⟩,⟨(R Z586 u28 28),(R u37 Z1910 37),(R Z2855 u120 120),Z3909⟩,⟨(R Z908 u50 50),Z2122,(R Z3207 u122 122),(R Z4037 u90 90)⟩⟩,⟨⟨(R u65 Z62 65),(R (R Z1311 u28 28) u58 58),Z2371,Z3570⟩,⟨(R u1 Z414 1),(R u36 Z1727 36),(R (R u114 Z2593 114) u122 122),Z3817⟩,⟨Z684,(R u37 Z1960 37),(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z3933 u76 76)⟩,⟨(R u21 Z1044 21),Z2181,Z3260,Z4089⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1481 85),(R u15 Z2392 15),Z3651⟩,⟨Z471,Z1791,(R (R (R (R Z2698 u84 84) u100 100) u120 120) u124 124),Z3859⟩,⟨(R u15 Z736 15),(R u101 Z2000 101),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z3956⟩,⟨(R u21 Z1083 21),Z2250,Z3327,Z4122⟩⟩,⟨⟨Z155,(R u96 Z1540 96),(R Z2432 u79 79),Z3710⟩,⟨(R (R Z511 u76 76) u90 90),(R u37 Z1885 37),(R u114 Z2797 114),Z3879⟩,⟨(R u96 Z817 96),(R (R Z2062 u100 100) u120 120),(R u121 Z3138 121),(R Z4012 u124 124)⟩,⟨(R u21 Z1140 21),(R u101 Z2313 101),Z3437,Z4149⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z1231 u84 84) u120 120),Z2354,Z3515⟩,⟨(R Z323 u5 5),Z1659,Z2484,Z3762⟩,⟨(R (R Z590 u28 28) u44 44),(R u101 Z1933 101),(R u56 Z2875 56),(R Z3915 u124 124)⟩,⟨Z942,(R (R Z2138 u44 44) u58 58),Z3231,(R Z4043 u90 90)⟩⟩,⟨⟨(R u65 Z67 65),(R u92 (R u91 Z1375 91) 92),Z2375,Z3602⟩,⟨(R u65 Z434 65),(R u114 Z1757 114),(R (R Z2616 u52 52) u59 59),Z3825⟩,⟨Z718,(R u37 Z1971 37),(R u121 Z2939 121),(R Z3938 u76 76)⟩,⟨(R u85 Z1060 85),(R (R Z2194 u44 44) u59 59),Z3293,(R Z4097 u124 124)⟩⟩,⟨⟨(R u65 Z118 65),Z1506,Z2399,Z3656⟩,⟨Z475,(R Z1813 u100 100),(R u37 (R u21 Z2719 21) 37),Z3863⟩,⟨(R u15 Z748 15),(R u56 Z2019 56),(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64),(R Z3981 u84 84)⟩,⟨(R u85 Z1106 85),(R (R (R Z2275 u76 76) u100 100) u124 124),Z3337,Z4127⟩⟩,⟨⟨(R u36 Z159 36),Z1553,Z2444,Z3718⟩,⟨(R u15 Z517 15),(R u101 Z1891 101),(R u56 Z2811 56),Z3883⟩,⟨(R u21 (R u1 Z836 1) 21),(R u57 Z2070 57),Z3158,(R Z4020 u84 84)⟩,⟨(R u85 Z1156 85),Z2329,Z3456,(R Z4156 u124 124)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z1256 u27 27),Z2361,Z3522⟩,⟨Z376,(R u37 (R u1 Z1678 1) 37),Z2488,Z3769⟩,⟨Z650,(R u101 Z1937 101),(R (R u56 (R Z2884 u52 52) 56) u64 64),(R Z3921 u76 76)⟩,⟨(R Z962 u27 27),Z2147,(R (R Z3236 u59 59) u64 64),(R Z4048 u90 90)⟩⟩,⟨⟨Z87,(R u21 Z1452 21),Z2383,Z3620⟩,⟨(R u65 Z449 65),(R u36 Z1770 36),Z2626,Z3829⟩,⟨Z722,(R u101 Z1985 101),(R u121 Z2944 121),(R Z3944 u90 90)⟩,⟨(R u85 Z1068 85),Z2205,(R (R Z3311 u120 120) u124 124),Z4101⟩⟩,⟨⟨(R u65 Z128 65),Z1518,Z2409,Z3663⟩,⟨Z480,(R u36 Z1822 36),(R u101 (R u85 Z2745 85) 101),Z3871⟩,⟨(R u15 Z782 15),(R u56 (R u36 Z2028 36) 56),(R u57 Z3111 57),Z3992⟩,⟨(R u85 Z1111 85),(R u37 Z2284 37),Z3385,Z4132⟩⟩,⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),(R u96 (R u91 Z1580 91) 96),(R (R Z2461 u44 44) u64 64),Z3724⟩,⟨(R u15 Z530 15),(R u101 Z1896 101),(R u56 Z2815 56),(R Z3895 u76 76)⟩,⟨(R u85 (R u65 Z862 65) 85),(R u121 Z2093 121),(R (R Z3180 u58 58) u64 64),(R Z4025 u84 84)⟩,⟨(R u85 Z1170 85),Z2336,Z3488,Z4160⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1294,Z2367,Z3557⟩,⟨Z404,(R u101 (R u65 Z1704 65) 101),(R (R u114 Z2588 114) u122 122),Z3787⟩,⟨(R (R Z665 u69 69) u79 79),(R u101 Z1941 101),(R u57 Z2925 57),(R Z3927 u76 76)⟩,⟨(R (R Z1011 u28 28) u52 52),(R Z2167 u122 122),Z3252,Z4083⟩⟩,⟨⟨(R u1 Z92 1),(R u21 Z1462 21),Z2388,Z3641⟩,⟨Z463,(R u36 Z1774 36),Z2641,Z3833⟩,⟨(R u15 Z729 15),(R u101 Z1995 101),(R u121 (R u91 Z3038 91) 121),Z3951⟩,⟨(R u21 Z1077 21),Z2219,Z3321,Z4117⟩⟩,⟨⟨Z141,(R Z1524 u32 32),Z2416,Z3670⟩,⟨Z503,(R (R (R u36 Z1842 36) u44 44) u52 52),(R u56 Z2768 56),Z3875⟩,⟨Z790,Z2046,(R u57 Z3124 57),Z4004⟩,⟨(R u21 Z1130 21),Z2299,Z3432,(R Z4138 u124 124)⟩⟩,⟨⟨Z284,(R u96 Z1588 96),Z2472,Z3746⟩,⟨Z566,Z1905,Z2849,(R Z3901 u90 90)⟩,⟨Z883,(R u121 Z2106 121),Z3193,(R (R Z4031 u84 84) u124 124)⟩,⟨Z1188,Z2342,Z3500,Z4167⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
