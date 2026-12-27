import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s2543894 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15771762704) (lf 57349) (lf 57349)) (lf 11611185285) (lf 7047094281) (lf 16040911023)) (node (node (lf 92919001391241) (lf 123157382692916) (lf 92919001391241) (lf 92919001391241)) (lf 15906250925) (lf 14027432081) (lf 69826438225983)) (node (node (lf 47832446984211) (lf 16912449643) (lf 47832446984211) (lf 47832446984211)) (lf 12148162724) (lf 14832853149) (lf 3490073)) (node (lf 10805797015) (lf 106115691405495) (lf 15906414757) (lf 3342667))) (node (node (node (lf 1409392645) (lf 15771828248) (lf 1409392645) (lf 1409392645)) (lf 127005338443943) (lf 1925339) (lf 17248886993)) (node (node (lf 918828891648401540) (lf 138550679928886) (lf 918828891648401540) (lf 918828891648401540)) (lf 91277957943850287122137102) (lf 1761367) (lf 141304358969569)) (node (lf 118209782145171) (lf 12819341499) (lf 53332690001999) (lf 3424553)) (node (lf 999903581619536014) (lf 9371810785588751548590) (lf 128108608413863) (lf 3440993))) (node (node (node (lf 4764917767) (lf 139648446742556) (lf 4764917767) (lf 4764917767)) (lf 57727649128457) (lf 15906480269) (lf 991285)) (node (node (lf 82209907429036952849072136) (lf 15435874371) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 35737416572945) (lf 16711885015) (lf 3162371)) (node (lf 118757524684936) (lf 35738221912093) (lf 14967070935) (lf 3391797)) (node (lf 15100813469) (lf 1597507) (lf 15638257833) (lf 3342703))) (node (node (node (lf 2751537159) (lf 105564391079976) (lf 2751537159) (lf 2751537159)) (lf 1433773) (lf 13893165199) (lf 9372081034554964132026)) (node (node (lf 14161240211) (lf 136353804124246) (lf 14161240211) (lf 14161240211)) (lf 12953460905) (lf 14698569883) (lf 3211529)) (node (lf 51131384569877) (lf 139101174472861) (lf 123709890961617) (lf 3178821)) (node (lf 123708011454609) (lf 5839052807) (lf 1639370194860736556) (lf 3383707)))) (node (node (node (node (lf 9518817198302440767492) (lf 85772107743256) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 30239724216359) (lf 1477237857751449608) (lf 140203773452495)) (node (node (lf 756688309946753158) (lf 136351522422836) (lf 756688309946753158) (lf 756688309946753158)) (lf 12684992653) (lf 1794259) (lf 1720444884026638398)) (node (node (lf 10256777044238822162438) (lf 138555109113976) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 34638307581975) (lf 15101304989) (lf 3375389)) (node (lf 14966841505) (lf 12953575607) (lf 129757540286628) (lf 3473751))) (node (node (node (lf 4630814725) (lf 92369446043676) (lf 4630814725) (lf 4630814725)) (lf 100617059360903) (lf 6241787981) (lf 1071986469257216176)) (node (node (lf 9731956871) (lf 117660629778496) (lf 9731956871) (lf 9731956871)) (lf 12819226791) (lf 188022327394326) (lf 141304358772929)) (node (lf 118209782145159) (lf 12819325083) (lf 69825364418639) (lf 3162411)) (node (lf 35736342732825) (lf 1441187619047702576) (lf 1071984270166999206) (lf 3359079))) (node (node (node (lf 11208302727) (lf 12885426211) (lf 11208302727) (lf 11208302727)) (lf 10920940892388331929608) (lf 6376005711) (lf 141303956185305)) (node (node (lf 7674566190327676371080) (lf 1597547) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 97318524493969) (lf 16711950553) (lf 3227907)) (node (lf 1270064576834265106) (lf 95509714816837451367415836) (lf 17114587351) (lf 3424567)) (node (lf 12953329809) (lf 1630403) (lf 2040041) (lf 3424633))) (node (node (node (lf 2751537157) (lf 123156577386536) (lf 2751537157) (lf 2751537157)) (lf 1925295) (lf 8781650092566125265038) (lf 141304224768221)) (node (node (lf 15944596496389) (lf 15033262176) (lf 15944596496389) (lf 15944596496389)) (lf 12282405043) (lf 68725987057755) (lf 3522833)) (node (lf 85837127663781805736280084) (lf 139100905906333) (lf 8302034753247350751392) (lf 3342661)) (node (lf 1351717) (lf 98531217821735768159698950) (lf 16980484301) (lf 83572547584016)))) (node (node (node (node (lf 1204359) (lf 100065759117336) (lf 1204359) (lf 1204359)) (lf 56627600613383) (lf 1695949) (lf 9372022478413690945710)) (node (node (lf 112709673787525) (lf 12214362166) (lf 112709673787525) (lf 112709673787525)) (lf 3288719399) (lf 14698569875) (lf 1153061709118423230)) (node (lf 10268893319) (lf 1396149973036613654) (lf 16980353229) (lf 3178789)) (node (lf 14966546575) (lf 17114341567) (lf 61029942616103) (lf 3178845))) (node (node (node (lf 11074117765) (lf 10469531676) (lf 11074117765) (lf 11074117765)) (lf 819750800968704134) (lf 14027432133) (lf 2056419)) (node (node (lf 13892722831) (lf 15772155968) (lf 13892722831) (lf 13892722831)) (lf 16040583343) (lf 122610110881943) (lf 17249050849)) (node (lf 1261025489527685140) (lf 9224227824150620029082) (lf 15101321435) (lf 3309867)) (node (lf 53330676293661) (lf 106115557105825) (lf 1908841) (lf 3539303))) (node (node (node (lf 11208417415) (lf 15033172003) (lf 11208417415) (lf 11208417415)) (lf 128104984289417) (lf 7449731143) (lf 16712007896)) (node (node (lf 7674638256168252833928) (lf 16912449603) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11879702673) (lf 1117015867454570648) (lf 3318163)) (node (lf 120407060603027) (lf 103916399665309) (lf 53332690051153) (lf 3277117)) (node (lf 106113677893785) (lf 1459208065340948484) (lf 1925227) (lf 3539321))) (node (node (node (lf 2751668233) (lf 136350717116456) (lf 2751668233) (lf 2751668233)) (lf 3288703013) (lf 53331750395921) (lf 141304224522429)) (node (node (lf 10182728842672787832836) (lf 139653010145376) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 12282388627) (lf 53332555702301) (lf 3211543)) (node (lf 121506572230797) (lf 1564735) (lf 9445746396616225063072) (lf 3457353)) (node (lf 10773132750418740527108) (lf 127008023044231) (lf 15906480301) (lf 100065222246416)))) (node (node (node (node (lf 1089541) (lf 117657945423896) (lf 1089541) (lf 1089541)) (lf 88859811084653856798556166) (lf 1695939) (lf 17248936145)) (node (node (lf 95118293049477) (lf 126456051843126) (lf 95118293049477) (lf 95118293049477)) (lf 3154436111) (lf 14765719762) (lf 17249067261)) (node (lf 118207768879239) (lf 100617260679318) (lf 9298167940976811278492) (lf 3227943)) (node (lf 855771900466610318) (lf 12819292335) (lf 1612349146718330918) (lf 3211615))) (node (node (node (lf 1105927) (lf 126454307012636) (lf 1105927) (lf 1105927)) (lf 1035927981531652230) (lf 15906480325) (lf 1859763)) (node (node (lf 1187857) (lf 14362001475) (lf 1187857) (lf 1187857)) (lf 35737416622121) (lf 972895731106496662) (lf 17249018049)) (node (lf 119307280507017) (lf 68723839311931) (lf 140202833862863) (lf 3211569)) (node (lf 53330676293649) (lf 1153027620231151776) (lf 8121032745) (lf 3211631))) (node (node (node (lf 1122313) (lf 16912449571) (lf 1122313) (lf 1122313)) (lf 1044928033423917192) (lf 16040730831) (lf 16980598971)) (node (node (lf 10403111059) (lf 123159664394326) (lf 10403111059) (lf 10403111059)) (lf 106114751766673) (lf 14967087323) (lf 3482023)) (node (lf 981886983818403986) (lf 106115557138589) (lf 1585320401457348640) (lf 3440961)) (node (lf 123708011454621) (lf 1630279) (lf 1958123) (lf 3391869))) (node (node (node (lf 92919001325703) (lf 105565196386356) (lf 92919001325703) (lf 92919001325703)) (lf 4094009381) (lf 123709085573265) (lf 1153060609606779068)) (node (node (lf 47830433718291) (lf 138553901154406) (lf 47830433718291) (lf 47830433718291)) (lf 1387141674136010772) (lf 12839492372788972978204) (lf 3375385)) (node (lf 990895282853224602) (lf 69823350956087) (lf 15906660549) (lf 3195211)) (node (lf 99517145063557) (lf 1035945575395639430) (lf 69826438094895) (lf 117657408552976))))) (node (node (node (node (node (lf 155655) (lf 136349106503696) (lf 155655) (lf 155655)) (lf 12148056197) (lf 1477237857751449668) (lf 17114718415)) (node (node (lf 684626317392527492) (lf 126455917625396) (lf 684626317392527492) (lf 684626317392527492)) (lf 12684992677) (lf 15101206673) (lf 210015244632158)) (node (node (lf 47832446984199) (lf 16913358972) (lf 47832446984199) (lf 47832446984199)) (lf 103366241173668) (lf 139103053766813) (lf 3522841)) (node (lf 12819112091) (lf 12953575611) (lf 129757943185604) (lf 3178833))) (node (node (node (lf 2483134469) (lf 136349643374616) (lf 2483134469) (lf 2483134469)) (lf 100616656707719) (lf 1053962173398220994) (lf 17248886961)) (node (node (lf 918828892453732493) (lf 139650191573046) (lf 918828892453732493) (lf 918828892453732493)) (lf 11879702695) (lf 52232641372183) (lf 141304358969537)) (node (lf 12282159239) (lf 12685107379) (lf 69825498701911) (lf 3457321)) (node (lf 999903581216882830) (lf 1581121) (lf 127008828350631) (lf 3490145))) (node (node (node (lf 4765048839) (lf 11274616867) (lf 4765048839) (lf 4765048839)) (lf 10920688686960707141640) (lf 8707854109071898083468) (lf 1024053)) (node (node (lf 82209907429036952849055752) (lf 15436636262) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 11215841098488869093392) (lf 14564384921) (lf 3187075)) (node (lf 972865490711134344) (lf 68723839311917) (lf 17114587355) (lf 3424565)) (node (lf 10805780625) (lf 565315) (lf 16712016103) (lf 3482023))) (node (node (node (lf 13745036271621) (lf 11274838056) (lf 13745036271621) (lf 13745036271621)) (lf 1532077) (lf 16040845519) (lf 2072701)) (node (node (lf 945853788618670227) (lf 138552827412566) (lf 945853788618670227) (lf 945853788618670227)) (lf 11879653521) (lf 16846119067) (lf 3211535)) (node (lf 51131384569869) (lf 103915996946589) (lf 123709890961569) (lf 3227973)) (node (lf 8265006124671490523280) (lf 6912794631) (lf 2072813) (lf 3441023)))) (node (node (node (node (lf 1106053) (lf 10200834072) (lf 1106053) (lf 1106053)) (lf 56628003282983) (lf 1477237857751433224) (lf 140203773452463)) (node (node (lf 756688309946753156) (lf 138550545711156) (lf 756688309946753156) (lf 756688309946753156)) (lf 15906349229) (lf 1728659) (lf 141304358985919)) (node (node (lf 10268893331) (lf 139654620758136) (lf 10268893331) (lf 10268893331)) (lf 170428463505446) (lf 139103322218701) (lf 3391773)) (node (lf 10403111055) (lf 140200686117047) (lf 129757942939812) (lf 3490135))) (node (node (node (lf 9463472261) (lf 98966515908636) (lf 9463472261) (lf 9463472261)) (lf 127005875364007) (lf 7315529805) (lf 1153052362329948336)) (node (node (lf 96216999387271) (lf 123158187999296) (lf 96216999387271) (lf 96216999387271)) (lf 11745419407) (lf 1540282755446259734) (lf 17249050873)) (node (lf 1253401) (lf 16845889723) (lf 12913288357382577635406) (lf 3195179)) (node (lf 53328528777241) (lf 1441187619047702560) (lf 1044962122311188646) (lf 3424615))) (node (node (node (lf 13355786375) (lf 548899) (lf 13355786375) (lf 13355786375)) (lf 10920940892388331913224) (lf 7449747535) (lf 140754200363224)) (node (node (lf 7674638247921714299016) (lf 1925315) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 11879702697) (lf 15101272217) (lf 3252619)) (node (lf 10537361555) (lf 106115557187765) (lf 17114587343) (lf 3473719)) (node (lf 15100813457) (lf 1728707) (lf 1908905) (lf 3449251))) (node (node (node (lf 22541666230281) (lf 126455112319016) (lf 22541666230281) (lf 22541666230281)) (lf 1925307) (lf 1712209) (lf 141304224768189)) (node (node (lf 29139004497941) (lf 15772418144) (lf 29139004497941) (lf 29139004497941)) (lf 12550840499) (lf 53332555816989) (lf 3178773)) (node (lf 85837127663781805736280076) (lf 7084401006900703232156) (lf 9445746397716005191840) (lf 3227975)) (node (lf 29140078370853) (lf 127008023109831) (lf 16980484269) (lf 85771570872336)))) (node (node (node (node (lf 1597575) (lf 105563317338136) (lf 1597575) (lf 1597575)) (lf 56628540203047) (lf 1679555) (lf 16040960233)) (node (node (lf 95118293082253) (lf 13087719478) (lf 95118293082253) (lf 95118293082253)) (lf 4228259887) (lf 14564352197) (lf 1153061708313116862)) (node (lf 12282175639) (lf 105015642841255) (lf 14832738461) (lf 3309861)) (node (lf 14966513807) (lf 12819325111) (lf 57731273252903) (lf 3277149))) (node (node (node (lf 13221601413) (lf 13087506460) (lf 13221601413) (lf 13221601413)) (lf 1035927981531660455) (lf 14832771277) (lf 2056403)) (node (node (lf 11745222791) (lf 136352327729216) (lf 11745222791) (lf 11745222791)) (lf 16040452239) (lf 119311441649815) (lf 17249050817)) (node (lf 1261021641035644936) (lf 1548349) (lf 123710025162959) (lf 3326251)) (node (lf 35736342700049) (lf 141300197728417) (lf 8121032807) (lf 3342697))) (node (node (node (lf 13355901063) (lf 15435874339) (lf 13355901063) (lf 13355901063)) (lf 792726454291169416) (lf 7449862223) (lf 140754200363224)) (node (node (lf 1204243) (lf 16913031292) (lf 1204243) (lf 1204243)) (lf 106114751766697) (lf 1794139) (lf 3326211)) (node (lf 12550627475) (lf 139100906021045) (lf 53332689952801) (lf 3350935)) (node (lf 123705863938201) (lf 1679557) (lf 893035) (lf 3187075))) (node (node (node (lf 79790579942186610048679940) (lf 138549740404776) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 4094042157) (lf 6510223377) (lf 139104127525053)) (node (node (lf 10182836931262867980292) (lf 15435915366) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 837769598330101906) (lf 68725987057693) (lf 3227927)) (node (lf 121508719730843) (lf 35738356244535) (lf 1892579) (lf 3490121)) (node (lf 99517413531813) (lf 1035945575865442498) (lf 1957999) (lf 105562780467216)))) (node (node (node (node (lf 872488965) (lf 123155503644696) (lf 872488965) (lf 872488965)) (lf 88859811120685952352403462) (lf 1794255) (lf 17248919785)) (node (node (lf 112710479093893) (lf 12214689846) (lf 112710479093893) (lf 112710479093893)) (lf 7449468967) (lf 14497235140) (lf 141304359002337)) (node (lf 118209782161559) (lf 104465886920854) (lf 1826911) (lf 3309863)) (node (lf 999887088542466190) (lf 140200551833775) (lf 1612345848116068390) (lf 3318163))) (node (node (node (lf 1543577607) (lf 15771861020) (lf 1543577607) (lf 1543577607)) (lf 1384489) (lf 13758931085) (lf 1728691)) (node (node (lf 44533509398537) (lf 14362894422) (lf 44533509398537) (lf 44533509398537)) (lf 35737416622097) (lf 999917878962077846) (lf 141303956119745)) (node (lf 87971199107208) (lf 35738221977645) (lf 15101321423) (lf 3244337)) (node (lf 10805813401) (lf 9445602264933595480224) (lf 1621361843598311464) (lf 3244399))) (node (node (node (lf 13745036271623) (lf 17046683683) (lf 13745036271623) (lf 13745036271623)) (lf 1044931881915957384) (lf 14027448463) (lf 17114816731)) (node (node (lf 12013723795) (lf 126458199326806) (lf 12013723795) (lf 12013723795)) (lf 12953460909) (lf 16846135515) (lf 3514795)) (node (lf 1286173) (lf 139101174472885) (lf 1585320401457250336) (lf 3506497)) (node (lf 106113677861009) (lf 5839118407) (lf 1925347) (lf 3416479))) (node (node (node (lf 84122371432581) (lf 12080144436) (lf 84122371432581) (lf 84122371432581)) (lf 11879686309) (lf 14027448465) (lf 1139548160517701820)) (node (node (lf 30238247673863) (lf 139653412798566) (lf 30238247673863) (lf 30238247673863)) (lf 103915996995749) (lf 15101305051) (lf 3408153)) (node (lf 8117414157133615939724) (lf 69823350956079) (lf 15235326117) (lf 3244363)) (node (lf 12148088997) (lf 7047094343) (lf 13503516619794991923246) (lf 123154966773776))))) (node (node (node (node (node (lf 548871) (lf 138548129792016) (lf 548871) (lf 548871)) (lf 810742502202318980) (lf 1477224662940811272) (lf 17114718383)) (node (node (lf 756683911430455428) (lf 12080472116) (lf 756683911430455428) (lf 756683911430455428)) (lf 11611185293) (lf 1008921229322190992) (lf 210015244632126)) (node (node (lf 10256632912558071889926) (lf 17046683755) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 12617949348) (lf 15101305037) (lf 3293467)) (node (lf 14966595739) (lf 140200686117051) (lf 129757943185572) (lf 3359063))) (node (node (node (lf 2483200005) (lf 138548666662936) (lf 2483200005) (lf 2483200005)) (lf 127005875314855) (lf 1679437) (lf 1153052362330144976)) (node (node (lf 918828892453707908) (lf 12885450816) (lf 918828892453707908) (lf 918828892453707908)) (lf 12819243183) (lf 188022797295686) (lf 17249067233)) (node (lf 14429642887) (lf 12685107355) (lf 69825498701903) (lf 3506473)) (node (lf 1318945) (lf 35738356162593) (lf 131407143297191) (lf 3514795))) (node (node (node (lf 9597689991) (lf 12080021539) (lf 9597689991) (lf 9597689991)) (lf 10920940892388331929636) (lf 1695823) (lf 2039929)) (node (node (lf 114909770817679) (lf 876611) (lf 114909770817679) (lf 114909770817679)) (lf 11215908654132681342992) (lf 136904298930391) (lf 3195139)) (node (lf 118757994471560) (lf 68723839311901) (lf 140202699579599) (lf 3522869)) (node (lf 12953329817) (lf 581699) (lf 15638257833) (lf 3252619))) (node (node (node (lf 22541666164741) (lf 13087604776) (lf 22541666164741) (lf 22541666164741)) (lf 1925293) (lf 14966972559) (lf 8389369917)) (node (node (lf 15944596496403) (lf 139652339056726) (lf 15944596496403) (lf 15944596496403)) (lf 12953460881) (lf 9224371956933029675162) (lf 3293455)) (node (lf 85835946946058649289785356) (lf 139100905971885) (lf 141302345474257) (lf 3260741)) (node (lf 303139) (lf 56630687948871) (lf 1941709) (lf 3506559)))) (node (node (node (node (lf 1204357) (lf 92369177608216) (lf 1204357) (lf 1204357)) (lf 30239321546759) (lf 745551) (lf 131407143362735)) (node (node (lf 1155085) (lf 139650057355316) (lf 1155085) (lf 1155085)) (lf 15906218125) (lf 14698602707) (lf 1153061709118554334)) (node (node (lf 100615582834835) (lf 139654889193596) (lf 100615582834835) (lf 100615582834835)) (lf 170428463505430) (lf 123709890863261) (lf 3440925)) (node (lf 14966546583) (lf 12953575599) (lf 1892455) (lf 3539287))) (node (node (node (lf 11074084997) (lf 100066027552796) (lf 11074084997) (lf 11074084997)) (lf 127005338427527) (lf 6241755205) (lf 1153052362061512880)) (node (node (lf 113809185431687) (lf 126456722931776) (lf 113809185431687) (lf 113809185431687)) (lf 16040452263) (lf 1540282755446259734) (lf 141304224751841)) (node (lf 18143619768341) (lf 12550824091) (lf 123710025195735) (lf 3244331)) (node (lf 35736342732817) (lf 1441187619047604256) (lf 1071984270166769830) (lf 3457383))) (node (node (node (lf 11208351879) (lf 1597475) (lf 11208351879) (lf 11208351879)) (lf 97318121824421) (lf 5436465167) (lf 17181909224)) (node (node (lf 7674638256168252850316) (lf 16643981379) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 106114751783057) (lf 16711884953) (lf 3260675)) (node (lf 12550643867) (lf 106115557187741) (lf 9371954918371161194702) (lf 3506487)) (node (lf 15101075617) (lf 1859779) (lf 16712016041) (lf 3473785))) (node (node (node (lf 1677860873) (lf 11275165736) (lf 1677860873) (lf 1677860873)) (lf 128655344124076) (lf 6510223439) (lf 141304224653533)) (node (node (lf 29138736029701) (lf 136354475212896) (lf 29138736029701) (lf 29138736029701)) (lf 12148170899) (lf 68725718605853) (lf 3227925)) (node (lf 85837127663781805736230924) (lf 9298023808194401697964) (lf 9445746397716005126304) (lf 3375433)) (node (lf 24741763391493) (lf 118211393151111) (lf 16980484301) (lf 92368640737296)))) (node (node (node (node (lf 1597587) (lf 10201096216) (lf 1597587) (lf 1597587)) (lf 56628540137479) (lf 1794253) (lf 17248936173)) (node (node (lf 112710479126669) (lf 117659958689846) (lf 112710479126669) (lf 112710479126669)) (lf 7449485359) (lf 14832836805) (lf 1148555359906676926)) (node (lf 14429659287) (lf 104465887019174) (lf 16980353181) (lf 3326245)) (node (lf 14966841495) (lf 140200551866551) (lf 61029808136231) (lf 3293533))) (node (node (node (lf 13221798021) (lf 117658213859356) (lf 13221798021) (lf 13221798021)) (lf 1035923583082487942) (lf 15906513101) (lf 2056371)) (node (node (lf 13892706439) (lf 138551351017536) (lf 13892706439) (lf 13892706439)) (lf 8781505959783715618958) (lf 999917878962176198) (lf 141304224555201)) (node (lf 1261025489527685128) (lf 35738222026805) (lf 140202833862871) (lf 3457327)) (node (lf 53328528744465) (lf 869299194305052832) (lf 66527500754985) (lf 3178861))) (node (node (node (lf 13356032135) (lf 1925155) (lf 13356032135) (lf 13356032135)) (lf 1044931881915957412) (lf 14027448519) (lf 17114833147)) (node (node (lf 1543675923) (lf 17046683715) (lf 1543675923) (lf 1543675923)) (lf 97318390276241) (lf 6376104027) (lf 3350935)) (node (lf 14698111123) (lf 139100906021021) (lf 53332555735073) (lf 3375425)) (node (lf 106113677893777) (lf 13758931077) (lf 909419) (lf 3219847))) (node (node (node (lf 84122371432583) (lf 139649252048936) (lf 84122371432583) (lf 84122371432583)) (lf 3288702989) (lf 12396644407632502292496) (lf 1153060609606910172)) (node (node (lf 1237015) (lf 15772467302) (lf 1237015) (lf 1237015)) (lf 1482805) (lf 68725718491165) (lf 3277079)) (node (lf 846764701413228684) (lf 69823350956091) (lf 15906709731) (lf 3539273)) (node (lf 95119098552453) (lf 963883583311200390) (lf 69826438291535) (lf 9664225296)))) (node (node (node (node (lf 1409359877) (lf 126454038577176) (lf 1409359877) (lf 1409359877)) (lf 100617059377319) (lf 1925327) (lf 17248919761)) (node (node (lf 112711552966797) (lf 15772074038) (lf 112711552966797) (lf 112711552966797)) (lf 4228243471) (lf 14765670596) (lf 141304359002305)) (node (lf 12282159251) (lf 855784546461073558) (lf 53332690034775) (lf 3326247)) (node (lf 999903581619568790) (lf 17114325175) (lf 13208364209916567142438) (lf 3375457))) (node (node (node (lf 2617319431) (lf 136349911810076) (lf 2617319431) (lf 2617319431)) (lf 26940786663433) (lf 15906611405) (lf 137454121795762)) (node (node (lf 82208726765350394861289480) (lf 15033172035) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 35737416605737) (lf 999917328870719638) (lf 17248821441)) (node (lf 972865490711134344) (lf 35738221977629) (lf 17114603743) (lf 3309873)) (node (lf 10805813393) (lf 1153027620231053472) (lf 1908967) (lf 3285391))) (node (node (node (lf 22541666164743) (lf 98967321215016) (lf 22541666164743) (lf 22541666164743)) (lf 1044931881915941000) (lf 14966972615) (lf 17114816699)) (node (node (lf 14161207443) (lf 14362173526) (lf 14161207443) (lf 14161207443)) (lf 11879686289) (lf 14832853147) (lf 3547567)) (node (lf 51129505521685) (lf 106115557073053) (lf 1585320401323032608) (lf 3522881)) (node (lf 123705863905425) (lf 6912860231) (lf 2056427) (lf 3539325))) (node (node (node (lf 92918464454789) (lf 13087703092) (lf 92918464454789) (lf 92918464454789)) (lf 12685025453) (lf 15101206733) (lf 1153060608667254972)) (node (node (lf 47830433718279) (lf 16643981419) (lf 47830433718279) (lf 47830433718279)) (lf 103366241173668) (lf 139103322218715) (lf 3424537)) (node (lf 990895282651873420) (lf 69823216705591) (lf 15906709669) (lf 3260747)) (node (lf 11342749829) (lf 5436399625) (lf 17114718439) (lf 126453501706256))))) (node (node (node (node (node (lf 548883) (lf 139647641436176) (lf 548883) (lf 548883)) (lf 1368103) (lf 1477237857080344584) (lf 16040714415)) (node (node (lf 756688309476966532) (lf 15772057652) (lf 756688309476966532) (lf 756688309476966532)) (lf 15906218149) (lf 1761491) (lf 210015244501054)) (node (node (lf 10256777027746147745798) (lf 17047576702) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 1499191) (lf 16980386013) (lf 3326235)) (node (lf 14966595727) (lf 106115691372719) (lf 127558517031076) (lf 3424599))) (node (node (node (lf 4630683653) (lf 139648178307096) (lf 4630683653) (lf 4630683653)) (lf 127004935774343) (lf 5436448837) (lf 1153052362330144944)) (node (node (lf 1216014783430647814) (lf 13087801408) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 16040468655) (lf 188022797295638) (lf 17249067201)) (node (lf 14429905047) (lf 16845873339) (lf 69825364451415) (lf 3522857)) (node (lf 18143888220177) (lf 11806208975238779502624) (lf 1071984270166999238) (lf 3539297))) (node (node (node (lf 10134560903) (lf 12214255651) (lf 10134560903) (lf 10134560903)) (lf 10920940888539839889416) (lf 5436465223) (lf 25233924200)) (node (node (lf 6493974569610265067656) (lf 1925187) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 106114751783081) (lf 136903762043033) (lf 3219847)) (node (lf 1269787) (lf 68723570810909) (lf 14967038159) (lf 3359031)) (node (lf 15100813465) (lf 1614019) (lf 136904835915945) (lf 3375481))) (node (node (node (lf 1677795333) (lf 117659019165736) (lf 1677795333) (lf 1677795333)) (lf 1532079) (lf 16040714383) (lf 1711436585126035516)) (node (node (lf 29138736029715) (lf 126458870415456) (lf 29138736029715) (lf 29138736029715)) (lf 7084346957107568115856) (lf 1810525) (lf 3440913)) (node (lf 85837127537679366701088780) (lf 139100905971869) (lf 9445746397716005191888) (lf 3293509)) (node (lf 319523) (lf 56630687883271) (lf 1941677) (lf 3539327)))) (node (node (node (node (lf 1597573) (lf 98966247473176) (lf 1597573) (lf 1597573)) (lf 56628540153895) (lf 12175328519692063703106) (lf 140203773255855)) (node (node (lf 86321394720901) (lf 105565330604086) (lf 86321394720901) (lf 86321394720901)) (lf 1433647) (lf 14430134419) (lf 1153061709118554302)) (node (lf 118207768879251) (lf 170427993604118) (lf 139103322218653) (lf 3522845)) (node (lf 12819062927) (lf 140200686117039) (lf 61029942616135) (lf 3440987))) (node (node (node (lf 13221568645) (lf 105563585773596) (lf 13221568645) (lf 13221568645)) (lf 127005875298439) (lf 7315497029) (lf 1153051262549885104)) (node (node (lf 11745239183) (lf 12885778496) (lf 11745239183) (lf 11745239183)) (lf 12819226767) (lf 122610110881991) (lf 141304224751809)) (node (lf 13745439023113) (lf 16845856923) (lf 140202833862875) (lf 3260715)) (node (lf 53328528777233) (lf 1441187618913386528) (lf 1071983720075411622) (lf 3506535))) (node (node (node (lf 13355835527) (lf 14362001443) (lf 13355835527) (lf 13355835527)) (lf 128104984289447) (lf 6375989319) (lf 17181909208)) (node (node (lf 7674638256168252850312) (lf 16644595832) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12953460911) (lf 136904298930329) (lf 3293443)) (node (lf 14698127515) (lf 139101174472891) (lf 1843297) (lf 3522871)) (node (lf 88521223381137) (lf 1613893) (lf 16712016041) (lf 3506553))) (node (node (node (lf 2751602697) (lf 15771959336) (lf 2751602697) (lf 2751602697)) (lf 1417261) (lf 6510223437) (lf 141304224653501)) (node (node (lf 29139004465157) (lf 138553498501216) (lf 29139004465157) (lf 29139004465157)) (lf 12550856883) (lf 68725987057741) (lf 3277077)) (node (lf 121506840682651) (lf 9298023808194401632412) (lf 9445746397715736690848) (lf 3424585)) (node (lf 29139809902597) (lf 127007486173319) (lf 16980484269) (lf 98965710602256)))) (node (node (node (node (lf 106662426886276) (lf 13087473688) (lf 106662426886276) (lf 106662426886276)) (lf 88858040197222780681601030) (lf 1925325) (lf 17248936169)) (node (node (lf 112711552868493) (lf 123157516910646) (lf 112711552868493) (lf 112711552868493)) (lf 4228243495) (lf 120960776290500) (lf 141304359002361)) (node (lf 100615582834823) (lf 104465887019158) (lf 139103053652125) (lf 3211559)) (node (lf 14966841487) (lf 17114325179) (lf 1612349146718330950) (lf 3342685))) (node (node (node (lf 882795696314450053) (lf 123155772080156) (lf 882795696314450053) (lf 882795696314450053)) (lf 1035927981128999046) (lf 14832738501) (lf 1859795)) (node (node (lf 13892968591) (lf 139650862661696) (lf 13892968591) (lf 13892968591)) (lf 1450033) (lf 999917878962176150) (lf 17249018081)) (node (lf 1261025489527668744) (lf 35738222026781) (lf 15101321431) (lf 3178801)) (node (lf 53330676293657) (lf 1153027620231151792) (lf 7047274537) (lf 3309933))) (node (node (node (lf 7305658333200028598407) (lf 16643981347) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 8560081976655523119240) (lf 14966989007) (lf 16980599003)) (node (node (lf 1812127763) (lf 17047249022) (lf 1812127763) (lf 1812127763)) (lf 11879686313) (lf 1558297154291458074) (lf 3449251)) (node (lf 14698373275) (lf 106115557138605) (lf 1585320401457348688) (lf 3408193)) (node (lf 123705863938193) (lf 1613957) (lf 1941739) (lf 3375485))) (node (node (node (lf 92918464454791) (lf 100067638165556) (lf 92918464454791) (lf 92918464454791)) (lf 7315267629) (lf 15101206735) (lf 1153060609606910140)) (node (node (lf 30238247673875) (lf 136354877866086) (lf 30238247673875) (lf 30238247673875)) (lf 33538661720085) (lf 12839366271999406604316) (lf 3293463)) (node (lf 990879889489084556) (lf 35738356211759) (lf 15638225061) (lf 3162443)) (node (lf 11611218085) (lf 1035941177349128326) (lf 69826438291503) (lf 13087408144)))) (node (node (node (node (lf 4630585349) (lf 10201423896) (lf 4630585349) (lf 4630585349)) (lf 96218610196615) (lf 1794243) (lf 17248919729)) (node (node (lf 774704907479523460) (lf 136351656640566) (lf 774704907479523460) (lf 774704907479523460)) (lf 7449600047) (lf 14765719748) (lf 17249067257)) (node (lf 14429642899) (lf 4228358203) (lf 69825498701915) (lf 3375401)) (node (lf 999903581619568782) (lf 17114325167) (lf 1612349146650951718) (lf 3408225))) (node (node (node (lf 2617434119) (lf 138548935098396) (lf 2617434119) (lf 2617434119)) (lf 57727112241161) (lf 14832738445) (lf 1024121)) (node (node (lf 82209907356971112272592904) (lf 15033983072) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 35737416605713) (lf 15101272279) (lf 9482770506747171569856)) (node (lf 118757994471574) (lf 68723839311925) (lf 140202699612375) (lf 3375413)) (node (lf 12953329821) (lf 1153027620096835744) (lf 16712016103) (lf 3309935))) (node (node (node (lf 1677795335) (lf 100066832859176) (lf 1677795335) (lf 1677795335)) (lf 10994736881380318609442) (lf 16040714439) (lf 16846119099)) (node (node (lf 12013756563) (lf 15772336214) (lf 12013756563) (lf 12013756563)) (lf 106114751733905) (lf 14967070875) (lf 3383707)) (node (lf 33537050976269) (lf 139101174472877) (lf 141302345490649) (lf 3547567)) (node (lf 123708011454617) (lf 6912925767) (lf 1941613) (lf 3359103))) (node (node (node (lf 92919001325701) (lf 117659824472116) (lf 92919001325701) (lf 92919001325701)) (lf 11879686285) (lf 123709085556881) (lf 2089087)) (node (node (lf 47832447000599) (lf 16644923512) (lf 47832447000599) (lf 47832447000599)) (lf 12617949362) (lf 16980353243) (lf 3473689)) (node (lf 990895282853224588) (lf 69823216672815) (lf 15637979301) (lf 3293515)) (node (lf 12148121765) (lf 7047012361) (lf 16040911055) (lf 9664552976))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x20f2487c3df0949 0xccc19e867b0a2a 0x1bf43e587a09223 0xc5a48ac5591227) (w 0x7e4182491785d2 0xe141c7826c9233 0x1b7c3c284aa870b 0x2821c7c1350df2)) (q (w 0xd6417f491b8876 0x247e2a284b4923b 0x1db4490c7e10f09 0x1b643d6859a9247) (w 0x1f843a346d98f12 0xc34493c6f9124b 0x1f663ed87d89253 0x24ae21d843702f9))) (q (q (w 0x4c2496c6390b51 0x7ec181492f81fe 0x2b406549318c76 0x1a32056c423014a) (w 0x178c33a49338c66 0x1be249bc657126b 0x24ee25389399242 0x1f8c343493d826a)) (q (w 0x126249fc7870dae 0x250e33a89418c66 0x12da4a2c6550ce9 0x1f843ef4947822a) (w 0x42c08880169293 0x253649f84a69297 0x253e17882ef02b1 0x22d24a8c5e31115)))) (q (q (q (w 0x9b24a9c8ef039a 0x1c2a4aac383071a 0x1a7433c470b8fb6 0x73445949578caa) (w 0x1a5c45a495991da 0x1abc45b495b8d46 0x25124adc95b121a 0x257643a88730bc6)) (q (w 0x19e24afc7d50ef1 0xd6c4ab49618caa 0x25963f0879c92c7 0x25a62ad89678fbe) (w 0x1d0a4b5c39f04d9 0x164432347438f96 0xe4434845918d0a 0x22ca4b7c54912db))) (q (q (w 0x256c484890b0d3a 0x1eb43e1878892b7 0x25ce1ce831692e3 0x1e124bac5e30b05) (w 0x25de252896592ca 0x1e8a4bcc2250b55 0x25f63ad897b8f4a 0x19da4bfc6db0fc9)) (q (w 0xde434349818caa 0x26163f087549307 0x1d52082c6f10209 0x261e18586f1924a) (w 0x9b24c4c1bb0331 0xb4c136498b83e6 0xa7414c830a931b 0x263e0dd819a8533))))) (q (q (q (q (w 0x1bda4c8c5e30cf9 0x18d433b46d18da2 0x1cc43cd877e8def 0xbfa4c9c25f081e) (w 0xb841db499585da 0x26660f98304932f 0xef24cdc35b0cf1 0x1cca4cec1c50722)) (q (w 0x1262399c25f0daa 0xe141db499f890e 0x19e24d0c35b03e6 0x196413649a386ce) (w 0x251e2a48946934b 0x1bca4d3c1bb0279 0x145424c46f38f8a 0x26ae17482fe9353))) (q (q (w 0x26b62ad897d0759 0x1d024d7c27b04d9 0x233c00b49b18fb6 0x26ce2f4867c919f) (w 0x52c00b49b58a2e 0x26e6291855a936f 0x26ee28a86551345 0xc6a4dec36705fd)) (q (w 0xe5413649bf843a 0x1f7e4c287de872b 0x9724e0c6970c99 0x1f224e1c1fb05c2) (w 0x27163ac87c98f96 0x1ea24e3c28104d9 0x178c31249c98fc2 0x273631d83189397)))) (q (q (q (w 0x189a4e7c50b0acd 0x1cc412f49d18bc6 0x71c29e856e8e63 0x27560fd825693a7) (w 0x275e2f582d70c5d 0x276636f8785094d 0x22ec4a549db8f3a 0xba44de494b822a)) (q (w 0x1bc637883aa93bb 0x160a4efc3d70935 0x20924f0c431086a 0xf4c24b49e38c86) (w 0x279e1bc830a93cb 0xc2a4f4c7550755 0x1d62378c3790de2 0x15324f5c7210f96))) (q (q (w 0x66422e89ed89be 0x19a424c49ef8342 0x197c31e46698c7a 0x27ce0d886f093e3) (w 0x12924fac51113c9 0xc2c3a686db0f16 0x1e1a4fbc3790a46 0x27ee3f189f98f96)) (q (w 0x12924fec5a10ca1 0x1dba4ffc6df0f0a 0x28063d0876f8f96 0x28162ad8a038812) (w 0x1d22503c6550d19 0xc2c3a4c7e30f96 0x1bc3f44a098d0e 0x28361b2826c9417)))))) (q (q (q (q (q (w 0xc1431d86710939 0x1f2c3904a0f8602 0x28361a98a0c8e43 0x284620189ff0ed9) (w 0x15640a381a5033d 0x1de420784e909ae 0xdec2fd87b90d8e 0x1f8c343868306e2)) (q (w 0x205440f878f0f42 0x1e1c25244d78a46 0x11bc26b86c78dae 0x135c27785568daf) (w 0xf6436385230f42 0xf6436b88250a46 0xfd422e8461088a 0x206429180550792))) (q (q (w 0x1ae43558813104a 0x27f4260864d0b1a 0x262c18044d78b42 0x1b7c3a3830e8d8f) (w 0x1e1e17483008daf 0x193426b869f104d 0x148c25244d78b42 0x262e03e825c8f1f)) (q (w 0x27f60a7850309c9 0xbf2509c2eb04d9 0xda41364a1583fe 0x7ec2c2435586aa) (w 0x66c19483a0942f 0x1b543694a198342 0x1b5617680e28da7 0xbfc1c9828304d9)))) (q (q (q (w 0x286e17489170602 0x155a50ec2ef0c79 0x161a50fc7e512f6 0x1e943c542018402) (w 0x1a1a511c74d1443 0x289e18b8a2586e2 0x2822514c2ef04d9 0xf3c2c34a2b86f2)) (q (w 0x28be2d0864c945b 0x1564518c97d0755 0x25de4bb85589467 0x156251ac3710615) (w 0xa043124a37836e 0x25942ac4a398c5a 0x28f6260864a9477 0x1e2c36d874d061d))) (q (q (w 0x9b251fc4ab0db7 0x3fc51f4a418cba 0x1e943b94a3f8a46 0x92420487250ee7) (w 0x29161a286f09487 0x2552381c6dd0e05 0x6fc1df83bd06ba 0x292607a8134948f)) (q (w 0x22525c46b0ab9 0xeda365c6cb0d92 0x1892526c2a90546 0x245409b4a4f890a) (w 0x29460a6819c922b 0x27c2529c06b0269 0x1ccc3e04a55891a 0x1b0c3da85e094af))))) (q (q (q (q (w 0x18a252cc40f0eee 0x28a418b4a5b88d6 0xba417e4a5d8456 0x1c9e36e872694bf) (w 0xc2c3a7c6dd0e9d 0x1574500840494c3 0x2996176801694c7 0x9b2533c2ff1232)) (q (w 0x5340bd4a698442 0x1b7636e874494d7 0xc1417f820314c9 0x29960ff8a5e8e8b) (w 0x298a536ca010ab9 0x7a45164a6388e6 0x1cb6396825e945b 0x103a537c071080d))) (q (q (w 0xd2c1364a718ef6 0xd8c1a8826c94e7 0x1b1a53bca6714eb 0x1b1e2ee8635064e) (w 0x243253cc473100d 0x139253dc69f0d56 0x196c2a18a7d829e 0x1d043ed86fa94ff)) (q (w 0x1f6e0de80d08e83 0xbfa540c02d010d 0x1aac5174a838506 0x2a1e355864c950b) (w 0x2a2636f874713cd 0x1bfc3b8c7c30ee1 0xbce06f82f29517 0x19ea546c08f02fd)))) (q (q (q (w 0x1d641d64a8f8bde 0x1c403687ec9523 0x2a56489855c9527 0x17bc2c24a97826e) (w 0x6dc0d5882e9533 0xc4449381349537 0x1b0c3608008924f 0x1b0e36d84a88d83)) (q (w 0x1bfc391c7c30e45 0x2a7e49c84a8953b 0x2a8e07f8aa1925e 0x1e2e3c5897f0d05) (w 0x12aa4bfc1ab0ab1 0x17745204aa581ea 0x2a9e03587f89483 0x4d253bca770461))) (q (q (w 0x3fc1874aa981f6 0x1bf63e586fc9557 0x28ec3c74aad8eb2 0x19543474aaf8a46) (w 0x17ec1ba8a569563 0x295e3418687053e 0x1e12559c067026d 0x1e3a4c2c3af130a)) (q (w 0x156c3ce86df0f0a 0x1e161ec878e8dbf 0x5fa55ac487096d 0x5a55bc093037a) (w 0x18ec176849d005e 0x7cc13e830104ba 0x122c00b4ab994ce 0x284c180863d03f2))))))) (q (q (q (q (q (q (w 0x107453b85191572 0x13041fa84110836 0x88453386510d8e 0x1542d185a1044a) (w 0x80c00b46c78792 0xf24509c63d0916 0x29de3ce855894cf 0x5c55cc3d70b0d)) (q (w 0x2aee1e4830105da 0x168c55d82fb14cd 0x4d2533c0550b42 0x1a7c3304abb80e2) (w 0x2a142d0864d14ce 0xf241fa841b04ce 0x1942533c05504d2 0x16845338abd8982))) (q (q (w 0x1d1602a83c90e8a 0x299e1d78aad0269 0x107413683271425 0xbfc14184c107ea) (w 0x8c417487870ca2 0x153c1e486c70e8a 0x2a142d185a100aa 0x1d1607a84a88d8f)) (q (w 0x284e0d584f314ed 0x228255fc0ed026d 0x168455e4ac18c86 0x238c51f88a09587) (w 0x2b160a58178947f 0x154563c3c907e9 0x2b0c3218a3e9593 0x2a1426b820707b2)))) (q (q (q (w 0x2b0e04980cc947f 0x29ea565c24d0b09 0x28fe51f8acd8c86 0x5fc0bc808f136d) (w 0x190c45a49b7892a 0x12ac4b2855a959f 0x2a2e545813492cb 0x682568c2dd0199)) (q (w 0x1ae445a4ad38712 0x2b5e542864315ab 0x5bc56cc3d70939 0x18ec178894f002e) (w 0xf2418b89ef0346 0x80400b4adb8a9e 0x9b431e848b0926 0x2b6c18983930cc2))) (q (q (w 0x240c02a83c90ca2 0xc4e1eb849e8403 0x148c1c780f50401 0x1174038869f14f6) (w 0x16841ec841b08c2 0x2b5c0db822b0b46 0x28fc112887309ae 0xf241fa8a8511c6)) (q (w 0x190c2d08abd00aa 0x68c0b781a08403 0x219c29188748b47 0x122c178863c95b7) (w 0x2b7e2748aae95bb 0xbc4570c14b01c5 0x6400b8ae38916 0x1dec3e286c90012))))) (q (q (q (q (w 0x13cc277882b081e 0x3e407e8adf155e 0x148c43b838f01ea 0x1c434f888d13ee) (w 0x211443d888510ba 0x6dc100887f1116 0x1541e483d9040e 0x11143638a8509ae)) (q (w 0x1ae443c420187d6 0x806363820115ae 0x223226bc3970d29 0x21e44fb86c98d3e) (w 0x28fc43f88770d72 0xf641038201044a 0x168432683eb0d8e 0xf2455e83f48403))) (q (q (w 0x80602a85a10402 0x16841fac4cd0ca1 0x25f42ae42018402 0x1b1e3f0876c8b43) (w 0x4ea3bdc07b0191 0x1f8438f4a3f81ea 0x20406747478e8e 0x2a1624589a88fc3)) (q (w 0x50a56bc14f02f1 0xcb431e4adf8386 0x257c3cc4ae5865e 0x1dea295c52b081e) (w 0xc941b6477b811e 0x135e32e84d686db 0x1e8c3d2875b075d 0xb041d747998aba)))) (q (q (q (w 0x257e1ab8a728f47 0xc02539c28306dd 0xb8c3f04ae78406 0x2ba6266864a8fc3) (w 0x1ab4575c6431219 0x80435b88f095db 0x121c24d4aef945e 0x28bc34f8aee95e3)) (q (w 0xd140d483ae945f 0x2bce54e813695df 0x9b257ac0710491 0x257a57bc95f14ca) (w 0x2be61de83b9059a 0x33a57dc4c50c9d 0x1f2c3f14afd815e 0x2c06264864e95ff))) (q (q (w 0x170c581c6b70c99 0x16fc2b985aa960b 0x2c26305826c960f 0x12d2585c5330969) (w 0x12e2586c48d0a5a 0x233a587c121091e 0x240c4af4b118242 0x16fc3264b1386b6)) (q (w 0xd341ae826c962b 0x2c5e29e8690869b 0x2bda4b8c9710951 0x2bde18a8381070e) (w 0x2c6602980550631 0x16a258dc28502fd 0x13740ac4b1d8ae6 0x5140168300963f)))))) (q (q (q (q (q (w 0x2c8e16783bc9643 0x1eaa592c57f0601 0xb6c4aa4aff95fe 0x1eb2593c3b9077e) (w 0x11dc2b747ad8f86 0x2cae29b856e9653 0x2cb623b85330add 0x16ba597c57f0935)) (q (w 0x16fc3284b3187b2 0x2cd62e186529667 0xc845394b378d6e 0xef2539c30105fe) (w 0xd5c4af89550546 0xefc16c89549673 0x2bc15a4b3b8772 0x2ce44aa82cd167b))) (q (q (w 0x2ce659d835712be 0x9b259fc63505fd 0xefc1c0838705b6 0xf642d54b418772) (w 0x8ac18a4b43840e 0x2d1e49087c6968b 0xe041364b49894e 0x2d360a683309697)) (q (w 0xc125a7c4bf1569 0x5340bc4b51805a 0x2d562f1867696a7 0x16aa4d7c2a5135d) (w 0xbac4d74b578096 0x2d661df82ff060a 0x1a3a5adc0b30341 0x18e417e4b5d8c62)))) (q (q (q (w 0x2d8631c830096bf 0x16aa369c6d30011 0x102a5b1c5730b7a 0x12418c4b6580de) (w 0x2da62e4865296cf 0x6825b5c2030609 0xe6c1ca4b6d815e 0xe6e133836e872b)) (q (w 0xc625b7c2ad0629 0x2dc617489170552 0xc025b9c7df0d11 0x14d425b4a839506) (w 0x1d763af875c96eb 0xe6418d82ab0341 0x2de61ca891696ef 0x286a5bdc03102fd))) (q (q (w 0xe2c48b4a1b96e2 0x2dfe520868e96fb 0x2e060e689550779 0x101a5c1c5c90c99) (w 0xc52363c7a90d8e 0x1f2c3d547a980a2 0x1f2e28384988f57 0x2e161af834f04d9)) (q (w 0x126a5c3c5730b4d 0x44c09f4b89805e 0x1a443028a409717 0xd1441c4b8d8d26) (w 0x44c4b94b8f91f2 0x25ac5c64b9185d2 0xd5c16d83be92d7 0x2e5631885889727))))) (q (q (q (q (w 0xe5c3484b978cea 0x19da5ccca4104da 0xbfc5ac86350bae 0x246a5acc35b0772) (w 0x1774330491b8066 0x18462ec86108cc3 0xfda1f9c3c907e5 0xf241fc43f78792)) (q (w 0xbce19682f287f3 0x17825cdc4c315e1 0x79c10b45e18ba6 0x86e0f3821a842f) (w 0xf4210cc1e70431 0xf141f443d18786 0x17ee2ea85fa87d3 0x1dea0f8c1e503e1))) (q (q (w 0x72459d477b839e 0x2ce60e48b389677 0x2b24dbc3c7136d 0x1b3c00440ad8026) (w 0x1b1636280088d9f 0x97a004c6cd0011 0x1cac12f46cd8e52 0x97e397825e8e53)) (q (w 0x103a150c7350541 0x1de4207472b8eee 0x1cd63be840e8e5f 0x103a3bbc77f081d) (w 0x1f0c150440f8f02 0x1c063d287008543 0x1ba2387c75f0e1d 0x1f4c36646e98ebe)))) (q (q (q (w 0x1cae3e9872a8d9b 0x1ca2362c7d50d89 0x1f5439747298faa 0x1bb63e286ec8e5f) (w 0x1d8a38cc7c50e31 0x1f143b5475f8f8a 0x1d963de87648ec7 0x97a004c7bd0011)) (q (w 0x1ef439a425f8f7a 0x1b963cd86e48e6b 0x1d9a382c79b0e09 0x1e6c3ca47678f36) (w 0x1b3e3cd86ce8ed7 0x1c523bbc79b0eed 0x1d4c38347158ea6 0x1c763a9871c8e0f))) (q (q (w 0x5a3a9c8cb002d 0xf2c00b44198832 0xf1e1e380168797 0x5a3bcc84d002d) (w 0xf0400b477d9192 0xf261e480168783 0x5a1e6c3cd002d 0x107c00b44138826)) (q (w 0x1dfe4328016883f 0x5a3c0c8a7002d 0x235c00b479591a6 0x1e9645d80168f37) (w 0x5a3dec893002d 0x205c00b47c39186 0x1f4e45f80168f8b 0x5a3eac87d002d)))))))) (q (q (q (q (q (q (q (w 0x20cc00b47f78fee 0x5600a8422802f 0x108a007c00f0845 0x297418d40138026) (w 0x205e0de89b68847 0x233a056c00b0159 0x23fc0078013002a 0x45c08683c69067)) (q (w 0x45c08688ce909b 0x21f63a7830c90cb 0xb5c1b548938fce 0x19f433a862f0cb2) (w 0xdba453c5cb0bc6 0xc042c282eb0bce 0x172c0fd8b61060a 0x179423e86249177))) (q (q (w 0x2a0c1b782fe917f 0xc02461c6350cba 0xc5a464c1fb05da 0x27141d548cb872a) (w 0x235e1ef888291a7 0x26de2e285fd0c4d 0xba452ec1f90601 0xcfc1a2882a973b)) (q (w 0x273411183ca973f 0x2e8e23b85669743 0x12645d2c48b078d 0x145433e4ba7893e) (w 0xb3416c8b4a9753 0xef25a5c3bf0772 0xf3c24e4bab870e 0x29b6536840a975b)))) (q (q (q (w 0x19f433c82811349 0x2696260864e8503 0x9b25d7c6550d21 0x1b2a5d8c2d9059a) (w 0x147c3434bb381ee 0x2ede0748136976b 0x9225a6c2eb1699 0x9125dcc1350612)) (q (w 0x27f25ddc1e703ca 0x27f632b8541091a 0x123c5dec11f01c5 0x2f060a582ed177f) (w 0x2f0e47f8bb11005 0x2ee639387031771 0x1bd608480090de9 0xc325e2c9670ab1))) (q (q (w 0xe2418b4bc781ee 0x2f2e39187cc9793 0x2eba5e6c51f0ab1 0xe444514bcf8a92) (w 0x14fc4194bd18712 0x2f5632c867897a7 0x97e1a4825f0ea1 0x2eba1a4c0a90341)) (q (w 0x1d4634e85490722 0x2f32004c0090ddd 0x10ec05246ef89d6 0x2f36107859a8877) (w 0x20ca5ebc43d0cf1 0x1b3a5ecc5470a82 0x543c04bdb81ca 0x3425eec00f0026))))) (q (q (q (q (w 0x4c3cd4bdf811e 0x2eba5f0c907001e 0xe441dd4be38d3a 0x2a404980c697cb) (w 0x2ece07d8bb297cf 0x12ea5f4c9490d0d 0x4944674beb8a8e 0x4a45884bed823e)) (q (w 0xa4c14a86849623 0xa4c14a868897df 0x2fce34e898097e3 0x2f925fac1bf17c9) (w 0x1b3439b4be58d4e 0x1e0a5fcc2c517ef 0xdf418547838e56 0x2cf61cc8b3c97f7))) (q (q (w 0x2eba5fec699140d 0x4843ca4bff873a 0x7941234c018252 0x7245f24c0383ce) (w 0x2600480f297cb 0x165a602c1e90609 0x20fa603c44f08a6 0x26aa604c35b06b2)) (q (w 0x1c0c3e84c0b86b6 0x1cee365873a981b 0x18b2607c5491219 0x1c41234c118bfa) (w 0x30562368a709827 0x223a60bc38b076d 0x13e260cc8a10d66 0x1cd4365879301ca)))) (q (q (q (w 0x1acc4524c1b94e2 0x18d433c4c1d91a2 0x17543414c1f8606 0x308e1ba86869843) (w 0x309634c86b3116d 0x309445a86a71219 0x30366068646984b 0x121c24e4c27826a)) (q (w 0x30ae03884089853 0x14942ad844b0d05 0x30be1ba83aa985b 0x22618c46d0811) (w 0xd41e34c3381aa 0x30de239840a986b 0x91a554c05d1551 0x17f434a4c39804a))) (q (q (w 0x30f61e78c289877 0x30fe39187cd0c8d 0x191a620c7730f9d 0x310e1d789c5938a) (w 0x12ea622c1270639 0x22c45ee4c478a36 0x311e1ec8c4697bb 0x25b64868c0f12d9)) (q (w 0x1462624c2e5100d 0x2602625c49b086e 0x313e1b28c4d8bd6 0x11ec0cd81710199) (w 0x49405480130a8e 0x2c423d80cc98a3 0x17fc1f5846898a7 0x31562a380b108f6)))))) (q (q (q (q (q (w 0x315e3f585151009 0x17ea4b0c69912c1 0xce46174c598f82 0xae415e8730985f) (w 0x31761b3830498b7 0x317e300822b0b51 0x5400780130f49 0xe1c1db4c6191be)) (q (w 0x156c500840a98c7 0xeb44f5824898cb 0x31a6318869498cf 0xeaa635c3451079) (w 0x121c25e4c6d8eba 0x280e501855c98df 0x264a638cc3d18c9 0x2ab409b4c739846))) (q (q (w 0x31de4a4868898eb 0x19ea5b9cb730759 0x24941864c798cb2 0x1a9c1c28b8c98f7) (w 0x1bfc3b8840a98fb 0xb3c1c28b7e98ff 0x26aa5bfc6a705b6 0x13fc33c4c8186b2)) (q (w 0x83c1234c838cae 0xb940e483ba990b 0x32262f98682990f 0x322645c5ff1065) (w 0x2c423d8519037a 0x196433b4c8d8836 0x2f165e28686991f 0x2ebc50382b11731)))) (q (q (q (w 0x17ac33b4c4f989e 0x101a648c26d141a 0x4c61a4c93879e 0x325e1cf8b8c992b) (w 0x3266292851f0eed 0x326e292851f14e1 0x2f821d3c9eb074d 0x1e725f0c907002a)) (q (w 0x130424c4c7798ee 0x1a7c51e4c9d890e 0x327e3f38688947b 0x25ca650c97d0ab1) (w 0x1a5c4c04ca3824e 0x92454e8134994b 0x329e22f8694953b 0x2ce457c82b112bd))) (q (q (w 0x157259cc1c91676 0x13cc2ac447188e2 0xb6c167826c9953 0x32b61ec84bc9957) (w 0x244c2ad4caf81ea 0x12e2659c1371963 0x31ec3aa4cb587e2 0x32e61bc8c7a996f)) (q (w 0x16ac2d382ad0461 0x2a4637e8a909977 0xde465c87550759 0x32fe1078c66997b) (w 0x19825ebcbd71949 0x123c1e54cc189b6 0x331638187b09987 0x259e2ac89670d05))))) (q (q (q (q (w 0x1a3a651c2e91945 0xb44520826d072e 0x2540bf4cc785ba 0x17a428889449993) (w 0xb4405780cc9997 0x18141cf868e999b 0x2d161cc8b44999f 0x2832668ca7505fd)) (q (w 0x2a40634cd396e2 0x331e663862c99ab 0x91a66bc69f0c95 0x1b461b4cd98e8e) (w 0x100c227855a986f 0x152434a444f88da 0x337638c821899b7 0x156a66fc3d90969))) (q (q (w 0x2fdc1614c07980e 0xddc109830a97ef 0x2ecc10a830e99c3 0x338e398872d0d9e) (w 0x112e22584470b2d 0xf0c2014c07980e 0xac0664ce5878a 0xafc1d74ce7819e)) (q (w 0x33a610e8314857f 0x16a2675c53f0969 0x28be33f85a7145e 0x1a2e345832b0cc1) (w 0x1f3a676c4c70c9d 0x1ed42f04cef92f6 0x6d4239855a99e3 0x33c01580a499e7)))) (q (q (q (w 0x1ab4327402b819a 0x33de350864e99eb 0x33e608581110efd 0x178c67dc6b10ce9) (w 0x33fe283849e99fb 0xd3c5c28cab1755 0x17f45bf4d019682 0x340e02583f696ff)) (q (w 0x193a5abc04916ad 0x1240a04d058d46 0x276c2ac4d078632 0x34261ef897693b7) (w 0x2ac2685ccef0ab5 0x1acc6804d0d8d3a 0x343e03d81449a03 0x243a688c5c90ca1))) (q (q (w 0xe141dc4d139242 0x16cc4354d159726 0x4fc02381449a2f 0x161a68dc3b31a33) (w 0xba45734d1d96c2 0x348604980d09a3f 0x2172691c4890939 0x7fc1824d258c82)) (q (w 0x179c0ff85849a4f 0x34ae2c0849c9a53 0xbfc31a863b0cf6 0x169c10085a89a5b) (w 0x34c61ef8aae9a5f 0x2e0a699c5730b09 0x1ec09d4d358d3e 0x16fc2b985829a6f))))))) (q (q (q (q (q (q (w 0x2bc15180c69a73 0x2dbe1588b6e9a77 0x34f608e81230efd 0x245a69fc4870971) (w 0x16623d4c2e90f52 0x1aac5c14aff95fe 0x350e02882349a83 0x255a6a2c2070635)) (q (w 0x34ba6a3c3610a2a 0x26926a4c5bf0ae6 0x3f43694d4b8d5e 0x353620784a701f2) (w 0xee434982a70699 0x353e52381bf0722 0x267a6a8c3571429 0x24842544d53897e))) (q (q (w 0x355e15182349aab 0x129a6acc5070cf9 0xd8c5324d5b8a36 0x357e0948d3e9abb) (w 0x276a6b0c27d018d 0xc2a6b1c4e90a3a 0x3fc2544d6583ce 0x35a603687f49acf)) (q (w 0xf142358483080a 0x35a409a4d6b8786 0x35b649287c69ad3 0x23526b7c5730c79) (w 0x137424c4d7186f2 0x15726b9c4c109c2 0xb7c3fa4d758356 0x35de02c806d04b6)))) (q (q (q (w 0x30d26bcc14f1061 0x35ee18282ff05da 0x232461a85cf04b9 0x231c6bd8a0d0592) (w 0x35fe0758d789afb 0x12746bf8d7d10f5 0x1c403688630fea 0x6dc09a813100b2)) (q (w 0x1c0c07f84dd09c2 0x35f61e28d670f1a 0x20c40d580eb0261 0x19e41ad836110f6) (w 0x138c6be88a50d5e 0x1e3438180ff09ba 0x4c26bec3c51ace 0x6ac6bc4d7f836e))) (q (q (w 0x360e6bd849c9b03 0x218c46483d70781 0x1e34381813500e2 0x127407f83c51ace) (w 0x2344321887b1b02 0x22e426e84e11afa 0x360626484989afb 0x22f26c2cd711149)) (q (w 0x13742708d7d1b02 0x148c1bc893e9afb 0x1a5c45288d51b03 0x361e1e28d670d5e) (w 0x173c4608bcd10c5 0x1eb41e285b10b86 0x362e3c4864d1b13 0x21ea6c6c4cd0c9d))))) (q (q (q (q (w 0x133424c4d8f8c86 0x35f440a84dd09c2 0x35226b9c8911ae6 0x359a6bec6890be6) (w 0x21f43c64d91878a 0x365630286929b27 0xc1417682030781 0x19044664d9785fe)) (q (w 0x218a6cdcd731b33 0x16c42dc80591386 0xf0c1e28403080a 0x367626584989387) (w 0x21ea6cfc63f11a1 0xd6c6c14da18c82 0x366c43d863f11a2 0x35cc46684dd09c2))) (q (q (w 0x1a646b883aa9b07 0x35c633d86750666 0x2c726bcc1b11af1 0x164450688c10c02) (w 0xc2c43d85b1040e 0x1f241bc86410c8e 0x1d6446a89251292 0x19d46b886990eaa)) (q (w 0x178c2c8c8c70cf6 0x13742718d79163b 0x138c67e4d7991a2 0x2d1c3234d9b89ba) (w 0x23426d1cd67168f 0x35e66bc88bd1b36 0x369635884830ad9 0x35cc4668d791121)))) (q (q (q (w 0x233431f8d83114a 0x80c5074d739ae6 0x190443d89a307ae 0x19540a585150782) (w 0xc0a4d1c37911aa 0x35e6320887b0406 0x340ac832d064a 0x369e19982fe9b07)) (q (w 0x231c34c8d951921 0x190443d8da98caa 0xdc46c183c102a6 0x23444d1837911aa) (w 0x144458e49a38c7e 0xf026c1c8c7002a 0x52c28a8367151a 0x6c40dc88310fea))) (q (q (w 0x25dc2738b1c9b57 0x190443d8dab1b5b 0x19544d1851b030a 0x23541e2863f11a2) (w 0x2dc0d049a386f2 0x36c632a8b1c9b5f 0xbfc17582ed02b1 0x20c419e887b1b67)) (q (w 0xeac1998db10a2a 0xc126d8c7d10eba 0x17f43464db583f6 0x16d446086991b6f) (w 0xd9c0ac4db98caa 0x36d44648dbb864a 0x191c43d8db910c6 0x24fa6d8cdb10c82)))))) (q (q (q (q (q (w 0xf146dec78f0a46 0x36c428d8dac9b7f 0x36fc46a8655078a 0x36ac6d049a39346) (w 0x35cc45289a3034a 0x1cb24d1cd9f1122 0x251a083c1070de6 0x41a379c4870986)) (q (w 0xc346708273066e 0x1d743a783ab075a 0x23042d986470fa2 0x542a384bb07d6) (w 0x10dc1eb88310782 0x130c5cd84991352 0x231c31f88d1090e 0x1c00288c51096))) (q (q (w 0x1645c81150256 0xf0403d84c30279 0x6e441887f50296 0x1e08a81a50362) (w 0x141bc86f311a9 0x22e445288bd000e 0x35cc44888bd1346 0x1e6208406800b)) (q (w 0x132c24f83d7174d 0x14e43494107800a 0xf024d1c603128f 0x11dc6d5c015001e) (w 0x18fc28388d09b5b 0x1600281071b63 0x2dac192835902b1 0xd6c6cf41078782)))) (q (q (q (w 0x41e08380df05fe 0x101a6e0c47314d9 0x370e1e183c50b72 0x19f26e2c5b910c5) (w 0x37262f18dc786c2 0x20c26e5c1c5027d 0xf145e64dcd8296 0x36b623e8dac9b9f)) (q (w 0x14320810710f5 0x310432340059ae6 0x41e03885b91b86 0x218a620c5e31301) (w 0xd6c6da8dd1820e 0x36ba6e9c63f11a2 0xfac65d4daf8a76 0x146e988149bab))) (q (q (w 0x180c2a586929ba7 0x376628a867a9baf 0x376e3e389211acd 0x17bc32a835f0ced) (w 0xc9428886789bbb 0x374e6e98da09bbf 0x36a24dec0df1379 0x19544638c91073e)) (q (w 0x22946d383aa9bc3 0x360c2a58da89bc7 0xdc41bc88d50caa 0x16cc4604d8382a6) (w 0x7ec2f185850ae6 0x1f2432385b11b8a 0x6a46c18de30eb2 0x20546b989bd1062))))) (q (q (q (q (w 0x374c4528891000a 0x26f66d080df1b3e 0x19046bc8dbb10f5 0x141c56c863b1af3) (w 0x26f46cf8d730782 0x2c7431a8d789b07 0x35e61e088310a2a 0xcb419282ff1b41)) (q (w 0x26f46b9815b02b2 0x360c45e81b71af2 0x374c4528d9f137a 0x35cc4488005102a) (w 0x19e46678354800b 0x195434b88c70a2a 0x2f5c2a5800e865b 0x98c13383251732))) (q (q (w 0x195434b88c702b2 0x35fa196c3c1065a 0x121c4ef49bd9252 0x36fc45c84c117af) (w 0xcb446a83790782 0x13241eb8cfe865b 0xcb445e4d798782 0x17b433d432d9af2)) (q (w 0x360e32a8cce9af3 0x14466832d1149 0x3642196c8911ae6 0x298a6c9c0ff1b26) (w 0x36a61e183c500da 0x6fc0bf80330939 0x1abc1e086790c66 0x2334196851506c2)))) (q (q (q (w 0x1abc5aa4dbb800a 0x24e649c81309ba7 0xee2551caa31171 0xcbc6e94de3838a) (w 0xcb46dd8159064a 0xcb600288cd1ae6 0x36ee25b845d0971 0x4fa6e9c2ff10f5)) (q (w 0xa944e34de583be 0x271e46383b9077e 0x26945514de7838a 0x6940b7883101d6) (w 0xf1417f89c710f6 0x12da0b7cde7102a 0x24e425449c78982 0x19dc0a9816e9547))) (q (q (w 0x54e06f86af0cf2 0x3640708547138d 0x4fa0b7c8c7002a 0x14446bc4de7830a) (w 0x2abc46a416f82de 0x22f44188ca50362 0x139c2858517087a 0x1a4228bcd79078a)) (q (w 0xde446a86970a96 0x15d43254d7986e2 0x235434b8ca50c7a 0x37322bac3c5155e) (w 0x3842ba8ca58362 0x22f22bac4e701be 0x19e22bac5750a0e 0x20522bac5750d56))))))))) (q (q (q (q (q (q (q (q (w 0x21f407f8dcd899a 0x359c6e64de98f1a 0x15d46bc83c51bd2 0x22e44638517002a) (w 0x54e0a988a502de 0x3840b7c4c90f95 0x15d628589b28a2f 0x1d741d5833d1ba5)) (q (w 0x271c28d86870fce 0x20c46de83791172 0x145c45e8ca50296 0x36407083c506f2) (w 0x12b206fc8d501be 0x36243c444ad9272 0x1abc1e2864d0f1e 0x24e60b788bc8a2f))) (q (q (w 0x145e32a88d50a2e 0x151c00a85111939 0x329646384b71367 0x38428b88b90982) (w 0x195406f88a501b2 0x20409d40df82a6 0xf1455741538386 0x35e634b8bae8a2f)) (q (w 0x235424c84e70a2d 0x6140c188bd1af2 0x133409f81a5038e 0x12da28bc0d901c2) (w 0x36407084c71bce 0x329228bc5171172 0x329626080d901c2 0xeac1bc8d8311a9)))) (q (q (q (w 0x283443d4d879b0e 0x1c0c6bf80eb1b0e 0x3fc19988c70eba 0x22f46b3878d0352) (w 0x52c1e2883102de 0x5be0708ca51172 0x3fc1e281ab1541 0x271a49cc0eb1272)) (q (w 0x21ec49c88b91366 0x22941b0835b1062 0x37c28b881502de 0x231c19680e101b2) (w 0x144668d731122 0x37e21b849a81b3 0x121c64e84c11895 0x37e06f849882df))) (q (q (w 0x35dc15b83af1149 0x3624038886304b6 0x1262196c13500b2 0x81c19645179896) (w 0x3fc381875d0f12 0x22e41e28d670f1a 0x20c445e81ab02de 0x22e41e280ff0d86)) (q (w 0xccc6d9416f82de 0x2344321887b02de 0xcb6300862882df 0x16403d8a630fe9) (w 0x363a49cc3c3078a 0x56419289b385fe 0x133428b863b01c2 0x386468816f102a))))) (q (q (q (q (w 0x1ec49c81b90fe9 0x5bc0dd814482df 0x1446684cd0782 0x18ec48e8d8e82df) (w 0x5bc27383129273 0x3644688939114a 0x1446684cd0782 0x1446684cd13be)) (q (w 0x5cc4d9416f8782 0xf5c24d849f0c76 0x36407083c111a2 0x22446b98005119a) (w 0x190c6cb887a82e7 0x24e41ac8d8e9273 0x9741518a749273 0x231c0fc891904b2))) (q (q (w 0x16403888631b1e 0x24e445281b7026a 0x1e343c487031b12 0x130445c80ff1ace) (w 0xf040b7881502e6 0x38445e88d1078a 0x35cc00288cd01b2 0x1a8c326416f9122)) (q (w 0x3840a5816e82e7 0x144668d731122 0x16dc6e740d981b2 0x5be65b83aa81c3) (w 0xeb2351c8c712d5 0x231c6d649398582 0xcbc194869092d7 0x1adc267864e865f)))) (q (q (q (w 0x26ce00288cd01b2 0x218c6e780710d8d 0x194c59b85cf1182 0x1adc1e183c50992) (w 0x233406c89b3102a 0x2c0a363c891000a 0x141424f49b38b62 0x3644d986c694c7)) (q (w 0x2302002c005119a 0x14c25b40d98b7e 0x373c06c46c7896a 0x366203876d1392) (w 0x26ce09283ed0975 0x33d2550c50b0026 0x13043634b37898a 0x172455e4c4b890e))) (q (q (w 0x33d609284bc994b 0x16126b9c6b70c95 0x14425c4d778bc6 0x363e2f985ac9b0f) (w 0x1f9435c89831149 0xf14291878f1442 0x365c34f88d49b2f 0x329458a88b91b2f)) (q (w 0x132445e4dad9122 0x19326d6cb331b5a 0x36f635b8db38b9a 0x1e243d680e110c6) (w 0x22f426788151b22 0x374e35b864e9b9b 0x373646088bd1b9a 0x35a26f3c06d0269)))))) (q (q (q (q (q (w 0x22e26b4c1a50396 0x36b44488ca51b9a 0x37a610789f69b9b 0x1a8a6f5c3791b7d) (w 0x324067832f04fe 0x23543fa80a90386 0x11cc02c851b102a 0x243c6c8878f08d6)) (q (w 0x1dcc5108403080e 0xf142db80e10f5e 0x363440a432f8786 0xb8c31646a39b22) (w 0x11ac23985f30fea 0xf0c1e284030b2e 0x167c103825a9bdb 0xb8c03b862d0be6))) (q (q (w 0xf1423584730fea 0x1a8c3c487ad1b12 0x34d44dc88d48b3f 0xb843fa88a50372) (w 0xedc45249b985c6 0x9b4192832913ce 0x2354103821f03ee 0x231c69a825b04ba)) (q (w 0x167c20280591372 0x1d3c3b88d890f3a 0x1a8c3c687891242 0xf0c1e2832f10c6) (w 0x224465288b9000a 0xcbe6e68dad1182 0xcba2cfc5231305 0x329445c8dcd1b2e)))) (q (q (q (w 0x1a646cf432f9122 0x26e631f8c1c8d47 0x233435188d51bd6 0x23526c4c891065e) (w 0xc341bc86a38d46 0xcbc46688910e9e 0x95c11388c09b5b 0x90443181fb0b66)) (q (w 0x4d41d68059056e 0x1d3449287010eaa 0x9062d881b7061a 0x9041bc869911a9) (w 0x191c31f887b11a2 0x146d687d10c82 0xcbc46688151122 0x90619788cd1372))) (q (q (w 0x231c4aa8b5b04d9 0x36b61f684bc96b7 0x30a41e98dcd8026 0x231c4188515029e) (w 0x5626f7c48701ea 0x37326f8c65909c6 0x178c2c884dd0a22 0x37c424380f5118e)) (q (w 0x1afc0db8def02b6 0x26e41d1854f0cfe 0x362445c88150482 0x44448832f119a) (w 0xcbc46686a3000a 0x16461e98c288483 0x4c35f86a38a22 0x90426f85470a92))))) (q (q (q (q (w 0x1446389b90746 0x22e42a7832f119a 0xfb45f542419b12 0x126406f84dd0026) (w 0x46446384870986 0x130c4d449b99172 0x25541da4beb890e 0x36244dc82409b9b)) (q (w 0xc9458f4241800a 0x37c42f184990cee 0x130c31f88d117d6 0x23340028011090e) (w 0x4a4dcc241065e 0x152c0ac8b1f9bbe 0x362632a801109be 0x362433b83251bc1))) (q (q (w 0x235432a89bb0bc6 0x2d626efc8c71bd6 0x377c4528b59838a 0x18fc32088d110f6) (w 0x139c0d285589bbf 0x26e46ef88b89bc3 0x224419788cd000a 0x1f1c32349b98482)) (q (w 0x37be1ad8db49bbf 0x270a6f9c63f11a2 0x270e2398cf31402 0x231c4e18b390fe9) (w 0x1fd24e1c8151b42 0x2d40d081c91b52 0x14440ac80130652 0x6ac4cd84e709ba)))) (q (q (q (w 0x4446388311be2 0x17bc5ad4a01824a 0x14540df814d0cfa 0x146c1ad81251402) (w 0x2806320887b1b3e 0x191c6dc8df310c5 0x23543e388d110f6 0x148c490863f0c82)) (q (w 0x146c50088b91b22 0x23324e1c8151386 0x2d6e1978a019b3e 0x26d4320836710f5) (w 0x231c25e83ed0026 0x440928df10c66 0x26d26dcc8cd09c6 0x1f9c3ae83ab0666))) (q (q (w 0x146c2a389830026 0x37c446a83791b72 0x44463865509c6 0x23344e188a5036e) (w 0x10e400944e3902a 0x145433a85471852 0x2c7a6dcc4df118e 0x137c6dc81590a8e)) (q (w 0x2b258fc011118e 0x218c03b82e308f6 0x2d40d081e3020e 0x4c09282630652) (w 0x19dc26e843d02b2 0x153c00888c70cf2 0x137449a40ad902a 0x44056832502b2))))))) (q (q (q (q (q (q (w 0x270c5ad84e3163e 0x233444882411372 0x24d2056c005065e 0x1427180ad0a2a) (w 0x224419782411372 0x36245d740ad96b6 0x21ec18689bb06e2 0x1e3432088d50e9e)) (q (w 0x22e407f8d911bd6 0x270c4528b5b015a 0x231c12089b9102a 0x224419788cd000a) (w 0xc946cd8158815b 0x9062838df10cf2 0x99c009853b1431 0x4f40ac83d3008a))) (q (q (w 0x231c24c84e119fe 0x71c26585070022 0x1408880ad117a 0x23541bc8d93102a) (w 0x441d182410d36 0x2b445e8891000a 0x1ad44cd8da0808b 0x23342838045114a)) (q (w 0x37c405688bd065e 0x3462022c0050022 0x11400281d30996 0x364a120c0ad117a) (w 0x138e35a869b1b0a 0xde443d89bb11a9 0x266e2718d930c82 0x266c452850f1b91)))) (q (q (q (w 0x114120881509c6 0x22f4448832f119a 0x2d40d04045815a 0x56400981250652) (w 0x137455085630a16 0x4a120c0110a6e 0x12ec33d83ed0bda 0x5640928325097e)) (q (w 0x90400885371be2 0x12fc3634241918e 0x904270850b8a6e 0x11425f88b88483) (w 0x26a2270c0ad117a 0x90427088b9090e 0x2b445e80451172 0x89c5b14005800a))) (q (q (w 0x1162d988c107e2 0xcbc46680051b3d 0x7641ac8178800b 0x235429e856c815b) (w 0x23441bc84e31ad2 0x3fc31f8db1061a 0x359c3c687030e9e 0x1e243b88d6b078a)) (q (w 0xf1425f88b91ace 0x178c27386748483 0x9061208890865f 0x2642270c2e10c5d) (w 0x234443d86b506b6 0x229431f86411b62 0x132c40a42418482 0x178c6cf42418482))))) (q (q (q (q (w 0x41c43181fb0b0a 0x367a271c1c7102a 0x25aa2b1c5710d62 0x178c33a86570026) (w 0x11dc31f88d10d62 0x138c463856308fa 0x33ec6cf44e38482 0x18c431b84970af2)) (q (w 0x158a271c24109c6 0x11ac40a87f503ba 0x370c672807100de 0x218c07087af0ee6) (w 0x16c42de85cb1182 0x386120889109c6 0x43c176848f01c5 0x906245849883bb))) (q (q (w 0x382271c6591955 0x4c6d540e19b62 0x95415483bc8ac7 0x1ebe2f18c8e8af3) (w 0x161a2b1c8c70ac5 0xde41d447f58ae6 0x115c22c869292d7 0x3860708da09337)) (q (w 0x10d424b86330ce9 0x81c37844318862 0xde418644358b52 0x38432788cc9373) (w 0x26ee07088cd0d6e 0x19424e1c48d0d8d 0x13244dd4aa18b8e 0x22e2070c0e1119a)))) (q (q (q (w 0x27242cd49bb957a 0x2d6e3a78c9e963f 0x1a22647c3790d09 0x365c326496992d2) (w 0x38445e84c71172 0x327e2e488911a22 0x22f46cb8d8b1b21 0x327c40a889101c2)) (q (w 0x120404a80d099cb 0x35ae1b389909ad3 0x3624ddcce51375 0xf1403889bb0b62) (w 0x327c40a88910786 0x218c2e789ba81b3 0x172c6e840d981b2 0x18bc22c86269377))) (q (q (w 0x32ac2b189bb193f 0x26443d786570a22 0x233446385e316aa 0xd6c6d04ce581b2) (w 0x23344688c1d19ca 0x233431f88a501b2 0xf5c2c54ce581b2 0x36431f88cc9b0b)) (q (w 0x360e34c8d829b13 0x178c32385b11b09 0xde41d587590f92 0x23445068d8311aa) (w 0x231c17f83331b12 0x41c43181f9036e 0x38445e889119ca 0x191a6c4c0d9119a)))))) (q (q (q (q (q (w 0x1d6412a87c90b62 0xccc50683ab0596 0x16c455c4d8b918e 0x364e06c88cd0c8e) (w 0x212e462884b17ed 0x3764418833717de 0x362c1d583ad04e6 0x22441bc89e7040e)) (q (w 0x33940db80d9119a 0x18d443180e1117a 0x2fde34c8c4e918b 0x36a428d88c511aa) (w 0x178c6b884e70ab2 0x339408381b7118e 0x233444880e1117a 0x25ec6cf863501b2))) (q (q (w 0x364c3e887cf0eba 0x25244928d890c72 0x2334083886303f2 0x178c6c248c581b2) (w 0x16c46e288d103f2 0x23143e386470c7e 0x2ef2462c0d9119a 0x1446283c105da)) (q (w 0x41c46648c5890e 0x19c41814bbd81b2 0x1146b888c11bda 0x161431886390ae6) (w 0x26ec5de886303f6 0x1dcc31f88d10bc6 0x22443e887cf0eba 0x33940db80d9119a)))) (q (q (q (w 0x272446280e1117a 0x191c0228dd0977b 0x3644668bbd008b 0x1f1c0224bbd918a) (w 0x36446688c5177a 0x218c16589d4808b 0x2d5402c823f141a 0x81c4dd81350c8e)) (q (w 0x1c0c3e386990caa 0x248446a86c311a2 0x3fc6c0863f0f1a 0xf1402288b91b22) (w 0x3644668891118e 0x38445e8ce5036e 0x11606c88cd1b42 0x8fe0228b9b1029))) (q (q (w 0x12e2462c6070c4d 0x21ec0ee84190232 0x36446680050c82 0x373a4ddc045102a) (w 0x218c46087c71392 0x16c42e585bd0c8e 0x275606c88cd1122 0x21ec0d8833d1885)) (q (w 0x77415b8c1d0b66 0xf0431486251182 0xfb422f845507d6 0x8fc1eb89d51376) (w 0x38445e80050bc6 0x20c433180d9119a 0x11440a84c30a2a 0x144427f8563090e))))) (q (q (q (q (w 0x1a64301862483bb 0x1e3c20188d508d6 0x1f1c3e789210ee6 0x22f41e183c50c8e) (w 0x178c06c88cd01c2 0x16140fd8da0847f 0x16cc43188c10ae6 0x23342f1823f0b72)) (q (w 0xeaa11fc9d501b2 0x8fc45c49bb8362 0x144427f856303ba 0x77606c88cd1b3e) (w 0x18aa11fc3f70969 0x8c42d445639336 0x280606c8a0093ab 0x2c725dec0d91b31))) (q (q (w 0x38445e88910362 0x229432a80d9119a 0x2ef443d8a0112c6 0x6ec0bc40d983ba) (w 0x11440a800506ce 0x7745de887b1402 0x1406c8830800b 0x71460e83b8800b)) (q (w 0x36fc452837106b6 0x21ec00288d51bd6 0x11440a8891177a 0x38445e8a010cc6) (w 0x366261899e800b 0x22e40ee8045102a 0x123425b4005800a 0x38631b8582808b)))) (q (q (q (w 0x142918b9111a9 0x20c6112825883bb 0x126c24f867301c1 0x234443d82e905fe) (w 0x386002863f0c82 0x38607086511199 0x382448c1171a0d 0x334c17f40e18b92)) (q (w 0x1904468887b05d2 0x267e00288c70c7e 0x21ea500c0e1119a 0xf0400286411a3e) (w 0x145008117021a 0x310a070c0e1119a 0x44c002410d8372 0x231c1ca84229403))) (q (q (w 0x132c45e4b1d800a 0x7760ee8da0977b 0x15cc31f897511a1 0xa1c2c34c4f8b7a) (w 0x23342df8d39163a 0x2c762b98a01189e 0x3846df84c31171 0xdc45de8b1d11aa)) (q (w 0x280407088c70846 0x160c2c38287000a 0x2642500c5bd0ae6 0x1a6433a4b1d8d62) (w 0x12925dec6550bc6 0x16cc1e28b4703ba 0x132c26188bd1172 0x77650088c101c2)))))))) (q (q (q (q (q (q (q (w 0x3840ee84cd1199 0x77634b864e81c3 0xc62500c507092d 0xf5c4264c4f844a) (w 0x334e2e483f4909b 0x14426899f119a 0x170c54340e181c2 0x267e2638d10909b)) (q (w 0x1a323a2c9210e89 0xe7418e4ce58a6a 0x35c617483189a0f 0x41e07081071029) (w 0x169a6c2c1fb0f0d 0xe5c5a64d898b7a 0x9b45208a75169b 0x330a6c5c2dd05a2))) (q (q (w 0x330e25d84b707e2 0x36460fd82eb05f9 0x189a4c6c2c71319 0x19f41aa86010596) (w 0x365e2fe85ac9b27 0x36661be837f1325 0x812325c4c90c95 0x160c1418d9b806a)) (q (w 0x19d431885851b3f 0x368635585e31322 0x85a6d4c367105d 0x85e2cb859b0536) (w 0x31e26d5c57312f1 0x1f1263cc26d06aa 0x20840078013002a 0x36e624586d49b63)))) (q (q (q (w 0x2ac26dfc32902b1 0x3fc1864dc3872a 0x9b26e7c9251b8b 0x19d41458dd18642) (w 0x12346754deb8cf2 0x269e08889a699d7 0x95a6f6cdbf0335 0x37c603e81f505aa)) (q (w 0x36aa2f8c5f10b11 0x148c2534dab8b82 0x37d632188449be7 0x5126fbc1c7027d) (w 0x190c42c4df9838e 0x37f66c288429bf7 0x37fe0ff839304d9 0x166a700c11d0ef1))) (q (q (w 0x16fc42983df12e2 0x193457d85b1109e 0x214a4b8c1e70d6e 0xc9c50e4e038b7e) (w 0x8ac3bc826d01ba 0x1ea418a82030ae6 0xeac2db837110a6 0x1c04391875b048e)) (q (w 0x79c03881350dfe 0x6dc54181e510aa 0xbfc199897110a2 0x37f407a878705d2) (w 0x1441018e008ef3 0xba442a8af70f0e 0x33a23bcc7791092 0x29d45394971870e))))) (q (q (q (q (w 0x2dc46a0885512be 0x28763bc891705d2 0x287417e88551bfd 0x1de448b8b7105d2) (w 0x79c1ef859a85fb 0x272450ece030ef3 0x37f6266849a95ef 0xbf617e8cd31015)) (q (w 0x304a6ffc63f10ad 0x286a0f2c1e503ce 0x4c2609c8550226 0x1ac44e54e01981a) (w 0x380e61f81e49397 0x3614702c5b91085 0x1a0a703c2fd10ae 0x380c4054e098a46))) (q (q (w 0x210c17e88571826 0x279a17ece071b0a 0x141c06c47478e8e 0x7ec2f18d329827) (w 0x380e2d885b310a6 0x381e3a587ad0b31 0x377a705c63b0601 0x383e4f38e0d924a)) (q (w 0x38163238e031c09 0x129a708c9250f8e 0x7fc54c46db8db6 0x38560e283be9c27) (w 0x2ac270bc35b16a9 0x16d43bc4e198bfa 0x1de270dc7c71392 0x210c70187c71392)))) (q (q (q (w 0x216c5e7884f1c36 0x38145c1885706e2 0x35925e7cb8310ae 0x2f3c6b6ce051ada) (w 0xbf44238b8310ae 0x35b61b88d6c979f 0x216c5e788531c32 0xbf44238b8310ae)) (q (w 0x380e0f389e6979f 0x215470b84e3076d 0xbf44238d6d06b6 0x380a271cb8310ae) (w 0x2f3c27188491c22 0x2e0c42b82fd108e 0x1aac702885689c7 0x79c4f389250f8e))) (q (q (w 0x216c17e884709c6 0x2f3e35984e290ab 0x2f3c424869910a9 0x131c59944e389c6) (w 0x215628d8692898f 0x1d261bc87490d09 0x19325e7c5cd0ca1 0x18cc25e4d6d8d3e)) (q (w 0x1adc57d4e038d2a 0x381635c864e95f7 0xef2708c6bb0c95 0x1c415b880b03be) (w 0x35946018bbb06e2 0x210c3d8874f0e4e 0x38442d885cf0ef2 0x211c35d8b0510a6)))))) (q (q (q (q (q (w 0x1de6652884f05fa 0x133c67b89e710b5 0x212417e884703ce 0x2aac40544cf8ef2) (w 0xbf442381e7099e 0x2872267cca5109e 0x1d2c3d68b030b62 0x133e652884f099e)) (q (w 0x2aaa3a5caf70e3d 0x1ae432641e783ce 0x37cc6b6885a8ef3 0x3fc0f3874d1442) (w 0x21442e48cd31016 0x211c652884f099e 0x2f2c12341e785fa 0x21640f38dfe85fb))) (q (q (w 0x11cc2ae41e789c6 0x138e07a84bc899f 0x3642423c1c51b99 0x69c09b48498696) (w 0x257c1c28b2290a3 0x37d2429cd151726 0x117c563485b83ce 0x28ba555c5a9143b)) (q (w 0x1a645aa4af78bfa 0x2f2e356864a9777 0x1272601c4951a71 0x2a1c42c4d158c66) (w 0x36046f9485990b6 0x21626b2c0ff10b7 0x1d2c0f24dcd8b9a 0x21642d88dcd1086)))) (q (q (q (w 0x2bf20f2ccd31016 0x14544c8474b8592 0x210e22b85709017 0x28da42cc42909f1) (w 0x11ac2ad4a378a46 0x215a6fac51b1b9b 0x21140f288578c82 0x3d425341e583ce)) (q (w 0x2c526ffc5230636 0x170c57b4e118d3e 0x21143558dfa95ef 0x79442789a503ce) (w 0x18bc22c861083cb 0x11f4317484f8c4e 0x120c2b74dfb8bd2 0x121c25f87ca9c2f))) (q (q (w 0x26d61b089b49c37 0x18f270ec0590815 0x2b94179814f0cc2 0x387e2f98a5a85e7) (w 0x79c42281e510ad 0x386070881483cb 0x37720f3c487138d 0x1a6470c48158d3a)) (q (w 0x215e35989b4908b 0x10c24dac2e517c9 0x13fc49b44318866 0x230e32a88c2938f) (w 0x214a4d0c69d1341 0xb1c2bc48538d4e 0x2f962088c8c8af3 0x3142646c5c51b25))))) (q (q (q (q (w 0x2c0454c51837a 0x17246d040898112 0x2c3c5d084b88117 0x7940748bda961f) (w 0x2f6e2878d6a9743 0x19f460f86331a55 0x307e1b385150cf2 0x345a64ac0151929)) (q (w 0x1c45054d178b72 0x84402e82469417 0x35ae34d8a069a57 0x364e2f582dd0c5d) (w 0x2a1a6d0c20f061d 0x10e433e45cf8b9e 0x377623584088873 0xf7c70cc0f90951))) (q (q (w 0x388e49d81309c43 0x794161884b0e75 0x212e14a85988e77 0x1f1a712c3df0b2d) (w 0x3fc0994e2793fe 0x17ac1b2867c9c53 0x38b607c84a69c57 0x38be03c822304b1)) (q (w 0x38c608c810f0f35 0xc3a719c3df0951 0x9c40f84e358202 0x132c0ef81449c6f) (w 0x2d842e58ab89c73 0x146424e4e3b83f2 0x38f6209841f078e 0x2c4c71fc63f11fd)))) (q (q (q (w 0x94c163898d1c83 0xc0431d8e3d00a2 0x38ec09c88c903f6 0xd641a5835b099a) (w 0x87c720895e9c87 0x1e409d83b104a6 0x7ec180863b1c7a 0xd6c2668e3b1192)) (q (w 0x1a521d8ce4306b2 0xec46da4e418c16 0x9b410f82528763 0x38f42108079131a) (w 0xc0431d82ed0a2e 0xd6c1a5835903f6 0xec471d8db506ae 0x108631f88e28763))) (q (q (w 0x2c262d785d91611 0x281a421c8430ad5 0x14342b64e3b8d2e 0x12fc500450d88fa) (w 0xafe0d982be9c7b 0x5e415782891ba1 0xabe0ce898f02ee 0x263e023804b0975)) (q (w 0x3a6e8c5270d05 0x2ffa721c47f08f2 0x18dc24e4e458d36 0x156c21485589c8f) (w 0x295e0f28a569c93 0x1b12360c1e50d81 0x79436946c583ca 0x1b2e0f286ca8da7))))))) (q (q (q (q (q (q (w 0x1cc2367c1e50d9d 0x794399473183ca 0x1cb60f2872c8e67 0x1ca2366c1e50d99) (w 0x79437a472983ca 0x31ce0f28c728deb 0x316a4c9c1e51325 0x7945fc4c5b83ca)) (q (w 0x97e0f2825e97f3 0x2260dc1e51835 0x794619400983ca 0x2ece0f28bb29867) (w 0x3532671c1e519c5 0x7946cc4d4d83ca 0xadc235862e83cb 0x392e23689929b33))) (q (q (w 0x393641184c311c1 0x393e26084cd1031 0x88c12d4e4d9c9a 0x39242074e5180f2) (w 0x1b3c38d82189ca7 0x1cd639a87929cab 0x1b2c3dd485990b2 0x1e3c22883e10bf6)) (q (w 0x17042d447bb921e 0x296a72bc573044a 0x11cc4024a5b856e 0x396e63687e69cb3) (w 0x3976143827b0c51 0x1f4a72fc5230d11 0x23ac00a800f0026 0x398e369840e9cc3)))) (q (q (q (w 0xeac1d7837318b5 0x32a60d88ca89ccb 0x2ebc26c84631b61 0x258c21e869d1a1a) (w 0xe1221ec35b17e6 0x10f6410843d102a 0x12da5f9c5cb0c4d 0x5fa733c48f0242)) (q (w 0x10e20c2c17d030a 0x18d433a4437886e 0xa34145817e8873 0x39ae53485ac9cd3) (w 0x13da736c11b1569 0x12ea27bc72b0f22 0x12923c8ccc307ee 0x39c62948e6f87b6))) (q (q (w 0xdaa082c6c50209 0x16aa739c26104ce 0x29c273ac22707e2 0x17ea73bc5210a3a) (w 0x8745144e79852a 0x39ee18d83171453 0x232e18d8a291195 0x23fa051c28d0145)) (q (w 0x177433b428d8c82 0x12c5634a298bae 0x39fe2de85a89cfb 0x169a740c63f1205) (w 0x1764741c5a900aa 0xfc467a4e858bb6 0x3a1e53087d099eb 0x221a744ce3f1205))))) (q (q (q (q (w 0xb945274e8b8c82 0x175c20e84170bb2 0x293e2e488fe882f 0x172432984c9082d) (w 0xd6c33b44178d72 0x18fc3208903110e 0x23fc746c5d70bba 0x1acc7404e8f882e)) (q (w 0x105c47f8e8f1d23 0x25162838944882f 0x922747c2350629 0x350c18b4e93841e) (w 0xba47474d43862a 0x1a745144e8f8f52 0x3a5613489031626 0x176c2ee84870c79))) (q (q (w 0x3ac17c4e9785d2 0x3a6e07f86d69d33 0x2a9274ec5bd11e9 0x2a962d7831d07b2) (w 0x240c74fcdd91075 0x3a8e1ec85a69d43 0x3a962eb85dd0ce9 0x3a9e2c28d9b0b05)) (q (w 0x3aa62ed85d704ca 0x1892755c101094d 0x3ab647586b70906 0x176c2eb85d91a5e) (w 0x14c0278a189d5f 0x18943588e809d63 0x175c2ec8eb38906 0x9941738eaf11fe)))) (q (q (q (w 0x208275ac41704d2 0x3ade12480710986 0x16e432387d10e4e 0x3ae420e8ac69d73) (w 0x3abc47f886f056e 0x81c20b826505ce 0x176c2d482691d0a 0x17642d34eb98bb2)) (q (w 0x3fc65e4ebb8bb6 0x36042554cbd836e 0x81c2d44d818a46 0x23ac2ed85d913ee) (w 0x3aec1ec88b11d6a 0x27de20b889d120e 0x27dc46f83f113a9 0x3aec2ed82690bb2))) (q (q (w 0x208408d8ade93ab 0x1c9c124805900e2 0xadc2dc86470fa2 0xb9c75788ff10de) (w 0x3ae420b826904ca 0x27542d482071d76 0x1d524eac5d90bb6 0x2b7e1d689f797d2)) (q (w 0x107474289d5158d 0x128456349d59d76 0x4f275ece85083a 0xd144814ebf839e) (w 0xeb41d78371108a 0x46c75f883b0362 0x92402c80711042 0x191c3e8875d0e4e)))))) (q (q (q (q (q (w 0x8c475e88df0b72 0x27542d48e85040e 0x3ad44758ebb1d72 0x176c2ec8eaf11fe) (w 0xb9c43788b1056e 0x16f4134841704ca 0x285a757c5c113ab 0x221c50bc5db0bae)) (q (w 0x3ae64ea8eb58c82 0x17647578d2f11fe 0x3ae2757c5db11d6 0x2b1a75cc9d50b82) (w 0x3a142d38b33098a 0x176475c88ff0b8e 0x3abc4ea85db083a 0x38f62438e3c93ab))) (q (q (w 0x20024e6c9cd096d 0xf7c6aa4e8585c6 0xcf419f8ea09aab 0x3a862eb85dd0666) (w 0x241a757c3771325 0x17741b8837919b6 0x45409d4eb98bb2 0x17642ee8ce49d77)) (q (w 0x3ad46b688fe99cb 0x3ad426488fe9d7b 0xcd419d87329d7f 0x12ac75089849d83) (w 0xc6c17480f5110e 0x105c45882b7062a 0x3a866898754930b 0x22744c28371075a)))) (q (q (q (w 0x148c1ef81b7197a 0x130426688df1042 0x22c415b8ebf11d6 0x23fc4ea88f5082e) (w 0x194475e89071d6a 0x326a75eceb511fe 0x1c46334ebf8d96 0x2af446f4c67836e)) (q (w 0x26141b88ade9d87 0x32f429183df113a 0x275447a82b71d86 0x19442668821036e) (w 0x176475684171162 0x99475e82e70bae 0x279a4c2c269082e 0x1f443a78cbd841e))) (q (q (w 0xce41a189929d5b 0x176475988ea9d8b 0x9a413282e70bae 0x105c4c288ff1d7a) (w 0x3aa61748ea89d67 0x9437a4ec7863a 0x4d409b821101aa 0x1c474982490496)) (q (w 0xc62764c5b5036e 0x3b2441081151d52 0xadc38187270942 0x3acc32387d1118e) (w 0x23fc75e886f0b6a 0x23d420b88b1130a 0x32f444e4ecb93aa 0x191c3e8874f1d96))))) (q (q (q (q (w 0x275447a886f0b6a 0x22c44c288ff1d7a 0x148c4874cbd882e 0x248465e88df1d97) (w 0x16d475986470f8e 0x275447a898511fe 0xc724c2cebd10de 0x4d4754837101ea)) (q (w 0xadc0db8071075a 0x191c3e887030eba 0x275447a886f0b6a 0x32f620b88b11d7a) (w 0x20841ce81131d8d 0x26144838ebd197a 0x120c3528624997b 0x1612754c5d70bb2))) (q (q (w 0x2272759c5db0bae 0x7a47594a35946a 0x1f441078727048a 0xadc65e8647113a) (w 0x275447a886f0b6a 0x26144838ea911d6 0x9a41328ebd05ce 0x40c2544cbd882e)) (q (w 0x1a7c5744eb387ce 0x20840db89ac9d8f 0xdc428d846b1d8e 0x1a7c347868d0c4a) (w 0x3aa44758cbd11fe 0x3af41738985120e 0x9a42ec85dd04ca 0x105c45882b70bae)))) (q (q (q (w 0x28d2173c5c904cb 0x23d41ce889d041e 0x191c3e8874f13aa 0x17642ee868e930b) (w 0x28d60db83ac935b 0xb9c47f89851359 0x3a124c2c2650b62 0xdc41d68cbd8372)) (q (w 0x191c3e8875d135a 0x16c420b88b1056e 0x26b6132898510de 0x21bc4d685cd11fd) (w 0x9943118265130a 0x1a8434d8e88930b 0x2c5a350c98511d6 0x2d1c25249ad873a))) (q (q (w 0x17642ee868d0a36 0x23d467288df07be 0x1a8413285b113aa 0x994527898511d6) (w 0x1d740d283ac8d43 0x191c1fb87d11d62 0x275415b841d04d2 0xde418382650b62)) (q (w 0xb9c47f86a1120e 0x107663784171162 0x241c1bc82b715bd 0x32f420b88b10d42) (w 0x22c428d853711d6 0x383a20ec41d082e 0x1a8448382650b62 0x105c45882e711fe)))))))))) (q (q (q (q (w 0x23d420e886f041e 0x3834188441d93aa 0x6cc7424985841e 0x191c3e8875d075a) (w 0x454410898510de 0x16c415b841d01ea 0xde44ea88f504ca 0xb9c47f86a1120e)) (q (w 0x3a1a20ec4171162 0x1c41254985841e 0x190474b8886949f 0x23fc20e889d162f) (w 0x369c1d4441d85ce 0x271420b88b1056e 0xb9c47f82650b62 0x1f1a5a3c31b06e2))) (q (q (w 0x2d1c07a86471aaa 0x9942d889d511ea 0x107446f82e711fe 0x107617388ff1d16) (w 0x191a5a3c5cb04c9 0x2d1c4378cbd9d5a 0x9942d8841d113a 0xb9c47f89d511ea)) (q (w 0x1a8448384171162 0x22741748e8a883b 0x16c443786471d5a 0x23fc4ea88f504ca) (w 0x241c20b88b105ce 0x9942e5841d0d42 0x8cc02a8d5e84cb 0x1546c342e7846a)))) (q (q (q (w 0x93e1278aca882f 0x81c3238b1f0f8d 0x10761ef85b304ca 0x9942ed85d7049d) (w 0x275420e88f4849f 0x21bc75b82e6883b 0x1c9c20e88df049e 0x9a42d986470fa2)) (q (w 0x81c4ea88f5056e 0x1541fb42e784ca 0x1a8617b83ae883b 0x148c1248d130e3d) (w 0xadc76185b700e2 0x241c35b88eb040e 0xfd441088f50d3e 0x23fc4ea82650c46))) (q (w 0x93e127886f05ce 0x93c173864d11fd 0x93e17388ff0b92 0x3fc1bc88930d11) (w 0x190c48142658a46 0x1c6a173c887150e 0x10bc2170d9e 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1491011),(3,1697914238821498888),(4,19949194611137382822494212),(7,1053962173398220933),(9,1053962173398220935),(10,1053962173398220947),(11,702641815212294172),(21,515044718053547161499015979150),(34,999919528296767638),(68,92369178460297),(69,1139547609687818408),(81,1067465272343003277),(86,8302025731202339807386),(108,14765711513),(111,14497235149),(112,548888),(130,19949268380100378662846468),(131,8120721449),(134,36573843402994766131363857),(169,92919001432209),(183,2398355985748178763798),(185,140204444549313),(194,1004423675800428684),(238,140204713124056),(242,2576128490155799620174094440783916),(243,136904097587350),(248,1315079681447600132),(256,1121523314164293729),(267,59485062437010571816014483202435497988),(268,10847144907794660253702),(269,10847144912193109417990),(287,69521425955105635693084806),(288,14765719699),(295,1925297),(303,307041168527758110209454997532),(306,38387453493357689371549721),(320,77380587561800835915980974),(326,16644923445),(332,170427993677839),(336,128452426897000134244352014),(343,579423041885834635266567118998),(351,11806208974138261053457),(371,136904970141876),(377,628949710622483078592865738907),(382,13909313428480787251208),(393,14765719685),(406,8707908164912011411631),(407,140754468946013),(420,8191210140627239051399),(422,1053948428361777309),(426,1139539361270186141),(438,9298023808193998979227),(450,1148546560793501868),(455,28412966809682178847457288),(458,1148546560659218604),(461,9298023808193663434908),(467,10957658747848140128288),(472,1008912431551160473),(480,80273342496835),(483,108311694327940),(484,109411205955716),(485,116008275722372),(486,124804368744580),(488,178125984538628),(500,12027736550504854511622),(505,126458200178887),(506,16712007833),(507,126457663250566),(508,126458200121478),(519,15053020595190753755202),(521,112709740839044),(523,972895731106242695),(524,113809252466820),(526,126457663250599),(527,120406322233476),(528,138552827387990),(529,8634116662475879710870),(536,1153060607324987597),(538,4827787959671130560406041387261984),(539,1153060606586691772),(540,1153060608667254963),(541,887303695062114436),(542,9408978994412616089624),(549,1612345848116158543),(551,106397573658627413702639648),(568,12986944727638081798161),(598,28412966809682178847457300),(611,136904701567129),(615,1585320401322639377),(619,140203706269883),(624,9445795942808658911401),(625,999917328870719511),(635,262472305979671133941301526556),(645,123709488251015),(646,9445746397714998100125),(651,9298167939327409668252),(661,311992929939422362203222278210),(689,77380661366800326631866544),(698,1153060607928934588),(700,77379812613877415105822880),(712,14765711565),(719,14093884482798926438455),(720,1445708812874547232),(721,8191349768708831756430),(743,16980582569),(752,200118431744044),(760,1017926228882333860),(765,1648378493358686254),(776,1144045712428351662),(805,140754200363233),(816,1144052860663316666),(820,9482765988851745439922),(837,1157563659545428159),(848,96716463884617087231197205),(849,16980304077),(864,1751936540138848260),(865,391851654179504150),(866,1769950938648330244),(867,999917878962176135),(868,1157562005512503348),(869,1787965337157812228),(870,1751958533056086060),(871,1823994134176776196),(872,3318039),(873,1842008532686258180),(874,945855437886111891),(875,227052842434582),(876,1544791853705510950),(877,423386197419933718),(878,3547445),(879,38386973864500975047852064),(882,3318031),(884,3547409),(886,3252501),(887,12987079838376621506589),(888,4685765761687045324832),(889,17114521753),(890,25994340335139282386731012),(891,1153060608666992819),(894,3449113),(896,3514649),(897,3547417),(898,3318043),(899,3350811),(901,3416349),(903,3547421),(906,3350821),(908,3252519),(910,3350823),(912,3449129),(913,3481897),(915,3547433),(916,1769972931565568044),(917,14352044320389790793794),(918,1783483730447679532),(919,14499618272979467206722),(920,1819512527466643500),(921,1842030525603495980),(922,12876304794493026664514),(925,1176501089039917271056484411686916),(928,2531609),(929,3449141),(930,227059285286982),(931,1337638912679927846),(932,1400689310483095607),(933,7674633757517434462344),(935,3547447),(936,140204712845505),(937,129202415255684),(942,3547457),(943,3252549),(945,3252551),(946,3285317),(947,3318085),(949,3318109),(951,3449161),(952,3481929),(953,3514697),(955,14942340130748496445506),(956,16712007873),(957,7674552683927042113669),(958,80273342496875),(959,756685010740740136),(960,864771401797632064),(961,12433582936723997425730),(962,1540340482491293783),(963,12282405028),(965,188574767890526),(967,1540300898059345990),(968,67103352950438941372235908),(970,1134987379439861884),(972,29319845686888028388589600),(973,1143994578694602878),(977,11806208974137992675345),(978,963850593599782998),(980,104465887043719),(981,3449191),(982,3481959),(983,140754468438203),(989,56827072960676825969641404224938065924),(990,819735405523927094),(993,1035908187637710950),(994,684627416702812184),(996,3449209),(997,139103322177746),(1001,1008886589873487968),(1002,810728206269186100),(1004,3416445),(1005,7674638254518985392264),(1007,3137857),(1008,7674606730971398152334),(1018,127558852575396),(1019,657604719426961424),(1029,140754468438173),(1034,140204712665261),(1035,8006774240481167679622),(1048,8560329682331811217544),(1049,1117012568181407864),(1057,9445746396616225054880),(1058,140204712976574),(1059,8633945524590058242201),(1060,106115422920873),(1061,13208337187765423038502),(1062,16980582631),(1063,77380624464302782478155950),(1064,10330307299411780313096),(1065,1148546560793419936),(1066,1153061708312854623),(1067,139101979811997),(1068,2515281262251981717995589676318748),(1069,4685909891719199383574),(1074,9150409303414520447096),(1086,238048428613654),(1096,972878136772599943),(1097,210560637919254),(1107,633901772789709572763544789148),(1117,1135012671361720476),(1119,1153052362061652173),(1121,1148555906575147164),(1122,9445795942808591663279),(1124,12148088979),(1125,77077654932443652016119958),(1127,1116972980930379896),(1129,1697892797807820832),(1131,1035926876180766772),(1159,188023401332823),(1160,626473226892776309469433274421),(1161,2892057),(1162,29319919527889374464344072),(1163,104465887043734),(1164,103366241099909),(1165,108313439240333),(1166,106115020243101),(1167,9408812373322977894598),(1168,3383639),(1169,2810185),(1170,3383607),(1171,18740379517029239962648584),(1172,154485544902678),(1173,923346238124040346),(1174,1071984270166614182),(1175,10330568524683647590420),(1176,116011094679721),(1177,1153061708313116883),(1178,140754468946140),(1179,140754468700379),(1180,11806208975237504303121),(1181,154487692648470),(1182,3468379716618840883208),(1183,188574767759422),(1184,16846127320),(1185,1153060608667255000),(1186,1153061709319864545),(1187,9445881514501254799550),(1188,3383679),(1189,84122774044758),(1190,572008835561537558),(1191,981885336094474395),(1192,130304208502836),(1193,1134995625105686592),(1194,128655814025388),(1195,1148557007965921468),(1196,1116981226327769152),(1197,1157494381789249600),(1198,9445723850024745402408),(1199,1053948428361834670),(1200,140204712886460),(1201,1148557007965921461),(1202,29319919505397767626555414),(1203,4685968444013859799072),(1204,38387453493361538668937248),(1205,11806488200064943972400),(1206,77380550740367534090862716),(1207,1153061709118365889),(1208,869295345343258793),(1209,140200014921878),(1210,139103792021700),(1211,3579091739247999762464),(1212,8560329705973257527465),(1213,3514721),(1214,2892097),(1215,12986944728738600034329),(1216,1153061709319864508),(1217,1720444882952658999),(1218,1697913688528707625),(1219,176475777458214),(1220,7010469897823791005838),(1221,8560081976655388745861),(1222,1053948428160475305),(1223,999917878961578119),(1224,140754468700348),(1225,262470492037476332793191841836),(1226,12617949331),(1227,1153027620231151785),(1228,103366241132713),(1229,1153061706366836926),(1230,1153061705292841113),(1231,16711868569),(1232,631425893227580086235621040293),(1233,1153061707440578750),(1234,17181909207),(1235,972863841443577991),(1236,139102718148765),(1237,12617965749),(1238,1153061709118447799),(1239,1053947328648847525),(1240,3416373),(1241,999917878962151559),(1242,140200686092433),(1243,9445881513402145570985),(1244,1396185707835744278),(1245,11806353092076257116189),(1246,29318849481637754872971284),(1247,855784546259771542),(1248,140204713124072),(1249,999919528296767623),(1250,21542936680),(1251,17181941979),(1252,3383655),(1253,1139541563179540688),(1254,8191327264456335212694),(1255,77380587521269540660576461),(1256,1153060608801570992),(1257,9445881507353825247385),(1259,9445872504002324045993),(1260,227055460081686),(1261,3579091739247999451158),(1262,139100503318685),(1263,14497235077),(1264,127558517137613),(1265,138548666081304),(1266,120960776290509),(1267,1396185707835744294),(1268,1855518784765788192),(1269,2629929),(1270,9371954918370892693659),(1271,628941247698974383220416757902),(1272,1017933926403367090),(1273,38386973733881740769148957),(1274,139102718148813),(1275,176480139853886),(1276,3449175),(1277,3137879),(1278,139102919516317),(1279,227055460081734),(1280,1139534415280095428),(1281,31435650392705809076453384),(1282,31435650401713008331194376),(1283,1153061709319880926),(1284,572008833883758630),(1285,83572547723273),(1286,1139539361270243502),(1287,1157564205609951396),(1288,3837346153530684653636),(1289,15200680120022714261529),(1290,103366241173677),(1291,129208187003049),(1292,628940642424331266672850813070),(1293,128655142854806),(1294,131406002446470),(1295,1724931989905834064),(1296,3514711),(1297,2810167),(1298,210019539738718),(1299,14094136728912508477534),(1300,140754468823228),(1301,572008834085085222),(1302,127558515990565),(1303,9408961004756541432034),(1304,1589806406750928928),(1305,29319919527907518889558048),(1306,11806353092076257017881),(1307,106390158035981836829073433),(1308,1153052362061512877),(1309,1544788004811014176),(1310,140204444549335),(1311,87971198992407),(1312,140204578291884),(1313,31435023104310517017395208),(1314,38388006751547118584070173),(1315,1153050160420749469),(1316,1261090910939324424),(1317,1585381974309830688),(1318,1153027620096827559),(1319,10920940892388331913241),(1320,8191210155471317213334),(1321,10330361346455935041553),(1322,1017933926738911410),(1323,945824577319972456969926090796),(1324,32947139699609123953328172),(1325,1071986469256175665),(1326,99517749076101),(1327,103366375415972),(1328,238048428613670),(1329,123709555318980),(1330,103366375415981),(1331,19647258394216945212899336),(1332,8634116660276118233255),(1333,8117414171977224265868),(1334,31435650392705808942235656),(1335,12101532525202183102489),(1336,14610298737421724516418),(1337,9298023809293577765020),(1338,1053946228801650845),(1339,1855536379099578400),(1340,1143993478645817425),(1341,141303955308668),(1342,9224371956933029675165),(1343,1148538865957093533),(1344,756695457309204614),(1345,12148162733),(1346,139102717714579),(1348,1860056469454905382),(1349,1481701871268839432),(1350,8117414157133615865989),(1351,1139548159443697837),(1352,1265547233580154912),(1353,92368640614409),(1354,1265564827779727392),(1355,29319845686869884097691656),(1356,1139538264241578148),(1357,864776896871931929),(1358,257506036793998641153001570312),(1359,154487222747158),(1360,136904701575337),(1361,3210048738393241862164),(1362,56829324605287432133439569433671221335),(1363,7895855029175781105673),(1364,10330424401798990340103),(1365,70126220951341722831732870),(1366,2629913),(1367,4685909894469454970912),(1368,1153061709319880894),(1369,1261025489527668741),(1370,122060287959190),(1371,990895283725639825),(1372,127558516768901),(1373,1261030437799796758),(1374,16712007895),(1375,10330415389651463372805),(1376,138550679355445),(1377,62870636653085369849487502),(1378,990895282853224595),(1379,117661570228358),(1380,117661570228391),(1382,141303955308597),(1383,138551350526005),(1384,7674624745369370738828),(1385,8191223664071176011918),(1386,1157563659410440256),(1387,990912327162527901),(1388,14765670533),(1389,9371909852130196578344),(1390,137454121574547),(1391,4685896368825487982624),(1392,945853788819996819),(1393,100615851262099),(1394,124258908332187),(1395,12148162693),(1396,140754200363161),(1397,139654889193525),(1398,9482770505096359821365),(1399,11806479192864883712025),(1400,14497276100),(1401,1337586683192967176),(1402,10920940892388331929625),(1403,140204444541154),(1404,77379886400861957086511249),(1405,16711950551),(1406,7674638264415596716168),(1407,1724939137402593318),(1408,17181909217),(1409,16712007905),(1410,16711999713),(1411,136904701427878),(1412,77077544414117043620905126),(1413,8302007728900404797638),(1414,1013430327178879174),(1415,65289927250955013417255044),(1416,9150553435095270719608),(1417,869298644079460476),(1418,17181909223),(1419,129207046168697),(1420,109413689344135),(1421,8117414164280978440349),(1422,139103322210492),(1423,1860043827621445670),(1424,7969808689242353901701),(1425,1153027620231045280),(1426,128106326565042),(1427,1153050160420847776),(1428,9445746397715736682656),(1429,9445746394417134698656),(1430,9445746394417134690464),(1431,128107601871013),(1432,1071983720075149383),(1433,16711999704),(1434,140754200355032),(1435,139104932864215),(1436,1153050160420790417),(1437,1153050160420847761),(1438,8781474434586324025489),(1439,16845865141),(1440,9445786914167585169568),(1441,1044962122310148135),(1442,127005875388591),(1444,207264250781718),(1445,77379886400860857709101201),(1446,9408965480865357799581),(1447,123709958054038),(1448,103366240837765),(1449,990895284665188509),(1450,140754468946108),(1451,1044962122310688903),(1452,1153060605781254297),(1453,1400689310483333182),(1454,1153061708313157822),(1455,124807187701924),(1456,15235195044),(1457,15503769766),(1458,12101532530699741241361),(1459,824256598411124871),(1460,17181909208),(1461,12617949317),(1462,8191210148874247389329),(1463,131403921899695),(1464,100617462079638),(1465,38387453479834795660148768),(1466,9408852906269715611798),(1467,999899734335553686),(1468,9408893420522138075286),(1469,8117414159882596360325),(1470,1148524020133961878),(1471,1148546563343655089),(1472,9445786931760106700972),(1473,2097401),(1474,1139539361538744494),(1475,130857454854342),(1476,118761349783685),(1477,118759538032793),(1478,1153061707239112876),(1479,9298194926832661831741),(1480,140200014946457),(1481,1153027619627049120),(1482,138004548583588),(1483,9445872506202152796324),(1484,9445881512302029947052),(1485,14430011545),(1486,100617462030469),(1487,810733703222796349),(1488,14942159953224739758086),(1489,9445746397716005191887),(1490,116011698274436),(1491,120960775667844),(1492,1153060608666992797),(1493,9445602261084499468448),(1494,14765670469),(1495,1153061709319749822),(1496,1053948428160475281),(1497,14647012062339038109700),(1498,1720444883154198590),(1499,10330320812410021150725),(1500,8782540868951955669640180626825224),(1501,140204713132220),(1502,17114833116),(1503,118209446625427),(1504,118209647976595),(1505,9150454357554480742416),(1506,4685909895569302077472),(1507,1396149973036507155),(1508,106115154460822),(1509,139104932921569),(1510,13208337187766832390185),(1511,16711876777),(1512,106115690905654),(1513,77078171589914098054824056),(1514,1153060607593251003),(1515,14497276037),(1516,1117015317564457080),(1517,1153060607928737949),(1518,981897982156210240),(1519,62870636594536924620849285),(1520,1144034165945630846),(1521,1148557008100139198),(1522,76170591772475986719899784),(1523,53199119357155448965890183),(1524,227057674731582),(1525,139102650605721),(1526,1117010915222388856),(1527,210015244132399),(1528,1720444882952527919),(1529,1153052362329686185),(1530,9445881489759759892637),(1531,1148557008905683125),(1532,32038895664264827462058000),(1533,1396185707433091110),(1534,140204713033950),(1535,1153061709319749815),(1536,9298127387684947132540),(1537,1121526065091289305),(1538,12617949221),(1539,108211847831768195266109472),(1540,869298644079050780),(1541,139101174423733),(1542,18858582120),(1543,1135029716073300092),(1544,9445881511203122577584),(1545,139103322169497),(1546,119687567288490562035482690),(1547,9445881489759759950000),(1548,1157525168114368566),(1549,168797668150216573936684183442075429158916),(1550,141295566217280),(1551,140754468380829),(1552,210015244607582),(1553,1720444882952659003),(1554,141295700901952),(1555,4464580457792821968904),(1556,14765711556),(1557,12101532530699875459097),(1558,14094897809208430420000),(1559,11806488233050628382752),(1560,12101532540046328512520),(1561,19949194611138482535448580),(1562,108312969494662),(1563,12101532540045589946385),(1564,89464347758918367367462917),(1565,1148555359436914878),(1566,14765711429),(1567,19932323944),(1568,140754603188412),(1569,4464580475937112850464),(1570,968378385771675814),(1571,972895727079120967),(1572,1144020420103487504),(1573,136904097587335),(1574,1153061709319471277),(1575,1040432131183288470),(1576,4746631082646245205065238886621319),(1577,932341890627543180),(1578,127008023109777),(1579,995374690807808016),(1580,1837529677708247086),(1581,14905446628855839596585),(1582,139100368961693),(1583,1044962122311065775),(1584,981902380337037398),(1585,9445602263833748308143),(1586,31435650401713008196976648),(1587,257520847020840731086673985561),(1588,1148548762098712766),(1589,9150287690829337731133),(1590,1950094376940568608),(1591,122060220711062),(1592,544758600885731275451612266504),(1593,519972560299795235629690440237428496515116),(1594,1445673074249859080),(1595,1589840494832894014),(1596,76473266007791356970631325),(1597,227053312335894),(1598,1148546562739675308),(1599,1265568675265019912),(1600,106115154485405),(1601,140754468692156),(1602,89464348038150891455676424),(1603,1153027620231151761),(1604,210022760964190),(1605,9150661547879103561848),(1606,633901773380122498155723169949),(1607,1720444884026400823),(1608,77380587633866126401118382),(1609,1477288986652753928),(1610,8634058124478226407589),(1611,1153061707238989996),(1612,122408425186410819356295234),(1613,119688342092277903713206338),(1614,16711909591),(1615,1153051262549876912),(1616,1445708813008863264),(1617,140202162446517),(1618,2040023),(1619,9408965499558397796542),(1620,12987070831177568362525),(1621,128655813984433),(1622,999917328870326343),(1623,999917328869679127),(1624,1265564827913945120),(1625,29319919473846178935898120),(1626,8523368657784918950023),(1627,176475777458198),(1628,1860056469454905366),(1629,70126220951332925597876358),(1630,38387859353261304466300969),(1631,2109625634075198725154377962881032),(1632,1144052860663341242),(1633,8523395679932774531204),(1634,2941209),(1635,77380661366799228798107793),(1636,8117490733720645378193),(1637,140754603188429),(1638,936844940499099788),(1639,140754603163823),(1640,1053941830553813149),(1641,2039961),(1642,6493974569610130817159),(1643,140204444549336),(1644,11474343210751126437896),(1645,1148555359906619582),(1646,14647174186978827886598),(1647,999917878962176071),(1648,1396172513696210991),(1649,421967749342159459622661945971799740268548),(1651,7674638256168252850309),(1652,855784546461147305),(1653,1148538315999994054),(1654,140754200223897),(1655,3088737),(1656,213312571277356),(1657,1585320401456799761),(1658,1040453574143393927),(1659,140204444491992),(1660,756688860172288040),(1661,1139548160517742812),(1662,139104999973084),(1663,139103322177732),(1664,1139539361538695328),(1665,126457663250569),(1666,140204444418241),(1667,1148518522240155798),(1668,3800466180031243804704),(1669,1697910392141512736),(1670,1148557009173881022),(1671,972865490711093381),(1672,2040024),(1673,227056064118871),(1674,16846127300),(1675,126455112474729),(1676,118757994471559),(1677,9482599337521778466951),(1678,127556503642276),(1679,12282404997),(1680,62870636653085369849487496),(1681,14765744324),(1682,98967321780264),(1683,12617949357),(1684,127558516908205),(1685,89464348038143194538647559),(1686,1139531664621740197),(1687,9187550532977523703905),(1688,4685936918816333946912),(1689,129757943226532),(1690,2089209),(1691,720660063086321797),(1692,136905037242564),(1693,6457112614906776092808),(1694,824251100920053800),(1695,118761685827734),(1696,2072825),(1697,8486358058452854882472),(1698,104465886789671),(1699,140204712665245),(1700,136905171460193),(1701,139104932782273),(1702,56826646987983072070380302455355416580),(1703,9445881512302030102685),(1704,106115020243117),(1705,15101296855),(1706,227056064061462),(1707,1035925232349929606),(1708,1153060608667295932),(1709,188031454339094),(1710,100617462063261),(1711,972895730301067399),(1712,57128128270896396512624776),(1713,4612122917624860639254),(1714,4685909891719199383577),(1715,1540278906014588953),(1716,7563957791726800871560),(1717,1148557009174143198),(1718,17114800360),(1719,137454457340082),(1720,100617462005910),(1721,136904768757976),(1722,12986944727638283100185),(1723,139103792021668),(1724,1148557009912316094),(1725,108314513285254),(1726,115461603292147132962422846),(1727,10330613566177009647636),(1728,38386973832966430800666646),(1729,17114833071),(1730,12282405033),(1732,130857387704518),(1733,9408893419422357889169),(1734,17181909145),(1735,1044962120431878255),(1736,103366643851433),(1737,9445872504002324045969),(1738,1153061707239112879),(1739,1148545463832068262),(1740,1153051262548844593),(1741,887308094182588581),(1742,123709823795353),(1743,71335183664430754255143077),(1744,1396172513025007638),(1745,4464580488032411901977),(1746,9335065933273747423377),(1747,12148162621),(1748,9334917296341484306460),(1749,127006882062505),(1750,8191322758109539254407),(1751,8301967182757513920662),(1752,981897982155882520),(1753,17181909161),(1754,12617949353),(1755,1153061709118496990),(1756,99516138307731),(1757,972895731106570390),(1758,16711950505),(1759,981889732597473426),(1760,31435650392699209456427016),(1761,77380661434355422365933740),(1762,1396163717401862169),(1763,9445872506202152771741),(1764,1153060607593291933),(1765,118760209064086),(1766,1585381974309847072),(1767,1860034479021023257),(1768,1720444884026613847),(1769,16711950552),(1770,574474002033395901436303573126),(1771,140754602811582),(1772,1139548160517439645),(1773,1697904892972556313),(1774,1477295583722520584),(1775,27649843304),(1776,1585388575674605662),(1777,1153027620231151769),(1778,1013428676367425686),(1779,1261025489527685137),(1780,314467903397401868480129982505),(1781,77380587633866128682901678),(1782,549711270947254737214635131022),(1783,139101174407337),(1784,8560068465856640852101),(1785,1540300898059345942),(1786,1585389678407458848),(1787,123709554892950),(1788,123709554892936),(1789,9445872504003465158832),(1790,136903292125337),(1791,103370168164048803864518743),(1792,4464580457792821968916),(1793,77077802650529023699435670),(1794,16711876801),(1795,1400679964231917606),(1796,1720444884026662999),(1797,14161453220),(1800,17114800359),(1801,1139538264241643693),(1802,1153027620096835737),(1803,9445746397715736297617),(1804,1540278906014343187),(1805,16980386007),(1806,1477256001304002628),(1807,1062977067220328529),(1808,1540287703248216083),(1809,3468379716618840883220),(1810,1612349146718330967),(1811,207264250781766),(1812,10330568524683177787400),(1813,1153060607593193645),(1814,1540282755445891091),(1815,8560113501852780404871),(1816,9371914347487110922366),(1817,188023401275414),(1818,1396163716931960851),(1819,1315079681783144452),(1820,123708011389064),(1821,1148557009912447198),(1822,139103322169540),(1823,16644923517),(1824,9408965504507206680751),(1825,8634089656273022886021),(1826,1148557008301703351),(1827,15235514564),(1828,1585320401457225760),(1829,2150175605558518084890695901233196),(1830,119305065381912),(1831,136903760986136),(1832,8560113505701406646407),(1833,8276094660117651752209828521984032),(1834,252559716987521837668862312452),(1835,130857387352233),(1836,1134986279256858705),(1837,1724914395572043808),(1838,1071984268623061157),(1839,14093884489946423287870),(1840,1008926177124515936),(1841,262470492037476332790507159556),(1842,1000352269719158943043713048608),(1843,999917878961954963),(1844,1067474069577007261),(1845,589330189420618157237992784041),(1846,999917878961954969),(1847,188022797295695),(1848,188025011888207),(1849,864795044384989340),(1850,8560329705974398263431),(1851,119687567288493311217205314),(1852,1648378493358686257),(1853,8633932011042128601238),(1854,117661570228361),(1855,130857387704486),(1856,16913358969),(1857,1071984270166999175),(1859,207262103035942),(1861,15772057721),(1862,140753260519545),(1863,8486358058453056209064),(1864,141303016333433),(1865,89464348038150891925479432),(1866,1148547110549233788),(1868,11363464594522200317977),(1869,1860034478551121945),(1870,15772491878),(1871,9335178530962019942428),(1872,176478529241175),(1873,1071984270166999111),(1874,140754468823260),(1875,8707908162161353261224),(1877,1540282755446136851),(1879,17614096554156082120668585983862038572),(1881,1540287703248461831),(1882,129208186904697),(1884,1058464114294644791),(1885,118208238657672),(1887,2576128492272046993798198600974340),(1888,15089914069593136472110),(1890,2535563670948496279326200072478766),(1892,402940847868670219805756340989318285041689),(1893,1540300898462081111)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2543894,get4 s2543894 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2543894 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23d423585b718c9 0x6dc314852300e2 0x2af447588df1a5e 0x176c2eb85d90992) (w 0x20843bc88b1049e 0x21bc1e7890707ea 0x176c2eb8a170b06 0xb9e17386511ada)) (q (w 0x148c6c085951411 0x99607f837904ca 0xbe2311ca1710dd 0xd6441d49d583d2) (w 0xb9e2e482e6942f 0x38243f189f9121d 0x148c2ab4a878a46 0x2d1e65083ae9597))) (q (q (w 0xeba54fca9f0269 0x224c4c14c6598ea 0x3892650c37901fe 0xde465f4ce58f56) (w 0x36064f5824a997f 0x13c1fb4d87875e 0xa36173828c9c1b 0xb9c47f8e8d1161)) (q (w 0x38961738e3e9c1f 0xb9c47f8e911161 0x14942fa86829c7f 0x383e71f8e0e9d0b) (w 0xf4271fc0271865 0x30aa744c6d30ed2 0x1b343da4e8d87b2 0x3a463678c5a8f6b)))) (q (q (q (w 0x2b8223ac78308e9 0x1e0e24582f1023a 0x6cc47584831001 0xcdc74f4e97836e) (w 0x17741ba83ab0666 0x10b42ae4e9f8bae 0x3b22754c46f0816 0x231c2e88c9918b6)) (q (w 0x422756c2e711fe 0x316c1bc83e30da2 0xf3c1d783ab080e 0x139c33d849d0666) (w 0x121c74f8ead0ab2 0x17442ee8ecb11be 0x1d7434c89070bae 0x3543e389210e4e))) (q (q (w 0x1f443818135026e 0x1f3c3b9897b1d52 0x21bc03885b90c8e 0x383c0db82e711fe) (w 0x240c35888eb1042 0x3afa084ce9d1c4a 0x102c2ad8041004e 0x424314846b1856)) (q (w 0x4d409b80d51d52 0x1f3c381877312f6 0x1c42dc86470fa2 0x1ac448388eb036e) (w 0x175c2e885d90d32 0x2084707824f118e 0x389448182e711fe 0x57c12f410990de))))) (q (q (q (q (w 0xc7c13c837b05ee 0xeb409b824b0186 0x1c0c39386e9075e 0x174432387d10eba) (w 0x57e16082e711fe 0x282c0af8945120d 0x389448184831002 0x11ac31385b110de)) (q (w 0x4243158e0f1d2e 0x208412785d70bb2 0x25ec197855c82bf 0x57c47586470f9e) (w 0x18ac2d8846b1d2e 0x17642ee81090c4e 0x2084707824f0bae 0x389448182e711fe))) (q (q (w 0x23fc2e58eb48213 0x1b1439c415f85ce 0xbde161806700be 0x1a12084c15f0211) (w 0x111c252415f86ea 0x1b46038840a865f 0x240a146c28d110d 0x3f436948219c4a)) (q (w 0x141c75248c781f2 0x383e5f487c6928b 0x191a74bc053158d 0x383c3234b499692) (w 0x25fe279897e9c1f 0x3a7607f803d061d 0xeaa74fc7290e2d 0x3a7c10c4ea586e2)))) (q (q (q (w 0xdec1ba87309d3f 0x377e4e48dde9d5b 0x2512758c113122d 0x23fc31f89030d62) (w 0xbc24f490385ce 0x1ad42878dc6928b 0x3ade03a89a69d6b 0x188a475c90311d5)) (q (w 0x16c417388ff0b72 0x240e4a489828c47 0x23d2410cc0b1041 0x1e3c48783d91b12) (w 0x241c29185db0bb2 0x191c3e3892111d6 0x1f1a6c4c2e711fe 0x4ea75ec6471a26))) (q (q (w 0x6c42ae4ebf80fe 0x11ac1b384e71076 0x1a643158a290cea 0x93c2eb85d90bba) (w 0x1f3c4bd88871b12 0x23ac17388ff0c8e 0x175e17388ff1d02 0x20ee290851d1325)) (q (w 0x22c2238c4ef08e1 0x18fc74a45d78bae 0xb9c47f88870bae 0xdc442a45d79b12) (w 0x23fc32085d690ab 0x234c32345d785ce 0x175c58b88de910f 0x336a469c2e711fe)))))) (q (q (q (q (q (w 0x39e22eec5d90bba 0x16bc3e083d91862 0x1a24103823d0e66 0x17744838e871846) (w 0x176c2e885d90b1a 0x25242eb88df1d72 0x191c3e787730f8e 0xaf447582e711fe)) (q (w 0x261447a423d8572 0x175c46f8eb9047a 0x8f617388ff0c8e 0xea411e86f30741) (w 0x9a432387d10eba 0x237c75c810904d6 0x23fc469889d0bae 0x3aea11ec8b105ce))) (q (q (w 0x6940dc88010102 0x3ae44758109110e 0xb9c47f85d711be 0x234c44e823d10de) (w 0x130c09f423d9162 0x285c1da426b8212 0x23ac12781a5035e 0x156427380d88ba3)) (q (w 0x174647581090ba2 0x76c1da8e251625 0x1f3c4bd85d11002 0x23fc12782690c8e) (w 0x4242eb88df05ce 0xdc417388ff1d16 0x208411e424f847a 0x3646f0826a847b)))) (q (q (q (w 0x1f3c4bd88eb0212 0x175c46f88ff0c8e 0x3d443e426985ce 0x93c32382690fa2) (w 0xb9c11e88ff113a 0x8f617388ff1d16 0x4640878b6b0ea5 0x175c46f810904d2)) (q (w 0x23fc745823d0666 0x6e449c423d85ce 0x121c26184b6849f 0x146c2eb88df0212) (w 0x237c0848115047a 0x188c14641098bae 0x14f472241098212 0x1b4c1f384a8847b))) (q (q (w 0x11443414269918e 0xd6c6d4426b894a 0x92c148821a851b 0xe445f142e7848e) (w 0x17463588bda88a3 0x24d41b386551081 0x38dc12445d79322 0x9e412545d9848e)) (q (w 0x1a142ca831084f3 0x209421e88268bb7 0x8bc2d5443d901e 0xe041c3826c8bbb) (w 0x30e2311c109062e 0x9412546f3803a 0x1c4c2ec4753803a 0xcec17c48018d9e))))) (q (q (q (q (w 0x2a402b41eb83d6 0x21be18f86869043 0x21f62de85fd170d 0x22764168361111d) (w 0xeaa458c1091b85 0x1c7410d48d3866e 0x237e1ed83df081e 0x29a475c6730b11)) (q (w 0x2ef444548f5853a 0x27545cb48ff911a 0x241e2f189910666 0x24e635886b31155) (w 0x39fa4c2c1010951 0x1a424eac5730bfa 0x1842034a178716 0x1ac44404a2987c2))) (q (q (w 0x21e432a8a16962f 0x160a50bc88d10ee 0x2e4445b4b6b8c62 0x1a7450b4b919026) (w 0x35aa50bc88d10f2 0x16f42c14b978c16 0x2f8e080830c97b7 0x30c644689d51105)) (q (w 0xeaa61cc5ef0409 0x2f6a0aec16102ba 0x220c4a881618ae6 0xe16084838497b7) (w 0x2552136c10904d9 0x4244d049558212 0x108e08484229343 0x291a50dc1091435)))) (q (q (q (w 0x4241aa4a478212 0x29d60848a7486ab 0xd324afc10912bd 0x424593434d8212) (w 0x26be08489ae964f 0x2d021cac1090729 0x42459d4b418212 0x2e060848b809677)) (q (w 0x28325c2c1091709 0x4245cc4a0d8212 0x2de60848b789733 0x3a57cc10915f1) (w 0x4245a5400f8212 0xa0608482809697 0x4a5d8c1091761 0x42400a40138212))) (q (q (w 0x2fde0848bf6802b 0x3142648c1091921 0x42463e4c518212 0x33460848cd098fb) (w 0x32aa59cc1091671 0x4246634cab8212 0x214e0848852998f 0x34025bfc10916fd)) (q (w 0x4246a74cdb8212 0x353e0848dea9a03 0x32324c6c1091319 0x4246c54c8d8212) (w 0x31e60848c789ad7 0xaba6c4c1091c85 0x42442342af8212 0x32560848c94908f))))))) (q (q (q (q (q (q (w 0x39aa6c5c1091cf5 0x4245344da98212 0x42608488ca94d3 0x232e43c84511119) (w 0x370e07080d50209 0x223a6f0c10b0f29 0x35141234b919722 0x37ae00787d49a8b)) (q (w 0x225a712c1230635 0xddc3984e439356 0x3c00a87bc9c8b 0x2cf63008b3c9cd7) (w 0x1e5273cc22b05a2 0x78470b4e7b802a 0x7ec2e58d1c9c2f 0x39fe1ac88409a3b))) (q (q (w 0x37ae00a80131bd5 0xee41df82d30709 0x7dc2f385849d03 0x3d409f4e8b8b96) (w 0x7dc2f3858a9d2b 0x26341da4eb98b96 0xbac4c64ebb92aa 0xd6c18282ff1342)) (q (w 0x3a041a7898c9343 0x267634e81c5133a 0x3a0600780150efd 0x2632761c98d0779) (w 0x3b1e1df83b90702 0xd3c5c2898d1755 0xe7c6ca4bab9d8e 0x9b2763ca0d1b2b)))) (q (q (q (w 0x37b40d04ec9873e 0xcc205ac111016a 0x42413682ef0302 0x60604780368213) (w 0x39ea3fac5c10fe9 0x1cc26f6c00f0026 0x20a273dc3350676 0x6cc3f54ecb868a)) (q (w 0x3b3e1b38db49d9b 0x1ef2720c39f1c81 0x5340a5826d0132 0x20da04cc17f02f2) (w 0x1faa768c1bb038e 0x20a2769c1bb0386 0x3b1c4b04ed58376 0x7ec52f4ed78d32))) (q (q (w 0x3b6e19988869db3 0x31a674c39519d1 0x5fc0c583550592 0x31a76ec08f02ee) (w 0x16c09a4edf815e 0xb2c16b826c80b7 0x2661aa80989dc3 0x24c771c14d04d9)) (q (w 0x3b961aa817f02f2 0x9b2773c69917fd 0x204a774c3990726 0xb4c084443d887a) (w 0x4261c583b7058e 0x3bae2a1854b17b9 0x217c41489dd10b9 0x87c05980569ddb))))) (q (q (q (q (w 0x5400980169ddf 0x52c1574ef1801e 0x3bce17887d4855f 0x3bd62a1854b1cc1) (w 0x189a77bc0791ddd 0x3be62e285fd05ae 0x39aa740c0131d01 0xe041364e6b8026)) (q (w 0x3bee1748c4e8703 0x2d4e1aa8b5304d9 0x3bf6627863912f1 0x2f8c14bc2970431) (w 0x53475d4eff9c6a 0x282780c1791d77 0x5d41da843f05be 0x3aee75d89551e02))) (q (q (w 0xc6c091811d0f01 0x26ac506821d0732 0x88c7124f01973a 0xabe08582ae9c4b) (w 0xefc169c2d312a9 0x26345c04de39bc6 0xe02781c35f069e 0x23243ca4381870e)) (q (w 0x94a782c07900fe 0x2fca783c21f00f2 0x48c3e94bf392a2 0x4743e24f09823a) (w 0x28347748e25137e 0x20945ce89ab1506 0x7cc7744f0b85d2 0xe644df4f0d94be)))) (q (q (q (w 0x89c2e082589e1f 0x3c365068f0c9e23 0x26611082270131 0x1ac4113c4770ad9) (w 0x3ba4528826c9e27 0x1af435888b494a3 0x3bf62e28efc9e2b 0x172c5b5c5e316d5)) (q (w 0x10a42014f17926a 0x37de0898df69e33 0x3c6e091811d119d 0x2aae2e38aab0b55) (w 0x2de278ec8d70949 0x25c44af4f1f90ca 0xbfc5068a7292e3 0x25c617489709e43))) (q (q (w 0xb5c73ece7d04b5 0x25e4158845f04da 0x18e418d85c7125a 0x1932791c31905de) (w 0x7dc54c4f258b8e 0x42c08888ce9e4f 0x24644cc8eba9e53 0x18042d4491986b2)) (q (w 0x9b45208b4c9333 0x133e0dc84ce969b 0x20ca36cc6d91acd 0x14ec7894ebb8a76) (w 0x3cb6303862a9e57 0x3cbe50686730596 0x20ca798c079119d 0x6d44014f338a86)))))) (q (q (q (q (q (w 0x3cde02488ce9e6b 0x16125f3c07717cd 0x9b279cc5e30b96 0xa940d04f3b8bde) (w 0x2d7c54c826c9e7b 0x9741518a0d1b22 0x3b1c1824a9984b2 0x3b1e08587bc9b23)) (q (w 0x16a279fca750609 0x2a627a0c6850be6 0x7cc1364a9983f6 0x3d0e17f830505d6) (w 0xb545f34f4594ea 0x2f9e1ec8d6685ab 0x3d1e415836110f1 0x1a52548ca910269))) (q (q (w 0x31fc09a460f8c1e 0x2f9e4908be698ff 0x2e627a4c7710811 0x355437c4c97992e) (w 0x1fc03c83cc9aab 0x23242e58a991e72 0x15cc79c4f4b83f6 0x3cce2a58f329e9b)) (q (w 0x3d3e1368a691331 0x24b422f8ee11cf9 0x8946278efd05de 0x37860888de0989f) (w 0x2aaa73ec2251e45 0x14c2b98efd844a 0x33943f14f519b56 0x362e7748d8a99cb)))) (q (q (q (w 0xf22763c1111d8d 0x6ec75f4f539632 0x3d56103830e9d7f 0x1e527abcd130f39) (w 0x17827acc11d0246 0x11dc41947b58f6a 0x3d762f3862a9eb7 0x15c27afc3990639)) (q (w 0x31d41d54f6188fa 0x3d8e0a7817698eb 0xf961f383e51cc5 0x33a6c7c3d91b1d) (w 0x11644194f658162 0x3da623584029ecf 0x39127b5cac70b5d 0xe7c5584e4586e6))) (q (q (w 0x25547614ab18c16 0x7146f1835f069e 0x33f43188f389bc7 0x3db6199817e9d87) (w 0x9b2163c2c70501 0xc7431c82ef1332 0x11f464a4f6f9dd2 0x229c78b865708ee)) (q (w 0x422761ccfd1d86 0x1022084cbab0caa 0x3b747634bab88e6 0x4443c04edd8102) (w 0x1d3c4dc4f718216 0xefc16983b89ee7 0xa02169c1cd1e06 0xf643614f03854a))))) (q (q (q (q (w 0x3dd62d485a7040e 0xe125b2c47316c9 0x3dde3488815902a 0x19543478463175d) (w 0x287650e8cba9ef3 0x2c1a529c1b514a5 0x2ec27bdc3d9040e 0x7245a583bd069e)) (q (w 0x29346a14b4b8712 0xa0c1024a4d862a 0x3dfe059826c9efb 0x30e62c18c390b0d) (w 0x27427c0c5f30c4d 0x32aa4e8cb850c02 0x182c6864f838f5e 0x3d327c2c815170a))) (q (q (w 0xb844e84f4d83f6 0x2536291894c93a3 0x6840cc8531129d 0x253607f894c929f) (w 0xeea703ce07061d 0x1d0417c42c7858e 0x195c2ff8bdc8e83 0x9ec21b8b550c4e)) (q (w 0x161475385830506 0x16d445685e30ae6 0x3be221bc5b10476 0xb046c04ef98bd6) (w 0x17f42ff8be09b03 0x317c79d867c9f0f 0x3e2633c86310cb2 0x189a7c5c39704d9)))) (q (q (q (w 0x2bf27c6c5eb04fa 0x48c5634afd85a2 0x8ac79585ad1ede 0x317a7c7c3550382) (w 0x3e4633d8c790c62 0x26647c9c2a30c4d 0xda430288b09f2b 0xab47c94f9786aa)) (q (w 0x27064e088269f27 0x20da7cccf3317fd 0x9ec2c24f9b8352 0x140c33d4f9d9d4e) (w 0x81c6c745038cae 0x3e7e7c38d2e9b1f 0x37a2764c3971d91 0x81c2d64de987be))) (q (q (w 0x1a241ec89e70be6 0x3e8649089490f1e 0x18c432c8c5f04d9 0xda43008f8e9f47) (w 0x3ba40d04f8f86aa 0x34ce2de8d329f4b 0x264a211cee90845 0x3ea62228fa7851e)) (q (w 0x2ffa79dc6591e75 0x1ddc7564bff9dea 0x3eae02e81349deb 0x3eb60db80711965) (w 0x3ebe33c8ab106a9 0x3cee33c8f3b0cf9 0x8ac7af4fb186aa 0x1c40d48c649ebf)))))))) (q (q (q (q (q (q (q (w 0x3ece2878fb098cb 0x233a030c0610491 0xacc7b54fb580ea 0x10ea7dbc0b70166) (w 0x1104051443b8066 0x11062618e6c8147 0x37ea736c1131d8d 0x15245fb4dfb8d62)) (q (w 0x3a4e2da8e9297ef 0x2f6a082c0e10209 0x29d45a64bdb8cc6 0x3b1e34c8f96969b) (w 0x3c025ffc23d17fd 0x4405a4c0b9816 0xf961e283e4816b 0x212a780c2ab1f6d))) (q (q (w 0x18d4513484b8426 0xe0018efe944f 0x313a084c69d0211 0xf8446f4c4f8b8a) (w 0x266112809891bf 0x295a76ec1bd1db9 0x14546964a579842 0x2c02696c367060a)) (q (w 0x6f416a4eff8d5a 0x2d620d80b485ab 0xb4a48cc1bf1231 0x1a9c68042d38d6a) (w 0x237e1e288de9a03 0x353a76ec1131db9 0x38a25cbcbaf172e 0x1b5c37c4e2980e2)))) (q (q (q (w 0x3ede1cb8c909f2f 0x169a494c929125d 0x7ec79c492f88aa 0x6cc03681369f73) (w 0x3ef631a831c9f77 0x3ec275dc5311d75 0x117c74b4fbf9b2a 0x313e72b8dab189e)) (q (w 0x29467748b6d14a1 0x19545588fb71089 0x6a40984e978d32 0x6c40db88089f83) (w 0x27ce10789f29f87 0x2a4603581b31521 0x97a7e2c6ab0c9d 0xeac15c82bd10de))) (q (q (w 0x90a437c1b7146a 0x6f4401424398b6 0x139c381817f14a6 0x3f1e25389db0f1a) (w 0x183a082c0410209 0x2752307c54b073e 0x3c7a7e4c8450552 0x3c7e1748d1f1506)) (q (w 0x28ba58fcb1f0e3d 0x28be2b985bf0c12 0x3f2e10783df0db1 0x286223cc4790ad9) (w 0x3aec2b64f3d9e7a 0x373c3aa4fcd8382 0x17dc5ad8ce09f9f 0x1aac59a4b5b86f2))))) (q (q (q (q (w 0x3f4e1bc86889fa3 0x239a7eaca0d1e85 0x23ea7ebc8690b6a 0x19da7ecc8750b6a) (w 0x17f41ca85eb1f1a 0x3e3632a8699108a 0x1e3c7438d8f0d11 0x1f1c4a489210a46)) (q (w 0xc5a7edc3791b1f 0x367c6994fdd8c72 0x3be41ca4d9f8ae6 0x139277cc699108a) (w 0xdc43444fdf82ae 0x16b431c85f3063a 0x129c1ec80f50b56 0x148c49089490f1e))) (q (q (w 0x1e3c08284a69fc3 0x1f1c49085231fb6 0x275412689b6820b 0x9362f18d330d32) (w 0x1ac42f1850f1919 0x26de091879a8a1f 0x2f565068bd504d9 0x4c00a800f0799)) (q (w 0x3f8e774831c991b 0x148c1ff84010dbd 0x1e3c1fd855a87ff 0x1be438189210f4e) (w 0x1b7e29183ff026e 0x20dc28a8e791f61 0x3e47114fe58ff6 0x2b862458ae09c47)))) (q (q (q (w 0x1a5e32a86971f5d 0x3f442f18c030115 0x39242368ef49807 0x148c6e88fad0d12) (w 0x1c0c3d386f91292 0x3bd60db8071026e 0x148c77a8e1f1f59 0x178c7c68f9d1216)) (q (w 0x233447e85730b7a 0x4dc37d89b103d6 0x387e44f81b700e2 0x16f42f18d9f1639) (w 0x2d4c31d8b449deb 0x108c78d83d7093a 0x3f9e2838ef49f1b 0x387e6018e1f11da))) (q (q (w 0x3fa627f85111d01 0x387e70f8c0310e1 0x387e70f8c031111 0x387e70f8c031045) (w 0x2d2e3318b4b18ad 0x232e28d85231195 0x255a6e3c5151b8d 0x18043164feb9f0a)) (q (w 0x271c1e98c8a9fdb 0x178c2c18f9d0c4e 0x22cc35985730b7a 0xa02645cc031c3e) (w 0x289a70fc3bb059a 0x303409b4a278a46 0x3fbe03885b9181b 0x34927f8c64110ed)))))) (q (q (q (q (q (w 0x21e27f9cc8b1fde 0xff43c74ff58c82 0xe646ff88b69fef 0x24847d8822b1562) (w 0x2a6c32385150f8e 0x2cf221bc1b7086e 0x387a558cb850456 0xb3c1dd4b3d86c2)) (q (w 0x2ac27fcc3611f62 0x3fe43f58e1f05ca 0x1c40994ab18712 0x10dc5a58ab09ff3) (w 0x10de0d581b5034a 0x20a41c485151679 0x69421b88610fda 0x10de0d581b5036e))) (q (q (w 0x223c3f8889d1675 0x6dc0da81ab086e 0x2a3a21bcc8b1fe6 0x289c547c42306aa) (w 0x2cf6320888c9563 0x191a5a5c1b71fe9 0xf143c74ffb8b72 0x3fcc3598b4a9ffb)) (q (w 0x129a21bcc8b086e 0x19044074b4b9196 0x10de64584371fff 0x4006358869911e1) (w 0x3492801c6411915 0x24c0bf50059ff6 0x1fbc415900786d2 0x6cc0d485070846)))) (q (q (q (w 0x3d480188791102 0x3fe47f981a5086e 0x322c80287d10e06 0x141c8038422a007) (w 0x62c6c480c8a00f 0x23c02c8177029e 0x401c07a8d3d0266 0x6a428387ed1052)) (q (w 0x400c43088690366 0x40143e88703086e 0x3fc47f981a51916 0x2c40d04d899916) (w 0x33a801c53b1fe7 0x401e05881a108ae 0x19e4140822b1f79 0x190444042818776))) (q (q (w 0x10de64584372013 0x3d7c31c8f01129d 0xe241408361170a 0x1ad428384a101ea) (w 0x1f443818d251ff2 0x322c21b81cd200a 0x3c0c1df42819b12 0xa047f844378772)) (q (w 0xa066458fff1916 0x171c77e805312f1 0x12847a88e7c929f 0x322e6f9890a92f3) (w 0x362627f85111065 0x89477ec0f51edd 0x36ac79383d91546 0x22cc0db85730b82))))) (q (q (q (q (w 0x9b24bcc28112f2 0x3d447914aa3854a 0x894250897911da 0x139c45349798502) (w 0x1aac79248a788d6 0x25e61408979113e 0x3b0a780c6ad1e49 0x141c2508f891f1e)) (q (w 0x3d2437f4f038b82 0x3c0e3588f029e47 0x25e47818f01113d 0x1abc79249798502) (w 0x3c0e2508c4e8d5f 0x25e478186af113d 0x144477849798502 0x3d2628a8f0389fe))) (q (q (w 0x145441b8a371081 0x3f843ce4f5189ce 0x275c7d189349ff3 0x28dc2ad84e708d6) (w 0x22340db85231ff2 0x3be411286411102 0x1b7c3234ef99fea 0x3e8c7f087c69f47)) (q (w 0x1904440888d036e 0x2ae27d1c2250d32 0x3be27fcc57303fa 0x3fd414089791f46) (w 0x120c3f74ef992f2 0x8947b789d71f76 0x3e3c41549d78d62 0x3e244eb80f51f82)))) (q (q (q (w 0x12a24ebc5070d62 0x275c37c89211dfa 0x15cc6d58f2707b2 0x275e32082250942) (w 0x3ec417184831fd9 0x275c7fa4efd8d62 0x275e77c828112f2 0x3be619b83410e61)) (q (w 0x275e14085c113ad 0x1e3a084cf850211 0x395c1ec85f30f16 0x2204465888d1b56) (w 0x1e2e16983a30c82 0xc6c18a80531de5 0x36ac7938ff90702 0x1e2a6d5c2250ae6))) (q (q (w 0x25e414089d70212 0x1a6c29e8b968213 0x4247f8478b8caa 0x25e67ff810992f2) (w 0x4244bc85cf1045 0x3bf43f741098502 0x17147e08fbb1056 0x1be46bf88810a0e)) (q (w 0x190443c83791b9e 0x934446428181fe 0xa0608482810c82 0x180464a8b851905) (w 0x1acc1708bf30bfe 0x2f6c2b98f3907a6 0x19044bcc58d0cc6 0x38a442e42818502))))))) (q (q (q (q (q (q (w 0x40143e887030c82 0x2d4a140c1090502 0x15cc79385ad0442 0x1a1425485f307b2) (w 0x2f2c41e8507034a 0x1d3c51087e70b82 0x26e47e083790e9a 0x42407f81310502)) (q (w 0x2e5e78088b293af 0x2e5a4ebc28113ae 0x275c37c89251372 0x275e140810901fe) (w 0x1a142f985731ee9 0x1d3c47687e70b8e 0x3fc4dc8d7f06f2 0x2fce07f89d8972f))) (q (q (w 0x2aac029804f13dd 0x81c2b98b0706e2 0x148c25386db127e 0x12845cb88b31156) (w 0x3fc09881a50cfe 0x26e46f988aa93df 0x27bc37c89251242 0x42414080ff13ae)) (q (w 0x1e2e3c5890a93af 0x27be28385c11796 0x23b447885150d2d 0x3fc7e08d7f106e) (w 0xdc4422890a8d2f 0x1be44928dc51557 0xa044eb89ef0d2e 0x356c6bc4b978212)))) (q (q (q (w 0x10b42024c8391e2 0x11bc10c855d07c2 0x148439689930e32 0x9c41d74d5b8a3a) (w 0x129a6bcc33b05f2 0x1c6410c8e9d1ab6 0x3fc18380050e5a 0x1c6442289048e33)) (q (w 0xc3c2c681b71af2 0xddc1b9837101fe 0xdc407f8c831b8a 0x1d6c3d38b971b8a) (w 0x26c449289210ee2 0x1be437f87010e06 0x27bc11d86970df6 0x1a5e084828113ae))) (q (q (w 0x2a6c38cc5151f5d 0xdc44224b978caa 0x1be44928dc51907 0x22ac45b8b970262) (w 0x275c4f7869712b6 0x42414080ff0cc6 0x275e2918bf28d2f 0x115c15a8ee3033d)) (q (w 0x1acc16349ef88b2 0x2b1446782d512aa 0x200c1b08515151a 0x6940d581b5107a) (w 0xb4c47680ff0262 0xb1c4eb86f8858f 0x24a2163c2d311da 0x23b47bc81ab06e2))))) (q (q (q (q (w 0x3fac41e85071b12 0xb1c4ad890b1a8e 0x198c34b83a30d5e 0xb1e084828101fe) (w 0x223464180ff1379 0x22046bf86f913ae 0x171c3578bcb10f2 0x42407f82c71112)) (q (w 0x1c0471442c78502 0x1e2a169c8710e9a 0x3fc16985071372 0x37144dc8aaa8d2f) (w 0x23b46bf86f9124a 0x213407f88b30d2e 0x1a5e16382810212 0xef43c5c34f1955))) (q (q (w 0x37141b88959086e 0x1ad42a783a305a6 0x3de46c442d38a0e 0x37cc4ad890b1fd6) (w 0x24944908dc506e2 0xe8c07f86630df2 0x21c416988ed1c52 0x1a5c08482c70502)) (q (w 0xb4e2648b348503 0xa0614082c71805 0x1be4163c9211be5 0x24a62e28fda8d2f) (w 0x40c18780430955 0x203c32088228087 0xb4a555c281137b 0x148c6be42d38d5a)))) (q (q (q (w 0x1e1458346ad86f2 0x279c10387e313f2 0x1ab635687e70e9e 0x2aac169881b1026) (w 0x300a084c1090502 0x42655581090d5e 0x2aac08485bf1381 0x18c47a041098502)) (q (w 0x117c0098ac68503 0x29a41e985ab0b52 0x18cc32c8657093a 0x2a92169c5c10ae6) (w 0x289431886351912 0xb4a357c9211292 0x190441e42d38a0e 0x424075850f0f0b))) (q (q (w 0x289632088ec9383 0x3ac3c249c19382 0x7041308f8c8f0b 0x1e14320889f1f66) (w 0x72c6d247858a0e 0x2aae160824a954b 0xf1a3c2c7850211 0xf5c1e98013002a)) (q (w 0x2e5e1158fb0960f 0x3cac31c81231ed5 0x9840e08b450846 0x108a5e5c6010456) (w 0x98403581b31492 0x1f443818fb11fca 0x20dc45590050a2a 0x1e1444b88ed10d2)))))) (q (q (q (q (q (w 0x1e1608480eb1382 0x221a4e0c2251fc1 0x134424c4c83836e 0x14547d88b450c76) (w 0x190444f883d1913 0x153c08480eb0942 0x17144e047858f0a 0x356e1e284a49383)) (q (w 0x35f602f83e1071d 0x395e3c286b11449 0x16a41aa86150cf5 0x3bce31986371332) (w 0x3bf677984d11351 0x894320883d0a2a 0x3c062e2854f0942 0x3bcc3f881bd0131))) (q (q (w 0x153c26889a919e6 0x227a04cc5150b8a 0x3ac7808ef38c82 0x2ed41bd87ba9e03) (w 0x1eee2368d4d1ba2 0x3f1a558c0f51561 0xd5407a8f1b0066 0x18cc31d8b45151e)) (q (w 0x1284268849f0932 0x21c40db85150a9e 0x3ac320883d1166 0x2a3e7808ef30a46) (w 0x395a3ddc5230f75 0x1e160848785151e 0x3ad433c85ef05a5 0x395e0ec8436951f)))) (q (q (q (w 0x387a405c3611015 0x5fc734891b0702 0x7642684eb586c2 0x18cc24e89a91d6a) (w 0xd8428a8dc70cf2 0x1284320889f107a 0x3ad63c2810901d6 0x3bce06186e90f4d)) (q (w 0x1e163c286b31d69 0x141c77a85071d85 0x3ad45e58fb09d6b 0x1e1443b84a10a0e) (w 0x156c4538a369797 0x6dc29189c10f3a 0x289c2f58674914f 0x28dc07a84e70846))) (q (q (w 0x24844a4897b094e 0x229c80287c70f9e 0x2204291888910ee 0x32243c288791796) (w 0x1e1443b84a11796 0x289e07e8faa914f 0x306c5e5c0fd1af9 0x28dc72486ef08da)) (q (w 0x148c331879d0ab6 0x3ab2644c0e9036e 0x5742118ba104de 0x129c51b80f501fa) (w 0x1f443e7875d12f6 0x322449089c1200a 0x21dc43d88850212 0x229c58b85231112))))) (q (q (q (q (w 0x3bf20aec78510f2 0x1ac425082250b8a 0x2ac46f949c18a2a 0x21bc1b88dff0456) (w 0x1f1c3ae89211292 0x270442e90050fa2 0x148c0ae882b0a2a 0x198c43c88a7162e)) (q (w 0x1e144448877110a 0x21be2e28daa82bb 0x11b460d48a79fce 0x156c37784a701fa) (w 0x3a40d585591c92 0x232c43d88850cc6 0x2e5c35749c18746 0x20ac1b085150cf2))) (q (q (w 0x229c44088cb1382 0x1f1c3e7892112f6 0xe8c359886f200a 0x1e14444887702ba) (w 0x122453e415d8212 0x37ca357c5150cae 0x3d6c7e6478581fe 0x23b42878ef490df)) (q (w 0x26e43a68a210f0a 0x190441e88b30a2a 0x1f1a287c0ff01d6 0x83400448a79b9e) (w 0x141c1698cfc841b 0x1d3451087851102 0x171418685731e4e 0xb4e1bc80ff0942)))) (q (q (q (w 0xde416988a72009 0x424287888910f2 0x1ad454742d382ba 0x322a287c51506c2) (w 0x148c07f867f127e 0x4d45468f34914f 0x395401c803d119e 0xdfc0df8ac50db6)) (q (w 0x3fc4eb86f9114e 0x23b42918307000a 0x1634250823b0a1e 0x395a287c51506c2) (w 0x3b9236dc3610d6a 0x6fc40183b5059a 0x3fc453837114a6 0x145436d88ed06c2))) (q (q (w 0x23b429189d90df2 0x145428788710db6 0xb4c07f8641107a 0x39c07680eb02ba) (w 0x69c3f7450f8212 0xd3c09a8b811762 0x20ac21b807106be 0x1ad428386db039a)) (q (w 0x3fc5a5443790ba 0x220236dc9210746 0x1f1c38186db086e 0x22244bc90050fa2) (w 0x57407f82d30a1e 0xb4e2918a7682bb 0x92a21bc5cf02b9 0x300c0ae450f8d42))))))))) (q (q (q (q (q (q (q (q (w 0x6cc6f3415d886e 0x1a861ba8c5a886f 0x300a36dc3af0756 0x101a453c6ab1b66) (w 0x195438c493f975a 0x2bc1cf82b48e33 0x3b9430582210592 0x1a6438c42c9837a)) (q (w 0x574320890b107a 0x143a084c10901d6 0x422287c75d0e4e 0x32c409a4109909a) (w 0x1c662a58e3a8c17 0x152c4bcc5111bd5 0x36dc6678d4f0a86 0x223432a8699108a))) (q (q (w 0x25e20aec10902ba 0x1bac078484589fe 0x3c600e80e10d82 0x3052375c1bd1dc9) (w 0x25e6724855b0dde 0x129a4dec15d1379 0x24947d049c19b86 0x26f24ecc3790a46)) (q (w 0x132c6fb48a7914e 0x28de03f8f30937b 0x220253bc843160d 0xf1c5004a8f944a) (w 0x4c00780150796 0x15c442189c708fa 0x15c635884cb0a0e 0x28064538843838e)))) (q (q (q (w 0x2892558c73318b1 0x28044404a259402 0x16fc1fa4a01944a 0x28064538a01144b) (w 0x3de258bc5c919ad 0x83c36b4815902a 0x2d2e075882c8daf 0x2e5e2f185bd1b3d)) (q (w 0x2eb6403847b0c55 0x682601c4730ff9 0x2bc803819913da 0x9b42a18d9493db) (w 0xd6c1af834f1bd6 0x332c62083911bae 0xedc50a8954982b 0xd6c5aa8f830c6a))) (q (q (w 0x316660a888d1883 0x32445ee83971bad 0x32267e488f6872f 0x1c62645c06d1005) (w 0xf2c24e47198c06 0x2c1c00a800f0026 0xe7c6a745ed8bda 0x3c8c09b439f8caa)) (q (w 0x1d063a081369923 0x1022658c33d01d6 0x195c5834a8b9516 0x2c1a66bc9351e2e) (w 0x34e42ff8495126e 0x24de7e885e31a92 0x353e07f86971c51 0x18aa6bec06d100d))))) (q (q (q (q (w 0x11dc7898dab88c6 0x2e146558f2c9b87 0x14bc6db434f869e 0x141c5de8b3c9bef) (w 0x38a62a58d949bff 0x18ac71dc47b0ff5 0x189272ac2b70582 0x2c1c23b8607164a)) (q (w 0x38ac5ea8633093a 0x24d432b85e30872 0x2e1479d44398a0e 0x395e1c88dd6964b) (w 0x398627f85111cc1 0x3c9c77088c504d9 0x172c2f186310cb2 0x3ad60d38de6918b))) (q (q (w 0x231649a88c519ad 0x83c36c4ec38a0e 0x8b41f785ae9dcb 0x2f9c2d6460d8c1a) (w 0x249c09a82070df2 0x38ac5ea4be781fe 0x3bd62db8fca97ab 0x3bf66eb8e291f15)) (q (w 0xaa780c5431dad 0x3c5e1308f1385a2 0x3c8e41c81ab1039 0x25e4487829b19b9) (w 0x6c408186891d0e 0x2b6c4148cb906f2 0x2484250886d10ea 0x1f3c4bd87c71292)))) (q (q (q (w 0x337677c8e649973 0x3cc623784f10ab9 0xddc79ac2b90759 0x1bc5554cdd99ba) (w 0x234e1ba88d29557 0x332c4b18eeb1dad 0x3bac6ca83969daf 0x332c32a8ed709fe)) (q (w 0xaa1cbc2f5182a 0x38a47db4ed78162 0x3c02775c6551bae 0x332c7758e811fd2) (w 0x2702780c87510ba 0xdec79a49c18ea6 0x21d43208c149e6b 0xd6c6924f3990c2))) (q (q (w 0x3e0c7c04f3b9322 0x21742d8835b12ce 0x1e843e486410c8e 0x34927a0c5e30ab2) (w 0x3d040d5880d16b2 0x3ce42918f3b09ce 0x178c4308dc71052 0x21e460a888c96b3)) (q (w 0x316445b4c158c82 0x305660a82f5072e 0xf3c31588d71ed1 0xd6c5cb849d1956) (w 0x196431989910bc6 0x11ec5834d25926a 0x1fcc168849d0c56 0x11cc3f94dc7835e)))))) (q (q (q (q (q (w 0x156c235862b05a2 0x21e45ea828d1b8e 0x1a0c2f986411a4a 0x24d44c886330cae) (w 0x252460a85230bc6 0x1f3c4bd87730f8e 0xa240154d258c8e 0xd3c6f5402b819a)) (q (w 0x3e0c3154dc786b6 0x178c6e386830be6 0x9b279cc51109fe 0x2d543d78635142a) (w 0x1fcc0588f17141a 0x21e44178bdd035e 0x69423586411e72 0x13fc28885590aae))) (q (q (w 0x25ec69284e70a2a 0x191c3e387cf1292 0x2d642dc8c150a46 0x1fa473681a0942b) (w 0x2d6622d845708f6 0x310c15b82c11759 0x127458386070b72 0x22345ea85d70362)) (q (w 0x2ef42f1866312ba 0xccc49a86570c66 0x373431545d79322 0x310c3e782b712f6) (w 0x3e5468b495d8c8e 0x6c4303895d0b62 0x2f5424e8829160e 0x18c42f1885d183e)))) (q (q (q (w 0xccc49a86570c66 0x19042eb85231322 0x220c2da8ebc975b 0x175c2918991172e) (w 0x2f525d6cbad0c82 0x20b44048e6d16e2 0x17cc4ae81b70362 0x1f1c4a486831306)) (q (w 0x3e525eec5230c8e 0x16c468b8bd50bfe 0x12741eb8b0717ba 0x19042eb8bad183e) (w 0x18c431986570666 0x175e2f189351322 0x221c15b83710ac5 0x180c44185b51886))) (q (q (w 0x178c4468deb172e 0x21544ae45638666 0x160c30285b1110e 0x3c00a83cd141a) (w 0x178c5838be10026 0x181c50648558666 0x25ec525862a92bb 0x191c62187cf056e)) (q (w 0x266c2d68fd89497 0x283415282a308aa 0x292c2d886270c4a 0x178c2b1885512ba) (w 0xccc28884ff09ce 0xa962eb86411e02 0x21044158eeb1e05 0x264a2b1c5150362))))) (q (q (q (q (w 0x15642ae851d08de 0x1f3c1a0833712f6 0x235448286471496 0x9b414786070b72) (w 0x2234181844503fe 0x18d443a884117c2 0xa945aa87af1302 0x145427385e30ac6)) (q (w 0x19042eb851109fe 0x16c47c08682854b 0xadc4a487c90c8e 0x15645a3879d0f42) (w 0xb4401545638a46 0x315c50680b708f6 0x6c40dc882b1e06 0x198c1998563034a))) (q (q (w 0x158e288851509ce 0x2abc1ec85a71a2d 0x17cc3e486470b62 0x148c2ac89670f42) (w 0x7fc78b826c90ab 0x315c181847b0162 0x6c40dc882b1e06 0x18c431a8855034a)) (q (w 0xa942b18b550f5e 0x139c28a85110c82 0x178c3318a150bae 0x19146208a8e854b) (w 0x3bac8044563854a 0x175e1528bbd1cc2 0x1fea4aec2d104d9 0x6a41b88b59199a)))) (q (q (q (w 0x25ac1d481a5035a 0x1f443ae8e55075e 0x2c1c30385b90c8e 0x127441b843b07ae) (w 0x220460f8e2b141a 0x24d431986570c82 0x158c45588690bc6 0xccc15285d711e2)) (q (w 0x1fec23d8f169303 0x1d741d781a5035a 0x2dc2dc86470fa2 0x402450686071caa) (w 0x14542888e61106e 0x21a42f183331302 0x260615285631156 0xc7250ac5b910d1))) (q (q (w 0xdc41bc88971e12 0x1fec23d8f129497 0x292c1d681a5035a 0x39541228207016e) (w 0x1f44303875d0e4e 0x80c0ff864704da 0x1904440830303d2 0x14447308837142a)) (q (w 0x1ebc4c886350a2a 0x175c478898116aa 0xa9443485631156 0x6bc3f442a58bc6) (w 0xa347a345639012 0x541e688ea8baf 0x13fc009800f160e 0xe7c34848eb8a22))))))) (q (q (q (q (q (q (w 0x1bbc6168776873f 0x1f3c4a4897b1c92 0x191c15e8ead0f8e 0x26062918c43110e) (w 0x353250ac1131435 0x30b4525cff7176e 0x2b6c3778e490ab6 0x218c250869910ea)) (q (w 0x24843e8870310da 0x1f3c4bd87c71292 0x6c0b24a8f8362 0x1c3c38180e9026e) (w 0x4c23d80ce8037 0x53c3bf809500ea 0x5e4546817f158a 0x1cd639a84f8955f))) (q (q (w 0x231a5acc0750275 0x10c3694bad80ca 0x3aac6ad87d10e9e 0x2eda021c7c71242) (w 0x19455f4bb780ca 0x2f764a48c2c957f 0x30563e7897b0f8e 0x3c5a620cc211209)) (q (w 0xb441964d25815e 0x3cd43778c729b9b 0xd043ae894912f6 0x1f443e387cf182a) (w 0x6c429186471302 0x1f8c4fc878e9303 0x156c61684471c57 0x25241354c2d8a46)))) (q (q (q (w 0x148c616879d1242 0x1d4c15e8a5684d7 0x9ac7f787bb121e 0x156c4a487d10e4e) (w 0x3e40db87cf12f6 0x1f1c4908523094e 0xaf41d747538c8e 0x1acc43047bb8682)) (q (w 0x39562a782a5185b 0x3e7434185f30c51 0x3bae2f185bd0ae6 0x153c15286b31fe9) (w 0x3c4e2918d129e03 0xc242534f39984a 0x363c0218069048e 0x1f1c49087d10e4e))) (q (q (w 0x2832021c5230c8e 0x10c60c89ab18be 0x16f42b98d3303d2 0x103c7808f39115a) (w 0x178c3e38e550dde 0x305435988af183a 0x153c1528663184a 0x10e32387cf12f6)) (q (w 0x18a472e82d118f1 0x1fcc45685bd1a66 0x37442f98473121e 0x2484021882f10b2) (w 0x30742f187c71292 0x139c60a86b3115e 0x148c2ad846b0ab2 0x153c1528663184a))))) (q (q (q (q (w 0x10e32387cf12f6 0x3056341829f0bf5 0x392460ec5231849 0x1f3c4bd80430cc6) (w 0x16e42a782a50c8e 0x1acc15240439caa 0x16409d4f018a9e 0x1f3c3b981a50816)) (q (w 0xc246c74f398c8e 0x91c1038fe1111e 0x7a41e78f3907fa 0x16f42b98d330b06) (w 0x243c25388ad01ea 0x24843e88727094a 0x178c61286470f8e 0x10c2a782a50cc6))) (q (q (w 0x1d82184cf011caa 0x30741844e558d82 0xc262a782a50cc6 0x384c1b38f911831) (w 0x16f42b988a713ae 0x148c2f1890f115a 0x204c4908663184a 0x3c044098a9b0a2a)) (q (w 0x10c2a782a50612 0x220a021c6470f8e 0x16e443043098c82 0x34ca021c0431e02) (w 0x28547754c1983d2 0x21d442f890f10d6 0x1f1c4a489211972 0x3e1a60ec12b01c2)))) (q (q (q (w 0x367c72e867b0cae 0x160c50a8d9b07a6 0x23ec2de85731a66 0x260466e8d131146) (w 0x31042f18777183a 0x13ac235846d177a 0x1d7402185590ab6 0x3843e389490fa2)) (q (w 0x25ec798815b0256 0x23fa60ec6470f9e 0x33744518a150c82 0x2ef456d89050eee) (w 0x307429185210a3a 0x1d7402184a10cc6 0x3cc409580e10fa2 0x307632387cf12f6))) (q (q (w 0x221c1d682b91df1 0x228c08981a106e2 0x1ddc05881c319ba 0x2b6c4828be1100e) (w 0x146c291851d0d32 0x15742ac847308da 0x307427384ff0a22 0x153c15284a11e62)) (q (w 0x25ec3e8875d0086 0x4ac07086470f9e 0x14742758558983b 0x153c34c82a4984b) (w 0x3bac17a8eec9973 0x366e43a886b1306 0x23ec37585bd1b99 0x37362f18841100e)))))) (q (q (q (q (q (w 0x295c15e82791885 0x243c1fe8d9b1b9a 0x1c9c239846d094a 0x252460e89210fa2) (w 0x10c2ac84e70f8e 0x1f3c4bd855b08d6 0x1e6a13cccb90c8e 0x2bc67380cf00ea)) (q (w 0x11cc40386eb05a2 0x3732775c1bb08d6 0x100c40383df08f6 0x3aa42168be100de) (w 0x3bac2ae8735084a 0x6ec3578515055e 0x147456d8841120a 0x9e428d85230a42))) (q (q (w 0x1dcc25086631972 0x38432387cf12f6 0x353213ccc1d0256 0x203260ec46d176e) (w 0x30744134a8f951e 0x1a646208a8f1302 0x30944a487d10e06 0x1f3c4bd8e490ab6)) (q (w 0x191c3e389211ab6 0x10c13c854f054a 0x103c46381349303 0x24147988071176e) (w 0x1a6454788d5104e 0x25ec61287d10e06 0x260429085230f9e 0x191c13c854f054a)))) (q (q (q (w 0x8bc2d649818086 0x1dfc4358a8f8b7a 0x12842688313121e 0x3d41ec8ae30a9e) (w 0x374425384a50be6 0x9ac3c2885910be 0x2034414869910ea 0xa94322866310da)) (q (w 0x24846ad89490a9e 0xcbc39a4c1d89ce 0x25ec724855b0cc6 0x31044908d5b0f9e) (w 0xcbe32387c71292 0x17cc4088a8f0f89 0x260c5428313103a 0x209c404890f1ba2))) (q (q (w 0xf1a547c9491242 0x2a141898b070c1a 0x210424f86eb0ae6 0x243c3a9880711f6) (w 0x356c724855b08e6 0x1f3c4bd855909ce 0x1f1c49089491882 0x18cc6ec47538c8e)) (q (w 0x2a3a65cc3671352 0x191425084d10ea6 0xf6426984e70a9e 0x25ec2ac832f094a) (w 0x191c3e389210f9e 0x153c1528c1d0d32 0x1f1c724898104f2 0x25ec2ad80430ab2))))) (q (q (q (q (w 0x2b6a197c6470f9e 0x153c15284a10d32 0x324c24f4753865e 0x134403881350946) (w 0x1c0c2a786450942 0x191c3e787730fa2 0x210428a8523104e 0xcbc3a985230d32)) (q (w 0x153c15282791302 0x2e5c487886a84f3 0x24841688aaf06ce 0x2bc0d286470f8e) (w 0x6c441485150dd6 0x10c13c81b90fda 0x128e7378734865f 0x34c7f0822f002d))) (q (q (w 0x160c082882d07ae 0x20e42de85731fb6 0x4161ef87c71082 0x129a3a9c2d113d9) (w 0x10b42058059147e 0x248433185570946 0x6943e7897b0ee6 0x9e40db80e10362)) (q (w 0xa9434c8c410086 0x191c3e389490a9e 0x20e460c824a8947 0x316c25283df07fa) (w 0x1f4439388411846 0x1f1c4a48c411242 0x3f4c46f49818c8e 0x300c375828f0bf6)))) (q (q (q (w 0x92412581e91a66 0xff46e68c2318b6 0x178c3e8872707be 0x191c3e389491882) (w 0x1efc237846d08d6 0x11bc3bb8981094a 0x6c449084a308da 0x9e40db80e10372)) (q (w 0x31042f1832f0086 0x25242a782a50d32 0x92a251c6470f8e 0x295c03483a503da) (w 0x1c9c42081050d0e 0x6c40db89490fa2 0x248448784a5081a 0x2f82082c6470f8e))) (q (q (w 0x3734403848108f6 0x22644ee88d68f7f 0x86c12281e91a66 0x17ec0f587c10e3a) (w 0x295c1bd83a51382 0x41434386831306 0x25243e886dd0e4e 0x243c20685e3036e)) (q (w 0x248425284a70082 0x1efc082c6470f8e 0x248425184d3121e 0x6e40d886470f8e) (w 0x1a64197804304f2 0x26021d2c54f054a 0x111423781050eee 0x145478185571082)))))))) (q (q (q (q (q (q (q (w 0x1f3c4bd83a509ce 0x9e40db80e10362 0x31042f1832f0086 0x25242a782a50d32) (w 0x2072082c6470f8e 0x12246d8890f0c1a 0x127c24c83d30c6e 0x145418987c50dd6)) (q (w 0x191425084d1150a 0x191c3e389210a9e 0x6c440481b90fd2 0x10c13c8105036e) (w 0x391c3108582820b 0x100c02c83cf019e 0xf7c05782d10812 0x1abc28a87bf0dd6))) (q (q (w 0x1a642f18841100e 0x4142a985230a36 0x9e40d281b10372 0x10c32387cf0ee6) (w 0x217a082c54f054a 0x28345a28601086a 0x34cc1998d9f05f6 0x9b213cc5e30ae6)) (q (w 0x11ec2ff8f171cba 0x196432b8b070162 0x34cc0e182790cf6 0x178c2b9858307a6) (w 0x217c736842284f3 0x1f248028e1313b2 0xcbe2b9879d0f42 0x139c23982790fd9)))) (q (q (q (w 0xf5c19785590ab6 0x16c468b85730b06 0x1a6443a85e3020a 0x20a40d8854f054a) (w 0x9e608285b90086 0xfec25289fb1b35 0x2aba1d2c55b08d6 0x2bc1688ea706ce)) (q (w 0x6e43f686eb04c2 0x21d476a832f074a 0x153c15286990086 0x160c1eb858d02b6) (w 0x9e428a8d170ae6 0x16e408285b10bc6 0x13c460d4279820a 0x24f407e885509d6))) (q (q (w 0xffc68b80e90ae6 0x9ac43688630dbe 0x3ba47ee432f836e 0x20a41978874874b) (w 0x4140218663101a 0x153c152869904f2 0x229a021c1050b72 0x128468b84d11972)) (q (w 0x153c2f180430c8a 0x2b6a021c279020a 0x41402186990b72 0x10e2a782a50942) (w 0x3be2082c6b318b1 0x44c0a9427997e2 0x54a197c82d0fd6 0x1acc27043ff9dba))))) (q (q (q (q (w 0x178c7a58ff5081b 0x25ec2ad846b0b96 0x10d632380430f9e 0x1f843a580b10c21) (w 0x24a431481c30102 0x19043f7888d05c6 0x172c2f18f4b177a 0x11cc27384350c8e)) (q (w 0x10c2ad855908d6 0x10d632387cf12f6 0x10c251c6b31bc5 0x13860218f4b1fea) (w 0x23ea2fdc4350362 0xf641ef86191b52 0x1d2c23d8e2719ae 0x204375826104ce))) (q (q (w 0x172c5de8841100e 0xb8c34c862c8c33 0x315c420847b0c06 0x198c30c85151e06) (w 0x363c78e46198b96 0x6e430c83790c82 0x10c2e58f4b09c2 0x17ec32387c71242)) (q (w 0x2a6221ac435034a 0x20ac41c80810b82 0x313c44144e18fd6 0x1284487864110ee) (w 0x3d2c32387c71242 0x1fc221ac4350086 0xdc45f443ff87fe 0x128c43c45fb876a)))) (q (q (q (w 0xf436546199e96 0xec44ce888c807b 0x1d2e15b862e8dbf 0xccc2ae8d991885) (w 0x2ef434c8b5509ce 0xf423dfc5e30caa 0x1f862048403003e 0x1efc42accef0c8d)) (q (w 0x3d2c30c888d0f7f 0x3dc477b46198b96 0x183c1eb83c707e6 0x36447ea8a0f1c82) (w 0x22dc0fd88c90caa 0x190430c48df90f2 0x186621a85230086 0x285a3dfc5cb0f7d))) (q (q (w 0x2614362493d9722 0x102400f80730dc2 0x3841ef8eb30806 0x1fbc1648882803f) (w 0x7c27085151d9e 0x1f1c3e789210ee6 0x237c0d881b90c8e 0x153c25086410dbe)) (q (w 0x146c09580430476 0x10d430c85530a46 0x34b40d88840803f 0x190436f888d116e) (w 0x148c021854f003e 0x223200fc619086a 0x34b41ff80739dce 0x6c40dc832f0a2a)))))) (q (q (q (q (q (w 0x7c32086df127a 0x4ac021854f0c32 0x7e21a85230a36 0xcbe07680e70da5) (w 0xffe2ad83fd0955 0x10d645789a11109 0x1b2c7988e7707fd 0x1fca1ffc01d01ca)) (q (w 0x139c456882f0592 0xff4465855d1342 0x3aac2548e2100da 0x3a7421a83ff0012) (w 0x140988135003a 0x1faa164c0ff060e 0x1a746a383bb05be 0x24c44d444358722))) (q (q (w 0x20bc43c84a989a2 0x6ac0da85d7086a 0x24844bd82c9034a 0x1f1c3e7874f0e06) (w 0x190421e86470fa2 0x153c32284a10cc6 0xb2633f801f0086 0x12a221ac6991f7d)) (q (w 0x10a21ec80906ce 0x203a254c2c90f7e 0x12a40db81b1087a 0x191425082c90c82) (w 0xb2600f80430a9e 0x203a21ec2df0bf5 0x204c02186411bde 0x246459e44a9803e)))) (q (q (q (w 0x241445b83ff1082 0x4d474e84a70a46 0x1c0c490897b0262 0x1f443e387cf0e9e) (w 0x10c25480ff0c8e 0x12a61648307000a 0xd6c696843d0ac5 0x191c3e38641101e)) (q (w 0x204c25481a50086 0x7c16488270a46 0x191c5f987c6887b 0x1acc70f44e1887a) (w 0xd8428a8dc506e2 0x148c45b8841100e 0x191c3e8874f09c2 0x69421e81ab036a))) (q (q (w 0x207221ec2c90952 0x1a2425285951252 0x209c29183791d0e 0x252449082c90086) (w 0x7c21e86470f8e 0x13864908e208953 0x16b439784251f0d 0x23ec00185c50e2e)) (q (w 0x359c10383d909c2 0x1abc32080091c6a 0x210428d85210a3a 0x3a7400e83ff094e) (w 0x35fc3c28135120a 0x25ec25481b701fe 0x1f3c3a787031242 0x10f432387d10f8e))))) (q (q (q (q (w 0x8ec18380050592 0x33a450640038086 0x3b64164c2e906ca 0x3c2c00f8ffe87ff) (w 0x7c40880430cc6 0x3af4184443d8006 0x21da254c01f114e 0x146c001864100e6)) (q (w 0x223a039c4a90a46 0x1cc3df83ff1342 0x2832254c0430006 0xccc6418371137e) (w 0x2f445d744e19db2 0x302c44745638d3a 0x302c45145638ac6 0x1efc2b1c51b0ac6))) (q (q (w 0xc02180730a46 0x4744db45fb9d7a 0x228c5ce84e10c33 0x3af429185630bf6) (w 0x1cc21e80030086 0x9ac6128a4a89c3 0x1f1c49087d10e06 0x1f3c4bd8e490ab6)) (q (w 0x26460f426b8c8e 0x1914250826b105a 0x226c039801f0086 0x1f3c4bd84e11132) (w 0xc25488a30c8e 0x3a5c451401f887a 0x148c270889900e6 0x258200fc003003e)))) (q (q (q (w 0x9ac47d40998592 0x2d2407a8efb1072 0x1f1c4a480991882 0x1f3c4bd855909ce) (w 0x34b4270843d0c8e 0x2660218073003e 0xffc47d86191df5 0x7c5ce80990a46)) (q (w 0x7e27080730086 0x191c77d87450f8d 0x7c1e280051182 0x7e021807309c2) (w 0x1ef416a89550769 0x14545468ac505be 0x223c416889d0fe2 0x6dc0d280030086))) (q (q (w 0x10f400f81b50356 0x1cc14689aa8007 0x7c0db81ab0006 0x7e2d98003887a) (w 0x10c25188a71039 0xc22039cff5003e 0x4ac0ae8099803e 0x36641d7407380e6)) (q (w 0x2d5427383330aba 0x1a6432a85e3177a 0x1f3c4bd87d10eba 0x10c126830884d7) (w 0xfec3c7428d803e 0x1e743f1855b13f2 0x220c29189d91306 0x16c43208877111a))))))) (q (q (q (w 0x7c14680730006 0xa3634c839680e7 0x3ee4409835b16bd 0x281a164cf4b03f6) (w 0x23ac797860308ae 0x19540fd8bbd16aa 0x10a184c0430d32 0x22b21cbc0730592)) (q (w 0x10042ad43c59bde 0x275c37c879d026a 0xfee07f80030a46 0xbd41fd8105116d) (w 0x4146f7888e820b 0x1cc021828d072e 0xa367a5881c820b 0x7c03980431e9a))) (q (q (w 0xc2442d88fa872f 0xc260218f4d01fe 0xe5c1848f4d1131 0x1cc021801f020a) (w 0x26400f83c480e7 0x16cc44c41058086 0x1acc4e883be8613 0x6942d88ff505c2)) (w 0x10c00180730592 0x3d340ae42c9820a 0x10c08282c90256 0x20b))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1139477233158332503),(2,1491011),(3,1697914238821498888),(4,19949194611137382822494212),(7,119860593524869),(9,119860593524871),(10,119860593524883),(11,702641815212294172),(13,130868433726703586047631365),(15,1139477233091223639),(21,515044718533180521813973803150),(30,14647012053542475210756),(33,1139503072822435927),(34,999919528296767638),(45,10330320810210796642311),(48,10920940892388331929607),(57,9334872222956178300960),(68,92369178460297),(69,1139547609687818408),(76,9335088428175495798871),(81,130302598054029),(86,8302025731202339807386),(90,8191286701821307068551),(108,14765711513),(111,14497235149),(112,548888),(120,1033125766064871907334),(130,9334872222956178300992),(131,8120721449),(132,76473081297118850762317849),(134,36573843402994766131363857),(169,92919001432209),(175,1720444884026400827),(176,15839584452),(183,2398355985748178763798),(185,140204444549313),(192,7231862353554427674757),(194,1004423675800428684),(238,140204713124056),(242,2576128490155799620174094440783916),(243,136904097587350),(245,11363487112520941248532),(248,1315079681447600132),(256,1121523314164293729),(262,1338775222962880103470760982626308),(267,59485062437010571816014483202435497988),(268,10847144907794660253702),(269,10847144912193109417990),(275,9445746397716005118112),(286,140204712927415),(287,69521425955105635693084806),(288,14765719699),(289,8194826372417464354146006098804744),(294,140204712976553),(295,11806353092076256960529),(303,307041168527758110209454997532),(306,38387195238940657437827097),(308,1012738319093439244299231444996),(309,113950667477694647171031072),(310,12483674284),(316,8195039304452594787686918367092765),(320,115461677083684206663426110),(326,9335088428728472879128),(331,10847144917140509089798),(332,170427993677839),(336,128452426897000134244352014),(338,9445872499601592754263),(343,8191345248616529993875),(351,11806208974138261053457),(355,1860056471602651158),(361,15200689127221835259936),(362,779215654804922503),(371,6004321182859828938078344638955526),(377,628949710622483078592865738907),(379,1338760365869130634451910846971913),(382,13909313428480787251208),(388,1035927977974374454),(393,14765719685),(406,8707908164912011411631),(407,15089733919008555704326),(420,8191210140627239051399),(422,106115557081245),(423,77380587570801439376154813),(426,139100905914525),(438,9298023808193998979227),(448,106115691372716),(450,140200686117036),(455,28412966809682178847457288),(458,140200551833772),(461,9298023808193663434908),(463,9445881522749269852380),(466,124806852083862),(467,10957658747848140128288),(472,1008912431551160473),(480,80273342496835),(483,108311694327940),(484,109411205955716),(485,116008275722372),(486,124804368744580),(488,178125984538628),(498,262474421489161483201370275844),(500,12027736550504854511622),(505,126458200178887),(506,16712007833),(507,126457663250566),(508,126458200121478),(511,1148557005482795177),(518,9335115478366401601705),(519,15053020595190753755202),(521,112709740839044),(523,972895731106242695),(524,113809252466820),(526,126457663250599),(527,120406322233476),(528,138552827387990),(529,127005875339414),(536,1153060607324987597),(538,1148557008100360349),(539,1261043631469543441),(540,140754468741301),(541,108313439338637),(544,122060220588185),(549,1612345848116158543),(551,106397573658627413702639648),(552,140204712902849),(568,12987070831176427241489),(570,262472305868950137102397882384),(572,77379554490089513927573649),(598,28412966809682178847457300),(611,136904701567129),(615,1585320401322909713),(619,140203706269883),(625,999917328870719511),(635,262472305979671133941301526556),(641,1139540462795194525),(645,123709488251015),(646,9445746397714998100125),(647,8782540869556344792471200375939080),(651,9298167939327409668252),(661,311992929939422362203222278210),(696,139103321718937),(698,1153060607928934588),(700,77379812613877415105822880),(712,14765711565),(719,14093884482798926438455),(720,1445708812874547232),(721,8191349768708831756430),(743,16980582569),(744,139103321890973),(747,1139514613868953628),(748,732948758678933967724783665156),(749,945879886450987568304639893526),(750,8560329705973257527431),(752,200118431744044),(758,1139541012618363086),(760,1017926228882333860),(773,29319919473846178935914504),(774,1040455772629491847),(775,140204511453359),(776,1144045712428351662),(780,1144014920800567422),(785,869295345343234198),(805,140754200363233),(816,1144052860663316666),(820,9482765988851745439922),(837,1157563659545428159),(843,1265581320789745686),(848,122106193731489567728869417),(849,16980304077),(854,75264155238783204767309879),(855,139103120875677),(864,1751936540138848260),(865,391851654179504150),(866,1769950938648330244),(867,999917878962176135),(868,1157562005512503348),(869,1787965337157812228),(870,1751958533056086060),(871,1823994134176776196),(872,12101532530699741241369),(873,1842008532686258180),(874,945855437886111891),(875,1860043274644168726),(876,31435871731111196889497625),(877,1000352270494106844473351020576),(878,3547445),(882,3318031),(884,3547409),(885,1139531663682019473),(886,3252501),(887,12987079838376621506589),(888,4685765761687045324832),(889,10920940888539839766533),(890,25994340335139282386731012),(891,1153060608666992819),(894,3449113),(896,3514649),(897,3547417),(898,3318043),(899,3350811),(901,3416349),(903,3547421),(906,3350821),(908,140204713124047),(910,3350823),(912,3449129),(913,3481897),(915,3547433),(916,1769972931565568044),(917,14352044320389790793794),(918,1783483730447679532),(919,14499618272979467206722),(920,1819512527466643500),(921,1842030525603495980),(922,307041169708493860410606764060),(925,1176501089039917271056484411686916),(928,18135842811238431282331656),(929,3449141),(931,1337638912679927846),(932,1400689310483095607),(933,1153051262549884977),(935,3547447),(936,140204712845505),(937,5152286701149666038394332898271368),(942,3547457),(943,3252549),(945,3252551),(946,3285317),(947,3318085),(949,3318109),(951,3449161),(952,3481929),(953,3514697),(955,14942340130748496445506),(956,16712007873),(957,7674552683927042113669),(958,80273342496875),(959,756685010740740136),(960,864771401797632064),(961,12282208403),(962,12618144956902162227225),(963,12282405028),(965,139101174472881),(967,1540300898059345990),(968,67103352950438941372235908),(970,1134987379439861884),(972,29319845686888028388589600),(973,1143994578694602878),(977,11806208974137992675345),(978,963850593599782998),(980,104465887043719),(981,3449191),(982,3481959),(983,140754468438203),(986,4021867631414518071340),(989,11806208965891655467037),(990,819735405523927094),(993,1035908187637710950),(994,684627416702812184),(996,3449209),(997,139103322177746),(1001,1008886589873487968),(1002,810728206269186100),(1004,3416445),(1005,7674638254518985392264),(1007,3137857),(1008,12102523335812707876934),(1018,127006747730084),(1019,657604719426961424),(1024,49183545378064469805294298936626954244),(1029,140754468479133),(1034,1153061709319626945),(1035,8006774240481167679622),(1040,7305658333200229924999),(1048,8560329682331811217544),(1049,1117012568181407864),(1053,2150175607069896720337866884235308),(1057,16980385945),(1058,1139532215585505332),(1059,869298093988085913),(1060,106115422920873),(1061,13208337187765825708079),(1062,16980582631),(1063,77380624464302782478155950),(1064,10330307299411780313096),(1065,140200686035104),(1066,23690420328),(1067,139101979811997),(1068,2515281262251981717995589676318748),(1069,4685909891719199383574),(1074,9150409303414520447096),(1079,633900261816956552704962044024),(1086,17114652870),(1091,4464580475937247166496),(1096,972878136772599943),(1097,210560637919254),(1107,1139537711398584407),(1112,9445881522748464226476),(1117,1135012671361720476),(1119,1153052362061652173),(1121,1148555906575147164),(1122,140754468700329),(1123,15089828501747556081668),(1124,12148088979),(1127,1116972980930379896),(1129,11806488200064876675101),(1131,1035926876180766772),(1146,1216014784571498502),(1151,990890882524741684),(1153,1860056471401144375),(1155,93096733982823850900365332),(1159,188023401332823),(1160,626473226892776309469433274421),(1161,2892057),(1162,29319919527889374464344072),(1163,104465887043734),(1165,108313439240333),(1166,106115020243101),(1167,9408812373322977894598),(1168,3383639),(1169,2810185),(1170,3383607),(1171,18740379517029239962648584),(1173,923346238124040346),(1174,1071984270166614182),(1175,8781695141208057848015),(1177,1153061708313116883),(1178,140754468946140),(1179,1153060609539760225),(1180,141304223498304),(1181,154487692648470),(1183,12102055019727188181000),(1184,16846127320),(1185,1153060608667255000),(1186,120960775692421),(1187,9445881514501254799550),(1188,3383679),(1189,84122774044758),(1190,4685909891718998056985),(1191,75264155684703895750516887),(1192,130304208502836),(1193,1134995625105686592),(1194,12953575596),(1195,1148557007965921468),(1196,1116981226327769152),(1197,1157494381789249600),(1198,102266461061265),(1199,106115557138606),(1200,140204712886460),(1201,1148557007965921461),(1202,29319919505397767626555414),(1203,4685968444013859799072),(1204,38387453493361538668937248),(1205,11806488200064943972400),(1206,77380550740367534090862716),(1207,1153061709118365889),(1208,869298644213735593),(1209,140200014921878),(1210,139103792021700),(1211,3579091739247999762464),(1212,8032705751221024315005588545470493),(1213,3514721),(1214,2892097),(1215,12987070831177568067609),(1217,1720444882952658999),(1219,176475777458214),(1220,7010469897823791005838),(1221,8560081976655388745861),(1222,106115355779241),(1223,999917878961578119),(1224,140754468700348),(1225,262470492037476332793191841836),(1226,12617949331),(1227,1153027620231151785),(1228,1044962122311000230),(1229,1153061706366836926),(1231,16711868569),(1232,1148557006153883817),(1233,1153061707440578750),(1234,17181909207),(1235,972863841443577991),(1236,139102718148765),(1237,12617965749),(1238,1153061709118447799),(1239,105015844151461),(1240,3416373),(1241,999917878962151559),(1242,140200686092433),(1244,1396185707835744278),(1245,11806353092076257116189),(1246,15100993689),(1247,855784546259771542),(1249,999919528296767623),(1250,21542936680),(1251,17181941979),(1252,3383655),(1253,1139541563179540688),(1254,8191327264456335212694),(1255,77380587521269540660576461),(1257,9445881507353825247385),(1258,17114652838),(1259,15237582615368918556697),(1261,3579091739247999451158),(1263,14497235077),(1264,127558517137613),(1265,138548666081304),(1266,120960776290509),(1267,1396185707835744294),(1268,1855518784765788192),(1269,2629929),(1270,42207532655818064223487422742362464392),(1271,4239536171769933726358021428453518),(1272,1017933926403367090),(1273,314467903397302783790098489373),(1274,139102718148813),(1275,176480139853886),(1276,3449175),(1277,3137879),(1278,139102919516317),(1279,227055460081734),(1280,1139537711398125655),(1281,31435650392705809076453384),(1282,31435650401713008331194376),(1284,572008833883758630),(1285,83572547723273),(1286,139100905971886),(1288,3837346153530684653636),(1289,15200680120022714261529),(1290,12282405017),(1292,628940642424331266672850813070),(1293,12282405014),(1294,591805464999363113123472277638),(1295,1724931989905834064),(1296,3514711),(1297,2810167),(1298,16711999641),(1299,10330568516987066195975),(1300,12101532534548031938567),(1301,572008834085085222),(1302,127558515990565),(1303,140204444541135),(1304,1589806406750928928),(1305,29319919527907518889558048),(1306,11806353092076257017881),(1307,9150346253019401756792),(1308,1153052362061512877),(1309,1544788004811014176),(1310,140204444549335),(1312,140204578291884),(1313,31435023104310517017395208),(1314,38388006751547118584070173),(1315,140750441808029),(1316,1261090910939324424),(1318,633894820470041541673359917224),(1319,10920940892388331913241),(1320,67102135271650004267352209),(1321,10330613552982870114321),(1322,1017933926738911410),(1324,32947139699609123953328172),(1325,1071986469256175665),(1326,99517749076101),(1327,103366375415972),(1328,238048428613670),(1329,123709555318980),(1330,103366375415981),(1331,19647258394216945212899336),(1332,1040433780048076967),(1333,8117414171977224265868),(1334,31435650392705808942235656),(1335,12101532525202183102489),(1336,14610298737421724516418),(1337,9298023809293577765020),(1338,103915996954781),(1339,77379554481081215765487776),(1340,1143993478645817425),(1341,141303955308668),(1342,9224371956933029675165),(1343,1148538865957093533),(1344,756695457309204614),(1345,12148162733),(1347,572017632728588375),(1348,1860056469454905382),(1349,31435023104301719850500104),(1350,8117414157133615865989),(1352,19647332181198187853430801),(1353,92368640614409),(1354,1265564827779727392),(1355,29319845686869884097691656),(1357,864776896871931929),(1358,257506036793998641153001570312),(1359,3210048738393241862152),(1360,136904701575337),(1361,105015844151468),(1362,1139534415682830481),(1363,7895855029175781105673),(1364,10330424401798990340103),(1365,10920940901734180749329),(1366,2629913),(1368,33551602663459632861003820),(1369,1261025489527668741),(1370,122060287959190),(1371,990895283725639825),(1372,127558516768901),(1373,1261030437799796758),(1374,16712007895),(1375,10330415394599735599109),(1376,138550679355445),(1377,62870636653085369849487502),(1378,990895282853224595),(1379,117661570228358),(1380,117661570228391),(1381,12987079838376689066064),(1382,141303955308597),(1383,138551350526005),(1384,7674624745369370738828),(1385,8191223664071176011918),(1386,1157563659410440256),(1387,990912327162527901),(1388,14765670533),(1389,9371909852130196578344),(1390,137454121574547),(1391,4685896368825487982624),(1392,97867072192659),(1393,100615851262099),(1394,124258908332187),(1395,12148162693),(1396,140754200363161),(1397,139654889193525),(1398,9482770505096359821365),(1399,11806479192864883712025),(1400,14497276100),(1401,1337586683192967176),(1402,10920940892388331929625),(1403,140204444541154),(1404,9445602264933125587089),(1405,16711950551),(1406,936844940499099784),(1407,1724939137402593318),(1408,17181909217),(1409,16712007905),(1410,16711999713),(1411,14631420101),(1412,77077544414117043620905126),(1413,8302007728900404797638),(1414,1013430327178879174),(1415,65289927250955013417255044),(1416,9150553435095270719608),(1417,869298644079460476),(1418,17181909223),(1419,17114800344),(1420,109413689344135),(1421,8117414164280978440349),(1422,139103322210492),(1423,1337626270846468134),(1424,7969808689242353901701),(1425,1153027620231045280),(1426,1153060607593291950),(1427,140750441906336),(1428,9445746397715736682656),(1429,9445746394417134698656),(1430,9445746394417134690464),(1431,128107601871013),(1432,1071983720075149383),(1433,16711999704),(1434,140754200355032),(1435,139104932864215),(1436,140750441848977),(1437,140750441906321),(1438,139650057355385),(1439,16845865141),(1440,1153027620096893088),(1441,1044962122310148135),(1443,29319919527907518755242016),(1445,6715317434062517510165),(1446,1148517422460141725),(1447,123709958054038),(1448,103366240837765),(1449,9335043388884110278813),(1450,140754468946108),(1451,1044962122310688903),(1452,720660063086321799),(1453,4685936917165254303791),(1454,1153061708313157822),(1455,124807187701924),(1456,15235195044),(1457,15503769766),(1458,12101532540045590077457),(1459,824256598411124871),(1460,17181909208),(1461,139105067139268),(1462,8191210148874247389329),(1463,131403921899695),(1464,100617462079638),(1465,38387453479834795660148768),(1466,9408852906269715611798),(1467,999899734335553686),(1468,1148518522441531542),(1469,8117414159882596360325),(1470,1148524020133961878),(1471,140203236270257),(1472,1153045212618424492),(1473,2097401),(1474,139101174472878),(1475,130857454854342),(1476,118761349783685),(1477,118759538032793),(1478,1153061707239112876),(1479,9298194926832661831741),(1481,1153027619627049120),(1482,138004548583588),(1484,1153061707238981804),(1485,14430011545),(1486,100617462030469),(1487,810733703222796349),(1488,14942159953224739758086),(1489,9445746397716005191887),(1490,116011698274436),(1491,120960775667844),(1492,1153060608666992797),(1493,12101532540045724098568),(1494,123615875086324775648419849),(1495,1153061709319749822),(1496,106115355779217),(1497,14647012062339038109700),(1498,1720444883154198590),(1499,10330361346456203501573),(1500,8782540868951955669640180626825224),(1501,140204713132220),(1502,17114833116),(1503,118209446625427),(1504,118209647976595),(1505,9150454357554480742416),(1506,4685909895569302077472),(1507,1396149973036507155),(1508,106115154460822),(1509,423386195876323335),(1510,13208337187766832390185),(1511,16711876777),(1513,77078171589914098054824056),(1514,1153060607593193646),(1515,14497276037),(1516,1117015317564457080),(1517,1139518469944688692),(1518,15238595941778422620192),(1519,62870636594536924620849285),(1520,1144034165945630846),(1521,1396163717401862163),(1522,76170591772475986719899784),(1523,4827787959666002072814074915397640),(1525,139102650605721),(1526,1117010915222388856),(1527,210015244132399),(1528,1720444882952527919),(1530,9445881489759759892637),(1531,140204712845493),(1532,32038895664264827462058000),(1533,1396185707433091110),(1534,140204713033950),(1535,9445881522746182525024),(1536,9298127387684947132540),(1538,12617949221),(1539,108211847831768195266109472),(1540,869298644079050780),(1542,4464580457792821952520),(1543,1135029716073300092),(1544,9445881511203122577584),(1545,139103322169497),(1546,115465919361872275654164543),(1547,9445881489759759950000),(1549,168797668150216573936684183442075429158916),(1551,140754468380829),(1552,210015244607582),(1553,1720444882952659003),(1554,12986944727088997072925),(1555,4464580457792821968904),(1556,14765711556),(1557,12101532530699875459097),(1558,1157564203729944616),(1559,11806488233050628382752),(1560,810739200848347188),(1561,19949194611138482535448580),(1562,108312969494662),(1563,12101532540045589946385),(1564,76473118397796776538341508),(1565,1148555359436914878),(1566,14765711429),(1567,19932323944),(1569,4464580475937112850464),(1570,968378385771675814),(1571,972895727079120967),(1572,1144020420103487504),(1573,136904097587335),(1574,1153061709319471277),(1575,127007955804329),(1576,547235391754325861582085693575),(1577,932341890627543180),(1578,127008023109777),(1581,14905446628855839596585),(1582,139100368961693),(1583,1044962122311065775),(1584,981902380337037398),(1585,9445602263833748308143),(1586,19647258394221893283684372),(1587,257520847020840731086673985561),(1588,1148548762098712766),(1589,9150287690829337731133),(1590,1950094376940568608),(1591,122060220711062),(1592,544758600885731275451612266504),(1593,519972560299795235629690440237428496515116),(1594,19647332235236435579535368),(1595,1589840494832894014),(1596,9335115471767049961629),(1597,227053312335894),(1598,140202632290476),(1599,31435023095294520595759112),(1600,106115154485405),(1601,36573843402994766265679897),(1602,89464348038150891455676424),(1603,1153027620231151761),(1604,9408979024648782938214),(1605,1116971880478351369),(1606,124809201172684),(1607,1720444884026400823),(1608,31435023104301719850483720),(1609,1477288986652753928),(1610,981897982156251301),(1611,140754602934444),(1612,122408425186410819356295234),(1613,119688342092277903713206338),(1614,16711909591),(1615,1153051262549876912),(1616,4685896380920317272089),(1617,140202162446517),(1618,2040023),(1619,9408965499558397796542),(1620,12987070831177568362525),(1621,12953534641),(1622,999917328870326343),(1623,999917328869679127),(1624,19647000085756718019190792),(1625,29319919473846178935898120),(1626,8523368657784918950023),(1627,176475777458198),(1629,70126220951332925597876358),(1630,38387859353261304466300969),(1631,2576123542324171682469133957726216),(1632,1144052860663341242),(1633,8523395679932774531204),(1634,2941209),(1635,9445881514501724569745),(1636,8117490733720645378193),(1637,140754603188429),(1638,936844940499099788),(1639,140754603163823),(1640,99517749117085),(1641,2039961),(1642,6493974569610130817159),(1644,11474343210751126437896),(1645,139101174423712),(1646,1000352269719158940293994381341),(1647,999917878962176071),(1648,1396172513696210991),(1649,421967749342159459622661945971799740268548),(1650,1724939137402593367),(1651,7674638256168252850309),(1653,1148538315999994054),(1654,140754200223897),(1656,213312571277356),(1657,1585320401456799761),(1658,1040453574143393927),(1659,140204444491992),(1660,756688860172288040),(1661,1139548160517742812),(1662,139104999973084),(1663,139103322177732),(1664,140202632290461),(1665,126457663250569),(1666,140204444418241),(1667,1148518522240155798),(1668,3800466180031243804704),(1669,1697910392141512736),(1670,1148557009173881022),(1671,972865490711093381),(1672,2040024),(1673,227056064118871),(1674,16846127300),(1675,126455112474729),(1676,118757994471559),(1677,9482599337521778466951),(1678,13154820265),(1679,12282404997),(1680,62870636653085369849487496),(1681,14765744324),(1682,7674764365205163180177),(1683,12617949357),(1684,127558516908205),(1685,89464348038143194538647559),(1686,16980025501),(1687,9187550532977523703905),(1688,4685936918816333946912),(1689,15839584420),(1690,2089209),(1691,720660063086321797),(1692,136905037242564),(1693,6457112614906776092808),(1694,824251100920053800),(1695,118761685827734),(1696,2072825),(1697,8486358058452854882472),(1698,732917933985560745725237952520),(1699,140204712665245),(1700,136905171460193),(1701,139104932782273),(1702,56826646987983072070380302455355416580),(1703,38386973832958182852599828),(1704,106115020243117),(1705,15101296855),(1706,154488296628246),(1707,1035925232349929606),(1708,1153060608667295932),(1709,188022797295683),(1710,100617462063261),(1711,972895730301067399),(1712,57128128270896396512624776),(1713,4612122917624860639254),(1714,4685909891719199383577),(1715,1540278906014588953),(1716,7563957791726800871560),(1717,1148517422661345425),(1718,17114800360),(1719,137454457340082),(1720,100617462005910),(1721,136904768757976),(1722,12986944727638283100185),(1723,139103792021668),(1724,96725429056282854917668884),(1725,108314513285254),(1726,1143993478645227529),(1727,10330613566177009647636),(1728,97020134239597841040416776),(1729,17114833071),(1730,12282405033),(1731,257511175429753319072771342344),(1732,1139547059999326328),(1733,100616858050710),(1734,17181909145),(1737,9445872504002324045969),(1738,140754602934447),(1739,1148545463832068262),(1742,123709823795353),(1744,1396172513025007638),(1745,4464580488032411901977),(1746,9335065933273747423377),(1747,12148162621),(1748,71939646596761015184359593),(1749,9445795937860856701104),(1750,8191322758109539254407),(1751,8301967182757513920662),(1752,981897982155882520),(1753,17181909161),(1754,12617949353),(1755,1153061709118496990),(1756,99516138307731),(1757,972895731106570390),(1758,16711950505),(1759,981889732597473426),(1760,31435650392699209456427016),(1761,633901773380081959710890524832),(1763,5192923327529373105489739590901812),(1764,1153060607593291933),(1765,118760209064086),(1767,1860034479021023257),(1769,16711950552),(1770,574474002033395901436303573126),(1771,140754602811582),(1772,1139548160517439645),(1773,1697904892972556313),(1774,1477295583722520584),(1775,24093073512),(1776,1134991228871409788),(1778,1013428676367425686),(1779,1261025489527685137),(1780,38387195238940657437827113),(1781,981897982156111924),(1782,1135026966690889852),(1783,139101174407337),(1784,8560068465856640852101),(1785,1540300898059345942),(1786,1585389678407458848),(1787,9445881521098727366875),(1788,123709554892936),(1789,1139538264174731440),(1790,136903292125337),(1791,1139534412863488121),(1792,4464580457792821968916),(1793,77077802650529023699435670),(1794,16711876801),(1795,4058752127205888016406),(1796,1720444884026662999),(1797,14161453220),(1798,126457663250575),(1799,572023680109625406),(1800,17114800359),(1801,1139538264241643693),(1802,1153027620096835737),(1803,9445746397715736567953),(1804,1540278906014343187),(1805,16980386007),(1806,1477256001304002628),(1808,1540287703248216083),(1809,3468379716618840866835),(1810,104465886945415),(1812,140754602811567),(1813,1724948482781536326),(1814,1540282755445891091),(1815,8560113501852780404871),(1816,9371914347487110922366),(1817,188023401275414),(1819,1315079681783144452),(1820,123708011389064),(1821,1008921229388414992),(1822,139103322169540),(1823,20856405592772658254225414),(1825,1008909682771492918),(1826,14905446628856175190060),(1827,15235514564),(1828,1585320401457225760),(1829,2150175605558518084890695901233196),(1830,119305065381912),(1831,136903760986136),(1832,8560113505701406646407),(1833,8276094660117651752209828521984032),(1834,1463706163987136516),(1835,140754602811585),(1836,1134986279256858705),(1837,1724914395572043808),(1839,14093884489946423287870),(1840,1139533865859792992),(1841,262470492037476332790507159556),(1842,1000352269719158943043713048608),(1843,999917878961954963),(1844,1067474069577007261),(1845,981897982156128310),(1848,188025011888207),(1849,864795044384989340),(1850,8560329705974398263431),(1851,119687567288493311217205314),(1852,127005875363985),(1853,14905446628856040955950),(1854,9187518997881305768086),(1855,9371815288088531288092),(1856,981897982156013608),(1857,1071984270166999175),(1858,1720444883556900943),(1860,2804215883863232135172),(1861,15168020649),(1862,12101960385859286278169),(1863,8486358058453056209064),(1864,2150098845719447346883892655210500),(1865,89464975227449398050234376),(1866,118757994471447),(1868,11363464594522200317977),(1869,1860034478551121945),(1871,262474118076930293647676858374),(1872,176478529241175),(1873,1071984270166999111),(1874,1441256888481579040),(1875,8707908162161353261224),(1876,106397573658627413568126984),(1878,14905541226988472623148),(1879,17614096554156082120668585983862038572),(1880,104465887043737),(1882,1261023840260243473),(1883,972863841443651719),(1884,13154754729),(1885,1117016417612955768),(1887,761194658957279365),(1888,15089914069593136472110),(1889,140754468741289),(1890,2535563670948496279326200072478766),(1891,1148557005885464733),(1892,17114325164),(1893,6198808639032118452264),(1894,5756032705080064180249),(1896,88520954478620),(1897,88520953921552),(1898,756693258352263196),(1899,515045625780947561594479673489),(1900,103366375415977),(1901,6973414252596089569312),(1903,6494042131851214160008),(1904,12483698857),(1905,95669055627419),(1906,31435871731111196889522201),(1908,12819292332),(1911,7305698876042572267655),(1912,981897982155915292),(1913,106690655276233193636855816),(1914,463918594066292761),(1916,14905446628856040898589),(1918,140754602811564),(1919,16980582625),(1922,9297974257601169399932),(1923,6494042136800291659911),(1924,1008906931979452512),(1926,9334912789443322953897),(1927,100617059377302),(1928,1040424433662099591),(1929,1860056472005386327),(1930,141302344679488),(1932,12101532537847171039300),(1933,1116993323036344440),(1935,9408956470916921106552),(1936,7084410011351044702364),(1937,8486204919017993150497),(1938,140754200354985),(1939,1139538264241578153),(1940,1116976830361927800),(1941,1139534415548506272),(1942,9445795929614452129967),(1944,1585320400316006429),(1945,1148554259388268664),(1946,11806488200064071442464),(1947,9150337241971252297848),(1949,77380587498735596383182888),(1950,628940642424331268322118254734),(1951,99517480599709),(1953,103366241140905),(1954,99517480640669),(1956,139103053660188),(1957,139100369002649),(1958,139103724544169),(1959,8560329705972452130985),(1960,7140037130498168189722749154066457),(1961,896316943107244164),(1962,170435509936150),(1963,194070715285591),(1964,1135007721545826428),(1965,9150598490336890814584),(1966,1153052360450637997),(1967,1040432131183337622),(1968,9445746396616225038496),(1969,990912325283455116),(1970,7674777876553801015432),(1971,9150661540731674001528),(1974,990879889488969789),(1975,8560329682332012560534),(1977,1950128462002315286),(1979,9445881522749269852353),(1980,1153061709319626942),(1981,136904700387367),(1982,851279296895164548),(1983,102266125279367),(1985,1153060605781311665),(1987,1076487319165960318),(1993,1153051262549614759),(1995,154485075001366),(1996,77380661434360917910806648),(1997,8264843959344669401113),(1998,8707908162161353302184),(1999,616564265785070720821954068577),(2002,8191178622027588354190),(2003,433311053604868139712348897324),(2004,512560070679870683213390626860),(2006,29319919473864321951539220),(2008,1153060607593136285),(2010,74959046177398833338679416),(2012,139103388999849),(2013,1261043631469527057),(2014,1130507972356915350),(2016,10330469431197724491796),(2017,702645111263600673),(2018,16980582616),(2021,3837386685925653028889),(2022,633900261816956547207403905144),(2023,1445703313302937625),(2024,139104932913368),(2026,139100369043625),(2027,8486511172590022500448),(2030,124807321936022),(2031,9224371956933029675195),(2033,824256599887757462),(2036,1139532215585407016),(2039,544958097047887892),(2040,100067638714422),(2041,8191286718314249896081),(2042,105565196853312),(2044,127558852354181),(2045,25233924137),(2046,1540300898059345987),(2047,98966248038424),(2048,141304223744096),(2049,8301967182756507205777),(2052,123157382897760)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2543894 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10c04c801f0519 0x7e0398105036e 0x36a41ec8e2b1305 0x145463c82670c02) (w 0x1904446882b0a46 0x9342f185731e4e 0x6c400185b10086 0x7c03981051fe2)) (q (w 0x7e021801f1e9a 0x160a039c5b31159 0x2c1c0078013079a 0x271c2188459002a) (w 0xb84359840d0c4e 0x16cc47d41058bc6 0x9362d9888282bb 0x952146c5b31039))) (q (q (w 0xd4c5068ee1043a 0x10c04c81fb1db2 0x313c00f80030b62 0xe00f80430942) (w 0x225c49c8cbd2001 0x239c15288691fae 0x3cec430401f8006 0x2667958b068087)) (q (w 0x195c7fa81cd093a 0x141c2f18cfb0c66 0x3f2c40942c9803e 0x3674430888f115a) (w 0x1ac46ac82c906b6 0x178c67d86331a2e 0x1272164c01f0a0e 0xadc6e18397960e)))) (q (q (q (w 0x1f440d2875d12d6 0xccc1bc8647110e 0x18cc32b86b11ab2 0xefe28385e319f6) (w 0x3fc21e2c3cf14dd 0x7c68b8dff077e 0xf7c53742c98592 0x1ac421c82c8877f)) (q (w 0xc804401f803e 0x3f45db8e628593 0x243c71981a90a4e 0xf3c24f8f511ce2) (w 0x38846158407084e 0x285440d84d100e2 0x1c0c490877312f6 0xf7c3e887c70f9e))) (q (q (w 0x22f432284a10c8e 0x400434c886911d2 0xb2400182a51272 0xebc5d086a087f7) (w 0x1d740d48137110e 0x103632387d10e06 0xfea21ec6cf1df1 0x7c00188e71fae)) (q (w 0x1ac4283804287f7 0x11dc3208dc68947 0x1ac424e83d3160e 0x195c3198b1d0bc6) (w 0x24fa254c50719fa 0x18cc270c3df00e2 0x1dcc7ff84a319fa 0x141c42186470f9e))))) (q (q (q (q (w 0x250a251cd1707f6 0x132c1808cff0b02 0x158e17486b10a0e 0x204a1e2c3df0789) (w 0x10c1ad863309c2 0x1f3c3b98b1d19fa 0x7c25185630c8e 0x345c1fd86b10a0e)) (q (w 0x7c25488ac803f 0x72c3f6401f87f6 0x2c1c2038f2b00da 0x20341ef849d079e) (w 0x33f432b863310d6 0x70441c40438a0e 0x1c45148f2b081a 0x2c1c1e288c111e6))) (q (q (w 0x10c7ff849d079e 0x37fc19986330cae 0x1f3c3b98b1d19fa 0xfec28388430c8e) (w 0x1ac421c801f1a2e 0x72c2b6401f87f6 0xf1646387688087 0x29fa1fdcba11df1)) (q (w 0x48c18e440d8912 0x176c6ed44398452 0x1f443a780ff06f2 0x3f52251c7c71292) (w 0x12a65ce8f09137e 0x12a625483991e19 0x85a270c027080d 0x3b0a10bc3df1c42)))) (q (q (q (w 0x3d2c44045638d62 0xc00f86411036 0x22022edc01f0ac6 0xc45586411bde) (w 0x225c1ef8da28bf7 0xc320888107fe 0x128c254889687ff 0x190444083ff11e2)) (q (w 0x16cc00185fb0c8e 0x1b145d08ab287ff 0xffa251c7170e36 0xffe00f85db0ac6) (w 0xffc4738563003d 0x18e465d401f8006 0x169c56485a887ff 0x19bc1968a0c8953))) (q (q (w 0x176e1bc8dce865b 0x17ee5d08ab30d9d 0x19be00189390549 0x2bc2358e1d018d) (w 0x19ea196ca0d065a 0x1fec0e1832d167e 0xcb643482b70582 0x82610480690879)) (q (w 0xcb4122824b0752 0x7a41e7843b1452 0x384c2c2858317c6 0x40042de85e306f2) (w 0x23a445e801f0ae6 0x1d3c3ae82c9054a 0x1f3c3b987d10e4e 0xc43485b90c8e)))))) (q (q (q (q (q (w 0xf2a196c66f02b6 0x18f456e8b71022e 0x347c174866b141a 0x45e2b988971c86) (w 0xa04562822d0fa5 0x37647688b530406 0x178c1bc8e130b0a 0x45c2b990010b7a)) (q (w 0xc41b8367003e 0x191c3e38949065a 0x45c43485b90cde 0xc00f82a50592) (w 0x914104824a8503 0x18a2104c5b912d6 0x82415b82c11c76 0x7a45f183cf1452))) (q (q (w 0x17fc69983790b06 0x22f42b990010b7a 0x1c9c3a7875d11d2 0x191c3e787730fa2) (w 0x398433688370b72 0x7c08b82810a2a 0x21a433782c9054a 0x34b47cd41178006)) (q (w 0xc40d80ff026a 0xb9c5068c048413 0x3d407e84a31ebe 0x6a47f7813501ca) (w 0x1f4439387030b1a 0xba403885b90c8e 0x37642c0849e848b 0x20dc28a836718ba)))) (q (q (q (w 0xba43348633048a 0x13440388209112e 0x191425081171036 0xa9445e801f0ae6) (w 0x191c3e887030592 0xc43485b90cde 0x45c7a682c8822f 0xf5c2c44117803e)) (q (w 0x7c0018a008413 0x178c7c989988007 0x283435885730b7a 0xe08b8003003e) (w 0x2c7200fc2030411 0xe08b85070006 0x2d5c49682a704ad 0xbac1e38a6904da))) (q (q (w 0x1acc459411785da 0x272410b42098d56 0x1b3439b42179242 0xf9c1c742458586) (w 0x25da02ec0fd00ba 0x3a4463840f09d6 0xa961ba89928503 0x217a153ce790dd5)) (q (w 0x15b2164c87506f2 0x190c48041d783ae 0xcb6573877c85cf 0x22121d4c63f1201) (w 0x347c442443d8c82 0x484094877d0c82 0x2d7a2b6c8dd1136 0x2de40ff863d06ca))))) (q (q (q (q (w 0x221432a848705d2 0x241431f86411202 0x15b646e889b0ada 0x241426081dd05cd) (w 0x221465188dc83bb 0x226c2b688fd03ba 0x12d20eec90511ba 0x10f22b6c487097e)) (q (w 0x1662334c11b122e 0x10f22ccc5d50b66 0x81c336c31905d2 0x21b22ccc11b0b32) (w 0x23cc33682251ff6 0x1f8c3e487ab0b32 0x175433483710d0a 0x267c47e889b0236))) (q (q (w 0x19a62ff8b868b33 0xcb2336c5bf0b4d 0x190c4428c4b05d2 0xea447e84c51cce) (w 0xcb644d88dd1202 0xcb61968e1b11b9 0xea62438b07092d 0xcb646e85370659)) (q (w 0x19be46e81271435 0x16cc4368f4d11e5 0x19bc21e46a18b72 0x49c25c443d9136) (w 0x1b1647e84870982 0x1b7e28d812703cd 0x259a370c6ab126d 0x17542e7808b09ce)))) (q (q (q (w 0xb9e36f888505ce 0x2ec4230845519cd 0x80402a841d0efa 0x2f2418d82f105de) (w 0x1ffc45781270712 0xb9c0d281b5036e 0x19bc21e88fd0d8a 0x166440f832d11d2)) (q (w 0x77644d88dd03ba 0x21ca100c6b711dd 0xb7413642e78c86 0x10f60dc855a865b) (w 0x166625c854707ed 0x17fc2598b19158d 0x19be2d485ab0632 0x16a42d380550461))) (q (q (w 0x2e041a58caa8d8b 0x33f236fcb93164e 0x22a227ec65709fa 0x32bc20447178006) (w 0x1c0c3b981350e8b 0x1d523d5c7d10f9e 0x1efe1bc83ab0bb6 0xc721d0c2b10741)) (q (w 0xd7c33e47c980aa 0x73466d45eb8bd6 0x1ffe7c183b68fd7 0x3a9a44ec45f0c55) (w 0x30a465c585050a 0x2140a2416382c6 0x115400983f691bf 0x1036280840c91d7))))))) (q (q (q (q (q (q (w 0x246630483eb0b4d 0x24a60948121078d 0x7609a801d0261 0x6dc15e83431b0d) (w 0x24c61bc816e925b 0x1e7409a80bb0ab5 0x2ee07f8dcf0df2 0xc4400e803d0269)) (q (w 0x1e9c3a78703178e 0x2ec290840f08e2 0xce415d872d0e66 0x358c1d583ad0686) (w 0x242201ecfcf01fe 0x6244e640bb8c86 0x46c18d82510286 0x38bc02b84af0287))) (q (q (w 0xbbc0cb89af00f2 0x62608d831b0632 0xf240a1807f1061 0xbc4257845d07ee) (w 0xc64177831b135e 0x19b20a1c1890236 0xd7c4aa41898ae6 0x1acc1de8b3b032f)) (q (w 0x1544ea447185ca 0x18ec06f466d90fa 0x80c5b08ab89063 0x24f6192836e926f) (w 0xc2a4a1c4e9081d 0x3d343bf496b8522 0x16cc2dc87950f86 0x1904323863f0faa)))) (q (q (q (w 0x261631f87949303 0x161a4cec9f70755 0x21409d499f8b7e 0x1bc1d3824a936f) (w 0xbbc65543a78582 0x27362398a049383 0x243a4e8c1b30f45 0x35547e049d98a4e)) (q (w 0x257c7a149dd81d6 0x151429f8dea9403 0x283e001887e940f 0x34ca50bc071184d) (w 0x10b478c4a298bc6 0x292e1398c72947f 0x121c08d85990881 0xf7420145998986))) (q (q (w 0x19545dd444b8896 0x11842338e0294af 0xf7c36144678342 0xfdc2b646c3841e) (w 0x29fe28d8cde94df 0x2e0a542c45507ed 0x32647564a8f8d72 0x2abe31f88ce9533)) (q (w 0x127a559c37d0d09 0x14d45a74ac98a12 0x2cee35d8b009633 0x15aa59fc4330ad5) (w 0x14b45374b4589f6 0x49c6834a6f8836 0x2d4e2848d529693 0x12f25afc12714a1))))) (q (q (q (q (w 0x130424d4b79824e 0xba44af82fe9703 0x224e44986869723 0x233a5c9c4bf092d) (w 0x14844c94985930a 0x12725cbc4ef09d2 0x132467b4b9d89ce 0x16241418b1a9777)) (q (w 0x142424e4b1b9cd2 0x2f462658ac89793 0x2d629d81c70169 0x4da5f1c52d0d8d) (w 0x20925f4c1351c7e 0x277c1e64bf38c7e 0x130c25b86c7021e 0x1fc3d249df8c6e))) (q (q (w 0x1f643334c0380f2 0x2cbc1824c058eae 0x1e8e0dc87a29817 0x156c1498373172d) (w 0x2e5e1d783ab0aba 0xbfc31d8c0b0ca1 0x127c2bf86509833 0x19c02f8216983b)) (q (w 0x31062798840842f 0x3102627c1fb1119 0x256e45b895b06b2 0x299c15e8b9714f5) (w 0x2354482855d12b6 0x1c043ad83331216 0x3fc09a87030f4e 0x22dc3bb8e6492b7)))) (q (q (q (w 0x11bc53d86b91ac6 0x1c043ad895b08da 0x239403880ff026a 0x2c5426484c111e2) (w 0x242c46a89051666 0x1e6a4adc8750666 0x3c8419387a915ba 0x2dbc5c88cd104da)) (q (w 0xa0c10185731a92 0x209c4ad88a305f6 0x2c1447847a99216 0x21023d4c90b0f52) (w 0x19440d4857f1592 0x1aee35d84c9116e 0x6dc0d58e7f116d 0x23c435d8b0092b7))) (q (q (w 0x209c48587a912b6 0x1ea62648dd28d77 0x228c50d89370c31 0x23942db83df1dca) (w 0x21d468884c10c92 0x242c35d88fb104e 0x286c573861892b7 0x16dc1ef8ee51146)) (q (w 0x256c4d288e511f6 0x209c48582fb0d76 0x26ac451461990ea 0x23942db83df1dca) (w 0xbfa35dc8750982 0x18044adc26d05d6 0x1dda4d2c1ff1a92 0xf6c1c74ac98a42)))))) (q (q (q (q (q (w 0x13bc2ae4add8a42 0x26944784b0188de 0x209c35d88fb0992 0x182e038860a8d77) (w 0x213a4d2c3eb0cd1 0x213e130827b050e 0x313c30c86bb1a21 0x1866485888d19a6)) (q (w 0x32c235dc7a911e1 0x2bb43274b978352 0x14545754aed8992 0xc3a620cb971082) (w 0x229c5754c4f99b2 0x3166688890a98af 0x391a427c5c9109d 0x213c32485831882))) (q (q (w 0x209c03881e91a72 0x1d744e84287850e 0xefc0de8775100e 0x3e1a427c8270b6e) (w 0x213c47d8d2f029e 0x29ec45b88f1067e 0x1c445b8b971082 0x5fc0be864d104e)) (q (w 0x12542bf857b07a6 0xa0c1428287079e 0x239457682f5040a 0x22dc5cb88410982) (w 0x21d4413807103d2 0x213e6c089d0850f 0x6f4058847b0191 0x23ec2db884f100e)))) (q (q (q (w 0x160c2f2800f1f3e 0x1c424e8e470912 0x31042e483d7104e 0x2e5c42088f1067e) (w 0x22a427c82700e2 0xc4427890d0a2a 0x2bb417a8287005a 0x7a445b8b971082)) (q (w 0x22e43a882700e2 0x754068845b018d 0x213e2f28582850f 0x31067238aed8b92) (w 0x242c62c8a8f0115 0x1162a080448117 0x168623985a10f45 0x22e4858cd30115))) (q (q (w 0x3166290846d12c9 0x85462ecf970269 0x121c5c0421580be 0x47c092879a9947) (w 0x121c01a8b809963 0x22c5668db29703 0x2c1a045c90b0c32 0x7f43cd46198a8e)) (q (w 0x15cc73a88749973 0x335e2d8815d0b72 0x336631f8c131219 0x16e466b8cb910e9) (w 0x335e0fd8b3c9973 0x33a62dc8cdb90ea 0x22a677c08b0c8e 0x70c4034cd999b2))))) (q (q (q (q (w 0x1f3c4bd855d08e6 0x139c09e81a519de 0x126c01a8e310932 0x336447884870986) (w 0x118c26c8c9499ef 0x11ac1ec86290976 0x92c2058407056e 0x1f443e787270ee6)) (q (w 0x12640f4887519de 0x16041e78b2f01be 0x130c24d80351c62 0x33fe67b8059090e) (w 0x4fc40381a51b81 0x139c1e78cff0102 0x126c01a8e310932 0x336447884870986))) (q (q (w 0x2c1a66cccf700b2 0x330c25c84d908ba 0x38c466c815d1987 0x130c24d8499006a) (w 0x330a66cc4870116 0x26945834cc3890e 0x330c06d863d09b6 0xd4243815d1972)) (q (w 0xd46584cb98af6 0x243267bc4870936 0x341e3e58cff8c7e 0x18a403882e310e9) (w 0x12ec1ec845f080e 0x15742ac846b0a36 0x145458388410356 0x30dc40384e709fe)))) (q (q (q (w 0x312435f4d39879e 0x12ea312c6290c4a 0x155a231c45f08c6 0x32a623c403188e) (w 0xacc3c880a5131e 0x140426c826105a2 0x18942318c950c22 0x201c69c8c4708d6)) (q (w 0x1f3c3b9897b186e 0x209c322854f19de 0x16041e780df19b2 0x22c5978cb909ce) (w 0x126401a8cf71986 0x23c2159c4870936 0x22c24382b31a0e 0x118e0388c848567))) (q (q (w 0x17c03380d30d95 0x311e65684068c4b 0x336a624c487079e 0x33644138c4900e2) (w 0x3a644204c498116 0xccc1ad8361111a 0x18f417d8b3c990b 0xadc235862f0cd6)) (q (w 0x22dc0db8c430ab6 0x19ae0f48333190a 0x19ac33d86570c31 0x1f443e786dd12f6) (w 0x3364413848719de 0x15ec25f88f10116 0xacc28d84950b02 0x18660458c4919fe)))))))) (q (q (q (q (q (q (q (w 0x1862071c63501c5 0x33bc3e7877319d2 0x178c67f46198116 0xfc09a466b8116) (w 0x1f34677403f80be 0xc6445146dd8e46 0x1b741238207041e 0x23ec66b887500e2)) (q (w 0x19ac2c181610c72 0x209c30c8ce903d2 0xbca30cc08b19b2 0x66c4aa838903fe) (w 0x2f842a380b10342 0x22dc28a85130a02 0x6d40db8841100e 0x209c24381a50356))) (q (q (w 0xacc25f88f119b2 0x18642bf8c290aee 0x9c06a8e8885e7 0x3fbc6958407026a) (w 0x12f443a83d900e2 0x1564237851b0b96 0x1c9c3b9897b0aba 0x33bc3e887cf0e06)) (q (w 0x209c24381e911aa 0x12fc478808b19b2 0x30a427385b10566 0xace17986190afe) (w 0x23ea179c0710f55 0xace30c85bd0566 0xacc65882031679 0x140400742b38116)))) (q (q (q (w 0xfac58545778a26 0x32c0c380d08c33 0x19ae2828f60830f 0x337236ec48b0935) (w 0x16c16147cd9742 0x1ca4367873901fa 0xebc1d582930e62 0xa4e2dc8a4e80b7)) (q (w 0xacc472800319fd 0xa1421d408b8116 0xabe0dd82ae8567 0xdb60bb836d02fd) (w 0x1ce61da82eb1955 0xf42403c359123a 0x6b41d74a4f884e 0x15cc4cf4b0b868a))) (q (q (w 0x2cf62a08b06933f 0x2f860d580711409 0x2e92624c5010931 0x34640a28499005e) (w 0x2e960e9850917a2 0x12625e8c6a51821 0x304624684fb097e 0x1462642c10f0971)) (q (w 0x259a64ac4110836 0x10cc6f54cad8a46 0x12aa65cc4d908ae 0x3fc4908e9b1686) (w 0x298e1e98a629687 0x1f52602cc051615 0x9b266bc119021e 0x350444542b18562))))) (q (q (q (q (w 0x336e629861099b3 0x2a562398a951f75 0x125a674c4c11f89 0x37aa677c845167a) (w 0xac267bc47708fa 0xc84317862d0516 0x33fe0938b4e8563 0x21da683c63f1115)) (q (w 0x2d746974d39824e 0x34062a48d009aa7 0x2cf24e0c9c1076d 0x2bfc3424b3d8a8e) (w 0x3566547888895ff 0x37aa6c0c6011a91 0xb3c1a64d87829e 0x18fc6ac4d8f964e))) (q (q (w 0x36665078d069b23 0x366e1678b851f05 0x136c66180db0c79 0x15cc24384990936) (w 0x2c1c2f2816081b7 0x36c4d28deb09b7 0x217473a8ff90faa 0x16c412685b90ae6)) (q (w 0x55407184e49987 0x121c24a8b070a82 0x2f6e5ed8d0681c7 0x47c4d285b301c6) (w 0x16c473a8ff90faa 0x9342b985b910ba 0x3406d4cc39986 0x38e08f80e29b3f)))) (q (q (q (w 0x1f544d2858d17b6 0x15cc2de8e751ff2 0x36c5838bda9b53 0x1f544d2858d1b52) (w 0x15cc2de8e751ff2 0x36c583849a9b53 0x254206dc4870986 0x15cc7538dc18c7e)) (q (w 0x367a6e1cda90b7a 0x179c2c18b0701c6 0x16f44d285731b86 0x91c516840681c7) (w 0x1f443e787270ee6 0x81c1ec80710c8e 0x16344468c3110fa 0x2f6a516c5bd0ae6))) (q (q (w 0x2fbc3964bdb8b1a 0x21dc559876304e2 0x17cc1f48249048e 0x169c2238207045e) (w 0x1c420386d116c6 0xf5c3ea803907e2 0x25243b98bdb079e 0x1f443e387cf0e4e)) (q (w 0x163425088850c8e 0x28b407185bd0ae6 0x38e6618da910ba 0x335c06d8cb5083d) (w 0x130c24383d7160e 0x2694071880f1736 0x281c25b40db8b7a 0x76c65e887881c7)))))) (q (q (q (q (q (w 0x91c03787ef018e 0x3e7410781e9163e 0x13c43b88cb0b0a 0x11044ef898f07b2) (w 0x220c66187910976 0x22346e0885d01b6 0x130c1eb8cd701c6 0x2c1c2a0848707a6)) (q (w 0x1dcc66f840687d3 0x330c24386470f9e 0x21742a08071079e 0x1d8e1f4880f160e) (w 0x6ac41589fd1a0d 0x232e07a8c6e8f23 0x1b2c37985950d05 0x232c7f780d50a36))) (q (q (w 0xf8c5388791026a 0x101c223846f07b2 0x1c9c4a487730da2 0x1f443e387cf0e06) (w 0x1d8c25f88810c8e 0x220c661888510f6 0x2c1c26983cf01b6 0x21741f4880f00e2)) (q (w 0x125431f88fe87d3 0x33ac4e183f6888f 0x223450384470ec7 0xf4c06d8b0707d2) (w 0x111e08f87d487d3 0x3d44948da110ed 0x1e442a38c6e8f23 0x1d3c3b9840707b2)))) (q (q (q (w 0x1c432387d10f9e 0x220c66184c3101e 0x21741eb83cf01b6 0x1e4425d48cb87d2) (w 0x1d3c3b9840707b2 0x330c32387d10f9e 0x151c3c8c071079e 0x21741eb80db1106)) (q (w 0x36ea47fc8cb07d2 0x232c47f880f19ae 0xfa61eb848707d2 0x220433d81b11db5) (w 0x158c42286571056 0xde46838cc317d6 0x105c0a18e509197 0x121c2208b0f0b32))) (q (q (w 0x232c44641438986 0x121c1e984c301c6 0x335c0a18877160e 0x38e06d83d707d2) (w 0x38c43c81051a0d 0x36ec6e083e90986 0xf5c24384c319ae 0x2de4647887681c7)) (q (w 0x11ec31485f308be 0x223461b87ef05c6 0x1f3c13589490ee6 0x22040db86470f8e) (w 0x151c1e784870ac6 0x330c2e580e3101e 0x9ae02f86ca8287 0x105e3d583e980ce))))) (q (q (q (q (w 0x9322ccc8550ab9 0x335a126c5b1170e 0x283c65c84bb17ae 0x6ac2cc48cb88aa) (w 0x203c26188ca91ff 0x141c415888111fe 0x116422a824d0a2a 0x211450784e708d6)) (q (w 0x21f43368ac6849b 0x21e40db85989197 0x247e499891e91ff 0x2222126c24d1a0d) (w 0x15842b2824d0c9e 0x115448f45619102 0x6dc01e456588b2 0x247e2db8c2a807b))) (q (q (w 0x18c05f8021026d 0x9345c188888043 0x130424384b4817f 0x108c2f38160896b) (w 0x235c48f442390ee 0x2aec07a84231106 0x1dbc3d3870310ba 0x108e0db855d0f42)) (q (w 0x15743ce82171405 0x7f41e64217836e 0x160c2c58e25023a 0x3ae430e8ee91b16) (w 0x1254211864910ee 0x356443c8561017e 0x11ac273824d1112 0x116c2d18c948847)))) (q (q (q (w 0x68c062819c8b47 0x168c6f5848509ba 0x2234291868706e2 0x32e455d80f50d3e) (w 0x2fc2a786630866 0x1e744a487a70e06 0x6dc23584e70aba 0x21e44448cd90ac2)) (q (w 0x85a062c24d1ab2 0x2a842d8888311ae 0x108c062885d0ca2 0x1584273846b10f6) (w 0x9346ac88791112 0x203c31083f4818b 0x2fc1268889018a 0x148c50f859e818b))) (q (q (w 0x158423586c909ce 0x9346ac88791112 0x12d2062c0c5017e 0x24c469c421788aa) (w 0x20ac5cf80f50362 0x223466c850103ce 0x356443c80bf0d3e 0x32e42b082171bd6)) (q (w 0x21fc12688890866 0x1d7c3f040bf818a 0x85e5038db6818b 0x93633d86150cf1) (w 0x108e2a085471bd5 0xaa242c6b31b35 0x12d616681c9015e 0x2c9226ec69d1eed))))))) (q (q (q (q (q (q (w 0x15145fe45618d66 0x16f44d245a38c06 0x192660a86868c3b 0x2d7a33cccf70acd) (w 0x11b42ab46c9837a 0x1f45ef491f8a4a 0x15bc05f856a9267 0x4941c883488ad7)) (q (w 0x6940da87ef0a92 0x50c08288788693 0xc62082c9510b96 0x222a0a1c2f10242) (w 0x254627384f30ac2 0x12dc1ec851b1409 0x1aa42b5498f8972 0x130c5eb49a58a6a))) (q (q (w 0x222a507ccd713bf 0x121c261863f19de 0x21742e580e2943f 0x220c661859b041e) (w 0x21dc1ec8ddf01b6 0x125c50f84410976 0x283c2618487108a 0x36ec31f888b1986)) (q (w 0x38e50784c3090e 0x2222220c4730b31 0x38e26180e31a22 0x108a507c0db1111) (w 0x111a50fc48701be 0x4144224447824a 0x1e4442e863f1116 0x203c06d83d71106)))) (q (q (q (w 0x287c688888901c6 0x121c24d84870932 0x41635e866a81b7 0x29c23c8c50114f9) (w 0x3d45a74a1f9766 0x3bbc771819a945b 0x6f409280a905aa 0x2a861bc8c8294fb)) (q (w 0xd34057838d0341 0x205c1998aa110f2 0x2204071880f1852 0x13044448cc3097e) (w 0x121c5bc887701b6 0x62c0634817837a 0x23c43c817705be 0x205c07a84471afe))) (q (q (w 0x1f4438180e3101e 0x330c25f88810c8e 0x6f406d84c11112 0xb7c7b2418b94fa) (w 0x2fc28088ff1bd6 0x1fbc0de818b09ce 0xf642058059186e 0x1dcc368885d0806)) (q (w 0x12fc44086470f9e 0x203c26088891986 0x287a40bc0db01c6 0x1bbc7008f31089e) (w 0x21dc40b882b0356 0x100c03383d916f2 0x121c442887b0816 0x191c3e7897b0ee6))))) (q (q (q (q (w 0x2224071880f1986 0x36c25f88810982 0x17141128256902f 0x19c3af83d091ff) (w 0x3cc409b855b1936 0x1c0c442887b0356 0x191c3e7897b0fa2 0x2224071880f1986)) (q (w 0x36c25f88810982 0x7d401b4a1f902e 0x2b8c16a80930faa 0x3d8a16ac6c9024e) (w 0x11540c54a7d8a02 0x37ac05880c9017e 0x1fbc0de805914fa 0x20ac071880f00da))) (q (q (w 0xfb40c54ae3943e 0x66c0a581710faa 0x111c0de80590162 0x203c03687ef011e) (w 0x1404614417181c6 0xf3c57181711bd6 0x5c650f882b102e 0x121c0b887450265)) (q (w 0x1f3c3b987d10e06 0x38c4078cc30c8e 0x5c606d84c11112 0x1c46158caf0265) (w 0x203c243817110ba 0x1dcc3e8870301c6 0x222466186470f9e 0x3220b8c0db0982)))) (q (q (q (w 0x111c099808f00b2 0xcb2099c1bd01ea 0x1f540478ce7199a 0x12f40a5814d07da) (w 0x121c05881330336 0x1f4438180e3101e 0x13044448cc30c8e 0x66a0c5c1bd01b6)) (q (w 0x29f2099c1bd0266 0x4cc057826d0126 0x37ac0a787910cbe 0x203c24381bd0316) (w 0x191c3e8870301c6 0x11ac26088891986 0x22040b884730fde 0x23fa099c0db097e))) (q (q (w 0x2c43ea83f70062 0xb8c06880cf0152 0x17146f88f6e8317 0x2c43ea83f7044a) (w 0x2fc41d6432d8152 0x15441a08ef91d5a 0x32c046816702ca 0x62c0e48879065a)) (q (w 0x34c06b887716f2 0x19c17186cb1766 0x217407a803b00b2 0x380409b8a710eee) (w 0x20ac0d586ef1fde 0x121c442887b0266 0x1c0c3ae80e3101e 0x1f1c4a487d10e1e)))))) (q (q (q (q (q (w 0x330c32387cf12f6 0x11bc23584c11112 0x5c423987ef08da 0x4ce06d84bf1102) (w 0x1bbc09a826b14e1 0x24cc41581ab01ca 0x21ec235846f08da 0x326a0b3c019110a)) (q (w 0x394798855b082e 0x5c63e7897b0356 0x23c53e82871bd5 0x7240b381711056) (w 0x121c442887b05be 0x1f3c4bd87d10e06 0x111c03e80f50c8e 0x12fc4408cc30266))) (q (q (w 0x203c06d84c11112 0x9cc1d6416781c6 0x191c7b987d082e3 0x9ae0da8de68317) (w 0x8361888bc70419 0x67c0a68bb118a5 0x37ac058820d06e2 0x6ac415808f14fa)) (q (w 0x59c0e4885d1576 0x62c43c826b0fde 0x2de422388770032 0x121c43d80f50966) (w 0x1c0c3a780e3101e 0x220409986470fa2 0x13044448cc3097e 0x2c46c3416781b6)))) (q (q (q (w 0x332106c1a1033a 0x5d40bf818f017e 0x25545d8809306ba 0x21e4415820d0706) (w 0x2fe0d281b70356 0x12540498f6d1905 0xe2416a86c910f2 0x8341b88bc710ee)) (q (w 0x16455d885d0e9e 0x17c43d80091056 0x1fbc05f801d026a 0x1f44381816704d6) (w 0x330c25f88810c8e 0x203c06d84c11112 0x20ac0de813301c6 0x1f44381826b0fde))) (q (q (w 0x330c25f88810c8e 0x203c06d84c11112 0x326c4bc400981c6 0x39479886cb02eb) (w 0x7409a805f0012 0x21ec13587ef017e 0x1c0c071880f110a 0x191c3e7897b0fa2)) (q (w 0x330c25f88810266 0x59c06d84c11112 0x9ce0aa8bbe8013 0xa1e2048a4f080d) (w 0x326c3af86cb0082 0x3aa406a888510f6 0x203c004812d025e 0x1f3c3b9897b01c6))))) (q (q (q (q (w 0x12fc44081330c8e 0x36c26088891986 0xb7e6498c2885ab 0x25e427386cb0082) (w 0x330c442887b0ab2 0x130444484bf1102 0x35407482d501b6 0x203c004812d025e)) (q (w 0x1f3c3b9897b01c6 0x222466181330c8e 0x2fa216ac0db0982 0x11cc61b84090082) (w 0xdc45da8a70865b 0x1bb40de820d08da 0x402080f30812 0x354097888510f6))) (q (q (w 0x2fa4623420d9056 0xb5419687ef041a 0x24097812d1d52 0x25243b9897b02ce) (w 0x1f443e387cf0e06 0x121c43d81330c8e 0x220466180e3101e 0x36c2608889097e)) (q (w 0x222466188548013 0x341a099c0db0982 0x36c26088890d46 0x130450740098012) (w 0x254442c416781b6 0xdc41c38bb50c7e 0xd32106c88510f6 0x72404a8185199a)))) (q (q (q (w 0x13cc238888a830b 0x61441542d58392 0x292a16ac4e705aa 0x28d45da86890536) (w 0x21e41bc8aa11512 0x221443d887705aa 0x1f443ae851b101e 0x222432387c71292)) (q (w 0x1ddc13c429b884a 0x2b7c31f8c8310b2 0x191c3e38949176a 0x3be442c42798aaa) (w 0x160a16ac7770686 0x17a42e58b071fba 0x316c42e863f1116 0x1ddc63982d5075e))) (q (q (w 0x151c2a087d10eba 0x1fbc235829b0aaa 0x1f1c4a48c2319e6 0x9e41bd83710c8e) (w 0x4cc211842508da 0x330c004851b0962 0x130444484bf1102 0x2214071880f01b6)) (q (w 0x1baa13cc87910f6 0x222c0de8095199a 0x139c37784e91056 0x19d41568fbc865b) (w 0x1acc2f48b250c56 0x9e4172820d1a0e 0x139c2aa829b065a 0x25244078cf30fde))))))))) (q (q (q (q (q (q (q (q (w 0x12c409986470f8e 0x222466180e30a36 0x2421184250982 0x12fc440846d08d6) (w 0x215c415420d81b6 0x6dc0d5888b10f2 0x203c10685590c7e 0x222425f888101c6)) (q (w 0x4cc28d80db0982 0x612106c0090846 0xd3453541858902 0x20aa13cc2cd1762) (w 0x6ac2738879030a 0x8342ad8557036e 0x4cc67987ef0846 0x12fc44080090a36))) (q (q (w 0x26071880f01b6 0x1f54063802f1851 0x5dc1a6814b015e 0x12fc4d240db82fe) (w 0x36a099c009111a 0x24446834904f2 0x203c0d281331102 0x111c05f40db81c6)) (q (w 0x152406d8095011e 0x203c0d281331102 0x20ac004888d01c6 0x22040da87ef0356) (w 0x38c40781a50266 0x3de429f85ec817f 0x19d41af8385175e 0x222c32a89570d3a)))) (q (q (q (w 0x139c004888d09e6 0x1b454540db9056 0x1fbc23583d9101e 0x15ac07a856703c2) (w 0x2dd429a86a90ada 0x22340718487097e 0x2fc6ac8cc30012 0x4ce1eb8c28817f)) (q (w 0x220406d8d471a0d 0x244468d59017e 0x13044f240bf89ce 0x223424384e7140e) (w 0x179422140db8012 0x11ac3f78095160e 0x1f3c4bd855b19e6 0x36c4448cc30c8e))) (q (q (w 0x151428d84f31056 0x2fc43c81b70a7e 0x223450385351102 0x38c40784e70012) (w 0x61634c8cca81b7 0x223450380db1116 0x19541cf40db8012 0x12fc3528678841b)) (q (w 0x36c2738009111a 0x4d4657840684f3 0x139c2c8429b87d2 0xd2634c820c865b) (w 0x34c227829b14e1 0x4cc61487d5079e 0x6dc243888510f6 0x25ec3b987d10e06))))) (q (q (q (q (w 0x2fc43c86470f9e 0x222466180e3101e 0x2fe27380db193a 0x12f41f6840d1bd5) (w 0x13bc27480bf024a 0x222c19684871102 0x223427380db0692 0x85c53740bf8012)) (q (w 0x9e435286c70cb6 0x223424380bf097e 0x2fe06d832d0012 0x222a10bc1251b59) (w 0x223444084f30692 0x20ac27380db0012 0x36e60880bf817e 0x9e214dc3e914e1))) (q (q (w 0x2c5a05fc0bf01b6 0x2444688890982 0x9e61bc824e81b7 0x1262196c4af0d29) (w 0xde41d6435d9c9a 0xc8413e8aa286bf 0x36ec68184b88707 0x2b1c22e8ca6873f)) (q (w 0xf540488442882f 0x108e24889f08123 0x245a223c3211355 0x26aa06ec44701ba) (w 0x15cc06e863d064e 0xa2c18140dd85d2 0x9b4145c1ff0b0a 0x37417485730456)))) (q (q (q (w 0xa2c5b7826c8457 0x15cc06e822b0b52 0x18fc47040dd85d2 0x2c1c42780128457) (w 0xc74195863d0912 0xba42d28ac700a6 0x15cc62f8d2904da 0x80c4c2428b8bfe)) (q (w 0x2ae41e34447845e 0x193422344718b0e 0x8bc23885e30c2a 0x15cc06e828b0b56) (w 0x8bc2388c350b06 0x3742b9828b0b56 0xf2410184708517 0x15cc2d485a7045e))) (q (q (w 0x2602145c28b01ba 0x193446785b905fa 0x1f1430a820700e2 0x2e6c2c18b630b4e) (w 0x80c61a877f0792 0x37423881e903f6 0x3fea06ec5730516 0x1e03885b9000e)) (q (w 0xa2c06e83f10bb9 0x18fc43940dd8ae6 0x7fc1b283028517 0xd960ff85f085fb) (w 0x111e1c0895f14c9 0x160a06ec5bd01b9 0x190c4714471960e 0x12be17789ae8923)))))) (q (q (q (q (q (w 0x2142258c2c11615 0x10542a644b381d6 0x7141da44b98822 0x2edc51386ca8aab) (w 0x15ae0888b588acf 0x392a0ebc48303ad 0x39242ac855b09d2 0xc3414b830e8b23)) (q (w 0x83634d820c852f 0xa7e343829f0d05 0x169627d85051065 0x395a0cfc14d033d) (w 0x14dc67f45a78d4e 0x17160e590028b57 0x19a22eec6991899 0x12345f145f18b7a))) (q (q (w 0x19a62478c848c9b 0x111a2b2c5450ac9 0x1acc4054387870e 0x119e2a58466888f) (w 0xac21dfc5b7077d 0x175455842b18706 0x1a1e0de8a508cf3 0x1b7a1a7c6b3069d)) (q (w 0xf6c62c469b8d7a 0x118e2db84628d47 0x2162354c2c11521 0xdfc4b546df8852) (w 0x1d7e1a28c048e8b 0x27ba3c8c1b51529 0x3ec10a445b88b6 0x16860dc85a0842b)))) (q (q (q (w 0x23e2140c1ab0501 0x176c48648178b66 0x1a9432d8df68bb7 0x21461ca8b8c909f) (w 0x16a215fc343057d 0x21563188a410546 0x20e242bc47708d1 0x16e443948598b66)) (q (w 0x103c293864891ff 0x9841cd49338f82 0x254635289d28737 0x255e5d98c1b1afd) (w 0x21a4b5c64311f1 0x2d52006c00d0022 0x3bd44734981972a 0x328c4cf88d9130b))) (q (q (w 0x17c24d2c20307ae 0x15cc576801307de 0xd34049817a8be3 0x1b1a0bdc38d12aa) (w 0x396c64746c78a6a 0x2caa4d5c1a906f2 0x9b24e9c537167e 0x3f744df89e59d16)) (q (w 0x18e417789e4937f 0xc5c17789be93cb 0x246c16683b4937f 0x7fc24e838504da) (w 0xc1431d82eb02fe 0xb361ac891d03a2 0x1cd248dc00310e5 0x2d124f7c51d0a42))))) (q (q (q (q (w 0x16ac45049f18a62 0x283e72a8286940f 0x153c264820116d1 0x21244c682548403) (w 0x7ec445484983f6 0x132c6fc498d8c82 0x2906101888a943f 0x64c13e8289018d)) (q (w 0x23e420b8c3b1612 0xc34361820706e2 0xc0431a82eb061e 0x4544718df3121a) (w 0x20140e1813b01ea 0x2d8418283330f46 0x1d3c3ae88731482 0x2c3e389210fa2))) (q (q (w 0xccc3d1419385ea 0x64c03d8b51100a 0x64e3e8875d10e6 0x2f72337c2250cdd) (w 0x290637c87030f4e 0x2d32525c5e70709 0x18c4694427b84f6 0x29465638cba949f)) (q (w 0x1b0a327ca7b0c9d 0x17f46a94a6581ea 0x150c3484a6b8d3e 0x3c1471c4a6f8cb6) (w 0x24f2544c8bb0762 0xbb436a89951506 0x132c6f24a918916 0x16b402782b4952b)))) (q (q (q (w 0x1622027c5bd045a 0x80c2b980370146 0x342c323403787ae 0x148c429890c8147) (w 0x201472c81af0146 0x12e40d040a391fe 0x214c25a8955015e 0x2a8e58984a108d6)) (q (w 0x102c2ab83cf1739 0x191c3e7877312f6 0x146c4aa8b6c9563 0x2a0c5898aa31562) (w 0x1e5424582ed132a 0x164051807b00ea 0x23bc47f81c50276 0x28e544883f152a))) (q (q (w 0x363409f83b31831 0x28e0518909099a 0x2a565c4863b1641 0x2ac60a28aa39bc2) (w 0x16ba56fc1c50146 0x1d3c18782070c2e 0xdc59c86470fa2 0x128464a8ac707fe)) (q (w 0x23e431c800b11fe 0xba445088730d86 0x2b9c07a863b15b2 0x132c05181391512) (w 0xde0518de115be 0x2424051c6b91b19 0x2ac409f4037806e 0x1e8c0b185988273))))))) (q (q (q (q (q (q (w 0x39643ae86e90582 0x191c03a87d1100a 0x6c443988ff0f2a 0x16441f8a891522) (w 0x3aa44f74163916a 0x39640dc855b0b32 0x1dcc4688901100a 0x23fc32387cf12f6)) (q (w 0x122c0a586d487ff 0x1641ff80750f2a 0x3c140b1815b116a 0x122427d8d9c82c7) (w 0x287c551813e87ff 0x13ee47784cb038e 0x337406086e511e9 0x1e9c3ae86e9049e))) (q (q (w 0xb044b2855b07c2 0x29ea060c06f0d46 0x240472c80c10a46 0x363440288b5107e) (w 0x3d40e181a509f6 0x2a2443981131142 0x7140dd811511c6 0x64c32340c18272)) (q (w 0x2a24060890911fe 0x13ec6f081131142 0x4e40e288b50376 0x3fec0c981628183) (w 0x2a2443981c5116a 0x3040a081390376 0xb470543e189f6 0x37a432745af9712)))) (q (q (q (w 0xf844848b3311f2 0x21cc0e288b509f6 0xf8609c81bb1512 0x156c26a84f11591) (w 0x191c3e7897b0b32 0x185e612899289ab 0xf8447aca151141 0x145e022851687c3)) (q (w 0x3041f088e3090e 0x13ec2a781390376 0xae423686168183 0x3cc41d6833709aa) (w 0x6c44dd87bb19ba 0x1f3c4bd87d10eba 0x16f436241399ff6 0x11b4275899287c3))) (q (q (w 0x337426a87bb0ab2 0x58c09d46178362 0x64c0dd8de113df 0x130c47188731ff6) (w 0x133448484fb0746 0x3afc4f74a1f8182 0x238c266890909f6 0x27be0dd80c10986)) (q (w 0x29741ea863b0939 0xf546f089ee87ab 0xf561d18513143e 0x25ec30b87bb1075) (w 0x1f3c1bb83730eba 0x23fc7fd81390fa2 0x20fc54481b110e6 0x2344480842507aa))))) (q (q (q (q (w 0x242427d84c311c6 0x396209cc0c1099a 0x337409d84d50386 0x64c6f0875d02c6) (w 0x21cc47f8ffb0fa2 0x240441f8a890362 0xe8c26188e311a2 0x304266890909f6)) (q (w 0x10343078dec82c7 0x37cc52e890d0c6a 0x24844f780f51bc2 0xe8c26188e309f6) (w 0x287c7a281390182 0x24dc08b413982c6 0x205c2b987f50602 0x1f1c323898d0b62))) (q (q (w 0x287c7a282610272 0x304266890902c6 0x183c13d8554822f 0x144c2808ded0722) (w 0xc1448e8635059a 0x130c471803706b2 0x4e60608117116a 0x17cc3c78b3111f1)) (q (w 0xc2c72f8d13040e 0x2434403852306e2 0x1d3c49089490272 0x18e47fd87d10f8e) (w 0xdc439891d03a2 0x153c08b88b50762 0x238c266890909f6 0xde47a80c10986)))) (q (q (q (w 0x15aa060c75d049d 0x275447c41178386 0x380209cc207041e 0x33743678ba101ee) (w 0x1f443818bb70eba 0xb0a0b1c1a90c8e 0x2e8439b8c0d00c6 0x1d1477c86cd0d9e)) (q (w 0x3dc3ae874f06be 0x1f4419b834101f6 0x6dc3238aa10316 0x140c580fb02c6) (w 0x14546144063860e 0x62e038891482c7 0x64e0988bad026d 0x19d20e8c523053d))) (q (q (w 0x205429f88450bda 0x223434e865509ba 0x93e6c8888b0012 0x2bfa13dc4a11b31) (w 0xce40b7429f841e 0xf5616e895c859b 0x13563f3875d04f1 0x36a060c0c10f4d)) (q (w 0x159c73b40db8c8a 0x2aec619828101f2 0x21ec4428a27026e 0x21e43d48881036e) (w 0xa0603886451ab2 0x74679a87df03a1 0x1d543ad897b17b9 0x7b60f6892c89bb)))))) (q (q (q (q (q (w 0x6c41a284f30f31 0x135626a859e89f7 0x232a2aac3791375 0x86c12145ed945e) (w 0x64c0e88c2f004a 0x438e8d65036e 0x21744a78e7c8003 0x29c46a683e90002)) (q (w 0x156c236840f0eee 0x1c9c4fc897b1c5a 0x13a4277875d0e06 0x259c3f387e30fca) (w 0x170c69785f31c12 0x22346b2852310ee 0x21ec442887f15ee 0x220440781b719b2))) (q (q (w 0x19146ac88790f52 0x2812000c0db0b1a 0x206dc46d07b6 0x25da000ccd30ae6) (w 0x9c1df41d18a3a 0x1be43b68281026e 0x21e43d48881036e 0x344c03886451ab2)) (q (w 0x16dc502846f08da 0x203c0db885d00e2 0x148c3228d5910f2 0x20aa10dc7a91102) (w 0x88c27987d50f06 0xdc418c83d7178a 0x362c4df89e51d72 0x33643d488811e1e)))) (q (q (q (w 0x1fbc171898a8487 0x25943ea847303fa 0x90c07a8123023a 0x17243d488810a46) (w 0x223413288770436 0x203c0db88d71a6a 0x21e43d4888119a6 0x444186451ab2)) (q (w 0x4260887e8003 0x24c56840019a22 0x38e0718d988437 0x35d2121cfbd0d29) (w 0x3664444428189e6 0x59e0b386178002 0x34aa32ac46d0ab5 0x2430b41f183e2))) (q (q (w 0x407188888013 0x154420140e3901e 0x156405f8d988c2f 0x16cc32387cf12f6) (w 0x211205fc0011112 0x18fc44583490b46 0x146c004888d10fe 0x444481b7017e)) (q (w 0x59c441888101c6 0x2fe000888904f6 0x1672071c5070419 0x341a0b3c291052a) (w 0x24446853501c6 0x260008889017e 0x166c2f982070485 0x741f240bf8b2e))))) (q (q (q (q (w 0x246cc40e38956 0x2222004c0011112 0x21fa000c00104f6 0x2443c8001049e) (w 0x261bb86cc8003 0x8e2106c5731685 0x118470642438092 0x9ee32f8330849f)) (q (w 0xd6c35984851c29 0xf9654a8ba68663 0x89a2cec8530001 0x15cc1f042278a72) (w 0x2a9c74943e18bfa 0x233ac2b705ca 0xd6c000469d92be 0x1b36321800086b7))) (q (q (w 0x14be297853918c1 0x228214fc379053d 0xdc4128d851b46 0xc47c83df102e) (w 0x1cdc2e088488e6f 0x1e641108a008f33 0x30fc12347378e6e 0x2dc45738f588f33)) (q (w 0x1f564508b9105d2 0xe344aa895f1a4d 0x23e42de89368fbf 0x338a3f7c30b041e) (w 0xc3c138837d01ee 0x83c2318e93121a 0x184c47c868f00e2 0x2c4c14785bd0c36)))) (q (q (q (w 0x80c49b801f060a 0x1f443a787270fde 0xbb43ca80190c8e 0x234448086350c72) (w 0x2b9c187c037104a 0x186e61f84628c27 0x35bc66081390f31 0xc040f482ff0696)) (q (w 0x23e401b882500e2 0x184c3ca848b0c36 0xc040f48037104a 0x1f5447f87df061e) (w 0x2ec476f413990e6 0x69e0d281a7100a 0x238c0aa8dd5160d 0x309c07a80ff1b72))) (q (q (w 0xacc30d88f9034e 0x1274006857f0af6 0xc1c57387950916 0xd2c6048037104a) (w 0x2c4c18081e906b2 0x23fc3ef830f05fe 0x1c409c88730faa 0x364398037104a)) (q (w 0x209209cc4870a16 0x5d20d3c0371fde 0x1f3c3b9897b1d52 0x1c9c2ec42b38c8e) (w 0xa1c47c8775041e 0x303c25e83d907e2 0x1b4c38987690566 0x69c0748ba11766)))))))) (q (q (q (q (q (q (w 0x234448082f50356 0x23bc03884870072 0xdc41280f701ea 0xc3e65583b4834f) (w 0x20fc17f81bf0e71 0x2d8a0d3c1a71812 0x313c47c820707e2 0x1c418281e90c36)) (q (w 0x285a1dac037104a 0x69c1da8c090356 0x2094439813911de 0x1f7c3ea88ff006e) (w 0x3fc50b400d801a 0x21cc47781ab0273 0x69e01b882511fe 0x153c1d189530d35))) (q (q (w 0x1f5400688e3034e 0xc3c0d28138834f 0x69c60482ff05d6 0x21cc3ef800d11c6) (w 0x1f5447f8037104a 0x4e65fd8bf8801b 0x69e2b985bd1a51 0x3a43818bb31575)) (q (w 0xacc7fd8fef0fa2 0x273a159c0710356 0x140456b430f8d62 0x12042f48442876b) (w 0x15162a28bd28a17 0x32d22bdc0dd0001 0x230c00046138232 0x1a3e6c78a468c37)))) (q (q (q (w 0xa8239cc6430401 0xa642fb82131096 0x35ec578429986fe 0x1e6632080008543) (w 0x1f5611a8d571dbd 0x6623f7c54716f1 0x29323fac19d08ca 0x11c18d48079382)) (q (w 0x3204000480f8092 0x8a405582b4902b 0x238c39b800c8157 0x1cde01b8824801b) (w 0x236a415c63f11dd 0xc46c483b8006 0x21265608000908b 0x214e59984c9112d))) (q (q (w 0x2cca424c84d1091 0x32b4451485d8982 0x133440881b715ee 0x34bc2f98b33111e) (w 0x22542df857310a6 0x21de2df877910ba 0x18046948a7512b5 0x228443b84f3105a)) (q (w 0x15cc4298d2f109a 0x1cca424c8490b7e 0x24cc0f5815f1e6a 0x11bc4d889490eb6) (w 0x1bec37c87011482 0x1c40db81371f5a 0x39ec36d415f8a46 0x392449941eb9e6a))))) (q (q (q (q (w 0x1d6c26e894912f6 0x1b3c36981eb0eaa 0x2f2c0af80ed01ce 0x234426088e30a46) (w 0x31220afc1b71202 0x20fc23886db8912 0x1634038815f172e 0x2bdc48685ff0be6)) (q (w 0x2c5430a858503d2 0x42df85731a5e 0x19ba0afc87301ba 0x20940af8bcf13ca) (w 0x15cc2df8c5f07ea 0x19be06e86cc82bf 0x57a211c4230029 0xfd4412415f8cde))) (q (q (w 0x21246a0815e8cdf 0x43708ace82bf 0x2124547815f01ba 0x80610088ee82bf) (w 0x46a086cd8c86 0x57e0af884901ba 0x159a424ca3b0955 0x143c3ba48539c5a)) (q (w 0x143e03781b916ca 0x2a2a43bc3430e65 0x263c07a860b14fe 0x17f45ae460b80e2) (w 0x1b4659487995ee 0x17fc1f585ac90f7 0x22065ab879a90ff 0xc0a441c5c30ef1)))) (q (q (q (w 0x35f4533488585da 0x3172444c2b705c6 0x97412a8059040e 0x229c486833f1112) (w 0x23c445b81b705ea 0x2202444c82701fe 0x9f4534402f805e 0xbb4017825904ba)) (q (w 0x2d84180830505d6 0x22c0af88890002 0x2017c5c707ea 0xbc43a488198ae) (w 0x3582017cc9d11ca 0x2444c36d0162 0x22042668fd115d6 0x1262440cc9d11ca))) (q (q (w 0x1dda445c4cd1c16 0xccc7c38e65084a 0x29ec1818d2f1ac6 0x2cd431d86370912) (w 0x241418380050932 0x4d4380875b15ba 0x209c07f81b700e2 0x3274472808b1116)) (q (w 0x2c1a446c5c302be 0x197c6b748c38bfe 0x230c0d3826d05d6 0x124c2e18d2f0c02) (w 0x129a446c573111a 0x223444044a78a3a 0x2c1445b88f1005e 0x1254599402f9106)))))) (q (q (q (q (q (w 0x177c699402f805e 0x121c26084969103 0x22c017899e892f 0x223607f8fc0805f) (w 0x39402f84a3052d 0x60c0be4297826a 0x5f6289809d02fe 0x1d6c3338277075d)) (q (w 0xd0c37d87010fb2 0xafc55684368307 0xb361b982cc8947 0x682461c949191d) (w 0x2c1440d48d78392 0x1826304894691eb 0x247aca2511e9 0x220c40942a18542))) (q (q (w 0x1ab401748ff944a 0x57c40c857315ee 0x1ab651288ff11ea 0x20b5c14702d5) (w 0x131c35648ff85fe 0x295426d8db0898f 0x34a4300826d05d6 0x15cc6a4861d0002)) (q (w 0x1ab447a84c70c86 0xbec33d44c78b86 0x195c27f84891ade 0x131c426882485f7) (w 0x26aa263c5bf07ea 0x3c1e545bf868a 0x213676588728d5b 0xf2169c9d705a5)))) (q (q (q (w 0xb343518d631d5e 0x21b443088730fda 0xf607f8307000a 0x17c62ff8b070be1) (w 0x16fe41a85bf1151 0x20d247ac84d10c1 0x29248ac8a9068a 0x9fe06780c904fe)) (q (w 0x29a48ec1a91489 0x3dec6b346e38dc6 0x1f8c3a789f90622 0x3fc1bc8c8f0fce) (w 0x249a3f1c15f098e 0x21e4017492d89c6 0x21e60af837106f2 0x2944043845515f9))) (q (q (w 0x26940c48e830d8a 0x17cc5f381a50ae6 0xde435487fb0fc6 0x1c458a869f005e) (w 0x4095830710d2 0x130446c80ff1156 0x13242e1815f098e 0xc8c18041899666)) (q (w 0x69c6da81fb1e9e 0x40c483238ae6 0xba0c4c8830b86 0xc8a362ca6b13ae) (w 0x9ea191c0010b8e 0x9b424482eb15ca 0x287430085f114ea 0x13042b981a71a92))))) (q (q (w 0x2ccc000815f060e 0x9ee19185c30312 0x1ab22e3c92b15d9 0x171c21185f18026) (w 0xbac2b98d6f0912 0xca419583210002 0xc1c2ff83a104f6 0x3844441827b02be)) (q (w 0x57a13dc1891a92 0x1b12190c4c71b9e 0x1be42e1832106e2 0x220c13d8a9b1576) (w 0x57c26380ff0312 0x653 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1474612),(1,16979533911),(2,1491011),(3,544974042382540825),(4,117571946960034927953240108),(6,9298122889584891101305),(7,119860593524869),(9,119860593524871),(10,119860593524883),(11,702641815212294172),(13,130868433726703586047631365),(14,1261025489527685125),(15,129757540163717),(16,693328631907169929454030012421),(21,515044718533180521813973803150),(23,139654688727166),(27,138550613057660),(30,2810155259789362615226264107666410708089962521),(31,1261029338288168967),(33,9445746397716005126289),(34,120411020517526),(39,8781690615065086386311),(45,239478005721006349672821270983615739864671376789094404),(46,31133308234798268361678855),(48,10920940892388331929607),(49,2576165633193640785307732891901977),(57,1035933475532513344),(68,92369178460297),(69,17047003262),(72,8707854109071897665669),(76,9335065932174101880992),(81,16711688345),(85,71938096854073946101915783),(86,8302025731202339807386),(90,1013423726082072711),(93,138555109081141),(95,7261734054629727131314445500604486),(96,13023838200941087367185),(98,14648192032383135481926),(108,14765711513),(109,31435650401716857225871368),(110,15503646901),(111,14497235149),(112,548888),(113,3813808562814048273380929668880884341988835346),(120,1033125766064871907334),(130,1013428677173059744),(131,8120721449),(132,76473081297118850762317849),(134,36573843402994766131363857),(139,10268844167),(153,14765711493),(156,51510160965147787008143367013698682896),(161,118209782268051),(169,92919001432209),(174,1144040757646008425),(175,16711999542),(176,15839584452),(177,139102650925213),(179,13208337187766832341039),(181,85839452097665674579779596),(183,2398355985748178763798),(184,11806208975238846586912),(185,140204444549313),(186,8032705751221024314995692940820509),(189,66498041382292556791103633),(190,923342939589288093),(192,7231862353554427674757),(193,10367633169960086642720),(194,17114833101),(195,8228184702363708260488),(196,136904700592180),(197,29319919527894322736472084),(201,1012719580152844817852717539348),(203,139101174489277),(207,8191210155471317213326),(211,15503630509),(232,3579082731498989207584),(235,9445746397716004708497),(238,7181353014),(242,2576128490155799620174094440783916),(243,136904097587350),(245,1000352270494106844472881258528),(246,2535558721303479567159450054754309),(248,49187358565168813515078392299078606852),(256,138555176222816),(260,141304223694912),(262,124830151204843860328374297),(266,463901000336613383),(267,999917328870793351),(268,10847144907794660253702),(269,7674624745370176069774),(275,9445881507354093674656),(277,136353804165206),(286,140204712927415),(287,69521425955105635693084806),(288,14765719699),(289,1035927981531652233),(290,32038674262801896899411984),(294,1139548160719028412),(295,15436669071),(303,307041168527758110209454997532),(306,38387195238940657437827097),(308,1012738319093439244299231444996),(309,1261061223655587857),(310,12483674284),(313,120410953105555),(316,96718751479049957876768785),(317,136904701091892),(319,515044717463179285298995593348),(320,12987070831176628543513),(323,12102523335812036231172),(325,138549740380200),(326,1035911485299957784),(329,10921017453581997211673),(331,421996660030785371031998103259589298536469),(332,1052357243690982083009507156015),(333,262470492037476332790977019913),(335,38387453524891682856165417),(336,972895729629577268),(338,21103644591356310488466182758950354988),(339,9335092953769516966033),(343,999920074092650643),(344,1153049061915877565),(345,21103948867122305313245451450893705241),(351,11806479192864682352657),(355,1860056471602651158),(356,9371765736939972976680),(358,4611978784842451255318),(361,38386973855493774115078169),(362,144295177675546342347365594925718141517869),(367,12102055022475967250440),(371,138549739823144),(377,7647018130941633363885789561487385),(379,1338760365869130634451910846971913),(381,9335115477817383887013),(382,139100369076397),(388,1035927977974374454),(391,9335065933273479381197),(393,14765719685),(400,1860123550804533310),(401,136904701190196),(404,1121523306647158825),(406,77078245444445487419154622),(407,15089733919008555704326),(408,139101174407321),(420,140204712902876),(422,106115557081245),(423,9335115465172194959549),(426,139100905914525),(429,139101174472756),(430,990907374796193816),(431,11806488200064608370720),(434,1017926228882399405),(438,623988277804270929959900651660),(448,106115691372716),(449,12819341489),(450,140200686117036),(451,106115691372725),(455,28412966809682178847457288),(458,140200551833772),(459,120960910508238),(461,1135012671898640540),(463,8486475169637499846793),(464,9372022455321329352886),(466,124806852083862),(467,257511175503594338563137994769),(468,990911779286212814),(472,1008912431551160473),(474,120409141018781),(479,12101528030948404568089),(480,80273342496835),(482,11990775497364351410180),(483,108311694327940),(484,109411205955716),(485,116008275722372),(486,124804368744580),(488,178125984538628),(490,12483698833),(496,1148544910787723432),(498,66498889887483950888198278),(500,1787965337627672585),(505,126458200178887),(506,16712007833),(507,126457663250566),(508,126458200121478),(509,2150098845719558013830939430526982),(511,15101288601),(518,17114554525),(519,15053020595190753755202),(521,112709740839044),(523,9408965495159814340742),(524,113809252466820),(526,126457663250599),(527,120406322233476),(528,138552827387990),(536,1153060607324987597),(538,1148557008100360349),(539,1261043631469543441),(540,855784546461147271),(541,108313439338637),(542,12986944728737795022865),(544,4464580493531446247441),(547,16980123805),(549,13209345994635333984324),(551,106397573658627413702639648),(552,140204712902849),(557,517521505343009488080813162653),(561,10920936392636995239961),(563,9408807865323961450646),(568,1062977070576648398),(570,262472305868950137102397882384),(572,77379554490089513927573649),(578,16980123825),(584,138552827101237),(587,136903963369668),(593,4611978777143856513041),(595,1540284404982276118),(596,8781695141208057888974),(598,28412966809682178847457300),(599,860288146155643045),(600,11806479192864413949969),(601,10330415388002196004872),(602,62871669760841434258440337),(604,1144037465621446861),(611,16711999512),(615,1585320401322909713),(618,38386973832963681350393873),(619,140203706269883),(621,127008224428237),(622,1445725305884500000),(624,12101532525199028715525),(625,999917328870719511),(635,262472305979671133941301526556),(637,4612122911576070422557),(638,16980386011),(641,1139540462795194525),(645,9335043405928150999180),(646,9445746397714998100125),(647,2109610779701532336759294056898577),(651,76170591749962390991765654),(661,311992929939422362203222278210),(663,9408852910117939150934),(674,9408956492909435781240),(682,96718751479049958212427805),(688,139102986444974),(689,16980385961),(690,9445881502405955821775),(691,8052809885368284702762095335383058),(693,87971199066247),(694,123709958054086),(696,139103321718937),(698,1153060607928934588),(699,121509860581509),(700,77379812613877415105822880),(701,15503646772),(712,58488567378209363114481932416573603872),(716,4464580493531446640672),(718,140200685862964),(719,14093884482798926438455),(720,3579082717203525869585),(721,140204712845519),(722,1117016417478754424),(723,17114456257),(725,15101255863),(727,118759403626629),(735,4340911071309336057725965411213337),(738,1013423728363749521),(743,16980582569),(744,139103321890973),(747,1139514613868953628),(748,732948758678933967724783665156),(749,1022615248536987143355796742169),(750,140204712624301),(752,200118431744044),(757,1153060607593291949),(758,140204444541142),(760,981900731069595794),(765,1002816059063645395572853194758),(772,9445881510652964102334),(773,4381532852078096414519323231780889),(774,1040455772629491847),(775,140204511453359),(776,1144045712428351662),(777,8523368657784918974599),(779,99135754568068320811597892),(780,8523409190731657134287),(781,1148555906574942260),(782,15503909071),(785,869295345343234198),(786,1788009870600118281),(804,14094960859603549274190),(805,140754200363233),(806,1013430327178879111),(807,136903694205052),(810,1585320401457242144),(816,1144052860663316666),(820,972895730300821651),(821,1153045214162165920),(822,17114652807),(823,1135044010865295384),(826,49185776757595423351162303276212625433),(828,4095636594410358423596),(835,8191178622027387027601),(837,1157563659545428159),(839,140750441676957),(843,1265581320789745686),(845,123708011618464),(846,106115557081140),(848,1139510219648098409),(849,436896997912608790),(852,2398355975300804952081),(855,139103120875677),(861,139654687866976),(864,1751936540138848260),(865,463918594066292758),(867,9408852906269715611783),(868,8191322743263783526545),(869,1787965337157812228),(870,138555175993397),(871,1823994134176776196),(872,12101532530699741241369),(873,1842008532686258180),(874,945855437886111891),(875,1860043274644168726),(876,31435871731111196889497625),(877,14698610845),(878,14497120403),(879,307041169708493862060008423452),(880,139104932913249),(881,1765453937969848326),(882,3318031),(884,3547409),(885,1139531663682019473),(886,3252501),(887,12987079838376621506589),(888,4685765761687045324832),(889,10920940888539839766533),(890,25994340335139282386731012),(891,1153060608666992819),(894,3449113),(896,3514649),(897,3547417),(898,3318043),(899,3350811),(901,3416349),(903,3547421),(906,3350821),(907,1139528366354800704),(908,140204713124047),(910,3350823),(912,3449129),(913,3481897),(915,3547433),(916,1769972931565568044),(917,14352044320389790793794),(918,1783483730447679532),(919,14499618272979467206722),(920,1819512527466643500),(921,1842030525603495980),(922,307041169708493860410606764060),(923,138550612819992),(924,138555177050165),(925,1176501089039917271056484411686916),(928,18135842811238431282331656),(929,3449141),(930,1396185707164606511),(931,1337638912679927846),(932,1400689310483095607),(933,1153051262549884977),(935,3547447),(936,140204712845505),(937,5152286701149666038394332898271368),(942,3547457),(943,37782916774043986040168465),(945,77077507502626044578029774),(946,3285317),(947,3318085),(949,3318109),(951,3449161),(952,3481929),(953,3514697),(955,14942340130748496445506),(956,16712007873),(957,7674552683927042113669),(958,80273342496875),(959,756685010740740136),(960,864771401797632064),(961,12282208403),(962,12618144956902162227225),(963,12282405028),(965,139101174472881),(967,1540300898059345990),(968,3579082717201176887313),(970,1134987379439861884),(972,1474681),(973,1143994578694602878),(977,11806353092076122742801),(978,963850593599782998),(980,2040033),(981,7647018130941633363885788957450248),(982,3481959),(983,140754468438203),(986,4021867631414518071340),(989,11806208965891655467037),(990,819735405523927094),(991,38386604799000266578067481),(993,1035908187637710950),(994,684627416702812184),(996,7342659925882862485639),(997,139103322177746),(998,435579043268545366038795617218795504050182),(1001,1008886589873487968),(1002,569503199117631917162293690502),(1004,3416445),(1005,7674638254518985392264),(1007,12953575605),(1008,12102523335812707876934),(1013,139103321989303),(1015,968389382498730167),(1018,932349587209011350),(1019,657604719426961424),(1023,1153060605781328060),(1024,49183545378064469805294298936626954244),(1027,77379738826909367880048808),(1029,140754468479133),(1031,104465886683271),(1034,106115154288692),(1035,1135033558257049705),(1040,7305658333200229924999),(1045,138553498476640),(1048,14497194163),(1049,1117012568181407864),(1053,1139537163924217958),(1057,16980385945),(1058,1139533865389334624),(1059,869298093988085913),(1060,29319919527919614054105110),(1061,13208337187765825708079),(1062,9297915703653281800232),(1063,140203236532443),(1064,1153061707239055532),(1065,65969876568185734030741041998471602201),(1066,77078282337941882249027756),(1067,8781663611061588770958),(1068,1035913684323213340),(1069,4685909891719199383574),(1070,16711999703),(1074,9150409303414520447096),(1079,633900261816956552704962044024),(1083,123617277219031559224901678),(1084,1153058409307185215),(1085,29319919473846178935898129),(1086,17114652870),(1087,1044962121573064870),(1088,15503491181),(1089,16711999681),(1090,103366241058963),(1091,4464580475937247166496),(1092,343041183825124270416954348088048063971464),(1093,1121517265642356889),(1094,84628017399257081986621460),(1096,972878136772599943),(1097,572008833883758614),(1102,9445795929614452318384),(1107,1139537711398584407),(1112,9445881522748464226476),(1117,1135012671361720476),(1119,1153052362061652173),(1121,1860056472474886199),(1122,140754468700329),(1123,15089828501747556081668),(1124,12148088979),(1125,140203236442318),(1127,1116972980930379896),(1129,11806488200064876675101),(1131,8191223667918795579534),(1135,65288193085858804527054980),(1141,1035947775090065607),(1146,9298023796647515365416),(1151,12617924660),(1153,1860056471401144375),(1155,93096733982823850900365332),(1159,188023401332823),(1160,626473226892776309469433274421),(1161,2892057),(1162,7896071240446439505981),(1163,104465887043734),(1164,9408884439714182652111),(1165,756672915240050728),(1166,38388006751547118584045593),(1167,1585336894333091919),(1168,3383639),(1169,2810185),(1170,3383607),(1171,18740379517029239962648584),(1172,968382234062151812),(1174,36890438121090861197796418195944579080),(1175,8781695141208057848015),(1176,4685765761687045275670),(1178,140754468946140),(1179,15570739333),(1180,141304223498304),(1181,154487692648470),(1182,9298023808193461977243),(1183,12102055019727188181000),(1184,16846127320),(1185,1010196854899879905402200621122),(1186,120960775692421),(1188,3383679),(1189,84122774044758),(1190,4685909891718998056985),(1192,1148541614534819993),(1193,1134995625105686592),(1194,12953575596),(1195,2433812451097579026170440964862497454156446944646926483460),(1196,1116981226327769152),(1200,140204712886460),(1201,1148557007965921461),(1202,29319919505397767626555414),(1204,38387453493361538668937248),(1205,138553900974133),(1206,77380550740367534090862716),(1207,1153061709118365889),(1208,869298644213735593),(1209,140200014921878),(1210,139103792021700),(1211,3579091739247999762464),(1212,8032705751221024315005588545470493),(1213,3514721),(1214,2892097),(1215,12987070831177568067609),(1216,9445872506200542118052),(1217,1720444882952658999),(1218,69521499201579596099428377),(1219,176475777458214),(1220,7010469897823791005838),(1224,140754468700348),(1225,262470492037476332793191841836),(1226,12617949331),(1227,1153027620231151785),(1228,1044962122311000230),(1229,1153061706366836926),(1230,4685896368825488080928),(1232,1148557006153883817),(1233,1153061707440578750),(1235,972863841443577991),(1236,139102718148765),(1237,38387453349227657217417241),(1238,1153061709118447799),(1239,105015844151461),(1240,3416373),(1241,999917878962151559),(1242,140200686092433),(1243,50780788071051228418719876),(1244,1396185707835744278),(1245,11806353092076257116189),(1246,15100993689),(1249,999919528296767623),(1250,21542936680),(1251,17181941979),(1252,3383655),(1253,1139541563179540688),(1254,31435650401707508222795784),(1256,11806208974137992618001),(1257,9445746394417134674080),(1258,17114652838),(1260,1540300898462031959),(1261,3579091739247999451158),(1262,31133049881308641494245398),(1263,14429659269),(1264,127558517137613),(1265,138548666081304),(1267,1396185707835744294),(1268,1855518784765788192),(1269,2629929),(1270,42207532655818064223487422742362464392),(1272,1153045214363582624),(1273,314467903397302783790098489373),(1274,139102718148813),(1275,176480139853886),(1276,3449175),(1277,3137879),(1278,139102919516317),(1279,227055460081734),(1281,31435650392705809076453384),(1282,31435650401713008331194376),(1283,1135030815584911414),(1284,572008833883758630),(1285,83572547723273),(1286,139100905971886),(1287,812120100425360858483253100548),(1288,3837346153530684653636),(1289,15200680120022714261529),(1290,12282405017),(1292,628940642424331266672850813070),(1293,12282405014),(1296,3514711),(1297,2810167),(1299,10330568516987066195975),(1300,16980435108),(1301,572008834085085222),(1302,123709958053911),(1304,1589806406750928928),(1305,29319919527907518889558048),(1306,11806353092076257017881),(1307,9150346253019401756792),(1308,1153052362061512877),(1310,140204444549335),(1311,1477237858623922246),(1312,1265581320789680160),(1313,31435023104310517017395208),(1316,1261090910939324424),(1317,140203638923455),(1319,138004280025261),(1321,10330613552982870114321),(1322,1017933926738911410),(1323,17114833084),(1324,32947139699609123953328172),(1325,1071986469256175665),(1327,103366375415972),(1328,238048428613670),(1329,15101264077),(1330,680100174420697129),(1331,19647258394216945212899336),(1334,31435650392705808942235656),(1335,140754602909886),(1336,14610298737421724516418),(1337,9298023809293577765020),(1338,103915996954781),(1339,77379554481081215765487776),(1340,1143993478645817425),(1342,120407261945996),(1344,756695457309204614),(1345,12148162733),(1346,126457864577158),(1347,572017632728588375),(1349,31435023104301719850500104),(1350,8117414157133615865989),(1351,2040001),(1353,92368640614409),(1355,29319845686869884097691656),(1356,2576128492272046993798201755557932),(1357,864776896871931929),(1358,257506036793998641153001570312),(1359,3210048738393241862152),(1362,1139534415682830481),(1364,10330424401798990340103),(1365,10920940901734180749329),(1366,2629913),(1367,1116972980930379901),(1369,1720444884026351671),(1370,122060287959190),(1371,990895283725639825),(1372,127558516768901),(1373,1261030437799796758),(1374,16712007895),(1375,10330415394599735599109),(1377,62870636653085369849487502),(1378,990895282853224595),(1381,12987079838376689066064),(1382,141303955308597),(1383,138551350526005),(1385,8191223664071176011918),(1386,1157563659410440256),(1388,14765670533),(1389,9371909852130196578344),(1390,29319661214925547374821384),(1392,97867072192659),(1394,124258908332187),(1395,12148162693),(1396,140754200363161),(1397,139654889193525),(1398,136904365940932),(1399,11806479192864883712025),(1400,14497276100),(1401,1337586683192967176),(1402,10920940892388331929625),(1404,9445602264933125587089),(1405,16711950551),(1406,936844940499099784),(1408,1585335794821341216),(1409,16712007905),(1411,14631420101),(1414,1013430327178879174),(1416,9150553435095270719608),(1419,17114800344),(1420,140202833797270),(1421,8338919220998489505949),(1422,139103322210492),(1425,1153027620231045280),(1427,140750441906336),(1428,9445746397715736682656),(1430,9445746394417134690464),(1431,128107601871013),(1433,16711999704),(1435,139104932864215),(1437,16711950529),(1438,14967038149),(1440,1153027620096893088),(1443,29319919527907518755242016),(1444,1148536114761842854),(1445,6715317434062517510165),(1446,1148517422460141725),(1449,15101255837),(1450,140754468946108),(1453,4685936917165254303791),(1456,15235195044),(1457,15503769766),(1458,12101532540045590077457),(1459,824256598411124871),(1461,139105067139268),(1464,100617462079638),(1465,38387453479834795660148768),(1467,999899734335553686),(1468,999917328870719671),(1469,8117414159882596360325),(1470,1148524020133961878),(1471,140203236270257),(1472,136903627415685),(1473,2097401),(1474,139101174472878),(1477,118759538032793),(1478,1153061707239112876),(1479,9298194926832661831741),(1481,1013430876867543236),(1482,138004548583588),(1484,1153061707238981804),(1485,14430011545),(1486,14094467165),(1488,14942159953224739758086),(1489,9445746397716005191887),(1490,123709554925721),(1491,120960775667844),(1492,1153060608666992797),(1493,12101532540045724098568),(1497,14647012062339038109700),(1498,1720444883154198590),(1499,10330361346456203501573),(1500,8782540868951955669640180626825224),(1501,17114800353),(1502,17114833116),(1504,118209647976595),(1505,9150454357554480742416),(1506,4685909895569302077472),(1507,1396149973036507155),(1508,123709152592029),(1509,423386195876323335),(1510,13208337187766832390185),(1511,16711876777),(1512,9408884439714115485872),(1514,1153060607593193646),(1515,14497276037),(1516,1117015317564457080),(1520,257520848090832964249748480025),(1522,76170591772475986719899784),(1523,4827787959666002072814074915397640),(1525,139102650605721),(1526,1117010915222388856),(1527,210015244132399),(1528,1720444882952527919),(1529,138548666638360),(1530,9445881489759759892637),(1531,140204712845493),(1535,9445881522746182525024),(1536,9298127387684947132540),(1537,7895967656007152246870),(1539,108211847831768195266109472),(1540,869298644079050780),(1541,1049457474527527093),(1542,4464580457792821952520),(1545,139103322169497),(1547,9445881489759759950000),(1549,168797668150216573936684183442075429158916),(1550,136903963377829),(1551,140754468380829),(1552,210015244607582),(1556,14765711556),(1558,1157564203729944616),(1559,11806488233050628382752),(1561,19949194611138482535448580),(1562,108312969494662),(1563,12101532540045589946385),(1564,76473118397796776538341508),(1566,14765711429),(1567,19932323944),(1568,136903963287748),(1569,4464580475937112850464),(1570,968378385771675814),(1573,136904097587335),(1576,547235391754325861582085693575),(1577,932341890627543180),(1578,127008023109777),(1584,981902380337037398),(1585,9445602263833748308143),(1586,19647258394221893283684372),(1587,257520847020840731086673985561),(1588,1148548762098712766),(1589,9150287690829337731133),(1590,1950094376940568608),(1591,122060220711062),(1592,544758600885731275451612266504),(1593,519972560299795235629690440237428496515116),(1594,19647332235236435579535368),(1595,1589840494832894014),(1596,9335115471767049961629),(1597,227053312335894),(1598,140202632290476),(1599,31435023095294520595759112),(1601,36573843402994766265679897),(1603,1153027620231151761),(1604,9408979024648782938214),(1605,1116971880478351369),(1606,124809201172684),(1607,1720444884026400823),(1608,31435023104301719850483720),(1609,1477288986652753928),(1610,1135030266232430748),(1611,140754602934444),(1612,122408425186410819356295234),(1613,119688342092277903713206338),(1614,16711909591),(1615,1153051262549876912),(1616,4685896380920317272089),(1617,16711868612),(1618,2040023),(1620,12987070831177568362525),(1621,12953534641),(1624,1144032512986611838),(1627,176475777458198),(1630,38387859353261304466300969),(1631,2576123542324171682469133957726216),(1634,2941209),(1635,9445881514501724569745),(1636,8117490733720645378193),(1639,140754603163823),(1640,99517749117085),(1641,2039961),(1642,6493974569610130817159),(1645,628945781760990156851004973196),(1646,1000352269719158940293994381341),(1648,1396172513696210991),(1649,421967749342159459622661945971799740268548),(1650,1724939137402593367),(1651,7674638256168252850309),(1652,16980582615),(1654,140754200223897),(1656,213312571277356),(1657,1585320401456799761),(1658,1040453574143393927),(1660,756688860172288040),(1661,1139548160517742812),(1662,139104999973084),(1664,140202162528413),(1666,140204444418241),(1668,3800466180031243804704),(1670,1148557009173881022),(1671,972865490711093381),(1673,227056064118871),(1674,16846127300),(1675,126455112474729),(1676,118757994471559),(1677,9482599337521778466951),(1678,13154820265),(1679,12282404997),(1680,62870636653085369849487496),(1681,14765744324),(1682,7674764365205163180177),(1684,127558516908205),(1685,89464348038143194538647559),(1686,16980025501),(1688,4685936918816333946912),(1689,15839584420),(1690,2089209),(1691,720660063086321797),(1693,6457112614906776092808),(1694,824251100920053800),(1695,118761685827734),(1696,2072825),(1697,8486358058452854882472),(1698,732917933985560745725237952520),(1700,136905171460193),(1701,139104932782273),(1703,38386973832958182852599828),(1704,106115020243117),(1706,154488296628246),(1709,188022797295683),(1710,100617462063261),(1711,972895730301067399),(1713,4612122917624860639254),(1714,4685909891719199383577),(1715,1540278906014588953),(1716,7563957791726800871560),(1717,1148517422661345425),(1718,17114800360),(1720,100617462005910),(1721,136904768757976),(1723,139103792021668),(1724,96725429056282854917668884),(1727,10330613566177009647636),(1728,136904701239393),(1729,17114833071),(1732,1139547059999326328),(1734,17181909145),(1737,9445872504002324045969),(1738,140754602934447),(1739,1148545463832068262),(1743,1040451924943102099),(1745,4464580488032411901977),(1746,9335065933273747423377),(1747,12148162621),(1749,9445795937860856701104),(1751,8301967182757513920662),(1753,17181909161),(1754,12617949353),(1755,1153061709118496990),(1757,972895731106570390),(1758,16711950505),(1759,981889732597473426),(1764,1153060607593291933),(1765,118760209064086),(1771,140754602811582),(1772,1139548160517439645),(1773,1697904892972556313),(1774,1477295583722520584),(1780,38387195238940657437827113),(1782,1135026966690889852),(1786,1585389678407458848),(1789,1139538264174731440),(1790,136903292125337),(1792,4464580457792821968916),(1794,16711876801),(1795,4058752127205888016406),(1797,14161453220),(1799,572023680109625406),(1800,17114800359),(1803,9445746397715736567953),(1804,1540278906014343187),(1805,16980386007),(1808,1540287703248216083),(1809,3468379716618840866835),(1812,140754602811567),(1814,1540282755445891091),(1816,9371914347487110922366),(1817,188023401275414),(1819,1315079681783144452),(1820,123708011389064),(1822,139103322169540),(1826,14905446628856175190060),(1827,15235514564),(1828,1585320401457225760),(1830,119305065381912),(1831,136903760986136),(1833,8276094660117651752209828521984032),(1836,1134986279256858705),(1845,981897982156128310),(1849,864795044384989340),(1851,119687567288493311217205314),(1853,14905446628856040955950),(1856,981897982156013608),(1857,1071984270166999175),(1858,1720444883556900943),(1862,12101960385859286278169),(1863,8486358058453056209064),(1864,2150098845719447346883892655210500),(1865,89464975227449398050234376),(1866,118757994471447),(1871,262474118076930293647676858374),(1872,176478529241175),(1873,1071984270166999111),(1874,1441256888481579040),(1878,14905541226988472623148),(1880,104465887043737),(1882,1261023840260243473),(1883,972863841443651719),(1885,1117016417612955768),(1888,15089914069593136472110),(1890,2535563670948496279326200072478766),(1891,1148557005885464733),(1892,17114325164),(1894,5756032705080064180249),(1897,88520953921552),(1898,756693258352263196),(1899,515045625780947561594479673489),(1900,103366375415977),(1905,95669055627419),(1908,12819292332),(1912,981897982155915292),(1913,106690655276233193636855816),(1914,463918594066292761),(1916,14905446628856040898589),(1918,140754602811564),(1919,16980582625),(1923,6494042136800291659911),(1924,1008906931979452512),(1928,1040424433662099591),(1929,1860056472005386327),(1930,141302344679488),(1933,1116993323036344440),(1935,9408956470916921106552),(1937,8486204919017993150497),(1938,140754200354985),(1940,1116976830361927800),(1941,1139534415548506272),(1942,9445795929614452129967),(1944,1585320400316006429),(1945,1148554259388268664),(1946,11806488200064071442464),(1947,9150337241971252297848),(1950,628940642424331268322118254734),(1951,99517480599709),(1956,139103053660188),(1961,896316943107244164),(1962,170435509936150),(1963,194070715285591),(1964,1135007721545826428),(1965,9150598490336890814584),(1966,1153052360450637997),(1970,7674777876553801015432),(1971,9150661540731674001528),(1975,8560329682332012560534),(1982,851279296895164548),(1983,102266125279367),(1993,1153051262549614759),(1996,77380661434360917910806648),(1997,8264843959344669401113),(2002,8191178622027588354190),(2003,433311053604868139712348897324),(2004,512560070679870683213390626860),(2008,1153060607593136285),(2010,74959046177398833338679416),(2012,139103388999849),(2013,1261043631469527057),(2016,10330469431197724491796),(2017,702645111263600673),(2018,16980582616),(2022,633900261816956547207403905144),(2031,9224371956933029675195),(2033,824256599887757462),(2036,1139532215585407016),(2039,544958097047887892),(2041,8191286718314249896081),(2045,25233924137),(2046,1540300898059345987)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2543894 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbc190869f10f1 0x131c0c489210f0a 0xc86441886102be 0x223409a80e507d1) (w 0x1453883210df2 0x3fc0c48a9b060e 0x220c430815f098e 0xc8613d882910da)) (q (w 0xcae28e84eb13b5 0x1d3c38182971119 0xcac1908f310f4e 0xca443088290d46) (w 0xc1c002858d01fe 0x220c13d8a9b02be 0x238a14bc189098e 0x17b4370802f0b7e))) (q (q (w 0x57c14b8d490be6 0x9ec4418189098e 0x6261918b330982 0x9ee77c80fb0bf5) (w 0x156214bc75d1d49 0x17e44b4432198ee 0x6fc35c868e8647 0xcae1038d968653)) (q (w 0x6246a0885d0921 0x836291820c8847 0x5f40498c531bd9 0xd3464383b512aa) (w 0x294c40282e51b02 0x20fc0df820d0df2 0x3c944398d4f01d6 0xbc42d88b50d72)))) (q (q (q (w 0x62410085c31c22 0x131c21180ff1a82 0xbe0c4864302be 0x57e247811f096d) (w 0x1e020bec1a91d99 0x220c4c11f024a 0x1f5418a400986e6 0x34f47748a81011e)) (q (w 0x1e1c50d8a830246 0x8360de82e9005e 0x2eaa1a6c3d519cd 0x3f7a211c7ed1526) (w 0x2247c48d0a82 0x14fc740435986b2 0xc9e19386608923 0x21c211bc051046d))) (q (q (w 0x372a263ca8f0c7e 0x18fc48d451d822a 0x21c42dfc8670b1b 0x1d4443945c3951e) (w 0x170e43a85c3098e 0x126a2e3c54b1fe5 0x1e2c1dc45ed8c66 0x187468b43b9877a)) (q (w 0x1ab669687988d1f 0x1b243bf82630699 0x3be2131c783037a 0x59e4dd83ad02ce) (w 0x99c143862502b1 0x3be411a81470036 0xdc41bd831b0346 0x1ddc538876102ce))))) (q (q (q (q (w 0x6dc79886ef0e56 0x106c436886310c2 0x27243e8875d088a 0x1f3c4bd87730f8e) (w 0x566414886b0c8e 0x98c0ac81c915a5 0xfb422a84610846 0x49c5bc83d907d6)) (q (w 0x151c32387cf0ee6 0x339c0434159890e 0x11540e48263819e 0xb94127812b07da) (w 0x150424088ea88c3 0x14c0e481a1019e 0xb9423083f70096 0x1dcc1ec824f0846))) (q (q (w 0x246a362c6470f9e 0x19fc4338adb12fe 0x1b8632387cf12f6 0x2f1c06783e91bb9) (w 0x326c1c4885f0392 0xdc41fb804b1c1e 0x1b8479886c508c2 0x21b443188290356)) (q (w 0x93c4bd87d10e9e 0x1f3c3b9842305ca 0x21c41ec85c30c8e 0x12c5424461951e) (w 0x93c0498ac3018e 0x93c54282628b87 0x25540a781988d8b 0x14c067848111d6)))) (q (q (q (w 0x7542e186c50096 0x93c21182e508c2 0x1f3c3b983d90256 0x75654788710c8e) (w 0x30b42b0838d0771 0x246c43383eb1fd2 0xe8c0e484c710e6 0x1f3c3b981d50846)) (q (w 0x2a3c43883d90c8e 0x1cbc3dc864883ab 0x2a34562877e88c3 0x2bc1aa828a898f) (w 0x6f42ad846b04c6 0x30f420146e1856e 0xccc62186e10aa2 0x6dc09581bd098e))) (q (q (w 0xf64273842312f6 0x218432387cf0ee6 0xfc4017887103aa 0x34c099877e8dc3) (w 0x19c02f840f0da6 0x30a41e78407089e 0x25ec0db886d10c6 0x1dcc1ec8a3f09ce)) (q (w 0x75443086470f9e 0x13ac1f8802f10e2 0x682227c6e11052 0x12c02980cf1bea) (w 0x185c25246e18152 0x219c268849f079e 0x4ac2a784e7089e 0x1f3c3b987c71242)))))) (q (q (q (q (q (w 0xf6401788710c8e 0x4dc01380f2889f 0x39dc37683e9080e 0x15dc09940f39c32) (w 0xfc45e0877f094b 0x218c079886707d6 0x24843e8870310da 0x157423785590f8e)) (q (w 0x56c4bd81b7089e 0x218432387cf0ee6 0xf64017887103aa 0xbc43886410002) (w 0x2fdc06e82c881e7 0x189420340dd90e6 0x30a464d83cf186a 0xc145fb8fe910ea))) (q (q (w 0x21b44318333109a 0x11bc2ac877307b2 0x157407983f107d6 0x191c3e7897b089e) (w 0x21840db802f10e2 0x18fc06e40f383aa 0x190400080f31906 0x754430802f10e2)) (q (w 0x37601788710b7e 0x168c1a481850921 0x14ac340816681e7 0x20a21f8cf310eee) (w 0x448d83f11a5a 0x218c3208597180e 0x1f443ae83d910da 0x1f3c4bd87c71392)))) (q (q (q (w 0xfc643988610c8e 0xfc2227c6ad10e5 0x45fb88750a3e 0x37443581b70c82) (w 0x219c43981d510c2 0x56420e43f19236 0xdc416480f50636 0x3cc0b38e0110ea)) (q (w 0x218c27587771836 0x37443583d910da 0x1f1c4e487d10eba 0x392448d886710e6) (w 0x156c236855909ce 0x1f3c4bd81b707e2 0x19c0ea88610c8e 0x11740cf441d80be))) (q (q (w 0x25451a8e8106e2 0x33c06482b707aa 0x107441481bd13fa 0x1d7406e824f00b2) (w 0xf643b984230fa2 0x11ac48d886710e6 0x25ec0db83f10ab6 0x75443086470f9e)) (q (w 0xfc42ac84e705be 0x6dc1ec891b10ce 0x191c3e7897b0ee6 0x32631f81d510c2) (w 0x16441618339075d 0x6f437086c481bb 0xeac1d78371056e 0x6dc09580dd05aa))))) (q (q (q (q (w 0x20a40178a8f10c2 0x1cf423987ed09e6 0x13bc431846d0eee 0xa2a06ec4e910da) (w 0xf5c3bf419f8f96 0xa2e23e830e83ab 0xb0e2f18b0702c1 0x37a16ac549192d)) (q (w 0x1f6a16fc4c1090e 0x21d41c780591ad6 0xbc43580ff04ca 0x2a3c43081b70002) (w 0x83442f430f9052 0x33cc3f68095061e 0x156c414846b07be 0x4017886b12fe))) (q (q (w 0x2a3c43081b70256 0x286c42f430f90ce 0x38a1f8c0f501fe 0x1e7438189211c5a) (w 0x358c436830f0f4e 0x21ac000842507e2 0x2a3c43081b7005e 0x34d456d40e390ce)) (q (w 0x38e16f887301c6 0x26ec6a1869f0591 0x144c4148a730736 0x369c328857f093e) (w 0x363441882ff0602 0xbc071880d099a 0x38e0008a8f10c2 0x217c2cf869f10e9)))) (q (q (q (w 0x144c539839b1a86 0xc04328857f093e 0x13346c6883105fe 0x2a3c430802f101a) (w 0x252416f800110ce 0xa6a17fc0e30eaa 0x358c09a86a31c42 0x1bf417f81b707e2)) (q (w 0x38c3aa87591242 0x21cc43688630002 0x219c2128a8f10c2 0x38e017886b05be) (w 0x19520e8c4e903a1 0xf4c24f429b8a42 0x190c07142df8a26 0x25ec26740e390e6))) (q (q (w 0xc3e48b800085ff 0x1a7c1748a8310a1 0x106c29f8762883b 0x12462a38e808847) (w 0x47c0ea453f89b2 0x38c29f81e71896 0x217a08fcc9d1946 0x33e469e880d1942)) (q (w 0x75628d886710ea 0x21aa176c2ed0001 0x4fa29fc02f1a12 0x152c266877b03aa) (w 0x6e40db87ed101a 0x119422b853f034a 0x139c26c8e810a32 0x38c2a78a8f10c2))))))) (q (q (q (q (q (q (w 0x75628d811f10ce 0x133468c83e50289 0x21840d281b7101a 0x222a1f2c001151e) (w 0x119600084cd183a 0x3740c6819100ad 0x29d46708179098e 0x83457e885f0466)) (q (w 0x2184017886b037a 0x20a4406851b151e 0x1d3c3ce846b09e6 0x2a4c3c689210eba) (w 0x25941c784ab00b2 0x20341f8853f07be 0x21ac00083e508ca 0x754321851b005e))) (q (q (w 0x37608f886710e6 0x2a4a0c6cd1313d1 0x32841c7885f041a 0x2a3c430887515b6) (w 0x219c017886b07be 0x35ac7b24191901a 0x164549846b037a 0x7561ef838f12ca)) (q (w 0x24c22d8d3d046d 0x171c06380cf011e 0xeac1d78371056e 0xfa4710878d0eba) (w 0xbc435886300b2 0x31e0588a8f10c2 0x1a7c301847b198d 0xf7c0638a8b0b62)))) (q (q (q (w 0x217a063c02f10d6 0x1fb4251803d083a 0x374547886110e6 0x31a01ec11f10ce) (w 0x7542a8803d037a 0x29c40c8840d1d02 0x119440683f10d46 0x21b443186430002)) (q (w 0x219c071802f10d6 0x13bc27484e7023e 0x31e43984f31052 0xa3c5a68ab70079) (w 0xfc40c886a31326 0xce40008465101a 0x31c199833f0686 0x2a3c430886d10c6))) (q (q (w 0x13a4273811f10ce 0x21cc279882909de 0x25140198888807b 0x1b6c3bf84c71d02) (w 0x13341578eb7093e 0xf943f6880d05ea 0xf40d281b9036e 0x218427384f31052)) (q (w 0x21cc06e80e3151e 0x4fc6878cf88067 0x6e43f681a5099a 0x2a3c43081b7101a) (w 0x103456d853e807b 0x33e2063ce8110ce 0x40a2813f0b5e 0x75634f8dd68323))))) (q (q (q (q (w 0x3b5426686430321 0x293c764419182b6 0x180c34f81d50d1a 0x219c4ed8adb0b92) (w 0xb9c00083f1041b 0x38c0638191101a 0x21cc08f886701ba 0x26ea063c03d0066)) (q (w 0x1a4442f8371196e 0x218432d869f083a 0x2b6c4ed4191951e 0xfc41068e810322) (w 0x3ac4164419190ce 0x836547886106e2 0x2b6c10689f71375 0x34d4547886110ea))) (q (q (w 0x190c0008191101a 0xf406388f51052 0x38c08f80dd0066 0x29ba019ca8f10e6) (w 0xc480403d873a 0x37635985ea818f 0x38e1ef85b31b45 0x47e0d480eb1af1)) (q (w 0xb64561818f02f5 0x2a6c700417b92aa 0x6461b18000831f 0x20f9c1f30001) (w 0xd2c000420d8602 0x8de1ab80008467 0x2164c3030001 0x7e400042d9860a)))) (q (q (q (w 0xb9e174800083f3 0x2174c2f506d5 0xd4400042eb85d6 0xc0e1a980008603) (w 0x20fdc1fb0001 0x80c00041ff83fe 0x81617a82048407 0x2182c3670001)) (q (w 0x286c000434394be 0xd4653a80008697 0x21a9c7870001 0x2a0c000435796fa) (w 0xd9e539800086c7 0x21b5ca0d0001 0x2b9c00043e596e2 0x107657c800087e3))) (q (q (w 0x222dcb610001 0x232400044659782 0x12ae45d80008947 0x2263cbf70001) (w 0x3024000453f92c6 0x15de66880008a97 0x22e3cd5d0001 0x2b400045eb9b6a)) (q (w 0x185e36a8000815b 0x2312cd6b0001 0xec400045d18ba2 0x1a0660f80008763) (w 0x2356ce8f0001 0xbd473946c59a3e 0x1b866b880008dab 0x2376c9710001)))))) (q (q (q (q (q (w 0x2d34000472f9a3a 0x1d8e76c80008ea3 0x23bdc9a10001 0x34b400047859e7e) (w 0x1e2e17a8c388f0f 0x23cccf1f0001 0xbd408447b99f72 0x7e00f80008213)) (q (w 0x23e5cbd50001 0x1a6c00047d5926e 0x1a8635080008d37 0xdb23edc2f5114d) (w 0x302c000436d85ea 0xbd617a8f7c8fc7 0x23f6c9950001 0x28540004387870e))) (q (q (w 0xd961b280009063 0x2426cd290001 0xdc00042fd85fa 0x21767058000806f) (w 0x22d7c5af0001 0xcc400047378e6e 0x3600680008663 0x23efc7df0001)) (q (w 0x69c0004879910a 0xbee17d8000834f 0x236a000cd510001 0x4743d2488387c2) (w 0x1b425948858246 0x17245b58b548967 0x222e6a088e29113 0xbac31e488d8c86)))) (q (q (q (w 0xc0416448a78cba 0x12fc1d448bb85d6 0x12d625a869c8753 0x26da464c9c91799) (w 0x20cc16781c518a6 0x55413680a506de 0x3ca430b83250296 0xf4c24988f5919e)) (q (w 0x34cc0b0804f0406 0x1a0c2ef88f70be6 0x24844a48667121e 0x2b2c3cf879d0fb2) (w 0x1674167890b0a46 0x1f7c0e282370d3a 0x39342a786630762 0x13e19988230c86))) (q (q (w 0x227c1f0859f1215 0x1b8444f43e18af6 0x38cc5e6820701ea 0x23dc1ef85b70b36) (w 0x12ac321887107c2 0x1e7449089c91292 0x22cc1cd81b10aba 0x198c41e84f3009e)) (q (w 0x2e92027c6431c9a 0xce443b43e18996 0x136421988328673 0x124e10786f08867) (w 0x1d6449086fd10a5 0x1eec75644ab8eaa 0x1ddc53884ab1376 0x13c427585230362))))) (q (q (q (q (w 0x1b2c5d08e228b3b 0xdd4756872d144e 0x26ec3dd8f35176e 0x6c42ce84dd1482) (w 0x392463944dd8a46 0x29044a487a70dde 0x3cd43dd86f90e06 0x1a0e0728e228b3b)) (q (w 0x24242ac84e71779 0x16743d3890b1952 0x23f425585670e06 0x32fa255c683119a) (w 0x704286459d8582 0x1f7e727813e8a1b 0x29c2429c5b30c8d 0x3b409686cb1c92))) (q (q (w 0x23bc50388e2825b 0x1fac2d587168d97 0x1ad427e8a768fd7 0x12fc71e8507039a) (w 0x1ad63f58895111e 0x225c0938641061d 0x1ad636586b511b2 0x22d425086410019)) (q (w 0xdec1bf86b50006 0x46c1a5437f86e2 0x98e24182628237 0x1ad617086a7182d) (w 0x128c1d88c031c71 0x238c682822a8763 0x18fc726422b86b6 0x4ac1ad88e30456)))) (q (q (q (w 0x1a9c16783b68457 0x7fc175838504da 0x8ae11582d911fe 0x238472687e307e9) (w 0xcc421043858256 0x23fc31d83851152 0x1f7c687894a8663 0x237a0edc12b03b6)) (q (w 0x76c1eb83b31a32 0x23847268dfd1b1a 0x238c1d8812b0c7e 0x346c6c641db86b6) (w 0x18fc09588e11c9a 0x18ec24583f10f4a 0xcc41ad88e303b6 0x65c59341db9152))) (q (q (w 0xa920cbc6b30772 0x6c44dd8f350f76 0x17247278650854b 0xe16470812b0663) (w 0x19041c243b18c7e 0x219c2da88828767 0x8ae1d9822a8773 0xe1431f8a5711c5)) (q (w 0x13fc7148c608767 0xdac34c8bbd030a 0xe1431f88e30766 0x16d61768ae08767) (w 0x92a3efc7a51296 0x16e4160806f187e 0x80c3d281170ff2 0x76c16c87ed03d2)))))))) (q (q (q (q (q (q (q (w 0x16e412547e3870a 0x1e8c16087590e42 0x70c02c88d90ff2 0x76c09f8141038e) (w 0x1fae3f18333070a 0x6841d986070a99 0xdc413680af056a 0xc940aa82b7040e)) (q (w 0x185c12582471376 0x1e9402c88350916 0x70c2b5813b0fbe 0x1d7439387a30ff2) (w 0x23642dc8ffb0fa2 0x80c4a587eb0996 0xe140ed81e90506 0x23620aac7e30666))) (q (q (w 0x4361c284cb021a 0x71c273844111b1 0x43409f8499034a 0x1e9408b87f90582) (w 0xa0e1c285b91296 0x7c24e86730841 0x834176828307ae 0xccc0aa845b10ba)) (q (w 0x5560ed83850fc6 0xdaa141c3d70e5d 0x43447182b71e0e 0x1fe446d85b30c7e) (w 0x1e940a981411e22 0xccc60182831296 0x219c0fd85eb0946 0x4360ed838502aa)))) (q (q (q (w 0x22a20a9c997100d 0x1dec21041558456 0x266c2a18c6083b7 0x19040ed422b8902) (w 0x945d941db9152 0x2aec7f7846d14e2 0x238c46d84e908c6 0x22e446e853f0b7a)) (q (w 0x139c393870310ce 0x156c72485590c82 0x25ec35386930a36 0x225432387d10f9e) (w 0xef2012c5b11032 0x18ac5258025034a 0x14ba012c6a70c5a 0x1a9c31586930bca))) (q (q (w 0x18ac525802511b2 0x33cc3fc40258d4e 0x3fec3e7897b0456 0x11f4297422b8a36) (w 0xe44349822b11b2 0x8ae43388190d4e 0xee446d8c3f0ce9 0x219c44a82cf16fe)) (q (w 0xa0c11580248507 0x1ac40040259032 0x69441a87f9176e 0x1a741dd8bf5136a) (w 0x1c0c39383910c82 0x381c3e880fb01ee 0x236c1dc820f0c8e 0x942f985fd0c0a))))) (q (q (q (q (w 0x22540ed88670506 0x206445486a71172 0x1904356402582aa 0x1082035c38b0bfa) (w 0x1ae1c5806b1a1a 0x98430288b10841 0x9445486a700d6 0x1ad432086ec80d7)) (q (w 0x96454802500d6 0x22a40128a8f11c1 0x1ae0e6869a804b 0x11c20aac5b90565) (w 0x13fc28c8c8d0bc6 0x12242f841db8a2a 0x2114415422b8916 0x14e02987c88507))) (q (q (w 0xace2f381ff0b15 0x1a52116c22d1331 0xe1c18d42b58c2a 0x159c0728192859f) (w 0x59401182f88327 0x1be2011c70b1362 0x136c74041658dae 0x67a192cd170d1e)) (q (w 0x268a0cfc4bf090e 0x67c2df43b38d4a 0xee60ff82c8833f 0x10f21ddcce31d3d) (w 0x23c629442188e6 0x1504248443d8c4a 0x12462898cc88883 0xc962c6832510cd)))) (q (q (q (w 0x9b2227c63f089d 0x16640ff846b1e5a 0x139c1648fe9064a 0x1ebc4c886350cae) (w 0x30b42f1848516aa 0xd6c1d1819f10d2 0x6ac320863f10e6 0x67c434844f1052)) (q (w 0x3cc2d18fe889d3 0x18fc439858d10ce 0xfa428d897881e7 0x1c0c4bd813516f2) (w 0x3243e887cf10be 0x218c436864700c6 0xbec51445198356 0x345c19285e305f7))) (q (q (w 0xc96320863f10e6 0x4bc37a8041127d 0x1dcc07480e50a32 0x217c0ac8fe90f9e) (w 0x121c227882900c6 0xc94323858d10ce 0x3cc43a84e910c2 0x218c0cf886910da)) (q (w 0x9b228cc63f10e6 0x19ec756865904de 0x8a4435836b02ce 0x1ddc3bf8821045e) (w 0x34c23683fd0122 0x1bd42ad84810bd2 0x2a4c02f851b0882 0x49c0c7805900ce)))))) (q (q (q (q (q (w 0x146409b8f3116f2 0x25ec0ac86ef1fd2 0x217c3ae87031392 0x3243e887c70f9e) (w 0x21d4192864700c6 0x13a4430864101e6 0x121c431886d0356 0x18fc439858d10ce)) (q (w 0x113c414819f10d2 0x3646dd8fe880bf 0x130c31f8873090e 0x219c02f880d022a) (w 0x1ea4438405f8b1a 0x350401940c980be 0x17c43880c910d2 0x17e0ff83428067))) (q (q (w 0x4ea021c4830085 0xfda064c0750232 0x3ce2628b0d0c9a 0x3ca0acc171110d) (w 0x182079c02f0836 0x7fc4c040618b72 0x59e1ad89550bde 0x5c60e685071e55)) (q (w 0xe5a0c7c53b08f1 0x141c67e86330cae 0x14b4419417182e2 0x8be22c892e833f) (w 0x1d52192c5e90c55 0x1b3c0f543979206 0x1dc467441b957e 0x312220c03300fa)))) (q (q (q (w 0x2fca062ca7108ea 0x18fc411444f8006 0x11e63b1803288b3 0x131607b80fb0d81) (w 0x1bd2274cdb30065 0x1943a040418082 0x34ac20d406581da 0x14663ae87030e4e)) (q (w 0x14be0388af308c5 0x3cc40338bb302e9 0x1c044bd81370262 0x5d60fd80328263) (w 0x274229fc5cf0065 0x72c40c87f9138a 0x264419985b91086 0x2ef22a1c6b10a0e))) (q (q (w 0x146c6d245678a0e 0x6cc4a487f91306 0x206432388870f8e 0xccc2a185b90ae2) (w 0xde446289910066 0x141c44a856711ca 0x15c60b888a90d62 0x24d432b80991a29)) (q (w 0xca04cc6b10a0e 0x5c445485630a86 0x26604c8d4111c2 0x34fa28ec4c30a39) (w 0x130c08c81410096 0x158e12e80328a87 0xca2c6c63f006d 0xd6c2c645bf8946))))) (q (q (q (q (w 0x173e31c88fe8b1b 0xc3a2f5c2ed0419 0x150c15045f1870e 0x172c51b825c8543) (w 0x43212ec4a303f6 0x46446744a38a3a 0x34843a8410f821e 0x68228ecafd0c4a)) (q (w 0x12d41a684b91e52 0x8cc1ac84a30942 0xd360e2869d015e 0x188411587d511e9) (w 0x15ac1a6847b0902 0x200c5e1841d04ba 0x8cc4aa81c50a9e 0x3a544ed423386b6))) (q (q (w 0x148c0958473009e 0x71441e81af09e6 0xd6c48483590946 0x13e11b82331216) (w 0x23fc42382eb1955 0xca0d7c2d903fe 0x6541de4233979e 0x77c09f8e1705ca)) (q (w 0x346404241958996 0x77c71c84cb0b5e 0x1a720cac6bd032a 0x25541de425d8af2) (w 0x5140fd825d04a2 0x65435e81df046e 0x6ba0a2c4cb035e 0x13c47641958b1a)))) (q (q (q (w 0x1a744aa8b22809f 0x77e0d78237038a 0x1a9c02741fb8d72 0x6540ef81af028a) (w 0x1e4019404f83f6 0x5161078a4280f3 0x271a0cac5cd0065 0x96401941af8412)) (q (w 0x2dfc22a862c83bf 0x1a9c43e85fd1196 0x3d542d441fb8b7a 0xf64195425181fe) (w 0x31a41b88ddb0622 0x1d3c2fe80ff04a2 0xaf439942598fa2 0x3b041d583af06ea))) (q (q (w 0xe6c6a1425d9e6a 0xd0a188c2e711fe 0x206a195c0cd135e 0x35121a6cfc31f36) (w 0xd4c1b181e91dd2 0xfc43e243bd85ce 0x12e631f87368947 0x3ba2227c44f1031)) (q (w 0x1fea2a1c30f0b8e 0x206a2b5c7e9036e 0xc522bcc1b30372 0x3ba41a8802d1a76) (w 0xd8c47f820d011e 0xd8e17387c5005b 0xd8c0db802d1e11 0x15ac2a18123023a))))))) (q (q (q (q (q (q (w 0x20c40d282e70af2 0x8741518262805b 0xe6418a80af0246 0xb9c2bb426385ce) (w 0xb441881a504c6 0x48c08e84a2805b 0x1fda131c83105ce 0x6cc091811d07e2)) (q (w 0x150c173802d04c6 0x20f40d48822805b 0x3bc404b832a84c7 0x446df819b0a76) (w 0x2a41c98ee90246 0x10545b3827e8337 0x48c00582e70336 0xa24066400b8152))) (q (q (w 0x2a4241800b04fa 0xd340d281a902fa 0x2e418802d1dd2 0xd3400585ab089d) (w 0x98a005c831005a 0xb41a6800b0f52 0x2e091830f1062 0xc3c08e83f1002d)) (q (w 0xb40d4800b05ce 0x33600188348017 0xd9a02fc36b00bd 0x6a400585ab019a) (w 0xb41a683a305ce 0x17c39b400b9062 0xf941878ee90c7e 0x20c4005844f024e)))) (q (q (q (w 0xb9c1b383108017 0x3bfc6de802f0746 0xb41a6800b04c6 0x2a40cc400b9062) (w 0x17e3588574805b 0x1ef2066c0031129 0xabc0e78d370192 0x73c064411d822a)) (q (w 0x5f60e78d368193 0x52c3de4199822a 0x73c06481770332 0x27f42a38e6b012a) (w 0x133444f40c9823a 0x1d44d380c9019a 0x127c1eb87bc823b 0x33444f84cd0482))) (q (q (w 0x25d2064c0c9023a 0x10a427b411d8b96 0xd6c35987fe82ef 0x59a0cdc7950333) (w 0xf1c320819b0d66 0x2a3c41941678f2a 0x104c20c841f02ce 0x1e9400188ce82cf)) (q (w 0x1e541e38b9b1bfa 0x3504419419b8796 0x104c20c841f0006 0x6dc7f742418f2a) (w 0x9fc3dc803284ff 0xf2c1e484bc84ff 0x233c1e6827e855f 0x1f4c0cd87c519d2))))) (q (q (q (q (w 0xf1c0b387811c7a 0x9fe12087a50f2a 0xfa464d84c70f35 0x146c15780f5026a) (w 0x11bc381897b0ab2 0x191c2cc87d10f9e 0x233c0db83c10efa 0x1e0471e87d319d2)) (q (w 0x66c3e280e502ce 0x9043d28163002e 0x1e5413f849d09ce 0x76a00bc3c70796) (w 0x106424e80170b62 0x9043d28e3d0826 0x5e1e387950796 0x39c3e885190f35))) (q (q (w 0x3fbc7fd87c314ae 0x5840f482f50b62 0x178c2c4878b0066 0xf041e6877d023a) (w 0x33a446781b7078e 0x9043d28e3d0fa6 0x1f1400b81670f02 0x5e1e387950336)) (q (w 0x123a084c12b0211 0x151c4d9411d8cbe 0x66e093888482cf 0x15aa0edc4570865) (w 0x1a9411342418af2 0x9fe20884da844f 0x63a157c6ab1111 0x174c3da418f8396)))) (q (q (q (w 0xc3e2e98a5885eb 0x8a06dc52101b5 0xd6425a402381de 0xc46160850e81df) (w 0xca16bc2d70065 0x7cc01941f583ea 0xb86170803283e7 0xca195c5cb0065)) (q (w 0xb8c01943638b82 0xb2e165803285c7 0xca040c0810065 0x1f4019407f80fe) (w 0x1de03b803280fb 0xca0fcc1f90065 0x87c019421d843a 0x8861108032843f))) (q (q (w 0xca112c2250065 0x7f401941f783ee 0x88e111803283fb 0xca12ac2550065) (w 0x96c019425384a6 0xce12b803284b7 0x8d2118c23b0461 0x8ec10242358476)) (q (w 0x22611d8088840b 0x21a042c23b0109 0x6dc25540878476 0x95e31f80168477) (w 0x2aba1b3c54918dd 0x161a1c9c0170b92 0x190c00b43c182ea 0xf1c1e683c10827)))))) (q (q (q (q (q (w 0x2af446744298726 0x161a1c9c39304ae 0xe4c3d244338656 0x5c32181748727) (w 0x54e1c58152889f 0xf021c5c2a90461 0xf1c6fe44578656 0xf1e12b88cf0796)) (q (w 0xf1c3e28ef50851 0x113a1e3c02f0f86 0xc541338343046a 0x18f43458661064e) (w 0x2e0c34f83cb083e 0xf341e387bd05ce 0x233c01780170cc6 0x95c00bc3930826))) (q (q (w 0xc565f7824484af 0xca193c48b1791 0x13921c9c2d703ee 0x88c12b43c78cbe) (w 0x107e1958628879b 0x10a647e802f11e5 0xbc40e80a31159 0xb5c165826c889f)) (q (w 0x127e1048990891f 0x162a0cfc533033d 0x2e4a251c5e507a6 0x105413f44ab890e) (w 0x136e7238470896b 0x105420885b10bca 0x18ba27bc50507a6 0x179417086bd0656)))) (q (q (q (w 0x2a411a450f88fa 0x3c6c5bb81a1059e 0xb9c20e83f10abe 0x132c4118ef5113e) (w 0xb3e0f084c911ee 0xc41028815013d 0x27e72385888063 0x33142cb40318062)) (q (w 0x20f41a185f30966 0x27414282890c56 0x1af4221803105b6 0xf7c27b880308fa) (w 0x208c2878ef5113e 0x12ac47088f70996 0x1794264850507a6 0x27c10282ce8063))) (q (q (w 0x24422180970702 0x227c2f2803108fe 0x12ac470850f1dea 0x132c411850507a6) (w 0x312018c4c911ee 0x243c20484ed0892 0x1c2c490877102da 0x4dc37d86f90dfe)) (q (w 0x81c7f1409d87be 0x1c9c09a824701ea 0x1da414387750e06 0x27407480e50da6) (w 0xf2c4848039068a 0x345424e8cfb0916 0x10940f4820505ce 0x233447e84f70a9e))))) (q (q (q (q (w 0x1c401888b307be 0x132c4118ef5113e 0xf4c25588e111ee 0x20f404f84c90a0a) (w 0x23404a809704c6 0x14141e980910886 0x132426580311166 0x283a048c47f0172)) (q (w 0x2bd412582110052 0xf7c4fc87211c42 0x25e3b783bf00e2 0x29a048c5e50121) (w 0x1b9419380170072 0xafc41e87310136 0xa7402f89090962 0x27441d68333063e))) (q (q (w 0x113416081b311fa 0x110c04680bd0186 0x1d64373847d0bca 0x200c0d982c1012e) (w 0x233427b80710122 0x238447b84cb1046 0x22cc28283d30956 0x136a018c4c90062)) (q (w 0x105420885e50656 0xc6018850507a6 0x227c28d80f50d0d 0xf7c6b3890f1c66) (w 0x208c08480ba80bf 0xc625a80308123 0x26e088810b04ad 0x2af204ec595017d)))) (q (q (q (w 0x224400b409f832a 0x2ae2053c63b0916 0x2f61b1857303fa 0x19441a980a7165d) (w 0x3d4c6af8016814f 0x30e5c08352817f 0x3160178487073d 0x50c18b82a90469)) (q (w 0x29a084c2f10242 0x133411940a78d8a 0xc64257825a8217 0x87413641118636) (w 0x5347bf80168287 0x52e0ce81a10296 0x1fea0b6c4cd162d 0x6940e180590b3a))) (q (q (w 0x1334532813f0282 0x28c4558831112e 0xbc473810b0b6e 0x4fe321816d11e2) (w 0x23bc0b6c6ab1b19 0x5d41a9413f827e 0x23b4250828283fb 0x1dc66a413f827e)) (q (w 0x96e08881de8497 0x1a12141c1951ad9 0x239a142c37b0bee 0x115444e429d8b66) (w 0xb6e6d584bc859f 0x12413681f30ac5 0x144c61441f3843e 0x8dc164431f960e))))))))) (q (q (q (q (q (q (q (q (w 0xb544b681ff0c6a 0x159431643278c82 0x202c42043438c06 0x111c420437b81d6) (w 0xd6c16c43818356 0xf2e3188d76873f 0x266216dc2cf05b5 0x19da204c3630442)) (q (w 0x5412b441586b6 0x2e8a007c00f0026 0xd410240138a66 0xcac0ba858a802b) (w 0x14d4363823e883b 0x110e2de88be847f 0x17f45e88a3910a9 0x23e477a88a08893))) (q (q (w 0x11fe10f8082889b 0x3a255c1f304a9 0x12be4e989f1165a 0x12ba0e6c4bf039a) (w 0xfc460044af897e 0x27c429d800e896b 0x7dc2f38d3289b7 0x17bc0fb858489db)) (q (w 0x1e403f841289ef 0x4440fa83cc8827 0x7d617884128223 0x1b82178c1f90419) (w 0x2362094c2230252 0x3b0420743cd827e 0x14662e18ec88a1f 0x20422a1cd69001d)))) (q (q (q (w 0xad22afc1b70016 0xacc31882d51d92 0xcac2a483c1083a 0x158c03f8256856b) (w 0x1e1445d82cb0956 0x1fe0ba85eb0656 0x1a941d98a6f001d 0x1596058800e8783)) (q (w 0x3a2b5c3cd1035 0x18c4224891908fa 0x213c35285351b6e 0x186108806088fb) (w 0x9b2108c2ab0469 0x2dec1644575914e 0xee60c883b88aef 0x17622bcc2eb14a9))) (q (q (w 0x1bcc262812f0e22 0x1360268210898b 0x846447804f1021 0xe2a2c3c39d1141) (w 0x3a1c5c9d50cda 0x1a941d986910cb6 0x1ec2a145358a6a 0x110c0074543887a)) (q (w 0x110e2fe86a5109e 0x130c06c86710541 0x16264ab8a708543 0xf641fe8a4918dd) (w 0xbde03682f687fb 0x3be21eec3dd0fc1 0x13fc007458b9096 0x6142d183490b1b))))) (q (q (q (q (w 0x92a2d1c4b90b3b 0x12940078257012a 0x168e32085a28497 0xad22d7c3d70bd9) (w 0x6c2c445c187ae 0x1ddc0a385591df2 0x125479884e50a56 0x196c2068423107e)) (q (w 0x121c250867f09a6 0x51e3818901036e 0x179c43c846506dd 0x11ec26b841f04ae) (w 0x51c0078603042e 0xf3c61b880505c6 0xcac15a83d70946 0x338410a8c0702ea))) (q (q (w 0x1d3c4e4877312f6 0x191c3e887c70f9e 0x121c40b88f91142 0x6dc2ce8641000a) (w 0x5d412941478b46 0x12f40288047056b 0xff4270404787da 0x4d460687ab1866)) (q (w 0x1dcc3e88703090e 0x6f412543ed8f9e 0x51e31f81468497 0x51c211c59d1055) (w 0x51e31f859d116a 0x31f41c88237076d 0x19040a382e10d4e 0x69c1108574828f)))) (q (q (q (w 0x190411bc9d50ae6 0x30020a3c487028e 0xb9c1a5820d03f2 0x484178825683f3) (w 0x190417381290696 0xcac1a14121828e 0x180c346865d091e 0x1a9425f8487047e)) (q (w 0x4a41b1847c8253 0x170c5bc41218242 0x2aa43e683ec8253 0x1d742dc81b71fde) (w 0x1c47fd87d10e06 0x240445a88a10242 0x14320859d0e6e 0x18471b8d2a828f))) (q (q (w 0x1d843b486c10e2a 0x354003802707a2 0x1c0c393813507fa 0x3fbc17987d108de) (w 0x15ec0058ffb11f2 0x1cdc46888b500e2 0x48424385b90b3a 0xc9a030c641028e)) (q (w 0x18433f84510d4e 0x15cc1b2857480c3 0x93c0578b07001e 0x121c25e81a108ce) (w 0x6f421e84a4815f 0x12f428c80ae828f 0x51c12b8cf5024a 0x11942438625037a)))))) (q (q (q (q (q (w 0x18fc03040af881a 0x1c25c40618846 0x190470d8af1079e 0x15b41ec84bf0242) (w 0x2c1c614406180c2 0x4960e78d688243 0x37e24384c301bd 0x1820a3c31f001d)) (q (w 0x159406740618a92 0x3a067c1bd1ad2 0x35a4067823f88f6 0x3243f842f185c6) (w 0x323c0ee40c99142 0x8745c242f38baa 0x86c2a38fa4863f 0x6f4093847b0162))) (q (q (w 0x154c12e840e864f 0x1fd21a1c51f08de 0xbbc0a143d1829a 0x50e18b831b04de) (w 0x164178c1bd05e1 0x1f9c1488a6087db 0x14942fc868916e6 0xfb440143fd86f2)) (q (w 0x25a21f6cfbb026e 0x108e292846d0bea 0x10f63d387b1180d 0x19ec63c863109ed) (w 0x3a1aac3550bc6 0x189c318860713c2 0x6142a244518c5e 0x3b439d44678692)))) (q (q (q (w 0xfb419d833508fb 0x25ec1d583ad0842 0x1f9407b875d0e06 0x2ed45ad88930fce) (w 0x8541bc84d30a3e 0x138c63f4495836e 0x11ec47584a59916 0x2f644198607083e)) (q (w 0x178c1aa82cb13fa 0x1b7c212842d0656 0x23dc21184950e6a 0x233447e815b0cc6) (w 0x2fac41181b7090e 0x139c233890b06f2 0x156c7608a30892b 0x149423683fd0f2e))) (q (q (w 0xff61bc873509f2 0xcec19a829108f9 0xeac1d683ed0842 0x3ec3ae870312f6) (w 0x28243f387e501ee 0x134c28f8bb51126 0x129223ec379036e 0x2f644198c5507d6)) (q (w 0x1094216846f13fa 0x198c24a847d07fa 0x121c46688fd02b6 0x139c233890b036e) (w 0x3dba24acbeb1046 0xeac756812704de 0x3ab419144a591fa 0x894252833b1d82))))) (q (q (q (q (w 0xf7447b83630647 0x1e9c3d0875d0ede 0x1e5c3b5855b0eca 0x13e4292846d0f26) (w 0xf7646688fd0e6a 0x108419d83350489 0x1d744bd83ab075a 0x147c5da87e70fca)) (q (w 0xb8c193824a848b 0x11cc638424b8f06 0x92c252c8031916 0x242c0db84d30a3e) (w 0x12e65f5882308ce 0x85c26bc133002d 0x27f43c18bd91066 0xa5433c44e1890e))) (q (q (w 0xf7421284e0852b 0x198c24a889f0972 0x2fac41181b702b6 0xf7627384671216) (w 0x156c3ce89491d09 0x23da24ac46d0a4a 0x1e9c3ae84950646 0x11b43cb876b0ab6)) (q (w 0x1cd427c889f0a4a 0xc8e46688fd07fa 0x164c3ac876f0809 0xff61bc86f10756) (w 0x35dc2c1803517d9 0xff44888631097a 0x18a423d88eb1916 0xd542f182cb0c0e)))) (q (q (q (w 0x2fac411848711ee 0x2f642d884671216 0x24b201ac9fd1066 0xfac43f8c8b040e) (w 0x2f64419803518aa 0x242c243837913fa 0x2fac41181b708ce 0x115431440358b62)) (q (w 0x2f6441984bd0c0e 0x178c16589fd024e 0xff62d8848706aa 0x10b42378035113e) (w 0xd627383dd084a 0x18e4238841107f9 0x8741228371188a 0x23f41aa85e3051e))) (q (q (w 0x208c0db84671216 0x91626985b117d6 0x227a1fec27f1065 0xd4191847d048a) (w 0x119c48583dd0b62 0x6dc0ad866309ce 0xd629f8beb1046 0x6c42aa81310eb5)) (q (w 0x184436a824c848b 0xcac238841f0c62 0x1204171827f0746 0x15042a384a50bd2) (w 0x39340d8851b17b2 0x93641e84670942 0xb8c16b81e31f49 0xc8e2f1841e85af))))))) (q (q (q (q (q (q (w 0x2de41fb8a8508be 0xba433d43dd913e 0x4841c98657023a 0x88c025832b0bc6) (w 0x93c16b83dd042e 0x227c5bc81270a9e 0xcf41d180eb048a 0x242c24388fd119a)) (q (w 0x3dba08ec83d08ce 0xd8c16bc22509da 0x227c1268127023a 0x393426180eb048a) (w 0xcf446688fd0942 0x126441e84671216 0x7dc1d2424d890e 0x151c2f484a308e2))) (q (q (w 0x49c2d88bd90a82 0x7dc16b811c83ef 0x3ac122889f024e 0x23f42508e4d0986) (w 0x242c2d8833d119a 0x121c24c883d08ce 0x14fc01a84e7049a 0xcf41cb8554806b)) (q (w 0xd601a80ba823b 0x3ab20fbc3630b09 0xc5a0a1c3710286 0x936774826d05de) (w 0xff201ac09f0069 0xe426b42d78c3a 0x2aec09b80e70dea 0x233425086fd157e)))) (q (q (q (w 0x27f416b42e980e2 0x190c48488f7107a 0x1d74381841a85df 0x25459e850a862f) (w 0x139c28d84a517b2 0x20f43218909036e 0x25617780350b6e 0x190c48484e70691)) (q (w 0x11a402580868727 0x2dc23d8607019e 0x1bac090813305a2 0x139c252804b93fa) (w 0x20f448481b70256 0x190c17780950b6e 0x12c40140b7806a 0x1dd438181370622))) (q (q (w 0x149439a842d0da2 0x242c05b851f0aa2 0x1c42db80950726 0x233447e803509ce) (w 0x6dc09586431212 0x28a2025c2ef107a 0x6dc038874103d2 0xa9204ac0eb067a)) (q (w 0x119c3ad890b087a 0x16dc09b87010e06 0x6dc46688fd00e2 0xcf4075809511ee) (w 0x139c02584f109d6 0xd63218909006a 0x139c250848706b9 0x160a01ac0350097))))) (q (q (q (q (w 0x24d43188d77002a 0x327200ac5c90bc6 0xd601a809589ce 0x98400ac6ab0029) (w 0xbc0088108816f 0x150409486c88023 0x95a084c1bd091a 0x1434007412980ee)) (q (w 0x4ce0e082270d4a 0x25401a84bf11d9 0x13f4009800e844f 0x89c05d86b10516) (w 0x25401a88ed0a6e 0x3814567401389ce 0x11cc0da887a806b 0x3f140098034812b))) (q (q (w 0x37606e8014806b 0x130401a422789ce 0x24d42f18450806b 0xbbe1b0849e8517) (w 0x12f2188c4e71b91 0x2c1c59e8bed059e 0x24d4483865707ae 0x26c424385e3090a)) (q (w 0x6ac03881370df6 0x139c188883d01d6 0x208c00988b311da 0xc460098209006a) (w 0x24d419586570515 0xa2e104856105c2 0xc4427380131166 0xd601a80bb006a)))) (q (q (q (w 0xc461f48bb30269 0xd764018c8b1399 0xd8629685330751 0x22cc1c9c1710175) (w 0x1ce2009c0350026 0x4e01a8013166e 0x12a01ac10f1b75 0x3622009c0130256)) (q (w 0xa2c19585e3193e 0x2ec1d1820905c2 0xc6c18f83b68097 0x144c280800e8517) (w 0x322c2398a96863f 0x314c41943979006 0x15242ce80ba874b 0x23f412283a99216))) (q (q (w 0x3ac459833d119a 0x2a621eec823107a 0x47c4dd85591e62 0x1c0c4d8875b0f4e) (w 0xcf40db86fb0e02 0xebc1ba831487fb 0x1d0c3ab811f1376 0x1c24386870b1292)) (q (w 0x19c37a80d702d2 0xff47e081370076 0x3ac3c8833d036e 0x156428d859c8077) (w 0x1c0c32187a71212 0xec1d440678026 0x233447e80130942 0x12c41e83dd1166)))))) (q (q (q (q (q (w 0x143a01dc8ed1046 0x157448f829108de 0x279c5da83ab06be 0x24944a4875b0f4e) (w 0x6dc37c87010e06 0x11bc2ae40d786f2 0x2ecc3ad8c9b12f6 0x6dc0b783ab1466)) (q (w 0x3e9c375416986f2 0x247c401851f08de 0x23f426785590aba 0x3ec1dd4291919a) (w 0xd7c4dc89e717de 0x1e743ae874f1292 0xcec19a82910f4e 0xfb407680e702d2))) (q (q (w 0x190c484851513fa 0x233447e801301ae 0x14542334315836e 0xc5448580bb0753) (w 0x92a18ac8ed1166 0xe5c05d824b93fa 0x10121ddc1b70026 0x1c0c3b7826b0082)) (q (w 0x133c23987a70f42 0x128412588031916 0x145461e889f119a 0xeec07680e70176) (w 0x227c47688b30026 0x208c025803b062a 0x22cc0e481968077 0x190c485890907fa)))) (q (q (q (w 0xe5c038813700ce 0xec46688fd0026 0x208c07588ed0356 0x2c04187404b907a) (w 0x12c22380ba80cf 0xd0c48541c99166 0x24242ae83a908da 0x1c0c321875b0f4e)) (q (w 0x1c40c581370e02 0x6dc46688fd0026 0xec47688230392 0x145417741c98096) (w 0xa42125c8b30176 0xcec19a875b12f6 0x35c0b48aa90836 0x35e0db88cd11fa))) (q (q (w 0x15642ae891f0685 0x1e0c17487590f42 0x145448580d7113e 0x233447e80130752) (w 0x39c12580bb036e 0x208c02581c901da 0x3a009c03b11da 0x13418e403b808a)) (q (w 0x12e1278b790c76 0x4e05d8e1b0025 0x68200bcd9f002d 0x393455a404d8096) (w 0x4c08a84a10256 0x393424389f517b2 0x2ec25080130256 0xb5c5eb80168027))))) (q (q (q (q (w 0x12840958e4d0c26 0x5f44674017890e 0x49c02640d7822e 0x82c5f78248809b) (w 0x6865568342822f 0x3a0b3c1670831 0x72629983610a0a 0x46620c81191b75)) (q (w 0x82e12a82430ac5 0x6dc0c581a1026d 0x6dc54b846d00e2 0xb7434341a180e2) (w 0x4a084c5410212 0xe4c4764013994a 0x92e0188a628487 0xa46009809111c1))) (q (q (w 0x23820fbc57303ed 0x20ca174c013095a 0x148c48585a7030a 0x6bc07581ab05d2) (w 0x5c422388ed107a 0x22cc411801311c2 0x1fd40558ee2835f 0x86c6738f1b119e)) (q (w 0x2ea055c47b0162 0x238447b83df035e 0x11dc7e641af8026 0x244c67942e98822) (w 0xa440d742ef84d6 0xb84104828a835f 0x227c1c480f50176 0x22cc41181af01fe)))) (q (q (q (w 0x241a145c01311c2 0x321c1e7834f1b12 0x1dc42f18803077e 0x1bfc23584731362) (w 0x6ac09b8c910df6 0x824223883d01d6 0x6bc07f889f0712 0x4c47083df1166)) (q (w 0xa2c2db882300e2 0x6be14880bb11ee 0x90a082c0310209 0x3d9a0d7c8b3035e) (w 0x271c313862f0862 0xa2e68986f88487 0x4dc1f48f5712f1 0x3ac0db85230516))) (q (q (w 0x3e62145c9dd01f2 0x242c148c699030a 0x227c47e88cd0516 0x208c0d789dd01fe) (w 0xc5605d801311c2 0x3c6c1cc821d0635 0x1454195831306aa 0x8764708265113e)) (q (w 0xc6e0c28f330869 0x242428a821d1216 0x1641788c8a843b 0xd0e22082f0863b) (w 0xc5441e86430439 0x208c0d788ed09a2 0x2384048801311ee 0xcbc0c540918026)))))))) (q (q (q (q (q (q (w 0x87623786df081e 0x8744ec83170f19 0x2f2c1c78a0501f2 0x16dc06d83df0a46) (w 0x258210ec1b700e2 0x145410e890b1d8e 0x3bd444f8315107a 0x233448487db11ee)) (q (w 0x4c0d788e111fa 0x190c04888ed1046 0x1b3c0a480228123 0x3ab429383750e0a) (w 0x1d6c11e811f1216 0x1bec380889f1362 0x31d407f80fd01f2 0xcf407589dd0966))) (q (q (w 0x1f6c47b88fd119a 0x200c0d98c8b11c2 0x4c283851b154a 0x8e0d788230122) (w 0x20f4357850d10dd 0x24435885070046 0x1be2011c9090a36 0xc9475d411f93fe)) (q (w 0xb8c5528afd0c22 0x1640e58483031e 0x47c25981371006 0x277407f889f047a) (w 0x6bc41e826301d6 0x24435885071046 0x24243ed88f707be 0x63e011801311c2)))) (q (q (q (w 0x8f675d86af1065 0xb2c11e832b1bf5 0x141c0c78fb105d2 0x63e48480910d62) (w 0x98c075811f026d 0x6bc00988e1107a 0xc4335411f9046 0x141c0e082e9047a)) (q (w 0x63c038811f0d62 0x1f6c47b83df0046 0x208c00988e11212 0x4ca011c6430122) (w 0x36ba018c509081a 0xdd474840918732 0xcbc2538e52823f 0x29041f389210f4e))) (q (q (w 0x4d41c786f90e06 0x63e4f686ea8267 0x8c0e281970175 0xf7c2db8a04832f) (w 0x65e0cb88b2835f 0x4720e2c9550295 0x28c4210423d8a46 0x3c420242e98372)) (q (w 0x344c39f876d05f2 0x16ec50840f187be 0x28ac10c871d0f66 0x3c447b85ad07b2) (w 0xf3c195803303d2 0xaa42358489093a 0xa3c57e82f10742 0x1bac040818f04ce))))) (q (q (q (q (w 0x4ac174880305c6 0x3d41bc83070a46 0x145442d81030202 0x8f441e81bb1212) (w 0xe8c00988e10a9e 0xce011890b032e 0xeb44f382bb1d3d 0x1e743ae874f1a26)) (q (w 0x200c0dc84210f4e 0x2b141da841305e2 0xcc199833b066a 0x216c08183790a46) (w 0x20f40dd89090a2a 0x4c47088fd047a 0xce011890b032e 0x5f413082051451))) (q (q (w 0x1082078c5150dd6 0x23dc07888030182 0x8f441e80331bd2 0x148c011885b01ea) (w 0x242c0cb837911c2 0xce32180131212 0x3062918ea11375 0x89418c81f504b5)) (q (w 0x20409d40f186c6 0x1e7421088030386 0x23dc48585231a26 0x23840cb811301e2) (w 0x8c019889f0026 0x1bc23981ae8103 0x4c78988e081e3 0xa6c207417d9216)))) (q (q (q (w 0x1e7412e8f310dde 0x1e8a0c7c1b10eaa 0x11820d7c42112fa 0x148c79886ef0536) (w 0x7d60c789490362 0x148c32483db0f1d 0x24844a4825d0f82 0x5f40fa87a70eba)) (q (w 0x20446688fd031e 0x238448581970362 0x1ec7da417d8026 0x7d65f2831e80f7) (w 0xdb416e8d690749 0xe643a9420594fa 0x8f628a86ea844b 0xe8c2a781f50409))) (q (q (w 0x5344c441f5832e 0x233c774826d0152 0x8f40fa808f0126 0x44c3c1807b044a) (w 0x8c0d788031da6 0xcc44f890b0a46 0x2042a7801311c2 0x6be0be883d032e)) (q (w 0x6e421082c11de5 0x200c046806f08e6 0x148c0dd82a702fe 0x204019889f1216) (w 0x242428a88e10666 0x4c0cb81af067e 0x236011817d107a 0x27b20fac1b901e1)))))) (q (q (q (q (q (w 0x8f403d83d50732 0x6ec5628179029a 0x7d440185150226 0xcfc484808d11ee) (w 0x5f441e81af0666 0x65c2a780230102 0x4c470890b0a46 0x1e9a019c033113e)) (q (w 0x36242678dd7052e 0x1ee34c834909ce 0x3b5a040c02b0bb9 0xdc46eb408d88f6) (w 0xd242738d891466 0x2ec34c81851e66 0x2c416e80808227 0x36240e18efd08f6))) (q (q (w 0x61403d83491006 0x8c28d80bb0d32 0xcf40d8815b0066 0x6c40198113032e) (w 0x25da03dc197067a 0xc6a040c1b109e6 0x1ec41e80bb0a2a 0x27c47ad40338066)) (q (w 0x132c35289510cd6 0x210c05d407b838e 0x8e011803311da 0xce2db83df0289) (w 0xbc22780ff1131 0x226c14588988177 0x44e2918005023a 0x47601180131119)))) (q (q (q (w 0x22ba032c1ef00c9 0x209a0a2c81f0146 0x2062051c8b70146 0x48c12b417d870a) (w 0x13bc2378a02832f 0x7be77a88fa835f 0x20d204bc0970eb1 0x2c1c62042058652)) (q (w 0xf41ce81d5001e 0x984105423d8d3e 0x976274802284b7 0x97414bc6ab15a9) (w 0x93214dc6430046 0xb8c2b182250222 0x44403e81288223 0x4a61e589348223))) (q (q (w 0x16403682f11009 0x360c28a8fb0844b 0x22846b28200849b 0xa6c12e86ab0c86) (w 0x9745668023023a 0x1e0c08842a78046 0x25407a8805037a 0x20fc29181b7095a)) (q (w 0x89426986de812b 0x1a8c099884912ca 0xf7c29188d11202 0x27ec4ec4111907e) (w 0x39ec1d6812d17e2 0x108c0c687550f3a 0x1b3c07a81431a26 0x6dc5e580e701da))))) (q (q (w 0xa2c04a81110a46 0x240446881b707be 0xbc009820111f2 0x1aac34f829b032a) (w 0xa9c08e825d0d6e 0x97456686430046 0x24ec55d40958046 0x148c04a80230176)) (w 0x89c0c540bb823a 0x73c0950046 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,106114818875444),(1,16979533911),(2,1491011),(3,544974042382540825),(4,14352044306644888641580),(5,100609676443681),(6,9298122889581065871412),(7,14631420108),(8,1121514516997365801),(9,14429388853),(10,9335174018562070585385),(11,1117019715610550392),(13,130868433726703586047631365),(14,1261025489527685125),(15,129757539770420),(16,693328631907169929454030012421),(17,16643981365),(18,140202094542912),(21,515044718533180521813973803150),(22,7010483408622471749767),(23,2040039),(24,140202833854621),(25,31133049948863736691630088),(26,614083549412853627751976960120),(27,138548733771828),(29,972895730838110358),(30,140754602909879),(31,1261029338288168967),(32,25994524856640257776566276),(33,1153045214564941969),(34,120411020517526),(35,549710364954077981220312350760),(37,569519521387219274612482367529),(38,69521425950588290358050857),(39,12953264180),(41,896320791733747847),(45,239478005721006349672821270983615739864671376789094404),(46,31133308234798268361678855),(47,6937198154697960007762432796319769),(48,17114521721),(49,2576165633193640785307732891901977),(50,2213848002167532888069),(51,7139717698442016992513953743863840),(53,15101075508),(57,1035933475532513344),(59,79723788034088),(60,84121834545192),(61,1148554259522068600),(62,79723788017704),(63,86321930862632),(64,37782510954693659789369373),(66,648593671881523241),(67,684622468900487209),(68,83572548509737),(69,17047003262),(70,62569438229367236443996305),(72,8301967178909223223446),(74,65974254764057),(75,794788941092945245482634256409),(76,139103322161238),(77,10268893316),(78,59488125375526724659727941389310025767),(79,16711868456),(81,1144051203006005272),(83,9187451426842451312692),(85,337599656717374817488560943039392435544184),(86,8302025731200729169972),(87,9408839394917184839732),(90,1013423726082072711),(91,9335174018562271911977),(93,3691713020906120664862487885381657),(94,15503237160),(95,65289927183398268683976824),(96,314467903397401865731149627421),(97,1121514516997251124),(98,1121515068900688009),(99,68177841971287),(100,66497635400796697344262160),(102,1139528365683712054),(103,8043717261627418091656),(107,74959193782879369789841528),(108,14765711513),(109,3837359664329499344904),(110,9335174018563479871529),(111,14430085273),(112,548888),(113,544992185599582233),(115,5131927510850390454201444710162452),(119,7674764375102713897012),(120,31133418946813197382058001),(121,136904298946775),(130,1013422629053530232),(131,8120721449),(132,69521315270119998065131665),(133,16711360552),(134,117658012532788),(135,9150553418602596302968),(137,4665404857401157908891612293079065),(139,945875655210623438293335089160),(140,65289927305011402011459716),(141,118209782161460),(142,8053768245),(143,21103644531931259114162261711701196804),(144,120960910549198),(146,7563957790077264994440),(148,1153060608398819492),(152,71282427402458384661454701247846359060),(156,51510160965147787008143367013698682896),(159,123155570753623),(162,136896378830872),(163,119861197521053),(165,549702807765541160559204925560),(169,9445881510101060649143),(170,2576165633193382391273614012031001),(172,96718530149646271223537696),(174,1144040757646008425),(175,122060287959187),(176,15839584452),(177,139102650925213),(178,1265568123831263254),(179,972895730904744068),(180,21103644608691701909890769986515050500),(181,85839452097665674579779596),(182,16980582553),(183,2398355985748178763798),(184,16980385985),(185,140204444549313),(186,11073388584),(187,262472305979671135590703185948),(189,66498594793639009963974801),(190,117655797940248),(192,7231862353554427674757),(193,10367633169960086642720),(194,17114833101),(195,8228184702363708260488),(196,968379483135443008),(197,29319919527894322736472084),(199,68457817911415439206346920080005472285),(200,103915459944500),(201,8296488536912743199085680914571289),(202,16712015912),(203,100615448576132),(204,139101174480948),(205,100615448461398),(207,9150598493086072537208),(208,21103644608691701909890766137284829204),(211,15503564852),(215,37782769222615993046794248),(226,549703714459905871531085955192),(228,123710025187543),(230,140752589611201),(232,4612122917624860950560),(234,140204444344510),(235,9445746397716004708497),(237,1117015317967151224),(238,7181353014),(239,1044926384022028328),(242,2576128490155799620174094440783916),(243,136904097587350),(245,1000352270494106844472881258528),(246,2535558721303479567159450054754309),(247,76775275615304244483399705),(248,49187358565168813515078392299078606852),(249,70124560519169264784408616),(250,31133418946813198992744465),(251,129757875568680),(252,9298127387683134537768),(253,140203236442305),(254,12281348136),(255,11611185204),(256,138555176222816),(257,11074052148),(258,1121513967912140828),(260,141304223694912),(261,70126183859674299409661992),(262,11946721332),(264,819690320177823768),(266,463901000336613383),(267,999917328870793351),(268,10847144907794660253702),(269,7674624745370176069774),(270,1416266117775047627491371575350939588489347097),(271,96218475716648),(272,127005338427432),(273,100616522227752),(277,14161658060),(278,1044962122311000199),(279,1044962122311278799),(280,819750800901324841),(281,16711876648),(282,1035923583015108649),(283,1148544912665772072),(285,65967969625543085155113219779864010777),(286,140204444450999),(287,119860794851473),(288,1008889889078911009),(289,633901773822853363673494585464),(290,21103644608683843855147266000799604756),(293,15101173880),(294,140754603188381),(295,15436669071),(296,767594764003532546839159431193),(297,792724804889280552),(298,1044931881714614312),(299,9798992004),(300,933483867202506863650611322905),(301,70126183859674299342553128),(302,140745541853224),(303,307041168527758110209454997532),(305,9150287705672744706081),(306,38387195238940657437827097),(308,1012738319093439244299231444996),(309,1261061223655587857),(310,12483674284),(313,120410953105555),(316,96718751479049957876768785),(317,3122248618485311190618611559118967102001831954),(319,15503933645),(320,12987070831176628543513),(321,17114800168),(322,1720444883556638767),(323,12102523335812036231172),(326,1035911485299957784),(328,1148557009844887672),(329,10921017453581997211673),(330,4095636594410358448172),(331,141303955292224),(332,1052357243690982083009507156015),(334,1035951067718557792),(335,38387453524891682856165417),(336,1157564206884790324),(338,3568292112821534100119627774984186879459794973),(343,139104932626620),(344,1153049061915877565),(345,127556503576628),(346,792724803009544232),(351,11806479192864682352657),(353,139103724847310),(355,1860056471602651158),(356,103366039732276),(357,11879702568),(358,4611978784842451255318),(359,1153051260872089776),(361,38386973855493774115078169),(362,140754602877100),(363,1117019715812384888),(364,12617809972),(365,633896634670517785849616531606),(367,14497194141),(368,12953460776),(369,11879456808),(371,12282388532),(372,3579091724402914983953),(373,12550823988),(374,12013690932),(375,436900842579345425),(377,1720444883825246273),(378,490934144717930540),(379,163422896224259110650868023305),(381,1139540463600754740),(382,139100167708724),(383,1932097572630437905),(384,103916399468596),(385,139100906020916),(386,139100905775156),(388,1035927977974374454),(391,4021795574921199894572),(392,983009018435182895615164170244),(393,14765719685),(398,74961444303654261075681289),(399,14832746653),(400,38387453493361539474243616),(401,1139541561568526376),(403,968387731620339857),(404,16711688349),(405,1908776),(406,77078245444445487419154622),(408,16710811672),(412,15089999660526313381934),(417,74961444303668561774051368),(421,12282150964),(422,1008892088639037473),(424,103915527053364),(425,12282265652),(427,1148524020133707828),(428,106115556941876),(429,139101174472756),(430,5030394144708540402765141693956121),(431,11806488200064608370720),(434,1017926228882333748),(435,140202162569366),(437,139100905914420),(445,633902076238581994998850592789),(447,4686031507602916499503),(448,76776124467294253451845657),(449,12819341489),(450,117658012811350),(451,106115691372596),(453,1148544911391768617),(455,28412966809682178847457288),(458,140200551833772),(461,1135012671898640540),(463,139101174267956),(467,257511175503594338563137994769),(472,117658012852310),(473,140202833731774),(474,120409141018781),(476,97868145991732),(478,89467262835410658824364040),(479,12101528030948404568089),(480,140202833707198),(482,11990775497364351410180),(483,8191345281055680061594),(484,109411205955716),(486,123159664861280),(488,7637807833260030664854),(496,15100780697),(498,100617059221556),(500,1787965337627672585),(504,11946467380),(505,126458200178887),(506,16712007833),(507,126457663250566),(508,126458200121478),(509,2150098845719558013830939430526982),(511,15101288601),(516,127008761045032),(518,17114554525),(519,15053020595190753755202),(522,9445872513899807907892),(523,9408965495159814340742),(526,129755525840936),(529,4685936918815461326880),(532,8053940326),(537,124257968619560),(539,1261043631469543441),(540,855784546461147271),(541,108313439338637),(542,15938455310677658165280),(544,9150242665829321605160),(545,140203236532430),(547,16980123805),(548,77380661425344924375326928),(549,13209345994635333984324),(550,76170812957718852141391897),(551,136896043286552),(555,124257967702056),(556,136349643415576),(557,15235055668),(561,10920936392636995239961),(562,118208037281844),(570,262472305868950137102397882384),(572,103366374359080),(575,52896666505286962776145960),(578,16980123825),(583,12483698728),(584,923341288442667153),(585,38387195094810625283792928),(586,572013784035090464),(587,136903963369668),(591,1139531664621240384),(593,15570935972),(596,8781695141208057888974),(597,70124560519167615516966952),(599,140752589611168),(600,11806479192864413949969),(602,76170259559929931591811124),(610,49183545378065376905500901325257498645),(611,140204712845364),(618,38386973832963681350393873),(621,9445746398265492471968),(622,172881056634404904272801227475779668123673),(628,17181909032),(637,4612122911576070422557),(641,1139540462795194525),(651,76170591749962390991765654),(654,77076695566629534834950196),(663,31131869181592187378540564),(666,1148541614467678398),(673,5172554243986944112202939708252212),(674,9408956492909435781240),(677,869298640253255708),(682,96718751479049958212427805),(687,5608247083309310836769),(689,1044931881580167208),(691,17114833121),(693,123159664394264),(694,123709958054086),(696,9335065928873150455894),(699,66497856856305024539598900),(700,1017933926738911284),(701,15503646772),(707,1148556456263385142),(709,67133275152251083079786674996017242141),(710,139103053660364),(712,58488567378209363114481932416573603872),(716,4464580493531446640672),(719,14093884482798926438455),(720,3579082717203525869585),(722,1117016417478754424),(723,17114456257),(725,15101255863),(727,16846094469),(730,86321730314292),(735,9865429032),(736,1148536111405367336),(738,1013423728363749521),(743,15235252276),(744,139103321694260),(747,1139514613868953628),(749,1022615248536987143355796742169),(752,200118431744044),(757,11007057972),(760,106115154231348),(765,1002816059063645395572853194758),(772,9445881510652964102334),(773,4381532852078096414519323231780889),(774,1040455772629491847),(775,140204511453359),(776,1144045712428351662),(777,8523368657784918974599),(780,8523409190731657134287),(781,1148555906574942260),(782,15503909071),(785,869295345343234198),(786,1148515222295814196),(805,140754200363233),(807,136903694205052),(810,1585320401457242144),(820,972895730300821651),(821,1153045214162165920),(822,17114652807),(823,1135044010865295384),(828,4095636594410358423596),(832,140754468184116),(833,3468379716619109343251),(835,8191178622027387027601),(843,1265581320789745686),(848,1139477233359724596),(849,436896997912608790),(852,2398355975300804952081),(861,139654687866976),(865,463918594066292758),(866,12282011700),(867,9408852906269715611783),(869,1134975282261442614),(870,138555175993397),(871,1823994134176776196),(872,12101532530699741241369),(873,1842008532686258180),(876,31435871731111196889497625),(877,14698610845),(878,14497120403),(881,1765453937969848326),(884,3547409),(887,12987079838376621506589),(888,4685765761687045324832),(890,25994340335139282386731012),(891,1153060608666992819),(894,3449113),(896,3514649),(897,3547417),(899,3350811),(903,3547421),(907,1139528366354800704),(908,140204713124047),(913,3481897),(915,3547433),(916,1769972931565568044),(917,14352044320389790793794),(918,1783483730447679532),(920,1819512527466643500),(930,1396185707164606511),(931,1337638912679927846),(932,1400689310483095607),(933,1153051262549884977),(935,3547447),(936,1148513574035103796),(942,3547457),(943,37782916774043986040168465),(947,3318085),(952,3481929),(953,3514697),(955,14942340130748496445506),(956,16712007873),(961,12282208403),(963,16979828788),(972,9408956470915041787956),(980,2040033),(981,7647018130941633363885788957450248),(982,3481959),(983,140754468438203),(989,11806208965891655467037),(991,38386604799000266578067481),(997,1153060607593136180),(1002,15570346036),(1004,3416445),(1015,968389382498730167),(1031,104465886683271),(1034,106115154288692),(1035,1135033558257049705),(1049,1117012568181407864),(1053,1139537163924217958),(1057,16980385945),(1062,127558516842548),(1064,1153061707239055532),(1065,25233924199),(1066,77078282337941882249027756),(1067,8781663611061588770958),(1068,1035913684323213340),(1070,14161313844),(1074,9150409303414520447096),(1084,103365100068916),(1086,17114652870),(1088,15503491181),(1091,4464580475937247166496),(1093,136903559970902),(1097,572008833883758614),(1117,102815344336948),(1121,1860056472474886199),(1123,15089828501747556081668),(1124,15237479035874883067945),(1125,140203236442318),(1127,1116972980930379896),(1129,11806488200064876675101),(1131,8191223667918795579534),(1141,1035947775090065607),(1151,12617924660),(1162,7896071240446439505981),(1166,38388006751547118584045593),(1168,3383639),(1169,2810185),(1170,3383607),(1171,18740379517029239962648584),(1172,968382234062151812),(1176,4685765761687045275670),(1180,141304223498304),(1182,9298023808193461977243),(1184,16846127320),(1185,1010196854899879905402200621122),(1188,3383679),(1190,4685909891718998056985),(1193,1134995625105686592),(1194,12953575596),(1196,1116981226327769152),(1205,138553900974133),(1207,1153061709118365889),(1209,140200014921878),(1212,8032705751221024315005588545470493),(1213,3514721),(1215,12987070831177568067609),(1218,69521499201579596099428377),(1219,176475777458214),(1225,262470492037476332793191841836),(1228,1044962122311000230),(1230,4685896368825488080928),(1236,139102718148765),(1237,38387453349227657217417241),(1238,1153061709118447799),(1245,11806353092076257116189),(1246,15100993689),(1249,999919528296767623),(1252,3383655),(1253,1139541563179540688),(1260,1540300898462031959),(1263,14429659269),(1265,138548666081304),(1267,1396185707835744294),(1269,2629929),(1272,1153045214363582624),(1273,314467903397302783790098489373),(1281,31435650392705809076453384),(1285,83572547723273),(1289,15200680120022714261529),(1292,628940642424331266672850813070),(1296,3514711),(1297,2810167),(1300,16980435108),(1302,123709958053911),(1305,29319919527907518889558048),(1308,1153052362061512877),(1310,140204444549335),(1323,17114833084),(1325,1071986469256175665),(1329,15101264077),(1331,19647258394216945212899336),(1334,31435650392705808942235656),(1335,140754602909886),(1336,14610298737421724516418),(1340,1143993478645817425),(1342,120407261945996),(1346,126457864577158),(1347,572017632728588375),(1349,31435023104301719850500104),(1351,2040001),(1357,864776896871931929),(1358,257506036793998641153001570312),(1359,3210048738393241862152),(1365,10920940901734180749329),(1369,1720444884026351671),(1372,127558516768901),(1373,1261030437799796758),(1374,16712007895),(1378,990895282853224595),(1383,138551350526005),(1388,14765670533),(1390,29319661214925547374821384),(1394,124258908332187),(1396,140754200363161),(1397,139654889193525),(1398,136904365940932),(1399,11806479192864883712025),(1405,16711950551),(1406,936844940499099784),(1408,1585335794821341216),(1409,16712007905),(1411,14631420101),(1416,9150553435095270719608),(1419,17114800344),(1420,140202833797270),(1421,8338919220998489505949),(1422,139103322210492),(1428,9445746397715736682656),(1431,128107601871013),(1437,16711950529),(1438,14967038149),(1440,1153027620096893088),(1443,29319919527907518755242016),(1444,1148536114761842854),(1445,6715317434062517510165),(1449,15101255837),(1457,15503769766),(1458,12101532540045590077457),(1468,999917328870719671),(1477,118759538032793),(1478,1153061707239112876),(1479,9298194926832661831741),(1482,138004548583588),(1484,1153061707238981804),(1485,14430011545),(1486,14094467165),(1491,120960775667844),(1492,1153060608666992797),(1497,14647012062339038109700),(1498,1720444883154198590),(1499,10330361346456203501573),(1500,8782540868951955669640180626825224),(1501,17114800353),(1502,17114833116),(1506,4685909895569302077472),(1507,1396149973036507155),(1509,423386195876323335),(1510,13208337187766832390185),(1515,14497276037),(1516,1117015317564457080),(1520,257520848090832964249748480025),(1523,4827787959666002072814074915397640),(1525,139102650605721),(1526,1117010915222388856),(1527,210015244132399),(1535,9445881522746182525024),(1545,139103322169497),(1552,210015244607582),(1556,14765711556),(1559,11806488233050628382752),(1561,19949194611138482535448580),(1562,108312969494662),(1563,12101532540045589946385),(1570,968378385771675814),(1573,136904097587335),(1576,547235391754325861582085693575),(1584,981902380337037398),(1585,9445602263833748308143),(1586,19647258394221893283684372),(1587,257520847020840731086673985561),(1589,9150287690829337731133),(1590,1950094376940568608),(1594,19647332235236435579535368),(1596,9335115471767049961629),(1597,227053312335894),(1598,140202632290476),(1601,36573843402994766265679897),(1603,1153027620231151761),(1604,9408979024648782938214),(1605,1116971880478351369),(1607,1720444884026400823),(1609,1477288986652753928),(1610,1135030266232430748),(1612,122408425186410819356295234),(1613,119688342092277903713206338),(1620,12987070831177568362525),(1624,1144032512986611838),(1630,38387859353261304466300969),(1631,2576123542324171682469133957726216),(1639,140754603163823),(1641,2039961),(1645,628945781760990156851004973196),(1646,1000352269719158940293994381341),(1650,1724939137402593367),(1651,7674638256168252850309),(1652,16980582615),(1654,140754200223897),(1656,213312571277356),(1657,1585320401456799761),(1658,1040453574143393927),(1662,139104999973084),(1664,140202162528413),(1673,227056064118871),(1681,14765744324),(1682,7674764365205163180177),(1688,4685936918816333946912),(1689,15839584420),(1690,2089209),(1696,2072825),(1701,139104932782273),(1706,154488296628246),(1709,188022797295683),(1713,4612122917624860639254),(1714,4685909891719199383577),(1715,1540278906014588953),(1721,136904768757976),(1723,139103792021668),(1727,10330613566177009647636),(1729,17114833071),(1734,17181909145),(1737,9445872504002324045969),(1738,140754602934447),(1743,1040451924943102099),(1751,8301967182757513920662),(1755,1153061709118496990),(1757,972895731106570390),(1772,1139548160517439645),(1780,38387195238940657437827113),(1794,16711876801),(1805,16980386007),(1808,1540287703248216083),(1812,140754602811567),(1816,9371914347487110922366),(1826,14905446628856175190060),(1827,15235514564),(1830,119305065381912),(1831,136903760986136),(1836,1134986279256858705),(1857,1071984270166999175),(1862,12101960385859286278169),(1865,89464975227449398050234376),(1866,118757994471447),(1873,1071984270166999111),(1878,14905541226988472623148),(1882,1261023840260243473),(1885,1117016417612955768),(1890,2535563670948496279326200072478766),(1892,17114325164),(1908,12819292332),(1914,463918594066292761),(1916,14905446628856040898589),(1918,140754602811564),(1919,16980582625),(1924,1008906931979452512),(1929,1860056472005386327),(1930,141302344679488),(1933,1116993323036344440),(1937,8486204919017993150497),(1940,1116976830361927800),(1944,1585320400316006429),(1946,11806488200064071442464),(1947,9150337241971252297848),(1950,628940642424331268322118254734),(1956,139103053660188),(1964,1135007721545826428),(1966,1153052360450637997),(1993,1153051262549614759),(2004,512560070679870683213390626860),(2008,1153060607593136285),(2018,16980582616),(2039,544958097047887892),(2041,8191286718314249896081),(2045,25233924137),(2046,1540300898059345987)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2543894 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x223c07384471695 0xbc22680bb1dea 0x47429180950046 0x111c79140bb8c86) (w 0x111c41640e7915a 0x4ac0738ef5111e 0x190c22640e78356 0xbc05d80e701db)) (q (w 0x2ee08e80950046 0xbc47381711159 0x141c06e40e78046 0x39c77a888f112e) (w 0x37604a811d0046 0x27c426d8b29001d 0x3b2073c4c90cd6 0xbc08e809501ba))) (q (q (w 0x87205dc0bb0046 0x359444c889b0c86 0x25aa06ec0050226 0x3b6011802f1a82) (w 0x225c088ceff0401 0x3740768ef50c86 0x2ec08e8023005e 0x2c1c57640bb812a)) (q (w 0xca441640dd801e 0xbc69a88fa81db 0x228a089c0bb0046 0x8c0898ef51a6a) (w 0x2ee04a811d0176 0x8c0178a8f1159 0xcf426e81a08227 0x2dc7d8412d81d6)))) (q (q (q (w 0x4b441c86ab0a2a 0x25446088f30226 0x25ac011802f023a 0x39a05bc023005e) (w 0x1ea447341338382 0x8c01780b70287 0x6365478022816f 0x14545d483690029)) (q (w 0x6862f180230d56 0x1fcc2738d930029 0x2f84078818b08d6 0x6844178a9b01d6) (w 0xf7c04a85b70b92 0x8c0c686ab023a 0x5605b811d0a46 0x5600a818d159d))) (q (q (w 0x540c687a91155 0x4b410e40158046 0x3ff449183be81e3 0x3394610412d8786) (w 0x190c078418d8baa 0x16dc291812d031a 0x7ac213877681e3 0x1c043b8875b077e)) (q (w 0x1c454581350dfe 0x14a429383df0b6e 0x19408f8c7483d7 0x1c4075833d18ca) (w 0x6843258836823f 0x8c35580950b92 0x3f408fc11f043b 0x5407881eb01f2))))) (q (q (q (q (w 0x3f608e8095016e 0x2f2c1c780f9023d 0x3c403883df01fa 0x47404a80b7002a) (w 0x3e40d4821c81f3 0x25405b801501e2 0x336c31340f9823a 0x98416e85e70126)) (q (w 0x8c07c86cc81fb 0x25405b801501e2 0x1ea445e40f9823a 0x1ea4474411f8046) (w 0x54078811f01f2 0x2dc08e8023012a 0xa1c1348768802b 0x1bfc49087711c42))) (q (q (w 0x6ac03281370df2 0xf7c2db807101d6 0x22d4126882e80cb 0x2a3c05bc297116e) (w 0x254089801500ca 0x22d2078c023023a 0xefc1e78a8f055e 0x8c09b86ff0ee2)) (q (w 0x3e604a8071023a 0x6940d58b41016d 0xdec486411f852e 0x3e407580b702a6) (w 0xa5c0788333023e 0x8c05d8015005e 0xc7c11e40b78226 0x20bc1ce80eb83aa)))) (q (q (q (w 0x194078ca8f116e 0x44c01180bb002a 0x3c207cc11d012a 0x5405b80f9068e) (w 0x229205bc0230176 0x22aa078c023151e 0x2dc54788b71776 0x2de00a802301e2)) (q (w 0xf4007818512d5 0x1a7c05d839d03aa 0x8c017801511f6 0x19619e8064807b) (w 0x19442081a115d5 0xf404a80b7002a 0x19405b40f1823a 0x19608e8095007a))) (q (q (w 0x20fc5de87191e91 0x6842c380ea81f3 0x25405d830701f2 0x3c432180650046) (w 0x3d428d809c80cb 0x2aec6ad85970b36 0x1db438189211392 0x23541df839d0eea)) (q (w 0x16dc1ef80650786 0x25408e81b7007a 0xf605b80150176 0x1b3434f818517fd) (w 0x2ec00a803d0d76 0x1adc09940158046 0x180c51c8394807b 0x5433740658766)))))) (q (q (q (q (q (w 0x190c01186ab032a 0xfd4413409584ba 0x2de5478812813b 0x2ba205dc0150046) (w 0x190c01185c9052e 0x344c0c740bb8176 0x3840d0880901d7 0xbc40e8523103e)) (q (w 0x8c00a801302fa 0x5405d809513c6 0x25ac011816d01e3 0x32207cc023005e) (w 0x20b2064c8a10a2a 0x37a407080c901d6 0x148c2db818d03ea 0x326009801502fa))) (q (q (w 0x1aac40281c31715 0x8c26680c91b1a 0x540be852303ea 0x25407c86430026) (w 0x193a04ac0f10176 0x8c00a8827099a 0x8c69a80950c86 0x2ee31880dc812b)) (q (w 0x542b581110045 0x4e04a86430026 0xc1c00281ab0261 0x4e3208012802b) (w 0x8e679851b0f55 0x22ba04ac83b11f1 0x24144808c8f02e2 0xa1a064c5d503ba)))) (q (q (q (w 0xf1414340dd87c6 0x11cc01140eb825e 0x6d409b4023836a 0x9447240f180da) (w 0x225403088a2804b 0x4d4020840681f3 0x44613f800e8083 0x44e486806111c5)) (q (w 0x1c10383d916c5 0x5840f483cf048e 0x1c42dc85e31452 0x1e7fd87d10e4e) (w 0x47645b80611151 0x1f3c4bd806d0045 0x1b62f983228047 0x1d9c36783e901b9))) (q (q (w 0x1dcc2d987310e5a 0x228206ec8530f9e 0x4240a340cd819a 0x19543bb4109864e) (w 0x47e79886ef1932 0x2b941e3412f8362 0x100c21786668263 0xb0a099c46f09de)) (q (w 0x14442c641478c3a 0x1824032838a82a7 0x1a9446585bd08ee 0x6167748c4480cb) (w 0x7720c7c5471fe5 0x31c46e41a1818e 0x32606488e8818f 0x7762fb837f0d09))))) (q (q (q (q (w 0xc20f5c4ef1285 0x11246db40318a7a 0x1a9422184770a72 0x3ba41e8826c843b) (w 0x896058847b0436 0x89e1da8491001d 0x23c774802d04ad 0x1e0c0a78a7d0126)) (q (w 0x1a1c7238b1a805b 0xb418f854d160e 0x23e69988fa805b 0x5d4195845b1aed) (w 0x32f441c40938026 0xa920a7c5b9105a 0x1bbc11ec12f1df2 0x25244bd8f3505e6))) (q (q (w 0x1f1c3e7846f0eba 0x6c432385990fa2 0x128409580e1029e 0x54c22284e717d6) (w 0x4c2dc803701b2 0x53c7188dba829f 0x3640a984870986 0x53e0098061006e)) (q (w 0x2c4126cd251431 0x45423d8b3d0386 0x1f3c3b98b650fe6 0x24c2dc814f0c8e) (w 0x277c06f804f028e 0x3640a984ff17d6 0x1845cd83cf006e 0x16fc08c41158026)))) (q (q (q (w 0x4c4ef84870986 0x23c465e88e68233 0x4542dc88ab112e 0x18427f8c13028e) (w 0xdc06c81530232 0x95a08ac013009e 0x53e30983eb0cd2 0x456009811b0229)) (q (w 0xd400982a119d9 0x3644ef8153022a 0x4c01b84c3090e 0x4562dc8cbc806b) (w 0x97600983051bb1 0xd401b80030219 0x3a0c61a42698026 0x31e40dd8ac50c02))) (q (q (w 0x9fe0098515060a 0x1e9c33c875d1e69 0x15642228341066e 0x139c0a98a330642) (w 0xccc4ce428b8362 0xa5e0d883790a46 0x13ac1a083371f51 0x2674419826d09e2)) (q (w 0x19ec32b8659178a 0x20f40d8828b052e 0x28a40b083d304fe 0x23dc2de8573034e) (w 0x178c291812b01c2 0x24c6f4842906f2 0x1641de41618026 0x70c689813b0e3e))))))) (q (q (q (q (q (q (w 0x200c2db86c510ca 0x148c2bd88f703ea 0x58444f81c38026 0x29a049c09302da) (w 0x54a053c013099a 0x295c5de836b1c52 0x5b448581618d32 0x3ca2049c0130126)) (q (w 0x24c1c2416d803e 0x24c42183cc8127 0x24c6a088b28127 0x13c01b803504d2) (w 0x165464940358026 0x279c22b82f71566 0x2f1c31c8bef04be 0x1dcc164835f02b2))) (q (q (w 0xccc3ae874f1292 0x221c3e887c70f9e 0x23442d9885300c6 0xd441281b71202) (w 0x4c0ba811306f2 0x18e0098578806f 0x102422b8b0704da 0x4c2b981a70c3a)) (q (w 0x24c01b88f88127 0x183447c403791c6 0x95c13681bd044e 0x80c175880508c6) (w 0x173c13c81e903fe 0x1d7439382d911fe 0x20fc3e8833308ca 0x16e40aa8ffb110e)))) (q (q (q (w 0x24044688379006e 0x238c01a8825036e 0x42201bc0130226 0x42600981270af6) (w 0x4bc37a871303e1 0x42441f8bb70f76 0x25ec402813501aa 0x8c3ae87030e4e)) (q (w 0x1c47f787d10f9e 0x205c47c81f90c8e 0x234401b88a10af6 0xd441281b71202) (w 0x4c47184870226 0x214c78987c6806f 0x3342bd84a1012a 0x128401a88251aca))) (q (q (w 0xf220acc013006e 0x21f405e82370916 0x3fea05ec0130cda 0x117405e85bd04b2) (w 0x38c04a88cb10fa 0xdc2508035104a 0x3d620f8c159121a 0x4c173897307e2)) (q (w 0x12840f880cd03eb 0xde0ac890d006e 0x1d141868bc704f5 0x1d743a7870306be) (w 0x6a432388870fa2 0x16e4049415986f2 0x56436541f1902e 0x44c5a9883f03e2))))) (q (q (q (q (w 0x2404468882511c6 0x7e601b88ef006a 0x28842f98ea31acd 0x15cc186874d0e92) (w 0x128419580e3012a 0x20940fc80ff06f2 0x38c04a4237806a 0xdc477832b043a)) (q (w 0xd441281f90942 0x1f1a071c237121a 0x11347fd80650bb6 0x7e4250803711de) (w 0x38c1838035104a 0x38e0fe80cc806f 0x4c0fc84a1006e 0x4d401380ea846f))) (q (q (w 0x1c41df8fef07be 0x1f3c3b987d10e06 0x25440b82370c8e 0xdc066857b0016) (w 0xd441281f90942 0x95a01bc01311a2 0x9542b180490bd6 0x5d419582e10faa)) (q (w 0x7e645a80eb8026 0x8c09c4237806e 0x83c3a784871202 0x9c43e38949022e) (w 0x1c9c0388e9308c6 0x73209ccffb0fa2 0x22d409c88ef1e2a 0x20140df82268273)))) (q (q (q (w 0x554011883f0a96 0x3fec243890111a2 0x254c25742598026 0x187412c88ef1e2a) (w 0x20940f8813911f2 0x44c4718037116a 0x17c2089c237006a 0x44c45082e7096a)) (q (w 0x4c01b88b511c6 0x44c250800c8227 0x360098037116a 0x4bc2aa858b0759) (w 0x204a01bc379069a 0x27244bd8037073e 0x1f1c3e788090eba 0x18c4323825d0fa2))) (q (q (w 0x35dc40d828d103a 0x386c2f1832b0126 0x209c40f80e102ea 0x4c001881900c2) (w 0x2042070c035001a 0x4c01a80e103fa 0x44e00982c881c3 0xc2c38d803f0431)) (q (w 0x249437e897b023e 0x216414e85b30d42 0x221c3aa87590eb6 0x141bc834d0756) (w 0xa1a01fc013060e 0x29c41ec876107d2 0x3a407284bd0e56 0x62422586ef1e62)))))) (q (q (q (q (q (w 0x1dcc4bd8015167a 0x191c3e387cf1392 0x1cc45688ab0356 0x121c01f85d7115e) (w 0x24c70d8307000a 0xccc12e83d7079e 0x44c1ad836b051e 0xcac6bb86310c72)) (q (w 0x4c0ba85e3083a 0x165c235806c802b 0x1dcc25e83d90806 0x1f3c59e8cb11392) (w 0x23c0ae88530f8e 0x44c1b582cb002a 0x107431c83cf07ae 0x178c19580931aee))) (q (q (w 0x4c030848702ea 0x56070800d006a 0xfe009892907c9 0xb2c10f80770569) (w 0x6c020406d8026 0x29c438383e90292 0xdd479886ef081e 0x1f44381834d1906)) (q (w 0x223c3e7897b0ee6 0x112c036825701a6 0x1f3c3f889c90ee6 0xc2442980230f8e) (w 0x226407c882d112e 0xd6c1b5803f000a 0xf5c12e81130666 0x10743188639079e)))) (q (q (q (w 0x178c19580931aee 0x121c0ba80031c36 0x4c0fe401b8026 0x540d0801a807f) (w 0x56070800d006a 0x1c5c01b8d8311c9 0xdac3ae89c912f6 0x1f443e387cf06b6)) (q (w 0x16cc4298113106a 0x25431c86371352 0x28a46bb88d909a2 0x5d401a85710656) (w 0x191400a88b9018e 0x4c183800d0006 0x56009801501c6 0x4c2f182fb028d))) (q (q (w 0x10ec06581e28037 0x21c11a84650546 0x12c0298a8504ae 0xf5c59e8b79009a) (w 0x6147748127090e 0x166a01bc01305ce 0x30a40a987ef07b2 0xbf40c28207006e)) (q (w 0x1f1c4e482e7090e 0x10600985b90c8e 0x91c4aa8c871415 0x1bdc16481e903fe) (w 0x45440986b306b6 0x178c00d881d041e 0x1f443938061104e 0x1ce00985b90c8e))))) (q (q (q (q (w 0x204403bc3890331 0x20742a780410026 0x4c03988110af6 0x1ce01a8015001a) (w 0xd40398e1b1035 0x83c41c4073801a 0x2aec0aa8787098a 0xc0db82f31fde)) (q (w 0x1f443938703020e 0x16e432387c71292 0x554417408f8026 0x25600988af0f0e) (w 0x118c47981551071 0x1a0437b82c903d2 0x23c04a86b306b6 0x191c3e88727020e))) (q (q (w 0x23e00985e30b72 0x41c7f784c51575 0x191c3e887270e06 0x47204ac0130b72) (w 0x83c04a81b70702 0x23e001808f11f6 0x1c2a780350081 0x5403983a3001a)) (q (w 0x3be47568c82812b 0x25ec083812f0f76 0x1d740db8f350f9e 0x34e2dc86470fa2) (w 0x38600987871059 0xbf441c803702c5 0x34c07082e7012a 0x23c0d0854f0746)))) (q (q (q (w 0x540308073000e 0x3860098035001a 0x153c44780411159 0x1060308007011e) (w 0x318c315847b0fe1 0xb240ff826d0c0e 0x1bdc33e81530046 0x1acc242835b0f5e)) (q (w 0x8e00985e3090e 0x23c01180e10081 0x191c01a8061000e 0x3400a85b900e6) (w 0x23ec04a811c8083 0x23c01180411146 0x1840068003000e 0x542dc80730c8e))) (q (q (w 0x5643c388368047 0x10600981070b72 0x24e41ad86f70591 0x118c0f480411156) (w 0x16e432387d10e4e 0xa4a020c0130bc6 0x7a42bf86d114b6 0xb241e78b070c0e)) (q (w 0xc140b1850318f2 0xbf42f185b90a2a 0x234c06e408f8026 0x23c41b8bb70f76) (w 0x2c7f7813501aa 0x1c0c3ae810700e2 0x1f3c3b987d10e4e 0x18447885b90c8e)))))))) (q (q (q (q (q (q (q (w 0xb9c70d800711ce 0xe1c1db408f8026 0x22ac49c848506b6 0x7740208897011e) (w 0x386c00388f111ce 0x1f1c4a480230192 0x542dc80730c8e 0x4c006800300c2)) (q (w 0x5543c38834800f 0x4c00188b91032 0x14544a0825c8047 0xc06988350083) (w 0x18403b871680c3 0x206400a8023019a 0x342f180c70006 0xd4322800709a2))) (q (q (w 0x239200ac0130a9e 0xc003801502c2 0x236200ac013001a 0xc00380150132) (w 0x4c1cf4003801a 0x3c21f8496800f 0x3146dd8b3d030e 0xadc07a804503ce)) (q (w 0x319c493846b1cb2 0x121c03885b70c16 0x23e42608233041e 0xd441281b7005e) (w 0xde400189090402 0x2c5c486400d916a 0xc48484c1001a 0x24242608e04801b)))) (q (q (q (w 0x4405f40158006 0x3445082e70186 0x24242608233002a 0x8ca006c0130006) (w 0xc01a88231c9a 0xc4453840118942 0x1bf44bd8bb51e62 0x1d6c07280e91292)) (q (w 0x26ec12287550eb2 0x974089883d0666 0x23dc31886390846 0x178c19580931aee) (w 0x23f445981b706f2 0x4c01f800502ea 0x27c44f84c71216 0x340088013007e))) (q (q (w 0x5d400340118006 0x1e00680110026 0x1c008ce1b11d9 0x1e0068003013e) (w 0xd44118e4d1f89 0x5600684a10006 0x7a429783fb0de1 0x16dc65f82b905b2)) (q (w 0x6dc107892701f6 0x8e009807106f2 0x9142aa89eb0989 0x1e1c41e80230666) (w 0x23f41078379124e 0x22cc0db8071119a 0x16dc263890b002a 0xc006801b11ee))))) (q (q (q (q (w 0xda00ac013000e 0x153c01a81630772 0xb9c003800d0036 0x4c0018015113e) (w 0x78c16880ca8047 0x12c5428087046a 0x2943f78217009a 0x1274288815317b2)) (q (w 0x2c4401b81851dd2 0xd416482fd0406 0x6c2a78007090e 0x5444f82e7001a) (w 0x8e00980230006 0x45c3778f310479 0x1c8c3ad87a7087a 0x1bfc38087031292))) (q (q (w 0x1fba022c5b70df2 0xa8c0a98671059e 0xdac01b8185093a 0x227c17382fd0046) (w 0xd42f1801b002a 0x153c003800d090e 0xc00880130006 0x1e0068ce9001a)) (q (w 0x18ac0ed8bed0979 0xb240ff826d0c0e 0x54c31882cf003e 0x127c3d784150dee) (w 0x121c2f18209090a 0xc009835b0746 0x1c6a58007001a 0x7f444f4007801a)))) (q (q (q (w 0x460098265001b 0x5d40088a2911ed 0xcac09440118026 0x141c00981750d62) (w 0xd4411801111da 0xc484800711c2 0x90c181848e8023 0x178c195869914ae)) (q (w 0xd42a784d10026 0x444858909000e 0x23b200ac0031166 0x4448580150ace) (w 0x4600188b31212 0x17ec1fd8ead1339 0x1c0c3dd8f35026e 0x1a0c4bc87a70eba))) (q (q (w 0x23f42918bcb0476 0x560db8071119a 0x227c1b58ef51911 0x54485829114ae) (w 0x4c2f18041107a 0xd4411854f09a2 0x22cc484800711c2 0xeba00dc0110006)) (q (w 0x16f415b88f7012e 0x181c4e5862b0b62 0x195c24e8b0708ee 0x1f2c13183330c66) (w 0x1ac42e88b1d19fa 0xd441188cd0bc6 0x44459800711c2 0x242400d88ed0a0e)))))) (q (q (q (q (q (w 0xb22008c0130006 0x1bdc1218633165e 0x178c1048485082a 0x1344009835b0746) (w 0xd4484801102e2 0x2432001c0070006 0xbc47c82651a6a 0xfc45081f90402)) (q (w 0xd441280071116 0x3d41a540118006 0xf7c038838f0037 0x228429181b70022) (w 0x23e4003888b04ca 0xd44128201005e 0x8e0098003116a 0x1c44581f50899))) (q (q (w 0xc0178035104a 0x2a3c01140078022 0x1e0018007121a 0xe0038d410005) (w 0x3c12b84d91385 0x130c06c89df0bd6 0x43440c40078232 0x5d400340118026)) (q (w 0x11fa003c0df0026 0x954105856303c2 0xb8435e84af0faa 0x1c0ba80930656) (w 0x1c22c40238026 0xdba003c0030022 0x4c195807f109a 0x4ec22088028023)))) (q (q (q (w 0x267407a81a50372 0x148c1bc863f1126 0xfe31f88b2806b 0xb642f58333006a) (w 0x116400981750006 0x50201ac0070006 0x95c03c825300a2 0xbac1b783d704fa)) (q (w 0x8341f085eb0936 0x198c26582d910ba 0x116400981750006 0x128400180350ad6) (w 0x13c22c4007800e 0x4c0018007006b 0x3646dd831e800f 0x27ca020c4870986))) (q (q (w 0x10441e404b868a 0x43c00b88f70096 0xc31f800313be 0x10631f8002802f) (w 0xc00380170761 0x2c1a00bc003007e 0x184c12b8d9f029e 0x277c5cd84c3090e)) (q (w 0x6b41268802809b 0x93c1a28493034a 0xffc25d883d11d6 0x67c08788f716a6) (w 0x277c026863f11da 0x19fc18384c301be 0x1c00183b10006 0x5e001803f002e))))) (q (q (q (q (w 0x35c026c0130b69 0x3d44bd8ca9107a 0x135444987e51006 0x148c1bc859f0c7e) (w 0xfe001803f0006 0x74c2848ebb0ad1 0x6b440140518996 0xfe442b84930162)) (q (w 0x20f41a28ebb016a 0x23dc14f85f300a2 0xffc00784770942 0xc4c7418ba680a3) (w 0x1862b984cb0a12 0xe9c3af81e91101 0x1ce1a281ad0582 0x349450c861f02d9))) (q (q (w 0x1cc40180b1011a 0x3aec2b7856909ce 0x16f4030883d038e 0x1442b985ff034e) (w 0xde4001867f060e 0xffc00784770082 0xfc09f84cb14c6 0x7c04240518026)) (q (w 0x1d7c07a85df027a 0x2e40d682c11262 0x7e0098003068a 0x23430f816d1e79) (w 0x139c00f88030162 0x3aec05a856f0ad2 0x69c030883d038e 0x16dc47b85730bfe)))) (q (q (q (w 0xc1c23b80510b62 0x298c1ff800f0cfe 0x10401f813f0996 0x104459401f8026) (w 0x11640038017003e 0xbb413940078006 0x14ec2988110802f 0x4c1ac8226803f)) (q (w 0xc01a8006807f 0xbac00840078026 0x5d4106845b05b2 0x4c02780030cc6) (w 0x1474092823e8023 0x26c026825700ea 0x10340dd86250a86 0x43c25b40358026))) (q (q (w 0x121c06f89df0a8a 0xca028c17d1c9a 0xce239806f0582 0x18610789871375) (w 0x1be1ef85b71191 0x1db43dd81331325 0xdcc03787550fae 0x744290806106ee)) (q (w 0x20f41a281b10102 0xf7c0198803006a 0x23f418380050b6e 0x4c02788b31216) (w 0x4c1018ab88067 0x233c026861a806b 0x16f420b80351e52 0x15cc43e866d0716))))))) (q (q (q (q (q (q (w 0xc1c001803311ee 0x12841e6890b009e 0x242c028807b0026 0x116400380110082) (w 0x1f40c040078006 0x9b4036825707ae 0x119445d81bd01fa 0x46009832b02ea)) (q (w 0xce20780e90da5 0x31b2028c6391099 0x30dc53687750cca 0x11cc0788c33004e) (w 0x1400888031916 0xde4001867f060e 0x23dc0db8215107a 0x4c00380410126))) (q (q (w 0x1ce0088c8a80df 0x19fc049806f026a 0x10441e8007036e 0xeac5808ec480df) (w 0x1e9c14c8075976a 0x24944e489490eb6 0x1be437f87010e06 0x23f4183800500de)) (q (w 0x23dc0db849506f2 0x10400380030126 0xaec39486e280df 0xd7c61782bf0042) (w 0x323a010c75d0dd2 0x1dd43f384050b1e 0x3c461980270042 0x444018c8b08e6)))) (q (q (q (w 0x23f4183800501f6 0x23dc0db84950cfe 0x20f400380030126 0x46009806f0082) (w 0x24c0208073000d 0x4409a40218cfe 0x20f40108007036e 0xa1403a40118082)) (q (w 0x1c0c4a4875b0f4e 0x8624a86f90e02 0x914037c0e902d1 0x8400884f3068a) (w 0xe8c0db83790d7e 0x23f418380050cc6 0x19fc04988f7000e 0x4602088ed0006))) (q (q (w 0x2fb45ec88d70105 0x99c1c681f30556 0x82c12a87d50ac6 0xc1c00888b305c2) (w 0x128c02080070256 0x4c04981750656 0x233c02388328023 0x123c23285c1081a)) (q (w 0x1514243883d1176 0x1040ba832b0946 0x9d40b540478026 0x2bbc1b88e450346) (w 0x6dc3ae870f1376 0x68a039c34509e6 0x18e476482c9127a 0x177c2f0858504de))))) (q (q (q (q (w 0x1e9c3ee8b010cce 0x17ec12787b700e6 0x3d407b80fb097a 0x23f418380050cc6) (w 0x128c2a28093090e 0x6dc1d181750656 0xd14279815b000e 0x4c0018041008e)) (q (w 0x8e41cd887880e7 0x2fb425e8055119e 0x121c18386630b82 0xcac25185450126) (w 0x56c1d1804102ea 0xad202ac0130006 0x4c02c8c8b05c6 0x6dc039813480b3))) (q (q (w 0x104023805500b2 0xddc17a4055800e 0x199c4dd8b0106e6 0x60c3ec875b0f4e) (w 0x15437d87010e06 0x6dc02384f3068a 0x31f2023c0070006 0x11c45982e104b6)) (q (w 0x24c008890b0a8a 0x5d4183832b0946 0x46009804111da 0x128c0cf8a2d1261) (w 0x4ac13181750656 0x8c4598345000e 0x2d4c41e8003060e 0x4c02088e10022)))) (q (q (q (w 0x2a1415888788047 0x14d4363856d119e 0x67c011890b0d4a 0x5d419584a30126) (w 0x4425f8bd7090e 0x46009804111c2 0x8e4858bed1631 0x20f436d831d153d)) (q (w 0x6dc09584a109a2 0x264a023c8ed01fe 0x16409a81af0306 0x1436c82070426) (w 0x358c16688fd060e 0xf7c07f81b70d46 0x16c13b866680ab 0x1e9c3cf875d0fb2))) (q (q (w 0x1004072828109f6 0x1409a801d1afe 0x3fc0db82cd060e 0x199a00ec34509e6) (w 0x60c3ec87a700ce 0x15400e86fb0e06 0xf7c02384f3068a 0xc1c00280bd11ee)) (q (w 0x358c6b2890b11fa 0x3fc0db80030d46 0x10447680070022 0x11e00985ea803b) (w 0x1f542b18f3704a9 0x5d4023832b05c2 0x7402ac8b30026 0xed418e401d8082)))))) (q (q (q (q (q (w 0x1be41d581350666 0xde463d81c10eaa 0xc4485405b81fe 0xf04485403180b6) (w 0x5ba02dc37106f2 0xc607f803118d6 0x4c43c83b50685 0xc34511805e80cf)) (q (w 0x69413180670322 0x10dc401812b0062 0x4c07f8c7b0df2 0x16c00380110006) (w 0x7419581750946 0x101202fc0130082 0x1f5c3b6866702ee 0x1642d683d918f6))) (q (q (w 0x185419983510442 0x200c284804300ce 0x6940d982630352 0x146c29485270062) (w 0x177c48583cf1126 0x15cc0fb821d0866 0x128c02d805f11ee 0xc1c00280030656)) (q (w 0x3fc47e81750256 0x153c00380410022 0x10402a8013003a 0x9b411682568023) (w 0x4840bc806302a2 0xd40d38359063e 0x4c30e85730b7a 0x4dc3a384c4803b)))) (q (q (q (w 0x83c2db8021124e 0x6dc0388307000a 0x11a010c01306f2 0x3a0c7c988cf0b02) (w 0x348c13686011332 0xb5c18f87d500c6 0x15cc30e81a70b7a 0x19fc35f802111ee)) (q (w 0x23b447e80030cc6 0x441d1804116a6 0x12f2018c013000e 0x2ee407a87751d1a) (w 0x11cc1608a9d18ce 0x16dc2a480af1006 0x121c0088071041e 0x1c5a988ed036e))) (q (q (w 0x4c02080311216 0x196c19686da8087 0xb5c43e85fd0716 0xc4485804311ee) (w 0xc60208011060e 0xfc628817b031d 0x200c23582e50922 0x1dcc12b8b650816)) (q (w 0x30cc3928019004e 0x1c41838005098a 0x16dc1078b5311da 0xd640df83b508ca) (w 0x4c07d80f5107a 0x79428f85908033 0x2c04185827106fa 0x1c8c3d381170492))))) (q (q (q (q (w 0x1bfc38189251292 0x125429781370df2 0x83c0388307000a 0x86c4aa40278b6e) (w 0xfc058847b031e 0x6401381b51006 0x23b40df88fd01ea 0x71200cc83d16a6)) (q (w 0x11ec10d8ce717da 0x124401f8bd90162 0x594135880305ca 0x2d4c47681bf0032) (w 0x66009883d06b2 0x20f400c8d011215 0x23dc0df801c8033 0xc01888b30032))) (q (q (w 0x104003883d0022 0x1be42fd8cdc8033 0x3dc18380050eaa 0xd9c1ec88c901f6) (w 0x762db81ab01ea 0x243338b0119e1 0x1c0c0c187d90f4e 0x7409a89270df6)) (q (w 0x23f41a2804b1216 0x83c27981ab00e2 0x2c0464d897e8013 0x13145d9872512f6) (w 0xc1c0028137176e 0x16dc10781ab00e2 0x1cf4162401d8026 0x157408f827108e6)))) (q (q (q (w 0x1e9c08b84630492 0x1bfc38189490e46 0x1c418380050df2 0x9e2db820f0356) (w 0x1c4013801d0269 0xd9200ec4f30356 0x29bc0078b070c62 0xe442d3896f05aa)) (q (w 0x7448580130d4e 0x23f400180091166 0x4402080070032 0x33d400b82568013) (w 0x16f416b80350a82 0x23dc0098573090e 0x2602088e10012 0x73200bc20f1239))) (q (q (w 0x8c00b88b30d7a 0x6400880070006 0x2447684bf17ae 0x126200cc04111c2) (w 0x6447b86190b4a 0x121c00488ed097e 0x16b2004c04111c2 0x66043804907de)) (q (w 0x200c172847b019d 0x359429188b305de 0x1604314402381fe 0x105c02386dd10aa) (w 0x21f41c5822f0792 0x64011890b0cda 0x69c2de85ff006a 0x3bd447b8573060e))))))))) (q (q (q (q (q (q (q (w 0xb7c36d800f0022 0x24250854f09a2 0x4c02080070256 0x1be42f988c28047) (w 0xde407f813517ce 0x16a457e8230804f 0x662548e830032 0x18042ff8351044d)) (q (w 0x70440184830032 0x4ac18383790d52 0x15cc2de803501fe 0x23b425080651216) (w 0x2477a88f70046 0x4c0208011000e 0x137c2ff800e8033 0xb9424181d70c5a))) (q (q (w 0x764056817f0142 0x6445986bd06b2 0x15cc0d385bd006a 0x1c0048ef511ee) (w 0x23b412585090022 0x3e00980410046 0xb4a00cc1a9004d 0x20ca011c1ab09e6)) (q (w 0x9b42d2822b0262 0x249412886010bfe 0x7c0d385730df2 0x20f42de802311da) (w 0x4477a88f7001e 0x10400180070012 0x3bc643401f8026 0x7c75a88030906)))) (q (q (q (w 0x8c47686bd01fe 0x6445981a712aa 0x23dc007883d0b7a 0x4403880091dea) (w 0x4c0208003000e 0x644598959020a 0x16f401188ed00e2 0x3bd447b800f107a)) (q (w 0xc00380090022 0x186c20b40198082 0x7ec336887d0716 0x128418380191216) (w 0x1c0048ef511ee 0x4c00780410022 0x26009811a800f 0x9540ef8383101d))) (q (q (w 0xb9c21c400f8446 0x22402b40118026 0x8a405983f3044e 0x5e40a6826d0122) (w 0x6609181c10a12 0x238448581c303f9 0x13c45987990012 0x4c0208007113e)) (q (w 0x7c4de856a803f 0x208c003889f0012 0x1c00640098082 0x1682006c0130082) (w 0x42401b8803173a 0x3409582c90666 0x23b41d18009090e 0xb9c1dc857b0b56))))) (q (q (q (q (w 0x4c0038041113e 0x139c17f8724803f 0xdc4018c291556 0xee400f81e90212) (w 0x16dc09582e7107a 0x15ec47b83a3001a 0x1c44f85ab11da 0x7e00980410012)) (q (w 0xb747ae82db0c21 0x15ec11a81850bce 0x18aa011c01305ce 0xb24156862d0afa) (w 0x9841cd82d1030a 0xf8c501846b0046 0x39437a80f50072 0x4dc5db8abb1006))) (q (q (w 0xd1427980450b42 0x19fc35f801f02b6 0xb9c46688fd0cc6 0x23dc00685b700e2) (w 0xe8c00484870af6 0x23842d588ed0016 0xc0208007113e 0x11cc501401f8026)) (q (w 0xdc40183d9173a 0xee4093810906ce 0x16dc038812b05ce 0x121c2bd88f7001a) (w 0x23b400583a30012 0x104003889f0b56 0xdc61440238026 0xfdc11a8c9504c2)))) (q (q (q (w 0xe745a4836700a6 0x15ec0018663024e 0x16ac004812b05ce 0x4c0038041113e) (w 0x3400f890b0046 0x7e02083a311c2 0x431183f11621 0xb9c470801f1166)) (q (w 0x4c0038041113e 0x89416880aa8003 0xee4026802d1dd2 0x17cc41e80f5037a) (w 0x2a1c00a838f06ba 0x16dc173867f0a46 0xf7c2a7800b0942 0x1c44f857b11ee))) (q (q (w 0x2400680710002 0x233a00ac0130082 0x20cc008860f0b5e 0xb7c36d87830ea2) (w 0x227c1ce82e70772 0x4600980070082 0x60c3ec830f0ccd 0xd1427981930df6)) (q (w 0x544858011107a 0x4ac250854f09a2 0x6bc0e8840f14e2 0x36c47e88cd07be) (w 0x15ec47b85b70006 0x4004800d00e2 0x1c020889f0016 0x15dc46740118026)))))) (q (q (q (q (q (w 0x1e0c28482e70032 0x2b6200ac0130382 0x14246d7814b0456 0x4d200cc24b0382) (w 0xd4400c80f51aaa 0x92c7748ebb002a 0x15ec47b82e70772 0x128400680710256)) (q (w 0x227c00580090002 0x10400888ed000e 0x55c41940158026 0xb0404b84b08033) (w 0x171400c401f8b6e 0x6675d81cb033a 0x1f6427a842b0ccd 0x1bec294852708ea))) (q (q (w 0x8e09a838f1516 0x66774801904d9 0x16941158ad9010d 0xa2405480b101a2) (w 0x7fc16e82c90056 0xb9c1258d250032 0x4ac0038041113e 0x4c0e584830012)) (q (w 0x7c401802301ea 0xc00a883d068a 0x16dc03888cd11fa 0x41ef8009001a) (w 0x227c005857b11ee 0x10400888ed000e 0x4c1dc40158026 0x2e541e983c08033)))) (q (q (q (w 0x7fc2f389ad073a 0x242c29e86a510a2 0x23b4003889f002a 0x4600980410022) (w 0x17434180330315 0x148c24a81d1035e 0x16dc03881ab09e6 0x4c035401587be)) (q (w 0x23f4001801511da 0x4004800d119a 0x205441e857b11ee 0x10444f80111166) (w 0xd5a000c013000e 0xfc4000890b1e36 0x227c17380111166 0x60098041000e))) (q (q (w 0x1e27981ab1a61 0x724625815f04ad 0xcc4000400981e6 0x11940b3831e801b) (w 0x4600984870932 0x16dc01085d5053d 0x914279806e8043 0x10a40088839171e)) (q (w 0x20da011c6630042 0x8c47380170022 0x2aec07a8516802f 0x1c4008882d008a) (w 0x226c44c88970abe 0x19140178663002e 0x27c243812b000a 0xc00084c117ae))))) (q (q (q (q (w 0x13045eb80090026 0x36ec01d40098002 0x2c5c04584a31962 0x13045eb84870b92) (w 0x2004c0090002 0x35cc46c40178466 0x172458b88e50042 0x401788db0006)) (q (w 0x340048895002e 0xbac30f84aa8047 0x116c10684e90b0a 0x11c0ca87d504ae) (w 0x9e00981750002 0x42e480510031 0x2ec66740198026 0x103400c87511dfa))) (q (q (w 0x6600980010d3e 0xf3c317846b14d9 0x4c2f382b305ba 0x17943a58b468057) (w 0x29bc630851b0902 0xac7648efd171a 0x245427985a10ff2 0x172434f8019106a)) (q (w 0x236c2db80030746 0x844728001005e 0x23640db802700e2 0x225446d80230992) (w 0x401780030012 0x3ac4544009801a 0x20ba010c001013e 0x22bc456801d0022)))) (q (q (q (w 0x381445588b7111e 0x130457d8a3d17ae 0x1724006802f0006 0x4600480210002) (w 0x132446c801d0409 0x22a401286b90ca6 0x4444a88dd11b6 0xbc00185c90042)) (q (w 0x26004800d0002 0x1fa4006c06d06a1 0x148c06082e91012 0x1f54023825706f2) (w 0x6540ba82d90666 0x15ac085802f103a 0x4c00084c90942 0x4414188268023))) (q (q (w 0x5c08580091022 0x3412040118002 0x11c12b810b069a 0x40ca87d502ea) (w 0xb2c255400d8026 0x7600983510602 0xadc1718a7909f5 0x74420839b0416)) (q (w 0xc331828311e2 0x5c26482d9005e 0x5d402382570746 0x4c00081950faa) (w 0xccc00487bf0043 0xb64264800d0022 0x4c000801702ea 0x20400e882c801b))))))) (q (q (q (q (q (w 0x225c01083df0a46 0x132412b800d1132 0x5c02382d90faa 0x240018175032a) (w 0x360098001005e 0x1ff40e78e951125 0xde40178de9103a 0x1552008c52309aa)) (q (w 0x446f48839171e 0x198c2cf87e70eba 0x2c0c2b54011805e 0x239a008c4a10022) (w 0x25340178ef5007a 0x400685c90022 0x861bc80090006 0xb3422982bd0529))) (q (q (w 0x6a44d58a671126 0x3bd441c8b8f00e2 0x198c00880ff0042 0xc006802f0012) (w 0x4600085c906f2 0x128440e8de90ad5 0x844a689848043 0xbc00884cd0992)) (q (w 0xde400680090002 0x172458b809c8023 0x8e00880218002 0x7545378b070565) (w 0x18428d8371171a 0x6440483450102 0x209c1ef85c90d3e 0x1284264856b0022)))) (q (q (q (w 0xbc006881d0006 0x240008023099a 0x3477a80238026 0x337441c40258012) (w 0x1e9c58080190eee 0x358c38087030eb6 0x1c40db8add026a 0x2eec012842911ce)) (q (w 0x14322800303de 0x440068001005e 0x46004802301fe 0x440008cd31021) (w 0x26740f68eac8047 0x1ddc20788c70672 0x7440d7838f0bee 0x6dc2918a87092a))) (q (q (w 0x962db83df00e2 0x20b40e5801f0fe1 0x225c35b803d01ce 0x226444d8005004a) (w 0xac5cc4027805e 0x7c28d87f11b2a 0x6441684f30102 0x2eec34f8897036e)) (q (w 0xf7c2db80271146 0x1400185c900e2 0x4444c800d0012 0x360118001005e) (w 0x408580eb1025 0x91c01484068023 0x663b6871f00d2 0x27643c487ad1799))))) (q (q (q (q (w 0x7ac2ab846f081e 0x17d43ce80190da6 0xf7c2918a871a26 0x40408185b7041e) (w 0x5cc26688128033 0x1b0c00c80a30042 0x1400185c90022 0x3422781450012)) (q (w 0x284c41740118002 0xb64291801d058e 0x11c3ea88b704ae 0xc0ba80eb0506) (w 0x2400880ff001a 0x6600980010b92 0x6477a87791159 0x34000802f0b92))) (q (q (w 0x22aa008c0090022 0x407580170992 0x43d4856a802f 0x6477a81428033) (w 0x1284000802f002e 0x4600680110012 0x34d4451801501d9 0x226c002800301d6)) (q (w 0x4447802f1132 0x3400882110012 0x2cec44b40058026 0x34008888f000a) (w 0x65c1a540058002 0x20440480098f06 0x207441383df0a46 0x29c01780031c9e)))) (q (q (q (w 0x34d417383f10c8a 0x1400085c90ca2 0x3c12b400d8026 0xfc40ba8479008e) (w 0xd2a007c01305ce 0x92008c0130336 0x16dc291812d031a 0x540458352802b)) (q (w 0x1724007800d0022 0x1417383f11a6a 0x5600980030002 0x23ec00d86971575) (w 0x2c0068011002a 0x34d417383f1005e 0x1400085c9001e 0x24417400b8026))) (q (q (w 0x2dc45688b7000e 0x34d455e800b1152 0xbc00185c9151e 0xb9c1f88645014e) (w 0xe0098001000a 0xfc43d48f090695 0xc002800105ce 0x26)) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  intro h28 h36 h44 h58 h59 h64 h74 h79 h81 h92 h100 h106 h114 h120 h123
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u50 := (R u114 Z2541 114)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2543894 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3913,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u114 Z928 114),(R u36 Z1837 36),(R u120 Z2839 120)⟩,⟨⟨Z184,Z4041,Z184,Z184⟩,(R u85 Z1106 85),(R u120 Z2053 120),Z3231⟩,⟨⟨Z528,Z4158,Z528,Z528⟩,(R (R (R Z1338 u74 74) u92 92) u122 122),(R u106 Z2362 106),Z3437⟩,⟨(R u79 Z751 79),Z1580,(R u114 Z2586 114),Z3670⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3935,(R u1 Z40 1),(R u1 Z40 1)⟩,Z969,(R u101 Z1901 101),(R u120 Z2902 120)⟩,⟨⟨(R Z296 u69 69),Z4063,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1154,Z2170,Z3296⟩,⟨Z554,(R u85 Z1475 85),Z2387,Z3510⟩,⟨(R u79 Z775 79),Z1601,Z2630,Z3760⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3960,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1008,(R u101 Z1941 101),(R u58 (R u57 Z2950 57) 58)⟩,⟨⟨Z378,Z4089,Z378,Z378⟩,Z1199,(R u106 Z2252 106),Z3317⟩,⟨(R (R Z615 u74 74) u92 92),Z1514,(R u79 Z2421 79),Z3564⟩,⟨(R u79 Z807 79),Z1659,(R u114 Z2677 114),Z3825⟩⟩,⟨⟨⟨(R u36 Z151 36),Z4019,(R u36 Z151 36),(R u36 Z151 36)⟩,(R u85 Z1060 85),(R u101 Z1997 101),Z3155⟩,⟨⟨(R u65 Z450 65),Z4130,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u120 Z1226 120),(R u101 Z2320 101),Z3352⟩,⟨Z690,Z1542,Z2472,Z3632⟩,⟨Z823,(R u36 Z1774 36),(R (R Z2776 u50 50) u56 56),Z3881⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3918,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z941,(R (R u36 Z1843 36) u44 44),Z2849⟩,⟨⟨(R Z192 u100 100),Z4047,(R Z192 u100 100),(R Z192 u100 100)⟩,(R u85 Z1110 85),(R u121 (R u106 Z2096 106) 121),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R Z538 u15 15),Z4165,(R Z538 u15 15),(R Z538 u15 15)⟩,Z1358,(R u106 Z2368 106),Z3451⟩,⟨(R u79 Z760 79),(R u79 Z1585 79),(R (R u114 Z2592 114) u122 122),Z3721⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3943,(R u1 Z45 1),(R u1 Z45 1)⟩,Z979,(R u37 Z1907 37),(R u120 Z2908 120)⟩,⟨⟨(R u79 Z331 79),Z4069,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u85 Z1166 85),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3300⟩,⟨Z558,(R u85 Z1487 85),Z2399,Z3517⟩,⟨Z789,(R (R Z1628 u28 28) u64 64),(R Z2642 u123 123),Z3784⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3987,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1014 u28 28),(R u37 Z1960 37),Z3095⟩,⟨⟨Z401,Z4093,Z401,Z401⟩,Z1214,(R u106 Z2261 106),Z3321⟩,⟨(R (R Z644 u5 5) u15 15),Z1525,(R u79 Z2427 79),Z3575⟩,⟨(R u79 Z811 79),(R u101 (R u65 Z1698 65) 101),(R u120 (R u114 Z2684 114) 120),Z3860⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4025,(R u36 Z157 36),(R u36 Z157 36)⟩,(R u85 Z1068 85),Z2009,Z3187⟩,⟨⟨Z470,Z4135,Z470,Z470⟩,(R u121 Z1265 121),Z2332,Z3399⟩,⟨Z694,Z1546,Z2483,Z3641⟩,⟨Z883,Z1791,(R u120 Z2793 120),Z3895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3924,(R u65 Z25 65),(R u65 Z25 65)⟩,Z946,(R u101 Z1889 101),Z2858⟩,⟨⟨Z286,Z4051,Z286,Z286⟩,(R u21 Z1130 21),(R u121 Z2109 121),(R Z3260 u123 123)⟩,⟨(R u79 Z543 79),(R (R Z1366 u28 28) u59 59),(R u106 Z2372 106),Z3488⟩,⟨(R u79 Z765 79),(R u79 Z1589 79),Z2601,Z3742⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3947,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z983 u81 81),(R u101 Z1932 101),(R u121 Z2939 121)⟩,⟨⟨(R u79 Z335 79),Z4074,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u85 Z1170 85),Z2203,(R u120 Z3304 120)⟩,⟨(R (R Z588 u28 28) u44 44),Z1496,(R u79 Z2412 79),Z3524⟩,⟨Z793,Z1646,Z2647,Z3792⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3999,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1034,(R u37 Z1970 37),(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨Z405,Z4099,Z405,Z405⟩,(R u120 Z1218 120),(R Z2274 u100 100),Z3326⟩,⟨Z651,Z1532,Z2437,Z3602⟩,⟨Z815,(R (R Z1737 u42 42) u50 50),Z2700,Z3864⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4031,(R u36 Z161 36),(R u36 Z161 36)⟩,(R u21 Z1077 21),Z2026,Z3200⟩,⟨⟨(R Z481 u42 42),Z4140,(R Z481 u42 42),(R Z481 u42 42)⟩,(R u121 Z1277 121),Z2344,Z3424⟩,⟨Z706,Z1553,Z2487,Z3656⟩,⟨(R Z908 u50 50),Z1811,(R u114 Z2798 114),Z3902⟩⟩⟩,⟨⟨⟨⟨Z35,Z3930,Z35,Z35⟩,Z959,(R u101 Z1894 101),(R u120 Z2893 120)⟩,⟨⟨Z290,Z4058,Z290,Z290⟩,(R u21 Z1141 21),(R (R u106 (R Z2166 u74 74) 106) u122 122),(R u120 Z3292 120)⟩,⟨Z547,(R (R Z1391 u92 92) u123 123),Z2379,Z3501⟩,⟨(R u79 Z771 79),(R u79 Z1596 79),(R (R Z2616 u49 49) u59 59),Z3752⟩⟩,⟨⟨⟨Z88,Z3954,Z88,Z88⟩,(R Z988 u81 81),(R u101 Z1937 101),(R u121 Z2943 121)⟩,⟨⟨Z353,Z4083,Z353,Z353⟩,Z1187,(R Z2220 u123 123),(R u120 Z3308 120)⟩,⟨Z600,Z1504,Z2416,Z3546⟩,⟨Z797,(R Z1655 u92 92),(R u36 Z2667 36),Z3820⟩⟩,⟨⟨⟨Z141,Z4013,Z141,Z141⟩,(R Z1039 u92 92),(R u101 Z1987 101),(R u121 Z3138 121)⟩,⟨⟨(R u65 Z443 65),Z4124,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1222,(R u101 Z2304 101),Z3335⟩,⟨(R Z669 u69 69),Z1538,(R (R Z2458 u44 44) u64 64),Z3616⟩,⟨Z819,Z1765,(R u101 (R u85 Z2742 85) 101),Z3874⟩⟩,⟨⟨⟨Z175,Z4035,Z175,Z175⟩,(R u21 Z1081 21),Z2046,(R Z3207 u122 122)⟩,⟨⟨Z516,Z4152,Z516,Z516⟩,(R (R Z1309 u25 25) u28 28),(R Z2354 u42 42),Z3432⟩,⟨(R Z720 u74 74),Z1560,(R u114 Z2573 114),Z3663⟩,⟨Z923,(R Z1815 u100 100),Z2826,Z3908⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3915,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u114 Z929 114),(R (R u36 Z1839 36) u44 44),(R u120 Z2840 120)⟩,⟨⟨(R Z189 u100 100),Z4043,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u85 Z1107 85),(R u120 Z2057 120),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z532,Z4159,Z532,Z532⟩,(R (R Z1339 u74 74) u122 122),Z2365,Z3439⟩,⟨(R u79 Z753 79),(R u79 Z1582 79),(R (R u114 Z2588 114) u122 122),Z3689⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3937,(R u1 Z41 1),(R u1 Z41 1)⟩,Z970,(R u101 (R Z1904 u69 69) 101),(R u120 Z2903 120)⟩,⟨⟨(R Z297 u69 69),Z4064,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u85 Z1156 85),Z2188,Z3297⟩,⟨(R u79 Z555 79),(R u85 Z1478 85),Z2388,Z3512⟩,⟨(R u79 Z776 79),Z1606,Z2636,Z3762⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3981,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1010 u28 28),Z1957,(R u58 (R u57 Z2953 57) 58)⟩,⟨⟨Z379,Z4090,Z379,Z379⟩,(R Z1205 u56 56),(R u106 Z2253 106),Z3318⟩,⟨(R Z616 u92 92),Z1515,(R u79 Z2424 79),Z3566⟩,⟨(R u79 Z808 79),(R u37 (R u1 Z1666 1) 37),(R u120 Z2678 120),Z3830⟩⟩,⟨⟨⟨Z152,Z4020,Z152,Z152⟩,(R u85 Z1062 85),(R u101 Z1998 101),Z3158⟩,⟨⟨(R Z455 u74 74),Z4131,(R Z455 u74 74),(R Z455 u74 74)⟩,(R u120 Z1227 120),(R u101 Z2322 101),Z3384⟩,⟨Z691,Z1543,Z2474,Z3635⟩,⟨Z829,(R u36 Z1775 36),(R u120 (R u114 Z2790 114) 120),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3920,(R u65 Z19 65),(R u65 Z19 65)⟩,Z943,(R (R u36 Z1844 36) u44 44),Z2850⟩,⟨⟨(R Z193 u100 100),Z4048,(R Z193 u100 100),(R Z193 u100 100)⟩,(R u85 Z1111 85),(R u121 (R u106 Z2100 106) 121),Z3241⟩,⟨⟨(R u79 Z539 79),Z4166,(R u79 Z539 79),(R u79 Z539 79)⟩,(R (R (R Z1363 u25 25) u28 28) u59 59),Z2369,Z3452⟩,⟨(R u79 Z761 79),Z1586,(R (R u114 Z2593 114) u122 122),Z3722⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3944,(R u65 Z62 65),(R u65 Z62 65)⟩,Z980,(R u37 Z1908 37),(R u120 Z2909 120)⟩,⟨⟨Z332,Z4070,Z332,Z332⟩,(R u85 Z1167 85),(R (R Z2195 u44 44) u59 59),(R u120 Z3301 120)⟩,⟨Z565,(R u85 Z1488 85),(R Z2408 u15 15),Z3519⟩,⟨Z790,(R (R Z1629 u28 28) u64 64),(R Z2644 u123 123),Z3787⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3989,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1015 u28 28),(R u37 Z1961 37),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z402,Z4094,Z402,Z402⟩,(R u120 Z1215 120),(R u106 Z2262 106),Z3322⟩,⟨(R u79 Z645 79),Z1527,(R u79 Z2428 79),Z3577⟩,⟨(R u79 Z812 79),(R u101 (R u65 Z1703 65) 101),(R u120 (R u114 Z2686 114) 120),Z3861⟩⟩,⟨⟨⟨Z158,Z4027,Z158,Z158⟩,(R u85 Z1073 85),Z2011,Z3188⟩,⟨⟨Z471,Z4136,Z471,Z471⟩,(R u121 Z1268 121),Z2333,Z3412⟩,⟨Z695,Z1547,Z2484,Z3645⟩,⟨Z894,Z1808,(R u120 Z2794 120),Z3896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3925,(R u65 Z27 65),(R u65 Z27 65)⟩,Z954,(R u101 Z1890 101),(R u120 Z2886 120)⟩,⟨⟨Z287,Z4052,Z287,Z287⟩,(R u21 Z1131 21),(R u106 Z2145 106),(R Z3262 u123 123)⟩,⟨(R u79 Z544 79),Z1378,(R u106 Z2373 106),Z3495⟩,⟨(R u79 Z768 79),(R u79 Z1591 79),Z2604,Z3746⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3948,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z984 u81 81),(R u101 Z1933 101),(R u121 Z2940 121)⟩,⟨⟨(R u79 Z343 79),Z4076,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u85 Z1171 85),Z2205,(R u120 Z3305 120)⟩,⟨(R (R Z589 u28 28) u44 44),Z1500,Z2413,Z3525⟩,⟨Z794,Z1648,(R u36 Z2655 36),Z3800⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4003,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1036 u92 92),(R u37 Z1972 37),(R (R Z3104 u92 92) u122 122)⟩,⟨⟨Z406,Z4100,Z406,Z406⟩,Z1219,Z2276,Z3327⟩,⟨(R u79 Z656 79),Z1533,Z2444,Z3613⟩,⟨Z816,(R u114 (R u106 Z1755 106) 114),(R u37 (R u21 Z2710 21) 37),Z3866⟩⟩,⟨⟨⟨Z162,Z4032,Z162,Z162⟩,(R u21 Z1078 21),(R u36 Z2029 36),Z3204⟩,⟨⟨(R Z484 u42 42),Z4148,(R Z484 u42 42),(R Z484 u42 42)⟩,(R Z1282 u81 81),Z2345,Z3425⟩,⟨Z707,Z1554,(R u121 (R u114 Z2516 114) 121),Z3658⟩,⟨Z920,(R Z1812 u100 100),Z2806,Z3903⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3931,(R u1 Z36 1),(R u1 Z36 1)⟩,Z962,(R u101 Z1895 101),(R u120 Z2896 120)⟩,⟨⟨Z291,Z4059,Z291,Z291⟩,(R u21 Z1142 21),(R (R u106 (R Z2167 u74 74) 106) u122 122),Z3293⟩,⟨Z548,(R (R Z1392 u92 92) u123 123),Z2382,Z3505⟩,⟨(R u79 Z772 79),Z1597,(R (R Z2618 u49 49) u59 59),Z3756⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3956,(R u1 Z90 1),(R u1 Z90 1)⟩,Z989,(R u101 Z1938 101),(R u121 Z2944 121)⟩,⟨⟨Z372,Z4084,Z372,Z372⟩,Z1190,(R Z2221 u123 123),Z3309⟩,⟨(R (R Z612 u74 74) u92 92),Z1511,(R u79 Z2417 79),Z3547⟩,⟨(R u79 Z804 79),Z1656,(R (R Z2669 u50 50) u56 56),Z3821⟩⟩,⟨⟨⟨Z146,Z4015,Z146,Z146⟩,(R Z1040 u92 92),(R u101 Z1988 101),(R u121 Z3143 121)⟩,⟨⟨(R u65 Z446 65),Z4126,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u120 Z1223 120),(R u101 Z2310 101),Z3337⟩,⟨Z671,Z1539,(R (R Z2460 u44 44) u64 64),Z3618⟩,⟨Z820,(R u36 Z1770 36),(R u101 (R u85 Z2745 85) 101),Z3875⟩⟩,⟨⟨⟨Z178,Z4036,Z178,Z178⟩,(R u85 Z1103 85),(R u120 Z2047 120),(R Z3209 u122 122)⟩,⟨⟨Z520,Z4153,Z520,Z520⟩,Z1319,(R u106 Z2356 106),Z3433⟩,⟨Z721,Z1562,(R u114 Z2577 114),Z3665⟩,⟨(R u114 Z924 114),(R u36 Z1824 36),(R Z2829 u56 56),Z3909⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3916,(R u1 Z11 1),(R u1 Z11 1)⟩,(R Z930 u81 81),(R (R u36 Z1840 36) u44 44),(R u120 Z2841 120)⟩,⟨⟨(R Z190 u100 100),Z4044,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u85 Z1108 85),(R Z2059 u100 100),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R Z533 u15 15),Z4160,(R Z533 u15 15),(R Z533 u15 15)⟩,(R (R (R Z1340 u74 74) u92 92) u122 122),(R u106 Z2366 106),Z3447⟩,⟨(R u79 Z754 79),Z1583,(R (R u114 Z2589 114) u122 122),Z3716⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3938,(R u1 Z43 1),(R u1 Z43 1)⟩,Z971,Z1905,(R u120 Z2906 120)⟩,⟨⟨(R Z298 u69 69),Z4065,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1157 85),(R (R (R Z2191 u41 41) u44 44) u59 59),(R u120 Z3298 120)⟩,⟨(R u79 Z556 79),(R u85 Z1481 85),Z2390,Z3514⟩,⟨Z777,Z1614,Z2639,Z3763⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3983,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1011 u28 28),Z1958,Z3052⟩,⟨⟨Z388,Z4091,Z388,Z388⟩,(R Z1206 u56 56),Z2255,Z3319⟩,⟨(R (R Z617 u74 74) u92 92),Z1516,Z2425,Z3570⟩,⟨(R u79 Z809 79),(R u37 (R u1 Z1672 1) 37),(R u120 Z2680 120),Z3854⟩⟩,⟨⟨⟨Z155,Z4021,Z155,Z155⟩,(R u85 Z1064 85),(R u101 Z1999 101),(R u58 Z3177 58)⟩,⟨⟨Z460,Z4132,Z460,Z460⟩,(R u120 Z1228 120),Z2325,Z3388⟩,⟨Z692,Z1544,Z2475,Z3637⟩,⟨(R u21 (R u1 Z836 1) 21),Z1782,(R u120 (R u114 Z2791 114) 120),Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3922,(R u65 Z21 65),(R u65 Z21 65)⟩,Z944,(R u37 Z1879 37),Z2851⟩,⟨⟨Z247,Z4049,Z247,Z247⟩,(R u85 Z1112 85),(R u121 Z2102 121),(R Z3258 u123 123)⟩,⟨⟨Z541,Z4167,Z541,Z541⟩,(R (R (R Z1364 u25 25) u28 28) u59 59),Z2370,Z3454⟩,⟨(R u79 Z763 79),(R u79 Z1587 79),Z2594,Z3724⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3945,(R u65 Z64 65),(R u65 Z64 65)⟩,Z981,(R u37 Z1910 37),(R u120 Z2910 120)⟩,⟨⟨Z333,Z4072,Z333,Z333⟩,(R u85 Z1168 85),(R (R Z2196 u41 41) u59 59),Z3302⟩,⟨Z566,(R u85 Z1490 85),Z2409,Z3521⟩,⟨Z791,(R (R Z1631 u28 28) u64 64),(R Z2645 u123 123),Z3789⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3990,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1016,(R u37 Z1962 37),(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨⟨Z403,Z4097,Z403,Z403⟩,Z1216,(R u106 Z2265 106),Z3323⟩,⟨(R u79 Z647 79),Z1529,Z2429,Z3578⟩,⟨(R u79 Z813 79),(R u101 (R u65 Z1704 65) 101),(R u114 Z2688 114),Z3862⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4028,(R u36 Z159 36),(R u36 Z159 36)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u36 Z2016 36),Z3198⟩,⟨⟨Z473,Z4138,Z473,Z473⟩,(R u121 Z1271 121),Z2339,Z3415⟩,⟨Z697,Z1548,Z2485,Z3652⟩,⟨Z895,Z1809,(R u114 Z2796 114),Z3900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3926,(R u65 Z32 65),(R u65 Z32 65)⟩,Z956,(R u101 Z1891 101),(R u120 Z2887 120)⟩,⟨⟨Z288,Z4055,Z288,Z288⟩,(R u21 Z1133 21),(R u106 Z2154 106),(R Z3263 u123 123)⟩,⟨(R u79 Z545 79),(R (R Z1389 u92 92) u123 123),(R u106 Z2374 106),Z3496⟩,⟨(R u79 Z769 79),Z1592,Z2613,Z3747⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3951,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z985 u81 81),(R u101 Z1934 101),(R u121 Z2941 121)⟩,⟨⟨(R u79 Z344 79),Z4077,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1180,(R Z2217 u123 123),Z3306⟩,⟨(R (R Z590 u28 28) u44 44),Z1501,Z2414,Z3540⟩,⟨Z795,(R Z1653 u92 92),Z2656,Z3810⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4006,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1037 u92 92),(R u101 Z1985 101),(R u121 Z3132 121)⟩,⟨⟨(R u1 Z408 1),Z4101,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1220,(R u37 Z2278 37),Z3328⟩,⟨(R u79 Z657 79),Z1536,Z2450,Z3614⟩,⟨Z817,(R u106 Z1756 106),(R u37 (R u21 Z2716 21) 37),Z3868⟩⟩,⟨⟨⟨Z172,Z4033,Z172,Z172⟩,(R u21 Z1079 21),(R Z2035 u56 56),(R Z3205 u122 122)⟩,⟨⟨Z512,Z4149,Z512,Z512⟩,Z1288,Z2349,Z3427⟩,⟨(R Z718 u74 74),Z1557,(R u114 Z2568 114),Z3660⟩,⟨Z921,(R Z1813 u100 100),Z2823,Z3904⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3933,(R u1 Z37 1),(R u1 Z37 1)⟩,Z967,(R u101 Z1896 101),(R u120 Z2899 120)⟩,⟨⟨Z293,Z4060,Z293,Z293⟩,(R u21 Z1143 21),(R (R u106 (R Z2168 u74 74) 106) u122 122),Z3294⟩,⟨(R u79 Z550 79),(R Z1393 u123 123),Z2383,Z3506⟩,⟨(R u79 Z773 79),(R u79 Z1598 79),(R Z2619 u59 59),Z3758⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3958,(R u1 Z91 1),(R u1 Z91 1)⟩,Z995,(R u101 Z1939 101),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z374,Z4085,Z374,Z374⟩,Z1193,(R Z2222 u123 123),(R u120 Z3310 120)⟩,⟨(R Z613 u74 74),Z1512,(R u79 Z2418 79),Z3550⟩,⟨(R u79 Z805 79),(R Z1657 u92 92),(R u120 (R u114 Z2674 114) 120),Z3823⟩⟩,⟨⟨⟨Z149,Z4017,Z149,Z149⟩,(R Z1041 u92 92),(R u101 Z1995 101),(R u121 Z3144 121)⟩,⟨⟨(R u65 Z447 65),Z4127,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u120 Z1224 120),(R u101 Z2311 101),Z3339⟩,⟨Z684,Z1540,(R (R Z2461 u44 44) u64 64),Z3619⟩,⟨Z821,(R u36 Z1771 36),(R u101 (R u85 Z2746 85) 101),Z3879⟩⟩,⟨⟨⟨Z179,Z4037,Z179,Z179⟩,(R u85 Z1104 85),(R u120 Z2051 120),(R Z3210 u122 122)⟩,⟨⟨Z521,Z4156,Z521,Z521⟩,(R (R Z1336 u92 92) u122 122),Z2358,Z3434⟩,⟨(R Z722 u74 74),Z1566,(R u114 Z2580 114),Z3666⟩,⟨(R u114 Z925 114),(R u36 Z1825 36),(R u120 Z2837 120),Z3911⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3917,(R u1 Z16 1),(R u1 Z16 1)⟩,Z936,(R (R u36 Z1842 36) u44 44),(R u120 Z2842 120)⟩,⟨⟨(R Z191 u100 100),Z4045,(R Z191 u100 100),(R Z191 u100 100)⟩,(R u85 Z1109 85),(R u121 (R u106 Z2093 106) 121),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R Z534 u15 15),Z4161,(R Z534 u15 15),(R Z534 u15 15)⟩,Z1341,(R u106 Z2367 106),Z3449⟩,⟨(R u79 Z759 79),Z1584,(R (R u114 Z2591 114) u122 122),Z3719⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3939,(R u1 Z44 1),(R u1 Z44 1)⟩,Z972,(R u37 Z1906 37),(R u120 Z2907 120)⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4066,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R u85 Z1159 85),(R (R (R Z2193 u41 41) u44 44) u59 59),(R u120 Z3299 120)⟩,⟨(R u79 Z557 79),(R u85 Z1482 85),Z2394,Z3515⟩,⟨Z788,(R Z1627 u28 28),(R Z2641 u123 123),Z3764⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3985,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1013 u28 28),(R u37 Z1959 37),(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64)⟩,⟨⟨Z400,Z4092,Z400,Z400⟩,Z1213,Z2259,Z3320⟩,⟨Z618,Z1519,(R u79 Z2426 79),Z3572⟩,⟨(R u79 Z810 79),(R u101 (R u65 Z1692 65) 101),Z2682,Z3858⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4024,(R u36 Z156 36),(R u36 Z156 36)⟩,(R u85 Z1066 85),(R u101 Z2000 101),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z462,Z4134,Z462,Z462⟩,Z1229,Z2329,Z3394⟩,⟨Z693,Z1545,Z2482,Z3639⟩,⟨(R u21 (R u1 Z842 1) 21),Z1785,(R u120 (R u114 Z2792 114) 120),Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3923,(R u65 Z23 65),(R u65 Z23 65)⟩,Z945,(R u37 (R Z1888 u5 5) 37),Z2852⟩,⟨⟨Z284,Z4050,Z284,Z284⟩,Z1129,(R u121 Z2106 121),(R Z3259 u123 123)⟩,⟨Z542,(R (R (R Z1365 u25 25) u28 28) u59 59),Z2371,Z3458⟩,⟨(R u79 Z764 79),Z1588,Z2600,Z3737⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3946,(R u65 Z65 65),(R u65 Z65 65)⟩,Z982,(R u37 Z1911 37),(R u120 Z2911 120)⟩,⟨⟨(R u79 Z334 79),Z4073,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u85 Z1169 85),Z2201,Z3303⟩,⟨Z567,(R u85 Z1493 85),Z2411,Z3522⟩,⟨Z792,(R (R Z1632 u28 28) u64 64),(R Z2646 u123 123),Z3791⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3997,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1022,(R u37 Z1969 37),(R (R (R Z3101 u92 92) u122 122) u123 123)⟩,⟨⟨Z404,Z4098,Z404,Z404⟩,(R u120 Z1217 120),Z2268,Z3325⟩,⟨(R u79 Z648 79),Z1530,Z2435,Z3579⟩,⟨Z814,Z1712,(R u120 Z2691 120),Z3863⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4029,(R u36 Z160 36),(R u36 Z160 36)⟩,Z1076,(R u36 Z2022 36),Z3199⟩,⟨⟨Z476,Z4139,Z476,Z476⟩,(R u121 Z1274 121),Z2343,Z3417⟩,⟨Z701,Z1550,Z2486,Z3654⟩,⟨Z897,Z1810,(R u114 Z2797 114),Z3901⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3927,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z957,(R u101 Z1892 101),(R u120 Z2890 120)⟩,⟨⟨Z289,Z4056,Z289,Z289⟩,(R u21 Z1140 21),(R (R u106 Z2164 106) u122 122),Z3291⟩,⟨Z546,(R (R Z1390 u92 92) u123 123),Z2375,Z3500⟩,⟨(R u79 Z770 79),(R u79 Z1595 79),(R (R Z2615 u49 49) u59 59),Z3749⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3952,(R Z87 u74 74),(R Z87 u74 74)⟩,(R Z986 u81 81),(R u101 Z1936 101),(R u121 Z2942 121)⟩,⟨⟨(R u79 Z346 79),Z4078,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1182,(R Z2219 u123 123),(R u120 Z3307 120)⟩,⟨(R (R Z591 u28 28) u44 44),Z1503,(R u79 Z2415 79),Z3545⟩,⟨Z796,(R Z1654 u92 92),(R u36 Z2657 36),Z3816⟩⟩,⟨⟨⟨Z139,Z4011,Z139,Z139⟩,Z1038,(R u101 Z1986 101),(R u121 Z3137 121)⟩,⟨⟨(R u1 Z417 1),Z4102,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u120 Z1221 120),(R (R Z2299 u41 41) u61 61),Z3333⟩,⟨(R u79 Z660 79),Z1537,(R (R Z2456 u44 44) u64 64),Z3615⟩,⟨Z818,(R u114 (R u106 Z1758 106) 114),(R u101 (R u85 Z2736 85) 101),Z3873⟩⟩,⟨⟨⟨Z173,Z4034,Z173,Z173⟩,(R u21 Z1080 21),(R u120 Z2045 120),(R Z3206 u122 122)⟩,⟨⟨Z515,Z4151,Z515,Z515⟩,Z1305,(R Z2351 u42 42),Z3428⟩,⟨(R Z719 u74 74),Z1558,(R u114 Z2571 114),Z3661⟩,⟨(R u114 Z922 114),(R Z1814 u100 100),Z2824,Z3905⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3934,(R u1 Z39 1),(R u1 Z39 1)⟩,Z968,(R u101 Z1898 101),(R u120 Z2900 120)⟩,⟨⟨(R Z294 u69 69),Z4062,(R Z294 u69 69),(R Z294 u69 69)⟩,(R u21 Z1144 21),(R (R u106 (R Z2169 u74 74) 106) u122 122),(R u120 Z3295 120)⟩,⟨(R u79 Z551 79),(R u21 Z1449 21),Z2385,Z3508⟩,⟨(R u79 Z774 79),(R u79 Z1599 79),(R (R Z2620 u49 49) u59 59),Z3759⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3959,(R u1 Z102 1),(R u1 Z102 1)⟩,Z999,(R u101 Z1940 101),(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨Z375,Z4086,Z375,Z375⟩,Z1196,(R u106 Z2250 106),Z3313⟩,⟨(R (R Z614 u74 74) u92 92),Z1513,Z2420,Z3563⟩,⟨(R u79 Z806 79),(R Z1658 u92 92),(R u114 Z2675 114),Z3824⟩⟩,⟨⟨⟨(R u36 Z150 36),Z4018,(R u36 Z150 36),(R u36 Z150 36)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1996 101),(R u121 Z3150 121)⟩,⟨⟨(R u65 Z449 65),Z4128,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1225,(R u101 Z2317 101),Z3341⟩,⟨Z688,Z1541,Z2467,Z3620⟩,⟨Z822,(R u36 Z1773 36),Z2753,Z3880⟩⟩,⟨⟨⟨Z181,Z4040,Z181,Z181⟩,(R u85 Z1105 85),Z2052,Z3211⟩,⟨⟨Z522,Z4157,Z522,Z522⟩,(R (R (R Z1337 u74 74) u92 92) u122 122),(R u106 Z2361 106),Z3436⟩,⟨(R Z723 u74 74),Z1571,(R u114 Z2583 114),Z3668⟩,⟨(R u114 Z927 114),(R u36 Z1828 36),(R u120 Z2838 120),Z3912⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
