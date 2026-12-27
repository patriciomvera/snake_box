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
private def s2543894 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 15906218149) (lf 16711885015) (lf 3309861)) (node (lf 11745239183) (lf 12819341499) (lf 17114587351) (lf 3424615)) (node (lf 972865490711134344) (lf 1441187619047702576) (lf 2072813) (lf 15771861020)) (node (lf 99517413531813) (lf 14832771277) (lf 1153060609606779068) (lf 15033172035))) (node (node (lf 13221601413) (lf 16040452239) (lf 1810525) (lf 3506485)) (node (lf 1269907) (lf 68723839311901) (lf 9445746397716005191840) (lf 3187075)) (node (lf 12684861581) (lf 1728707) (lf 16040911023) (lf 98967321215016)) (node (lf 88859811084653856798556166) (lf 14966989007) (lf 17249067261) (lf 136353804124246))) (node (node (lf 13356032135) (lf 11879686313) (lf 15101304989) (lf 3260741)) (node (lf 810733705035399300) (lf 139100905971869) (lf 1612345848116068390) (lf 117657408552976)) (node (lf 53328528777241) (lf 118211393151111) (lf 1153052362061512880) (lf 13087703092)) (node (lf 57727112241161) (lf 15101206733) (lf 17249018049) (lf 16912449643))) (node (node (lf 92918464454789) (lf 12148170917) (lf 69825364418639) (lf 3424599)) (node (lf 14429659287) (lf 106115691372719) (lf 16712016103) (lf 123155503644696)) (node (lf 15101075617) (lf 1695949) (lf 17181909224) (lf 15772074038)) (node (lf 1532077) (lf 120960776290500) (lf 3547567) (lf 1532077)))) (node (node (node (lf 1597575) (lf 3288719399) (lf 16711950553) (lf 3375401)) (node (lf 13892968591) (lf 12550824091) (lf 53332690051153) (lf 3178861)) (node (lf 12550643867) (lf 1441187618913386528) (lf 16980484269) (lf 11274616867)) (node (lf 12148088997) (lf 13758931085) (lf 69826438225983) (lf 1925187))) (node (node (lf 1105927) (lf 35737416605737) (lf 68725987057741) (lf 3473719)) (node (lf 1253523) (lf 139101174472891) (lf 1892579) (lf 3359103)) (node (lf 14966595727) (lf 1459208065340948484) (lf 140203773452495) (lf 13087604776)) (node (lf 127005338443943) (lf 16040714439) (lf 141304358969569) (lf 15033262176))) (node (node (lf 1677795335) (lf 106114751733905) (lf 16980353229) (lf 3424585)) (node (lf 30238247673863) (lf 9298010295745849426076) (lf 131407143297191) (lf 136349106503696)) (node (lf 35736342700049) (lf 1035941177349128326) (lf 2056371) (lf 12080472116)) (node (lf 10920940892388331913224) (lf 1008921229322190992) (lf 3187075) (lf 138555109113976))) (node (node (lf 756688309476966532) (lf 34638307581975) (lf 15101321435) (lf 3440987)) (node (lf 12282159251) (lf 140200686117039) (lf 136904835915945) (lf 136349643374616)) (node (lf 106113677861009) (lf 1695939) (lf 17114833147) (lf 12885450816)) (node (lf 128655344124076) (lf 188022327394326) (lf 3375385) (lf 128655344124076)))) (node (node (node (lf 872488965) (lf 7449600047) (lf 1117015867454570648) (lf 3162411)) (node (lf 7674566190327676371080) (lf 35738222026805) (lf 1585320401457348640) (lf 3482023)) (node (lf 51131384602653) (lf 9445602264933595480224) (lf 15906480301) (lf 1597475)) (node (lf 12148056197) (lf 1695823) (lf 1720444884026638398) (lf 16912449603))) (node (node (lf 4764917767) (lf 106114751783081) (lf 12839492372788972978204) (lf 3375425)) (node (lf 12147990681) (lf 106115557138605) (lf 127558517031076) (lf 3539327)) (node (lf 999887088542466190) (lf 1630279) (lf 17248936145) (lf 11275165736)) (node (lf 100617059360903) (lf 1712209) (lf 141304358772929) (lf 139653010145376))) (node (node (lf 2751537157) (lf 7084346957107568115856) (lf 9298167940976811278492) (lf 3162443)) (node (lf 47832446984199) (lf 35738356211759) (lf 1071984270166769830) (lf 10200834072)) (node (lf 10805813393) (lf 7047094281) (lf 137454121795762) (lf 139650057355316)) (node (lf 792726454291169416) (lf 14698602707) (lf 3252619) (lf 792726454291169416))) (node (node (lf 112709673787525) (lf 1396149973036613654) (lf 140202833862863) (lf 3211615)) (node (lf 14429642887) (lf 17114325179) (lf 16712016041) (lf 92369446043676)) (node (lf 8265006124671490523280) (lf 1053962173398220994) (lf 17114816699) (lf 126456722931776)) (node (lf 7315267629) (lf 122610110881943) (lf 3490073) (lf 7315267629)))) (node (node (node (lf 9463472261) (lf 12819226791) (lf 14832853147) (lf 3178801)) (node (lf 7674638256168252833928) (lf 35738221977629) (lf 123709890961617) (lf 3449251)) (node (lf 10478164998020239958028) (lf 565315) (lf 69826438094895) (lf 1925155)) (node (lf 56628540153895) (lf 6375989319) (lf 1153061709118423230) (lf 123159664394326))) (node (node (lf 13355786375) (lf 12953460911) (lf 14832853149) (lf 3522881)) (node (lf 12147990661) (lf 139101174472877) (lf 57731273252903) (lf 98965710602256)) (node (lf 999903581216882830) (lf 5839052807) (lf 1153052362330144976) (lf 139649252048936)) (node (lf 1035927981531660455) (lf 12396644407632502292496) (lf 17249050849) (lf 138553901154406))) (node (node (lf 2751668233) (lf 12282388627) (lf 53332690001999) (lf 3293515)) (node (lf 100615582834835) (lf 69823216672815) (lf 66527500754985) (lf 105563317338136)) (node (lf 12953329817) (lf 1477237857751449608) (lf 2039929) (lf 117659958689846)) (node (lf 1044931881915957384) (lf 14832836805) (lf 3350935) (lf 1044931881915957384))) (node (node (lf 112711552966797) (lf 104465887019158) (lf 14967070935) (lf 3490145)) (node (lf 153933775577110) (lf 17114325167) (lf 1958123) (lf 13087506460)) (node (lf 29140078370853) (lf 7315529805) (lf 1711436585126035516) (lf 138551351017536)) (node (lf 11879686285) (lf 972895731106496662) (lf 3375389) (lf 11879686285))))) (node (node (node (node (lf 1106053) (lf 12684992653) (lf 14564384921) (lf 3227943)) (node (lf 13892722831) (lf 16845873339) (lf 17114587343) (lf 3457383)) (node (lf 1269787) (lf 1441187619047702560) (lf 1941709) (lf 136349911810076)) (node (lf 95119098552453) (lf 15906513101) (lf 1139548160517701820) (lf 15033983072))) (node (node (lf 1351813) (lf 8781505959783715618958) (lf 68725987057755) (lf 3522869)) (node (lf 1466515) (lf 68723570810909) (lf 9445746397716005126304) (lf 3219847)) (node (lf 14832345229) (lf 1859779) (lf 17114718415) (lf 100066832859176)) (node (lf 88859811120685952352403462) (lf 16040730831) (lf 141304359002337) (lf 138552827412566))) (node (node (lf 7305658333200028598407) (lf 106114751766673) (lf 139103322218701) (lf 3342661)) (node (lf 1237015) (lf 139100905906333) (lf 13208364209916567142438) (lf 123154966773776)) (node (lf 35736342732817) (lf 127007486173319) (lf 1153051262549885104) (lf 117659824472116)) (node (lf 10920940892388331929636) (lf 123709085556881) (lf 141303956119745) (lf 16913358972))) (node (node (lf 92919001325701) (lf 12685058213) (lf 12913288357382577635406) (lf 3473751)) (node (lf 100615582834823) (lf 12953575607) (lf 15638257833) (lf 126454038577176)) (node (lf 106113677893777) (lf 1679555) (lf 17181909208) (lf 136351656640566)) (node (lf 1925293) (lf 1761367) (lf 3383707) (lf 1925293)))) (node (node (node (lf 1597587) (lf 4228259887) (lf 15101272217) (lf 3424553)) (node (lf 1187857) (lf 16845856923) (lf 53332689952801) (lf 3211631)) (node (lf 14698127515) (lf 869299194305052832) (lf 15906480301) (lf 12080021539)) (node (lf 11342749829) (lf 15906611405) (lf 210015244632158) (lf 1597547))) (node (node (lf 1543577607) (lf 35737416572945) (lf 53332555702301) (lf 3506487)) (node (lf 1286291) (lf 103916399665309) (lf 15906660549) (lf 3383707)) (node (lf 14966841505) (lf 1679557) (lf 140203773452463) (lf 117659019165736)) (node (lf 100616656707719) (lf 13893165199) (lf 141304358969537) (lf 15772418144))) (node (node (lf 13745036271621) (lf 12953460905) (lf 14832738461) (lf 3457353)) (node (lf 47830433718279) (lf 1564735) (lf 1071984270166999238) (lf 138548129792016)) (node (lf 53328528744465) (lf 7047094343) (lf 1859795) (lf 15772057652)) (node (lf 97318121824421) (lf 1761491) (lf 3195139) (lf 139654620758136))) (node (node (lf 1155085) (lf 170428463505446) (lf 123710025162959) (lf 3277149)) (node (lf 14429642899) (lf 17114341567) (lf 2040041) (lf 138548666662936)) (node (lf 123705863905425) (lf 1794255) (lf 16980599003) (lf 13087801408)) (node (lf 1417261) (lf 1540282755446259734) (lf 3408153) (lf 1417261)))) (node (node (node (lf 4630585349) (lf 11879702695) (lf 1794139) (lf 3244331)) (node (lf 7674638247921714299016) (lf 35738222026781) (lf 1585320401457250336) (lf 3252619)) (node (lf 10478020867438799962124) (lf 1153027620231053472) (lf 1957999) (lf 14362001443)) (node (lf 810742502202318980) (lf 5436465223) (lf 141304358985919) (lf 16913031292))) (node (node (lf 4765048839) (lf 97318524493969) (lf 15101305051) (lf 3408193)) (node (lf 1286297) (lf 106115557138589) (lf 129757540286628) (lf 83572547584016)) (node (lf 999903581619568790) (lf 5839118407) (lf 17248919761) (lf 15771959336)) (node (lf 127005875364007) (lf 6510223439) (lf 17249050873) (lf 15435915366))) (node (node (lf 22541666230281) (lf 12282405043) (lf 1826911) (lf 3195211)) (node (lf 10256632912558071889926) (lf 69823350956087) (lf 1071983720075411622) (lf 92369177608216)) (node (lf 12953329821) (lf 1477237857751449668) (lf 1024121) (lf 105565330604086)) (node (lf 1044931881915957412) (lf 14430134419) (lf 3260675) (lf 1044931881915957412))) (node (node (lf 95118293082253) (lf 105015642841255) (lf 15101321423) (lf 3318163)) (node (lf 14429905047) (lf 12819292335) (lf 893035) (lf 98966515908636)) (node (lf 303139) (lf 1679437) (lf 16846119099) (lf 12885778496)) (node (lf 4094009381) (lf 119311441649815) (lf 3522841) (lf 4094009381)))) (node (node (node (lf 1122437) (lf 11745419407) (lf 16846151899) (lf 3309873)) (node (lf 1204243) (lf 68723839311925) (lf 141302345474257) (lf 3473785)) (node (lf 10805813403) (lf 581699) (lf 13503516619794991923246) (lf 16643981347)) (node (lf 56627600613383) (lf 7449731143) (lf 1153061708313116862) (lf 126458199326806))) (node (node (lf 13355835527) (lf 11879702673) (lf 139103053766813) (lf 3547567)) (node (lf 1286277) (lf 139101174472861) (lf 61029808136231) (lf 100065222246416)) (node (lf 1318945) (lf 56630687883271) (lf 1153052362330144944) (lf 100067638165556)) (node (lf 1035923583082487942) (lf 15101206735) (lf 17249050817) (lf 139653412798566))) (node (node (lf 84122371432583) (lf 1482805) (lf 69825498701911) (lf 3342667)) (node (lf 118207768879251) (lf 106115691405495) (lf 7047274537) (lf 10201096216)) (node (lf 15100813465) (lf 1477237857751433224) (lf 25233924200) (lf 123157516910646)) (node (lf 1044931881915941000) (lf 1810649) (lf 3449251) (lf 1044931881915941000))) (node (node (lf 774704907479523460) (lf 100617260679318) (lf 17114587355) (lf 3514795)) (node (lf 153933305790472) (lf 9371810785588751548590) (lf 1925347) (lf 117658213859356)) (node (lf 24741763391493) (lf 5436448781) (lf 139104127525053) (lf 139650862661696)) (node (lf 15906250925) (lf 999917878962077846) (lf 3391773) (lf 15906250925))))) (node (node (node (node (lf 1597573) (lf 15906349229) (lf 136904298930391) (lf 3309863)) (node (lf 11745222791) (lf 12819325083) (lf 9371954918371161194702) (lf 3506535)) (node (lf 1270064576834265106) (lf 11806208975238779502624) (lf 1941677) (lf 138548935098396)) (node (lf 11611218085) (lf 14832738501) (lf 1153060608667254972) (lf 15435874371))) (node (node (lf 1613957) (lf 1450033) (lf 53332555816989) (lf 3359031)) (node (lf 10537345171) (lf 106115557187765) (lf 9445746397715736690848) (lf 3391869)) (node (lf 8117414157133615939724) (lf 1613893) (lf 17114718383) (lf 105564391079976)) (node (lf 100617059377319) (lf 14027448463) (lf 141304359002305) (lf 139652339056726))) (node (node (lf 1122313) (lf 12953460909) (lf 123709890863261) (lf 3227975)) (node (lf 30238247673875) (lf 7084401006900703232156) (lf 128108608413863) (lf 9664552976)) (node (lf 53328528777233) (lf 127008023044231) (lf 2056419) (lf 123157382692916)) (node (lf 10920940888539839889416) (lf 14027432081) (lf 17248821441) (lf 17046683755))) (node (node (lf 92919001391241) (lf 103366241173668) (lf 123710025195735) (lf 3490135)) (node (lf 118207768879239) (lf 140200686117047) (lf 16712016103) (lf 10201423896)) (node (lf 123705863938193) (lf 1794253) (lf 16712007896) (lf 138550679928886)) (node (lf 1532079) (lf 188022797295686) (lf 3211543) (lf 1532079)))) (node (node (node (lf 106662426886276) (lf 7449485359) (lf 16711884953) (lf 3457321)) (node (lf 114909770817679) (lf 9224227824150620029082) (lf 53332555735073) (lf 3285391)) (node (lf 981886983818403986) (lf 1153027620231151792) (lf 16980484301) (lf 12214255651)) (node (lf 12148121765) (lf 14832738445) (lf 210015244632126) (lf 16643981379))) (node (node (lf 2617319431) (lf 11215841098488869093392) (lf 68725987057693) (lf 3522871)) (node (lf 1482899) (lf 139100906021045) (lf 129757943185604) (lf 3441023)) (node (lf 14966841487) (lf 13758931077) (lf 9372022478413690945710) (lf 123156577386536)) (node (lf 127005875314855) (lf 16040845519) (lf 17249067233) (lf 136354475212896))) (node (node (lf 22541666164741) (lf 11879653521) (lf 16980353181) (lf 3490121)) (node (lf 47832447000599) (lf 35738356244535) (lf 1071984270166999206) (lf 139647641436176)) (node (lf 53330676293657) (lf 5436399625) (lf 1859763) (lf 136351522422836)) (node (lf 128104984289447) (lf 1794259) (lf 3219847) (lf 139654889193596))) (node (node (lf 86321394720901) (lf 170428463505430) (lf 140202833862871) (lf 3293533)) (node (lf 118209782145171) (lf 12819325111) (lf 1908905) (lf 139648178307096)) (node (lf 123708011454617) (lf 1925327) (lf 16980598971) (lf 117660629778496)) (node (lf 3288703013) (lf 1540282755446259734) (lf 3424537) (lf 3288703013)))) (node (node (node (lf 2483134469) (lf 12819243183) (lf 1558297154291458074) (lf 3309867)) (node (lf 7674638256168252850316) (lf 68723839311931) (lf 1585320401323032608) (lf 3375481)) (node (lf 10478164982626875817996) (lf 1153027620096835744) (lf 69826438291535) (lf 15033172003)) (node (lf 1368103) (lf 6376005711) (lf 1153061709118554334) (lf 17046683715))) (node (node (lf 10134560903) (lf 11879702697) (lf 139103322218715) (lf 3440961)) (node (lf 1253509) (lf 139101174472885) (lf 129757942939812) (lf 85771570872336)) (node (lf 999903581619568782) (lf 6912860231) (lf 17248886993) (lf 136350717116456)) (node (lf 127005875298439) (lf 6510223437) (lf 141304224751841) (lf 15772467302))) (node (node (lf 1677860873) (lf 12550840499) (lf 53332690034775) (lf 3244363)) (node (lf 10256777044238822162438) (lf 69823350956079) (lf 1908841) (lf 98966247473176)) (node (lf 15100813469) (lf 1477224662940811272) (lf 991285) (lf 12214362166)) (node (lf 8560081976655523119240) (lf 14698569875) (lf 3293443) (lf 8560081976655523119240))) (node (node (lf 112710479126669) (lf 105015642742935) (lf 17114603743) (lf 3375457)) (node (lf 118209782145159) (lf 140200551833775) (lf 909419) (lf 100066027552796)) (node (lf 319523) (lf 5436448837) (lf 9372081034554964132026) (lf 15772155968)) (node (lf 11879686309) (lf 999917878962176198) (lf 3293467) (lf 11879686309)))) (node (node (node (lf 1155205) (lf 16040452263) (lf 14967070875) (lf 3391797)) (node (lf 1812127763) (lf 35738221912093) (lf 9445746397716005191888) (lf 3506553)) (node (lf 121506840682651) (lf 1614019) (lf 17114718439) (lf 16912449571)) (node (lf 56628540203047) (lf 7449862223) (lf 1148555359906676926) (lf 14362173526))) (node (node (lf 11208417415) (lf 106114751766697) (lf 15101305037) (lf 3178821)) (node (lf 1482909) (lf 103915996946589) (lf 1612349146718330950) (lf 105562780467216)) (node (lf 18143888220177) (lf 98531217821735768159698950) (lf 1071986469257216176) (lf 105565196386356)) (node (lf 1035927981531652230) (lf 123709085573265) (lf 141304224555201) (lf 16643981419))) (node (node (lf 92918464454791) (lf 169328817643556) (lf 69825498701903) (lf 3178833)) (node (lf 10268893319) (lf 12953575611) (lf 8121032745) (lf 13087473688)) (node (lf 12953329809) (lf 745551) (lf 141303956185305) (lf 126456051843126)) (node (lf 10994736881380318609442) (lf 1777861) (lf 3482023) (lf 10994736881380318609442))) (node (node (lf 918828892453707908) (lf 104465886920854) (lf 140202699579599) (lf 3539297)) (node (lf 1261025489527685128) (lf 1581121) (lf 2056427) (lf 123155772080156)) (node (lf 29139809902597) (lf 6241755205) (lf 1153060609606910172) (lf 14362001475)) (node (lf 12684992677) (lf 999917328870719638) (lf 3440925) (lf 12684992677))))) (node (node (node (node (lf 1204359) (lf 1433647) (lf 136903762043033) (lf 3326247)) (node (lf 13892706439) (lf 16845889723) (lf 1843297) (lf 3539303)) (node (lf 10537361555) (lf 1441187619047604256) (lf 16980484301) (lf 139648446742556)) (node (lf 99517145063557) (lf 15906480325) (lf 2089087) (lf 15436636262))) (node (node (lf 13221798021) (lf 35737416622121) (lf 68725718605853) (lf 3424567)) (node (lf 12147957907) (lf 106115557187741) (lf 9445746396616225063072) (lf 3416479)) (node (lf 10805797015) (lf 5167947781) (lf 16040714415) (lf 11274838056)) (node (lf 96218610196615) (lf 14966972615) (lf 17249067257) (lf 126458870415456))) (node (node (lf 22541666164743) (lf 11879686289) (lf 139103322218653) (lf 3375433)) (node (lf 47830433718291) (lf 9298023808194401632412) (lf 127008828350631) (lf 15771762704)) (node (lf 53330676293661) (lf 963883583311200390) (lf 2056403) (lf 126455917625396)) (node (lf 10920940892388331929608) (lf 15101206673) (lf 3162371) (lf 17047576702))) (node (node (lf 684626317392527492) (lf 1499191) (lf 140202833862875) (lf 3539287)) (node (lf 118209782161559) (lf 12953575599) (lf 15638257833) (lf 15771828248)) (node (lf 123708011454621) (lf 1925325) (lf 140754200363224) (lf 139650191573046)) (node (lf 1925295) (lf 188022797295638) (lf 3277079) (lf 1925295)))) (node (node (node (lf 1089541) (lf 7449468967) (lf 136904298930329) (lf 3522857)) (node (lf 6493974569610265067656) (lf 1548349) (lf 1585320401457348688) (lf 3342703)) (node (lf 1286173) (lf 1153027620231151776) (lf 16980484269) (lf 12885426211)) (node (lf 11611185285) (lf 8707854109071898083468) (lf 210015244501054) (lf 16644595832))) (node (node (lf 2617434119) (lf 11215908654132681342992) (lf 68725718491165) (lf 3350935)) (node (lf 10537345157) (lf 139100906021021) (lf 129757943185572) (lf 3506559)) (node (lf 855771900466610318) (lf 1613957) (lf 17248936173) (lf 126455112319016)) (node (lf 127004935774343) (lf 8781650092566125265038) (lf 17249067201) (lf 138553498501216))) (node (node (lf 1677795333) (lf 12953460881) (lf 139103053652125) (lf 3539273)) (node (lf 47832446984211) (lf 69823350956091) (lf 1044962122311188646) (lf 85772107743256)) (node (lf 53330676293649) (lf 7047012361) (lf 1728691) (lf 138550545711156)) (node (lf 128104984289417) (lf 1728659) (lf 3227907) (lf 128104984289417))) (node (node (lf 95117487743109) (lf 170427993604118) (lf 15101321431) (lf 3342685)) (node (lf 12282159239) (lf 140200551866551) (lf 16712016041) (lf 10469269532)) (node (lf 123708011454609) (lf 1794243) (lf 17114816731) (lf 123158187999296)) (node (lf 4094042157) (lf 122610110881991) (lf 3473689) (lf 4094042157)))) (node (node (node (lf 4630814725) (lf 16040468655) (lf 14967087323) (lf 3326251)) (node (lf 7674638256168252850312) (lf 35738221977645) (lf 141302345490649) (lf 3424633)) (node (lf 10478164998020239958042) (lf 1597507) (lf 69826438291503) (lf 15435874339)) (node (lf 56628003282983) (lf 7449747535) (lf 1153061709118554302) (lf 17047249022))) (node (node (lf 11208302727) (lf 106114751783057) (lf 16980353243) (lf 3506497)) (node (lf 1482905) (lf 106115557073053) (lf 1892455) (lf 92368640737296)) (node (lf 999903581619536014) (lf 6912925767) (lf 17248886961) (lf 138549740404776)) (node (lf 819750800968704134) (lf 6510223377) (lf 141304224751809) (lf 136354877866086))) (node (node (lf 2751602697) (lf 12550856883) (lf 69825498701915) (lf 3260747)) (node (lf 10268893331) (lf 69823216705591) (lf 8121032807) (lf 100065759117336)) (node (lf 10805780625) (lf 1477237857080344584) (lf 1024053) (lf 13087719478)) (node (lf 1044928033423917192) (lf 14564352197) (lf 3326211) (lf 1044928033423917192))) (node (node (lf 112711552868493) (lf 104465887019174) (lf 140202699612375) (lf 3440993)) (node (lf 1253401) (lf 17114325175) (lf 1941739) (lf 105563585773596)) (node (lf 1351717) (lf 6241787981) (lf 2072701) (lf 136352327729216)) (node (lf 12685025453) (lf 999917878962176150) (lf 3326235) (lf 12685025453)))) (node (node (node (lf 11074117765) (lf 16040583343) (lf 9224371956933029675162) (lf 3424565)) (node (lf 1237139) (lf 68723839311917) (lf 8302034753247350751392) (lf 3539321)) (node (lf 10537361549) (lf 1630403) (lf 16040911055) (lf 17046683683)) (node (lf 88858040197222780681601030) (lf 14027448519) (lf 141304359002361) (lf 15772336214))) (node (node (lf 13355901063) (lf 97318390276241) (lf 16980386013) (lf 3227973)) (node (lf 1482885) (lf 139100905971885) (lf 1612349146718330918) (lf 9664225296)) (node (lf 35736342732825) (lf 127008023109831) (lf 1153052362329948336) (lf 12080144436)) (node (lf 1384489) (lf 14027448465) (lf 17249018081) (lf 16644923512))) (node (node (lf 92919001325703) (lf 103915996995749) (lf 69825364451415) (lf 3359063)) (node (lf 12282175639) (lf 140200686117051) (lf 1908967) (lf 117657945423896)) (node (lf 15100813457) (lf 12175328519692063703106) (lf 140754200363224) (lf 12214689846)) (node (lf 1433773) (lf 1810629) (lf 3514795) (lf 1433773))) (node (node (lf 9731956871) (lf 855784546461073558) (lf 14967038159) (lf 3359079)) (node (lf 153933775577096) (lf 35738356162593) (lf 1639370194860736556) (lf 126454307012636)) (node (lf 10773132750418740527108) (lf 14027432133) (lf 1153060609606910140) (lf 14362894422)) (node (lf 11611185293) (lf 15101272279) (lf 3522845) (lf 11611185293))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1c0a3e7c33707c9 0xa3c14c8583089a 0x17b434c86768fa3 0x9e23eac4910fa7) (w 0xba40f447d784a6 0x197c1f542df85be 0xba607e85e90bc6 0x197a3ecc47d07e9)) (q (w 0x1f7632387db8d56 0x198c2ee86830981 0x1f7e35586248bbb 0x1f8e13687e18bd2) (w 0x1332352c6a70d49 0x33407c47e58a9a 0x1fa62a385948fcf 0x15ac3f5c5010af9))) (q (q (w 0x1fbe3ed85e88fdb 0x1ab42c747f187ce 0x15f23f9c6610bb6 0x1aac35447f58ad2) (w 0x1fe63f983e68fef 0x1fee12c82570219 0x1de23fec5010e9d 0x7a23ffc7af02c2)) (q (w 0x17ea16ec2dd05ce 0x16942c045fb8d4e 0x5843bb48018ad2 0x167c3bc48038f5a) (w 0x16dc3bd48058b56 0x1fd2402c8050f9a 0x1de43bd88078a02 0x1ce440387369013)))) (q (q (q (w 0x202e3518652900f 0x2002406c5690b01 0x1aac33a480f856a 0x124c409c6a91023) (w 0x187e34c861e902b 0x120440bc2eb0b31 0x1f2c2d287769033 0x9e2402c8050f92)) (q (w 0x1404256481b85ee 0x2046408865e903b 0x6b4267481f87ca 0x208e33d86789043) (w 0x177c35748258c6e 0x20a62b4857e904f 0x163a415c2531035 0x1aac318482d85a6))) (q (q (w 0x34e2f280d2905f 0x9ac2f2c7df0c61 0x20ce05b86f29063 0x1c8241ac23d03d1) (w 0x14042c24837816e 0x20ee05b87509073 0xd7c30a86730cb1 0x2b4006483d83ba)) (q (w 0x2106125830c907f 0x210e0ac82eb0625 0x185e0ee85d90c2d 0x211617181ab04f9) (w 0x20ca423c56d03d1 0x209418348338166 0x7d40f448498926 0x2136353861c9097))))) (q (q (q (q (w 0x16123c7c78f0019 0x113e227884f8a0e 0x7a2428c1a504f9 0x20bc35442ef85de) (w 0x214e2cf85608d53 0x18d434bc6990d2d 0x19fe355867e90ab 0x9ea355c5010a71)) (q (w 0x110c24e454f8a9e 0x2166280853a90af 0x75230ac61503b9 0x9042a1485b8312) (w 0x197c1f3485d8a12 0x218633a885f8bc6 0x20fa2f2c5e50605 0xe0c256483f817e))) (q (q (w 0x155c375486386fe 0x219e19583e090cb 0x9aa434c2d304d5 0x18d22f2c2d30bca) (w 0x1212435c60b0d32 0x4bc1d3841d883a 0x15cc2a84485826e 0x21be0a385e490db)) (q (w 0xf92438c44910cd 0x9ac31585df0cca 0x1982439c2d308b6 0x13142b248758d32) (w 0x178c32f83e490ef 0x192634c864890f3 0x21f61ac887b8cee 0x15a42ca487f8926)))) (q (q (q (w 0x1ab434c86269103 0x220e2c7826b0c4f 0x7a2442c0570d65 0x1a643054887857e) (w 0x221e15688868c17 0x1244081813b0269 0x194c1af8423082a 0xb5428d868b0b9a)) (q (w 0x1ab42c7858b0596 0x1b6c37286690cee 0x19841f2441588b6 0xed420a85cd8bb6) (w 0x1054214848e8bb7 0xcc42e6845b0cee 0xcc42ed86eb08b6 0xd1c1d383ab0722))) (q (q (w 0x1b7c22d8041063e 0x17042d986d90dd6 0x21dc2008561096e 0x169c3764415898a) (w 0x10562628561082a 0x76a2e6c45b07c9 0x10ec20f45db80c2 0x634132443b8216)) (q (w 0xabc16181e88cc3 0x19a60c484ae855f 0xbea43bc8130b1d 0x222609b8131050a) (w 0x123a2ebc5d90bad 0x12c22ecc6af1046 0x19ec332418f831e 0x223612b81e89117)))))) (q (q (q (q (q (w 0x1582447c3250961 0x20941814891898a 0x124244ac4911127 0xb2c135481f903e) (w 0x22660a68490912f 0x226e2a081fb0a71 0x157a44ec8110921 0x18ac137489f8802)) (q (w 0xfac2efc6650bbe 0x228e2b881e89143 0x228622d80cd1141 0x1792326c67b0c99) (w 0x17842f948a58542 0xc4c15b82dc8be7 0x1252453c153062a 0x173c00048a98762))) (q (q (w 0xf2429c45d18ba2 0x1f563ea80fe9157 0x21b2456c1090265 0x185c34748af87a2) (w 0x22ce06180f89163 0x19442e4868909fd 0xec429e48b586be 0x6cc4468278916f)) (q (w 0x22ee12982649173 0x18b2307c5e10c1d 0x22f6135862d8bc2 0x188a45fc1a903d1) (w 0x63445d45e18bc2 0x230643d84948c47 0x772447c177111d 0x1641ab46138c26)))) (q (q (q (w 0x231632a835e9187 0x7a2463c2a503d1 0x1b3215ec2bd0556 0x16cc3e648c9876e) (w 0x42c20f48cb8b4e 0x233e2b7847b119b 0x187630e86a70bd5 0x1582353c5b31121)) (q (w 0x189443448d18b66 0x1a4432546258bc6 0xc1a469c5ef0c97 0x15435b48d58c6a) (w 0x1f4c24a48d780b2 0x12ba46dc0ff11b3 0x50437b48dd8a1e 0x1f8407e48df829a))) (q (q (w 0x171c00047e184e2 0x177c1f445c78b92 0x1836348860c8b93 0x209c2c548e18bde) (w 0x50424846658cca 0x228e27e88a2904f 0x9ba471c0530d81 0x1a642f648e5819a)) (q (w 0x1732473c6350bdb 0x165a44ec45b113a 0xb3c45848e98ad2 0x162c2c782110a36) (w 0x23ae02780fe9163 0x20be184882f0cbd 0x19d42f1865f0b99 0xcc42e645e38926))))) (q (q (q (q (w 0x23b61e583f68cbf 0x12c2477c6750921 0x16407e48f1865e 0x23d6200856491e7) (w 0x23de18488e701f9 0x10441fc31f107d 0x50421688ee91f3 0x23f62ab876491f7)) (q (w 0x1d9247fc4c511e9 0xd1a450c7a31142 0x155c4504901863e 0x10540ca833111fe) (w 0x1cc04a48a18d4e 0x240e0e584ae91ff 0x2284482c5571195 0x241e2ab87789143))) (q (q (w 0x20461f588110925 0x252469c8d301f9 0xb8c09b4909848e 0x24362e087789217) (w 0x1fea487c6a70aae 0x9e424281390236 0x63c0064911890e 0x7a42a883cf07ae)) (q (w 0x244413982ed0aea 0x1f0c020831f0aca 0x232c22d82e90186 0xeac1d380590b4e) (w 0x131c262833106d6 0x1054487814d0366 0x1e8c45081ad0e6e 0x10418f83470d4e)))) (q (q (q (w 0x63e2ab84c511ea 0x47609c811d026d 0x9ce395845b0e71 0x321ebc4231139) (w 0x173c000800f0156 0x1bcc1af86550d26 0xf5c44e842d0852 0x116c17480c70196)) (q (w 0x1c8402c85a70ea2 0x1d3c385873f0e92 0xcc40a6818f0e86 0x1a9c20a8041063e) (w 0x3e19f839111f2 0x3c48785c10e79 0x169c3a8400f91f2 0x170439e8873031f))) (q (q (w 0x6b445087430e76 0x23e41988195001e 0x3e2628561067e 0x3c18f88f5068d) (w 0x1592007c041098a 0x3c2628347881a 0xf5e4128494801f 0x40220ac065012d)) (q (w 0x28409844c582ae 0xa2c1448550898f 0xd7c40586708513 0x18dc184446388c6) (w 0x173e24a86790cf6 0x231a32ac22b0611 0x93420a46718562 0x19e6206855e882b))))))) (q (q (q (q (q (q (w 0x16d4353c5570f99 0x22861cf849e9017 0x224400785bf0f61 0x71a448c8910b4e) (w 0x188c0f448c780b2 0x8dc33848f98ce2 0x158a487c313061e 0x7d41324911880a)) (q (w 0x244e0fd857f0a92 0x1ab248ac081012d 0x10242b149178d32 0x246e2df85609233) (w 0x12a4267491d89ca 0x11ac1fa491f89c2 0x248e01188ba9243 0x24961e8846507e9))) (q (q (w 0x249e07683d307f1 0x19c2494c0ed0f1d 0x1582495c2b50f86 0xadc0f4492d89c2) (w 0x11d42cc42a7854e 0xb6c17088f8856f 0x10413d48f984ee 0x1f741ab492f807e)) (q (w 0x245e48b86809263 0xc3c18a824505b9 0x1a0e34886829267 0x1292348c3bb0949) (w 0x11ac252493588de 0x13842b249378776 0x24ee27285669273 0xc3c18a824305b9)))) (q (q (q (w 0x88e0408222927b 0xb6c170824503d1 0x9da49fc30f062a 0x1f6c34a49418366) (w 0x7a24a2c3e71287 0x424146494785b6 0x252e1ff88ec9293 0x212a4a6c5010afd)) (q (w 0x15142cb484b842a 0x25462a68264929f 0x133a2ebc5d70001 0x19c24a9c4a909be) (w 0xdc13d49558472 0xc4c170867092af 0x13ac2b34959862a 0x2576040813692b7))) (q (q (w 0xb1a177c2f505dd 0x86413d42c783ca 0x164217ac2530fae 0x11b41fb46a98d52) (w 0x18e631d863892bf 0xbcc13e821b026d 0x258e17787d692c3 0x165a4b2c2e50fad)) (q (w 0xb7418949679146 0x13ac2b0496982c2 0x25b601e827692d7 0x7a2340c6990d01) (w 0xb2234cc2b90552 0x132a164c1df03ca 0x1494451496f8952 0x1bfa4b8c59b0b32))))) (q (q (q (q (w 0x24fa4b9c7b90542 0xc524aac95912aa 0x12ca4acc2b1048a 0x25de2be89758a8a) (w 0x228c0f482f10b31 0x15d627e857492f3 0xd22296c4f90a59 0x13cc27f4349863e)) (q (w 0x67e0ba819e89ff 0x6820d1c1750345 0xc6419441a182ea 0xcf618d833c8653) (w 0x5fa28dc4f50a35 0x3bc422417f82e6 0x244e15f8912908b 0x249ec15d1279))) (q (q (w 0x172c00045d58baa 0x62e980008b97 0xd7a0eec61103b9 0x194c1af45d38ca2) (w 0x194632b835e8c23 0xd7a329c65906bd 0x19ec2f8435f8cb6 0x17fe31d85fe8be3)) (q (w 0x174a0eec6a103b9 0x1a8c2e545d38d42 0x184635186108b97 0x18fa301c6930c05) (w 0x1a4c322463b8d26 0x190634686408c7f 0x1942000c68d0001 0x19cc2fa46458d1a)))) (q (q (q (w 0x1946339866c8beb 0x194a2eac6730ba9 0x18bc2fb46538ce6 0x181e31786068bef) (w 0x321b4c3690019 0xc7400643218642 0x18be388800c863b 0x3232bc78b0019)) (q (w 0xc7c0064317862e 0xc8e191800c863f 0x321b1c3630019 0x1ca4006436f86de) (w 0x196e3b5800c8cb3 0x32336c7930019 0x1dfc00646738f2e 0x1a363ab800c8cf7))) (q (q (w 0x32349c7870019 0x1e0c00646a18dba 0x1b763a0800c8d47 0xdc2006c6f90019) (w 0x141b8400b8016 0x260048370800b 0x196a1b8c8b904f9 0x1e3a06cc0e301b2)) (q (w 0x1efc00280090016 0x1be6316826c81c7 0x90416247118d62 0x16142be85430ada) (w 0x14e2394c4ed0a02 0x9e23a0c5030782 0x2154181475785de 0x1dfe19b87468ed7)))))) (q (q (q (q (q (w 0x1e0e273851d0a75 0x1e1e14d82a10de5 0x1e2e2a781ab0641 0x16123c9c3bb0939) (w 0x90c4a34797889a 0x22e618a830f046e 0x9924a3c2e10625 0x23041ad497b8046)) (q (w 0x16040fd88469183 0x10042b141fb8b0a 0x25f62b48598908f 0x90e121823703d1) (w 0x163a4bfc0c50ba1 0x5cc0e1498188ae 0xf4421d498382ea 0x179a21dc56b08f2))) (q (q (w 0x1242000c0d50002 0x31413640d59026 0x261617182788bcf 0x1a6a4c3c25301e6) (w 0x115c24849898c1a 0x2636240897c9317 0x263e17182eb0ecd 0x16024c8c47701c5)) (q (w 0x1fc09b49938ada 0x1204175897c932b 0x10944c549978b4a 0x26661c4807c9317) (w 0xc5a4cdc1990981 0x38a4cec0ad017e 0x196a4cfc47f08f2 0x268600280090016)))) (q (q (q (w 0x1f1c00280090ce5 0x26962d2897c9347 0x23a4d3c2eb0621 0x25fa4d4c07f00e6) (w 0x1fdc2c7497f8192 0x3ac078878e9357 0x24a607a8928935b 0x26be105820d0b19)) (q (w 0x26c6105820d0b21 0x269a4d9c5a51051 0x174c32e49a78b5e 0x88e17982228cbb) (w 0x25f24dac5a11101 0x5cc0e249b785ee 0x5744d349b982ea 0xe641ce84bc934f))) (q (q (w 0x26f62f9869e9377 0x15024dfc4810f99 0x1640e249c18a3a 0x27161d988c49387) (w 0xc324e3c2b51175 0x16ec3a949c985ca 0x16ec3b449cb8eca 0x13d42c549cd8f22)) (q (w 0x2746167858e939f 0x274e2d085bb0ef5 0x274c3bc85af0f99 0x26f64de855a93a7) (w 0x1641ac49d581fa 0x124c1cb858a93af 0x9c18e49d988ba 0x27761db835a93b7))))) (q (q (q (q (w 0x156a4efc0bf0cd9 0x1a7234dc60d0d36 0x21542ad49e18c9a 0x9fa4f1c30910ab) (w 0x1dd44d049e581e6 0x1f344df88169343 0x279e2848828902f 0xcfc1d749e9857e)) (q (w 0x11fc04183bf0a3e 0x1ad422686ca875f 0x20362d0880c93d7 0x18524f6c68f0a35) (w 0x13324f7c2270452 0x19ea4f8c5210366 0x1e7c00580050012 0x27d6170830c93e7))) (q (q (w 0x21ee249887b06b5 0x27de183886b038d 0x1c0a4fcc5450b39 0x18e418149fb8542) (w 0x27fe1e583fc93fb 0x3fa43ec87d0929 0x280e33e8a018be6 0x274441e4a058926)) (q (w 0x17b431a8302940f 0x282e47380fe9413 0x160a354c6a9060d 0x1f7c1364a0d8ada) (w 0x16bc16f8970941f 0x17bc325835a9423 0x8e416f89669427 0x16024b3c5af048a)))) (q (q (q (w 0x71250ac56b086e 0x5741884a178332 0x147c0714a19849e 0x28762b6857e9437) (w 0x25e206ac0d50b1d 0x27a44be8881043e 0x288647081c4943f 0x7a444385090afd)) (q (w 0x289619283569447 0x25c2513c00913b5 0x115c3294a2985f2 0x115c4624a2b88ba) (w 0x2c4d14a2d88ba 0x169c44f49a38f8e 0x20964128490913f 0x1242517c0f31035))) (q (q (w 0x8e40f44a31885a 0x27a416f4a33848a 0x30c19883fc93d3 0x1f4e3e98492946b) (w 0x3251bc34507f1 0x18c251cc0bd017e 0x2b451c4a3b941e 0x283e1698a0e9473)) (q (w 0x133c265821d036d 0x23562f688d4947b 0xb4c5078631060d 0x28fe1e98320941f) (w 0x162a520c5f30d0d 0x28ba409c4911026 0x11243fa4a2f84a6 0x20404a47f58a0e)))))))) (q (q (q (q (q (q (q (w 0xbe42cb4a438476 0xbcc4a04a458a4a 0x291e03f808e9283 0x2772524c5a70abd) (w 0xe6424949dd80aa 0xfd21ccc3b306a6 0x26ec2494a4b8662 0xb440ce826a9377)) (q (w 0xe5c1c984bc949b 0xd4a4ddc9bb072f 0x252527c31b0632 0x9da528c0970032) (w 0x11dc1fa4a53834a 0x132c44884cc94ab 0x1418f48918b0e 0xf8421e8433013e))) (q (q (w 0xa1c2ba4a57807e 0x208c34e45938b26 0x13fe34484fe94b3 0x1a260a583b70925) (w 0x25404b801900f9 0x296e061827c8033 0x158a52ec5b50ac5 0x48c03e4a5f8b52)) (q (w 0x25c0fc801d071a 0x16e42be41238122 0x251a531c50114c3 0x24fc15486991466) (w 0x259e28e896694cb 0x1242533c0390691 0x39c1fb486190c2 0x29ae2d288e894d3)))) (q (q (q (w 0x1592532c5bb14c9 0x1f6c3e74a6d89d6 0x55c06e810094df 0x135c397405b80b6) (w 0x29ce2aa872094e3 0x29d6282818d095d 0x29de265800f0999 0x12ba53cc3371139)) (q (w 0x169c4b54a7b8952 0x138425484ac94fb 0x3a4077865894ff 0x2a0e1e583f89503) (w 0x2a1605f80ad0cb1 0x25b6129896d0fad 0x25aa48bc917097d 0xf40dd4a878b66))) (q (q (w 0xaec22688009513 0x13842548a769517 0x2a3e2db8846951b 0xf9c06380cb0bad) (w 0x85c1534a9186be 0x54c175830f0b36 0xac43304217914e 0x2a4e3ed83e88cc3)) (q (w 0xf9a54ac43f0b09 0x3d45414a9788a6 0x108c22a88609533 0x2a760ba826a9537) (w 0x1afa54fc0cd07d1 0xf1c1aa8aa180aa 0x2a8e18c831b0762 0x1a52550caa101f9))))) (q (q (q (q (w 0x12a42a84aa58fbe 0x2aa61698794954f 0x76a012c02507c1 0x53407c4aab89e2) (w 0x1da2557c0cd155b 0xb4c3f94ab19552 0x266c3934ab388b6 0x135427284f10f0a)) (q (w 0x198c2b086830636 0x2ade2068562956b 0x2ae62c885131519 0x199a55dc31b153d) (w 0x14942cd46f98df2 0x2afe2a98790957b 0xc0a560c5550e7d 0x15f414785a11552))) (q (q (w 0x250c2ad4aa98b06 0x128a561ca9f1287 0x2b1e2dc8ac5878e 0x1cfa564c51d0b29) (w 0x2282565c555016e 0x27841ab48a188d6 0x2b3e238859a959b 0x1418b4ad18a46)) (q (w 0x2b4e1dd83178016 0x2b562a9843f0f21 0xc6418d84dd06ad 0x2b66100819295af) (w 0x140456dc2bb0b09 0x2b7e18d899a95bb 0x156a569c3c115a5 0x16426e8ad713c2)))) (q (q (q (w 0x2b86280882893c3 0x166a571c9e10e4d 0x160a572c5230906 0x1f6c54f4ae7889a) (w 0xae42bf4ae98d2a 0x2ab2575c50f0ad2 0x15a45224aed8fc6 0x33437c8aba948b)) (q (w 0x2bbe1de84a48df3 0xc3a3f7c7ef01f1 0xe9c1fc4af182b2 0x10041fb4af387ee) (w 0x2bde3f783e895eb 0xfb2221c443109d 0x167c4be43ed8fde 0x16ae2d585608fdf))) (q (q (w 0xc0a427c4db15bd 0x2be614d8a3b9476 0x1662569c78915a5 0xd5a145c28b050a) (w 0x13843c24afb8c96 0xfd401f83f695fb 0x19fc56f8afc95ff 0x297256fc3570c8e)) (q (w 0x100457f4a5d880a 0x13ac47a4afd8796 0x2c0e07883fc9603 0x12ba582c5bf0abd) (w 0xf41fc4b078a02 0x2c2e28984d09613 0x1abc2e0882d0ed1 0xc6c22d85cd1116)))))) (q (q (q (q (q (w 0x2c342d38794961b 0x2c3e2778560961b 0x16fc2b14b118b7e 0x2c5602a80fc9627) (w 0x2a8609d815f1541 0x20b258bc19910e5 0xd041fe4b1988b6 0x2c76565878c9637)) (q (w 0x1be258fc6950ab5 0x1be62de85a31562 0x2ac623783ff15fd 0x254a590c54715fd) (w 0x135c3c28345035e 0x1e5423a84a29647 0x1e4416986f91542 0x3342a98ad504da))) (q (q (w 0x2a7c33385f30c5a 0x198c3258aa30636 0xc6c1ff877d153e 0x1404210857c8df3) (w 0x1be637c87549543 0x20e2551c24b0a85 0x1e4439f85bd056a 0x1da42a9855515aa)) (q (w 0x102c36d46f98df2 0x140455f46f98df2 0x27843938189095e 0x2afa592c15b0db6) (w 0x2b4a593c4a70b72 0x14042be856b0012 0xeec2a987910b72 0x2c943c48b270782)))) (q (q (q (w 0x298455f4ad38df2 0x15142a583e10956 0x2c9a255c6f915a6 0xec436d86bf02d6) (w 0x2b5c527805900ae 0x1c9c42786850c9a 0x135426f84ed0f0a 0x5ae37c87550956)) (q (w 0x5aa255c56d1465 0x2418b416b95aa 0x1a162808a1c862f 0x12c218bc789062d) (w 0xb4c18046bf8952 0xe841d1859a8df3 0x5ae0b58ac0909f 0xe0c1f085470af9))) (q (q (w 0x6542f2437f86fe 0xb4c1364383899a 0x5ac2b1878c943b 0x293e0b5878d0b7e) (w 0x159255fc3d115fd 0x10245274ad389d2 0x1df20b5c16b0f1a 0x19fc2604a4f91ea)) (q (w 0x2b5e169858c95ab 0x158240ac8150b21 0x1e04203877d161a 0x13ac3aa8a6d02d6) (w 0x2c3455a8aba964b 0x1b6c3aa816b0f02 0x1d404c4ab5964a 0xb0441c4b0d878a))))) (q (q (q (q (w 0x293e55a8a4e964f 0x16452784d515bd 0x1b6c3aa83190636 0x13c45274ab5964a) (w 0x2b8a527cab50e4e 0xe8c29d4ab589da 0xc5c55a8adf8a86 0x1a142b584491466)) (q (w 0x1e24280894d1072 0x2b0218bca4f0f1a 0x1e444e68317056a 0x154c3b48a4f0f1a) (w 0x291218bca4f0f1a 0x168450f4a458b42 0x293c4f0878c943f 0x15141ef8aa8964b))) (q (q (w 0x1c9c0c484af096a 0x1e442808ab5164a 0x1d5434f86390aa6 0xc5c0a68a4f0f1a) (w 0x2b8a554c16b0f02 0x1e34554855b1646 0x216a4cec99d149e 0x7044438727046a)) (q (w 0x3f42ad894d008a 0x16842b48195156a 0x17243c885f30d2a 0x154c33387db0f2a) (w 0x1df455d80cd1566 0x1d543c4831b133a 0xc5c0a68a4f0f1a 0x1e34560816b0f02)))) (q (q (q (w 0x293c58e416b949e 0x14ea0b5c16b0db6 0x51c18141c18a4e 0x1d561a483f4862f) (w 0x13323c4c84f0a7d 0xf441fb485b836e 0x12c456c84ac933b 0x75a554c54b149f)) (q (w 0x16e441c4ab5835a 0x14042d0857c9577 0x167c2b14ac18ad2 0x2b8e21f83e095b3) (w 0xd1a58ec1ad04f5 0x2b2c3c68b2389d6 0x2c9627288d09597 0x1652594c40714d9))) (q (q (w 0x94c13d4b2b88da 0x2b2c4f086da965b 0x2cbe1ee84b093c3 0xfec1fb8345147d) (w 0x62412a8264947f 0x20d611888349663 0x157a599c51d09a1 0x9c0c9455f8812)) (q (w 0x2cde25681fd166b 0x20e42be8545095e 0x1bda59cc5b30a02 0x83c0cf4b3b8582) (w 0x20820cfc4bd0982 0xabc5064b3d8952 0x2c3504a0d83d2 0x2cfe37380050012))))))) (q (q (q (q (q (q (w 0x432263c09f098d 0xbbc4744b41850a 0x2d16066826c9687 0xa040f44b478fbe) (w 0x8162c0857d040a 0x4c252ac3d114a9 0x8fc0ea4b499682 0x12ca5a5c0610306)) (q (w 0x138c59e45118a22 0x2d3622d83e6967b 0x1c725a7c5570e15 0xbb40f44b518aae) (w 0x2e43174b53831a 0x4fc37780b981de 0x3bc3174b55813e 0x2e604f80b896af))) (q (q (w 0x2d540618a0901f1 0x1c7405c86ef0542 0x2e64b682cb150e 0x2e4504c0bf0c5d) (w 0x138438b40b9813e 0x238647089b896ab 0x23e401e809f1411 0x2e438782530e32)) (q (w 0x23e61708a528173 0x2b4317801b1555 0x7dc129827b0356 0x1f5c14081e903fa) (w 0x2aae38c80b905ea 0x136c19b8ad50c61 0x5d447a87130606 0x16447080fe96b3)))) (q (q (q (w 0x6d438b8b5909aa 0x1c2405680bf0c5e 0x1c3c377813f1556 0x1c641478671057a) (w 0xb2c129827b05ea 0x2d4a317c0b90fae 0x94c31782650e32 0x2e605c87d705ea)) (q (w 0x18be0ba83370981 0x238633f86ef96aa 0x2e605c8b230da1 0x270a555c5530e35) (w 0x1c220b9c17302ea 0x183c26a817309da 0x2dc36849c38d3e 0x2d4c4e1855a96a7))) (q (q (w 0x270e26a80b90e36 0x9ec0d580ad1411 0x6c0eb4b5384a6 0x270c13a8b57030e) (w 0xf45044187813e 0x2d4c04f818704ee 0x26f407c403d84a6 0x9d62dc86aa830f)) (q (w 0x1c22355c69b02e5 0x1c6c01e89bd89ba 0x116c2c549c38172 0x2dc35586d09413) (w 0xf438480b90e36 0x140453d403d9386 0x135426b87170312 0x18a434184be8173))))) (q (q (q (q (w 0x270e3ef8b1e8d57 0x2e44de4b5390d2 0x1f7c34a89bd8ab6 0x177e2ef83e696ab) (w 0x25325abc18d11b9 0x14744744b59856a 0x19fc26c862e96b7 0x19fc3174b5d8d2a)) (q (w 0x2d7438480b90d2a 0xb2c38f898d0e26 0x1c6c4de896b0e36 0x2a9454e40b992d6) (w 0x1c6c05c898d937a 0x2e601e870d12d6 0x2d6c4c6c2cb1319 0x1c6c38f80b90e2e))) (q (q (w 0x2e601e870d12d6 0xc32552c17510d1 0xad438c8b590956 0x1c6c01e870d131a) (w 0x2d5455244ab92d6 0x1c3405c84ab0e1e 0x2e64b5871b007a 0x1a542d989bd0e35)) (q (w 0x2e40ba88690fbe 0x12ae38f803d0e1a 0x12aa38cc5bb0171 0x2e438c870f0b42) (w 0x101e20389388173 0x1632255c4530b35 0x1592313c2d30c4e 0x169c2b0471989de)))) (q (q (q (w 0x24462df8910931b 0x157a4dec5c10ac5 0x5b41894aa58b86 0xb2c02c82250da2) (w 0x183c54e89b91306 0x18bc38486870c5a 0x1c5c55284d509e2 0xf438685c3123a)) (q (w 0x1c7a0b6cb010e26 0x5d42078a5f10d2 0x5b4387803d0e1a 0x5b447286d082db) (w 0x1c4c01e870d02ea 0x1354377416d9602 0x5b431486831236 0x18220b6cb010e26))) (q (q (w 0x5d4472440f91c2 0x18a62e0856082eb 0x222c5a6898d0e3d 0x1b4406681750c56) (w 0x5b438a84eb1646 0xf43868b010e26 0x5b64c481c4807b 0x2e438e803d1555)) (q (w 0x2e61db8494807b 0x2cc20bac0c307f9 0x4f407f462f854a 0x1c3601e8b4e8ddf) (w 0x1334387c3a91201 0x1c5e28e88908e2b 0x157a38fc5a11299 0xf6453f48e18b6a)))))) (q (q (q (q (q (w 0x1c34468871c91cb 0x1c765598b4c8e1b 0x13bc3864983819a 0x1c2420781729313) (w 0x1b4438684d51312 0x8cc48a41739646 0x103e22688388467 0x10c2368c3a1094d)) (q (w 0x116c44c470986ee 0x226612b89488e1b 0x1c6a4a4c3b10925 0x1c2c0b9871b8aaa) (w 0x30c1f34173807a 0x24b24c4c45b04fa 0x139438b49b98b4e 0x1c2c2d98b508e2f))) (q (q (w 0x5cc3898847007a 0x141c1e0854282e7 0x113e15d844e8e27 0x1c6a423c513116d) (w 0xf601e870b02e6 0x2bd20b9cacb0db5 0x169457546db8796 0x1c6e2d08b5a8e17)) (q (w 0x269a227c5bb089d 0xe041bf48b7849e 0x269e21b87ec86ff 0x27a2404c9d31011) (w 0x13ac59c49e98b5e 0xe141c48124953b 0x249c3c583f8824b 0x111e2238b268713)))) (q (q (q (w 0x29c23c5c00b144d 0x164442492789ba 0x289e2d18880910b 0x150a538c5ad1589) (w 0x9ba552c509048e 0x13c44684aab8332 0xe1e1c38584958b 0xfa2565c3b106b1)) (q (w 0x3e2575c337018e 0x83425f4af58fe2 0x2ce619b84bc964f 0x16125a7c0cd01f5) (w 0xf9a5a8c509057e 0x6ac0eb4b55818e 0x7b40bf4b5980be 0x2d6e2a987be82ff))) (q (q (w 0x12825aec5530f45 0x167c44046d18da2 0xf0422284a296bf 0x2d861ff8ae2888b) (w 0x2d8e01a803907f5 0x26da5b2c45f0b15 0xddc2484b678b46 0xf44584b698926)) (q (w 0x171e01e85c69163 0x175a2e5c03d0b95 0xf42e845d7807a 0x175601e85d48ba3) (w 0x185a30ac03d0c29 0xf43094617807a 0x77601e81dc8c27 0x281a000c03d0001))))) (q (q (q (q (w 0xf441e4a07807a 0x27be01e89ee907b 0x2a424bfc03d12fd 0xec42a1403d807a) (w 0x100c3d04a91844a 0x103436f4b6b8dd2 0x2dae5b58b6d8802 0x2dbe02f81ab03b1)) (q (w 0x1c24322c6450cd5 0x6b427184cc8e13 0xedc3654b718952 0x27f64fe86b096e7) (w 0x2dd610081f50a79 0x2c00280090d45 0xb344f74b778f56 0x28c25bcc3030612))) (q (q (w 0xeb459f4a31828e 0x1694535897d082e 0xad44d9880f0716 0xe2c38582de8717) (w 0x13b429d438b8dce 0xf4c07683f69367 0xe161c2838696f7 0x23b21c3c8bf09a1)) (q (w 0xd241fd48bf81ce 0xccc1f24a3f947e 0x34e2e580d296fb 0xb160ef81e50589) (w 0x172e0d78345099d 0x9e4446c1a51119 0x22343ab4b7f84fa 0x1534146488d84fa)))) (q (q (q (w 0xe44804b818a8a 0x2e1626f84cc9707 0x132a5c3c5530f85 0x13e45c4c4cd0082) (w 0xd145814b8b89f6 0x2e3645e869e9607 0x1d2a5c7cb5b0f85 0x93c4554b918aaa)) (q (w 0x13dc1b6836709f2 0x22ae27587be86cf 0x13ac2b3840906cd 0xad42bf43678b82) (w 0x154c2aa87c30e96 0x1efc5c9c4f709fa 0x16ec5c34b9586ce 0xd9c3df8b95172f))) (q (q (w 0x2bf41e5875486cf 0x2e660dd8276972b 0x9e25cdc199038d 0x2e62544c2771512) (w 0x15425ccc96d04a6 0x94c27d84fd0796 0x1f0c5738700973b 0x2e8619884ca973f)) (q (w 0x2e8e2578b350959 0x2e9627d84f703c6 0x14e25d3c0cf07cd 0x2ea63d585bf078e) (w 0x13ec27b84f914ee 0xfc01d88889757 0x14e42dc8b869113 0x13dc27c8b87878e))))))))) (q (q (q (q (q (q (q (q (w 0x78c1288bab0f7e 0x1b9a5d6c36703ce 0x2ebe0e380590806 0x13742ad869f0c1e) (w 0x2ec41b689009763 0x2eac3df8733044a 0x6541b381e304a2 0x13ec26681e71716)) (q (w 0x13e42654bb189f2 0x3345074bb389f6 0x2acc1f54a0f829a 0x6542664ab388b6) (w 0x1eac27d84f910e6 0x2ecc1988775175a 0x21ce1b387610f8e 0x21cc3cf834510b5))) (q (q (w 0x2ecc27d81e709f2 0x1b9c07384c490b7 0x183c0e3804500b2 0x89426e855b0d3e) (w 0x9445d587bf0e66 0x2ec41b381e703c6 0x216c26681951766 0x18c2262c4f909f6)) (q (w 0x21ce183885b9356 0xdb45c584c51201 0x29418f44c59766 0xa843e140a5815e) (w 0xc1c18482cb0e36 0x1b9c0528701028e 0x18e430781c700b2 0x65426e855b0d3e)))) (q (q (q (w 0x2ecc26284cd1716 0x2eac3df8bad0f56 0x1dd411284fb09f2 0xd9c0f182510e66) (w 0x138c052c4df03ce 0x13ec27b8668815f 0x19a62aa874b098b 0x29dc3df8701814a)) (q (w 0x13ec3d584f9015e 0x2942718700815f 0x24e420289008e03 0x1efc2748b8b0996) (w 0x13ec1b684f90e02 0x2d82052c0af014a 0xf2c01240af8796 0x153c1fb4701887e))) (q (q (w 0x2d8612686c68a9f 0x2e7a549c3371525 0x13f414782990536 0x13f45954b8b89ee) (w 0x26343df4b2b89f2 0x10243df4b9f8cd2 0xa5c30b4bab8cd2 0x2e2c4174bad8522)) (q (w 0x94c061874b07d6 0x1dd4112827704fa 0x29bc318482f86ce 0x20bc16583071717) (w 0xcdc0a68a0f0ec2 0x10343cf86e708b6 0x8945d587ab0802 0x2943da83670eea))))) (q (q (q (q (w 0x2e7c3e386690f7e 0x2e7e33487bf0aca 0x27de0a6805913ed 0x21ca5d5c8f50f3d) (w 0xcdc3b0882f0596 0x8945d58a0f08b6 0x1b9c0a680a50f6a 0xd9c3ba8565081a)) (q (w 0x94427b84f91752 0x79c1b381e3173e 0x283e0cc8868905f 0x20f25d4c69f0c5a) (w 0x1eaa5d8c295053e 0x94427b84f9170e 0x1efc5cf81e703c6 0x2e925c3c367105e))) (q (q (w 0x2ece13f8ba584a6 0x5345dac05901fd 0x3845d2827a976f 0x1a7c2f98bb70dce) (w 0x1ccc26c8b870ab6 0x1dd441787bf173e 0x2ede05287b506ce 0x18b45db8a0f0ec1)) (q (w 0x1ccc26c855b0d3e 0x1efc5cf80a50f6a 0x283e1b38775105e 0x283c3cf845b0f9d) (w 0x2e1c2ad86950fb6 0x1ed441787bf09b2 0x20be5cf8733014a 0x2e9416580c304fd)))) (q (q (q (w 0x53402c830701fa 0x1a7c2f98639044a 0x1ed439984d90ab6 0xd9c3ba8b9f014a) (w 0xbdc06f8bb2941f 0x1f1c5cf8a0f0dce 0x16b429c4a0f905e 0x2e1e27b84f9078e)) (q (w 0x2e9627d84f7095d 0x2e9244bc8970ec1 0x66430781c302ee 0x283c2ad87610d3e) (w 0x1ed439984d9044a 0x1f1c5c387ab014a 0x78c5cf8251105e 0x19e2507c36703ce))) (q (q (w 0x5344244ba58b4e 0x114c1d88ba50dce 0x165c2ca85390596 0x1eac50787bf0b4e) (w 0x94441787c7170e 0x13e427e81e3173e 0x1dd411284f703ce 0x94627581e386ce)) (q (w 0xbdc3b08199112d 0x1a7c31680a50f6a 0x13f42cb482f8ab6 0x534183484989f2) (w 0x1efc4178848912f 0x20be0f184d504a2 0xc1c507c14f16c1 0x1a7c31c88490596)))))) (q (q (q (q (q (w 0xd9c3ba82250ab6 0x78c417873309aa 0x212427787be9093 0x14dc0f1882f0e66) (w 0x168c5c7482f83c6 0x16a641787ab0b52 0xf9215bc2f7056d 0x13f42ca84531286)) (q (w 0x2cac3cf833709f2 0x78c26a80a50f6a 0x22ac41787ab0b52 0x4ec18345a983c6) (w 0xd2434f88890c72 0x8941b681e70ab6 0x99c0f184d5014a 0x1efc2d487c705a6))) (q (q (w 0x27fc1b3877504a2 0xb4c112887286db 0xd9c3ba85a90f8e 0x114c23787ab141e) (w 0xdb61b683670eea 0x1f1c0f184d516a5 0x1dd412887bf0b52 0xdb4399819906ce)) (q (w 0x9c21b6c0a50f6a 0x2d82417c1991386 0x1a7c31c83070292 0x1b9c41787330ab6) (w 0x8941b680c301c2 0x2943da81e309aa 0x1efc2d487c705a6 0xdb61b3877504a2)))) (q (q (q (w 0x1d2a417c0590391 0xdb43b08555173a 0x20ba1b6c2510f7e 0x2d8445d873302ee) (w 0xc1c1808149051e 0x156c34f86390c1e 0x9f416580b70dce 0x1efc0f184d5044a)) (q (w 0x20be1b3877504a2 0x30c2ad8a930d29 0x135405287b5105e 0x1e7c12887bf03c6) (w 0xb2c52d436d86da 0x1efc1b68b90905f 0x13b40f1436d84a2 0x22265d4855a9093))) (q (q (w 0xdb43b088490e66 0x2943da81e309aa 0xd9c3ba82510f7e 0x2a620f1c5a90f8e) (w 0x6e60dd81b90082 0x240a128c0411611 0x2b5434a41cd839a 0x135c0f181950ab6)) (q (w 0x13dc0e64367866e 0x1ed20e6c1e309f6 0x6e21b3c0a506ce 0x1e7c0e68733175e) (w 0x156c34f860f06ce 0x1ed411281e709ae 0x6e60f18195014a 0x18220f3c0410691))))) (q (q (q (q (w 0x16422d81c714de 0x6541128bab09b6 0x169c3e385bf0f56 0x14dc1a386e70f6a) (w 0x6e43df80a503c6 0x1efa052c1cd0e66 0x13ac05281b90ac2 0x1642052c1b90f7e)) (q (w 0x116c06682d30e22 0x23442ab87c28373 0x175430241cd8e96 0x136c43d419f833e) (w 0x116c02c87b50762 0x1e7c53b814d0a7a 0x13e420488f50f56 0x1dd405284fb09ee))) (q (q (w 0x1f1c1a386e70c52 0x13142568733064a 0x15944c684fb09ee 0x12ec44141cd839a) (w 0xb4c0dc845b1566 0x5dc12e41b9819a 0x73627581cc83c7 0x282435688750f9d)) (q (w 0x2cc228436788b6 0x2094184436d87c2 0x13ee5058308898b 0x72229bc6811671) (w 0xd222d4c30910d6 0x8c0c9474b8076 0x1efc5c987748ec3 0x7345ad479f839a)))) (q (q (q (w 0x1efc5cb87748f6b 0xb2c4c04775839a 0x117428a858a8f8f 0x1dd63ba879e904b) (w 0x1e7e23783ff093d 0xee2424c5d513dd 0xf1c36343b98cba 0x19760a681490f56)) (q (w 0x1b1e2ad8a010d3d 0x534435c05909ba 0x1dd42dc87ab10f7 0x1f0c0e687bf0dce) (w 0x1efa441c7330f6a 0xf1c44281cd0d8e 0x197429d84d50e66 0x13e4441853f0eea))) (q (q (w 0x1cce37380a509ee 0x1a744118aa10929 0x197439987ab0ab6 0x14ec29f84d50762) (w 0x13dc27c84fd1106 0x1efc3738775014a 0x2963da87c3039a 0x7343df84ed0cd1)) (q (w 0xb3c2c640a5814a 0x13e61c983e489ef 0x175a27ec05906b5 0x1a5232ec0c70196) (w 0xfc48046699356 0x1cce4a2855a8dcf 0x209a334c6690ab5 0xb41374775885a))))))) (q (q (q (q (q (q (w 0xb2c181402d819a 0xb5416786148f57 0x1f0e33f8b1e8f6b 0x292413c7f71059) (w 0x29bc34a40a5816e 0xb2c25548838ab6 0x1dae3b5855a8957 0x7343df80a51721)) (q (w 0x73623a8b66814b 0x19742eb833b07d1 0xf941cd858a8677 0x1efe23a8a708737) (w 0x2692455c2b51675 0x16e422348d185d6 0xb042b48706888f 0x71a481c8390fd6))) (q (q (w 0x7220bfc1c502fe 0x12ec13841f383e6 0x16f418a49438b1a 0x2c437b4945856a) (w 0x1bac1c586ec934b 0x6d4267438b8daa 0xb6c17081e89387 0x5fa507c0a504f2)) (q (w 0x9720bfc5d50c02 0x10a0bcc179052e 0x14744b7460180fe 0xaec3a94a5b89be) (w 0x2945a14a718dea 0x2ace2bd84b29543 0x2c263a88ac10e9d 0x20e414781e312ed)))) (q (q (q (w 0x16ec3b741e38a02 0x14745c24b1f8b72 0x271c3a24b2b8952 0x2ce63d7875b0ede) (w 0x289a59dc5450959 0x137c2564a278a56 0x1d4459587469687 0x2d0e2548b4296a7)) (q (w 0xb7a5adc7470ffa 0x2940f442df814a 0xb7605282dc83d3 0x229a1b8c0a506e1) (w 0x29415748a7814a 0xaf605282bc855f 0xa9a338c0a50ce1 0x29449942a7814a))) (q (q (w 0x255605289549267 0xbba425c0a51095 0x29449f42ef814a 0x24f6052893c927f) (w 0x1a624b4c0a512d1 0x2944434699814a 0x25e60528978910f 0x243a4b1c0a512c5)) (q (w 0x2943ab490f814a 0x1605280048eaf 0x7ea45cc0a51171 0x29412141fb814a) (w 0x2605280088487 0x287a005c0a50015 0x2945114a1f814a 0x28460528a109447))))) (q (q (q (q (w 0x295a519c0a51465 0x2944f44a57814a 0x259e052896693d3 0x85a532c0a514c9) (w 0x2941024217814a 0x20d60528834840b 0x1e2a506c0a51419 0x2945bf478b814a)) (q (w 0xe1e052838696c3 0x1d42052c0a51119 0x2552446c73d11a2 0x89418549558b8a) (w 0x2dfe00286dc96cf 0x88a5c2c0ef04f9 0x2434942238a42 0x2dfa5c3c0050016))) (q (q (w 0xb7a5bfc00b0012 0x2e3e1878315047a 0x13b40c28505095d 0x61428284b49723) (w 0xaa441a4b9389da 0x16940ac8843171e 0x27a64f488409087 0x2e3e002800b0cb1)) (q (w 0x27a25cbc8350625 0x20d24f4c2b50b4a 0x2e7618a830f05b6 0xaa434c8835128d) (w 0xbe455e4947973a 0x7a25cec887157b 0x2d2409b4b9f85f2 0x95c093828c9693)))) (q (q (q (w 0x1afa052c0a503d2 0xa5c30a412789c6 0xa8437846bf8522 0x2ea60a486b4974b) (w 0x2eae27685010969 0x2e762d08b9d1019 0x1daa5d7c1891175 0x6240934bb3851e)) (q (w 0x294e1778a52824f 0x2ede11a824103d1 0x26da5dcc10903d1 0xbb40f44bbb8b42) (w 0xe2c36c4bbd85e6 0x8c411e80a48717 0x2682052c2e5061a 0x1c825dfc47b0906))) (q (q (w 0x10a5e0c6f10162 0x325e1c1a7010a 0x2f16002800b0012 0x2f1e23d848316ed) (w 0x139c28e82410a75 0x2e3e0048b8e9793 0x2c7216dc2db03d1 0x15344104bcb84a6)) (q (w 0x6ac5c24bcd963a 0x2f3e02281d0970b 0xc5411ec23d05b9 0x20d44b44af195e2) (w 0xb6a5e8c2b90552 0x1ff44d942db85c2 0x3a407786a29367 0x22ec0c08bbc97a7)))))) (q (q (q (q (q (w 0x2f5e179885097ab 0x3fa5eac88717a9 0xeec2514bd9829a 0x22b40f44bdb8b72) (w 0x16e43bc48ad977a 0x24c41f24bdd8b8a 0x139c5e64931866e 0x2cee2808b3a979b)) (q (w 0xc425efc7eb09da 0x3a43c74be19466 0x1c542674be381de 0x3a4006471589d2) (w 0x2f9e3bf83e497cb 0x23e612988f90ce1 0x9045c1cb8303b1 0x208410f83a903d2))) (q (q (w 0x153413e84e90fca 0x15825f4c27b04ae 0x61446e4beb89d2 0x2fbe29084cc97db) (w 0x2a7a05cc14f0171 0x11cc07145dd8bba 0x2fce2398bda97e3 0x8d45fac5270a7d)) (q (w 0x38a2bdc8870af6 0xdc3c74bf788f6 0x26a602e89a897f3 0x2fee28084ed095d) (w 0x7a25fec50f03d1 0x221c598895111ba 0x23760eb81db0426 0x237206bc0d70d19)))) (q (q (q (w 0x8fc4d448dd8312 0x26a61988a9e847f 0x2cc637982bb0e79 0x3f246ac8d501f9) (w 0x1f6c4d44a139426 0x3006325835897ff 0x17a2514ca2912f1 0x17c1914a939526)) (q (w 0x13b446e8bfb00c6 0x2fea601c189014e 0x120c5fb4c058952 0xea45db8b8297ef) (w 0x2c745e682570fca 0x6b45f447e5835a 0x2e0e0d68714963b 0x2f3659e803f0952))) (q (q (w 0x2d8229bc5370d59 0x37406b4b61977a 0x376497831e81af 0x19d2603c19504dd) (w 0x3bc3364c0994de 0xcdc57d4c0b81d2 0x30361dd80e295f7 0x129a607c2f304fd)) (q (w 0x282c1814c118782 0x2c2e1988b0a9417 0xd4a609c3a301c5 0x24042694c158762) (w 0x14ac17c88e889a7 0xaa416e8b9691d3 0x2bc60ac8af10572 0x2e5e531854517f5))))) (q (q (q (q (w 0x7a2118c23103f5 0x9fc2a6825717de 0xf043c54c17977a 0x1ca45ef856b0776) (w 0x292394ca63172e 0xd62052c9470ad2 0x18b450e4947876e 0xc5411e830e972f)) (q (w 0x7ea11ec16117a2 0xcc42e44bd1842a 0x306626684cb032a 0x1664385c70b05bd) (w 0x165c1d6897c9837 0x244c16e45978ad2 0x28f2489c945061e 0x65448f470f8e1e))) (q (q (w 0xaa412149458662 0xb8c0ae88b90626 0x307620b8b7e9173 0x15fc186850905b9) (w 0x3086289853a983f 0x216634c852110b1 0x29aa611c6851465 0x14ae38586990a56)) (q (w 0x2162602c1891809 0x116c3fc48598496 0x4bc23487fa984b 0x33461247fb826e) (w 0x1aae355826e984b 0x972118c2310621 0x147c4d0461d8c3a 0xe144a6853b0ad6)))) (q (q (q (w 0x2e8c25681fd03ea 0x1dc428084a9095e 0xe1626a81bf09b2 0x196a5e4c5091791) (w 0x36413d80a7036a 0x147c4d140a784a6 0x2ff42c240d98a3a 0x16042a2856d13e2)) (q (w 0x30a617881e8984f 0x30ae28481f70a75 0x240248ac23b1229 0x2fcc2688c1701de) (w 0x30b615781550366 0x160c506854513e1 0x30c6109853a985f 0x22640f44c3397de))) (q (q (w 0xb0c2928aa09133 0x8746184c35855e 0x214e42986ec9863 0x1bf261bcbf7136d) (w 0x7d42574c39827e 0x6545854c3b9746 0x2e7e1788b9e9617 0x134258bc337162d)) (q (w 0xcc44348513032a 0x1f6c3fb85cd0b22 0x15b44f881e8987b 0x14846164c3f8a8a) (w 0x4da616c2af0586 0x137c53d4c41977a 0xdc65de837094f7 0x26da5fec56d17f9)))))))) (q (q (q (q (q (q (q (w 0x2ef444c49b7978e 0x1ed244cc5830a1e 0x11c07e4bc78ca6 0x310e02c8a04808f) (w 0x23a41574c45829a 0x2ff42c24c478b02 0x31261578bfd8b02 0x13ea607c1b3181d)) (q (w 0x12ca27dc059027e 0x8842694c4b83fa 0x2662042c089010a 0x100c45f40218042) (w 0x1c061ff870089a7 0x1c4a06bc0df01ad 0x57c3df47138b72 0x22fe2408a1e8f7f))) (q (q (w 0x2e524ccc4d91735 0x5cc0694a1f8802 0x2d6e2bb8b5a81a7 0x26da5cac5a11869) (w 0x86c04249b7839a 0x6760ce8b26810b 0x1f92052c5a50149 0x273c45847e589ce)) (q (w 0x2c9e2da89189163 0x8f211fc151047d 0x16bc10b423d8b7a 0x22661578898842f) (w 0x289e4be8a270409 0x288a5cdc059169d 0x1f8c3f34c3585e2 0x31360c48bfa8fc7)))) (q (q (q (w 0x313e0a4805501fd 0x2fc2628c54904fd 0x2af46244bf188d2 0x1f941d486e698a7) (w 0x22b2373cb71167a 0x1c6a3f2cbbd12ba 0x16842b488e9186a 0x257609f80f8915b)) (q (w 0x31560a3814d0d9d 0x2352437c19910dd 0x158a46ac0530292 0xc40694c578b66) (w 0x1c6c10c8b2a81a7 0x2b5656a860898b3 0x12a427085291121 0x66419b85dc9123))) (q (q (w 0x31761de84a298b7 0x317e0aa8bf10945 0x1e9a630c5b31275 0x1eea631c72d09b2) (w 0x15fa632c73909b2 0x147417785091856 0x30ae2b485a10e36 0x17345c68b0b0b21)) (q (w 0x1a543fb87db08b6 0x9e2633c2d31617 0x2cdc53d4c698a9a 0x2f241774b378952) (w 0x16425e4c5a10e36 0x1534289827f0596 0xcc406184cf09a2 0x1f6c3fb85cd07ce))))) (q (q (q (q (w 0x34c1f34c6b88b6 0x1f6c22d8c670b9a 0x72c3c140d38d2a 0x140453d85a11656) (w 0x1e0e07786728397 0x264e443899303d1 0x116c1a783510bc5 0x17341a58492869f)) (q (w 0x17a42f987db0cfa 0xd3e22d834f01fe 0x311a2f1c0c715e9 0x2a722cfc5690b3e) (w 0x2396630850111ca 0x16445b483b3178d 0x1fdc22d8b65188a 0x3fc2f9867d0bd2))) (q (q (w 0x311257ac14d00b2 0x1f2c22d8af5108e 0x137c2808c2b1876 0x5e43c687bd0952) (w 0x16407f85eb109a 0x2aea423c763029a 0x10fc26f8501166e 0x211e47288470f5a)) (q (w 0x2bd621b8449171d 0x211e42388e50e69 0x211e42388e50e99 0x211e42388e50dd1) (w 0x22e62bb88b913d5 0x2236229845b1119 0x200256dc44d15b5 0x14842a04bc78a56)))) (q (q (q (w 0x269c1958a1a9857 0x14042568c3b0a76 0x1ddc2dd84a909be 0x7ea423c8e5108e) (w 0x1cea50dc311046e 0x21ac5394c6d8aaa 0x155439e4c6f908e 0x31ce1a685cc98e3)) (q (w 0x23a417989890ef5 0x1a543ed8c490366 0xe1446f855b089a 0x6cc1114385829a) (w 0xaec50d42238d32 0x312411c831091d3 0x93c11149898576 0xb8c4c486b51436))) (q (q (w 0x262602c80fa8447 0x4ec1c288b90445 0x23a2111c1410296 0x1adc37882e3089a) (w 0x53409d82230e4a 0x24f2111c1410296 0x88c3a986bb14e2 0x31bc0a6814b0282)) (q (w 0x152444c4223908e 0x22662aa8750870b 0x156a45cc14d18e1 0xc6c2e648e989ba) (w 0x31bc2dd88b898eb 0x9ea111c8470446 0x1b521c2c1b5070a 0x211c11188b98aaa)))))) (q (q (q (q (q (w 0x16e42d087b08447 0x31e62aa884698ef 0x1b7263dc8e914e5 0x77c05580bb070a) (w 0x4fc21f83710de6 0x30c63c873d0e8a 0x17cc4c48c6f0446 0x31e64238c7b0d3e)) (q (w 0x77c05d83850cb1 0xe1621f83710156 0x1bc41c280bb1501 0x31e4392872d027e) (w 0x211c6368c6f0446 0x4dc1d08096870b 0x6cc6284c6f8106 0x6ce188858103f6))) (q (q (w 0x88c0fdc5550e89 0x2143fd4223908e 0xaec34c8c0f0a9a 0xf8c06182e30366) (w 0x29cc4c485bd087e 0x58463d869f0be6 0x2161c288470446 0x6ce1878bd10629)) (q (w 0x22e4423808518d9 0xfc4104085908e 0x2c72111c4e91706 0x38a1c2c3e3179a) (w 0x305a3fdc4370892 0x2bdc0d688218186 0x138c59e8bed0662 0xe143bb814d0952)))) (q (q (q (w 0x8540f44385810a 0x1eb45e68be8908f 0x2140d683e3070a 0x1d8c2d98bea870b) (w 0x2faa1c2c085070a 0x30b439449898b6a 0x138c21f83e3184e 0x2bde60085ee8e53)) (q (w 0x1d8a394c5b90e51 0x2141c287291312 0x16de2db8bea870b 0x1d8a394c3e30dcd) (w 0x2141c287290b6e 0x10dc2248bc4870b 0x19d25c1c44d0e53 0x30fc3f54bcd98d6))) (q (q (w 0x124c21083b110ba 0x53422d8bcd0e1a 0x6b42aa87450ea2 0x156a386cc711792) (w 0x31ac34a4bc9869e 0x1d143a8814d1792 0x2f260d685a10aaa 0x2f36254818b11e1)) (q (w 0x2141c28bc90e19 0x1ae2386c38518e2 0x305c42e8c4f078e 0x1bca42ec5b9035a) (w 0x2174061895d185a 0x217621f85b9184e 0x17a43ed882107d1 0x2cf45f6833110ba))))) (q (q (q (q (w 0x15540d683e30952 0x9341e38c2a9043 0x31c242ec5b91892 0x1c3404283851042) (w 0xa4c14e86148e1b 0x214271870c8c2b 0x29629580a48e1b 0xcc428986650b99)) (q (w 0x22343a88b3d16e2 0x8f417e85550e8a 0xe14042870d014a 0x168c23a8a26814b) (w 0x294636452b8ad2 0xe1645c80a5870a 0x2941c28ac50dd1 0x217435c4085810a))) (q (q (w 0x139c4ae8c4f0de6 0x17a45568745087e 0x155439e82d3168e 0x72c3a840a5819a) (w 0x29604280a50aaa 0x14843c586991429 0x16ec12589b30a3e 0x2d6c2548bfb0656)) (q (w 0x2942aa84b70aee 0xe1605586dc814b 0x17cc2aa8b9b0e41 0x2140528c7b0d3e) (w 0x6bc055878e814b 0x144c1988bcd09a2 0x1c0c470858d07d2 0x222c35884e311c2)))) (q (q (q (w 0x2574169862b0c5a 0x21406680a5143a 0x19964c4877687d3 0x19921f4c0a507d2) (w 0xfa42f487df143a 0xfa60528085019a 0x163428984a91831 0x18b43d686b109d2)) (q (w 0x33450e8aad05a6 0x1c36066885e8ccb 0x1c5401f803b0909 0x654254891f0596) (w 0x116c1f385df0fe6 0xf8c33287770ede 0x33407c813b0b0e 0x28745a6876e890b))) (q (q (w 0x12142f487df0fb6 0x21405280cd07d2 0x121629587ca87d3 0x14ae21f84e311c2) (w 0x1eb43d8844d0b3d 0x3344ae8aad0dfa 0xb2c38d87ca8b3f 0x17a43ef8b450bbf)) (q (w 0x2941f4852b0b3e 0x2a5c3f74665810a 0xdf41aa47158f62 0xed40d084950672) (w 0x1164309883d0c06 0x7b4184478b88aa 0xf9a3f7c29704ba 0x180c0d0802d0f16))))))) (q (q (q (q (q (q (w 0x334133816b0c26 0xb438d87c4805b 0x9bc25b814d0fde 0xb4416682cb019a) (w 0xb2c0668715168a 0x18dc33e8665168a 0x21343ef87db0c96 0x17a42f785f10be6)) (q (w 0x14ac0df859f0bd6 0xb604280a507d2 0x15a446f844d188d 0x180e165871a8b3f) (w 0x3e42f487df168a 0x20143b7877b0b3e 0x15dc1f4852b005a 0xb604280a5019a))) (q (q (w 0x8c21f4c45b0e19 0x1e3c11f82dd0b76 0xaec22680bb0156 0x5040a587030d92) (w 0x1eb406680f90276 0xfa42f44231847a 0x8c611e87ad0462 0x165c0a082cb0fc5)) (q (w 0x1c0c21f87fb0f5a 0x20143e58a8b178e 0xb417e85b70462 0x21405280cd0aee) (w 0x180c0668aec805b 0x2ab42f483e90ea2 0x16dc470873d0e8a 0x334016874d09d2)))) (q (q (q (w 0x2e6a016c0a5010a 0x8c639a862b0be2 0x8c421f8a1d0909 0x28742ef423d819a) (w 0x2ab42f487df168a 0x3343bb823d0f5a 0xb40528085164a 0x12161548a32847b)) (q (w 0xb2c40181b30626 0x121c17e8231168a 0x1fea0d9c43f0b7a 0x20143e58bc70b2e) (w 0x1f6c5a282cb169a 0x3342bb85e90fbe 0x6cc3d68b9b05fa 0x21401680a50e6a))) (q (q (w 0x102449d40a5847a 0x8c64d4891e8367 0xb6052802d11c9 0x17a4052c7db1699) (w 0x13a62738c66847b 0x344137803307d5 0x1b542aa86e88067 0x16d40d9426f805a)) (q (w 0xb4c22d8ab88367 0x21d432f891e87d7 0x18b443481950d5a 0x1b641f5c3eb0d62) (w 0xb413781b30dc2 0x16dc4724085810a 0x214a042c26f010a 0xb4137808509c2))))) (q (q (q (q (w 0x2162aa87ac805b 0xc720d9c15f158d 0xcbc19580090016 0x14ae0a6876a84df) (w 0xba218dc31b07c9 0x103a19cc0490672 0x32c023440f8576 0xce60658338808f)) (q (w 0x11342b583cd1199 0x16d60668b4c8b3f 0x23ba2dbcc0d18bd 0xb3c4f745df88b6) (w 0x3f2301c3090606 0x120c5af465f8fa6 0x10dc2248b7e8ccb 0x124c4c589c48e2b))) (q (q (w 0x1f7c61e471b96d2 0x1e3a3c5c2d308b6 0x2143a247d38aaa 0xc8418e8ae28fc7) (w 0xf0400480050016 0x10fc25386d1134e 0x56c253c5b90816 0x27b2368c02d02b7)) (q (w 0x1b4404247f38c2e 0x2143688744810b 0x1b462708346810b 0x2922042c02d010a) (w 0x1c2c2cb480589d6 0x140426f8b368e17 0x1b341df853e9043 0x4bc20e813690a7)))) (q (q (q (w 0x2af220ec08118de 0xaa45bf81e908f6 0xbac57282b50572 0x99242ec7f515c2) (w 0xf7c259485f8302 0xb74470c18d111b 0x25346118545061a 0x1d4415a85011072)) (q (w 0xb742a4885e91cb 0xad41258841183e 0x217e42e88e49083 0x288c4d082f115c9) (w 0x239662c87b685e3 0x1992477c0550d91 0x1406046658a46 0x812286c50d0016))) (q (q (w 0x3fa102c56905f2 0x187407f42f995ee 0xd6248fc2990c3b 0x15ac13748d391a6) (w 0x9ba49dc7eb17be 0x29fc28f83d90fda 0x1fb66308501151a 0x2626066823d1735)) (q (w 0xeec5ed83ad0a7d 0x1d863b084b2875b 0xaa434c8a3317e9 0x26a62338ac88553) (w 0x26ce21f8ac11131 0x4f436182dd1431 0x1e9c19b88d2938b 0x14fc06684df0762)))))) (q (q (q (q (q (w 0x27d4293875b0a76 0x22340c689c503d2 0x2ddc05b86e100b2 0x13742a2856b0892) (w 0x253461186851072 0x140405e86fd056a 0x27b62418abc938b 0x8ac29f83bf0d85)) (q (w 0xc9457d4a15844a 0x29ec4bb85ef0f76 0x137402c826301fe 0x202440386ed027e) (w 0x140456085771206 0x10fc05b8abb056a 0x287634c8bfc9013 0x2dda513c2eb15c9))) (q (q (w 0x7a2524c4370892 0x15b45f68bb70382 0x70627685010a8a 0x196a54bc13d1629) (w 0x70449d4ab9970a 0x2b8621f81c18fd6 0x302571c1990bb9 0x2ffc2684aed813e)) (q (w 0x1f8407e81950bd2 0x2d444c94af7819a 0x2bee26d8c5a9327 0x2c5657289ed1851) (w 0x6259ec47b1739 0x2d7e0ef8b4d8476 0x2dc637f81410dc5 0x12525bbc61516f1)))) (q (q (q (w 0xc1a5bcc3b50856 0x2ddc1688b9b844e 0x203c5df8b9c96ef 0x2af4178480f8fea) (w 0x15a44078437177e 0xbc612d885d0fea 0x15a457289ed1869 0x2e3c57a8b3c901f)) (q (w 0x1ce439087f5101e 0x2cf616a8b9a93db 0x1c9439c855510b9 0x20e415a8a729737) (w 0x204c6118c20973b 0x156c39084d5056a 0x124433b86970aaa 0x2dc5394bbf8a02))) (q (q (w 0x10845df81410da6 0x1bc45cd845b173a 0x29ce280872515b6 0x155439e885d0ea1) (w 0xbc442f877a90bb 0x305242ec85d04b6 0x28cc192853f0efe 0xad415c88210ec2)) (q (w 0x15b42a288390a02 0x2dc36c4adb8fd6 0xedc35e4b9b91be 0x124c1d8853f0476) (w 0x1cf405e89931736 0x162c289855515b6 0x1fdc42e845b0a02 0x1a74411864d0d2a))))) (q (q (q (q (w 0x80c00c4adb8ab6 0xaa45bf4019812a 0x308c29f4b9b856a 0x14045cd858b0a26) (w 0x7a25dfc449086e 0x2534342854511c2 0x1af40418b5f110e 0x1cf437b89a1028a)) (q (w 0x4ec1d88555177e 0x10dc2248491091e 0x208c56d8421089a 0x156c34a869d0fee) (w 0x137442e845b0a02 0xb2c43b485d94e6 0x35c09b48778922 0xe941d083bf0d66))) (q (q (w 0x25de131897691c3 0x278c112822b10a5 0x25dc137852709ba 0x1d444c98903028e) (w 0x2b042808577100e 0x20e414787eb0ad6 0x208c4a4853e900f 0x156c4f1869d044a)) (q (w 0x1354619892690a7 0x9bc0a3852710a6 0x2f44c989770de2 0x15ac2a285010e42) (w 0x116c41c828f0fd6 0x220a481c555100e 0x20e4410874709b2 0x240c2aa880708b6)))) (q (q (q (w 0x35c17a89929207 0x5340a386f50d9e 0x162c416851310a6 0x116c2ad86950fee) (w 0x264c28f8c329293 0x9bc4a484d5124e 0x240c05e8977065e 0x15ac1478555100e)) (q (w 0x14043f588390a8a 0x8941658788900f 0x1d1c26c89e30ed6 0x1d445bf88210a46) (w 0x214a3c4c28f0a02 0x149426a876b0956 0x2c1918887095a 0x9bc4d18009000a))) (q (q (w 0x221a255c28f0a02 0x22a429f48218a4e 0x278c34e82251046 0x134463248538ab6) (w 0x854109839f109e 0x135429d8539110e 0x1e24255882110a6 0x112421b84210a02)) (q (w 0x201c2aa89ed051e 0x1bcc4078728842b 0x12ae22681470e0e 0x125422a83b51079) (w 0xa7414988230922 0x1f142ad88530d3a 0x81c29384dd0f2a 0x22341c8818d03d2)))))))))) (q (q (q (q (q (w 0x1ce438389a30ea2 0x253434288290a8a 0x108428084ab042a 0x201c2248437089a) (w 0x30842c542158aaa 0x1fdc34b855b09aa 0x131433a8677044a 0x62255c45b0922)) (q (w 0x221c04483bf0476 0x53c379872913d6 0xa3c255813b028e 0x112422684210aee) (w 0xcc426589268957 0x1a5c2ad84d5113a 0x124440986770a26 0x2d7c0f4453988b6))) (q (q (w 0x22341df8083031a 0x53c379872913d6 0x151429c813b028e 0x854255894d0d0a) (w 0x108422684490aaa 0x14042bb885d100e 0x15644e287e2842b 0x7ea255c2150e5a)) (q (w 0x8545608a49101e 0x1e2611d81e88a73 0xb2c4708a430d85 0xc0409d8143027e) (w 0x18e450a83090df2 0x149c26e855b0d3e 0x1bf4010832f04de 0x2f45a8888712ee)))) (q (q (q (w 0x1fac2b585550e8a 0x12ac3b7872d0a02 0xa3c10a85390f62 0x1b0c1df8b5e8043) (w 0x18e4184813b0286 0x22426e855b0d3e 0x7ec4438527142a 0x11342248a490dfa)) (q (w 0x1cb4280828f0042 0x8610a84ab0ede 0x9fa180c4dd0e59 0xb2c169875b17a6) (w 0x1b0c1df8b4c8fc7 0x1f8c183813b0286 0x28540e181950112 0x1a7c29386390c1e))) (q (q (w 0x6440c6855b03d2 0x15543a2888d02ee 0x112452486fd0602 0x20e42a28549089a) (w 0x1ec4010894d0d0a 0x1cb4255876f0a72 0x1f9a010c501042a 0x51435940898282)) (q (w 0x22ac59841458d9e 0x2c1918ab2842b 0x10dc004800504de 0x8142cc43018892) (w 0x262c4ec8652840b 0x1a743fb882316d2 0x156c11487b50d2a 0x12ae22d89e30ed6))))) (q (q (q (q (w 0x124c29ccc7301fd 0xf8c2d0873904e6 0x1a543ed869f0be6 0x1f8e0a3869d1046) (w 0x17cc07f80110225 0x191421840118bfe 0x201e43586d88c8b 0x1972088c11104b9)) (q (w 0xcc2eb480f809a 0x2e9c18d869f0c5a 0x3fa019c6950fb6 0x1fdc4ec4821809a) (w 0x1a7441186951053 0x21764e787c490a7 0x208c59e898b140d 0x214c14e86390fee))) (q (q (w 0x12ac34f86950d3a 0x12ae0a3845b0ab6 0x227635688750b99 0x116c24989d90726) (w 0x1f6c3fb839a9153 0xe6e22d88a90cea 0x22a614e82290611 0x84455c5bb0e49)) (q (w 0x144c29e48e1890e 0x137c2548c3b0b16 0x16ec63849038a02 0x29ba4a4c4870042) (w 0x27664e989c588b6 0x1440e2826907cd 0x1a7c3078b0b0066 0x116c2ad86950fb6)))) (q (q (q (w 0xcc05389ca8067 0x137c53d81770322 0xd7c4a489d90ee2 0x140434a88e11316) (w 0x214c2dd8773139a 0x121c010857713a6 0xce2ad869d1046 0x14f45ba823b1419)) (q (w 0x1af43b884df14f6 0x2d9428983b70f9e 0x1f6c01986f70e12 0x273428086950fee) (w 0x108442985bb0ee6 0x116c24983b10922 0x121c010857713a6 0x201c2ad869d1046))) (q (w 0x238424380210b76 0x162c108851a8067 0x84622d89d2814f 0x208c019857716d2) (w 0x121c010855b0d3a 0x19c8e109ba 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,25994340335139282386731012),(2,119860593524869),(4,119860593524871),(5,119860593524883),(6,702641815212294172),(7,1121523314164293729),(8,130868433726703586047631365),(12,515044718533180521813973803150),(16,9445872499601592754263),(18,120960776290437),(22,1139537711398584407),(25,76470756741622948774281248),(30,56826646987983072070380302455355416580),(35,10330568516987066195975),(45,118757524643975),(66,1139537711398125655),(68,10330613578273650876441),(82,1860056471602651158),(83,115465919361872275654164543),(87,139103322169540),(92,1585320401322909713),(105,62644575392358892821808914160674816004),(106,4685909895569302077472),(107,84122774044726),(108,1076487319165960318),(110,896316943107244164),(113,1117012568181407864),(136,11363613213309903577117),(142,8191349768708831756430),(145,8154397717272777048200),(146,7564052382712339865754),(147,127006747828393),(162,5756068777312087449624),(173,16980385945),(181,1491011),(182,13909313428480787251208),(185,548888),(186,999917328870719511),(188,1387144422915153961),(191,49183545378064469805294298936626954244),(195,544992731664162838),(199,1157562005512503348),(206,13208337187765825708079),(207,59485062437010571816014483202435497988),(208,10847144907794660253702),(209,10847144912193109417990),(217,1139534415682830481),(220,38387195238940657437827097),(224,140754468700329),(229,140204712976553),(230,140204712927415),(238,1751958533056086060),(241,11364347410012677111861),(243,126457663250599),(244,12483674284),(249,89464347848995859083894792),(253,123157382897760),(258,9445881522749269852380),(264,9482184953573193474112),(266,1139514613868953628),(267,140202632290461),(273,75264155684703895750516887),(280,103372345096022281020694553),(281,7674633757517434462344),(286,1265581320789745686),(287,779215654804922503),(289,106115355779217),(296,972895731106242695),(311,14631420101),(313,9371909852130196578344),(314,1139541563179540688),(324,124258908332187),(325,1153061707239088283),(339,106115557081245),(340,77380587570801439376154813),(343,139100905914525),(347,1153061709118447799),(350,103915996954781),(354,864795044384989340),(355,9298023808193663434908),(356,1135011022027219100),(365,106115691372716),(366,12953575596),(367,140200686117036),(372,28412966809682178847457288),(375,140200551833772),(376,1153061709319413824),(378,100617462079638),(380,3837283093786831036424),(384,1139532215585579172),(395,11806353092076257116189),(397,188022797295683),(398,108311694327940),(399,109411205955716),(400,116008275722372),(401,124804368744580),(404,178125984538628),(412,423386195876323335),(413,1012738319093439244299231444996),(414,12027736550504854511622),(419,16712007833),(420,126457663250566),(423,4685945926015252693017),(431,15053020595190753755202),(433,112709740839044),(435,572017632728588375),(436,113809252466820),(438,623989487689483386902231416985),(439,120406322233476),(440,127005875339414),(447,1153060607324987597),(449,4827787959671130560406041387261984),(450,810734253583138868),(451,71939646596761015184359593),(452,65289927250955013417255044),(453,5608377720134768689176),(459,1612345848116158543),(460,106397573658627413702639648),(461,572010484829118496),(470,633901773380081959710890524832),(471,127008023109777),(476,262472305868950137102397882384),(491,1445708812874547232),(500,15237582615368918556697),(501,75264155238783204767309879),(502,3468379737510031597590),(515,136904701567129),(519,140754468479133),(522,7674606730971398152334),(526,42207532655818064223487422742362464392),(541,139102919516317),(545,1153060607928934588),(546,9445746397714998100125),(547,139103321890973),(551,139101979811997),(561,311992929939422362203222278210),(578,139101174472881),(595,139103321718937),(597,172883549119465925126881596126155520679965),(610,29319919527907518755242016),(611,122056529305742),(617,122060220588185),(628,933476611322830979507436396599),(635,1720444884026400827),(636,1540282755446349903),(637,2398346971950914707481),(638,12101532530699741241369),(639,213312571277356),(646,76473302829214214172934296),(648,1017926228882333860),(653,1648378493358686254),(661,36573843402994766265679897),(662,1144045712428351662),(667,1724939137402593367),(668,846835616364483023793503338521),(679,8191327264456335212694),(687,140754200363233),(698,1144052860663316666),(701,633901772826603069157905178793),(713,1157563659545428159),(715,1153061709319626942),(719,139103120875677),(724,257511175429753319072771342344),(725,140204444549313),(730,12618144956902162227225),(731,633900261816956552704962044024),(739,1751936540138848260),(740,391851654179504150),(741,8560329705974398263431),(742,1540300898059345990),(743,29319845686888028388589600),(744,1787965337157812228),(745,14352044320389790793794),(746,1823994134176776196),(747,1842008532686258180),(748,1724931989905834064),(749,8560081976655388745861),(750,31435871731111196889497625),(751,15200689127221835259936),(752,3547445),(753,423386195876323347),(754,4685765761687045324832),(755,1396149973036507155),(758,3449113),(760,3514649),(761,3547417),(762,3318043),(763,3350811),(765,3416349),(767,3547421),(768,7305658333200229924999),(769,1000352270494106844473351020576),(771,3350823),(773,3449129),(774,3481897),(775,3547433),(776,14499618272979467206722),(777,1783483730447679532),(778,14905446628856040898589),(779,1842030525603495980),(782,2213847999418753818632),(783,3449141),(785,103366375415981),(786,1860056469454905382),(787,1400689310483095607),(788,16712007873),(790,3547447),(791,106115422920873),(796,3547457),(797,3252549),(799,3252551),(800,3285317),(802,307041169708493860410606764060),(804,3449161),(805,3481929),(806,3514697),(808,3318109),(809,14942340130748496445506),(810,11806208974137992675345),(811,80273342496875),(812,756685010740740136),(813,864771401797632064),(814,15089828501747556081668),(815,29319919473846178935914504),(816,106115020243117),(818,140204713124047),(820,572023680109625406),(822,1134987379439861884),(824,106115557138606),(825,1143994578694602878),(828,140754200363161),(829,963850593599782998),(831,3383655),(832,3449191),(833,3481959),(834,140754468438203),(836,1585320401456799761),(838,819735405523927094),(840,9445746397715736682656),(841,1035908187637710950),(843,3449209),(844,139101174472878),(845,19932323944),(848,684627416702812184),(849,1008886589873487968),(850,3416445),(851,139654889193525),(852,38387453479834795660148768),(853,4058752127205888016406),(863,14905446628856040955950),(867,544992731664162824),(872,16711999641),(877,136904097587350),(878,810728206269186100),(883,127007955804329),(887,1261023840260202504),(892,11806488200064943972400),(896,139103322169477),(900,2515281262251981717995589676318748),(901,1153061709319626945),(902,1860038328989442073),(903,591805464999363113123472277638),(904,210560637919254),(905,1139538264174731440),(906,1139532215585505332),(907,140204444541154),(908,16711876777),(909,8032705751221024315005588545470493),(910,4685909891719199383574),(911,140204713132220),(916,1139532215585308700),(921,544992735825420310),(928,1153052362061652173),(933,126457663250575),(938,69521425955105635693084806),(939,1148518522240204950),(944,8707881124070914621608),(949,4464580475937247166496),(954,12987070831177568067609),(959,1035926876180766772),(961,9371770231199187894398),(963,810733703222796349),(964,102266461061265),(965,1022608598670229528097451417655),(967,1116972980930379896),(969,9445746397716005191887),(971,1153060608666992797),(975,1013430876867526816),(981,1441256888481579040),(986,14905541226988472623148),(991,140202833838225),(993,24093073512),(995,1720480069539602523),(999,188023401332823),(1000,626473226892776309469433274421),(1001,1116972980930379829),(1002,3579091739244308406280),(1003,104465887043734),(1004,9408812373322977894598),(1005,3383639),(1006,2810185),(1007,3383607),(1008,18740379517029239962648584),(1009,62645082507080737331777294887633002521),(1010,67102135271650004267352209),(1011,1261055728110796825),(1012,1153061708313116883),(1013,140754468946140),(1014,1153060609539760225),(1015,11807303351597028188192),(1016,154487692648470),(1017,33551602663459632861003820),(1018,140754603188429),(1019,3383679),(1020,572008835561537558),(1021,1139547059999326328),(1022,130304208502836),(1023,1134995625105686592),(1024,1148557007965921468),(1025,1116981226327769152),(1026,17114800344),(1028,633901772974055403112937496663),(1029,9482770505096359821365),(1030,140204712886460),(1031,123615875086324775648419849),(1032,29319919505397767626555414),(1033,4685968444013859799072),(1034,38387453493361538668937248),(1035,77380550740367534090862716),(1036,1153061709118365889),(1037,140200014921878),(1038,139103792021700),(1039,3579091739247999762464),(1040,1261030437799796741),(1041,3514721),(1042,1720444883556900943),(1043,1860056471401144375),(1044,15238595941778422620192),(1045,140200014946454),(1046,1720444882952658999),(1047,100616454529047),(1048,176475777458214),(1049,10268082204),(1050,106115355779241),(1051,92369244815400),(1052,140754468700348),(1053,139648245415988),(1054,262470492037476332793191841836),(1055,13356146822),(1056,1153060605781254313),(1057,1148557006153785497),(1058,106115154387079),(1059,105015844151468),(1060,2150098845719447346883892655210500),(1061,105015844151461),(1062,3416373),(1063,1153061706366836926),(1064,855784546259771542),(1066,21542936680),(1067,77380587521269540660576461),(1068,77380587552799684310835369),(1069,176480139853886),(1070,210023767433310),(1071,1153060605780803636),(1072,3579091739247999451158),(1073,127558517137613),(1074,138548666081304),(1075,120960776290509),(1076,1396185707835744294),(1077,66523205206041),(1078,1017933926403367090),(1079,314467903397302783790098489373),(1080,139102718148813),(1081,4685896368825487982624),(1082,3449175),(1083,7047228246642347704352),(1084,227055460081734),(1085,544988885588189209),(1086,31435650392705809076453384),(1087,31435650401713008331194376),(1088,1153061709319880926),(1089,544992736429457495),(1090,83572547723273),(1091,139100905971886),(1092,38387859353261304466300969),(1093,3514711),(1094,129757540491428),(1095,127558515990565),(1096,140204444541135),(1097,1589806406750928928),(1098,29319919527907518889558048),(1099,11806353092076257017881),(1100,139650057355385),(1101,1153052362061512877),(1102,1724948482781536326),(1103,140204444549335),(1104,68010194893611054185111712),(1105,140204578291884),(1106,38388006751547118584070173),(1107,140750441808029),(1108,11806208965891655467037),(1109,1157564203729944616),(1110,140204712976565),(1111,1017933926738911410),(1112,115457101705610652683870252),(1113,153941761589273),(1114,32947139699609123953328172),(1115,140200686092433),(1116,98966248038424),(1117,103366375415972),(1118,238048428613670),(1119,140204712845493),(1120,31435650392705808942235656),(1121,12101532525202183102489),(1122,14610298737421724516418),(1123,10920940892388331929625),(1124,1143993478645817425),(1125,141303955308668),(1126,9224371956933029675165),(1127,1148538865957093533),(1128,140204712902849),(1129,31435023104301719850500104),(1130,19647332181198187853430801),(1131,92368640614409),(1132,1265564827779727392),(1133,3579082725447983898632),(1134,1139538261221646472),(1135,864776896871931929),(1136,76470756741622948774281256),(1137,7895855029175781105673),(1138,9408979024648782938214),(1139,2629913),(1140,25233924137),(1141,153933775577093),(1142,122060287959190),(1143,1116971880478351369),(1144,127558516768901),(1145,1261030437799796758),(1146,16712007895),(1147,19647258394216945212899336),(1148,869298644213735593),(1149,15200680120022714261529),(1150,138550679355445),(1151,62870636653085369849487502),(1152,117661570228358),(1153,945862663095453765061858811998),(1154,141303955308597),(1155,138551350526005),(1156,7674624745369370738828),(1157,8191223664071176011918),(1158,1157563659410440256),(1159,9445602264933125587089),(1160,16711950551),(1161,77380587521253595862704288),(1162,936844940499099784),(1163,1724939137402593318),(1164,17181909217),(1165,16712007905),(1166,16711999713),(1167,19647000085756718019190792),(1168,8302007728900404797638),(1169,103366375415941),(1170,1013430327178879174),(1171,126455112474729),(1172,9150553435095270719608),(1173,869298644079460476),(1174,17181909223),(1175,109413689344135),(1176,3837386689776091430920),(1177,140750441906336),(1178,9445746394417134698656),(1179,9445746394417134690464),(1180,16711999704),(1181,1153060607593398441),(1182,140750441906321),(1183,1153027620096893088),(1184,127005875388591),(1185,945879886450987568304639893526),(1186,136904700387367),(1187,12101532540045724098568),(1189,123709958054038),(1190,140754468946108),(1191,1153061708313157822),(1192,124807187701924),(1193,15503769766),(1194,1013416031312847008),(1195,824256598411124871),(1196,1153027619627049120),(1197,17181909208),(1198,1261043631738003478),(1199,9408852906269715611798),(1200,999899734335553686),(1201,1148518522441531542),(1202,1148524020133961878),(1203,140203236270257),(1204,1153045212618424492),(1205,2097401),(1206,104465887043719),(1207,130857454854342),(1208,1153061707239112876),(1209,9298194926832661831741),(1210,138004548583588),(1211,77380587570808035707691189),(1212,1153061707238981804),(1213,103366241173637),(1214,1153061709319749822),(1215,14647012062339038109700),(1216,1720444883154198590),(1217,4685909891719199383577),(1218,106115154460822),(1219,118210453495989),(1220,4685909891718528180249),(1221,12987079838376621506589),(1222,17114800360),(1223,106115690905654),(1224,77078171589914098054824056),(1225,1153060607593193646),(1226,8191210140627239051399),(1227,140204712845505),(1228,89464975227449398050234376),(1229,13208337187766832390185),(1230,999919528296767638),(1231,1117015317564457080),(1232,981897982156210240),(1233,1144034165945630846),(1234,864790644525629468),(1235,17181941979),(1236,9445881521098727366875),(1237,227057674731582),(1238,1117010915222388856),(1239,210015244132399),(1240,1720444882952527919),(1241,1139534412863488121),(1242,140204713033950),(1243,9445881522746182525024),(1244,17114800359),(1245,108211847831768195266109472),(1246,16711876801),(1247,1135029716073300092),(1248,9445881511203122577584),(1249,8560329705973257527431),(1250,1860056472005386327),(1251,1139516820879220900),(1252,9445881489759759950000),(1253,1157525168114368566),(1255,210015244607582),(1256,1720444882952659003),(1257,141295700901952),(1258,4464580457792821968904),(1259,12101532530699875459097),(1261,108312969494662),(1262,12101532540045589946385),(1263,1135006621698670716),(1264,8120721449),(1265,4464580475937112850464),(1266,968378385771675814),(1267,1153061709319471277),(1268,1148557006153883817),(1269,995374690807808016),(1271,14905446628855839596585),(1272,1044962122311065775),(1273,981902380337037398),(1274,9445602263833748308143),(1275,257520847020840731086673985561),(1276,1148548762098712766),(1277,9150287690829337731133),(1278,1724914395572043808),(1279,122060220711062),(1280,238046415101960),(1281,194065949990920),(1282,3579091732647238639624),(1283,519972560299795235629690440237428496515116),(1284,1720444884026662999),(1285,2398355985746635202568),(1286,9335115471767049961629),(1287,869295345343234198),(1288,140202632290476),(1289,31435023095294520595759112),(1291,89464348038150891455676424),(1292,1153027620231151761),(1293,633901772789642017670159401105),(1294,1153060607593291950),(1295,1121522765952377038),(1296,10367538566328553340936),(1297,9445872513896452366510),(1298,1477288986652753928),(1299,140754602811585),(1300,140754602934444),(1301,122408425186410819356295234),(1302,119688342092277903713206338),(1303,140202162446517),(1304,12987070831177568362525),(1305,12953534641),(1306,999917328869679127),(1307,8523368657784918950023),(1308,12147802140),(1309,2398355985748178763798),(1310,70126220951332925597876358),(1311,67103352950438941372235908),(1312,2941209),(1313,936844940499099788),(1314,17114833071),(1315,6493974569610130817159),(1317,999917878962176071),(1318,1396172513696210991),(1319,8560307171481238175876),(1320,7674638256168252850309),(1321,9408663734191960457385),(1322,1148538315999994054),(1323,68010047292631918405255319),(1324,3088737),(1325,17114652870),(1326,139104932864215),(1327,140204444491992),(1328,1139548160517742812),(1329,139104999973084),(1330,139101174423712),(1331,126457663250569),(1332,8191327264458147291289),(1333,1148557009173881022),(1334,2040024),(1335,227056064118871),(1336,9334903781686459678748),(1338,127558516908205),(1339,9187550532977523703905),(1340,4685936918816333946912),(1341,15839584420),(1342,2089209),(1343,136905037242564),(1344,824251100920053800),(1345,118761685827734),(1346,99517077700648),(1347,2072825),(1348,8486358058452854882472),(1349,140204712665245),(1350,136905171460193),(1351,139104932782273),(1352,1153051262548844593),(1353,154488296628246),(1354,1153060608667295932),(1355,1261023840260243473),(1356,972895730301067399),(1357,4612122917624860639254),(1358,1139547609687818408),(1359,1540278906014588953),(1360,9445881522748464226476),(1361,9445795942808658911401),(1362,9445872504002324045969),(1363,137454457340082),(1364,8560239617486827618436),(1365,1396172513025007638),(1366,1261061226339966998),(1367,10330613578274322178073),(1368,123709488251015),(1370,8560329682331811217544),(1371,17181909145),(1372,58035449928501860355833920),(1373,139103322210492),(1374,140754602934447),(1375,999919528296767623),(1376,17114833116),(1377,4464580488032411901977),(1378,16980582569),(1379,9335065933273747423377),(1380,1153061709118496990),(1381,1477295583722520584),(1382,1697914238821498888),(1383,9445881514501254799550),(1384,1153061707440578750),(1385,136904701575337),(1386,1337626270846468134),(1387,1720444884026400823),(1388,140204713124056),(1390,1153060607593291933),(1391,1153051262549876912),(1392,140754468741289),(1393,31435871731111196889522201),(1394,140754602811582),(1395,1139548160517439645),(1396,1697904892972556313),(1397,1540287703248216083),(1398,810733705035440260),(1399,77379554490087314904318097),(1400,1153060605781155993),(1401,972895731106570390),(1402,1139532215585407016),(1403,4827787959666002072814074915397640),(1404,37781330218940160975044630),(1405,463918594066292761),(1406,136904097587335),(1407,999917878962176135),(1408,2040023),(1409,1040453574143393927),(1410,136904768757976),(1411,139103792021668),(1412,990890882524741684),(1413,933476915841682148304714448951),(1414,7563957791726800871560),(1415,17181909161),(1416,16711950505),(1417,16711950552),(1418,140754602811564),(1419,38387195238940657437827113),(1420,14093884482798926438455),(1421,8191322758109539254407),(1422,9187518997881305768086),(1423,141304223498304),(1424,1130525566757953671),(1425,2039961),(1426,16980582631),(1427,16980582625),(1428,16711868569),(1429,17114652838),(1430,100617462005910),(1431,127558517203108),(1433,1148545463832068262),(1434,887308094182588581),(1435,8707908164910736375976),(1436,67705896988974545163960372),(1437,139105067139268),(1438,11806488200064071442464),(1439,981897982155882520),(1440,981889732597473426),(1441,15839584452),(1442,1396163717401862169),(1443,1860034479021023257),(1444,67103426489689768914469006),(1445,8560068465856640852101),(1447,1261055728110739464),(1448,1153060607593193645),(1449,810739200848347188),(1450,1540282755445891091),(1451,1139538264241643693),(1452,8560113501852780404871),(1453,1139518469944688692),(1454,138552827387990),(1455,62871669679760696772010126),(1456,100616858050710),(1457,999917878961578119),(1458,1720444884026613847),(1459,869299194304921649),(1460,1585320401457225760),(1461,119305065381912),(1462,136903760986136),(1463,8560113505701406646407),(1464,8486204919017993150497),(1465,1134986279256858705),(1466,1071984268623061157),(1467,1000352269719158940293994381341),(1468,1585320400316006429),(1469,999917878961954963),(1470,188022797295695),(1471,981897982156111924),(1472,1022421581635739802),(1473,139103053660188),(1474,104465886945415),(1475,1035947774888738918),(1476,1071984270166999175),(1477,176478529241175),(1478,207262103035942),(1479,981897982156013608),(1480,15168020649),(1481,13154754729),(1482,1148557005885464733),(1483,1950128462002315286),(1484,8486358058453056209064),(1485,5192923327529373105489739590901812),(1486,77380587498735596383182888),(1487,17114325164),(1488,1071984270166999111),(1489,8707908162161353261224),(1490,6198808639032118452264),(1492,5756032705080064180249),(1493,139101375635620),(1494,15089914069593136472110),(1495,103366375415977),(1496,2535563670948496279326200072478766),(1497,6973414252596089569312),(1498,153934379614233),(1499,12483698857),(1500,95669055627419),(1501,140204712902839),(1502,12819292332),(1504,756688853527756828),(1505,7305698876042572267655),(1506,981897982155915292),(1509,1040432131384615062),(1510,127558852354181),(1511,792726454291169289),(1513,1008906931979452512),(1514,9334912789443322953897),(1515,100617059377302),(1516,1261061226339966984),(1518,141302344679488),(1520,9445602264933595562144),(1521,1116993323036344440),(1522,6752210975541687255068),(1523,12618608873293983965236),(1525,140754200354985),(1526,1139538264241578153),(1527,1044962122311000230),(1528,1117016417612955768),(1529,1139534415548506272),(1530,9445795929614452129967),(1531,1148554259388268664),(1532,9150337241971252297848),(1537,139100369002649),(1538,139103724544169),(1539,170435509936150),(1540,194070715285591),(1541,1135007721545826428),(1544,9445746396616225038496),(1545,9150661540731674001528),(1547,8560329682332012560534),(1549,9445881522749269852353),(1550,8228243265655498244148),(1553,1153060605781311665),(1554,4685909891718998056985),(1559,5132034007548636241054237304651933),(1560,1153051262549614759),(1563,77380661434360917910806648),(1564,8264843959344669401113),(1565,8707908162161353302184),(1568,8191178622027588354190),(1569,3579091732647842676761),(1570,3579091732649453363225),(1572,1153060607593136285),(1573,1062973770028261549),(1574,139103388999849),(1575,153935990169617),(1576,1130507972356915350),(1577,9445881522747390787741),(1578,702645111263600673),(1579,16980582616),(1581,3837386685925653028889),(1582,77379554490089513927573649),(1583,633900261816956547207403905144),(1585,8486511172590022500448),(1587,933476915841682148304714473527),(1588,124807321936022),(1589,1022608598670481767612419940439),(1590,100067638714422),(1592,105565196853312),(1594,1540300898059345987),(1595,141304223744096),(1597,206720266993785)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2543894,get4 s2543894 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2543894 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x201e24385bb0041 0x444429c0b70e79 0x208c34f85e1091e 0x2c2a088c55b0d3a) (w 0x654635875304d2 0x5dc088834d038a 0xf9c3b884df14f6 0x1a7c30783e50f9e)) (q (w 0x274c2ad86950fb6 0x240c29884ca8223 0x137c2bb89d3134a 0x1f3c19887710952) (w 0x15dc280811107ca 0x1f6c01984870042 0x23842ad86950fee 0x171c31e4111900e))) (q (q (w 0x15dc108811084d3 0x272a088c4870042 0xfa45ab82c1185e 0x1dc426f84a9005a) (w 0x274c22d85010f9e 0x113436c87db0aee 0x44440386d911be 0x1a5401984870042)) (q (w 0x15543a340338ab6 0x201c26e87248223 0x5dc53d40338066 0x1cbc05b89028423) (w 0x1fdc3ed87390f9e 0x15ac06c45318d2a 0xcac59b8b750b06 0x29ec25680b7166a)))) (q (q (q (w 0x29bc3dd84df0952 0x217428085310956 0xcc24983b11582 0x3dc0b986950fee) (w 0x156c34e882316f2 0x2dc2aa8b0881b3 0x3662bb80d908b6 0x1dac18382270c29)) (q (w 0x1d9c06f81370596 0x194c041815716ee 0x9cc3e289a30d9a 0x114c22d84550b42) (w 0x125424883b70766 0x36421084370892 0x121c01083e316f2 0x208c34f86390066))) (q (q (w 0x3dc0b9855b0d3a 0x1154212849081b3 0x121c2d08020844f 0x240c12d8bc08a63) (w 0x1c1a2e3c7390e5e 0x7cc4f148078166 0x171c40388b10452 0xecc1f287cf069a)) (q (w 0x3643ed869f0c1e 0xec401986950fee 0x156c34e88230926 0x116c40341f38a62) (w 0x36606c853103e6 0xf61d988210079 0x1bb20f9c7e30da5 0x21740f984ab007a))))) (q (q (q (q (w 0x1fdc34f85f30b42 0x208c5b48493044e 0x1a543ed831b0d3a 0x36424380210ab6) (w 0x197407e403d8066 0x2de402c882106be 0x7cc3ca86ed0f8a 0x89c34f85f30b42)) (q (w 0x116422d869d1046 0x3642438021007a 0x134201ec0330ab6 0x1cbc0f9c4df036a) (w 0x2ac05d87cf0cb2 0x2d941f285130662 0xe6c2da87090e46 0x1b4c37885a10e72))) (q (q (w 0x121c01085770e62 0x89e3ed831b0fee 0x124c2bb84f90c89 0xc6c34e882316d2) (w 0x1a543fb885d0fb6 0x7cc350439b8ab6 0x2ec37185130dae 0x1f3c5b2882d0156)) (q (w 0x1fdc3ed86ed0d9e 0xe6c1f2833110d6 0x1f6c34e88230922 0x89c2d0855b0d2a) (w 0xf406c84870042 0xcc248869516d2 0x156c34e88230926 0xf8c2d08272807b)))) (q (q (q (w 0x7ce01e84870042 0x168422d886b0dd9 0x8406c803d03e6 0x2cc378403d890e) (w 0x366019803d028e 0x320f9cb7d0c89 0xcbc04d8c6b036a 0x319c25680d30dea)) (q (w 0x1c1c37f84df0952 0x1072006c3370d2a 0x2cc00640d38476 0xdf41a9835b00a2) (w 0x1f6c2bb848f03e6 0x51c34e88230c9a 0xcc01e814d02e6 0x168442e850101b2))) (q (q (w 0x1a543fb84870042 0x8440e441f38ab6 0xf9419b834d0dfe 0x183c38389d113de) (w 0x1fdc42e87db0d3e 0x194c059855b0d2a 0x51c0f983b3076a 0xcc01e814d02e6)) (q (w 0x168442e850101b2 0x1a543fb84870042 0x5ec0e441f38ab6 0x163c458805105fe) (w 0x1a7c3078707001a 0xd740a3814d0fee 0x1a543ed87cf07ca 0x2c43bf400d8ab6)))))) (q (q (q (q (q (w 0x68c0e1817714f6 0x146c0bc868f0c0e 0x20b445882d505fe 0x183c006858f0b16) (w 0x14043fb869f0bc2 0xf9c01887cf06ba 0x156c34a87db07ca 0xf40a381f3100e)) (q (w 0x842d080d90066 0x2f445c400d890e 0x340a681470d9e 0x201a006c033007a) (w 0x51c006845b0b42 0x121c0108033007a 0x2c42d086ec8163 0xf40a6800d08b6))) (q (q (w 0x3601984870042 0x250429083830e45 0xa3c59b825f110e 0xf628084a914f6) (w 0x147c5af8b7503d1 0x15ac1378083077e 0x55c01e85830ada 0x12a4256832b14f6)) (q (w 0x35c1b8403d8a02 0x31ec5ab878b0e46 0x12a433a86770d2e 0xedc01e86b68163) (w 0x2c424884930842 0x249c25484ad065e 0x1ce4280800d09aa 0x51c24380210b42)))) (q (q (q (w 0x3426e80330de2 0x5341a7403d8166 0x3401986d30e72 0x121c01085a1007a) (w 0x9ca019c00d09ba 0x3401985a109ba 0x36243802107c6 0x1852019c5bb10bd)) (q (w 0x16ec551403d9362 0x14046018c710163 0x208c24983b109da 0x35e2ad800d0d3a) (w 0x105411980830a59 0x13a429e815700ca 0x155435c8751049a 0x13b42808c031582))) (q (q (w 0xedc21080d70ab6 0x3424984910762 0x35e2ad869d1046 0x3406cc5bb15e1) (w 0x68e0068c0318e2 0x201a0e1c0d7028e 0x16842a041f39582 0x1c1c1df8523049a)) (q (w 0x7cc226872913d6 0x2f9a0f9c4ed0aee 0x7cc16985551616 0x13b460181a3029e) (w 0x156c34a87db001a 0x1d1a06bc0d70386 0x1f3c2aa873b0dce 0x156c34a87db07c6))))) (q (q (q (q (w 0x35e06b800d1806 0x68e18582cb1355 0x70e60180d90e79 0x7ce05b88430ea1) (w 0x278a108c2250a85 0x108414784951522 0x15a456085a1129a 0x4c19442278a02)) (q (w 0x156a009c35906a6 0x89e113823394b2 0x13b460181c30ea2 0x35c22d800d0aaa) (w 0x89e27682268387 0x7cc42981471065 0x70c22d800d0aaa 0x2eec3a840d781ae))) (q (q (w 0xc4412486b48387 0x7ce17585a51516 0x8ee37b80bd0e79 0x5040a5821503e6) (w 0x1a7c2f987e70276 0x15dc2aa838b0ab6 0x7ce2c380d7001a 0x1b3a17fc5a118a5)) (q (w 0x89c006434f817a 0xd3c36a435d83e6 0xd740a68147069f 0x7ce06b81f30aaa) (w 0x68a1aec5bb1081 0xd7436a41a38492 0x35c36c800d0aaa 0xe0c06681868707)))) (q (q (q (w 0x2f40d181448707 0x1a542aa86d5056a 0xe0c09d800d0ab6 0x7cc376845b0db2) (w 0x1c3434a414581ae 0x286a0d1c1450ab6 0x11345a282cb0b76 0x1dec38386cd0576)) (q (w 0x1a7c31681a308b6 0x5140a0814b0ab6 0x5160f983830276 0xf9425d84e90dc5) (w 0x116c1698b8d0b22 0x1f6c0f9800d0dda 0x5142ad86950fee 0x1a7c2f98aaf01ae))) (q (q (w 0x221a0a2c1450ab6 0x68e12982bf14a6 0x1b5c00681f3975e 0x1a8215dc14501ae) (w 0x1144984383815a 0x13b45d588dd064a 0x342aa86d50312 0xb2c3fc438b81ae)) (q (w 0x2f2c0d682770186 0x94c006838b0dc6 0xaec37681450dae 0xaee06b85550daa) (w 0xe0a1c5c0d71171 0xbdc1c580bf170a 0x3415d845b0dda 0xaee0a280d70dae))))))) (q (q (q (q (q (q (w 0x35c01688830221 0x15540e1873a81af 0x35c22d8453028a 0x7cc4f4875281af) (w 0x340a280d7044e 0xb2c42888868387 0xe0e5d7828f0a56 0xe2e2d2898f12f9)) (q (w 0x2fc17b80ad1571 0x19ca1c5c38b0ea6 0x1dec05f8845015a 0xe2e229838b0ece) (w 0x3406b845b044e 0x1d5a113c883028a 0x68c45d81811166 0x3a43c1439b84a6))) (q (q (w 0x1d9c05f838307cb 0x220c22d838b044e 0x35c15d8145001a 0x1a7c2f98538844f) (w 0x208c24986950fb6 0x1bd21c1c55b0d3a 0xe0c3b3438b817a 0x70e15d81450386)) (q (w 0x1d7406b88ad0ecd 0x5140e1845b044e 0x68e0d1880c8387 0x30c5e583830f75) (w 0x124421081a30e66 0x68e2ad869d1046 0x156c34f85f30735 0x89c0d182ba8707)))) (q (q (q (w 0x68e00680d70386 0xe0c3dd83e51795 0x70c05f81a308b6 0x89c06b82bb001a) (w 0x8fc16e830a8347 0x2ec05582490d1a 0x1d4c37a8a710d76 0x53409d8145001a)) (q (w 0xaec0d1814b0282 0x237c4228a38828b 0x5040a280d7017a 0x35e00682bb0346) (w 0xb4371414589ae 0x31c40a2800d01b2 0x68e0a2811081b3 0x36606c80f7005a))) (q (q (w 0x51400681cb0221 0x21d41a585cc8223 0x20b433a86ad0926 0x1d443a3845b0f16) (w 0x35c26a85550e76 0x3660a2811101b2 0x2542088c5a105e1 0x62462686d9056a)) (q (w 0xe8444041c39806 0x2534180857b0a46 0x16842b481891582 0x70c0064227801a) (w 0xd743b8424981b2 0x3f41a884928577 0x116c1f485e90cea 0x1dea178c0cd01ae))))) (q (q (q (q (w 0xce12d82f10066 0x924019835d0ea5 0xce06c800d0222 0x3014088cc030dc5) (w 0x9260a280d9001a 0x334113871d0f75 0x1d72113c00d180a 0xcc1248227180a)) (q (w 0xce06c800d028a 0x340d181450575 0x89e26b875c81b3 0x92c2dd88590629) (w 0x70c09d84d518e2 0x36400680d70066 0x3dc602802c8387 0x36600680d90386))) (q (q (w 0x340d181450221 0x44601980d9029a 0xe1c198889d1059 0x113450681e50a42) (w 0x15543a886f308b6 0x72c28084a917da 0x51c06b84d5001a 0x44401980d918da)) (q (w 0xce0068111180a 0x12b206cc4d70ee1 0x9bc00280090646 0x269c1bf83a30016) (w 0x92c2dd80b10a76 0x135c3dd40b18a02 0x51626b87468223 0x74a0e1c4d70dc5)))) (q (q (q (w 0xab44438bb7034a 0x340d18189175e 0x1b9c01980d709aa 0x36019800d07c6) (w 0x1d6c58f888918ed 0x1e9c010872d18c6 0x2e743924033801a 0x1d845f9826e81af)) (q (w 0x2a5463882b902c2 0x1404530856b0a8a 0x68e01985b9087e 0x1d4c3b88c5b0db1) (w 0x68c15a80b70e4a 0x140449385b9152a 0x78c5bf41a38066 0xeb4251826f0782))) (q (q (w 0x1be4416822508a6 0x4ec31c85e10fee 0x156c3b5869f0d2a 0x16e454a828f05a6) (w 0x10fc2808a610ad6 0x92619288c28397 0x249c4d981cb18d9 0xeb20e5c1a30066)) (q (w 0x1be43b582250276 0x1a7c31c85b905a6 0xcdc46142bb8ab6 0x1c8c3ae86d705e3) (w 0x156c34e864d0576 0x2dc4bb832504de 0x249c0d181cb1012 0x2a54530828f0ad6)))))) (q (q (q (q (q (w 0x1404019843f0b72 0x68e00681fa8067 0x1b8405e8c3910d5 0x8458f872d016e) (w 0x3fa010c1a3001a 0x156c34f85f3027e 0x16e421f80d68397 0xeec2aa8b9a83f7)) (q (w 0xae43b0832b04de 0x151455d85010b72 0xaee21f8a630ad6 0xcdc02c8a2503c5) (w 0x22e40fd82bb0e7a 0x1a7c34e85e10c9a 0x16e421f815b0ab6 0x9220fdc9270042))) (q (q (w 0x1b644bb8249866e 0x140455d80d7056a 0x2dc2ad869d0c9a 0x842dc843f03f6) (w 0xaec3b840d7924e 0x27d20fdc02101ae 0x287411c81fb056a 0x10fc01980d70ee2)) (q (w 0x1ada06bc0210b72 0xd5c5f9805502be 0xcdc0f1832504de 0x16e439786d30e42) (w 0x7ee21f8a630ad6 0x1d8215dc15f1109 0x55437f43019896 0x92402c8bf30396)))) (q (q (q (w 0x7ec45c830104de 0x2aec53185450ad6 0x1a742f0864d0a02 0x10fc0ad855b0d3e) (w 0x7ee06b89270042 0x314429382130a7d 0x2d445408993177a 0x2fcc15d83568617)) (q (w 0x72a15dc6e3066e 0xaec12486ff00b2 0xcbc13783bb0616 0x298c2b58977064a) (w 0x1a7432685011576 0x7ec05e80b70ab6 0x10fc019892701ae 0x2aa2019c0210b72))) (q (q (w 0xf3446740d7816a 0x7ee05f86a08397 0x334169894315d1 0x1a543fb869f0c5a) (w 0x2e1405686a28493 0xbcc5ea42bb817e 0x2bac0cf42bb8576 0x16e4570419f866e)) (q (w 0x1b8460187448617 0xc2c00680330aaa 0x6545e743158066 0xcdc2f985dd169e) (w 0x2ce441a855b0d3e 0x15543a281890c5e 0xd2e00685770ede 0x7cc3ad83371585))))) (q (q (q (q (w 0x7ce00685550e8a 0x1ec412482bb0eb5 0x156c2aa874503e6 0xc2c26b800d0696) (w 0xca0f9c033062a 0x340f987a70616 0x7ce1698b468067 0x68a124c8eb0ba9)) (q (w 0x860198021180a 0x2120d1c32f0965 0x2fba006c033001a 0x12a426f85011862) (w 0x3401988870b72 0x6440d1400d8042 0x10fc0068aba8067 0x16ec3bb400d8042))) (q (q (w 0x19fc0cf40218b66 0x77430c40858fb6 0xb3c41e419f845a 0x1ce416987228347) (w 0xc562ab87c08577 0x1d221a5c5530f81 0x2fc3a443518aaa 0x3b407a86570aaa)) (q (w 0x25421aec79d0ebe 0x258c0c68551057e 0x1d242b483cb04a6 0x1f142a985550f82) (w 0xafe3ce875f06ba 0x1f142008ad90629 0x1d24517879c86bb 0x1d7c15f87bd06ba)))) (q (q (q (w 0x1ef215fc7c50f3a 0xffc1fa435d8aa6 0x1f5c1a843838796 0x135c25f438781ce) (w 0x94c1a8439b89ea 0xe6c0ca83ad84f6 0x23a4398439b81ce 0xe6c3d983ad035a)) (q (w 0x163435686970d02 0x39c27a83870596 0xe1e59487bd0ebe 0x1e7421f83ff0939) (w 0x25ba1cdc3bb0b72 0x138426543ad8a3e 0xe0c57e883e87cf 0xd2c3de85570e92))) (q (q (w 0xd2e3ce839b0f82 0x2bf452b832f0cad 0x10141e5894b0706 0x1f041ae840516f6) (w 0xd2e1a5875f0f3a 0x3d407687010cad 0xd2c3af879d1296 0xd7613783e08697)) (q (w 0x11bc1a5439b8796 0x3cc13c434b8f3a 0x23d220ac58d0596 0x13d420a441d89e2) (w 0x261c5ec8772882b 0x16420a86b10be6 0x94c3ce841d0e62 0x1cc460287b2883b)))))))) (q (q (q (q (q (q (q (w 0x1052251c4dd09ae 0x128c2ad86950fee 0x10743de85530f82 0x1b943d482530f3a) (w 0xe1c1a58351082b 0xd463af879d057e 0xf2c20080f307f1 0x3cc36d441d8f7a)) (q (w 0x16cc3f644ab88a6 0x2a742108812897f 0x1d2418a84f5158a 0xe7c52843158956) (w 0x79c32b82430756 0x96412b800f0082 0x3cc171898504fa 0x52c0a686c50ee6))) (q (q (w 0x1ef420e83150276 0xd2c3d4841506a2 0x1e7415f83870dca 0x16fc3d7400f8ebe) (w 0xafe2ab87368487 0x7a206bc0d707c1 0x53c2494315848e 0xfe423f83488697)) (q (w 0xfcc497890086a3 0x1334267827b0a3e 0x132c02081b6870f 0xa9451943f3899a) (w 0xa964ac893312d2 0x10562b5843514c5 0xd6220ec00d0ed9 0x193407e8435946a)))) (q (q (q (w 0x12ae34f869d0be6 0xb4c18181f30c61 0xbee10f82fa89d3 0x1612278c04104fd) (w 0x299227cc5090572 0x308c186450982c2 0x14c61d4853e8a37 0x7fe25781ff1745)) (q (w 0x14e61cf80090691 0x72a2bdc46b15dd 0xcfc26541cb8872 0x3b418e458b8a52) (w 0xa7c2d445c781ea 0x28ea2d4c14d0452 0x155c3e445dd85a6 0x404095854e8bc3))) (q (q (w 0x406073827d039e 0x17c5ac804307de 0x9ec12b812d1096 0x2ad2021c0e704fa) (w 0xd2418f810100c6 0x212c12c83ef074e 0x39c13d825704fa 0x12a41f340438086)) (q (w 0x4ae15c82dc8203 0x93c2dd8313127a 0x296c0208b2a825b 0x9bc21e83e08083) (w 0xf9e211835e839f 0xfd21f7c20904d5 0x19622a7c31f0642 0x13743368693180a))))) (q (q (q (q (w 0x156c2a986dd09ae 0x154c33646078aaa 0x1a0642d83028caf 0x195234bc4e10961) (w 0x117c3e746b58292 0x1b36549895c8d8b 0x1b9e23e847716fd 0x293a37cc00d0e85)) (q (w 0x1644ea470d89d6 0x1cce2808a7a8e53 0x134a0f7c1ef140d 0x100c1e580e706a2) (w 0xe5c19a835281cf 0x1c7e2b4871e86a3 0x17260cc83370b91 0xd223abc4531495))) (q (q (w 0x17044b54761873e 0x1e2e51587b48f07 0x16323f1c5530f1d 0x11b44a542d785ae) (w 0x170e2e189188fcf 0x12823f6c3810941 0x3cc3f247f98866 0x201e07983fc8fcb)) (q (w 0xf82388c7110b1d 0x195c3c7480987fe 0x20ce2048a5e8caf 0x2bfa1b6c40d06d9) (w 0x119457f484188d6 0x21160d581d09087 0xc8a429c5530dd5 0xfdc57f80db016a)))) (q (q (q (w 0x19522a5c54b0806 0x1240424655829e 0x6243a84085809e 0x216e2048b1290b3) (w 0x19cc4b6818d1779 0x2b8c3b38923015a 0x10043d284db066e 0x2884044485d8e72)) (q (w 0x217e0ca81b50ece 0x8c2440c3e504f5 0x1d9c04485e90fb6 0x1643d8885f1102) (w 0x14bc53f42318e72 0x8c426a8561151a 0xf7413087070ce6 0x5dc05e80ad017e))) (q (q (w 0x10043d284090f62 0x116419982e88463 0xed4214849484c3 0x217411887ba90bf) (w 0x16432f42318dda 0x217619f83ac8cbf 0x2164131823114d9 0x8c63e587511646)) (q (w 0x247a42cc85b0f61 0x202c2b14881827e 0xa6c30e480b8812 0x29b43e54883829a) (w 0x31a42ae84ac913b 0x3122456c98f061a 0x220c38387cd1196 0xf94456877b1102)))))) (q (q (q (q (q (w 0x29fc3dd8afb0ece 0x77c0fa820103fa 0x8c1ed83dd0326 0x202c3d8825b02ee) (w 0x1bb402c84010f4a 0x140c25640238e72 0x22720fec4eb03eb 0x2672011c7cb0046)) (q (w 0xf5c32a420188f2 0x2c8c01143d7876e 0xecc40840238f96 0x3c4339465588b2) (w 0x2414587480b81d6 0x8e3e582310046 0x1ce2118c18b0ce5 0x44426e84a90b96))) (q (q (w 0x8c439c467389aa 0x2262118c4dd0ce6 0x156c26e87390312 0xb745b346738046) (w 0x4fc307877b0392 0x19cc435869f0276 0x8c402c802302ee 0x2b413187390e0e)) (q (w 0x8c0c4818d017a 0x8c601186ed1132 0x8c11885551075 0x19ce2a987cc8463) (w 0x174241dc059142d 0x220e024804f0136 0xbe024802f01f9 0x26244cc33f1241)))) (q (q (q (w 0x3042094c0930252 0x34339489d887a 0x8e01182310f4a 0xc22118c3750651) (w 0x26720a1c2a10286 0x12a434b467388ca 0x22b623c826e8d2f 0x22c60a0805910fd)) (q (w 0x19ca459c5ad1381 0x10cc1ff802515da 0xdac22848b987a2 0x116c409445186c2) (w 0xe841c08b7e9187 0xef45bf48cf882e 0x36c36e43bd8786 0x2a1c3a748dd81ca))) (q (q (w 0xedc46c8c4e91c3 0x23ae00180c091b3 0xf82481c40118ad 0x2dfa48cc715115a) (w 0x252a48fc3bb0782 0x154c3a7492181e6 0x24be079873a9247 0x85a498c94f14ed)) (q (w 0x11fc45642178902 0x245e48b858c915b 0x2dfa49ec7830e99 0x8e415349418216) (w 0x154c49e42a79266 0x252637c89229287 0x256611c86991845 0x2bfc57985031839))))) (q (q (q (q (w 0x23740c986dd096a 0x100c06b80b50152 0x106c2a840d78796 0xf2c04f80a307ee) (w 0x140c5a140a38952 0x21745bf841b84de 0x172c5e686dd0146 0x51426e84a90e42)) (q (w 0x2d6c491496389aa 0x135c4c2c3dd12d3 0x504435496392c6 0x261625b8984930f) (w 0x2614051826f12d1 0x1b74051c85d096e 0x12a426f85cb179a 0x1ff62a987fc8b97))) (q (q (w 0xd5a051c4df0145 0x183c32681c5111e 0x1642ad869f0d3a 0x2d4c52d81950662) (w 0x137c25484b70ea2 0x25a625b8968911f 0x18fc0f689af0c25 0x71c0e2873b05ae)) (q (w 0x6540da8513067a 0x13f44a984cb0726 0xa41a2805906ae 0x25a4192832f0dba) (w 0x1a7430787f70c9a 0x1d242ad869f0d2a 0x137c25484b707c6 0x172c390888f0146)))) (q (q (q (w 0x28dc1b7402992c6 0xcbc13788dd0152 0x141406b40a38796 0x28a06bc4df1686) (w 0xa436a80d70806 0xa626f885d0b96 0x1cf2051c6e707ed 0x1ae404781691112)) (q (w 0x5dc56a81c500ae 0x7fc2578c3b0332 0x2d8c198803b0e76 0x28fc1fd84d30a96) (w 0x1c84014874712c6 0x237405187510ffa 0xf2c1958403065e 0xd5a06bc26f08f2))) (q (q (w 0x156c34e864d1496 0x16419289630796 0x1b54137872108f2 0x10ec491416981ae) (w 0x1d1443581410de6 0x1b54137816907fe 0xd2206bc72101ae 0x1b720b4ca55157e)) (q (w 0x2aac39d41ff81d6 0x27fa16bc0c30b8e 0xd5c19882d708fe 0x1a7c34e862d0c9a) (w 0x100c36a80590ab6 0xc94014874712c6 0xcf606b8721065e 0xd5c19882d707f5))))))) (q (q (q (q (q (q (w 0x1a7c34e862d0c9a 0x16419289630ab6 0xcbc014874708fe 0xb5e19e80d70e42) (w 0xb5c36a88dd15e5 0xcbc1e580d7067a 0x160c0a38bb281af 0x1c542b586f30e8a)) (q (w 0x248c4b180b30616 0x10c5b742d785a6 0x134c1c480e704a2 0x1d42021c4030796) (w 0xcac20180a305ae 0x10c39d826f0796 0xa419780d711ba 0x1cf405889228087))) (q (q (w 0x1ff406b84030086 0xf2c20188dd15e6 0x1242e84043865e 0x8cc24a40a3809e) (w 0x13544b781448163 0x39e05a88dc81af 0xe7c37c88cf07f6 0x9460a080b0828b)) (q (w 0x94436a84030289 0x113421f86f30e8a 0xec41d1839f01ae 0x35e38a86f90842) (w 0x51652d80411201 0x248a128c7e90fb1 0x158c3a640d781ae 0x1d1424c849b01ae)))) (q (q (q (w 0xe8c1cf825085af 0xcf626d89d684a3 0xe2606b896b0e99 0xe4e20083cb07e9) (w 0x1cec1b885051685 0x1d1c3bf833c86e3 0x1c8447980c306e2 0x19dc324867d0be6)) (q (w 0x21f219ec14d092a 0x53424a8675010a 0x3a40c58322810b 0x2d8425684b5170a) (w 0x1cec5c98533177a 0xe241ec833d0aba 0x1d3449e873d05ae 0xcf61d8842101ae))) (q (q (w 0x4761d2811d08a1 0x106409c808d0265 0xb2c08e8b7f0792 0x169c3a8845b0b1e) (w 0xe0446788f30186 0x17cc1c484870aee 0x125433a87f70cfa 0xb5c0a683b10842)) (q (w 0x24f439e874d11c2 0x1dfc042408d81ae 0x159456984d50e8e 0x1cfc19e808d0e42) (w 0x1d3416b84210762 0x21606b893d0e7a 0x21436a8535068d 0x2161c480d70e9a))))) (q (q (q (q (w 0x108422d85d91631 0x1d3416b83b1031e 0xe2406b893d0e7a 0xe7c1c94085810a) (w 0x51c2ee892e811b 0x1b6c37987870186 0x169c3a888e10872 0x2dfc49e873d0712)) (q (w 0xe0446782d7011a 0x2143a180d70e9a 0x23631d8012810b 0x35e2c1852f0b01) (w 0x47623c847f16fd 0x62099c5bb12b1 0x20611b815d0102 0x28720c7c5a51835))) (q (q (w 0x11f44da42378b76 0x137c42e42d78a46 0x29e053858e867b 0x1f921b8c91f0939) (w 0xecc247438982a2 0x21425043a388ba 0xbac4ca4085894a 0x52c35c848101e2)) (q (w 0x3b413d43a58276 0x8dc3a743c984b2 0x21fa1fac421085a 0xfe41fb833108a6) (w 0x11b42d880848833 0x154c48c874e88a3 0x10a24cc3cb0806 0x13040cc872109da)))) (q (q (q (w 0x1f0c014874712c6 0x134c1fd873b0662 0xf2c38a83e10932 0x1d3c4b180e70806) (w 0x100c1e58af30aa6 0x29b43a6404381ce 0xe12021c4030086 0x27c18f40e78176)) (q (w 0xe161c98afd0db6 0x7fa1c9c0290e99 0x112449141ff81e2 0x219a24cca6d0e9a) (w 0x227224cc4990796 0x10e4466449b8b8a 0xfec590834116fe 0xf2c073811d01e2))) (q (q (w 0x1c47544a18932 0x134e4bf88c4894b 0x5040c380c311d9 0x1d344b186d50de6) (w 0x47402184a114da 0x11ac5bf44a18932 0x30c4a5453388ca 0x20c091879e8a6b)) (q (w 0x4f402286b9077a 0x1b540c380fb0276 0x156c34f85f30086 0x48c450413d92c6) (w 0x11402a86b902be 0x2d22091c3ab073e 0x48c07f813b098e 0x4f406183fb0756)))))) (q (q (q (q (q (w 0x1b542ad869f0be6 0x43c3a689630086 0x1d142998a6d16fe 0x43c45c84990942) (w 0x48e25087450086 0x48c3798aff01cd 0x126425087450a66 0x2ee409841238796)) (q (w 0x3c403f823f1786 0xb4c295413d82a2 0x4f609e80e6847f 0xd6c02289dd0d72) (w 0x13f439083530662 0x1d142ad869d0c9a 0x10043a6896307fe 0xef609180430daa))) (q (q (w 0x61c5bc839909a5 0xef437981411316 0x13c19888070e76 0x1d2439f835b06a6) (w 0x1a74411864d0796 0x10c36a89630ab6 0xffc3a284010e9a 0x6b40ea435b8246)) (q (w 0x18ec19441d589ce 0x3fc2498a2d009e 0x1d2439f814116f2 0x1a74411869f0be6) (w 0x10c36a89630ab6 0xffc3a284010e9a 0x4c2194c35b0246 0x3c403f83411282)))) (q (q (q (w 0x1ae40a880e7027a 0x10c36a804500aa 0x3ea09ec3290de6 0x17cc1e5813d086a) (w 0x156c34e864d0d3e 0x1d3402186d512c6 0x3ea09ec1230802 0x1c8402c89d7146a)) (q (w 0x10c36a83cb027a 0x1a74326869f0be6 0x10043a689630ab6 0x114048413d8246) (w 0x30c0ff80fb00da 0x290c18a41ff82a2 0x1b740368a51062b 0xff408381090682))) (q (q (w 0xf2c04181ff0262 0x1a7c2f980430daa 0x10043a689630ab6 0x4c2036c1510246) (w 0x39a083c15103fe 0x2dfc085810700fe 0x17cc02186d500da 0x1d344b1855b0d3e)) (q (w 0xedc35c83b10802 0x48c1ff8745027a 0xd2400f81d480db 0x25c03f80830dba) (w 0x305a083c24d0132 0xd240d684e71696 0x75603f80830dba 0x18543da89b1060d))))) (q (q (q (q (w 0x4540898489053a 0x1cf40ea809300d6 0x1cec403810702ba 0x17444bf809b013a) (w 0xac022804f049a 0x231432987210186 0x262c435818701fe 0x1cfc03686f30282)) (q (w 0x10c36a83cb0e92 0x1a7c2ff85f30c72 0x1a7441186950fee 0x10043a689630ab6) (w 0x1ae41d983b50762 0xffc3a2813d076e 0x2e5c34f406d8246 0x28b438d41078ab6))) (q (q (w 0xd641188356822b 0x10c36386d4827b 0x48c200874d12c6 0x1cfc51680a303ab) (w 0x1d1402186d50e92 0x1b41b9812307fe 0x1d344b1823283ff 0x1c6c118c1230802)) (q (w 0x1d2439f81ff0146 0xffc3a2814103aa 0x7fe02186d50246 0x10c01484a50691) (w 0x48c1b084010e9a 0x31439d8807021e 0xf2c0a081ff030e 0x1d144b180430daa)))) (q (q (q (w 0x48c200874d07fe 0x10041c9402980da 0xc5404a41ff8246 0x1fc0988109078a) (w 0x39c0a8807501e2 0xa603680290de6 0x1ae40a5805503a9 0x1d1402186d50052)) (q (w 0x1c22014c12307fe 0xb844c0855307ea 0x1b63a4873f0596 0x574216812d0e9d) (w 0x39c03f8094825b 0x4b4379807503ab 0x7ba096c24f02ba 0x225c4c08591041e))) (q (q (w 0x1cf4169823f0c4a 0x1d2439f873b025a 0x1a7c31c84530daa 0x1d342ad86950fee) (w 0x194c01e412d86e6 0x21cc2a9852b0e12 0x156c34a87f71302 0x1854384403d891a)) (q (w 0x12b20f7c653053e 0x141c276826f18d2 0x27bc39085530e9e 0x194c50381ef0612) (w 0x11fc23c869f0c72 0x1ae41d8812d091a 0x1a543fb89d10d12 0xf416a82cb0ab6))))))))) (q (q (q (q (q (q (q (q (w 0x8c408e83730766 0x258c014845307e2 0x10043a683ff0e8a 0x1d2402186d50246) (w 0xe3a01ec73d0e7e 0x1d3c03a850707ba 0x10844c584230de6 0x15f410e8c5083df)) (q (w 0x16ec2838a1d0a7e 0xf4127806d1246 0x1084246812d03de 0x1fdc36a86890d72) (w 0xfc4118855b0d2a 0x1d344b1804308a6 0xa408e83730802 0xffc3a283b30762))) (q (q (w 0x113c379403d8246 0x5340a0874f0e7a 0x1b5401e84910aa6 0x1d341ff87450086) (w 0x8c422981230802 0x75201ec029023a 0x1bcc03a83c5049e 0x4ec0a681410e7a)) (q (w 0x1ae408e803d0926 0xa422982310d12 0x1b5409183ff0e8a 0xffc22840298086) (w 0x39a01ec0290ea2 0x4ec01e8745074a 0xa43a880430daa 0xf43a281410de6)))) (q (q (q (w 0xf602186d50276 0x25f42cb84770a19 0x16942be82b905be 0x10b43a785691002) (w 0x108401487510086 0x154469406d8de6 0x1ae41d883310daa 0x214061849d02de)) (q (w 0x257c23685b10706 0x1d4402183cb07fe 0xf449e89630052 0x1b45458922807b) (w 0x1d4449e803d0e8a 0x219a01ec4210052 0xf2c21086e70802 0xe3a036c0290ea2))) (q (q (w 0x21603a826f0a06 0x124c34483b10d72 0x258c2ad869d1046 0x10b4379806d0e9a) (w 0x53423b847d08a6 0x11b43a2803d0e7a 0x108401487510dce 0x1fd2036c0430daa)) (q (w 0x1b43a7811d8b42 0x1b601487510dce 0x1d42091c5690409 0x4b63a78029023a) (w 0xf2c20080250709 0xffc2d6837083ab 0x1b421080290ea2 0x1d401d809283df))))) (q (q (q (q (w 0x1ae412683fd078a 0x313c39080c3008a 0x39c43581870d8e 0x17cc21686f3029a) (w 0x7bc3a2855b0d3e 0x10c36a83cb06ca 0x258c01e873d025a 0x108403681d50e9a)) (q (w 0x24e0b2849e807b 0x2dfa096c5a10245 0x3c41fe83410396 0x1b401e83cb01ce) (w 0x2c6a01ec0290ea2 0x4b43a740e781e2 0xa43a88745085a 0xf4379842100da))) (q (q (w 0x10c01e88b880db 0xf603681ef00da 0x1d34036c4011009 0xc1a0b2c0290ea2) (w 0x7dc42341ef85a6 0x299c1fc42058502 0x235c07d420f95e6 0xcb4038838e81f7)) (q (w 0x8761ea886c80e3 0xf3413781f50011 0xfc13f82870aa2 0x7a412984c91202) (w 0x147c25489f114ea 0x6d40c8865683eb 0x12c4478831c8463 0x14bc2b082308467)))) (q (q (q (w 0x133c0da82330a02 0x12b425480ad03ea 0x133c0da823313b6 0x7d605684a903ea) (w 0x6d418f81910465 0x2b425484cd0996 0x5b430341f583ea 0x1642b0878f09ba)) (q (w 0x132c350852f032a 0xc7c05b84ad12a6 0x6240c889db0cb2 0x12a4056823302ee) (w 0x137456688e882db 0xd144e1423180b2 0x12a40fa816d0467 0x7d60c6851082db))) (q (q (w 0xae616d86710c45 0x12b20b6c4df02d9 0x155c3d1431584de 0x10cc21e8b8e8653) (w 0xd6e12b884a865b 0x50a0fdc0ad03f5 0x5bc2bd41438456 0xad42de891286e3)) (q (w 0x11c2e8438582c2 0x168c09143939042 0x10cc21e80e28247 0x42608481348733) (w 0x248209ac5af144d 0xb8442843a588de 0x7ee05b81fa877b 0xeb21eac5a113cd)))))) (q (q (q (q (q (w 0xf4442143ad89be 0x94623e825087a3 0x103a15cc2e10571 0x136c17842e18b76) (w 0xfc627a87f285e3 0xa92154c5bb0551 0xccc32a42a58b8a 0xfe626d883a87eb)) (q (w 0x16121fdc22b11a9 0xddc384440f92ee 0xb6616c83ee86ef 0xf5a1f7c14b11b1) (w 0x135c3dc43d7829e 0x7ce0f987cc8867 0x10d62d6856f1351 0x1332227c2ef12e1))) (q (q (w 0x84e2a288a30426 0x1cda228c4d70dfd 0x117c053448d89ba 0xb1a24cc68f06be) (w 0x25fc55642c783be 0x1e4285838e893b 0x131e2ab87b88943 0xeb2264c9751299)) (q (w 0x12a40fe80090686 0xeb62368afe8687 0x2b5a265c5b91529 0x133e09f82d313fa) (w 0x134e23787ed1269 0x2144273cb9103d1 0x95c273450b98d2 0x95c28544e78a9a)))) (q (q (q (w 0x3439b450b84f2 0x14ce23487f88a23 0x4f22a5c3a50ec9 0x90c4ad426984d2) (w 0x74a121c4870812 0x15760c4862f106a 0x15862aa81890e9d 0x20a21c3c1ad070d)) (q (w 0x15ee2f485f30cfa 0x28f216fc50505bd 0x232c2b1458f9202 0x169c28e89308ac7) (w 0x15bc23d85988b2f 0x168e2e08ab68b33 0xfca2d8c92b1175 0xd442245cb89be))) (q (q (w 0x61a1dec3bd0cda 0x18e45bb85d5018a 0x156c34f85f31042 0x12c11645d9827e) (w 0x7742ea86190d8e 0x18b40f782d90c2a 0xa7406480c50c72 0x8fc083869f0526)) (q (w 0x3242ec814d0ab6 0x12e133816b020e 0x3fa083c0590fa9 0x15f2116c0f9101e) (w 0x1c2c23b87150a1a 0x15a45458043031e 0x1d3c01487510b4a 0xf8c4a4418f9286))))) (q (q (q (q (w 0xa4e0cc8916847f 0x1e2214ec2951475 0x15640b2450d848e 0x216c5ec874482cb) (w 0x1642ac893d0e7a 0x18dc41188288ad3 0x5ec2d4457d8c62 0xa8421685ce82f7)) (q (w 0xb4c18b45a5828e 0x173e44881448b53 0x2c722ecc14d0459 0xd7c2ec87210446) (w 0x17cc41184930766 0x1ac435784230852 0x29dc2898a091026 0x260c22d873b09ca))) (q (q (w 0x1d243a187170ea2 0x1b540a688e10e7e 0x24f439e885b0e8a 0x21fa0b2c1650ab2) (w 0x592111c3b30666 0x207a0b2cb230952 0x17a42b445d988aa 0x116c36a872114de)) (q (w 0x1bca2b4c85b0e8a 0x6ac21686dd0156 0xb2c13d832f01aa 0x2d8428584e71726) (w 0x238442d874517ae 0x1ae412685da8a17 0x204436e83b70316 0x142c06180ef01d2)))) (q (q (q (w 0x13ac42d874508b6 0x1d440dc873b0ad2 0x1b540a6877f14fa 0x1cf442d87451646) (w 0x5943a38559127a 0x3a4200874281d3 0x1cc48440e994da 0x127e1e3849e82cb)) (q (w 0x1672021c0431291 0x25243a6450b98a2 0x7fe0ff856981d2 0x15a22edc3b30925) (w 0x10c3a640298052 0x2522021c6d501d2 0x1a744118491007a 0x3a43a684d70ab6))) (q (q (w 0x4b416b8714807b 0x1d443a185530e9e 0x53401e84530052 0x1d1402180e90e9a) (w 0x1d3411f81ff0e8e 0x10fc091403d81d2 0x82410684c28087 0x11b402189228247)) (q (w 0x1d3401e80290ea2 0x654285402981d2 0xf625e84c10a26 0x3a43a680291291) (w 0x3a411f874c8053 0x10c0c787428087 0x772014c0290e7a 0xdc0de404385a2))))))) (q (q (q (q (q (q (w 0x24e220809281d3 0xa320c7c3ab0e95 0x12a42e541bd8ae6 0x238c4cc41dd8a3a) (w 0xa20ffc225049e 0xad4014423f8ce2 0xad62ab8028851b 0xb46233847113e5)) (q (w 0xef2149c2d30525 0x20d405f85b1015a 0x2b44ef43bd8c5e 0xef456187648883) (w 0x10cc05b86eb0ac2 0xef600687b9066e 0x119e1de84e30ab9 0x3423381af0881))) (q (q (w 0xae44b641af877a 0x221dec7650882 0x1102233c3d11082 0x1c12261c3cb1562) (w 0x1bac3d780bd130e 0x130e39b84c3016e 0x1ebc0a080cd0e51 0x2dc375848d0e6e)) (q (w 0xbf43ff82a4891b 0x130c3d1848d090e 0x2f438243bd877a 0x137c53a43bd877a) (w 0x2544597448d8952 0x142e2dc88568987 0x15761e28507071d 0xa223ec47d1321)))) (q (q (q (w 0x39451b456182da 0xa9e15388a68ad3 0xa22d8c5570485 0xd413e45cb8aaa) (w 0x2f401445ff806e 0x186651180288c0f 0x6be3d181af0779 0x1eba1dec0b70dd5)) (q (w 0x343cd46238aa6 0x18be00687988c4b 0x1d6a31dc8fd0051 0x18ea31fc9390812) (w 0x100449c463b964a 0x1c5c46187668cab 0x1d4c20686d7029a 0x18fc53b85131272))) (q (q (w 0x19543ac84e10952 0xe2a32bc4e10c52 0x2c943b28657085a 0x185a1c5c63b0c7e) (w 0x12640bc84f7167a 0xed442687f70c6e 0x17ac2f485f10af6 0x1640a680ff188a)) (q (w 0x1afc301417988b6 0x8cc3d14499967a 0x1c1405589db02f2 0x144c25b80591102) (w 0x1c5c3e687c10f22 0x14bc25684af02ee 0x13842548a77125a 0x5e639b816d0052))))) (q (q (q (q (w 0x5e438c84e7070d 0x13844f883470dd6 0x5b415a41798952 0x87610e800a8467) (w 0x1baa0bcc23302f1 0x2a1c0bc4233868e 0x12fc48341798716 0x1e0c0bc816d0052)) (q (w 0x90c3d741798716 0x2a1c1c3c5570487 0x5e41c5816d0052 0x5e65aa839282db) (w 0x234a1c5c29f0c2d 0x1064061865f0eae 0x14744a7441980b2 0x15450244b78e2e))) (q (q (w 0x147c19f84d089cf 0x13de272862889a3 0xf82301c3dd1271 0x1a5a31dc3cb0802) (w 0x2572301c0230c06 0x7c4184463f819a 0x17c435286370af2 0xa720f8c29f0bd6)) (q (w 0x1fdc56b429d859a 0x195e0ae8136853f 0x2b3a32fc91d0dc1 0x1b4432f45298a52) (w 0x1b4427b86d88cbf 0x1c5c1f586028ce3 0x197c0b686df0952 0x101c1f5c6d10ce2)))) (q (q (q (w 0x22bc20d8b3e880f 0x29d429081e904aa 0x12a4546833d0052 0xfac32f84070aae) (w 0x97c2c143eb89ca 0x15ac21b83cd154e 0xfac59286ea84bf 0x133a1f5c4e1068e)) (q (w 0x1419044078542 0x197e5d2873689c3 0xd0a2efc3e90bbd 0x1db21a1c51f04de) (w 0x1c92203c6fb080e 0xa8437d465f8cbe 0x7e403e46718eda 0x229203ec0970122))) (q (q (w 0x251454f41f9827e 0x1ab4316887504e2 0x3341698ad70d62 0x1f8234bc16d07d6) (w 0x12dc30146ad82ea 0x12de0b682cb05a6 0x163c034839f1229 0x2fc0808b8907e6)) (q (w 0x144c57b813b0952 0xb4c1fd86c30d2e 0x16449685a70c06 0xa407b82670e5a) (w 0x10043cc80cd0ede 0x1024272816d07d6 0xf7409341019272 0x24e40148101024f)))))) (q (q (q (q (q (w 0xfa4301410189ee 0x49c49c43e98b2e 0xa240de41278052 0xaf40f483cd04aa) (w 0x2a3438785210686 0x99c20084a9091a 0x40449c802902da 0x7f20dec12709ca)) (q (w 0xa1445789a1024a 0x148417d82bd04aa 0x1db42548a8d067a 0xa409d814d184a) (w 0x99c1f582cb0202 0x1db21a1c60302da 0xfce27b89390802 0x8741fdc00909c1))) (q (q (w 0x54446b80fe843b 0xf3410e81fd024a 0xd0c1f584a9154e 0x95427b81271372) (w 0xa1414382810052 0x2b5c35885f3037a 0x99c289851f05f6 0xfcc27b81bd02da)) (q (w 0x40454689b90c06 0xb2c4dc8603184a 0x4041f5816d037a 0xfac5a3816c824b) (w 0x6f416583e8837b 0x237c47985e909ca 0x33408084f7024a 0x12da0fec16d07d6)))) (q (q (q (w 0x16d430181bd0b4e 0x5b41f581010fb6 0x18fa0dec4f70e4a 0x5b41f581bd0bd2) (w 0x49437884f70e4a 0x11542128860837b 0x6f60fe81bc843b 0x12fc30184070f45)) (q (w 0x6f454685130b9e 0x13dc08083eb02da 0x49c49c8401024a 0x185406482488203) (w 0x49e31c87aa824b 0xa9a0dec5191029 0x2cca0a9c1530b82 0x195419441fd832a))) (q (q (w 0x1cda140c101150e 0x1de42e08beb1312 0x90c4dc86030e3a 0xfac14080cd150e) (w 0x406080855702da 0x3ae1e980eb07ed 0x2ea20b6c2d315f1 0xb340214281827e)) (q (w 0xa162ab88368087 0x251a143c50d14a1 0xa2153c6b711ae 0x11dc5c742b38566) (w 0xa0e141857485f7 0x1b4a194c32d06b9 0x1cd21a1c8370112 0x14421aec7830aa6))))) (q (q (q (q (w 0xfa639583d38aa6 0x1cda1f5c7830e6a 0x1ce41f5835d132e 0xfce4bd802887d7) (w 0xc3e1898485061d 0x172a1fbc33d124d 0x7841434407817a 0x2ac0a883890cb2)) (q (w 0xc1c091861483c3 0x220c0864123862e 0x40c00881e5027a 0x9f409c86150376) (w 0x18f409182cb05aa 0x262c2e98653118a 0x1c9c392814d16f2 0x18e41c8836b0e62))) (q (q (w 0x193434a867f0d3e 0x1cbc2ad869d1046 0x57448542878de2 0xeac15381e1050e) (w 0xcc419f8341073e 0x1a7432680f3100e 0x7861e5847f0ab6 0x1a604b8a5100d1)) (q (w 0x3dc1a0839f02ba 0x14e2143c24f031e 0x4dc04b8479078a 0xd2401c803f02ba) (w 0x63c153824f050e 0x156c34e864d0662 0x9cc3ba85108683 0x1a7441185870e56)))) (q (q (q (w 0x28c56543898ab6 0x1c8c0ae85e7012e 0xe43348a2d05c6 0xd0414382cb0692) (w 0x1bc40a0838916f2 0x1a7c31687310e4e 0xa9c127818f1046 0xfac2ad869d0c9a)) (q (w 0xa1e3c187350662 0x23fc04780390ec1 0x1a2039c18f00e6 0x4ba034c18f0ec2) (w 0xf1429c82dd0216 0x1a401c803f012e 0x93c143816300e6 0xcc407b818f054e))) (q (q (w 0x1cd42ad869d0c9a 0xb9c18740698f06 0xcfc57a88ab046e 0xd7439b85110e56) (w 0x1a415382fd02ba 0xcc42ad869d0c9a 0x29a034c7830e6a 0x172a039c6110d16)) (q (w 0x1cd41a2808f907e 0x40439a83e90202 0x4b408e82fa8217 0x1624091412f85ae) (w 0x58e5bc865308c6 0x14440b180bd0de1 0x155425e89bb0052 0x18e419887310e4e)))))))) (q (q (q (q (q (q (w 0x208c34a867f0d3e 0x115c392855b0d3a 0x155401488bf0e72 0x1c94085872f029a) (w 0x1444395873700d2 0x9f40f081e682c7 0x1ce416582bb0186 0x194c0978123030e)) (q (w 0xcc43988727084a 0x1a7c31c810b0e5e 0x1cac39b86950cfe 0x12442108b690a22) (w 0x5340b184930766 0x1c942ad869d1046 0xe9c08441e780d2 0x1d444b8b8f0596))) (q (q (w 0x25c04882250a1a 0x79c37881510876 0x18e4085818f008a 0xcc432682a70d3e) (w 0xec4288872b0e6e 0x208c0a681630926 0x1a4392855b0d3a 0x1a7c2f9814d01fe)) (q (w 0x154c03487250ab6 0x197c14d860680d3 0x142a048c7250aee 0x9bc5a141098782) (w 0x1204514410b8a02 0xb2c3eb82ba82c7 0x1bc4078842d01aa 0x287c22980bd150a)))) (q (q (q (w 0x1b439c810106c2 0xa459486d3029a 0x1cdc15f87830e4a 0x30c415827280db) (w 0x22407c87750e46 0x18d431b85ed1046 0x11643ba40898e56 0x17cc0f8883d0cfa)) (q (w 0x3341668343043a 0xb2c105896d0e46 0x10b404483030612 0x2a1436986f118aa) (w 0x1c9c0488837017a 0x1cac3c187250e62 0xdcc39b80d58052 0x108c2ec406d80da))) (q (q (w 0x82e22c85da83cf 0x1b639b855700d9 0x2e3a10ec2850e6d 0xf2c36d8af308f2) (w 0x1c8c0b68028850b 0x30c07880f3150a 0x1e0c392814d050a 0x2bf454282b482db)) (q (w 0x1b4c0b687390902 0x5b639b821d00da 0x1662142c7d70051 0x22418182cb0b4e) (w 0x244392814d0052 0x155c0e586f10f06 0x4e408d8136850f 0x4342d3828a8237))))) (q (q (q (q (w 0x22418182cb0272 0x2a1405686f1010e 0x120c2ab8029017a 0x1c940a68287171e) (w 0x352043c7830122 0x155c08c849506f6 0x244392814d085a 0x19f42f585fb0f06)) (q (w 0xa405e86f10be6 0x10a443b40898aae 0x155c01480d50fae 0x21c391873904e6) (w 0x22407c80c3019a 0x1e0c392814d0e56 0x21c200816c810f 0x1b439b821d0da6))) (q (q (w 0xdac23b816880db 0x22623f8b8e810f 0x1662048c5a715c9 0x343e040bd85ee) (w 0x5a62dd84f881ab 0x5b619b84d71585 0x61a10ec13f0fdd 0x604014427391be)) (q (w 0x99613280288303 0xa2143c2b10051 0x96c06040b7816e 0x2b605680288183) (w 0xa205fc0bf0051 0x954014425384a6 0xa2e155802884ab 0xa2153c2ad0051)))) (q (q (q (w 0x63401441898312 0x6460c88028831b 0xa20c9c25b0325 0xb04014426384c6) (w 0xab645d80288557 0xa2158c2bd0051 0x221c01442b592ca 0xaf617a80288577)) (q (w 0xb2215fc90f0051 0x271c01442c184b6 0xb3645f80288593 0xa217aca390051) (w 0x20fc01442fb888e 0xd0e5cc80288683 0xa2162c25b0589 0x23e40144345965a))) (q (q (w 0xdee5d7802886bb 0xa21c4c9550051 0x96c016439193d2 0xc0612d8300805b) (w 0xa21d5c40f0051 0x264c01440338066 0xa96152802887d7 0xa2207c25b0e19)) (q (w 0x96c57644238946 0xae615c8028888f 0xa21c2c3850051 0x7ec01441f583ea) (w 0x96e12d84a483f7 0xa21dec3bd0051 0x130c01441af835e 0x1106220802888ab)))))) (q (q (q (q (q (w 0xa2231c48d0051 0x1984014425f84be 0x7760ee879a8053 0x253223bc0550ddd) (w 0x1e8a241c4eb1676 0x12362ab8485950e 0x128e2b882550aa1 0x8fa1cdc3ff0735)) (q (w 0x19fc4cd40818102 0xa5614a838a894b 0xe0620b838101c5 0xdc21c5c1990bc9) (w 0x17b40bc43718b8a 0x5e631886350fb6 0x5e418b88a90f69 0x116c0a38653118a))) (q (q (w 0x174220bc42b084a 0xb3c30980470bc6 0xc5c4548b3d1042 0x51c20b857d0af6) (w 0x2da4503404788b6 0x15ec3fb867d1316 0x2cf445485e90be6 0x12442108ac0882f)) (q (w 0x19f43e58a310f92 0x5e41c985f3082e 0x5e62f1878d0f7a 0x156a1c9c1550889) (w 0x152c3d1441789ae 0x16bc4e444458f5e 0x4ac49944b78496 0x68a095c5bb061e)))) (q (q (q (w 0x51c18b8b3d1152 0x13ac5b685648347 0x12fe3d080f7061f 0x13640ee44c38aaa) (w 0x130c05b41dd8e56 0xe461c88b5c8987 0xf14427847b13e5 0x1db42aa839088f7)) (q (w 0x1b7c435872a8723 0x136409d831289b3 0xb7e2d7853f05be 0x208c23d86890d81) (w 0xc4e22988e90d3a 0xc4c3cc83c105a1 0x1b7c2d782eb0b36 0x1a6c0ff42d18e56))) (q (q (w 0x8e44b381dd0f36 0xb7a0ffc72b0eb2 0x8e636f81ff05a2 0x1b04410805302fd) (w 0x8fc18888b70276 0x17cc30782eb0aaa 0x1aac34f80c9018a 0x1e6c0ee81990ab6)) (q (w 0x8e4289851d0a4a 0x1d641c8872b03fe 0x1b7c3b685af0efa 0x15541a140538986) (w 0x2d720bfc2e50a3a 0x5fe172817f14d6 0x77c2928aa116b9 0x14c3b685af02fe))))) (q (q (q (q (w 0x12dc2aa835c82ff 0x14e3b6805302fe 0x1db402987830f41 0x5fe0b082a480a7) (w 0x7761e783cd07f5 0x13c20ffc62f0c45 0x63425a403f807e 0x14bc2ce42398a0a)) (q (w 0xa9615c827c847f 0x2134089801504b9 0x106c5c740158bf6 0x2da089c92707ee) (w 0x27c2a742d18aaa 0x19cc1e88465004a 0xf2c1fb8113065a 0x4ec24f409f87fe))) (q (q (w 0x1c9216fc0f901f6 0xcb4378837112ba 0x3ec16f83c70126 0x1a7c2f980c307fe) (w 0xb44369809f0ab6 0xca2049c94b08de 0xf2c049846b08ca 0x16b4568409387fe)) (q (w 0x24e04983e8813f 0x22207dc3b70695 0x44c395408988f2 0x2fd40f4411387a6) (w 0x44c058818d0762 0x15ac210888d15ea 0x253434288390a8a 0x1cb445585010266)))) (q (w 0x1cdc14682fd0126 0x1bc40a085550aa6 0x2c6049872d080e 0x1cac09782d715e9) (w 0x4be2a9873707a6 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,25994340335139282386731012),(2,119860593524869),(4,119860593524871),(5,119860593524883),(6,16979533911),(7,7181353014),(8,130868433726703586047631365),(9,12102523335812707876934),(10,126032730542822310992363525),(12,515044718533180521813973803150),(16,141304223694912),(17,17047003262),(18,120960776290437),(20,106114818875444),(22,1139537709519003701),(23,1261029338288168967),(25,129757539770420),(30,7261734054629727131314445500604486),(31,896320791733747847),(32,17114652807),(33,14352044306644888641580),(35,172881056634404904272801227475779668123673),(37,2576165633193640785307732891901977),(41,140202094542912),(45,118757524643975),(52,60150258176829303877337113),(54,1135044006570106920),(56,8707854109071897665669),(57,7748194937405214367504232478244930),(62,515044717463179285298995593348),(64,62871669760841432983281716),(66,66498963796082727922671761),(67,1148544363515281623),(68,1004420928095191080),(70,14648192032383135481926),(71,13355761785),(72,140204444344510),(73,123706333405224),(79,140202833731774),(81,1787965337627672585),(82,1860056471602651158),(83,14094960859603549274190),(86,1204276),(87,139103322169540),(88,869287095179739161),(91,1253428),(92,1585320401322909713),(94,140754602909879),(95,1089588),(96,702645114552483893),(105,5152286701149666038394332898271368),(106,68177841971287),(107,1139548160719028412),(108,1035933475532513344),(110,896316943107244164),(113,1117012568181407864),(115,999917328870793351),(116,1035927981531652233),(117,122060287959187),(125,1585320401457127441),(128,2040039),(131,3579091739244912443417),(132,1139534415682797773),(133,139103724847310),(136,1144040757646008425),(137,981877085864534056),(138,8032705751221024314995692940820509),(141,999903581418209422),(142,17114833101),(145,4505237867623886682807178226927844028261335069),(146,3122248618485311190618611559118967102001831954),(147,1950163646374445088),(148,8228184702363708260488),(149,16980123808),(150,140204712902876),(151,140199007821864),(153,16980123825),(154,17114456257),(158,12102523335812036231172),(161,11806479192864413949969),(162,140203236442318),(169,16711688349),(173,16980385945),(177,140754602877100),(178,7674624745370176069774),(180,139102986444973),(181,1491011),(182,544992185599582233),(185,548888),(186,999917328870719511),(188,540409607172448953590687496436646177644569),(189,2535558721303479567159450054754309),(191,15101075508),(192,95119098552372),(195,544992731664162838),(196,11342749748),(198,11611185204),(199,15436669071),(200,11074052148),(201,774711505958502453),(206,13208337187765825708079),(207,32038674262801896899411984),(208,10847144907794660253702),(209,3568292112821534100119627774984186879459794973),(215,9298122889581065871412),(217,1139534415682830481),(220,38387195238940657437827097),(222,314466089897960461844319952928),(224,140754468700329),(225,1035911485299957784),(229,17114554525),(230,140204712927415),(231,8302016736649415344333),(234,136904097628375),(238,14161658060),(240,35727201298644403928958554322720063513),(241,11364347410012677111861),(243,4612122917624860950560),(244,12483674284),(247,11806488200064608370720),(248,10367633169960086642720),(249,1022615248536987143355796742169),(250,1017926228882333748),(252,38388006751547118584045593),(253,8993013784),(254,1148545463832068135),(255,123159664599136),(256,120411020517526),(258,12819341489),(261,1585320400987480096),(263,8486475169637499846793),(264,1153051262549884977),(265,77078282337941882249027756),(266,1139514613868953628),(267,140202162528413),(270,96725429056282854917644313),(273,31435650401716857225871368),(275,1035927977974374454),(278,123622995624126564679286809),(280,544974042382540825),(281,1135044010865295384),(283,139102986444974),(284,127556503576628),(285,105557411659804),(286,1265581320789745686),(287,9482775009246549098686),(289,138555176222816),(292,122414069709917650558271494),(296,9445881502405955821775),(297,12282388532),(298,12550823988),(301,85772108619829),(303,9335115477817383755828),(304,29319661214925547374821384),(305,12684927028),(306,103366039732276),(308,812120100425360858483253100548),(311,14631420101),(313,58034195270645933792239638),(314,1139541563179540688),(320,702640711069343769),(321,1144052860663316669),(322,104465886789684),(323,106115557072948),(324,124258908332187),(325,103916399468596),(326,139101174472756),(329,38387453524891682856165417),(330,15089999660526313381934),(334,4611978784842451255318),(335,1860056472474886199),(338,869295344537747508),(339,139100906020916),(340,9335115465172194959549),(341,139100905775156),(342,103366375276596),(343,139100905914525),(344,103915527053364),(345,106115556941876),(346,1148524020133707828),(347,1153061709118447799),(348,106115691372596),(349,139100905914420),(350,100617059221556),(351,9445602264931716177972),(352,1135011021691519029),(354,864795044049289269),(355,1135012671898640540),(356,1139516820879081524),(358,140204712845364),(363,140204712845519),(364,1396185707164606511),(365,106115691372716),(366,12953575596),(368,16980123805),(372,28412966809682178847457288),(375,140200551833772),(376,12101528030948404568089),(378,8993013788),(380,3837283093786831036424),(381,139103321694260),(383,1148557008100360349),(384,8707881124071518568501),(389,16980385961),(391,16710811672),(394,1062977070576648398),(395,11806353092076257116189),(397,188022797295683),(398,108311694327940),(399,109411205955716),(400,116008275722372),(401,124804368744580),(412,423386195876323335),(413,1012738319093439244299231444996),(414,15503909071),(416,13355761716),(418,100616455241780),(419,16712007833),(420,126457663250566),(423,83566373601304),(424,13209345994635333984324),(429,860288146155643045),(431,15053020595190753755202),(433,112709740839044),(435,572017632728588375),(436,113809252466820),(438,623997043697225914418342690969),(439,120406322233476),(443,307041169708493862060008423452),(445,103366375317556),(447,1153060607324987597),(448,9150589484786903531640),(449,123709958054086),(450,139103321989172),(451,138555175993397),(452,1013416031312674868),(453,38387195094810625283792928),(457,1153045214564819101),(459,1612345848116158543),(460,1117016417478754424),(461,1013430877068910798),(465,1585336894333091919),(466,15101255863),(469,9445872506202152796212),(470,9408852906269715611783),(471,127008023109777),(476,262472305868950137102397882384),(478,138546787024920),(484,118209782268051),(488,1013430327178879111),(489,92367097618472),(490,140204712624301),(491,3579082717203525869585),(498,1144014920800567422),(499,1010196854899879905402200621122),(501,1153060607593136180),(502,3468379737510031597590),(503,436899745752096785),(504,4095636594410358423596),(505,103366039478324),(506,436896997912608790),(508,10920936392636995239961),(515,1286265),(519,9187496469986557329461),(522,16980386011),(523,25233924199),(524,4381532852078096414519323231780889),(525,127008224428237),(526,1139528366354800704),(529,1139477233359724596),(537,1135033558257049705),(538,140203236532443),(541,139102919516317),(544,138547458703412),(545,1153060607928934588),(546,1134975282261442614),(547,702645114888028213),(551,1153061707239055532),(552,1035913684323213340),(554,1044954423179378740),(561,15503564852),(563,8302007728900404772999),(571,153933574250513),(574,9408956492909435781240),(577,1153060609539473596),(578,136903559970902),(582,136903559659573),(588,1000352270494106844472881258528),(589,1013428677173059744),(590,983009019578930585925012627460),(592,8117504253867792375965),(593,1148542163887808564),(594,15237479035874883067945),(595,139103321718937),(597,7647018130941633363885788957450248),(607,117658012811350),(610,29319919527907518755242016),(611,138553900974133),(612,9445872506200542118052),(613,139104060448956),(615,38387453349227657217417241),(616,1044962121573064870),(617,9445746394417134674080),(620,7895963151856090923040),(627,3579091732647238639633),(628,38386604799000266578067481),(637,2398346971950914707481),(638,12101532530699741241369),(639,213312571277356),(644,139103321989303),(653,1153060605781328060),(660,9445881510652964102334),(661,36573843402994766265679897),(662,1144045712428351662),(664,9445795929614452318384),(665,1153045214363582624),(666,123709958053911),(667,1724939137402593367),(668,1035947775090065607),(686,9335043405928150999180),(687,140754200363233),(688,15503646772),(689,136903694205052),(692,8523368657784918974599),(698,1144052860663316666),(709,9408884439714182652111),(713,1157563659545428159),(716,140754602909886),(719,139103120875677),(721,16711688345),(722,4612122911576070422557),(724,96718751479049958212427805),(725,140204444549313),(728,138555177050165),(731,633900261816956552704962044024),(737,16711950529),(739,968382234062151812),(740,463918594066292758),(742,1540300898059345990),(746,1823994134176776196),(747,1842008532686258180),(749,1585320401457242144),(750,4685765761687045275670),(751,38386973855493774115078169),(752,138555109081141),(754,4685765761687045324832),(755,1396149973036507155),(758,3449113),(760,3514649),(761,3547417),(762,3318043),(763,3350811),(765,3416349),(767,104465886683271),(768,7305658333200229924999),(771,1286196),(773,3449129),(774,3481897),(775,3547433),(778,14905446628856040898589),(779,1842030525603495980),(780,9445872513896452309044),(782,2213847999418753818632),(783,3449141),(785,138553498476640),(786,1139537163924217958),(787,1400689310483095607),(788,16712007873),(790,3547447),(796,3547457),(797,136903963369668),(800,3285317),(802,307041169708493860410606764060),(804,3449161),(805,3481929),(806,3514697),(808,3318109),(809,14942340130748496445506),(811,8191223667918795579534),(812,756685010740740136),(813,864771401797632064),(814,15089828501747556081668),(818,140204713124047),(822,1134987379439861884),(824,7896071240446439505981),(828,140754200363161),(829,963850593599782998),(831,3383655),(832,4685896368825488080928),(833,3481959),(834,140754468438203),(836,1585320401456799761),(838,819735405523927094),(840,9445746397715736682656),(841,1035908187637710950),(844,139101174472878),(848,684627416702812184),(849,1008886589873487968),(850,3416445),(851,139654889193525),(852,38387453479834795660148768),(854,36890438121090861197796418195944579080),(858,11806208974137992618001),(866,1540300898462031959),(870,3800421128087823130646),(877,136904097587350),(896,139103322169477),(904,572008833883758614),(905,1139538264174731440),(908,16711876777),(909,8032705751221024315005588545470493),(911,17114833084),(921,16980435108),(928,1153052362061652173),(938,69521425955105635693084806),(944,126457864577158),(949,4464580475937247166496),(961,2040001),(965,2576128492272046993798201755557932),(967,1116972980930379896),(969,9445746397716005191887),(971,1153060608666992797),(986,14905541226988472623148),(991,140202833838225),(995,1720480069539602523),(999,188023401332823),(1000,626473226892776309469433274421),(1001,1116972980930379829),(1005,3383639),(1006,2810185),(1007,3383607),(1008,18740379517029239962648584),(1009,1116972980930379901),(1011,140202833797270),(1013,140754468946140),(1016,154487692648470),(1019,3383679),(1021,1139547059999326328),(1023,1134995625105686592),(1025,1116981226327769152),(1026,17114800344),(1027,999917328870719671),(1028,1013430876867543236),(1029,1144032512986611838),(1030,140204712886460),(1034,38387453493361538668937248),(1035,77380550740367534090862716),(1036,1153061709118365889),(1037,140200014921878),(1038,139103792021700),(1039,3579091739247999762464),(1040,1261030437799796741),(1041,3514721),(1042,1720444883556900943),(1043,1860056471401144375),(1046,1720444882952658999),(1047,100616454529047),(1048,176475777458214),(1049,17114800353),(1052,140754468700348),(1060,2150098845719447346883892655210500),(1061,105015844151461),(1062,3416373),(1065,138548666638360),(1066,21542936680),(1068,139654687866976),(1069,2040033),(1071,1585335794821341216),(1073,127558517137613),(1074,138548666081304),(1076,1396185707835744294),(1077,66523205206041),(1079,314467903397302783790098489373),(1080,139102718148813),(1082,3449175),(1084,227055460081734),(1085,544988885588189209),(1086,31435650392705809076453384),(1087,31435650401713008331194376),(1090,83572547723273),(1092,38387859353261304466300969),(1093,3514711),(1094,129757540491428),(1097,1589806406750928928),(1098,29319919527907518889558048),(1100,8523409190731657134287),(1101,1153052362061512877),(1102,1153045214162165920),(1103,140204444549335),(1108,11806208965891655467037),(1110,14967038149),(1111,1017933926738911410),(1112,257520848090832964249748480025),(1113,9408884439714115485872),(1114,32947139699609123953328172),(1118,238048428613670),(1120,31435650392705808942235656),(1122,14610298737421724516418),(1123,10920940892388331929625),(1124,1143993478645817425),(1128,140204712902849),(1129,31435023104301719850500104),(1131,92368640614409),(1133,3579082725447983898632),(1135,864776896871931929),(1138,9408979024648782938214),(1139,2629913),(1140,25233924137),(1142,122060287959190),(1143,1116971880478351369),(1144,127558516768901),(1145,1261030437799796758),(1146,16712007895),(1147,19647258394216945212899336),(1149,15200680120022714261529),(1153,16980582615),(1154,141303955308597),(1155,138551350526005),(1158,1157563659410440256),(1160,16711950551),(1162,936844940499099784),(1165,16712007905),(1170,1013430327178879174),(1171,126455112474729),(1172,9150553435095270719608),(1179,9445746394417134690464),(1181,1153060607593398441),(1183,1153027620096893088),(1190,140754468946108),(1193,15503769766),(1195,824256598411124871),(1198,1261043631738003478),(1200,999899734335553686),(1205,2097401),(1208,1153061707239112876),(1209,9298194926832661831741),(1210,138004548583588),(1212,1153061707238981804),(1215,14647012062339038109700),(1216,1720444883154198590),(1217,4685909891719199383577),(1219,544988883977478169),(1221,12987079838376621506589),(1222,17114800360),(1229,13208337187766832390185),(1231,1117015317564457080),(1235,17181941979),(1238,1117010915222388856),(1239,210015244132399),(1243,9445881522746182525024),(1245,108211847831768195266109472),(1246,16711876801),(1247,1135029716073300092),(1250,1860056472005386327),(1255,210015244607582),(1264,8120721449),(1266,968378385771675814),(1271,14905446628855839596585),(1273,981902380337037398),(1274,9445602263833748308143),(1275,257520847020840731086673985561),(1276,1148548762098712766),(1277,9150287690829337731133),(1279,122060220711062),(1280,238046415101960),(1281,194065949990920),(1282,3579091732647238639624),(1285,2398355985746635202568),(1286,9335115471767049961629),(1287,869295345343234198),(1288,140202632290476),(1289,31435023095294520595759112),(1292,1153027620231151761),(1301,122408425186410819356295234),(1302,119688342092277903713206338),(1309,2398355985748178763798),(1312,2941209),(1314,17114833071),(1315,6493974569610130817159),(1318,1396172513696210991),(1325,17114652870),(1326,139104932864215),(1328,1139548160517742812),(1329,139104999973084),(1332,8191327264458147291289),(1335,227056064118871),(1340,4685936918816333946912),(1341,15839584420),(1342,2089209),(1345,118761685827734),(1347,2072825),(1348,8486358058452854882472),(1351,139104932782273),(1355,1261023840260243473),(1356,972895730301067399),(1357,4612122917624860639254),(1359,1540278906014588953),(1362,9445872504002324045969),(1367,10330613578274322178073),(1371,17181909145),(1373,139103322210492),(1374,140754602934447),(1376,17114833116),(1378,16980582569),(1379,9335065933273747423377),(1380,1153061709118496990),(1387,1720444884026400823),(1390,1153060607593291933),(1391,1153051262549876912),(1394,140754602811582),(1395,1139548160517439645),(1396,1697904892972556313),(1397,1540287703248216083),(1401,972895731106570390),(1402,1139532215585407016),(1403,4827787959666002072814074915397640),(1405,463918594066292761),(1406,136904097587335),(1407,999917878962176135),(1408,2040023),(1409,1040453574143393927),(1410,136904768757976),(1411,139103792021668),(1414,7563957791726800871560),(1415,17181909161),(1416,16711950505),(1418,140754602811564),(1419,38387195238940657437827113),(1420,14093884482798926438455),(1423,141304223498304),(1425,2039961),(1427,16980582625),(1429,17114652838),(1438,11806488200064071442464),(1440,981889732597473426),(1441,15839584452),(1461,119305065381912),(1462,136903760986136),(1464,8486204919017993150497),(1465,1134986279256858705),(1467,1000352269719158940293994381341),(1468,1585320400316006429),(1472,1022421581635739802),(1473,139103053660188),(1475,1035947774888738918),(1477,176478529241175),(1482,1148557005885464733),(1487,17114325164),(1488,1071984270166999111),(1494,15089914069593136472110),(1496,2535563670948496279326200072478766),(1498,153934379614233),(1502,12819292332),(1506,981897982155915292),(1513,1008906931979452512),(1518,141302344679488),(1520,9445602264933595562144),(1521,1116993323036344440),(1522,6752210975541687255068),(1527,1044962122311000230),(1528,1117016417612955768),(1529,1139534415548506272),(1531,1148554259388268664),(1532,9150337241971252297848),(1539,170435509936150),(1540,194070715285591),(1541,1135007721545826428),(1545,9150661540731674001528),(1547,8560329682332012560534),(1554,4685909891718998056985),(1563,77380661434360917910806648),(1564,8264843959344669401113),(1568,8191178622027588354190),(1569,3579091732647842676761),(1570,3579091732649453363225),(1572,1153060607593136285),(1575,153935990169617),(1578,702645111263600673),(1579,16980582616),(1582,77379554490089513927573649),(1583,633900261816956547207403905144),(1594,1540300898059345987)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2543894 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x140412fc25f0e65 0x154c39b89270226 0x7ac0f441138aaa 0x48c2c187b50ada) (w 0x6d40d8872f0576 0x1c432986590c02 0x141c04d83b3069a 0x2240008493078a)) (q (w 0x13c46b804908a6 0x201c0798273008a 0x262c57a80ff16f2 0x17cc33f882303c2) (w 0x1a5434e87230c72 0x156c02580690d3e 0x155409787390226 0x1cc40a080b10e4a))) (q (q (w 0xf4c39583cb0e4e 0x24c39685530e6e 0x1b4a024c4070de2 0x1262aa8049016e) (w 0x1a6024885b0e69 0x1a43968a8700d9 0xab2024c0490e6a 0xf441a44069831a)) (q (w 0x4041b58405124a 0x2263da831680db 0xb74287818d0991 0x10fc5f94093851a) (w 0x11cc62e40b182c2 0x38c0808b868227 0x4be13783008247 0x2aec53185450ad6)))) (q (q (q (w 0x6c6058843f0a02 0x10fc0d885bd1275 0x119407140b18162 0x6d605883848363) (w 0x18c20f0c5070a7d 0x175424c4273904e 0xee404642d19042 0x34429408d918a)) (q (w 0x22630a808885bf 0x122172c5530dd1 0x2c3c024430186f6 0xc601880008627) (w 0x452026c04d0c39 0x3e45bc804f12fe 0x3e62f8882301fe 0x12208ac1890091))) (q (q (w 0x215435a4189958a 0x56c0af86df0d82 0x10fc41c828f09ba 0x10fc56043298b72) (w 0x20b42298ac6865b 0x1a540a487f70d82 0x129c36f855b0ed6 0x124147832909ba)) (q (w 0x1e9416981c11072 0x16e421f8759065a 0x4ba0e0c1b50eda 0x1bec36086070226) (w 0x15142b5813f0292 0xc2c25387eb0dbe 0x6d43b685b9087e 0x129c26c412f8a02))))) (q (q (q (q (w 0x4bc54387a10616 0xc2c1948048825f 0x2a1c3d081b50eda 0x4be28084cb025e) (w 0x12201cc0391505 0x3943c741db83b6 0x1c6402440db81b6 0x17e02f804881cb)) (q (w 0x122091c1cf0245 0x844d341cf89de 0x75e0eb80488617 0xca60668c070999) (w 0x2ba4138833103f9 0x33419489f90596 0x7f634f862d0a3a 0xc2416782290c2d))) (q (q (w 0x9c659e8bad0606 0x94c1f982c71511 0x25442582ac8687 0x315461c86e08697) (w 0xd762a983bc869b 0x1b0a16fc2df0dbd 0x1b821b5c6b3029a 0x1ba21b8c149029e)) (q (w 0xd2a1bdc703027e 0x4c42398bc500ee 0x2ef407780071682 0x1f2098c07f05da) (w 0x94c098836512ae 0xe03f80ef0006 0xc0fb82030129 0x4fc140807f078e)))) (q (q (q (w 0x181c5de834d0276 0xe9416f4003816e 0x2dc303834d0006 0xc42d837a8007) (w 0xa1405b8607069a 0x4fc17a800381de 0xef415d806880fb 0xaf41428bbd0aa6)) (q (w 0x2dc03e82df01e6 0x1f600181fa80d3 0x1bc00d83c70131 0xfcc1a18bbd040a) (w 0x6ea00dc2fd04a6 0x1be129827b057a 0x1bc5f281010035 0xa045938b110202))) (q (q (w 0x1a41bd807d027e 0x4ec303834d0006 0x16e42214003816e 0x1a600687588037) (w 0x146a037c4ed1039 0x19b403ec28d0b76 0x2542dd8092812b 0x24e336831d0aaa)) (q (w 0xdbc049878301c5 0x1f4a049c36306d2 0xc74191806f081e 0x38a04ac0b70cda) (w 0xda41b7800d150e 0x12204cc66d06c6 0xc74191806f10d6 0x1a8c481878f029a)))))) (q (q (q (q (q (w 0x196c04c867b015e 0x19b404a86a10126 0x3dc016406f863a 0x2561d083808127) (w 0x106a04cc37106d5 0x16cc24140ef86c2 0x44e0af81128263 0x88a0fbc4f31169)) (q (w 0xacc040420388b2 0x88e12080488103 0x1220c1c1830091 0x92c02441818302) (w 0x92e27680488483 0x122140c4e30091 0x8d4024424d849a 0x1960328048846b))) (q (q (w 0x122031c0630091 0x174024406180c2 0x6960d2804880bb 0x1220d3c1a70091) (w 0x6b402441a98352 0x6160c28048835b 0x1220c5c18b0091 0x74c02441ab8356)) (q (w 0x7460e8804883a7 0x6da024c1d90091 0x6fc0dd41b7837e 0x64e0df81928377) (w 0x1ba0bcc14d02f1 0x12044ff41bf8aa6 0x1bc27587e283b3 0xace08a84b0850b)))) (q (q (q (w 0xacc16fc55700dd 0xbb6142831d0646 0xa140df88f50f1d 0x155c08a42858cf6) (w 0x8640db42f580de 0xd0e12582b2836f 0xd2e0df840d0f1d 0xc742b385bf06d9)) (q (w 0xd8c190806f0aee 0xd2c0df878f06de 0xc760df878f09d6 0xc743508afb05d9) (w 0xbd2176c1010d26 0x9dc0f282ad0376 0x15442c985750506 0x25ac2d3832106de))) (q (q (w 0xc8c176868d04a6 0x1e3c080806f0aee 0x6fc037c28505be 0xa0e4d7819e837f) (w 0x6fa142c573083d 0x92c29e42ed8356 0x1ef408087b285eb 0x1b8c2d187708643)) (q (w 0x8d40f443238202 0x8441c434b8446 0x6c623581b086c7 0xda6281832b0969) (w 0x150a1b5c3cb1011 0x4521b6c2410b8a 0x137426a83690aaa 0xdc61b280ee86df))))) (q (q (q (q (w 0x125c110821f0271 0x14f42a1852d0142 0x9343df80c1088e 0x17c462786c900ea) (w 0x1ddc14d825d0c42 0x2861e086e906c2 0x151453087c906da 0x5dc0c58115062a)) (q (w 0xf041b48503071e 0xdbc1b887b709b6 0xcac1b2836109aa 0x306204840b087a) (w 0x9042e2824b0a85 0x6ea10fc3c10a06 0x258409b82a500fe 0xafc05f849717c6))) (q (q (w 0x102c3748afb0ec6 0x4de0b784090f6e 0x7c0c9860700f5 0x47c5c08be0803f) (w 0x7403d81670242 0x171416d801f0966 0x11dc52084bc803b 0x1e429f87030a26)) (q (w 0x17141c7801d048a 0xcdc06086c90782 0x1ba410f8afb0ec6 0xdac3d087b70816) (w 0x140c204843d0656 0x9fc16081ba803b 0xe24223831104b6 0x12cc2a685c5049e)))) (q (q (q (w 0x7e0b785090816 0xb6c00f8193026d 0x1c41c7807500ee 0x1d8c281801d0786) (w 0xdac3d0821f15f6 0x102c374843d0656 0x23200ec4090f6e 0x4641ac8427072e)) (q (w 0x17ec33f864b0542 0x17ac2f485ef0f92 0xdcc13180ff0036 0xcdc3c687bd090e) (w 0xe54046401f80b2 0x4643e78359084e 0x17bc2fd87db0c96 0xcdc07f85eb0bd2))) (q (q (w 0x3040c9801e80f3 0x102c374801d0eee 0xcac1b587a10f6e 0x1e200fc409087a) (w 0x25d453087c90542 0x1dc1bd8703003e 0x1c41c7806b00ea 0x1ef4060848706e6)) (q (w 0xdac3d087b70f1a 0x743bb843d0656 0x102420586e900b2 0x9a200fc3c30116) (w 0x231c0e4819b002e 0xcdc43a860b15d6 0x1ae32482f100b2 0x1c0a00fc503003d))))))) (q (q (q (q (q (q (w 0x1f240a1829b0c0e 0x18d435a828f0036 0x7c364822b00d6 0x102c374878d0182) (w 0xcac1b587a10f6e 0x102400e8777087a 0x298405087c88037 0x15140bb818b022a)) (q (w 0x92c1c78315096a 0xd941b083c10a06 0x102421e832b0816 0x178200dc01b003a) (w 0x6a00ec6e90126 0x12ec01e401b86e2 0xf60e788f4803f 0xa04254818b11e1))) (q (q (w 0x37454c806e80e3 0x4041e5820e80ef 0xd601a803880f3 0xf2413c82190375) (w 0x39201cc25901da 0xd6c024407b881a 0x2da024c27d04f6 0x16cc55b408b8aae)) (q (w 0x22e04587af0127 0x22c3d683e303fd 0x28602e8a468117 0x2632060c04903ad) (w 0x8140e940dd839e 0x145c2c6411984ee 0x135c3d3411f85aa 0x4de1cf85308243)))) (q (q (q (w 0xdc0f4818103b5 0xec09c4167834e 0x3c42b889ff021a 0x26fc17582170b32) (w 0x110201dc007102e 0x9442a040f18aaa 0xd40e8410d8a46 0x160430c81a707b6)) (q (w 0x2fc2a48255037e 0x90414680ad04ca 0x4e62a28b06806b 0x60614081a917dd) (w 0x6fa0c5c28d0afd 0x1600280090016 0x64a004c46b0f25 0x45425a400b804e))) (q (q (w 0xeb43aa419b8496 0x137c3a041bb88da 0x22cc44d82128393 0x2bec3b241ff8a3a) (w 0x69c033420f8f72 0x85e0b381d28427 0x134c29989370009 0x5861ff81610433)) (q (w 0x1210cc3ff0431 0x29ea10fc53308e6 0x12ba110c1850a0a 0xb7a0c2c50f030a) (w 0xbb202fc05f00c6 0x17a024c0490306 0x3d41a2405f84b2 0x22c3cc40638356))))) (q (q (q (q (w 0x3d65d6835e8117 0x60e0a680030dad 0x15140b18b9f047d 0x1204159819b0472) (w 0x1664002423f8496 0x12122c5ad013e 0x22c370424f8106 0x162c1e080048117)) (q (w 0x11b4564854503fe 0x7a2128c4350b5a 0x95445742598946 0x97605b86d684ab) (w 0x6da131c2f70ec9 0x120dbcb2b0082 0x14742d684350392 0x99624e88c48393))) (q (q (w 0x1852009c3350025 0x46c12d419d833a 0x9a621b80048237 0x9de08e82d7025a) (w 0x1d4050427f86ba 0x28605d8005037e 0x99213fc55504fd 0x194c08186150022)) (q (w 0x1c141ec8b79083e 0x104c2b781cb010e 0x17cc3e0814d0796 0x40e05681be810f) (w 0xda4043800501ce 0x454125823f065e 0x19fc4118a4d1376 0x1a7c34a869d0c5a)))) (q (q (q (w 0x10cc3dc87650ab6 0x9dc2aa816b0796 0x742043c27f029a 0x54405041cb822a) (w 0x21e2a980868143 0x21c0e8c2770c45 0x21e2a982770ef2 0x284417582870619)) (q (w 0x155404382410b5e 0x118c0d48258810f 0x15540d4cb2b0952 0x1102043c3cb010e) (w 0xd041fe425980c6 0x6fa13fc3cb04cb 0x18c13f80ed017e 0x432043c0870aaa))) (q (q (w 0x16542b8834b0496 0xffc1e581bb0a46 0xa0412840ed8b5a 0x1de443d808701da) (w 0x21e2aa8277077a 0x3c2076c00310d5 0x161c46885af0076 0xee0e88553010e)) (q (w 0xffc1e583ad011d 0xc7201dc03b0706 0x120401d4087816a 0x2c3412780968077) (w 0xefc002408f82a2 0x23e1268b0d011e 0x310205ac1a50d31 0xefc041816508fe)))))) (q (q (q (q (q (w 0xd7a078c15101e6 0x115c1da848b04e2 0x1140a8808e821b 0x1ac410488bc811f) (w 0x117428c85910d52 0x23c364416585a6 0x2052047cc4f01fe 0x6ee22e83b30a2a)) (q (w 0x74633e86871375 0x160c50685450309 0x120c2c2af0a02 0x14ec2a2852710c6) (w 0x47423e424f8a86 0x17cc0474251825a 0xb4c20989810d62 0x5d4509427f829a))) (q (q (w 0xefc29c817591de 0x267c071852705ea 0x14040c282350876 0xddc1b9837d0496) (w 0x1edc0dd827f0c8a 0x1e343de810f0aee 0x2cc374814d0796 0x108412887cb05a6)) (q (w 0x124c5d688928377 0x11741d981650cde 0x59616986450862 0x38c1d7833f02e9) (w 0xdf41da843b133e 0x6ec13f816506e6 0x1e343de810f0aee 0x9443e5814d0796)))) (q (q (q (w 0x5d605986e90842 0x1ed407981eb182d 0x6f20ddc7bd0606 0x6ec14b8bad0f6a) (w 0x1edc14081bb835a 0x19dc31c86490026 0x194424986410cfa 0x11741d9866b0cde)) (q (w 0x1e343de86450862 0xa5c148819e8027 0x208c181830701f6 0x260435886af0c72) (w 0x3c4050419f88ae 0x2812050c0ab049a 0x3c636488ef076e 0x53420984570142))) (q (q (w 0x2cc37482510f96 0x39c05d806e837b 0x10ec055899f01c6 0x8341f840e78796) (w 0x4c1b980e683d7 0x15dc0ba8763037a 0x2cc374814d021e 0x4e21082510f96)) (q (w 0x124c33a87f71049 0x1eda073c3b308ba 0x19f431c80e70376 0xecc33786510926) (w 0x1914218876308ba 0x5963c687bd02ca 0x12e431a864906a9 0x5d616985e50606))))) (q (q (q (q (w 0x2c1c25680271359 0x5d43e8854507fa 0x14f41df853911de 0x61428082350a4e) (w 0x2cc37483cb0f6e 0x267c26a82510f96 0x1ab2013c43b01c6 0xcfc26888ef032a)) (q (w 0x267c0718027075e 0x1f2c1e582d30876 0x2cc374814d04a2 0xe7c29e402789aa) (w 0x267c07183fd0a4e 0x140411a843b01e6 0x5d626a83cb030a 0xdf41da80270ec6))) (q (q (w 0x9e210801306e6 0x153418a836102e9 0x6940cf82cb13ca 0x1ef40c28501040e) (w 0x1ba40a682510f96 0x5d620984d50166 0x1d8a0cfc0ef01c5 0x9c0b2827f02ea)) (q (w 0x9443e5801309aa 0x53408785770842 0x4e0c480b30dd2 0x51c2d480f90c6d) (w 0x14b416280d6804f 0x92c18a82f50a8a 0xf1412680ef05fa 0x11e423f80f10a0e)))) (q (q (q (w 0x2dac0a38453133e 0x35e381825107c6 0x93411181711881 0x5c628082f482cb) (w 0x201c1a487610752 0x63c0b2825b0ec6 0x1d8c40380f3090e 0x1e3414c82fd004e)) (q (w 0x9443e583cb0f7a 0x88460b41658e06 0x3cc0b28281035a 0x100c013876301ae) (w 0x1e343de83e316d6 0x1c0c12887cb0532 0x804579826e81af 0x35c01283e1135a))) (q (q (w 0x15a403740d78796 0x35a037c3cb0152 0x4e0c480130842 0x35e14c82730b51) (w 0x9e2009c0130bc1 0x5965de81e904ae 0x67a009c03d0025 0xecc6214175867a)) (q (w 0x5343c687bd0c8a 0x5d20c4c0130aae 0x1f243db87030876 0x17cc168418f8aae) (w 0x22b42ae419f8c72 0x114c078899f00ea 0x155c3e4814d0842 0x108409640758e06)))))))) (q (q (q (q (q (q (q (w 0x1f1a0ddc5570f92 0x17a403f811b0fee 0x2ac07f89ad037e 0x62208dc0f70176) (w 0x3c408d8c45076a 0x1f2c02c8703029a 0x3c600980750376 0xdf427e8a010c9d)) (q (w 0x115c244845d0c8a 0x1d40dd87cb01e2 0x1ef4009805909b6 0x63c0a685570f1a) (w 0x18740bb873280eb 0x3c614c814d00b2 0x18dc3e581d10345 0x3fc2f885f304a2))) (q (q (w 0x1e343de805909b6 0xa6407887b7029a 0x108403a842b084a 0x1d62ab87c90026) (w 0x22b4534838b0ec5 0x51c1e582510f96 0x1f2405987030532 0x941f0806f0f6e)) (q (w 0x10841f183cb16d6 0x1d437485570026 0x754456863a8027 0x2c1c00584ac80df) (w 0x13ac28087eb0a8a 0x1be210806e8017 0x16cc00540138026 0xe203ac1df0017)))) (q (q (q (w 0x6fa003c101000e 0xffc3d6403980ba 0x12078c06f0026 0x16e408484150012) (w 0x11bc07885e10013 0x108403780130f5a 0x3c64de89068027 0x4261db814b09cd)) (q (w 0x3c662b801301e1 0x108408dc1690015 0x3c620080f082d3 0x6263f58501049d) (w 0xff20c7c42115b9 0x9bc45689ad026e 0x1fac0f1856b065e 0x21341e585010266))) (q (q (w 0x50402c80ff0bd6 0x1eb4210818f0e06 0x3c437480130eee 0x6220c7c0130042) (w 0x9043f5824b0ad6 0x1ddc0c4c021046e 0x3c40c784210026 0xe6a078c0f10bc2)) (q (w 0x17820c7c46508d6 0x4c3bb81bb836a 0x16c20eac0f1037b 0x3c607881d514ba) (w 0xf8413780db15e5 0x151c2b58b6b004a 0x3dc21083e30fd6 0x4c07887c90042))))) (q (q (q (q (w 0x9605987028027 0x3c43d68013085a 0x1fea009c06f037a 0x624125850115be) (w 0x1be17e80210482 0x2d418640db8bc2 0x10e400240b584fa 0xedc46d40f18896)) (q (w 0x17820c4c6c911de 0x6f63e5848104ee 0xa643c687bd004e 0x75637487030eee) (w 0xc5c2488b790f15 0x213431b867d043a 0x5342f585f10be6 0xb3c14141df8532))) (q (q (w 0x18cc10e83170612 0x17f42fd87f70c3e 0x404e81170bf2 0x257407f802b009e) (w 0xfbc14c814d03be 0x124422982768003 0x17cc2ab867d0f92 0x40de402b8026)) (q (w 0x1e343de801307c6 0x36c38181d50eee 0x3d2000c7ad0dd2 0x12541d18209076a) (w 0x21a44c0830303de 0x1f7c3fb86370cfa 0x5342f485f10be6 0x10ec047404f85a6)))) (q (q (q (w 0x4c02785570f92 0x13e0a6878d0f7a 0x1784047c44d04a1 0x1eb43bb804f0f96) (w 0x178421d80a0809f 0x1ddc0a680130312 0x402787630f5a 0x4aa000c6e901b6)) (q (w 0x1f240ef877702ba 0x3fc01585570f96 0x1ef4009818900b2 0x1eb40a080010f1a) (w 0x7da015c7030dd2 0xb842f0404f90be 0x1f2a04ec7770056 0x125404783b3021a))) (q (q (w 0x155c31b867d0f92 0x41c07f85f10be6 0x1e343de801300b2 0x1eb4374809d029a) (w 0x12000c02b0002 0x63c00440138402 0x4004c3ff087e 0x2dac47640018bc2)) (q (w 0x407083e301ee 0x2dac1e58871133e 0x17841f1800101ee 0x65c4d781c68003) (w 0x23e473810c8057 0x11ac0c7843d0009 0x74c07481da813b 0x41c04780fe8143)))))) (q (q (q (q (q (w 0x236c1d98059029a 0x2047c059029a 0x6ec3d640019602 0x48c00d80e281b7) (w 0x400e87a081c3 0x41f687a081d3 0x4d408e80e281eb 0x50407a845b0f96)) (q (w 0xb843d687030616 0x1ba400087a1036a 0x1edc19b85e10eee 0x317a07ac0010f42) (w 0x3d2086c3610776 0x8405a40f581d2 0xb8c06185e10482 0x1ba407a80cd0ec6))) (q (q (w 0x2d600087a10eee 0xc9415487fb03c5 0x140436482f11432 0xec41db884d0c96) (w 0x3fc17c85eb0bde 0x8417087030282 0x3d4066876305c6 0x43d083370eee)) (q (w 0x2d426d86e900b2 0x52c17c40b58f6e 0x2d42f040f5876e 0x6c24d40b581d2) (w 0x1ddc05a80da81d3 0x150c1bf8c12816b 0x17a206dc9a70a76 0x302438d411794de)))) (q (q (q (w 0x116c08b80ff0146 0x45e36680c7029a 0x48e2d0811d186d 0x1ef43c681170f96) (w 0x2d436680cd0ec6 0x178400087a10dd2 0xbcc0d2827c82bb 0x92c05d818517c6)) (q (w 0x1e840dc8763089a 0x4745fb82fe830b 0x11340c287cb0313 0x57438185570f92) (w 0x1edc37480b50f5a 0x43d0801d0002 0x6161bb8106803b 0x614362819f0ccd))) (q (q (w 0xce4174887f018e 0x136c101833708b6 0x20320c2c14d00b2 0x11340c287cb172a) (w 0x2bec3b1815d0e06 0x1e343e4802d0f6e 0x405a87a10f7a 0x155c00e87ad0dd2)) (q (w 0x17540828014803b 0x1ed422f82cf0bea 0x18dc0e6821d0f96 0x17ac2f88763109a) (w 0x282c06680cb018e 0x1e3414c86cd08ee 0x1e8401687b70f7a 0x6cc364814911de))))) (q (q (q (q (w 0x74000843f08a6 0x16da00ac0b50dd2 0x54381859f0726 0x114c00e85b9087e) (w 0x21e42f440158f92 0x14b40f08bf08293 0x44c12681b3122a 0x1b24022815f078e)) (q (w 0x7340a4847701fe 0xdec36680cd0ec6 0x10fc37480b50e06 0x1edc19b801d0b72) (w 0x43d087c9005a 0x167c0714045802a 0x92c389411397e2 0x312408682350226))) (q (q (w 0x742dc843f008a 0x52407f40458f92 0x2d400087a106f6 0x6c44e40b58dd2) (w 0x10fc0aa810d0226 0x11402c80b50b72 0xb43db8337002a 0x1ba400087a10f92)) (q (w 0x212200ac557003a 0x4ac2f0401b859e 0x21fa00ec01502b2 0x1dda016c33709b6) (w 0x116c06b401d803a 0x53c44980fa808b 0x1e840228024816b 0x543e5801d0002)))) (q (q (q (w 0x116c5c58316804b 0x9ec02f80c0808b 0x21a02fc281035a 0x25c03f80878152) (w 0x1b241d8815700ca 0xc1407d8493044a 0x116c53786310cea 0x6ac04340658f96)) (q (w 0x1edc03282cb04fa 0x51c14c80df00be 0x1d8c00087a1003a 0x52012c015004a) (w 0x9402fc7030166 0x15c1db802c804b 0x44e287a0805b 0x82c1af40578f96))) (q (q (w 0x19d41388b791316 0x1ca032c1470c62 0x116c5bc898b0416 0x1ce03287f7028e) (w 0x116c05383330b99 0x1f6c3fb82710d1e 0x15c039867d0c72 0x943c687bd00ca)) (q (w 0x1e843e5801d028e 0xbcc06940258002 0x96012805e80af 0x19f202fc14f0059) (w 0x1fec05c8ae5024e 0x1ce2d0812d0842 0x2b9200cc01907a9 0x10843fd88950596))))))) (q (q (q (q (q (q (w 0x168408e8bf7025a 0x91c00c407f8bc2 0x55c58a83bf0106 0x1cc09686c90ff6) (w 0x114c2f085a1023a 0x51c0878025002a 0x9403f801d0532 0x6600e8299028e)) (q (w 0x760a3842d103d 0x1c0c2f0844d0311 0x178200cc0250032 0x5400c87ad02b6) (w 0xc8c066875c802b 0x45c3ae40198202 0x116c0b580d70ebe 0x54000848c804b))) (q (q (w 0x1360be804c80e7 0x1fe37285a30ee5 0x20e3bd85a30dd9 0x21f204bc4bf0dbd) (w 0x1eea053c429076a 0x1ac31a40a995f6 0x2ce0a986fa80d7 0x243205cc3130029)) (q (w 0x5405c80c18b66 0x1240b240d38aae 0x12612681db00ae 0xe602480610071) (w 0x3122024c1390fd5 0x90a02bca45089a 0x16cc2ab87651306 0x5403980d30172)))) (q (q (q (w 0x18600a80b9120a 0x1b2c0a880ab0071 0x5341f681090186 0xcdc08b870508b6) (w 0x90c3dc87c10f22 0x34c0e781010002 0x2e42df85b30b4e 0x155c00a806100e6)) (q (w 0xe600a80b9120a 0x5400c87f111e5 0x66039845b0072 0xe400a8169020d) (w 0x83c00c8afb0ea6 0x116c01c80150202 0x2dc200cc55700e6 0x1bd2030c77105c2))) (q (q (w 0x18457d875305c2 0x83a030c14101ee 0x6403080ab8aae 0x1cc01c80150202) (w 0x1e9c05887708033 0x46a030c0150202 0x2bec3a9875b087e 0xe4039801500c2)) (q (w 0x87c348800480c3 0x2c6204889d0a66 0x1cc01c80610155 0x6600c80150202) (w 0x1d743af85570309 0x960b580251306 0x540808a87098d 0x2ae593824280c3))))) (q (q (q (q (w 0x18457d85570eb6 0x1cc00a8101004a 0x1bd200cc0390032 0x29f43dd402582a6) (w 0x18600c80150202 0x18457d8a7d0ecd 0xe40398019002a 0x4043c187708033)) (q (w 0x11c0474061802a 0x1d462440478532 0x11c37f85b3089a 0xe43c287b300c2) (w 0x131c00a810100e6 0x2c203ac0150202 0x216c3d3408f82aa 0x54080807501a7))) (q (q (w 0x35e3c1801480eb 0x11343cb82c30015 0x37e28080150b66 0x1af42108aa50015) (w 0x22c401681070762 0x13ac06f86f711be 0x1cc19b803909b6 0x116c00a80d70b66)) (q (w 0x241a005c07500e6 0x1dba005c00b01ae 0x5400580d710b6 0xb602381848017) (w 0xc6463a87dd05e1 0x13d429b89ce808f 0x3ec2ab802c81f7 0xb626d845b008e)))) (q (q (q (w 0xbc424c83750ca5 0x17bc2f8864b0c6e 0x136c02c88d301fa 0x426230845f066e) (w 0x13ec026801b1415 0x1bf200dc0590532 0xe427580df0abe 0x6c086c0150b66)) (q (w 0x42406380cb0037 0xe403a800b005a 0x31c00d410980e6 0xcdc084833905d2) (w 0x1d4005802d00b2 0x43200dc0730072 0x2c016801b027e 0xe1c039803900ea))) (q (q (w 0x1d4005802d002a 0x1e0200dc0730072 0x1ea2084c01510b6 0xb4084801b10b6) (w 0x1cc00a80390016 0xcec321400b80ea 0x1f6c3258aeb027a 0x13407f85e90bde)) (q (w 0xcdc26d80590282 0x1de402b86f68037 0x1e0c016c0c10ef6 0xe4030800b0036) (w 0x1de2026c01500e6 0xbc419287830262 0x5407f85ef0c96 0x15e01c805900e6)))))) (q (q (q (q (q (w 0x4ec0a0893f0059 0x13414780570182 0x18400a80190016 0x3c41e28084805b) (w 0x2f417b8091000a 0x1dec35e86f70b4e 0x5400c80f501ae 0xcdc26d80590016)) (q (w 0x6c0398039009b 0x15e039803900c2 0x1cc01c804d00c1 0xb601680570546) (w 0x13600a87830ed1 0x1e0c3bd88330edd 0x2c00a804d005a 0x1408e84c6805b))) (q (q (w 0x6417b8091017a 0x40400587bb0b4e 0xa6400d404d802a 0x1c1c06f86a68037) (w 0xe4016800b0036 0xb202bc073009a 0x1cc01c804d0036 0x2b043328b828037)) (q (w 0xec425040618e0a 0xda405d82f90326 0x24413780f1000a 0x18406f8263017a) (w 0x16400c826709d6 0x6c00a85a70072 0x136c19b8557029a 0x1cc01c802d009a)))) (q (q (q (w 0x114c00f401b80ae 0xc6c25e84c10186 0x17cc3ed867f11e6 0xbc417b864f0c8e) (w 0xcdc00d83190f2a 0x1cc0a6804d09b6 0xb400580190072 0x169c08e89b68037)) (q (w 0x2c00d8859070e 0x23a005c0150032 0x226c17740198b7e 0x8ca00dc09f0a46) (w 0x542d981cf0016 0x1bb200fc0b90aae 0x1e0c36c402d868e 0x13600580150073))) (q (q (w 0x5427580c10cf1 0x192026c04d0aae 0x5cc06f86cf14de 0x404371845b0dca) (w 0x540058001012e 0x2c026801f10ca 0x131c00a809300af 0x21a030c0150202)) (q (w 0x2adc2d986cb00b6 0x116c02f8015081a 0x155c000800b012e 0x15c026801f00c2) (w 0x1bb42068562803f 0x7c2ab80150016 0x5200fc01514fa 0x4005808b0156))))) (q (q (q (q (w 0x3e2000c01f0aae 0x2e133816b0282 0x12aa000c5550001 0x1ee200ac68908a6) (w 0x6d43b9401f8c4a 0x3c3e287c115ae 0xedc00a404d89ea 0x14c3d240158296)) (q (w 0x1d6401d876680a7 0x3f4018835680af 0x16e07780048063 0x17e3e6803b0f45) (w 0x8c40ca833112a5 0x2d0c0bb8325038a 0x16426e85010e66 0x186474869f0c1e))) (q (q (w 0x1a7441180550029 0x1562898170802b 0x194a032c0690ec9 0x2de44c58a2b0bb6) (w 0xa12039c14700d3 0xcf408540758512 0x21e2248268810b 0xeec294801b036d)) (q (w 0x6e2d6814509be 0x1e72047c0d5001d 0x1343d4409381aa 0x25e21483e6809b) (w 0xeec23881ff1591 0x1eea04fc5ad0392 0x18540d140ab94f6 0x405b40b980e6)))) (q (q (q (w 0x2ee26e8888816f 0x2f600082ab15cd 0x9bc0f4800104a9 0x118c19e81810686) (w 0x1c12060c0010952 0x10cc02580d58c0e 0x1f0405b86eb0182 0x21ac000805f0f46)) (q (w 0x12e05b86eb029a 0x12c3b2886b04b1 0x1e8c05b86eb029a 0x271434a404b8002) (w 0x15841f1801f082e 0x2dc375898300ca 0x35e000804b07c6 0x1c40d483cf063d))) (q (q (w 0x1c6000804114b6 0x1c426f81fd11d1 0x7c0a28a5b074e 0xf8c05b86eb02da) (w 0x1c606b87cd0096 0x94c40d80bf1815 0x1c403280df8002 0x35c3e6804b07c6)) (q (w 0x9b42f381248097 0x18b42f981ef05b2 0x156c3b5869f0c72 0x302038c2d3027e) (w 0x111206bc43309ba 0x181c38280d700e2 0x1e4437587a300be 0x402580b70f82))))))))) (q (q (q (q (q (q (q (q (w 0x144c5d08a9e80bf 0x9b431586271116 0x92c0b6801f0952 0x17c06682d307c6) (w 0x7a06bc0b70dd6 0x1ebc125809f02da 0x1bac02f83e30096 0x27e06b87cd016e)) (q (w 0x23a400d81f30d29 0xf8c02587af041e 0x99c05b86eb00be 0x6ac417401b813e) (w 0xa3c2208303030e 0x1a7c31c80030602 0x1942b084330ab6 0x1bac02f83e30036))) (q (q (w 0xc4358001016e 0x17c1f1801b00ca 0x6e00080b70dd6 0x74c0ed80370881) (w 0x408a824b0482 0x17e00d804b8ef2 0x27e000898701a9 0x1ebc5ee87ff0431)) (q (w 0x1e8c00d86eb013e 0x6ba02fc05f016e 0x6c3bc805f07c6 0x674183401b8002) (w 0xb4c1a680730b52 0xd62dd803480bf 0x19fc411805f0db2 0x1a5434e86cf0c72)))) (q (q (q (w 0x15142ad80bd0d3e 0x2c1c37081c30dc6 0x24280824b0182 0x1bb43728173022a) (w 0x400686df0076 0x7ea04fc0b70036 0x1b7c04f86d700c6 0x400d800d016e)) (q (w 0x3561ef8582813f 0x9ac302802f0341 0x1f7c2f6882300d2 0x114409084d70846) (w 0x1dac31886350c6e 0x5ac169834d0606 0x1a72017c00104ce 0x3643b7855b0016))) (q (q (w 0x2401782150ee6 0x81c14780bd0182 0x151406a828d0576 0x14040cd824b160e) (w 0x152005c001022a 0xcc41a984bd0762 0x202c33f864d07fa 0x105c34a869d115a)) (q (w 0x8d400580ab0222 0xc9419780d50576 0x304583819b0a8a 0xf2c08a85010496) (w 0x6c05b80010076 0x171c15e400b813e 0x1740e5402f8002 0x1560008235034e))))) (q (q (q (q (w 0x28c08280110061 0x262c1af88c50bee 0xd3429582cf16f2 0x208c326869f0be6) (w 0x6fc04d87530d3a 0x19fc326835100aa 0x5434a869d0d76 0x1bd43ad8227082e)) (q (w 0xbc0b5875d00ae 0x354147828d0576 0x1514192832f017a 0x92c0608b070336) (w 0x45400680090a02 0x40a008c0010796 0xbe0008063017e 0x2dc005808f0021))) (q (q (w 0x1e92005c09f0036 0x208c20e805f148a 0xa3415d86390cfe 0x1bec34f86950d3a) (w 0x181c26b841701aa 0x1e640cd801f0a8a 0x14041258733160e 0x24c08a80b70382)) (q (w 0x6c006800b0efa 0x61a008c00104ce 0x69426b876b105e 0x107414782bb0006) (w 0x15841648301003e 0x27c005801100ca 0x2e000801b022a 0x4280825f0109)))) (q (q (q (w 0xf744568afe8023 0x2b405f81bf0796 0x2864442401f8002 0x5dc0c681c505ba) (w 0x20e44a68545111a 0x2ec36c85bb051a 0x140400886e30332 0x1a7c307803b0dda)) (q (w 0xc600084dd0ab6 0x436b82e300f9 0x1cc454808880af 0xc59e86070d9e) (w 0x1b940b980570db2 0x1a7c31c803b0dda 0x13742ad869d1046 0x6c00080310dae))) (q (q (w 0x1b82018c0b70016 0x6c05b80310012 0x181c4c386f68063 0x261c37f40578002) (w 0x1514446817707f2 0xa343038839129a 0x183c43d80570b76 0x140426e855b0d3e)) (q (w 0x430340578002 0x17446f886a80bb 0x14fc1df86ba80bf 0x6340f4852713ea) (w 0x15140438015111a 0xa34342894d0b0a 0x14041e585bb0266 0x18402b805f0002)))))) (q (q (q (q (q (w 0x2c26e80310ab6 0x181c37e40158036 0x44f084dd00e2 0x16142a2888c80af) (w 0x1dbc58f828d129a 0x183c1fc817700ae 0x140426e855b0d3e 0x407640578002)) (q (w 0xa3415c830c80bf 0x17c3b78b1f0266 0x1ec43d380570eb6 0x54026800900c2) (w 0xc42ad86950fee 0x3401d800b09ba 0x1bea004c0010036 0x3436f89870c0e))) (q (q (w 0x2400d800b0002 0x4bc3cc400b816e 0x6c00680090016 0x2e00080348013) (w 0x4a4002838d0c75 0x1b6c03c8af3115a 0x2dcc11280c30402 0x10644fb87e10762)) (q (w 0x6641e5805909b6 0x4043dc840101ca 0x90c05b86eb029a 0x1de416980090f92) (w 0x3440287cc801b 0x3600487c90802 0x243e484011379 0x2fc0038076802b)))) (q (q (q (w 0x54006876504a6 0x243e4840101ca 0x2dac07240078002 0xf8c00480b70dd2) (w 0x1c0c1478026801b 0x2c1c2a280bd01aa 0x1ddc280824b0336 0xbc0b581150f7a)) (q (w 0x1d8c16687cb0002 0x34000802f007a 0x2a006c009000e 0x1c0068001022a) (w 0x1e3c19584668017 0x1c041ff80af015a 0xf4005800d8f5a 0x400383cb0012))) (q (q (w 0x1ba45b58c568017 0x1c1f18009016e 0x262c5bc80b8802b 0x18dc33e81d10056) (w 0x17c42f987f70c1a 0x3fc26d85e90bde 0x1edc02e87030037 0x1c16680110f96)) (q (w 0x2c02c878d0f7a 0x2400a8777029a 0xf2c004800d0002 0x1c4818001000e) (w 0x2544d683fc8017 0x6340f485270a7e 0x151409b8033111a 0xd8c342818b010e))))) (q (q (q (q (w 0xf2c28080210266 0x24000828d05fa 0x2c547800b000e 0x85c3c74007800e) (w 0xaec15380ad046a 0x1d8c180824b017e 0x2e00081150372 0x45400587330f6d)) (q (w 0x92c024400b8002 0x10fc00081150b72 0x2dc374800b0f5a 0x243e480070f42) (w 0x36c153834a8017 0x140412585a10e3e 0x2dc24384110002 0x2c3e587c9000e))) (q (q (w 0x1eb2006c0090eee 0x2c3e5800d065a 0x2e00487770f92 0x116c0bc8a030e35) (w 0x53402c878d0f7a 0xaec57d88e4801b 0x1f2c091871f0ec6 0x402e8703001a)) (q (w 0x1c3d080b70dd2 0x2c00487770f92 0x1edc0358308801b 0x14fc26a84df044a) (w 0x9bc1dd852704ea 0xdec147856b0756 0xbec55d8a6307d6 0x1ba43c685010b72)))) (q (q (q (w 0x1ddc00387a1016e 0x343d6843f0016 0x2e00080090f92 0x1c0c22d8141020d) (w 0x1c7c02e84210f96 0x1eb414682fd06c6 0x2c0378001036a 0x2dc37487c90f42)) (q (w 0x1102004c0070012 0x94c18081190356 0x2e00081cf022a 0x1ee40dc8a7d0f99) (w 0x1d9402582430202 0x1bac00384850016 0x8e2005c009016e 0xaf4006c16507ba))) (q (q (w 0xba400ac0c30023 0x13ac2b2833700b2 0x1d9422d814d0016 0x1ee400384850372) (w 0x2dc37582430202 0x8600080090ef2 0x1c24280df041d 0x2408080b70dd6)) (q (w 0x1e0c01040078016 0x1e00480070f9a 0x1e0038a870011 0x2840ed816f0425) (w 0x171410c80bf03a6 0x454060824b0482 0xb92004c001016e 0x21ba005c007016e))))))) (q (q (q (q (q (q (w 0x154c00340218542 0x11cc234805a805f 0x66441883168063 0x40c888f08067) (w 0xee00080be806b 0xbc024c05d0e05 0xc0c42f8bb08097 0x18dc33e811f1302)) (q (w 0x17a42f885f30fee 0xa84013404d81ce 0x1ef4133816b0096 0xbc3d680070016) (w 0x267c32b806680af 0xb9c0b3821b135a 0x74c05f81db03ca 0x15c3bb82410142))) (q (q (w 0xbc00580f704ce 0x30408a824b06d2 0x7c11f40578002 0x2b43c7401f8002) (w 0x15c00f87ca80b7 0x14d42ee401f805e 0x45412583690362 0xa8400580f706f6)) (q (w 0x1c13380090eee 0x1e8400f86070e06 0x16a004c001005e 0xf2c00487cb075a) (w 0x1e8400f83ff0076 0x1f9a004c001005e 0x15e200fc7cb135a 0x7c4352867d009e)))) (q (q (q (w 0xa8455785eb0be6 0x99c0b58049085a 0x53400383f51536 0x1eb40058009019a) (w 0x40564049805e 0x76c5fc81d2809f 0x13c1258241017e 0x15e3bb8001022a)) (q (w 0x1f2a024c02f0092 0x16e16582d3048a 0x33402e89fb1475 0x17c02e837a80bf) (w 0x2c004800701ee 0x92c08a836900b6 0x15c000802f0092 0x13407f4009805e))) (q (q (w 0x53402c826702d6 0x9245bb404985a6 0x99c0b586310bd2 0xcc425280c9018a) (w 0x136c0a080c303b2 0x15e442f84fe809b 0x7c4352867d0086 0x3f43f085eb0be6)) (q (w 0xa8401087cb009a 0x10b40a080590f7a 0x5045da40218332 0xedc30d822e8087) (w 0x71c24a806903da 0x183433e802b07f2 0x17a42f785f30fee 0x50402c826702d6))))) (q (q (q (q (w 0x10b402184db0332 0x9bc2a281f48057 0x20640b18599000a 0x42d782eb026a) (w 0x843bb802b0f96 0x2c02587bd000e 0x992002c009005e 0xd423c89ad1606)) (q (w 0x12a41e584df02ea 0x1e8400287b70002 0x6640fc4005805e 0x1ddc2e281608043) (w 0x2c003801f0042 0x1eb401d804b0012 0x7e01787a1000a 0x3841e883411249))) (q (q (w 0xffc00f87b71132 0x1e841e580050f5a 0xa7a002c001005e 0x3f457b85e90a26) (w 0x7e09f82d3019a 0xd60a0842d0bbd 0xe640ee807501c5 0xca4290851f03d2)) (q (w 0x118c25485e90fbe 0x137c01a87ad0062 0x2bec3db805d0e06 0x1c00580050012) (w 0x2862018c001005e 0x2a5c36483c70102 0x1eb42e280cd0062 0x1ddc23182dd006a)))) (q (q (q (w 0x17438184df003e 0x1640028afb0f6e 0xbc003800b0012 0x1ddc40180e90002) (w 0xd43d68059003e 0x1edc02e870309be 0x2c002800915f6 0x296a00fc02f000e)) (q (w 0x7c3e580410682 0x2c0028afb0f6e 0x16000802f0012 0x74c05f8037037d) (w 0x8142ff400983b6 0x7e0d581d303ae 0x13c12582410011 0x7a004c001022a))) (q (q (w 0x13c05f878f0496 0x143b181150602 0x12a018c001005e 0x1643c687bd0036) (w 0x2c2b087b70062 0x1e841d287ad0006 0x401780050ec6 0x76401f8340806b)) (q (w 0x1d8c12980f305ee 0x1f2c0008005005e 0xd601787a1006a 0xa450780bf1251) (w 0x94c3d080350eee 0x4002802f0ec6 0x1a940fb85788053 0x10b411685eb03e2)))))) (q (q (q (q (q (w 0xd7c02e87030542 0x1e3419b80a703ce 0x136c00382030f7a 0xc402c85610f6e) (w 0x1d8c00180290016 0xd60008005005e 0x136c115806b0285 0x10bc1bc8578806f)) (q (w 0x118422f83b90d4a 0x3f417488d30bd6 0x23419382f0807f 0x192c2ea86c5072e) (w 0xb3c4f787db0cfe 0x13ec17c85e90bde 0x31c06580ff1416 0x1c0c1508037007e))) (q (q (w 0x1e343de800700ba 0x2c01884db00b2 0x15843db8029066e 0xd400287630006) (w 0x91201fc001005e 0xadc17b89750656 0x16b4227818d0a0a 0x1d8c01f87cb08ea)) (q (w 0xbc01a87ad000a 0x116c08340358002 0x5fa01fc141085a 0x1c01f87ad0002) (w 0x1c0c014800b0062 0xbc01a87770c0e 0x2f8c15a400b8002 0x1ddc05f800b0f96)))) (q (q (q (w 0xbc0028763006a 0x50453c40058002 0x3ac0df400b885a 0xa6036809d15fa) (w 0xa4a017c30f0009 0xc626d804909ea 0x17437f8973004d 0x9e2bb80310642)) (q (w 0x1e9c010805d0df9 0x6c37a4021804e 0x1d6c0c1805900ba 0x404010875f0eba) (w 0xf407b816b0ab2 0xa40008007000a 0x8600284010076 0xda44058af30025))) (q (q (w 0xf2c27588050046 0x8400284010076 0x8607280048027 0x1e940188b050f31) (w 0x1e6c00384eb100a 0x1d6401080050202 0x282a013c02f0026 0x179c42f8a2d0146)) (q (w 0x18c431b87df1046 0x1e9416986810606 0x534003879d01ba 0x73c22a828f000a) (w 0x1e643ac816b022a 0x4c00280270812 0x2302014c001005e 0x91c19285430762))))) (q (q (q (q (w 0xd600085050472 0xf1428182110989 0x25c42cc89f308a6 0x1b0401a8b9f162a) (w 0x1bec338842d07ae 0xbf427585a700ba 0x4043cd84db000e 0x16401887a5000a)) (q (w 0x10243cc814d0052 0x4c3ac879b004e 0xbc0028101000e 0xf4004876c8027) (w 0x17437b4027800a 0x1d4c3b987710056 0x227c4de876f0ef6 0x40400384011222))) (q (q (w 0x9c00284eb005e 0xac05940298026 0x17042b384090f32 0x1e743cd876d00a6) (w 0x13ac01380290eb2 0xbc0028101000e 0x15415840138026 0x2d436786b3004f)) (q (w 0x6fc169845b008a 0x115414780bf009e 0x40437181cf022a 0x10241f1808b00f6) (w 0x1bb2014c001000a 0x4c36b802901ba 0xa6002802100f6 0x1ec1a680270131)))) (q (q (q (w 0x1405f804f037e 0x8d410b40278002 0xae00082b10516 0x89412688c90b49) (w 0xac38382c70142 0x1c2bb80dd0f62 0x8420484550202 0x45402781bf05fa)) (q (w 0x400281cf017e 0xa3c00984e9005f 0x115420480270052 0x140e78021022a) (w 0xac37a40278002 0xbc19b845b003a 0x6fc013875d0eb6 0x13c22a80bf0812))) (q (q (w 0x1c08a81cf0042 0x400281010026 0x1bfc4b985a8804f 0x1ac431c805d162e) (w 0xa608085771632 0xf8c014891b0115 0x2bec00c87a68053 0x13ac0148c250202)) (q (w 0x4c0038005004e 0x8a40f5402f85a6 0x23dc388829d073a 0x25cc02c813f099e) (w 0x3340178afb0dfe 0x40400985770052 0x13ac1698007004e 0x20140164029800a)))))))) (q (q (q (q (q (w 0xa4016c00509d6 0x16641378238805f 0x114c16589710122 0x1b3c150801d0066) (w 0xcdc27585a700ba 0x102404580290dda 0x9c371800707c6 0x14017840d0202)) (q (w 0x2bec017c0010026 0x1bfa018c013004e 0x217c02e865316ee 0x17c42f986370cfa) (w 0x53413080fd1536 0xc419087a700b2 0x156400380a91066 0x9c002810102d6))) (q (q (w 0x4c01780cd0052 0x1459186d68053 0x5ec3da402f8052 0xd7c32e82950d02) (w 0x29c17485170ca6 0x116c1b380e703ce 0x136c19b8059029a 0x57c01b86ba8063)) (q (w 0x16fc00c80b10dea 0x1d7c0b580310eb6 0x25e200cc1010eba 0x114c35d8abd006a) (w 0x1bd4216801d006e 0x169c3ad814d00ba 0x136c00c87671066 0x1c2758059066e)))) (q (q (q (w 0x1d74013801302d6 0xbc00281010052 0x1ec00486d88033 0x5c1ab4027800a) (w 0x191c3048051038a 0x198c341899a802f 0x123c1da835f0d8a 0x19d400b85d7012e)) (q (w 0x116c1b38a6f0a2a 0x34426d8199066e 0x103436c4017819e 0x5c041802d0b56) (w 0x1c27580270b92 0xc8c03f801302d6 0x1bda00bc0050032 0x116c01580a511f6))) (q (q (w 0x843bd81bf08aa 0x2406e804f017e 0x33400c8007022a 0x142758013002e) (w 0x18a43b840278002 0x404275802715f6 0x4c00b8019000a 0x84204876e802f)) (q (w 0x22a010c0050012 0x34a013c00510b6 0x404010802715f6 0x5c00983e3000a) (w 0xfc01240178032 0x1c0048a7d0ece 0x97400980050ea6 0x260008019002e))))) (q (q (q (q (w 0x1d4c00485c30eb5 0x260028019002e 0xcdc22d801d069d 0x1c5b686e30dda) (w 0x159453e80b70202 0x4e000800509d6 0xc04027801f037d 0x5e00080bf022a)) (q (w 0x16402e801b0df5 0x1df400787a50f36 0x3e000800304ce 0x116c02380fb0061) (w 0xb1c006401989b6 0x8c156860707ca 0x4c00785770032 0x13ac47a8565002e))) (q (q (w 0x2405f878314fa 0x400380050202 0x5411e88f2801b 0x4c007800d0f76) (w 0x23d453e81010006 0x1427580170aca 0x8ea001c0010012 0xe43b8877b0016)) (q (w 0x29f447a80030eda 0x40400384eb0f06 0xe0008005016e 0x216c2b28bd30021) (w 0x2400280bf09d6 0x10006 0x0 0x0)))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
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
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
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
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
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
  have u10 := (R u74 Z459 74)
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
  have good : Claims4 f s2543894 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 Z1109 85),(R u106 Z2252 106),Z3495⟩,⟨(R u79 Z334 79),(R u85 Z1475 85),(R u79 Z2427 79),Z3787⟩,⟨(R Z616 u92 92),(R (R Z1628 u28 28) u64 64),(R u120 (R u114 Z2790 114) 120),Z3956⟩,⟨Z920,(R u101 Z1933 101),(R Z3207 u122 122),Z4085⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1171 85),Z2329,Z3569⟩,⟨(R u74 (R u65 Z437 65) 74),Z1516,Z2484,Z3866⟩,⟨(R u74 Z714 74),(R u101 (R u65 Z1703 65) 101),(R u120 Z2839 120),Z4017⟩,⟨Z959,(R u101 Z1986 101),(R u120 Z3292 120),Z4130⟩⟩,⟨⟨(R u65 Z130 65),(R u120 Z1221 120),(R u106 Z2368 106),Z3637⟩,⟨(R u74 Z506 74),Z1545,(R (R Z2618 u49 49) u59 59),Z3908⟩,⟨Z790,Z1809,(R u120 Z2910 120),Z4037⟩,⟨Z999,(R u120 Z2051 120),(R u120 Z3308 120),Z4158⟩⟩,⟨⟨Z179,(R u74 Z1322 74),Z2399,Z3719⟩,⟨(R u79 Z545 79),Z1584,(R u114 Z2675 114),Z3931⟩,⟨(R u79 Z813 79),(R u101 Z1889 101),(R (R (R Z3100 u92 92) u122 122) u123 123),Z4060⟩,⟨(R u85 Z1062 85),(R (R u106 Z2164 106) u122 122),Z3339,(R u85 Z1062 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u21 Z1130 21),(R u106 Z2261 106),Z3508⟩,⟨(R u79 Z346 79),(R u85 Z1490 85),Z2437,Z3810⟩,⟨(R u79 Z647 79),(R (R Z1632 u28 28) u64 64),(R u120 Z2794 120),Z3981⟩,⟨(R u114 Z924 114),(R u101 Z1938 101),Z3231,Z4092⟩⟩,⟨⟨Z88,Z1193,Z2343,Z3577⟩,⟨(R u106 (R u74 Z489 74) 106),Z1530,(R u121 (R u114 Z2516 114) 121),Z3880⟩,⟨(R u79 Z759 79),(R (R Z1737 u42 42) u50 50),Z2849,Z4021⟩,⟨Z969,(R u101 Z1996 101),Z3296,Z4135⟩⟩,⟨⟨(R u36 Z150 36),Z1225,(R u106 Z2372 106),Z3654⟩,⟨Z520,Z1551,Z2639,Z3915⟩,⟨Z794,(R Z1814 u100 100),(R u121 Z2941 121),Z4044⟩,⟨(R Z1015 u28 28),(R Z2059 u100 100),Z3318,Z4165⟩⟩,⟨⟨(R Z191 u100 100),Z1358,(R u79 Z2412 79),Z3737⟩,⟨(R u79 Z550 79),Z1588,Z2682,Z3937⟩,⟨Z820,(R u101 Z1894 101),(R u121 Z3132 121),Z4065⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3432,(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u21 Z1144 21),(R Z2274 u100 100),Z3517⟩,⟨Z401,Z1501,(R (R Z2458 u44 44) u64 64),Z3830⟩,⟨Z687,Z1656,(R u114 Z2798 114),Z3990⟩,⟨(R u114 Z929 114),Z1958,(R (R Z3236 u59 59) u64 64),Z4099⟩⟩,⟨⟨(R u1 Z103 1),Z1213,(R Z2354 u42 42),Z3614⟩,⟨(R u74 Z497 74),Z1537,(R (R u114 Z2591 114) u122 122),Z3886⟩,⟨(R u79 Z772 79),Z1765,(R u120 Z2893 120),Z4028⟩,⟨Z979,Z2011,Z3300,Z4140⟩⟩,⟨⟨(R u36 Z157 36),Z1229,Z2379,Z3661⟩,⟨Z532,Z1558,(R Z2645 u123 123),Z3920⟩,⟨(R u79 Z805 79),(R u36 Z1837 36),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4049⟩,⟨(R Z1036 u92 92),(R u121 Z2102 121),Z3322,(R Z1036 u92 92)⟩⟩,⟨⟨Z286,(R (R Z1366 u28 28) u59 59),Z2416,Z3752⟩,⟨(R u79 Z556 79),(R u79 Z1595 79),(R u120 Z2691 120),Z3943⟩,⟨Z829,(R u101 (R Z1904 u69 69) 101),(R u121 Z3144 121),Z4072⟩,⟨(R u21 Z1080 21),Z2203,Z3437,(R u21 Z1080 21)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u85 Z1166 85),(R u101 Z2311 101),Z3545⟩,⟨Z405,Z1512,Z2472,Z3861⟩,⟨(R Z697 u10 10),(R u37 (R u1 Z1666 1) 37),Z2826,Z4006⟩,⟨Z945,(R u37 Z1969 37),(R Z3260 u123 123),Z4124⟩⟩,⟨⟨(R u65 Z118 65),(R u120 Z1217 120),(R u106 Z2362 106),Z3619⟩,⟨(R u74 Z502 74),Z1541,Z2604,Z3901⟩,⟨(R u79 Z776 79),(R u36 Z1774 36),(R u120 Z2906 120),Z4033⟩,⟨(R Z984 u81 81),(R Z2035 u56 56),(R u120 Z3304 120),Z4152⟩⟩,⟨⟨(R u36 Z161 36),(R u121 Z1277 121),Z2387,Z3668⟩,⟨Z541,Z1571,Z2656,Z3925⟩,⟨(R u79 Z809 79),(R (R u36 Z1843 36) u44 44),Z3052,Z4055⟩,⟨(R Z1040 u92 92),(R u106 Z2154 106),Z3328,(R Z1040 u92 92)⟩⟩,⟨⟨Z293,(R (R Z1390 u92 92) u123 123),(R u79 Z2421 79),Z3762⟩,⟨(R (R (R Z588 u10 10) u28 28) u44 44),(R u79 Z1599 79),(R u101 (R u85 Z2742 85) 101),Z3948⟩,⟨Z894,(R u37 Z1908 37),(R (R Z3182 u61 61) u64 64),Z4077⟩,⟨(R u85 Z1105 85),(R Z2220 u123 123),Z3451,(R u85 Z1105 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1110 85),(R u106 Z2253 106),Z3501⟩,⟨(R u79 Z335 79),(R u85 Z1482 85),(R u79 Z2428 79),Z3789⟩,⟨Z618,(R (R Z1629 u28 28) u64 64),(R u120 (R u114 Z2791 114) 120),Z3958⟩,⟨Z921,(R u101 Z1934 101),(R Z3209 u122 122),Z4086⟩⟩,⟨⟨(R u74 (R u65 Z69 65) 74),Z1180,Z2332,Z3570⟩,⟨(R u74 (R u65 Z440 65) 74),Z1519,Z2485,Z3868⟩,⟨(R u74 Z715 74),(R u101 (R u65 Z1704 65) 101),(R u120 Z2840 120),Z4018⟩,⟨Z962,(R u101 Z1987 101),Z3293,Z4131⟩⟩,⟨⟨Z139,Z1222,Z2369,Z3641⟩,⟨Z512,Z1546,(R Z2619 u59 59),Z3909⟩,⟨Z791,Z1810,(R u120 Z2911 120),Z4040⟩,⟨(R Z1011 u28 28),Z2052,Z3309,Z4159⟩⟩,⟨⟨Z181,(R u74 Z1331 74),(R Z2408 u15 15),Z3721⟩,⟨Z546,(R u79 Z1585 79),(R u114 Z2677 114),Z3933⟩,⟨Z817,(R u101 Z1890 101),(R (R (R Z3101 u92 92) u122 122) u123 123),Z4062⟩,⟨(R u85 Z1064 85),Z2170,Z3341,(R u85 Z1064 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u21 Z1131 21),(R u106 Z2262 106),Z3510⟩,⟨Z353,(R u85 Z1493 85),Z2444,Z3820⟩,⟨(R u79 Z648 79),(R Z1653 u92 92),(R u120 Z2795 120),Z3983⟩,⟨(R u114 Z925 114),(R u101 Z1939 101),(R (R (R Z3232 u59 59) u61 61) u64 64),Z4093⟩⟩,⟨⟨(R u1 Z90 1),Z1199,Z2344,Z3578⟩,⟨(R u106 (R u74 Z492 74) 106),Z1532,(R u114 Z2573 114),Z3881⟩,⟨(R u79 Z760 79),(R u114 (R u106 Z1755 106) 114),Z2850,Z4024⟩,⟨Z970,(R u101 Z1997 101),Z3297,Z4136⟩⟩,⟨⟨Z152,(R u120 Z1226 120),(R u106 Z2373 106),Z3656⟩,⟨Z521,Z1553,(R Z2641 u123 123),Z3916⟩,⟨Z795,(R u36 Z1824 36),(R u121 Z2942 121),Z4045⟩,⟨Z1016,(R u121 (R u106 Z2093 106) 121),Z3319,Z4166⟩⟩,⟨⟨Z247,(R (R (R Z1363 u25 25) u28 28) u59 59),Z2413,Z3746⟩,⟨(R u79 Z551 79),(R u79 Z1589 79),(R u120 (R u114 Z2684 114) 120),Z3938⟩,⟨Z821,(R u101 Z1895 101),(R u121 Z3137 121),Z4066⟩,⟨Z1076,(R (R Z2195 u44 44) u59 59),Z3433,Z1076⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1156 85),Z2276,Z3521⟩,⟨Z402,Z1503,(R (R Z2460 u44 44) u64 64),Z3854⟩,⟨(R Z692 u10 10),(R Z1657 u92 92),Z2806,Z3997⟩,⟨(R Z930 u81 81),(R u37 Z1959 37),Z3241,Z4100⟩⟩,⟨⟨(R u1 Z104 1),Z1214,(R u106 Z2356 106),Z3615⟩,⟨(R u106 (R u74 Z498 74) 106),Z1538,(R (R u114 Z2592 114) u122 122),Z3895⟩,⟨(R u79 Z773 79),(R u36 Z1770 36),(R u120 Z2899 120),Z4029⟩,⟨Z980,(R u36 Z2016 36),(R u120 Z3301 120),Z4148⟩⟩,⟨⟨Z158,(R u121 Z1265 121),Z2382,Z3663⟩,⟨(R Z533 u15 15),Z1560,(R Z2646 u123 123),Z3922⟩,⟨(R u79 Z806 79),(R (R u36 Z1839 36) u44 44),(R u58 (R u57 Z2947 57) 58),Z4050⟩,⟨(R Z1037 u92 92),(R u121 Z2106 121),Z3323,(R Z1037 u92 92)⟩⟩,⟨⟨Z287,Z1378,(R u79 Z2417 79),Z3756⟩,⟨(R u79 Z557 79),(R u79 Z1596 79),(R u37 (R u21 Z2710 21) 37),Z3944⟩,⟨(R u21 (R u1 Z836 1) 21),Z1905,(R u121 Z3150 121),Z4073⟩,⟨(R u21 Z1081 21),Z2205,Z3439,(R u21 Z1081 21)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R u85 Z1167 85),(R u101 Z2316 101),Z3550⟩,⟨Z406,Z1513,Z2475,Z3862⟩,⟨(R u74 Z698 74),(R u37 (R u1 Z1672 1) 37),(R Z2829 u56 56),Z4011⟩,⟨Z946,(R u37 Z1970 37),(R Z3262 u123 123),Z4126⟩⟩,⟨⟨(R u65 Z127 65),(R u120 Z1218 120),Z2365,Z3620⟩,⟨(R u106 (R u74 Z503 74) 106),Z1542,Z2613,Z3902⟩,⟨Z777,Z1785,(R u120 Z2907 120),Z4034⟩,⟨(R Z985 u81 81),(R u120 Z2045 120),(R u120 Z3305 120),Z4153⟩⟩,⟨⟨Z172,Z1288,Z2388,Z3670⟩,⟨Z542,Z1580,(R u36 Z2657 36),Z3926⟩,⟨(R u79 Z810 79),(R (R u36 Z1844 36) u44 44),(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64),Z4056⟩,⟨(R Z1041 u92 92),(R u106 (R u74 Z2156 74) 106),Z3333,(R Z1041 u92 92)⟩⟩,⟨⟨(R Z294 u69 69),(R (R Z1391 u92 92) u123 123),(R u79 Z2424 79),Z3763⟩,⟨(R (R (R Z589 u10 10) u28 28) u44 44),Z1601,(R u101 (R u85 Z2745 85) 101),Z3951⟩,⟨Z895,(R u37 Z1909 37),Z3204,Z4078⟩,⟨(R u85 Z1106 85),(R Z2221 u123 123),Z3452,(R u85 Z1106 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u85 Z1111 85),Z2255,Z3505⟩,⟨(R u79 Z343 79),(R u85 Z1487 85),Z2429,Z3791⟩,⟨(R (R Z644 u5 5) u15 15),(R Z1630 u64 64),(R u120 (R u114 Z2792 114) 120),Z3959⟩,⟨(R u114 Z922 114),(R u101 Z1936 101),(R Z3210 u122 122),Z4089⟩⟩,⟨⟨(R u74 (R u65 Z70 65) 74),Z1182,Z2333,Z3572⟩,⟨(R u74 Z486 74),Z1527,Z2486,Z3874⟩,⟨Z721,Z1712,(R u120 Z2841 120),Z4019⟩,⟨Z967,(R u101 Z1988 101),Z3294,Z4132⟩⟩,⟨⟨Z141,(R u120 Z1223 120),Z2370,Z3645⟩,⟨Z515,Z1547,Z2630,Z3912⟩,⟨Z792,Z1811,(R u121 Z2939 121),Z4041⟩,⟨(R Z1013 u28 28),(R u120 Z2053 120),(R u120 Z3310 120),Z4160⟩⟩,⟨⟨Z184,(R (R Z1336 u92 92) u122 122),Z2409,Z3722⟩,⟨Z547,Z1586,(R u120 Z2678 120),Z3934⟩,⟨Z818,(R u101 Z1891 101),(R (R (R Z3102 u92 92) u122 122) u123 123),Z4063⟩,⟨(R u85 Z1066 85),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3424,(R u85 Z1066 85)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R u21 Z1133 21),(R u106 Z2265 106),Z3512⟩,⟨Z388,Z1496,Z2450,Z3823⟩,⟨(R Z669 u69 69),(R Z1654 u92 92),(R u114 Z2796 114),Z3985⟩,⟨(R u114 Z927 114),(R u101 Z1940 101),(R (R (R Z3233 u59 59) u61 61) u64 64),Z4097⟩⟩,⟨⟨(R u1 Z91 1),(R Z1205 u56 56),Z2345,Z3579⟩,⟨(R u106 (R u74 Z495 74) 106),Z1533,(R (R u114 Z2588 114) u122 122),Z3883⟩,⟨(R u79 Z770 79),(R u106 Z1756 106),Z2858,Z4025⟩,⟨Z971,(R u101 Z1998 101),(R u120 Z3298 120),Z4138⟩⟩,⟨⟨Z155,(R u120 Z1227 120),(R u106 Z2374 106),Z3658⟩,⟨Z522,Z1554,(R Z2642 u123 123),Z3917⟩,⟨Z796,(R u36 Z1825 36),(R u121 Z2943 121),Z4047⟩,⟨Z1022,(R u121 (R u106 Z2096 106) 121),Z3320,Z4167⟩⟩,⟨⟨Z284,(R (R (R Z1364 u25 25) u28 28) u59 59),Z2414,Z3747⟩,⟨Z554,(R u79 Z1591 79),(R u120 (R u114 Z2686 114) 120),Z3939⟩,⟨Z822,(R u101 Z1896 101),(R u121 Z3138 121),Z4069⟩,⟨(R u21 Z1077 21),(R (R Z2196 u41 41) u59 59),Z3434,(R u21 Z1077 21)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u85 Z1157 85),(R (R Z2299 u41 41) u61 61),Z3524⟩,⟨Z403,Z1504,(R (R Z2461 u44 44) u64 64),Z3858⟩,⟨(R Z693 u10 10),(R Z1658 u92 92),Z2823,Z3999⟩,⟨Z936,(R u37 Z1960 37),(R Z3258 u123 123),Z4101⟩⟩,⟨⟨(R u65 Z116 65),(R u120 Z1215 120),Z2358,Z3616⟩,⟨(R u106 (R u74 Z500 74) 106),Z1539,(R (R u114 Z2593 114) u122 122),Z3896⟩,⟨(R u79 Z774 79),(R u36 Z1771 36),(R u120 Z2902 120),Z4031⟩,⟨Z982,(R u36 Z2022 36),Z3302,Z4149⟩⟩,⟨⟨(R u36 Z159 36),(R u121 Z1268 121),Z2383,Z3665⟩,⟨(R Z538 u15 15),Z1562,Z2647,Z3923⟩,⟨(R u79 Z807 79),(R (R u36 Z1840 36) u44 44),(R u58 (R u57 Z2950 57) 58),Z4051⟩,⟨Z1038,(R u121 Z2109 121),Z3325,Z1038⟩⟩,⟨⟨Z288,Z1384,(R u79 Z2418 79),Z3758⟩,⟨Z558,Z1597,(R u37 (R u21 Z2716 21) 37),Z3945⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1906 37),Z3155,Z4074⟩,⟨(R u85 Z1103 85),(R Z2217 u123 123),Z3447,(R u85 Z1103 85)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R u85 Z1168 85),(R u101 Z2317 101),Z3564⟩,⟨(R u1 Z417 1),Z1514,Z2482,Z3863⟩,⟨Z701,(R u101 (R u65 Z1692 65) 101),(R u120 Z2837 120),Z4013⟩,⟨Z954,(R u37 Z1972 37),(R Z3263 u123 123),Z4127⟩⟩,⟨⟨(R u65 Z128 65),Z1219,(R u106 Z2366 106),Z3632⟩,⟨(R u106 (R u74 Z504 74) 106),Z1543,(R (R Z2615 u49 49) u59 59),Z3903⟩,⟨Z788,Z1791,(R u120 Z2908 120),Z4035⟩,⟨(R Z988 u81 81),Z2046,Z3306,Z4156⟩⟩,⟨⟨Z173,(R (R (R Z1309 u10 10) u25 25) u28 28),Z2390,Z3689⟩,⟨(R u79 Z543 79),(R u79 Z1582 79),(R u36 Z2667 36),Z3927⟩,⟨(R u79 Z811 79),(R u37 Z1879 37),Z3095,Z4058⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u106 (R u74 Z2158 74) 106),Z3335,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R Z298 u69 69),(R (R Z1392 u92 92) u123 123),Z2425,Z3764⟩,⟨(R (R Z590 u28 28) u44 44),Z1606,(R u101 (R u85 Z2746 85) 101),Z3952⟩,⟨Z897,(R u37 Z1910 37),(R Z3205 u122 122),Z4083⟩,⟨(R u85 Z1107 85),(R Z2222 u123 123),Z3454,(R u85 Z1107 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1129,Z2259,Z3506⟩,⟨(R u79 Z344 79),(R u85 Z1488 85),Z2435,Z3792⟩,⟨(R u79 Z645 79),(R (R Z1631 u28 28) u64 64),(R u120 Z2793 120),Z3960⟩,⟨Z923,(R u101 Z1937 101),Z3211,Z4090⟩⟩,⟨⟨(R u65 Z71 65),Z1187,Z2339,Z3575⟩,⟨(R u74 Z488 74),Z1529,Z2487,Z3875⟩,⟨(R u79 Z751 79),(R u36 Z1725 36),(R u120 Z2842 120),Z4020⟩,⟨Z968,(R u101 Z1995 101),(R u120 Z3295 120),Z4134⟩⟩,⟨⟨Z149,(R u120 Z1224 120),Z2371,Z3652⟩,⟨Z516,Z1550,Z2636,Z3913⟩,⟨Z793,(R Z1813 u100 100),(R u121 Z2940 121),Z4043⟩,⟨(R Z1014 u28 28),(R u120 Z2057 120),Z3317,Z4161⟩⟩,⟨⟨(R Z189 u100 100),Z1341,Z2411,Z3724⟩,⟨Z548,(R u79 Z1587 79),(R u120 Z2680 120),Z3935⟩,⟨Z819,(R u101 Z1892 101),(R (R Z3104 u92 92) u122 122),Z4064⟩,⟨(R u85 Z1068 85),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3427,(R u85 Z1068 85)⟩⟩⟩,⟨⟨⟨Z35,(R u21 Z1142 21),Z2268,Z3515⟩,⟨Z400,Z1500,(R (R Z2456 u44 44) u64 64),Z3825⟩,⟨Z671,(R Z1655 u92 92),(R u114 Z2797 114),Z3987⟩,⟨(R u114 Z928 114),Z1957,(R (R (R Z3234 u59 59) u61 61) u64 64),Z4098⟩⟩,⟨⟨(R u1 Z102 1),(R Z1206 u56 56),Z2349,Z3613⟩,⟨(R u74 Z496 74),Z1536,(R (R u114 Z2589 114) u122 122),Z3885⟩,⟨(R u79 Z771 79),(R u114 (R u106 Z1758 106) 114),(R u120 Z2887 120),Z4027⟩,⟨Z972,Z2009,(R u120 Z3299 120),Z4139⟩⟩,⟨⟨(R u36 Z156 36),(R u120 Z1228 120),Z2375,Z3660⟩,⟨Z528,Z1557,(R Z2644 u123 123),Z3918⟩,⟨Z797,(R u36 Z1828 36),(R u121 Z2944 121),Z4048⟩,⟨Z1034,(R u121 (R u106 Z2100 106) 121),Z3321,Z1034⟩⟩,⟨⟨Z285,(R (R (R Z1365 u25 25) u28 28) u59 59),(R u79 Z2415 79),Z3749⟩,⟨(R u79 Z555 79),Z1592,(R u114 Z2688 114),Z3941⟩,⟨Z823,(R u101 Z1898 101),(R u121 Z3143 121),Z4070⟩,⟨(R u21 Z1078 21),Z2201,Z3436,(R u21 Z1078 21)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u85 Z1159 85),(R u101 Z2304 101),Z3525⟩,⟨Z404,Z1511,Z2467,Z3860⟩,⟨(R Z694 u10 10),Z1659,Z2824,Z4003⟩,⟨Z943,(R u37 Z1961 37),(R Z3259 u123 123),Z4102⟩⟩,⟨⟨(R u65 Z117 65),Z1216,(R u106 Z2361 106),Z3618⟩,⟨(R u106 (R u74 Z501 74) 106),Z1540,Z2594,Z3900⟩,⟨(R u79 Z775 79),(R u36 Z1773 36),(R u120 Z2903 120),Z4032⟩,⟨(R Z983 u81 81),(R u36 Z2029 36),Z3303,Z4151⟩⟩,⟨⟨(R u36 Z160 36),(R u121 Z1274 121),Z2385,Z3666⟩,⟨(R u79 Z539 79),Z1566,(R u36 Z2655 36),Z3924⟩,⟨(R u79 Z808 79),(R (R u36 Z1842 36) u44 44),(R u58 (R u57 Z2953 57) 58),Z4052⟩,⟨(R Z1039 u92 92),(R u106 Z2145 106),Z3327,(R Z1039 u92 92)⟩⟩,⟨⟨Z289,(R (R Z1389 u92 92) u123 123),Z2420,Z3760⟩,⟨Z565,(R u79 Z1598 79),(R u101 (R u85 Z2736 85) 101),Z3946⟩,⟨Z883,(R u37 Z1907 37),Z3158,Z4076⟩,⟨(R u85 Z1104 85),(R Z2219 u123 123),Z3449,(R u85 Z1104 85)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u85 Z1170 85),Z2325,Z3566⟩,⟨(R u74 (R u65 Z434 65) 74),Z1515,Z2483,Z3864⟩,⟨(R u74 Z702 74),(R u101 (R u65 Z1698 65) 101),(R u120 Z2838 120),Z4015⟩,⟨Z957,(R u101 Z1985 101),Z3291,Z4128⟩⟩,⟨⟨(R u65 Z129 65),Z1220,(R u106 Z2367 106),Z3635⟩,⟨(R u106 (R u74 Z505 74) 106),Z1544,(R (R Z2616 u49 49) u59 59),Z3904⟩,⟨Z789,Z1808,(R u120 Z2909 120),Z4036⟩,⟨Z989,(R u120 Z2047 120),(R u120 Z3307 120),Z4157⟩⟩,⟨⟨Z175,Z1319,Z2394,Z3716⟩,⟨(R u79 Z544 79),Z1583,(R u120 (R u114 Z2674 114) 120),Z3930⟩,⟨(R u79 Z812 79),(R u37 (R Z1888 u5 5) 37),(R (R Z3099 u122 122) u123 123),Z4059⟩,⟨(R u85 Z1060 85),(R u106 (R u74 Z2161 74) 106),Z3337,(R u85 Z1060 85)⟩⟩,⟨⟨(R u79 Z331 79),(R Z1393 u123 123),(R u79 Z2426 79),Z3784⟩,⟨(R (R (R Z591 u10 10) u28 28) u44 44),Z1614,(R (R Z2776 u50 50) u56 56),Z3954⟩,⟨(R Z908 u50 50),(R u101 Z1932 101),(R Z3206 u122 122),Z4084⟩,⟨(R u85 Z1108 85),(R u106 Z2250 106),Z3458,(R u85 Z1108 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
