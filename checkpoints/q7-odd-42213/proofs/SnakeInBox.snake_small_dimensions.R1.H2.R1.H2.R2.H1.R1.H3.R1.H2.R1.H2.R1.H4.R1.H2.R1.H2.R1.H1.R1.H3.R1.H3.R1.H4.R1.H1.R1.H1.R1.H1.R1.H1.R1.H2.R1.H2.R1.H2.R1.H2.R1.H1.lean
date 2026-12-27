import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s2742652 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9664225296) (lf 57349) (lf 57349)) (lf 1433763) (lf 16040730831) (lf 69826572574767)) (node (node (lf 92918464454789) (lf 15436374118) (lf 92918464454789) (lf 92918464454789)) (lf 1466419) (lf 9076798002144061571270) (lf 16577781975)) (node (node (lf 118207768879251) (lf 16107724912) (lf 118207768879251) (lf 118207768879251)) (lf 12685107381) (lf 15101321431) (lf 141304224751857)) (node (lf 319523) (lf 127008023109831) (lf 60480052543558) (lf 3195197))) (node (node (node (lf 873787397950718084) (lf 92369177608216) (lf 873787397950718084) (lf 873787397950718084)) (lf 11611185293) (lf 62128917192777) (lf 8855513644349823500462)) (node (node (lf 113811198697607) (lf 11275165736) (lf 113811198697607) (lf 113811198697607)) (lf 29140413874196) (lf 6376104027) (lf 17114816731)) (node (node (lf 18143619751945) (lf 17046683720) (lf 18143619751945) (lf 18143619751945)) (lf 17114325167) (lf 53332555735073) (lf 3293443)) (node (lf 88255274378863047984037892) (lf 745549) (lf 128108608659625) (lf 3211591))) (node (node (node (lf 13221666949) (lf 286748) (lf 13221666949) (lf 13221666949)) (lf 12819226791) (lf 1080978823360118928) (lf 132507057856689)) (node (node (lf 1812127763) (lf 131953475846196) (lf 1812127763) (lf 1812127763)) (lf 1482921) (lf 53332555816989) (lf 139104127525053)) (node (node (lf 51129505521685) (lf 138553498501216) (lf 51129505521685) (lf 51129505521685)) (lf 2105521) (lf 9445746397716005191840) (lf 3293467)) (node (lf 127005875314855) (lf 1053962173398220994) (lf 1958123) (lf 3227987))) (node (node (node (lf 13356032135) (lf 16912449564) (lf 13356032135) (lf 13356032135)) (lf 11879702697) (lf 120960776290452) (lf 2023651)) (node (node (lf 29138736029701) (lf 17047142526) (lf 29138736029701) (lf 29138736029701)) (lf 12819341499) (lf 1826911) (lf 9445881521099734106334)) (node (node (lf 18143888220177) (lf 16108052592) (lf 18143888220177) (lf 18143888220177)) (lf 11953940561512599404548) (lf 55531914428452) (lf 3162411)) (node (lf 128104984289447) (lf 15906611405) (lf 132507057823949) (lf 3342701)))) (node (node (node (node (lf 286727) (lf 123154966773776) (lf 286727) (lf 286727)) (lf 1053944579064430754) (lf 13893165199) (lf 110621361578709332567638062)) (node (node (lf 9887797121270329483268) (lf 16644333688) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12282405043) (lf 9076798002144061472918) (lf 16712130777)) (node (node (lf 118209782161559) (lf 16913031292) (lf 118209782161559) (lf 118209782161559)) (lf 16980091061) (lf 140202699612375) (lf 17249050865)) (node (lf 1368227) (lf 963883583311200390) (lf 131407277777095) (lf 3162431))) (node (node (node (lf 4630585349) (lf 13087473688) (lf 4630585349) (lf 4630585349)) (lf 15906218125) (lf 101553310987325458780586000) (lf 62129856946257)) (node (node (lf 44532435656713) (lf 138549740404776) (lf 44532435656713) (lf 44532435656713)) (lf 12148056213) (lf 8255168603) (lf 68727732019293)) (node (node (lf 17593863929864) (lf 14362173526) (lf 17593863929864) (lf 17593863929864)) (lf 17114325179) (lf 53332488618016) (lf 3178765)) (node (lf 125905424130181) (lf 745539) (lf 136905372803301) (lf 3162443))) (node (node (node (lf 2617319431) (lf 1490972) (lf 2617319431) (lf 2617319431)) (lf 16040452239) (lf 12470404365078690807826) (lf 8892402629997261095088)) (node (node (lf 10134659219) (lf 1491011) (lf 10134659219) (lf 10134659219)) (lf 2039977) (lf 68725987057693) (lf 1139548160517701820)) (node (node (lf 3394345040695296950284) (lf 15772450916) (lf 3394345040695296950284) (lf 3394345040695296950284)) (lf 565315) (lf 1859683) (lf 3293473)) (node (lf 127005875298439) (lf 7315529805) (lf 68727060930661) (lf 3277149))) (node (node (node (lf 40134925950983) (lf 12080930868) (lf 40134925950983) (lf 40134925950983)) (lf 132503030849681) (lf 1761367) (lf 2056403)) (node (node (lf 10268876947) (lf 14362894422) (lf 10268876947) (lf 10268876947)) (lf 16845856923) (lf 69825498701911) (lf 9445881518900173848766)) (node (node (lf 1297054836503805968) (lf 16913358972) (lf 1297054836503805968) (lf 1297054836503805968)) (lf 1026932878448541828) (lf 128108474179749) (lf 3309867)) (node (lf 8560081976655523119240) (lf 1695823) (lf 132507057627309) (lf 3285391)))) (node (node (node (node (lf 1204357) (lf 15771762704) (lf 1204357) (lf 1204357)) (lf 7315267629) (lf 53331750412361) (lf 132507192058031)) (node (node (lf 112161729912964) (lf 12215189544) (lf 112161729912964) (lf 112161729912964)) (lf 6863008549520194945170) (lf 14564384921) (lf 8523849851)) (node (node (lf 12282159239) (lf 15033172040) (lf 12282159239) (lf 12282159239)) (lf 1564735) (lf 14967038159) (lf 17249018081)) (node (lf 29140078370853) (lf 40136939708425) (lf 9076870068535266394310) (lf 3326271))) (node (node (node (lf 9463472261) (lf 125354526933016) (lf 9463472261) (lf 9463472261)) (lf 4228259887) (lf 123709085573265) (lf 62129789829200)) (node (node (lf 7674638247921714299016) (lf 13087703092) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 9076653868811560468630) (lf 16846135515) (lf 68727664902236)) (node (node (lf 7969714099905612644488) (lf 138552827412566) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 17114325167) (lf 123709890961617) (lf 3195157)) (node (lf 8412526037914533249156) (lf 1679555) (lf 1117024664621465768) (lf 3293515))) (node (node (node (lf 4765048839) (lf 14362001436) (lf 4765048839) (lf 4765048839)) (lf 62125695688745) (lf 14698602707) (lf 1007715)) (node (node (lf 12013723795) (lf 15033876576) (lf 12013723795) (lf 12013723795)) (lf 4228358203) (lf 15101305051) (lf 69827176546398)) (node (node (lf 14966595727) (lf 139653278580836) (lf 14966595727) (lf 14966595727)) (lf 1614019) (lf 8634112179769926238370) (lf 3227941)) (node (lf 26940786663461) (lf 3984911095072614285324) (lf 68727060930605) (lf 3318163))) (node (node (node (lf 40134925950981) (lf 1335363) (lf 40134925950981) (lf 40134925950981)) (lf 11879686289) (lf 51682885648406) (lf 1728691)) (node (node (lf 12147925125) (lf 15302418532) (lf 12147925125) (lf 12147925125)) (lf 68723570860085) (lf 12913153249393756520526) (lf 141304359002337)) (node (node (lf 15100813465) (lf 138554572243056) (lf 15100813465) (lf 15100813465)) (lf 56630687899719) (lf 1044961022799544484) (lf 3244337)) (node (lf 483375) (lf 6375989319) (lf 8855504637150434525356) (lf 3187075)))) (node (node (node (node (lf 1335431) (lf 139647641436176) (lf 1335431) (lf 1335431)) (lf 11879686309) (lf 53331750395977) (lf 140203773452495)) (node (node (lf 13892722831) (lf 117659019165736) (lf 13892722831) (lf 13892722831)) (lf 29140480991253) (lf 15101272217) (lf 8523833403)) (node (node (lf 1253401) (lf 1925192) (lf 1253401) (lf 1253401)) (lf 12819292335) (lf 1843297) (lf 3195139)) (node (lf 55528088969221) (lf 40136872591368) (lf 9076870068535266164902) (lf 3227973))) (node (node (node (lf 10000375941) (lf 131951596797976) (lf 10000375941) (lf 10000375941)) (lf 7449600047) (lf 132505178579089) (lf 62129655382064)) (node (node (lf 1204243) (lf 125356405981236) (lf 1204243) (lf 1204243)) (lf 1499289) (lf 16846119067) (lf 68726725247036)) (node (node (lf 119859250946194) (lf 15033262176) (lf 119859250946194) (lf 119859250946194)) (lf 2105535) (lf 123709890896033) (lf 3211543)) (node (lf 56627600613383) (lf 1794255) (lf 909419) (lf 3260753))) (node (node (node (lf 11208351879) (lf 876572) (lf 11208351879) (lf 11208351879)) (lf 62125695672337) (lf 14832836805) (lf 811059)) (node (node (lf 29138736029715) (lf 1925302) (lf 29138736029715) (lf 29138736029715)) (lf 4228341811) (lf 16980386013) (lf 141304358887647)) (node (node (lf 999903581619568782) (lf 136354877866086) (lf 999903581619568782) (lf 999903581619568782)) (lf 1613893) (lf 55531981545509) (lf 3211559)) (node (lf 22542538801160) (lf 14027432077) (lf 110016382146554406048989228) (lf 3309923))) (node (node (node (lf 40134926082057) (lf 14362632278) (lf 40134926082057) (lf 40134926082057)) (lf 16174686377) (lf 122610110881943) (lf 16712130775)) (node (node (lf 47830433718279) (lf 1925187) (lf 47830433718279) (lf 47830433718279)) (lf 68723570810909) (lf 140202833862875) (lf 17249067257)) (node (node (lf 10805780625) (lf 139654889193596) (lf 10805780625) (lf 10805780625)) (lf 56630687883271) (lf 61029808365639) (lf 3227955)) (node (lf 1433773) (lf 7449731087) (lf 69826572574823) (lf 10939924496))))) (node (node (node (node (node (lf 155653) (lf 13087408144) (lf 155653) (lf 155653)) (lf 1532079) (lf 14027448463) (lf 69826438291535)) (node (node (lf 92919001391241) (lf 1335403) (lf 92919001391241) (lf 92919001391241)) (lf 3959857203) (lf 8191327264458147414166) (lf 16577781943)) (node (node (lf 10268893319) (lf 16643981379) (lf 10268893319) (lf 10268893319)) (lf 16980091067) (lf 140202833862863) (lf 141304224751841)) (node (lf 417827) (lf 118211393151111) (lf 60480052543526) (lf 3277117))) (node (node (node (lf 1089541) (lf 98966247473176) (lf 1089541) (lf 1089541)) (lf 15906218149) (lf 53331750363153) (lf 9372026984762365821102)) (node (node (lf 13892968591) (lf 15771959336) (lf 13892968591) (lf 13892968591)) (lf 32988905898004) (lf 6241869907) (lf 17114816699)) (node (node (lf 17593863946260) (lf 123159664394326) (lf 17593863946260) (lf 17593863946260)) (lf 2089151) (lf 53332622934096) (lf 3326211)) (node (lf 88255274414894044026257412) (lf 876621) (lf 136905372803303) (lf 3227975))) (node (node (node (lf 13221798021) (lf 1335324) (lf 13221798021) (lf 13221798021)) (lf 11745419407) (lf 1728595) (lf 132507057660081)) (node (node (lf 3422740499) (lf 136351522422836) (lf 3422740499) (lf 3422740499)) (lf 1482905) (lf 68725718605853) (lf 1153060609606910172)) (node (node (lf 33537319477261) (lf 139653010145376) (lf 33537319477261) (lf 33537319477261)) (lf 2105505) (lf 9445746397716005126304) (lf 3178785)) (node (lf 127004935774343) (lf 1679437) (lf 1925347) (lf 3277139))) (node (node (node (lf 1122313) (lf 17046683676) (lf 1122313) (lf 1122313)) (lf 132503030849705) (lf 118761350267028) (lf 2023635)) (node (node (lf 29139004465157) (lf 589891) (lf 29139004465157) (lf 29139004465157)) (lf 12685107355) (lf 53332690034775) (lf 9445881521099734106302)) (node (node (lf 53328528777241) (lf 16643981419) (lf 53328528777241) (lf 53328528777241)) (lf 15369609413) (lf 59380406452260) (lf 3195179)) (node (lf 11342766217) (lf 14832738445) (lf 132507057823917) (lf 3162479)))) (node (node (node (node (lf 548871) (lf 125353990062096) (lf 548871) (lf 548871)) (lf 1417261) (lf 16040845519) (lf 110621361574202983892762670)) (node (node (lf 95117487743109) (lf 16912769148) (lf 95117487743109) (lf 95117487743109)) (lf 12550856883) (lf 9076798001593970114710) (lf 16712016089)) (node (node (lf 12282159251) (lf 17046683715) (lf 12282159251) (lf 12282159251)) (lf 16980091053) (lf 14967070935) (lf 17249050849)) (node (lf 1466531) (lf 1035941177349128326) (lf 131407277777063) (lf 3211583))) (node (node (node (lf 2483200005) (lf 10201137176) (lf 2483200005) (lf 2483200005)) (lf 8707709976289488437388) (lf 101553901283135817486237712) (lf 62129856946225)) (node (node (lf 44533509529617) (lf 139649252048936) (lf 44533509529617) (lf 44533509529617)) (lf 846776247694688404) (lf 6376087579) (lf 68727732019261)) (node (node (lf 10805780629) (lf 15772336214) (lf 10805780629) (lf 10805780629)) (lf 12819292335) (lf 123710025212121) (lf 3195149)) (node (lf 125906229502117) (lf 876635) (lf 132506789388457) (lf 3195211))) (node (node (node (lf 4764803079) (lf 548892) (lf 4764803079) (lf 4764803079)) (lf 8781505959783715618958) (lf 1761491) (lf 9445818464107209818288)) (node (node (lf 10403094675) (lf 1597622) (lf 10403094675) (lf 10403094675)) (lf 2039961) (lf 68725718491165) (lf 1153060608667254972)) (node (node (lf 3394471143134332141588) (lf 131956697071716) (lf 3394471143134332141588) (lf 3394471143134332141588)) (lf 581699) (lf 6913040483) (lf 3326241)) (node (lf 6715398561535624495238) (lf 6241755205) (lf 62129722662989) (lf 3293533))) (node (node (node (lf 13745036271621) (lf 1490979) (lf 13745036271621) (lf 13745036271621)) (lf 11879686313) (lf 52232641470535) (lf 2056371)) (node (node (lf 12147925139) (lf 15033172035) (lf 12147925139) (lf 12147925139)) (lf 9224227824150620029082) (lf 69825498701903) (lf 9408965512754617893054)) (node (node (lf 1297089471455658000) (lf 17046683755) (lf 1297089471455658000) (lf 1297089471455658000)) (lf 1630279) (lf 130307497435301) (lf 3326251)) (node (lf 385069) (lf 5436465223) (lf 139104127590605) (lf 3309935)))) (node (node (node (node (lf 1335429) (lf 131951059927056) (lf 1335429) (lf 1335429)) (lf 4094009381) (lf 62127843434569) (lf 140203907735759)) (node (node (lf 9731956871) (lf 11274838056) (lf 9731956871) (lf 9731956871)) (lf 1482805) (lf 136904298930391) (lf 8389615707)) (node (node (lf 14429642887) (lf 15301640264) (lf 14429642887) (lf 14429642887)) (lf 174826577149998) (lf 17114587351) (lf 17248952545)) (node (lf 55528357437477) (lf 44535120453641) (lf 9076870068535266394278) (lf 3350935))) (node (node (node (lf 10000343173) (lf 126454038577176) (lf 10000343173) (lf 10000343173)) (lf 7449485359) (lf 132505178595473) (lf 62129789829168)) (node (node (lf 7674638256168252850316) (lf 12080185396) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1499317) (lf 14832853147) (lf 68727664902204)) (node (node (lf 1270064576834273307) (lf 139652339056726) (lf 1270064576834273307) (lf 1270064576834273307)) (lf 1564861) (lf 141302345474265) (lf 3277077)) (node (lf 1368103) (lf 1794253) (lf 1117024664621449384) (lf 3342667))) (node (node (node (lf 10134560903) (lf 15033171996) (lf 10134560903) (lf 10134560903)) (lf 62125695688721) (lf 14430134419) (lf 1007699)) (node (node (lf 7748434236364146507923) (lf 15302312036) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 4094124083) (lf 139103322218715) (lf 69827176546366)) (node (node (lf 855771900466610318) (lf 15435915366) (lf 855771900466610318) (lf 855771900466610318)) (lf 1630403) (lf 1876069) (lf 3309861)) (node (lf 26940786663433) (lf 14027432133) (lf 62129722466349) (lf 3162467))) (node (node (node (lf 22541666230281) (lf 1597603) (lf 22541666230281) (lf 22541666230281)) (lf 16174686381) (lf 47834259308566) (lf 1126035161941164210)) (node (node (lf 810731505810817156) (lf 15435874371) (lf 810731505810817156) (lf 810731505810817156)) (lf 68723570860061) (lf 12913288357932669026382) (lf 17249067261)) (node (node (lf 1319057) (lf 139654083887216) (lf 1319057) (lf 1319057)) (lf 47833655336967) (lf 1062975421309026468) (lf 3309873)) (node (lf 876591) (lf 7449731143) (lf 9298240007368015970476) (lf 3219847)))) (node (node (node (node (lf 1597575) (lf 10200776728) (lf 1597575) (lf 1597575)) (lf 11879686285) (lf 62127843418185) (lf 140203773452463)) (node (node (lf 113811198713999) (lf 123156577386536) (lf 113811198713999) (lf 113811198713999)) (lf 33538661720085) (lf 16711884953) (lf 17114833147)) (node (node (lf 18143619768341) (lf 16107044936) (lf 18143619768341) (lf 18143619768341)) (lf 1564855) (lf 53332690051153) (lf 3227907)) (node (lf 29140078338053) (lf 43985364631560) (lf 9076870067985174806694) (lf 3293509))) (node (node (node (lf 11074117765) (lf 136349643374616) (lf 11074117765) (lf 11074117765)) (lf 11879702695) (lf 132506252353681) (lf 132507192107217)) (node (node (lf 1543675923) (lf 126455917625396) (lf 1543675923) (lf 1543675923)) (lf 2039991) (lf 9224371956933029675162) (lf 141304224768221)) (node (node (lf 33537319477275) (lf 15772418144) (lf 33537319477275) (lf 33537319477275)) (lf 1548465) (lf 141302345441489) (lf 3227927)) (node (lf 10846892702916925472774) (lf 1925327) (lf 876643) (lf 3293521))) (node (node (node (lf 13355835527) (lf 1925148) (lf 13355835527) (lf 13355835527)) (lf 62125695639569) (lf 14564237461) (lf 679987)) (node (node (lf 29139004465171) (lf 16107618416) (lf 29139004465171) (lf 29139004465171)) (lf 4228341787) (lf 139103322218701) (lf 140204578824415)) (node (node (lf 999903581619536014) (lf 138553901154406) (lf 999903581619536014) (lf 999903581619536014)) (lf 55530505183301) (lf 59930162274341) (lf 3227943)) (node (lf 26391030841352) (lf 14832738501) (lf 110016824881924623630434348) (lf 3342691))) (node (node (node (lf 79791760605864921497911300) (lf 15033720928) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 132503030800529) (lf 119311441649815) (lf 17114783975)) (node (node (lf 1252013892092182534) (lf 1597547) (lf 1252013892092182534) (lf 1252013892092182534)) (lf 68723570745373) (lf 15101321435) (lf 141304358904033)) (node (lf 15100813465) (lf 98530627489893313900199942) (lf 61029808365607) (lf 3277107)) (node (lf 1417379) (lf 4058707078566841466894) (lf 62129856897103) (lf 92368640737296))))) (node (node (node (node (node (lf 286725) (lf 9664266256) (lf 286725) (lf 286725)) (lf 1925295) (lf 14966972615) (lf 69826438291503)) (node (node (lf 756683911430455428) (lf 1925283) (lf 756683911430455428) (lf 756683911430455428)) (lf 3557187603) (lf 9076798002144061571222) (lf 16577650871)) (node (node (lf 14429659287) (lf 16644595832) (lf 14429659287) (lf 14429659287)) (lf 139100906021045) (lf 15101321423) (lf 17249050873)) (node (lf 811043) (lf 127007486173319) (lf 56631426072614) (lf 3309885))) (node (node (node (lf 1409359877) (lf 12215058456) (lf 1409359877) (lf 1409359877)) (lf 12684992653) (lf 62127843385361) (lf 9372022478413690945710)) (node (node (lf 927837190414786694) (lf 131952670539816) (lf 927837190414786694) (lf 927837190414786694)) (lf 12685058213) (lf 8255152219) (lf 16846119099)) (node (node (lf 13745371906056) (lf 125358687682646) (lf 13745371906056) (lf 13745371906056)) (lf 12819325111) (lf 53332622934048) (lf 3350935)) (node (lf 95119098552453) (lf 647235) (lf 132506789404841) (lf 3293511))) (node (node (node (lf 1105927) (lf 11274616860) (lf 1105927) (lf 1105927)) (lf 16040452263) (lf 6107619411) (lf 9445818464107210014928)) (node (node (lf 5570224147) (lf 138550545711156) (lf 5570224147) (lf 5570224147)) (lf 2039989) (lf 68725987057741) (lf 1153060609606910140)) (node (node (lf 51131384602653) (lf 126459138850916) (lf 51131384602653) (lf 51131384602653)) (lf 1153025970829394080) (lf 9445746397715736690848) (lf 3211553)) (node (lf 127005875364007) (lf 5436448837) (lf 2056427) (lf 3178845))) (node (node (node (lf 22541666164743) (lf 11275624488) (lf 22541666164743) (lf 22541666164743)) (lf 11879702673) (lf 120960373522580) (lf 2023603)) (node (node (lf 10182728842672787832836) (lf 1597512) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 12819325083) (lf 69825498701915) (lf 9445881521099733975230)) (node (node (lf 53328528777233) (lf 16644923512) (lf 53328528777233) (lf 53328528777233)) (lf 13758931077) (lf 125909316706469) (lf 3244331)) (node (lf 15637749925) (lf 15906480269) (lf 139104396091597) (lf 3211631)))) (node (node (node (node (lf 9518817198302440767492) (lf 126453501706256) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3288703013) (lf 16040714383) (lf 140203907735783)) (node (node (lf 112709673787525) (lf 17046986878) (lf 112709673787525) (lf 112709673787525)) (lf 12282388627) (lf 15101272279) (lf 1153058410315186392)) (node (node (lf 14429642899) (lf 17047249022) (lf 14429642899) (lf 14429642899)) (lf 139100905971885) (lf 17114587355) (lf 141303956250849)) (node (lf 1859747) (lf 1035945575395639430) (lf 128108608413863) (lf 3277119))) (node (node (node (lf 4630683653) (lf 117657945423896) (lf 4630683653) (lf 4630683653)) (lf 1433647) (lf 101553901350691461298487312) (lf 62129856716849)) (node (node (lf 6493974569610265067656) (lf 12215287860) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12819292311) (lf 4501428942933745877018) (lf 68727731888189)) (node (node (lf 10268876937) (lf 131955757547606) (lf 10268876937) (lf 10268876937)) (lf 140200551833775) (lf 123710025179345) (lf 3326221)) (node (lf 125905692565637) (lf 12175328519692063703106) (lf 1080992019110461608) (lf 3244363))) (node (node (node (lf 2617434119) (lf 1597468) (lf 2617434119) (lf 2617434119)) (lf 1450033) (lf 1794259) (lf 9445818464106941382832)) (node (node (lf 12013707411) (lf 1491016) (lf 12013707411) (lf 12013707411)) (lf 1116992775226982552) (lf 12839366271999406604316) (lf 2089087)) (node (node (lf 3394471143134332141580) (lf 136354743648356) (lf 3394471143134332141580) (lf 3394471143134332141580)) (lf 680003) (lf 106993846205060452603936802) (lf 3178789)) (node (lf 8486285992611741450374) (lf 7315497029) (lf 62129722662957) (lf 3211615))) (node (node (node (lf 22541666164741) (lf 1491107) (lf 22541666164741) (lf 22541666164741)) (lf 97318390276241) (lf 52232641372183) (lf 1859795)) (node (node (lf 10268876933) (lf 15033983072) (lf 10268876933) (lf 10268876933)) (lf 1548349) (lf 69825364451415) (lf 141304359002361)) (node (node (lf 10805780625) (lf 17047576702) (lf 10805780625) (lf 10805780625)) (lf 47834058006599) (lf 1062977070778040516) (lf 3178801)) (node (lf 483373) (lf 6376005711) (lf 139104127590573) (lf 3342703)))) (node (node (node (node (lf 1597573) (lf 136349106503696) (lf 1597573) (lf 1597573)) (lf 7315234853) (lf 44535523123217) (lf 140203907735727)) (node (node (lf 96216999387271) (lf 13087604776) (lf 96216999387271) (lf 96216999387271)) (lf 33538661834789) (lf 123709622509721) (lf 8389615675)) (node (node (lf 14429905047) (lf 15435874376) (lf 14429905047) (lf 14429905047)) (lf 1564859) (lf 17114587343) (lf 3162371)) (node (lf 29139809902597) (lf 44535120437257) (lf 8781695141208057757862) (lf 3178821))) (node (node (node (lf 11074084997) (lf 10201423896) (lf 11074084997) (lf 11074084997)) (lf 4228243495) (lf 132506252353741) (lf 508967238280806448)) (node (node (lf 7674638256168252850312) (lf 117659824472116) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 16711606453) (lf 16846151899) (lf 68727664771132)) (node (node (lf 14698111123) (lf 125359358771296) (lf 14698111123) (lf 14698111123)) (lf 1564849) (lf 123709890961569) (lf 3326229)) (node (lf 25841275035655) (lf 1925325) (lf 1925227) (lf 3178833))) (node (node (node (lf 11208302727) (lf 15301640220) (lf 11208302727) (lf 11208302727)) (lf 26941055115281) (lf 14832836819) (lf 1007667)) (node (node (lf 1220629) (lf 15436529766) (lf 1220629) (lf 1220629)) (lf 4094124059) (lf 16980353243) (lf 69827176415294)) (node (node (lf 999887088542466190) (lf 15772467302) (lf 999887088542466190) (lf 999887088542466190)) (lf 1728707) (lf 59930162520133) (lf 3326245)) (node (lf 26940786647049) (lf 14832771277) (lf 68726792429645) (lf 3195235))) (node (node (node (lf 40133852274697) (lf 1335368) (lf 40133852274697) (lf 40133852274697)) (lf 132503030833297) (lf 51682885550102) (lf 17114800375)) (node (node (lf 1237015) (lf 15436636262) (lf 1237015) (lf 1237015)) (lf 33538661785629) (lf 12913288357382577635406) (lf 141304358969585)) (node (node (lf 15100813457) (lf 138555109113976) (lf 15100813457) (lf 15100813457)) (lf 56629748359175) (lf 1062977070777794724) (lf 3326257)) (node (lf 876603) (lf 5302181903) (lf 9298226494919463764140) (lf 83572547584016)))) (node (node (node (node (lf 1335443) (lf 10200834072) (lf 1335443) (lf 1335443)) (lf 15906250925) (lf 62128917192781) (lf 131407143362735)) (node (node (lf 11745222791) (lf 125355600674856) (lf 11745222791) (lf 11745222791)) (lf 32988906012708) (lf 1117015867454570648) (lf 16980599003)) (node (node (lf 13745439023113) (lf 16643981384) (lf 13745439023113) (lf 13745439023113)) (lf 17114325175) (lf 53332690051105) (lf 3252619)) (node (lf 55528894341157) (lf 43985364615176) (lf 132506789404901) (lf 3342661))) (node (node (node (lf 13221601413) (lf 138548666662936) (lf 13221601413) (lf 13221601413)) (lf 11879702671) (lf 1080987069898670284) (lf 132507191877809)) (node (node (lf 3422724115) (lf 12080472116) (lf 3422724115) (lf 3422724115)) (lf 16711606441) (lf 1810525) (lf 139105067180221)) (node (node (lf 51129237069845) (lf 131956428636256) (lf 51129237069845) (lf 51129237069845)) (lf 1548449) (lf 9445746397716005191888) (lf 3277079)) (node (lf 10847144907794593103878) (lf 1794243) (lf 1007723) (lf 3342673))) (node (node (node (lf 11208417415) (lf 16107044892) (lf 11208417415) (lf 11208417415)) (lf 11215841098488869093392) (lf 14832672917) (lf 67076786634802)) (node (node (lf 15944596496389) (lf 16644489336) (lf 15944596496389) (lf 15944596496389)) (lf 8254906427) (lf 16980353229) (lf 140204578824383)) (node (node (lf 999903581216882830) (lf 139653412798566) (lf 999903581216882830) (lf 999903581216882830)) (lf 55530236715013) (lf 59380406698052) (lf 3309863)) (node (lf 26391030824968) (lf 15906480325) (lf 110016824868412175078228012) (lf 3178861))) (node (node (node (lf 84122371432583) (lf 15301640227) (lf 84122371432583) (lf 84122371432583)) (lf 16174686353) (lf 135804250415255) (lf 17114783959)) (node (node (lf 1252047976952643590) (lf 1925315) (lf 1252047976952643590) (lf 1252047976952643590)) (lf 11658617006051033448476) (lf 123710025162959) (lf 17249067249)) (node (lf 15100813457) (lf 98531217785703672605851654) (lf 56631493189671) (lf 3309875)) (node (lf 1532077) (lf 14027448519) (lf 62129856897071) (lf 98965710602256))))) (node (node (node (node (node (lf 155655) (lf 117657408552976) (lf 155655) (lf 155655)) (lf 1925307) (lf 16040714439) (lf 110620845065368920025317422)) (node (node (lf 756688309476966532) (lf 16107462768) (lf 756688309476966532) (lf 756688309476966532)) (lf 11289668610479358230546) (lf 9076770979996205891734) (lf 2039929)) (node (node (lf 118207768879239) (lf 16912449603) (lf 118207768879239) (lf 118207768879239)) (lf 12685058221) (lf 17114603743) (lf 141304224686305)) (node (lf 1351843) (lf 127008023044231) (lf 60480052314150) (lf 3326269))) (node (node (node (lf 2483101701) (lf 10201096216) (lf 2483101701) (lf 2483101701)) (lf 15906349229) (lf 62128917192721) (lf 1974385)) (node (node (lf 1187857) (lf 136350717116456) (lf 1187857) (lf 1187857)) (lf 12685058197) (lf 6376087635) (lf 2072701)) (node (node (lf 17593863946248) (lf 126458199326806) (lf 17593863946248) (lf 17593863946248)) (lf 140200551866551) (lf 53332622835744) (lf 3178761)) (node (lf 125905692598437) (lf 745551) (lf 136904835915945) (lf 3342663))) (node (node (node (lf 1543577607) (lf 12080021532) (lf 1543577607) (lf 1543577607)) (lf 16040583343) (lf 5839151123) (lf 9445818464107210014896)) (node (node (lf 3025491222364862709779) (lf 139650057355316) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 1384601) (lf 53332555702301) (lf 1153060609606779068)) (node (node (lf 51131384569877) (lf 15301697636) (lf 51131384569877) (lf 51131384569877)) (lf 1597507) (lf 9445746396616225063072) (lf 3244321)) (node (lf 127005338427527) (lf 6241787981) (lf 1941613) (lf 3244381))) (node (node (node (lf 40133852209159) (lf 12080021539) (lf 40133852209159) (lf 40133852209159)) (lf 16174686383) (lf 120960776175764) (lf 2056419)) (node (node (lf 10182836931262867980292) (lf 14362001475) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 12550824091) (lf 53332690001999) (lf 9445881521099197104318)) (node (node (lf 53328528744465) (lf 16912449643) (lf 53328528744465) (lf 53328528744465)) (lf 15369543813) (lf 130307766132933) (lf 3260715)) (node (lf 15637749897) (lf 8707854109071898083468) (lf 139104396091565) (lf 3244399)))) (node (node (node (node (lf 1106053) (lf 9664552976) (lf 1106053) (lf 1106053)) (lf 4094042157) (lf 1712209) (lf 132507192058063)) (node (node (lf 112711552868493) (lf 98967321215016) (lf 112711552868493) (lf 112711552868493)) (lf 12550824083) (lf 16711885015) (lf 2056315)) (node (node (lf 118209782145171) (lf 14362001480) (lf 118209782145171) (lf 118209782145171)) (lf 1135011022429913260) (lf 140202699579599) (lf 17249018097)) (node (lf 1351717) (lf 44535120453701) (lf 131407143297191) (lf 3309887))) (node (node (node (lf 4630814725) (lf 123155503644696) (lf 4630814725) (lf 4630814725)) (lf 3288719399) (lf 132506252353743) (lf 62129722499121)) (node (node (lf 7674566190327676371080) (lf 12080144436) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12282290327) (lf 14967087323) (lf 68726792364093)) (node (node (lf 14563877013) (lf 136353804124246) (lf 14563877013) (lf 14563877013)) (lf 17114325175) (lf 123710025179297) (lf 3178773)) (node (lf 6641602578041397330052) (lf 1695949) (lf 1117020816129425576) (lf 3260747))) (node (node (node (lf 4764917767) (lf 589852) (lf 4764917767) (lf 4764917767)) (lf 26941189333009) (lf 1728659) (lf 9445818463007429755056)) (node (node (lf 10403111059) (lf 14362787926) (lf 10403111059) (lf 10403111059)) (lf 1531963) (lf 12839492372788972978204) (lf 69826438225983)) (node (node (lf 12819112087) (lf 138553766936676) (lf 12819112087) (lf 12819112087)) (lf 811075) (lf 15504023779) (lf 3195173)) (node (lf 1384489) (lf 7315628109) (lf 68727060930637) (lf 3293535))) (node (node (node (lf 40133852209157) (lf 548899) (lf 40133852209157) (lf 40133852209157)) (lf 132503030833321) (lf 51682885648454) (lf 1859763)) (node (node (lf 12147957909) (lf 15301640259) (lf 12147957909) (lf 12147957909)) (lf 33539064504349) (lf 69825364418639) (lf 141304359002353)) (node (node (lf 1319065) (lf 136355548954736) (lf 1319065) (lf 1319065)) (lf 56630151028807) (lf 1062977070778040484) (lf 3211569)) (node (lf 385059) (lf 7449747535) (lf 130307497500845) (lf 3252619)))) (node (node (node (node (lf 1204359) (lf 138548129792016) (lf 1204359) (lf 1204359)) (lf 7315365933) (lf 62128917192783) (lf 132507191861423)) (node (node (lf 11745239183) (lf 11274879016) (lf 11745239183) (lf 11745239183)) (lf 33538661834773) (lf 16711950553) (lf 8523833435)) (node (node (lf 118209782145159) (lf 876616) (lf 118209782145159) (lf 118209782145159)) (lf 17114325179) (lf 9371954918371161194702) (lf 3187075)) (node (lf 55528894308389) (lf 43985364631620) (lf 9076843046387410583718) (lf 3195205))) (node (node (node (lf 13221568645) (lf 15771828248) (lf 13221568645) (lf 13221568645)) (lf 7449468967) (lf 123709085556881) (lf 62129789599792)) (node (node (lf 7674638256168252833928) (lf 123157382692916) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1499305) (lf 14967070875) (lf 563017030879117372)) (node (node (lf 14698373275) (lf 126458870415456) (lf 14698373275) (lf 14698373275)) (lf 1564833) (lf 141302345474257) (lf 3162391)) (node (lf 56628003282983) (lf 1695939) (lf 893035) (lf 3211601))) (node (node (node (lf 13355786375) (lf 15435874332) (lf 13355786375) (lf 13355786375)) (lf 62125695672361) (lf 14832787653) (lf 811091)) (node (node (lf 15944596496403) (lf 1491051) (lf 15944596496403) (lf 15944596496403)) (lf 8254890043) (lf 15101305037) (lf 69826371108926)) (node (node (lf 999903581619568790) (lf 131956831289446) (lf 999903581619568790) (lf 999903581619568790)) (lf 1859779) (lf 59930162520101) (lf 3162407)) (node (lf 26391030841380) (lf 15906513101) (lf 68726792429613) (lf 3228003))) (node (node (node (lf 40134926016521) (lf 14362001443) (lf 40134926016521) (lf 40134926016521)) (lf 11879653521) (lf 122610110881991) (lf 16712130791)) (node (node (lf 47830433718291) (lf 876611) (lf 47830433718291) (lf 47830433718291)) (lf 68723570810925) (lf 123710025195735) (lf 141304358969569)) (node (node (lf 1843361) (lf 139654620758136) (lf 1843361) (lf 1843361)) (lf 56630687948871) (lf 1892455) (lf 3195187)) (node (lf 10994736881380318609442) (lf 7449862223) (lf 1957999) (lf 9663905808)))) (node (node (node (node (lf 1597587) (lf 10939990040) (lf 1597587) (lf 1597587)) (lf 12684992677) (lf 53331750395921) (lf 140203773255855)) (node (node (lf 13892706439) (lf 126455112319016) (lf 13892706439) (lf 13892706439)) (lf 32988906012692) (lf 1794139) (lf 16980598971)) (node (node (lf 18143619768329) (lf 16912449608) (lf 18143619768329) (lf 18143619768329)) (lf 1564847) (lf 53332689952801) (lf 3260675)) (node (lf 55528894275589) (lf 647245) (lf 136904835916005) (lf 3162439))) (node (node (node (lf 11074183301) (lf 139648178307096) (lf 11074183301) (lf 11074183301)) (lf 16040468655) (lf 1008921229322190992) (lf 132507057856721)) (node (node (lf 5570207763) (lf 15772057652) (lf 5570207763) (lf 5570207763)) (lf 16711606425) (lf 68725987057755) (lf 141304224653533)) (node (node (lf 33537319477269) (lf 136354475212896) (lf 33537319477269) (lf 33537319477269)) (lf 2105533) (lf 8302034753247350751392) (lf 3326231)) (node (lf 127005338443943) (lf 1925339) (lf 1941739) (lf 3162451))) (node (node (node (lf 13355901063) (lf 16643981340) (lf 13355901063) (lf 13355901063)) (lf 11216124826914795126800) (lf 120960776290500) (lf 2056439)) (node (node (lf 29139004497941) (lf 16912924796) (lf 29139004497941) (lf 29139004497941)) (lf 4501284810151336230938) (lf 1135030266232520908) (lf 140203773386943)) (node (node (lf 1318945) (lf 16107044971) (lf 1318945) (lf 1318945)) (lf 11953832472922519257092) (lf 59380406698020) (lf 3326247)) (node (lf 11879653543) (lf 13758931085) (lf 139104396091621) (lf 3309933))) (node (node (node (lf 92918464454791) (lf 15302156388) (lf 92918464454791) (lf 92918464454791)) (lf 8855234388183685070992) (lf 118211661586583) (lf 17114783927)) (node (node (lf 10268893331) (lf 16107044931) (lf 10268893331) (lf 10268893331)) (lf 11658900734477227884572) (lf 140202833862871) (lf 17249067233)) (node (lf 303139) (lf 98531217821735768159698950) (lf 61029808136231) (lf 3178813)) (node (lf 1925293) (lf 14966989007) (lf 69826572574799) (lf 12214992912))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x11ba4bdc37108dd 0x1a4436a497d89ce 0x2606190820892ff 0x194c36a4983862e) (w 0x261e37f8546930b 0x262633e850f0901 0x14924c5c37108e9 0x19bc2c9498d898a)) (q (w 0x17e4369498f8cca 0x198c33486e09323 0x177c02083689327 0x1a74361845f08c2) (w 0x1d40934995889a 0x141427d83c0932f 0x266e32d84709333 0x2676361866908c1))) (q (q (w 0x12124cfc69b0d85 0x268e08289a18cfa 0x269607f81030041 0x120e24186630911) (w 0x1226146828b0271 0x231c4d3c6ed133d 0x22e24d4c8c3118a 0x26ae46088c50bbe)) (q (w 0x26b638287111281 0x25024d7c65f0d85 0xc7c10449b182ee 0x152c2c04315862a) (w 0x20ac24d891c9367 0x1a6c37986c6936b 0x26e60778460936f 0x25e24ddc177127d)))) (q (q (q (w 0x1eaa4dec6f90e0a 0x126444d49bf8fe6 0x270e34d86c69383 0x20fc4e2c309136d) (w 0x1bfc2a049c7907a 0x272e0bb85071393 0x1b924e6c6ed0d19 0x1bcc4bb49cf8646)) (q (w 0x22424dec9bd12ea 0x20824e8c2b9058e 0x27444e9c825056e 0x275e32986d093ab) (w 0x1a6c36249d988de 0x270e37889c293b7 0x82239cc73901f5 0x177c36549dd84d6))) (q (q (w 0x278633586c493bf 0x1ec24f1c0ef118d 0x7dc1d687690fa2 0x170430a820893cb) (w 0x824f3c3030616 0xfe44ec49e981d6 0xc2436343f587ea 0x7dc392876a87f3)) (q (w 0x276622584608ed7 0x15824f5c32302b5 0x1a7c10449ed8cb2 0x268e28989a293df) (w 0x1cfa39dc7ef0e75 0x2414010473f8e4a 0xc9c10449059112 0x27c62e48830864f))))) (q (q (q (q (w 0x120a4f9c5c70d95 0x1a5c36a49f58a02 0x27e626d853c93ef 0x1b5a3b4c76903ed) (w 0x12cc2a049fb8bf2 0x27fe203862493fb 0x28062f3826f0c9d 0x27ae0bb850713d5)) (q (w 0x41443c88e91349 0x132417c86b4934b 0x28160cb82a29407 0x12124f4c0f113d1) (w 0x1a4435a4a078896 0x282e0cb829c9413 0x54c20284b70a2d 0x1a943394a0d82b6))) (q (q (w 0x284632a86b4941f 0x149a509c4e908dd 0x285e2748a158842 0x1f9250cc7050d19) (w 0x286e30383ad137e 0x1b8250ec4bd08bd 0xaec4124a1f8d36 0x288e03b87f49443)) (q (w 0x343b287ef0e35 0x15c411185f2944b 0xc341044a278ada 0x28ae0cb81d69453) (w 0x28a2516c4bd08c9 0x19ac3754305860a 0x206c26485289453 0x28c609c815c945f)))) (q (q (q (w 0x157a519c7ef0f59 0x65c2b04a358ca2 0x1c8e3928722946f 0x1b42392c28b0ce5) (w 0xbb41a24a398c52 0x28f621085289477 0x191c1fe85e90781 0x191251fc3530c9a)) (q (w 0x1a32520c64d043a 0x29042fa4a43891e 0x77c0e545f58c8a 0x1a8c10441df8476) (w 0x291e210839a948b 0x1e41cd4a4980f2 0x29361b58a489497 0x29464488a4f919a))) (q (q (w 0xe241fe864d11b5 0xaec0e5823b14a2 0x163c030818906a6 0x19dc52182c90b1a) (w 0x149a528ca210b1a 0x1c6c0064a53884e 0x10fc322471b8e3a 0x90411d83448e3b)) (q (w 0x295e207864c94ab 0x283a52cc073024d 0x1e41cc4a0f88a2 0x29761e686b094b7) (w 0x7da52fc1bf0411 0xd642b84a25944a 0xa3c3394a61831e 0x10841cb4a638d46)))))) (q (q (q (q (q (w 0x1d963b281f694cb 0x4a2533c6510ab9 0x1eb41d64a6982be 0xc0618082088f5b) (w 0x15ba535c0630251 0xa041554a6d8bde 0x1e403a87fa94df 0x29ce2f6856e94e3)) (q (w 0x3253ac6550da9 0x149238ac7170e2a 0xc74371471782c6 0x29e607a847494ef) (w 0x1b8a522c5c51489 0x6240ef4a7b8d36 0x29f615d88ce83bf 0x4a253fc0e10251))) (q (q (w 0x37c42e4a8180de 0x2a163828a509507 0x49a543c3670ae1 0xcbc3754a8980f2) (w 0x2a360cb81d89517 0x2a3e3488a031091 0xa7a542ca8511be 0x1be44704a919422)) (q (w 0xbe414f4a85950a 0x13a42914a9381be 0x29e61b58a78952b 0x48a54bc4bd0a51) (w 0x1a445014a9981be 0x2a7615d8a849537 0x4a254fc4230a4d 0x3d40ad4aa180f2)))) (q (q (q (w 0xa7c06a84649547 0x2a9e03c8a8c954b 0x2aa644c84e91155 0x2aae227828d0ce5) (w 0x211a556c4451425 0x29244604aaf8992 0x2a74459888f0e1e 0x2a761628a2106d6)) (q (w 0x22b2558c3290dd5 0xb1454e81c1150a 0x10f2528c2cb14a2 0x2a1605a80ad07b2) (w 0x1ac254ec0cb02a9 0xb9c3394ab38b92 0xbdc35942e785d2 0x26fc3e642e98ba2))) (q (q (w 0x2ad627a89bf875a 0x292558c6a31561 0x3fc09c40a58486 0xc0255bc15b02b2) (w 0x18043684301860e 0x2aee03988089573 0x1a3455ec49711a1 0xaec33b858d14a2)) (q (w 0x2afe33b868c8b1b 0x76a560c4970d19 0x37c4314ac380f2 0x2b1e1ac8466958b) (w 0x250a564c3fd0a7d 0x2b2e2c68a510e22 0x118a566c0df10a5 0x1be45654acf8896))))) (q (q (q (q (w 0x19642af458d8b1a 0x191a568c2a11597 0x2da569c64d07ae 0x195c2c04ad582be) (w 0xe6a56cc47315af 0x25c05a4adb884a 0x2b7e2fc86d095bb 0x19dc2cf854f0b2d)) (q (w 0x2b8e30d820895c3 0x2b3a572c4fd0901 0x114c2434ae7891a 0x121a574c685021e) (w 0x1cc4024aeb8896 0x25a41804aed80f2 0x141c3724aef8612 0x2bce1ac857295e3))) (q (q (w 0x1e5a57ac54b0b05 0x101c31147978fe6 0x180c30289e495ef 0x2bee32b858495f3) (w 0x164a4f4c35313d1 0x19442c04afd8a9e 0x2c0626c854695ff 0x2662581c6910da1)) (q (w 0x15124ccc8b1117e 0x14042a24b05885e 0x10bc27e8544960f 0x2c2e2e486b29613) (w 0x25fa586c36b0b35 0x12f42334b0f8622 0x2c4e212839c9623 0x25c1254b1580ee)))) (q (q (q (w 0x2c5e1b585848497 0x281a58cc4d90d95 0x177c3624b1b891a 0x2c7e02b8596963b) (w 0x2c0a590c0ef08c5 0x199c3714b238bf2 0x2c9e33d859b164b 0x2c82594c3590739)) (q (w 0x1c8c0064b2b8896 0x2cb634886b08e47 0x153c2ce86810b2d 0x2cc610e8572965f) (w 0x2062599c0770739 0x161a59ac97304b6 0xcb41934b3786e2 0x10942fc8636864f))) (q (q (w 0x268627f89a0865b 0x1baa59cc5f90c65 0x109431c4b3b8bee 0x2cfe2a58584967b) (w 0x1a3c3644b4186e2 0x96c41c4b438b8e 0x29143714b458fea 0x246c12d8804968f)) (q (w 0x2d2e26c84609693 0x2d3618583030411 0xc3e0fc8203061d 0x1b4a5a7c54f0b21) (w 0x18545224b518d22 0x1e625a9c6e90dca 0x2d4a519c3ad1466 0x19ec3068ab11302))))))) (q (q (q (q (q (q (w 0x2d5633385729303 0xca43724b578d86 0x1ba25acca450412 0x292373c6e70cbe) (w 0x62c14840a580b2 0x18962e086248523 0xe2a310c5c10c41 0xd5c2a8438b86a6)) (q (w 0xe261a983888aa3 0x72a1b4c35106d1 0x6240e641cb8312 0xe361a9838c839b) (w 0x17c2311c5c10c45 0x16fc2f945f18b7e 0x6be0c381ae8be7 0x27fa0d8c1870361))) (q (q (w 0x19e452146e98b82 0x290e2488b2a93ff 0x177257bc5c115ed 0x16dc2ed45dd8b6e) (w 0x17662db85d88bb7 0x6f20ddc1810375 0x60c14341bd8302 0x11261a68448850f)) (q (w 0xdea1b0c34906c1 0xd2c1bf437b8696 0xdf61a5837c86ff 0xd7a304c5b90c11) (w 0x16e4305435f8692 0x181e2dc86068c17 0x6822a6c5bb0a99 0x5fc0d141a182fe)))) (q (q (q (w 0x28fe0ff8a3e8347 0xfd24cac3bd1329 0x16e457c43f589de 0x2cae46c831495f3) (w 0x32390c7210019 0x1c7c00647198e32 0x1c7e3b081f6801b 0x7da3b0c76303ed)) (q (w 0x1de414341f78ece 0x1d9e3bd82868ec7 0xa1a3bbc777050d 0x1ea41d642878efa) (w 0x1dee3d583ac8ef3 0xeb23bec7af0759 0x1ecc1d647a98f62 0x1eae3e08448875b))) (q (q (w 0x11223d7c7c30891 0x1f5c2a644498f7e 0x1ece3ed854c8f63 0x15323dfc7d50a99) (w 0x1f4c2a647c18fb2 0x1e263f887888a9b 0x1d5a39bc7f10e6d 0x1fc43cf47578fe2)) (q (w 0x1f0e3f887e28f3f 0x1de238fc7f10e3d 0x1fc422447798fe2 0x15363f8854c8893) (w 0x1cc2395c7f30e55 0x1fcc3a747318fe6 0x1e063f987808e9f 0x1d8238cc7f30e31))))) (q (q (q (q (w 0x1fcc3bb47618fe6 0x1dee3f9877a8eef 0x1d423dfc7f30f7d 0x1fbc3ad47518fde) (w 0x1e663f787988eb7 0x1d8a3d1c7ef0f45 0x1fbc3d547638fde 0x1ec63f787b08f57)) (q (w 0x323dcc7e90f71 0x1fa40fb400d8fd2 0x1df63f4877c83ef 0x1d223a0c7d10e81) (w 0x1f443cd47498fa2 0x1e963e887a48f37 0x1f2a3ddc7d10f75 0x1f443e747cb8fa2))) (q (q (w 0x1c863e887208f9f 0x1e423d4c7d10f51 0x1e4c3aa47918f26 0x1d7e3c9875e8eab) (w 0x1e1a39ac7930e69 0x1e4c39647878f26 0x1d2e3c9874a8e5b 0x823bac7930ee9)) (q (w 0xedc010479391fa 0xd561aa8020876f 0x821a8c3510041 0xd1c01047d191f6) (w 0xd4e1a98020868f 0x821abc3570041 0xef401043b18762 0x1f4e44a8020877b)))) (q (q (q (w 0x823eac8f10041 0x242401047d791ca 0x1f6e48680208fb3 0x823f1c9010041) (w 0x232c01047e991d2 0x1fc647a80208fdf 0x823f9c8290041 0x22c4010482991da)) (q (w 0x200e4018020912b 0xf02010c84d0041 0x21cc1e0401f803e 0x5600a83c0909b) (w 0x213200dc01b0781 0x22143c943c1910a 0x15460c685508f27 0xd1a3e8c8830fa1))) (q (q (w 0x6341ab434790e2 0x1ece0c287b286af 0x15323e0c1850f81 0x6143df454d830a) (w 0x1ec60c287b08f7f 0x1f523e9c8650fa5 0x21d43eb47d590fe 0x1f6644587d8909b)) (q (w 0x1f8a3edc88d0fb5 0x21e43f447e3910e 0x1fbe43687ee8fd3 0x1fca3f8c8810fe1) (w 0x21ec41447f3903e 0x21ce43488949053 0x823fcc7f91005 0xecc4ca48039086)))))) (q (q (q (q (q (w 0x22c64368b2a912b 0x2b42465c6590541 0x65c2b148e5832e 0x65c4f6829c91d3) (w 0xa141418a2491db 0xa8c14f819511e3 0x6c00f890491eb 0xa7247dc965002a)) (q (w 0x1a0c2cb48fd9596 0x6a484c1c11203 0x1b1a486c4f90a06 0x26562f88965844e) (w 0x118423383dd0cd2 0x118a568c4d9133a 0x22ea595c44306b2 0x1c6a5adc8b306e2))) (q (q (w 0x11c423a844706e6 0x23042fc88ba96bb 0x26564ca86c296bf 0x140c5b0c42f0a79) (w 0x96c03981dc96c7 0x2d9e1ac846496cb 0x2da658586551415 0xd7a5b5c5f70da5)) (q (w 0x15743bc81990f2a 0x19443584b6d8abe 0x10841ce4b6f8abe 0x1b1c10e89ee96e3) (w 0x6e451249ef8d96 0x1a6c3724a25836e 0x9c4132820896e7 0x27de27289f696eb)))) (q (q (q (w 0x2dde20b841d0759 0x1b425bcc6970959 0x172c3184b7b8d2e 0x2ddc2728b7a96fb) (w 0x1a643b54b7b8c5a 0x27dc3168b770da6 0x2e0606e812896ff 0x157c2a485b30b25)) (q (w 0x18ac0e781b303a2 0x18ca5c1c6270bee 0x75a5c2c5b70b72 0x34a5c3c18102fe) (w 0x2dd25c4c453021a 0x2e2e3ff88d910da 0x1cf25c6c1731015 0x1345c7c0fd001a))) (q (q (w 0x1ea43ef85dc9723 0x2e5615988d29727 0x19725cbc2b311b9 0x13942924b998aaa) (w 0x2e7633e8b729737 0x242c2ae85c713b5 0x2e7e1a4834f11de 0x23825d0c5590cb9)) (q (w 0x17c25d1c31b0646 0x1b1a5d2c6c507c2 0x2640594ba78d3e 0x2eae0b1884e9753) (w 0x58c5d6c2b31091 0x144c1918b9c975f 0x343994bb18de6 0x2e6e2608b9a8e67))))) (q (q (q (q (w 0x158a5d9c3df0121 0x3745c84bb586be 0x4a409381db01ae 0x2ede15988cc9723) (w 0x15742af819906bd 0x2ede2108bb69773 0xacc5c880791199 0x1de43e284cf1723)) (q (w 0x18dc1e783f70942 0x1a9c29485270c72 0x2ebc5c28b87176e 0x2eee06b8148976f) (w 0x238a5dec4e10da9 0x2ede5db834b1492 0x233a5dfc3230dcd 0xf843634bc18566))) (q (q (w 0xf8426a88fa9787 0x2f1634d89db0d8e 0x16025e3c0d70e41 0x18e25e4c54b0bf2) (w 0xe740ee8bcb8ab6 0x1b425e6c0790842 0x6c3ed4b439686 0xd125e7c96d002a)) (q (w 0x1bcc5b94bd18de6 0x2f562e3863097a7 0x23825ebc3230689 0x2f461598ba317a2) (w 0x2f660b982b30ffd 0x2f6e2db85b90c61 0x5fc0c2855f10f9 0x1b40ea8bb497bb)))) (q (q (q (w 0x2a244664bb580f2 0x197c527848b01ea 0x12f422585c70d92 0x293e29384e10a52) (w 0x4f40c78a6f05bd 0x4a40ec80d5028e 0x23543408b83176a 0x293c31885f90d9e)) (q (w 0xeb43cc876b0d32 0xacc42484c70f5a 0x128412b8251172a 0x21ac29384eb0a52) (w 0x374044413d8566 0x146c427814b029a 0x1a6416882db0da2 0x2f74396876b16fe))) (q (q (w 0x1074316862f16f6 0x94412d813d0842 0xacc46b413d84ae 0xacc464413d827a) (w 0x9345e8813d0297 0x53606a8a2c827b 0xe74094852906b2 0x18c216dc0790842)) (q (w 0x4f45e042df8bf2 0x2f6209ecbaf176e 0xc245db813d04b6 0x241c2e4855c827b) (w 0x1cb61a4834f11de 0x16dc2de86b312cd 0x29be3488b0a949f 0x1c7c5bdc77f05f9)))))))) (q (q (q (q (q (q (q (w 0x1dac5bb4b7f85ae 0x1ac4294869305ae 0xfdc2934b838d72 0x2e145bb83ad0c6e) (w 0x19443498b6c976b 0x2ede0b1886096db 0x247a5e8c0d508c1 0x2f7e2258bb705b6)) (q (w 0x1ae435885bd16fd 0x2f86188834496ff 0x2e0c5f1c5bd0d61 0x2e0c264884e9707) (w 0x17245ee8baf05b6 0x95c128844b0e5a 0x1a4c55a4bdd97be 0x21525f2ca090d6a))) (q (q (w 0x18bc2944be782c6 0x132442a4b839706 0x2f7443e8be71706 0x1cb4128825717be) (w 0x2f3448f487d827a 0x1b41af4bdd929e 0x25fa5efc1dd0ac6 0x2fa6305876b05a2)) (q (w 0x64c5f481f105f9 0x1f945dc854b17be 0x1de43bd87870f2a 0x1324290851b176a) (w 0x2db458586b1097e 0x18e43198417083a 0x2e145c385c9179a 0x2e1e34a86b496db)))) (q (q (q (w 0xb6c4894bb585e6 0x2f745b6844b17ce 0xa4c09e872d10fa 0x2e0c0b18b7e85b7) (w 0x21f4264885090fb 0x21dc149825104ae 0x24c45b689250b92 0xa4c39682db124a)) (q (w 0x6dc2c1413d827a 0x8cc36942db8bfa 0xacc43548778462 0x8c411986d690fb) (w 0x2dfe37989da96db 0x2e725c1c68f16d5 0x1c245bf85e71306 0x2f3606a81289773))) (q (q (w 0x194093804d03b1 0x1de43ee85da97bb 0xc541a24bdf8b6e 0xdac1cd4be78bce) (w 0x2fae37e8bd697d3 0x2fb612f871f0ed9 0x192a5f7c02d0ac5 0xc542f386c51706)) (q (w 0x236c38483450622 0x1ed25c1c8d910da 0x2fce2158bf18ef2 0xb41af87230f39) (w 0xcac1254bf58692 0x2fe61978b7297ef 0x9341848bd91705 0x23325c1c2b3081e))))) (q (q (q (q (w 0x2e0e1598b830846 0x23644368bb911b5 0xc2427082b311c2 0xd2c1a48a5a9773) (w 0x14a45c18bb897f7 0x16ec2af4b838a4a 0x2ebc09e8b829773 0x2e0c15988de9707)) (q (w 0x2ff63ba83ac9707 0x83c2db85d504be 0x139427586b110ee 0x19725ffc6911412) (w 0x23dc1a78bed05a6 0x21dc107834d10de 0x21be3488a0917fe 0x39a47bc5b717c5))) (q (q (w 0x2400089e505e6 0x1df4397873d01fa 0x49c0a580bb0ef2 0xa4c43780730252) (w 0x139429483ed11ee 0x1754504820f10ee 0x762004c6910d62 0x220a5c18102fe)) (q (w 0x83c35c4009827a 0x3f239ec5d70303 0x49c05d80e70002 0x175421580790252) (w 0x1cc439b87bb0d62 0x1db43b98695176a 0x23dc12f8bed0ede 0x1cc629483ed0e7a)))) (q (q (q (w 0x10ac3db87770cb9 0x155c5c7804f14b6 0x76405d81990ab6 0x1dde1498129024e) (w 0x1c640448bbb05f9 0x10ac3db872b0f02 0x1ddc03c806d00ca 0x1a4c25384ab0d62)) (q (w 0x23dc1498ab517ca 0x5cc5f544ab87da 0x200448583010e57 0x12ac43888f911fe) (w 0x299c35844ab8a52 0x12aa3bbc5d5078a 0x1cc411681f1045e 0x1ddc39e824d0526))) (q (q (w 0x1dca0f8cbaf0a52 0x1e41af84ab8f36 0x7bc0a5856104be 0x7c4002817f030a) (w 0x2ebc29487770e7a 0x6162ab865c800b 0x213a0f7c73301cd 0x1d9c0c241f1976a)) (q (w 0xbf406e871b17ba 0x1a4c2538be50d62 0x1f3c3bf84f50752 0x1da438f81f70eca) (w 0x2ec47b829303e2 0x93c09481270296 0x1ddc00280730846 0x2ebc29483ed0012)))))) (q (q (q (q (q (w 0x165c1873d027a 0x160028baf0a49 0x2bd2004c04f0b09 0x157a0a5c233045e) (w 0xfdc2c041f18a96 0x2227ac3f10753 0xf141af4009809a 0x1cc628989788aaf)) (q (w 0x1572399c60d0c99 0x6645f7473d8a96 0x1e0620887ac8ecf 0xe9e1d383a10855) (w 0x10ae46f870911b5 0x1eee1e583cf0ac5 0x1c6c3e480d7099d 0x1b4a400c7ad0efa))) (q (q (w 0x1c2447f486f8626 0x2fc2244a67920e 0x4541584b838946 0xacc2154bbb8d0a) (w 0x2f9c3654be3827a 0x21b446d830917b2 0x93415988df11b2 0x63c5ee4bd9897a)) (q (w 0x19ac3b382ab171e 0x1b1c06a80bb0b8e 0xc2409381290d96 0x2f6446f886b00e6) (w 0x1b1a5ecc4bd0566 0xc245eec2ab0cd6 0x1409e8bd897cb 0x27ca09ecbaf17c6)))) (q (q (q (w 0xd3c483855d0612 0x12f45f1813d0692 0x16e4368413d800a 0x1c244b94bd98b7a) (w 0x128455a4be38de6 0x25c437e897897cf 0x18343734be397c6 0x2fbe2a5800897d7)) (q (w 0xd645ffc44b08c9 0x300e2e386c29803 0x149c602c3ef0da1 0x16dc5dc4c0789d6) (w 0x175c10786b29773 0x61635481849813 0x7ba354c4110735 0x10c1a84c0b8176))) (q (q (w 0x303e211839c981b 0x28d62eb8a351811 0x1409e84c91759 0xac0ec4005972a) (w 0x7c00d87d4827b 0x17643584c11802a 0x60610881809827 0x30560cc806d03b9)) (q (w 0x77260bc1b303b5 0x222c5774c19831e 0x23245c84aef8612 0x145d682b310d6) (w 0x61c6064005975e 0x2ebe27084829723 0x1b92606c18f0ac5 0xdac5d74c1b8dfa))))) (q (q (q (q (w 0x25e439889ce975f 0x236c13e87fe939f 0x307e3f38606983b 0x308640c827d12e5) (w 0x137a611c6990da5 0x276a612c46307b6 0x6cc1584c278bce 0x1ea43ef85d89853)) (q (w 0x30b63f686069857 0x164a617c6930d69 0x1fa2618c611038a 0x24ac00f80150036) (w 0x160028bc09867 0xd645e0c0790739 0x30de225848a986b 0x6cc0ec4c3986d6))) (q (q (w 0x1bf44c18b529877 0x99c4c18b46987b 0x117a5a3c6fd04e6 0xd741cc4c3f8cd2) (w 0x310e2a585609883 0x23ea61dc18f1875 0xf243584c4589ba 0x31260b98344988f)) (q (w 0x183c47d4c4b84fa 0x118c1ed8368989b 0xee426f4c4f88c2 0x314e34f86c498a3) (w 0xe6262ac5e70d89 0x6c5c84c5786b2 0x316e264852498b3 0xf6c62ec01506d1)))) (q (q (q (w 0x164262fc46108c6 0x2d4a630c6e10cce 0x2c5c2454b538662 0x13ac27287a8962f) (w 0x13ac27287ac98c7 0x319e208852698cb 0x2f3e4b6801f179d 0x31a6225848f08c1)) (q (w 0x149a635c6ed13b5 0x31be2108c6d89c2 0x14a2638c4070dd5 0x99c104441f883e) (w 0xdac2454c7384e6 0x31943684c7581ea 0x31e61c3848698ef 0x200a002c2c50009))) (q (q (w 0x6c3f14c7b81e2 0x1ac263ec961003e 0x14442404c7f8d26 0x31ee0758c7a9903) (w 0x165c2c882450395 0x15462e185509907 0x1882642c0eb08c5 0x321e5ce8a1f048e)) (q (w 0x18ca5e1cbc318d5 0x32262af8af503a2 0x1f6a645c45306a9 0x13744cf4c8d8226) (w 0x25c0594c8f8bca 0x117622e82aa9923 0x32262a585f91911 0x303a649c4010c45))))))) (q (q (q (q (q (q (w 0xfc42934c9580ea 0x49a64bc411072e 0xdbc1d44c9980ce 0xd6c2ea855c8753) (w 0x326e1ee83688bab 0xe5a64ec3f1072d 0x13d42934c9f86de 0x32863cd87de89eb)) (q (w 0x328e1f783eb0b01 0xd3c2ae44f589ea 0x1f943044ca58692 0x2d401880b2994f) (w 0x32ae28484809953 0x164a656c6530d69 0x1b342c8858d8b1a 0x101c1c54caf8cea))) (q (q (w 0x32ce3ee85d89963 0x2a7a62dc16318b5 0x15ac2324a9f82ce 0x2d40188090996b) (w 0xf8c04840318166 0x2bc05a821b0072 0x86e2e486328073 0x119a65bc7070d85)) (q (w 0x177c3614cb989b2 0x19ec3068b469977 0x15602a8b1e968f 0x18e258fc6f314f5) (w 0x13842914cbd884e 0x33062138528997f 0x121c24284050715 0x331633c84531987)))) (q (q (q (w 0x2792663c5ed0d91 0x1b541f986010d32 0x25ea664c46f0dae 0x6ac2b74afb95f6) (w 0x17245964ccb8bc6 0x16445288592999b 0x333e2a7856e94a3 0x33462cf854f0ad9)) (q (w 0x334e08581110fa5 0x335607880eb0fa5 0x18ca66bc40f0c95 0x17fc3684cd9849a) (w 0x3dc07c872299b7 0x33763d683ad16ba 0xdb41fac3f507f5 0xdc41cd43fb8bfe))) (q (q (w 0x338633a8b7299bf 0x2c4a671c6f90dc9 0x1d456d4ce580ea 0x33a608b8aea99cf) (w 0x1182675c48f0909 0x14a2676c45f0082 0x58c54c4cef82c6 0x33ce0b8854099e3)) (q (w 0x56a67ac6150dcd 0x26e267bc6e70492 0xd2c53249b98932 0x126429f4cf98692) (w 0x33f621d854299f7 0x1a4432e4cff8e0e 0x19ec30686e09a03 0xd341a58a129a07))))) (q (q (q (q (w 0x112c24889a29a0b 0x2b2627e8ac89347 0x341e1a6834b08e5 0x184c684c5030dcd) (w 0xd241a583989a17 0x343e34084869a1b 0x34461a78349146d 0x150a689c223035d)) (q (w 0x141c3734d158e26 0x346628a86e69a2f 0xc2c3624d1b8c26 0x151268ec5ed0d36) (w 0x10142434d1f8862 0x19e46754d21890a 0x348e24b8b4a99d7 0x118a670c6ed19c1))) (q (q (w 0x1182692c46107b6 0x17dc2c04c25984a 0x19dc2d1868c9a4f 0x2afe2cf8abe9a53) (w 0x1202695c1750a89 0x17c2424d2d8896 0xe0c2414d2f8902 0x112c2478d2e9a63)) (q (w 0x1aac2ae4d338cf2 0x18c13d81e88d57 0x34de2ef856e9a6b 0x4e269cc05d090d) (w 0x17bc0d74d3b802e 0xd341a5846e9a7b 0xa96152856e9a7f 0x1a326a0c5050a79)))) (q (q (q (w 0x267465c86630ace 0x351620783969a87 0x4e26a3c0d5053d 0x148a25cc69f0972) (w 0xa043394d49881e 0x197c3348d2e9a97 0x33ce3858cf29a9b 0x150a25bc4b713f9)) (q (w 0x9e432749fd8a0e 0x354627f853c9a9f 0x1512629c5df18a5 0x8a42f94d538a0a) (w 0x355e2a785709aab 0x1b9a6acc70b07f1 0xd4a6adc3ff0802 0xd346804d5d9a5e))) (q (q (w 0x19a43614d01869e 0xf4c1eb845f1abf 0x358e0bd85449ac3 0x16026b2c1710a8d) (w 0x34aa6b3c34f0696 0x11446974d2b8a0e 0x35ae2fc8d669ad3 0x191a6b0c3d51ac1)) (q (w 0xe2c2404d6d8c2e 0x35c618882b09adf 0x281a6b9c4510909 0x15b2503c6850212) (w 0x35d633685711a26 0x150a6bbc32f0561 0x1c1c4ef4d79881e 0x35f634282b09af7)))))) (q (q (q (q (q (w 0x1a6c2ef86ef0d85 0x360611b86089aff 0x117a6c1c491159d 0x1bc44cf4d8589b2) (w 0x138429f4d8789b2 0x362e15c88c89b13 0x6f26c6c4ff0dc1 0x8840d74d8f8eb6)) (q (w 0x2a2e33f8a8a9b23 0x209a6c9c67f1aed 0x364a5fdcd8b17f6 0x16040d985f71452) (w 0xe1c6454a298b0a 0x322e3408483090a 0x27726cac23f0c45 0x19ec2c849dd84c2))) (q (q (w 0x165434083889b2f 0x12841d64d998b26 0x1a0c3924d9b879e 0x183433d85988e4b) (w 0x367e02181ae9b3b 0x15bc6d0c56d043e 0x369636186671b47 0x369e38085df13be)) (q (w 0x16042c282370375 0x36ae2a789089b53 0x106c35883cb072d 0x47c2934dad8b9e) (w 0x7c3f94daf8736 0x36c641b80150036 0x4e254ec0c91539 0xb8410442e585ca)))) (q (q (q (w 0xb8636386c3044e 0x31f64b0801518f9 0x1acc01587231b35 0x36ce14e86b5053e) (w 0x32aa478c8f1053d 0x552655c67d08a2 0xbdc35a42e585ca 0x69413681e89b6b)) (q (w 0x17bc2b941a58102 0x36ae2d08daa9b6f 0x18826dcc2150d71 0xa726ddc249081a) (w 0xdf26dcc2f71b72 0x4242434dbd87d6 0x36fe25e8a088213 0x2bf26e0c5c916dd))) (q (q (w 0x171c2af4afd838a 0x275e4eb84709b87 0x1b0a6e2c0730251 0x19ec53d4dc789b2) (w 0x1cfc5bb4dc98c1a 0x37361e683969b97 0x1b9a6e7c77d0f5d 0x2b7a6e8c5f709c2)) (q (w 0x1b426e9c69109d2 0x1b926eac69109d2 0x19f458d4dd78cf6 0x12442404dd98a26) (w 0x37760b081289bb7 0x377e2c984070711 0x21026f0c5f70c61 0x219c0bf82a101be))))) (q (q (q (q (w 0x24220bfc18310fa 0xbb44f941839bbe 0x219e22c8cd09083 0x2b1a43ec66908c9) (w 0x18545a6490981aa 0x21ac15c881c93e7 0x21ae1ff8546903b 0x2072563c3c7099d)) (q (w 0x4440ad417f82fe 0xfac3298a12903b 0x1a0c57e4de3980e 0x19fc18e8b1e95fb) (w 0x193c20086249bcb 0x10d43274de78c8e 0x12345a54de98bca 0xf842f94deb8896))) (q (q (w 0x209e6c588269bdb 0x1ec23e0c34f0f81 0xd3c3d947b1869e 0x15361a7854c8f67) (w 0x35523dfc34f0f7d 0x112c6754d5587ca 0x34763798d1c99d7 0x2d8a6c5c6ef1b91)) (q (w 0x9f43954b638df6 0x294633b8a508e57 0x33a2671c67519c5 0x16dc6cd4ce98d0a) (w 0x225626a88949b37 0x2f0a662c0171989 0x16dc5c94bc38d36 0x321e33e8c869727)))) (q (q (q (w 0x314251ac20d1469 0x13bc1fd4c51875e 0x1654330859887f7 0x16663768bc28b2b) (w 0x1dda5e1c5a91b4d 0x104c1fd4777878e 0x28de2a58a3687f7 0x2f1e0bf80dd178d)) (q (w 0x1b2c5ee86691969 0x7c62c4cb58d8e 0x2bb4511882a98b3 0x1eb43cc835e9447) (w 0x1d942e6860895db 0x369e0bf87e70b72 0x7626e4c19f0541 0x287a6f7c1b900ca))) (q (q (w 0x1bec67e4df18de2 0x179c13a864e99fb 0x37ce1ee86ca84eb 0x295a6fac40f0735) (w 0x3dc2394a578bee 0x37e61b88df7888e 0xda25fcc67f17f1 0x16026fdc0430ad2)) (q (w 0x37fe2a58dfd86e2 0xe5c700c44316cd 0x1bcc6eb4e0388de 0x8fc6494dd78d36) (w 0x30464a48c109927 0x381634d867f0ce5 0xc362f3830d0d95 0x11c2703c0490375))))))))) (q (q (q (q (q (q (q (q (w 0x4043ed4e0981ee 0x1f342794e0b820e 0xdc423944f38ef6 0xd6c2e5855c9c1b) (w 0x8dc3054e0f8cae 0x384e10681a29c23 0x132421181650a51 0x385e26486b89c2b)) (q (w 0x19ec2cd85c115c5 0x11646f6856c95c7 0x24645ba88049bdb 0x246a70cc421084e) (w 0x1fe270dc4270846 0x204400d8015003e 0x21ae43585409c3b 0x387e25184a70a45))) (q (q (w 0x388611782370c6d 0x2bc2711c48d1b09 0x8445c94e258646 0x1eba713c6310c6e) (w 0x15c24147af894e 0x17344f2405380a6 0x5fc2b0855f079a 0x1a5c27686d09c53)) (q (w 0x38b63d3837c9c57 0x5fc27684ef13c9 0x10dc21880149c5f 0x38ce3788bf89c63) (w 0x38d64ca85ed0d85 0x149271bc66d08c9 0x2be271cc527078e 0x5fc47a4af982fe)))) (q (q (q (w 0x28960bf8a2491eb 0x3238ac17f0e29 0x5fc38c400d82fe 0x1c8e0bf87228e33) (w 0x1c8238dc17f0e35 0x5fc3b4472182fe 0x1dae0bf876a8ed3 0x1c7a3b2c17f0ec9)) (q (w 0x5fc3b0471f82fe 0x7de0bf81f68ec3 0x2e3a5aec17f16b9 0x5fc4f24b8f82fe) (w 0x2fb60bf8bec93cb 0x20025fac17f17e9 0x5fc0f7480182fe 0x302e0bf8c0a83df))) (q (q (w 0x3372664c17f1991 0x5fc4784cdd82fe 0x5fe0bf8db291e3 0x1f226d9c41113c9) (w 0x2b1e56387c98efa 0x161271dc7210ed1 0x16842c94e3d86ea 0x2c271fc54f0382)) (q (w 0x1c54393440d881a 0x1c843a9407b80f6 0x6ea720c1a10e4f 0x18da721c7650eb6) (w 0x19dc4ae4e458842 0x6c4144e478cea 0x392649d801f002a 0x36c2725c7230759))))) (q (q (q (q (w 0x2092726c4af0816 0x39345b94e4f8cfe 0x27141f086f3163e 0xc8c727830916fe) (w 0x1a1408784849c9b 0xf6c6f94e4f88a6 0x39460cb82a09be7 0x151a4f9c9f3163d)) (q (w 0x297a729c17b092a 0x1f142664a5f8312 0xe2c2414e558ef2 0xac7204e579916) (w 0xd12720c29d053e 0x231a72cc227043a 0x1ad432a8691053e 0x1b441f686309cb7))) (q (q (w 0xdb42374e5d8bfe 0x1c6439c4e5f89de 0x70c1c385968e73 0x138c3d64e618d02) (w 0x3c42324e6389ce 0x399e34889909ccb 0x772586c1b31619 0x39ae03c8e69832e)) (q (w 0x1b12736c1cb0b35 0x2b0a737c5bf0b8a 0x170c2e08a4b161a 0x39c63418e3e961b) (w 0x2582739c4e912fd 0x216a73ac81104fa 0x15c1c44e778992 0x39ee2ce85929cf3)))) (q (q (q (w 0x17042c980610b21 0x39bc4b44e7d8b86 0x170413e871c9cff 0x1c762df83bb076a) (w 0x246273ac0731ce9 0x63c5794e819586 0x16fc0ee839d1d07 0x1dc2118e858b86)) (q (w 0x1dc0ee4e879232 0x9342b9818f1232 0x9f470e85c30b7e 0x3a261da83bf0776) (w 0x12346748ae90f25 0xdac1b888d91866 0xefc1dd83b50732 0xd9c49d891900ee))) (q (q (w 0x93474483591d0e 0xeec13e8e1d1146 0x10a2574c3b5077e 0x112c6b74e8797e2) (w 0xdea744c6791a66 0x76c2c38db100ca 0x1e8c46c81b70572 0x105c2728c6513ca)) (q (w 0x1b442e785d105a2 0x28246ea86371c8a 0x17e43488e671672 0x16d41df83bb076a) (w 0x16c42b7437b91f2 0x2362745c5c30b7e 0x17143718e8d8cfe 0x1c6c63b4e8f8b82)))))) (q (q (q (q (q (w 0x6e406d8655083a 0x75c151829d0c6e 0x6bc26c80231c92 0x1b0c176885b117e) (w 0x17140ff8e6f0612 0x16d41df83bb076a 0x63c45188f90b7e 0x146c1bd4c778bf2)) (q (w 0x1a442fc86d10c6e 0x150c2d88dec86f7 0x18dc270840f0a8a 0x170c0ff817d0da2) (w 0x37b64b4869112c2 0x25a46f6837b1c91 0x3a3c4b685f918ee 0xeec1da824d1d16))) (q (q (w 0x9fc2bb8335077e 0x2ba44b0820503fe 0x9fe1a088a31292 0x23621bdc5d113c9) (w 0x9fe13f8ae98576 0x246263bc6591bf9 0xacc45f4ded9c8a 0x39ba748c1971d1f)) (q (w 0x3a4e102896915de 0x7c40ee85c91ce9 0x39fc451827f049a 0x65c46c82b91b62) (w 0x228c1df83bb076a 0x9fe13f833b0682 0x22fc73ac2b311b1 0xadc46c427f84fe)))) (q (q (q (w 0x37c42d427f84fe 0x1bcc7374e7f853e 0x3a56102896915de 0x18da74bc1670a51) (w 0xdc41cb4e99884e 0x112c34286729d37 0xa2474ec5c30b8a 0x77e15d81de9d3f)) (q (w 0x9341628e69117d 0xed41df859f1822 0x169c45180790776 0x169e48c827f12aa) (w 0x49a750c17d0a8d 0x39f40ef4ea382be 0x170c2e085a70b26 0x77e13f89550cee))) (q (q (w 0x20422d3c67b0dc5 0xe6c451807504ee 0x1a0c46c4e7d9496 0xdac753c5911d4b) (w 0x1c744b08e191cfa 0xed410388851c92 0x25542e183bf0776 0x81e48c85c104fe)) (q (w 0x2ba38ecac31145 0x3c02b805b0122 0x228c56181b31b32 0x1094408827702fa) (w 0x39f4207864512c2 0x7fc1268919040e 0x170c2df83bb076a 0xdac2e0827f12aa))))) (q (q (q (q (w 0x9fc4aa85c31d4e 0xeec1df8db10b82 0x78438e4207876a 0x78612689190366) (w 0xe6238ec7231c59 0x16cc03c81dd1d06 0x366603c8e84910b 0x166c53cca790561)) (q (w 0x221448c4e198d06 0xdac2df824d110b 0x1a0c2e181e10b36 0x77c2e0827f12aa) (w 0x3a440ee41df9146 0x9f42ce8c111446 0x255412688a303be 0xeec1df8db104fe))) (q (q (w 0x77e46c8207076a 0x258448c84251cf9 0x77c13b82791c3a 0x81c0f0859b06d6) (w 0xed41dd83bf1b62 0x236434185c30b82 0x22120efc27f12aa 0x78645185c30b7e)) (q (w 0x15b20efc34103bd 0x1972103c56f1b3e 0xae446c427f888e 0x19ec58f41df83be) (w 0xeee02d8a30876b 0x33b21dfc44b1c45 0x157a442c4d90896 0x28f2518c213042e)))) (q (q (q (w 0x8e44f24d9f945a 0xa0c1428a249c3b 0x2bee1b88afa9c47 0x38b633f832f15e1) (w 0x77273ec1050905 0x18469c4e8380f2 0x3a163b587ec9a73 0x2792748c18f0539)) (q (w 0x65c0f84ea78bfa 0x1aca755c5c91d53 0xdc45254ead8d22 0x3ac6390875c9d5f) (w 0x63c1514eb39b52 0x3ade0b181289d6b 0x1ac275cc3711791 0x58c42d4ebb9cee))) (q (q (w 0x25ec32b8dfc9d7b 0x3b0616889e49d7f 0x117a761c4211529 0xd742b04ec589be) (w 0x1eb438d8ec78332 0x3b2e73b85249d93 0x3b362e685cb13c9 0xe2a767c1631479)) (q (w 0xbb473f4ed180b6 0x14a2769ce6f1cff 0x103c49d8ebd1cee 0x171433f8a769cef) (w 0x3b5646c8a778b82 0x39dc7494ed78dfa 0x6cc5468e8e9cef 0xdac46c86830b36))))))) (q (q (q (q (q (q (w 0x246445180791496 0x170c2ce85a51292 0x192c2078647106e 0x77c2df89610b82) (w 0x2fbc0cf8b8e9d1f 0x149c09182a309d2 0xa1442d816301be 0x23e47378ed305da)) (q (w 0x2a6c42d4e939276 0x3a4c76cc9691da7 0x16ac73b8949117e 0x25b449d8647081e) (w 0x16fc2e0864b1dae 0xa0474e4e9383be 0x39dc45f8e6f1cfe 0x77c2df85c10c96))) (q (q (w 0x24ac73b88bf1db2 0x3a4c4518a4b06e2 0x25b449d88d91232 0x1704325840f1dae) (w 0x25540ef85bf12c2 0xdc474f892a9cdf 0x204403a840f0736 0x170432589190876)) (q (w 0x39de4b081df0b7e 0x118c749c03f035d 0x7fc246844b0ae6 0xadc2d785c30b7e) (w 0xe741b883591256 0x1d446c8e770736 0x39bc21d89191022 0x192c2078e8f12aa)))) (q (q (q (w 0x77c2df85c10c8e 0x7fe574883712c2 0x2fa2737c4bf0a45 0x3b4c45f4e7780f2) (w 0x2e404987929d1f 0x3a7606c8e4a8f27 0x25b43848e8f12d1 0x2584389893b1dae)) (q (w 0x3a3e141829c92c3 0x1b424b0ce7512c1 0x7fa73ac4eb0c06 0x1e741b041ff92c2) (w 0x123429f49618e46 0x28d471d4e9f8a02 0x3b4e2768e4a9c77 0x3b5e22284ed08dd))) (q (q (w 0x1c7c3ee4ed986e2 0x3b761428b8e9db7 0x1c8a5f8cbf10859 0x1b403280b50f26) (w 0x1e4e0ef88f900c6 0x3b7e0dc8379167d 0x10641ce83cb0a51 0x17143858dc69dc3)) (q (w 0x51442d4dc78b7e 0x172434886b11616 0x7fc49d8dc712d2 0x3b962508e549dc7) (w 0x7c2773c74902d5 0x2462774caf503a2 0x3a942cd4d999b32 0x15bc0f0836b1d4b))))) (q (q (q (q (w 0x1e40d981dd031e 0x17044aa89191586 0x2ba431385c30b7e 0x252441b88a303fe) (w 0xec3c941e19dc6 0x204421480b70f7a 0x774031807900e6 0x103c1f68e8b031e)) (q (w 0x2ce456f86370b9e 0x77c0f085770bf2 0x371c4b486910c4e 0x228c0ff8ae91276) (w 0x3b8c4a4815f106e 0xfc4525891883bf 0x7640d98ea483c3 0xdac1ac8573031e))) (q (q (w 0x246403c8a4b073a 0x170c2df85c112aa 0x24623c9c949106e 0x1f3427887bd9d5e) (w 0x16d450484a10ef6 0xc4a408c8a311f2 0xb44745c7610f16 0x7842da88111d4b)) (q (w 0x2b7c73386310b9e 0x25a434887930bf2 0x3b8c41b893b1b8e 0x228c0ef825704a2) (w 0xf1c772479383fe 0x397435886b3028a 0x1e4c316862f0da2 0x1a4447c85b503be)))) (q (q (q (w 0x7fc49d8dc712d2 0x1e4e039842883bf 0x20461f685ff0c6d 0x17243148d991291) (w 0x216a4a4c1ff106e 0x23e42da89e50986 0x366417d885a9b33 0x1acc31c82d1078e)) (q (w 0x18042ff89490d62 0x25a4348897f0da2 0x366645181ff1b8e 0x77401580df0345) (w 0x1e43c94eaf8252 0x39543aa87b71d5e 0x16d42508d9b0ef6 0x16d4745479391f2))) (q (q (w 0x366c11a8e809b37 0x18dc3c98a0905a2 0x17442e7894916a2 0x20446e389690b92) (w 0x20dc49d81df1b32 0x27920efc1ff1146 0xf1c72a82f305f6 0x18cc31c84a10c02)) (q (w 0x20440ef86b10d66 0x1a4447c85b51b32 0x7fc49d8dc712d2 0x24642358a4a83bf) (w 0x13c43de87c10cba 0x1dec4f287cd05b2 0x16d450484a10f52 0x18bc12b825111f2)))))) (q (q (q (q (q (w 0x1b445a885c90b9e 0x25a434881df0c56 0x228c41b893b1b8e 0x9442da8ea503fe) (w 0x77c3158b5104ae 0x7fc49d8dc712d2 0x18bc36881e11146 0x371c4b486910c56)) (q (w 0x77c41b81ff1276 0x3a9435941e19146 0x16d46e389690d22 0x1ef65e089188f27) (w 0x95c128879312fd 0x228c0ff8dc712d2 0x27941798e548f27 0x204647c85b50f9b))) (q (q (w 0x20441e583c70f79 0x1ac435987930942 0x94412b81e11cba 0x371c4b4869103be) (w 0x24ec0ff88371146 0x78611a81da83bf 0x2bbc32a8e7f117d 0x12f431486c90da2)) (q (w 0x8142e285250a4e 0x25a475e81ff0b7e 0x2c3448c4793906e 0x18dc2fc89550d02) (w 0x24623dec1ff106e 0x24ac3de88118842 0x1ef60ff879309d2 0x308c45f82d91cfd)))) (q (q (q (w 0xf3c36489e515de 0x18ac3178529097a 0x13ac3de825104ae 0x171475e879309ca) (w 0x23e42df85b5040a 0x7fc451883703be 0x30ec2b9479392d2 0x2f041b583590b36)) (q (w 0x1a0448c80791496 0x170431885f912aa 0x7fc41b85c30b7e 0x2ae40c8876a8f7b) (w 0x19541418b770546 0x216c73f8b9b01be 0x1b241768aef117e 0x17142928527097a))) (q (q (w 0x23e42df85b5040a 0x20dc4b48ebd03fe 0x1a046a58e7e840b 0x144aa86c9117e) (w 0x14a43de85f9097a 0x170c2df85c50c62 0x204449581ff106e 0x814274892b0896)) (q (w 0x77c4b487931d7a 0x8160ff88a3106e 0x7fc368862b1291 0x25246f645b58d22) (w 0x39dc48c45bf83fe 0x236434281150916 0x24ac22585bf0c5e 0x20dc2da84e109d2))))) (q (q (q (q (w 0x8143488ebb03fe 0x3b520efc8a303be 0x24ec0ef896d0dfe 0x81637f86e683ff) (w 0x16d634984a10d61 0x16fe41b8ebd03fd 0x149429384bf16ed 0x1bcc53b82cc8b87)) (q (w 0x77c4b689691d2a 0x3e4391479395d2 0x16fc76547bd81ee 0x1baa0ffc1ff0f26) (w 0x17042e283231d1a 0x77c4b681ff09c2 0x7fe16886b283bf 0x16fe34a82f10d65))) (q (q (w 0x18043b245c193ca 0x1e4e2808b1a8b8b 0x2792408c685022a 0xadc0ef4837841e) (w 0x84431841df91b2 0xdcc38d485b8c6e 0x22fe1ad83969147 0x173c35883c70c61)) (q (w 0x24661f68c9c91f3 0x24ae34281151635 0x23d249dc4251c41 0x77a4a4c2a30322) (w 0x161a0efc8d90572 0x10ec32548d98366 0x25a61918d1692ab 0x2b7c4b6c6510b05)))) (q (q (q (w 0x1dc1cd4a778bf2 0x107e262841e9573 0x39638a872f01c9 0x1cbe11a82390b05) (w 0x148a574c2170c71 0x3e40924aef8842 0x1440ed4b0d80ca 0x18da1bec37d0096)) (q (w 0x38ca61dc3f707da 0xde42394c9d8a0e 0x19726a5c7bd0e46 0xfcc5814d99894a) (w 0x371e6de846e9b37 0x200267ec50719f9 0x8bc0de4ded8942 0x762719c1d903ba))) (q (q (w 0xc8c6eb4e7780a2 0x1b2434786d09baf 0x3a0634a86b29cff 0x257a746c75f1c65) (w 0x384c0ed4e958c62 0x32744634e1383b2 0x3a9645688c5116e 0x1e0e17f81f70f05)) (q (w 0xa1a757c2390625 0x29541584ebb8e42 0x1b1c1a2865f13de 0x279275ec1df0e16) (w 0x1d92765c377036e 0xb5c32e4d8f9b1e 0x20f4726883e9dab 0x171c6064ee39046)))))))) (q (q (q (q (q (q (q (w 0x4f25eec6cb17ba 0xac0ee413d804a 0x16ec32e4c0d804a 0x1d6471945bd8b7a) (w 0xfac1f986309dcb 0x3bb634b83ac9dd7 0x3bbe36b86d507e6 0x176a778c21103b9)) (q (w 0x65c47282a3042e 0x3bd613e83449de7 0x3bde41182b31049 0x3be634c82d10da9) (w 0x9440ed82370c69 0x18342a78d968c6b 0x32744a84efb8b3a 0x1f0277ec8d3126a))) (q (q (w 0xdb41b88eff8f52 0x19fc18e8a7a9e03 0x95c12887649e07 0x17761e785dc9e0b) (w 0x22e2747c2f11d1d 0x1d7c0de4b95972a 0x3c1e1b68371075a 0x207c41e8b4d136d)) (q (w 0x1b042b94f0983be 0x3c2e37f89fc8d83 0x231c786c2b311c1 0xbb475a8b569e1f) (w 0x39da5abc5df13be 0x11c0ec4e778096 0x39de73b8473009a 0x364275ac3cd0c71)))) (q (q (q (w 0x3c462b98d918076 0x3ad65bb8eb50759 0x2f4a789c3cd1725 0x250a78ac67f063a) (w 0xa8a78bc6f30e16 0x1c8a78cc19105ea 0x18342d34f1b850a 0x153c3068e7a9e3b)) (q (w 0xc743724e7b8cf6 0x1a41cc4f1f8cfe 0xacc45b4f2186e6 0x8540ee4f2391a2) (w 0x231c5fc88ac9e4b 0x3ca6333856c9e4f 0x3c9e46386f31e4d 0x3cae33d861b1be1))) (q (q (w 0x2302796c59d0ad9 0x22e446388bb1cf6 0x3cc62f681ae9e5f 0x2304796c54f1e59) (w 0x26ae45c88bb1356 0x8224c1c1df1305 0x77c18a420983be 0x289e0ef8a26862b)) (q (w 0x17d2180c1df0601 0x77c4c045f583be 0xc9e0ef83269303 0xc125a6c1df1699) (w 0x77c5ac430583be 0x560ef801496b3 0x2dd24f7c1df13dd 0x77c00d4b7583be))))) (q (q (q (q (w 0x7e0ef801e8037 0x317a486c1df1219 0x77c61e4c5f83be 0x31760ef8c5c987b) (w 0x2d1a639c1df18e5 0x77c1704b4783be 0x27760ef89dc85c3 0x3162718c1df1c61)) (q (w 0x77c52f4c5983be 0x77e0ef89f294bf 0x27ce4638dd71175 0x1ce26ebc8f712cd) (w 0x2092799c8270176 0x18e279ac2b30586 0x3cde318860b04a2 0x3ce60b78177105d))) (q (q (w 0x2d4279dc01510e5 0x2dea79ec237046a 0x3c9c4624b7b8e3e 0x5400f87ee9e7f) (w 0x3d0e3088bf69e83 0x3d163ff8cff11b5 0x1fc27a3c01f0fb1 0x3d2600a801f0036)) (q (w 0x214a7a5c1730fed 0x6c79d4f4d82ee 0x178c2b74f4f803e 0x3d4e2d58f51834e) (w 0x3d5600a801f0fa5 0x56a7abc33119e9 0x40c04f82e585ca 0x3d660048da8813f)))) (q (q (q (w 0x355a7adc6550539 0x6c7a34d578b42 0x3d6c35a4f47802a 0xb8426d8db09eb7) (w 0x37c45b9861b0c32 0x1bc434d881f0cf6 0x3d761b984729be3 0xca43738dbb02b5)) (q (w 0x3d7e5ac82090cf6 0x1b9a198c33119ed 0x3d7a67bc6310bee 0x17242b143318662) (w 0x3d8664e88909ebf 0x3c544484f639152 0xc941044f659152 0x152c6d443258656))) (q (q (w 0x6c4014f678eb2 0x1b2a7b4c015003e 0x19ac5784f6b843e 0x3d5600d8f5495e3) (w 0x18da7a0c01b1e81 0x3244394f6d8bfa 0x3dc60bb88d09edf 0x1c8a7b9c2b311a1)) (q (w 0x18043694f758046 0x11cc02383989eef 0x2bdc71f4f7986e6 0xa7271fc6831b56) (w 0x10bc2a14f7b842a 0x18043194f7d8e0e 0x16ac2ef8f289eff 0x1d6c3d64f299976)))))) (q (q (q (q (q (w 0x1e4414183129f03 0xf1e1e383969f07 0x165a7c2cc730689 0x2bdc2c94ddf9bbe) (w 0x22ec5ad89b295ef 0x8e410b8b7a9f0f 0x2cee2708b3a9f13 0x29ca7c5cdbb02b1)) (q (w 0x18442c94f8d834e 0x10c421b88fa9f1f 0x3e4e28288fa9f23 0x192a7cac5051ef9) (w 0x1c1c65d4f978c2e 0x177c2d5856e9f33 0x3e76270897a9f37 0x17ce2b783dd0be5))) (q (q (w 0x35927cfc71b1cc5 0x35964ca86c307ae 0x3dfa7d0c5f70b25 0x173c1bd4fa390ee) (w 0x3fe07f887286f7 0x2d62671c32319c5 0x1d41cd4b5396a6 0x3e4033812496b3)) (q (w 0x3e9e2fb85949f4b 0x18e27d4c7bd0759 0x36ec3754fab849a 0xdcc7254fad82b6) (w 0x3ec633085709f5f 0x3ece2fc837115b1 0x330276dcedb0bb1 0x371c2914cc182ce)))) (q (q (q (w 0xcae19582b09b8f 0x151a7c5c67b1f15 0x3e2c7124fb5886a 0x356c47d86a1096e) (w 0x5dc2a0854507aa 0x12de19185070dce 0x24fa7c5c36b1f4d 0x1a9c4de870b09d2)) (q (w 0x134c26d88fa9f4f 0x3ee61c4859a9f6f 0x8227ddc06b14fd 0xac4337828b1f1e) (w 0x25da7c7c683064a 0x3ef627084e917f2 0x84e16882130f05 0x2b627dfc4230735))) (q (q (w 0x3d027e0c0f906f2 0xb827e1c50d0a2a 0x2dcc6f88f2b09a6 0x221a6f8c81f0d36) (w 0x25127e2c1871f36 0x260a7e3c5a30b52 0x3f263728d1d9a3a 0x1a6c371840b16e5)) (q (w 0x29660b38a589f97 0x9c434f8ba513dd 0x2e961a28b7504ca 0xd126e2c1671b89) (w 0x1d6c7824fcd862a 0x23d27e7ce3303ba 0xc8c5d24fd19e32 0x3f562578f4e9fa7))))) (q (q (q (q (w 0xb147ebc2bb1159 0xa8c42088e49fb3 0x3f6e2f389829083 0x276a7eec21f035d) (w 0x15c27edcd8b1fb6 0x165a798c56d1e62 0x2d341a2405d80ba 0xed630d83b49fbf)) (q (w 0x207a7f0c61b0b25 0x2bdc2cb4fe3858e 0x54c27d848895ef 0x260c1da4fe582b6) (w 0x3e121dacb4d0616 0x57c1a24f85862a 0x5400d884c9fcf 0xadc4364fe9803e))) (q (q (w 0x3fb61168fd09fd7 0x3f827f7cc5318e5 0x3f8633d820914be 0x2f3a7f8c5e50c9d) (w 0x8227f9c60d0c1e 0x9a456e4ff58bce 0x3fe610c864e9fef 0x197c3308da31639)) (q (w 0x368e2d487010bbe 0x3fe61038ff90add 0x3fee10382190add 0x2a327c5c1b31f15) (w 0x16746674ffd8366 0x29ee3108a7a999f 0x31f27ffc4e117f1 0x2fe65fc850d0a2a)))) (q (q (q (w 0x400628685151fd1 0x400e3618667040d 0x49a802c04f1e65 0x3ac40de500780ca) (w 0x402e1eb8994a013 0x1b0a53dcfcb14f5 0x714195500ba016 0x17b47b58a728657)) (q (w 0x87e10f857294e7 0x3cca7b5c069148d 0x17ec753500d86e6 0x403e0c8829c9d4f) (w 0x76a195c6830655 0x9247dc501180d2 0x2eca7dcc0a3013a 0x12445034bb3807a))) (q (q (w 0x22162468884940f 0x37a2712c6ff1c49 0x5d467e4de98e0e 0x3f160c68fc499fb) (w 0x3a22618c6831861 0x209c39c4e89891e 0x26ae35389aa8e73 0x3c0238ec34b0e39)) (q (w 0x5c04f4f01869e 0xdee2db837a813f 0x12da766c5b71d99 0x16e475344b78dfe) (w 0x3ee61218fb89d4f 0x3c1a6f8c67b1be1 0xd2c7774f0786e6 0x3b2e1a58eca9ddf))))))) (q (q (q (q (q (q (w 0x38a21a4c3491d69 0x16ec7804e299772 0x27e1dc809e9d6b 0x3c1a6f8c6f11be1) (w 0x2f64777434b8696 0xd265c283489ddf 0x2dce5b98f2b05c1 0x392a780c50d1b61)) (q (w 0x3fd2783c41b00e2 0x3cae36386cb0d3e 0x35927fac0750251 0xac2809c69d09a6) (w 0x3e4a80ac65f0cd6 0x17e438e4f9389f6 0x85c31950178bfe 0xe5c7838398a033))) (q (q (w 0x3a16742860a9e0f 0x217280dc1950541 0x398c292501d8842 0x1864657501f8e36) (w 0x2c12657c54f0b3e 0x3ede26d8fb71f26 0x151c2a084351f25 0x3d3a7dbc1711f6e)) (q (w 0x1c0469450218a2a 0x273633a89cc9a53 0x13e4486801f1e75 0x13ec2a04f3b8a06) (w 0x3684667502389a6 0xc4436b4da18a9e 0x165433785f70562 0x11c41b580f50b2e)))) (q (q (q (w 0x409627486831426 0xc161828ba70411 0x6c00f801506ad 0x40a633386c6a04f) (w 0x223a07fc10301fd 0x226a081c12900f2 0x65c420502b9542 0xa82816c4d91083)) (q (w 0x3dc091502f850a 0x40ce07c8122a063 0x11ba81ace2b13c9 0x1e943d48dbd0946) (w 0x36f607c84708f4b 0x247281bc5c711c9 0x111c80b50399542 0x40f63818ac0a077))) (q (q (w 0x21ac6b090231821 0x40fe26c815f0a8e 0x1b0a820c0490379 0x219c5e150438d3a) (w 0x35ea433cd290bbe 0x41162ce85df1b42 0x3d52823c4310a7d 0x2332824c4d509ba)) (q (w 0x413615d904b9542 0x58c827c2bb1091 0x58c42e504da09a 0x414e18e8fcaa0a3) (w 0x415627084e913e5 0x2b0482bc2bb11a1 0x416635389ad0cee 0x244282dce771f9d))))) (q (q (q (q (w 0x40b4468502ba056 0x1a9c4d682bb11a6 0x2aa2816d04d1fae 0x224282ec4e11e2a) (w 0x58c424505f8576 0x4162831c12920c3 0x417c816859f209a 0x13a478a883ea05b)) (q (w 0x59440d504d89c2 0xed44db50598fea 0x40b68168a20a0cb 0x191c44a83631899) (w 0x177c24e856d1ff6 0x217a626c54f0b3a 0x229c41d903902c6 0x41a681c88a6a0cf))) (q (q (w 0x119a833d02d20cd 0x41ae1b38a87007e 0x27ba836c8411299 0xcaa837c34504ca) (w 0x2d3407a8fb91fca 0x2224234906f024a 0x24fc38584d90d06 0x41c618d891d00f2)) (q (w 0x41c440a816110bd 0x2374836854f02be 0x41a449f870b09b2 0x230c41d88a720ce) (w 0x25944cf502da05a 0x3c5449049658d36 0x2a8429284e109d2 0x362c4439064a0cf)))) (q (q (q (w 0x2d326c5cba31242 0x9f40b9906f15ba 0x21d448d88050636 0x362c2748527081e) (w 0x2a846e2812900c6 0x7545c28b7695bb 0xd3422282a10e46 0x105c38e846f0cb6)) (q (w 0x41944634b858a4e 0x11143918b769b17 0x105c38e8a13069a 0x41a62748bd90a4e) (w 0x41a443a90651241 0x4a4091806d01ee 0x2a842bb8add161a 0x337256ed067097a))) (q (q (w 0x1bc2088393155a 0x41944558897155b 0x149471c8527097a 0x2284432905d0252) (w 0xb342348add1126 0x3d0a56ed02d0d0e 0x9f41a28b4d038a 0xc6c42187f710ba)) (q (w 0x218c761884e9e87 0x137426a8f6920a6 0x419e25e86831e86 0x3862836c2670689) (w 0x8fc0e2866b09d2 0xd144f786c71032 0x8fe832902920de 0x2164425822d1291)))))) (q (q (q (q (q (w 0x8fc1768b4d108e 0x419c18d8b0d1086 0x21140b1816702be 0x2b740b1884902c6) (w 0x2304472894a847f 0x2f8c20e901e9293 0x14a4274896b1216 0x398c5c24add8a4a)) (q (w 0x41a4463890b0e36 0x407e6f18526970b 0x131c39184e9075a 0x23fc4af8be30982) (w 0x131c5c2506790ba 0x419c834896b10c6 0x48c03680f715ba 0x1a9c5508b0d0252))) (q (q (w 0x2b7637987090aee 0x29d45c2ceaf0da1 0xa8c1508ef90caa 0x41a43d280270f1e) (w 0x38e42938047082e 0x285409481230a4a 0x417445288ab2062 0x2b7444988a1111e)) (q (w 0x15dc23487090de6 0x41a44704add847e 0x1b407b842b0de6 0x2a8458681290246) (w 0x15dc3538add1122 0x3be47e74add847e 0xf2c1b04eaf8546 0xa8282ecec316e2)))) (q (q (q (w 0x2dda7e7cfcf0506 0x371e2918dc7088a 0x18d47828ef911e9 0x371c29085dd0c72) (w 0x1c8c38d87a10fba 0x13a45ec87190e2a 0x371e14082b08bbb 0x4172833c3f30e39)) (q (w 0x65c3de85dd0f3a 0x47c7578191032a 0x177627486a701ee 0x275c03c806d2075) (w 0x1774092847108ea 0x211c42c884b09d2 0x2c340b1885d10c6 0x8fc2bb87090de6))) (q (q (w 0x58c422423f95ba 0x8fe56e823f0bbb 0xa7c19281c51b8d 0x1a0c176830b169a) (w 0x17b40e2820895bb 0x239418888310562 0x1a3c34f85c70daa 0x208436386cb0cd6)) (q (w 0x39fa757c683103e 0x20aa81dc5c70c52 0x3abc3848839142a 0x149425e9065107e) (w 0x208c40f8add209a 0x1fd418d8ef4a0bb 0x3bd60af881b02ca 0x41c625e8ec31055))))) (q (q (q (q (w 0x3bd441c904d1d5e 0x36c2757c81f15ba 0x414c839c4d509ba 0x1a0c757883f136e) (w 0x20e2757c81f15ba 0x1bcc41f870920e2 0x40ec0a28522a0e3 0x41d60cb88e50546)) (q (w 0x1daa83bce770e71 0xeb41418a750472 0x1304263829f1c4e 0x108476183fb028a) (w 0x206c78c90751056 0x1bcc41c883f20e2 0x2b7482e8eaf0e12 0x207c41386a701ea))) (q (q (w 0x41344108823106a 0x387282ec23f104a 0x20fc4eb89851df2 0x149c25e83eb20ca) (w 0x207c41385251c72 0x38762388445106a 0x17dc1268e451055 0xab441c859b068a)) (q (w 0x1a0c77a8eaf055e 0x20aa156c15f0a9e 0x3be411c876516ba 0x1bcc41f89d7130a) (w 0xbb44188e1d055a 0xa7c0c88195032e 0x11d44cd836b0542 0x20d4826905d08e2)))) (q (q (q (w 0x209c4118821104a 0x654719423f847e 0x1d0c38c8757055b 0xfc438e42af8e8a) (w 0x196c142899b08e6 0x141404c815a8e3b 0xa2c6148ac28eaf 0xd141268b751222)) (q (w 0x30a618d887b0d06 0x264339848902a5 0x13742b98e4908ae 0x115e35d86bf09aa) (w 0x2640ad83ff0169 0x17ac1b185728913 0x117c1148bb28d77 0x1a7422680b70d92))) (q (q (w 0x12262448e49087a 0x166c65481c9010d 0x28340ad840b07fe 0x1182364c6830132) (w 0x11345558ced01e6 0x1b242444a0d8d3a 0x1aec5068e490682 0x24d42a7849d08ae)) (q (w 0x24f47e7818f032e 0x202461487090de6 0x24e444d86830aee 0x1a1c45b887b15ba) (w 0x71480a44578636 0x12261a286c713de 0x47c22b816110a5 0x2c3423480f52056)))))))))) (q (q (q (q (q (q (w 0x115e816823f1136 0x1b2609280791221 0x57c0b98abb0251 0x8fc44d86c908ae) (w 0x12240c4901488af 0x62415844898d8e 0x1a0c2448add0316 0x27be07a831b0d93)) (q (w 0x41ba506c70b09b2 0x2aee38584d910ea 0x21d448985ed0649 0xbb458c8a231576) (w 0x1c74150829f032e 0x2834092807900da 0x1c76586870b0aee 0xcac3378fb91fc9))) (q (q (w 0xcae18d8489169a 0x1364341846901ea 0x22ca244c8690e16 0x1c74244812500f2) (w 0x1fec03a88968e3b 0x219438584d920de 0x8541068638941b 0x23c4452840f1853)) (q (w 0x1fec0258cff0a86 0x266c0b0847309c2 0xa8c422822d0cb6 0x28341768b4d053e) (w 0xc6c3648cd30046 0x27bc43288a11126 0x48c09284d90e16 0x136438e888f13de)))) (q (q (q (w 0xb3422b81770e16 0x150a22bd02d0d0e 0x166c20283fd1e72 0x8246d881c50c3a) (w 0x239441885ed0bd6 0x1b1c2e3869f0d3a 0x20844118b192052 0x136440f870b0d06)) (q (w 0x3d7441546c9905e 0x3d4116865b1fa2 0x2b745a6829f1036 0x207c41a86c905da) (w 0x209c4118821104a 0x311211fc23f08ae 0x17dc4eb445789aa 0x70434181828d93))) (q (q (w 0x1c7620d86308307 0x27be26a84dd1ed1 0x2a1a506c50d1e9d 0x29e256ec54f0352) (w 0xc442fb8595131e 0x409432989850da2 0x324a53cc68309d2 0x7a42a185950c7a)) (q (w 0x11cc03184e106d6 0x18f632d81251336 0x15842af83cd1c5d 0x196414a8a751eee) (w 0xa8c15082830caa 0x3116142829e852b 0x172c1ad841b07a1 0x13b42228b7887a3))))) (q (q (q (q (w 0xeb42e5871c96f3 0xbd43b4471d9c56 0x6744784c9385de 0x1c743008c930546) (w 0x3e407b87bd0e42 0x37241ae89ec99a7 0xa1406349ed833e 0x2de41d68723088e)) (q (w 0x5140a1813b07a2 0x23c4300871c9c3b 0xa8c142819d0e46 0x383c3d64eaf853e) (w 0x3bd62388b5d088a 0x8fa7aec3d306d1 0x38744244fb9856e 0x4940338e1d9d5e))) (q (q (w 0x236c46b88c90246 0x168446988cd0b4a 0x21b426c906511c2 0x334e66988489fcb) (w 0x419447083fb1fca 0x235c43688c909b2 0x234c46685a511b6 0x41840914fe58b42)) (q (w 0xc4c1ad8eeea04b 0x180408f8ef916e2 0x1c7450a8daf1d5e 0x1ef421084e907f6) (w 0x27b407b87190f16 0x13747e14eaf81f2 0x2e8c33d906517a6 0x40947578eef91c2)))) (q (q (q (w 0x234c4f68fe511a2 0x16942d088db119a 0x3abe46b886d1192 0x19ec378850716e5) (w 0x38744694b738d36 0x419447088d71192 0x387646d886d09b2 0xa8c52f818f0c79)) (q (w 0x1c2c1768303053e 0x3e347e6812302be 0x1ffc13b8e1d0a9e 0x19c1fd807500de) (w 0x4194470870b1d5e 0x57c092886d09b2 0x193231ec8db0246 0x33fc21d84e10d92))) (q (q (w 0x1d431e87ff04f2 0x48c092815f119a 0x4194470870b1d5e 0x334a31ec86d09b2) (w 0x235c46488d313da 0xc4c5de46c991b6 0x25c32a828302b6 0xbb45a6829f045a)) (q (w 0x66c3b04bbda0de 0xa8c11687190506 0xbb45a6878b053e 0x3fd20cdd06f177a) (w 0x66c3ff8bbd82c2 0x153c7c683151092 0x235c46483fb0d92 0x4194470870b1d5e)))))) (q (q (q (q (w 0x3dc407a886d09b2 0x18f407c80f70a32 0x2ef4424419b91b6 0x37a47a084fb1e8a) (w 0x66c31382791f2a 0x146426c8f71119a 0x4184468419b9d5e 0x1e3c5c2463d8336)) (q (w 0x1e9477c865514ea 0x9c20b82a30542 0x41a429385251c72 0x21b477746c989d2) (w 0x8245a68ba68f4b 0x9e43268a010c22 0x2ab436488db0856 0x149471c840f097a))) (q (q (w 0x13a431e81290a4e 0x409407b80f90f4a 0x235c757819b11a2 0x3ee446488ad10da) (w 0x66e11f85770d4e 0x209231ec283053d 0x8fc0cd86c9856e 0x8fe26c8b728337)) (q (w 0x2b2500c3231f95 0x3f2c8394b738452 0x36c25c2c32320ca 0x408c43585471ac2) (w 0x2e9e26c85191e72 0x1652539ca732005 0x190c31d81e91cf2 0x7a62d285431efa)))) (q (q (q (w 0x215231dc4010b35 0x65c47e464381be 0x6c00f835091fb 0xd9c1b18bbd8782) (w 0x7c1aa846499a7 0xf0400d801518ba 0x38760e08a7898bb 0x171c2ef88e910a9)) (q (w 0x1274233899d06b2 0x38762d28e1c9cf3 0xe741cd835b1f5d 0x380670083989d5f) (w 0x3436686811d1a0d 0x275c5ae83f3183d 0x65c7194c1f88ea 0x3d1615b88489ddf))) (q (q (w 0x5ac1e6825b1679 0x49c38d82af0f5a 0x2f04525846d06e6 0x13b47a68543081e) (w 0xabe1fd807909c2 0x1eb4232841b1869 0x11c45ae8443088a 0x3d47a6832a9f1b)) (q (w 0x13641fd82af1f1a 0x216442e884b109e 0x11a442288531086 0x21247a286830aee) (w 0x36407080df01aa 0x2af8336 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,8412530502476195242009),(4,56631425687559),(6,1805979735667294212),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,729663412976517148),(24,62871669684270893737582734),(28,66800826099900788803485832),(41,999917878961578119),(42,9076843046387410083975),(46,74357498236005667501695111),(61,178283314408939000453610389508),(79,999912927468396679),(82,113260906021007),(114,19948309149407446254534660),(127,810732055700734004),(129,54407860317458441519177748),(132,74356907868128918665355417),(158,22542538678277),(165,56631627227183),(166,115461875015701),(191,170161456337575601869779096912309474443270),(192,68725651152941),(193,70126220951341721758015622),(194,37782953708079925550268453),(205,9335092931777203462164),(208,10773348923201055662084),(209,10773348927599370608644),(210,8560068465856640852101),(215,810742502202318980),(216,1026919682362613892),(221,1324083581899038726),(222,1324114368627269638),(229,819750800968704134),(230,1035923583082487942),(239,77078356160951919157158050),(240,283753167957860360),(244,23386847569633645592039927067964724103721971384480),(247,19949194611137382822494212),(248,59380540940324),(251,1806001728584532012),(255,563017030878879803),(258,1148548761964495038),(259,71335183677961894102401192),(260,102266259734690),(265,37480611401557445557133340),(269,563012083211083824),(271,8707894651363545030829),(287,1148557008704381090),(293,8781505959783715618961),(314,77380587593332631719485585),(319,549493036447842323),(323,1819486138784964626),(328,837769598330101906),(330,172882219891462709547683604692234089562132),(338,8707908163813707849909),(342,88859811116179601865359365),(343,348491185430757972132797193209411357024281),(365,508963389318750249),(367,572019282331623504),(368,77380587633858430155210914),(370,8191336241416805433486),(371,1108009767241474203),(372,563017031214342189),(384,103915996954786),(386,77380587498728999716487330),(390,9445872508950931742893),(391,138551150149807),(394,12819202210),(402,105015642783906),(403,1148522920622260386),(406,4685981958109867147281),(408,633902377990552182424973082774),(419,80273342496835),(420,123314603001751481291939888),(421,262470492369517729969126883367),(424,887298196832829572),(425,896305396087570564),(426,950348591616016516),(427,124804368744580),(431,1459208065542299652),(432,1459221259950268420),(436,125358017388676),(445,309519165997544756919495245870),(446,98531217785703672605704233),(447,12027736550504854511622),(452,117661570228358),(453,126457663250566),(454,126458200121478),(467,12396716470724299653136),(468,463924644064911433),(470,15053020595190753755202),(472,923326993851793540),(474,1148557008704086178),(475,932334193106534532),(477,549711271242537766875483488391),(478,986377388634980484),(479,139103322169540),(480,119860593524899),(483,418877101442646084),(488,4169419074803425943564),(506,38387453479846891496267846),(508,1153060609606779061),(509,572019280922140745),(518,72240992499850645983035528),(527,563003284902903825),(533,141299458998384),(548,1751949738842415122),(555,1139547059999326328),(558,8154348193072454975652),(577,999917878962077846),(580,5132021626030852135335426439675927),(597,2662705),(603,9408956502255955804280),(604,139105066508434),(633,311992929976338370547801489474),(634,463924644199129120),(678,213861857525859),(680,15436906723),(683,1459210814321369092),(710,616568497283720817802066059390),(714,1071984270166769830),(716,1148557009912176828),(723,9445881521099197178046),(730,68726725271643),(734,7181320242),(735,68726724976693),(736,20771378196846996932004104412875571244),(737,1010196855158174857030877593632),(738,119688342123810798424244268),(746,563005485335814217),(748,13429734148748914294828),(749,13429788193594314162220),(750,756658066396815385),(760,1080994217999302828),(761,623994323909329235073576566948),(762,633901471333153050184327495884),(771,13503521126143398363182),(772,13503584177088541343790),(773,13503584176538181550126),(784,1080995317645164718),(785,1144046262788145326),(786,1144045712428351662),(794,4169450593401734242312),(797,74357461319990176701268134),(798,32989308690452),(801,1026875694178836501),(852,436892599463755784),(853,4612240016713468903485),(861,1139536614974398628),(864,76473007717346079250292900),(868,11342643224),(883,1153061708313116862),(884,1144045712428294318),(906,1751936540138848260),(907,436900847075696665),(908,1769950938648330244),(909,1787965337157812228),(910,67793203930858071529938000827497652290),(911,1751958533056086060),(912,1823994134176776196),(913,1842008532686258180),(914,9224412492627606724791),(915,1319590975911280644),(917,140203907317905),(918,138553766846531),(919,56631426015279),(920,1135029716073300092),(921,77380661380308928101482672),(922,3350805),(923,3186967),(924,108099036648620036),(925,3252503),(926,59380540940356),(927,3350807),(928,3318043),(932,3318049),(933,3350817),(935,3219749),(936,3252517),(938,3350821),(939,8301967182756507205777),(941,3252519),(943,3350823),(944,1769972931565568044),(945,1787960941393371154),(946,1783483730447679532),(947,486444287844851717),(948,1819512527466643500),(949,1842030525603495980),(954,3350833),(955,68726255394893),(956,14352044320389790793794),(957,14499618272979467206722),(958,14794766178158820032578),(960,980480551227314684194674253890),(961,37480611392548597035008028),(963,3350845),(964,3187007),(968,3350847),(969,135255031472278),(971,3219781),(972,3252549),(973,3318085),(975,3187015),(977,3252551),(978,139103724552318),(980,14942340130748496445506),(981,1787978535861379090),(982,14610298737421724516418),(983,1801492083522560018),(984,218259904036963),(985,224307217989731),(988,3285329),(989,55531578957860),(990,15089828501747556081668),(991,216060880781411),(992,222108194734179),(993,3187055),(996,12876304794493026664514),(997,3318109),(998,170158797678754987868579696304014959689772),(999,3318111),(1000,80273342496875),(1001,756685010740740136),(1002,1026900988382969956),(1003,729663412976517192),(1004,1134987379439861884),(1005,1143994578694602878),(1009,1080944183911415920),(1012,963850593599782998),(1015,100065357119620),(1016,1035908187637710950),(1017,684627416702812184),(1020,657604719426961424),(1024,168797668150216573936684183442075429158916),(1025,80273342496796),(1032,15101255863),(1038,8191210153272293834887),(1043,548888),(1044,1008886589873487968),(1051,2150158270771006118243477641109550),(1056,77380587498685011130130452),(1062,80273342496840),(1069,62129789599789),(1075,76473745654668521815572648),(1077,9445746396616225054880),(1079,11732701255109542625326),(1081,810728206269186100),(1083,69827176046639),(1086,138003474841748),(1090,139103322169477),(1098,1153060609002791128),(1105,119989097659022580941733892),(1112,12819284140),(1119,454907547997511750),(1125,54429382639636),(1132,91816603738182),(1138,486444288650321940),(1140,486444289657053225),(1142,454900949786730537),(1144,2150098844208105591415719610859524),(1146,2150098844208105591415721020260358),(1147,8389484636),(1148,563017031214809165),(1149,1117012568181407864),(1150,486444289120182313),(1152,8560329705973257527462),(1154,1116972980930379896),(1156,120960775135253),(1158,1148541615004549255),(1164,52232104517700),(1173,123709958054071),(1181,508946893221715985),(1188,72543961702884874863845396),(1194,77380144857966263972266129),(1200,30225949706249592599789572),(1202,1153061709319733421),(1204,140754603065569),(1206,67627347927078),(1213,463922444504809545),(1214,436896998114320454),(1215,69827377741886),(1216,77380661380308377741394082),(1217,140200551743650),(1218,69825297276990),(1219,9408852908468805959840),(1220,9408812373322977894598),(1221,463922444504735766),(1222,563003286044123168),(1223,1071984270166614182),(1224,572024230469492798),(1225,1153061708313116883),(1226,77380587633869427754893516),(1227,328780366661992465),(1228,1013432525396541492),(1229,51682885394454),(1230,9445872506202152960148),(1231,1153061709319864540),(1232,9408852906269715611798),(1233,17114521753),(1234,84122774044758),(1235,1148557009912430812),(1236,71334740735372763992096820),(1237,76471790025011701868167220),(1238,141303955292256),(1239,1153060609405583580),(1240,138549270642784),(1241,60480052568134),(1242,119305065267224),(1243,140204712886460),(1244,1013430876531761305),(1245,136350247354464),(1246,141295700902008),(1247,12950091770787864870978),(1248,977373488384573480),(1249,1148557008301686972),(1250,140204712886453),(1251,8117382627536097214488),(1252,9408852909568586088608),(1253,140202833838296),(1254,1148557009912398040),(1255,77380550740384577997488252),(1256,1253416),(1257,10200875032),(1258,327704),(1259,572017632124526614),(1260,120960776331412),(1261,1153061709319864508),(1262,102266461036706),(1263,9445872508951536042172),(1264,1153060608666992819),(1265,1143998427991883828),(1266,262470492037476332793191841836),(1267,9408979020804787773602),(1268,896315842521899142),(1269,140202833264782),(1270,454903698095767557),(1271,139103053660188),(1272,8412399913481976782872),(1273,9335052399378812420148),(1274,1013428677844189334),(1275,69825498669118),(1276,77380587521269540660576461),(1277,572019281996005438),(1278,9445881507354093682848),(1279,140754200363223),(1280,1153061709319946447),(1281,563017030140600349),(1282,454896551270359060),(1283,122060220588185),(1284,69827377725500),(1285,454896551270432809),(1286,9408843893572164288564),(1287,9076816018191838306482),(1288,68725651243059),(1289,572010484829143110),(1290,508960090515644448),(1291,4685981954812271992864),(1292,1139547611433074904),(1293,2271904730338006202848682145497134),(1294,118761350266973),(1295,9445881522749001547998),(1296,16711352344),(1297,83572547723273),(1298,2150190453584585897409895756611588),(1299,76171182117838041390874820),(1300,5172623582532897940802930366758982),(1301,454892702644117542),(1302,115461875466333),(1303,5608373201692807921688),(1304,55531914371117),(1305,11990861078954968186946),(1306,68726255132717),(1307,463926291520200745),(1308,4686022496006487916625),(1309,1153025970023956541),(1310,508960090381426720),(1311,633898146676441616215547707565),(1312,9445818464106941382829),(1313,118210654806169),(1314,1148555905367113890),(1315,508960089106333704),(1316,4169401049959085973529),(1317,360328107062009881),(1318,7342313101425507639321),(1319,16912310332),(1320,9187550532977523703905),(1321,508960090515308561),(1322,1153024870445277344),(1323,9445818460804647608401),(1324,436871705521209361),(1325,328801260268757017),(1326,563017029805252677),(1327,1040433780048076967),(1328,1044961022798503973),(1329,9408947487359112798355),(1330,508960089106333764),(1331,141295566585923),(1332,88512363921416),(1333,75318694191124),(1334,8560320698774472466596),(1335,572025879736918076),(1336,756683907134595081),(1337,5192923327529889708911492072898728),(1338,69825297104947),(1339,572019281996005414),(1340,70126220757660545743331415),(1341,633902378470275652120437309614),(1342,16711860310),(1343,238708374114467845),(1344,328780366661976069),(1345,1080925486777049109),(1346,594278926303732231058777817224),(1347,1044961022799282309),(1348,328785314934104086),(1349,1148555359906676919),(1350,454892702174330888),(1351,819724959559196725),(1352,563000534983155732),(1353,562979093835128857),(1354,572010485164728400),(1355,121502545084448),(1356,238708374383042582),(1357,572025878662783005),(1358,999887088206897294),(1359,436900845800595473),(1360,328785314934104084),(1361,999903581619470359),(1362,8117513256110117003314),(1363,3726571094801937383449),(1364,9371909852130196578344),(1365,1126035161940942995),(1366,172881056634407380153433250105285157265417),(1367,810716658913746996),(1368,1148553160883421371),(1369,563017031214735452),(1370,311992929939422362203222278210),(1371,67103426624814251081146510),(1372,360328107062009873),(1373,76472859981245758630404168),(1374,136903761772640),(1375,1153058409308528856),(1376,1153058410315186401),(1377,328789163828887577),(1378,1143983578141630485),(1379,2515281262251981717995589676318748),(1380,68010194893611054185111712),(1381,59380406312996),(1382,1008859096646098965),(1383,118761685811348),(1384,77380587588826834210062484),(1385,9445818464106941358256),(1386,7674638247921580048417),(1387,60480052420678),(1388,495452589698629654),(1389,508946894765039624),(1390,1044962122512277637),(1391,572024230469492830),(1392,1121523316177813670),(1393,631419243840446821342454792354),(1394,74357239914028594649227462),(1395,123709488136340),(1396,508950742452011053),(1397,1108004270018969750),(1398,262470492037476336092465086468),(1399,508960090515800137),(1400,9445881518899301171379),(1401,1062975421308764229),(1402,60480052568102),(1403,628947897750361596845895303334),(1404,314470321470415540720478142508),(1405,463922444504735782),(1406,8781695141208258961583),(1407,67627347927110),(1408,9445872500154570506400),(1409,69827377872990),(1410,77380144799411771631329440),(1411,9445746394417134698656),(1412,77380144799408473029337248),(1413,563017031214735420),(1414,391835709247488007),(1415,105011884302430),(1416,118760410349661),(1417,508946894630821896),(1418,508946894631018513),(1419,609133602644441497256705409062),(1420,1153060608667295932),(1421,1108009218291196054),(1422,9445872513900143747260),(1423,1148557009711120574),(1424,972892981387763865),(1425,572025879736934494),(1426,9445881518900173889726),(1427,77380661366797577248817318),(1428,108307264643080),(1429,118757188591685),(1430,69827377856604),(1431,8892371100950437871782),(1432,8449626707038779580580),(1433,360328106927792145),(1434,9372026932528314458153),(1435,495452589698654246),(1436,572019282331623472),(1437,9408965512751395758175),(1438,508966136420106257),(1439,56631627399206),(1440,463926292795432998),(1441,76472675504764283819761758),(1442,8855121781692070961176),(1443,1148550411634221218),(1444,1080943080238358569),(1445,1139534415280095380),(1446,139100905914530),(1447,9076870068535266418886),(1448,69827377872958),(1449,77380661402831873436385442),(1450,1130533264211607716),(1451,633901773564567414845756317716),(1452,360328107061878801),(1453,1035926876180766772),(1454,119989355976491107170304004),(1455,8855473082259450224692),(1456,77380144799411771899838671),(1457,9408924968811891458255),(1458,508929300297359377),(1459,120960373129285),(1460,4612194980714644938793),(1461,131400163344446),(1462,69825296998447),(1463,563009333827960868),(1464,508960089106317320),(1465,71635348845291430560776328),(1466,102266460979345),(1467,123314603042287727034376258),(1468,572007736318550042),(1469,32038784983802034472189980),(1470,508967237811044429),(1471,140204713017532),(1472,144131132672245765),(1473,1751951388109856789),(1474,633902378470275647168071270424),(1475,68725651243067),(1476,968371786755506323),(1477,102266796646416),(1478,125355130912784),(1479,3173137230899041058820),(1480,108312969494662),(1481,307042076661112988414421516332),(1482,15301640244),(1483,16644481144),(1484,4501496501875354673202),(1485,572010485097168925),(1486,9445881522747390746814),(1487,9445872501801958228035),(1488,4501460462632102674469),(1489,1564798),(1490,5192923328738667778912251490336913),(1491,9445872500154570047512),(1492,7674777876553801015436),(1493,53331146055705),(1494,1482780),(1495,972895727079120967),(1496,17114833111),(1497,13221855373),(1498,68725651234845),(1499,1134975282328117273),(1500,7181475876),(1501,968378385771675814),(1502,981897982156251268),(1503,140754603065566),(1504,360328106927792153),(1505,76473745654667421699965096),(1506,77380661434360918045065336),(1507,14942159953224739758086),(1508,572019281996062790),(1509,4169419068205819101221),(1510,81915763957768),(1511,1144034165945630846),(1512,120960776290325),(1513,1148557009710989502),(1514,130299712094288),(1515,1153061704957296800),(1516,8523702366),(1517,7584178256),(1518,633901772789619494721535385668),(1519,307042983687519092713074475052),(1520,1153024870512328767),(1521,141295700902000),(1522,9445872497403442266260),(1523,311992929939435873002104389698),(1524,109406776270856),(1525,9445881516150925017278),(1526,33853833920188962826453008),(1527,56631627014151),(1528,2271892347914856037619194541916176),(1529,2271892346101135253292025345753104),(1530,2804229396311583113222),(1531,8781474434586324025489),(1532,77380661434356519864295536),(1533,4899495977),(1534,11252991316006586122306),(1535,120960709066900),(1536,120960708673605),(1537,1153060609606778989),(1538,572024229194244175),(1539,572024229395554336),(1540,563017030409003053),(1541,19949194611138482535448580),(1542,26391030702085),(1543,436889300592893960),(1544,1026940575633997924),(1545,901258132033129809413424119852),(1546,454889953395154949),(1547,91812442480648),(1548,90712930852872),(1549,9408965512754819219646),(1550,100067437314064),(1551,21103766315529329450476206924352372740),(1552,1144011620587798544),(1553,69826370846779),(1554,9298167939327409668244),(1555,9445881522748665594029),(1556,62127776047141),(1557,2271899778577775274351287710793772),(1558,15053047628335000698926),(1559,68725651497020),(1560,8892375605650314944687),(1561,981902380337037398),(1562,887253111956381721),(1563,1108007568553853078),(1564,1108007568553459783),(1565,62128782958640),(1566,9408947495606255190178),(1567,138003475005636),(1568,454903699236519941),(1569,56631627382820),(1570,32988905766931),(1571,563017029805285453),(1572,1153025970829394065),(1573,1153054008510218385),(1574,2854839792378200253885986404715740211551862904),(1575,1026939476390346884),(1576,138553499295951),(1577,9445872508951535780027),(1578,9445872513900143411373),(1579,108306794856456),(1580,981897982156251301),(1581,563003286043729945),(1582,8412706209390170570900),(1583,8412697201091672653972),(1584,633902378211985201893505482950),(1585,122408425186410819356295234),(1586,119688342092277903713206338),(1587,436900846203641888),(1588,136903963369620),(1589,1148557009912430780),(1590,122602056712224),(1591,1004364845820747808),(1592,77078245480477032680317118),(1593,132503634845858),(1594,9076798001593969074199),(1595,495452589698654259),(1596,74357461274957479163379847),(1597,99515802632220),(1598,1080983771162443888),(1599,68726725247067),(1600,9076770979996205965510),(1601,609136625549358428175966994566),(1602,972892981387763859),(1603,633902378470248625024578281678),(1604,4685981960860659916841),(1605,69823657410009289765077124),(1606,9371914346387263750270),(1607,1153061709319905485),(1608,7674638264415596716172),(1609,14905446626656480772125),(1610,436889300592959505),(1611,436892599463739424),(1612,328780366661992455),(1613,130307430326404),(1614,140204712927415),(1615,463914747386470468),(1616,2990405),(1617,56631426162767),(1618,7248584771),(1619,14462814868921438027822),(1620,7674638256168252850309),(1621,1148538315999994054),(1622,68725651431484),(1623,1148554809681158351),(1624,131407076188294),(1625,14315177864286972772396),(1626,77380587539282837779161236),(1627,9335178533710866424028),(1628,1139534415279980692),(1629,9445872513900143747292),(1630,508966138030718993),(1631,122602056810576),(1632,508960090381033489),(1633,74357424381469331744276614),(1634,9187514495383337353363),(1635,9335178527112722612397),(1636,172882219891445379294602827415091591757868),(1637,8892375604550803300525),(1638,572025879736918108),(1639,1085497268072390820),(1640,1121526065091354820),(1641,125908712800453),(1642,815243901531111464),(1643,9445818464107209556049),(1644,97314363261036),(1645,572024230469419087),(1646,17614177713508382658974751463701684228),(1647,463918595744276488),(1648,1148557009912316094),(1649,140204511797470),(1650,508946894630887441),(1651,508946894765105169),(1652,972895730301067399),(1653,136904097587350),(1654,120960776290437),(1655,436899746758762521),(1656,436878302859436054),(1657,9335065933273747882137),(1658,9445881516150320775343),(1659,77380661294717437517594704),(1660,62128917127235),(1661,8302034753246813487257),(1662,1148550411231920273),(1663,76473450434700800018350225),(1664,69827377520690),(1665,9445881521099398504670),(1666,69825498636355),(1667,5839020054),(1668,9445881514501254799550),(1669,9445881516150522241214),(1670,391853304252145685),(1671,8523368657784919343254),(1672,55529833930793),(1673,1067452079008948356),(1674,8892344075504718577824),(1675,1153061708313141438),(1676,1153061708312993982),(1677,1153061708514320574),(1678,1148557008569884834),(1679,77379554490087314904318097),(1680,9076770979996205965462),(1681,1139547610023608468),(1682,118761350340756),(1683,131398552535110),(1684,1139547611097522392),(1685,9445881507353825247377),(1686,1108007568621101254),(1687,9076798002144061571207),(1688,8191327264457945694343),(1689,136904097587335),(1690,72846340682231216505757705),(1691,9335137996365948010660),(1692,9076770979996205637767),(1693,119859250946183),(1694,71637304344289428509073540),(1695,6308945987),(1696,9445746396616225063119),(1697,5192923331458787924176897320837268),(1698,114903864623172),(1699,81917643235378),(1700,114905475432540),(1701,1012666085185398941849200246788),(1702,1130525566757953671),(1703,9445818463007429755049),(1704,77380661308244735987212496),(1705,9445746394416664928416),(1706,138554573168781),(1707,1040457421158686884),(1708,1139548159779504309),(1709,1153061706366836926),(1710,4990022473165680938140083596443780),(1711,1153060608667254995),(1712,1153060607324987597),(1713,9445746397715736690841),(1714,5192923331761425220963724154306713),(1715,7382818883),(1716,9076798003793396162695),(1717,69826572509251),(1718,77380144848956864486310063),(1719,609136020754362200886062203014),(1720,9076622340864584368191),(1721,9076798003793396162710),(1722,70126147096801536703266948),(1723,9408947463717465145494),(1724,9445746397716004733009),(1725,9335137994716412084412),(1726,7932955736241568268438),(1727,1148557009375502556),(1728,13503584177088541343783),(1729,118210654576788),(1730,1139534415280095428),(1731,140204713017569),(1732,8302025743848535490655),(1733,76473081477278234053689396),(1734,77380661420849021799112919),(1735,32040297616812779986280454),(1736,98967322140813),(1737,1148518522240155798),(1738,1144046262788145329),(1739,9408911461862038323398),(1740,441403896880578610),(1741,572025878461669447),(1742,9408924972660920205478),(1743,63475837320039799584268320),(1744,596758434119240263244606505128),(1745,76473745681695617137934504),(1746,5192923327529889708908191457640616),(1747,980486596373007170792585642030),(1748,10847149439983603220486),(1749,1040457421293019305),(1750,4612235519709502054470),(1751,29319919473868721944207383),(1752,981897982155882520),(1753,17614238560735380151456110419145769004),(1754,563017029805056045),(1755,8449626711987856973988),(1756,563000534513369133),(1757,131957436235919),(1758,423386199231766535),(1759,121504558719036),(1760,563012082607030308),(1761,130298906689572),(1762,436871705521192977),(1763,9076653868810755031091),(1764,454892702778163205),(1765,84326745359715936150102082),(1766,490936345016475718),(1767,262470492332655769768214151186),(1768,1153061705090981983),(1769,4686036006804967399511),(1770,572025879535558743),(1771,16912310364),(1772,140202833797270),(1773,9076798001593970114713),(1774,130618134431408136),(1775,74357498236005668575559814),(1776,131399223705680),(1777,4685909891720273322016),(1778,140204713033911),(1779,633902075796053850299794063534),(1780,9335137996365679403184),(1781,139103322169492),(1782,168797668190788820784223236571619326476292),(1783,463893304023654407),(1784,77078356093389130800758808),(1785,1153060606586691772),(1786,114903864623112),(1787,47833453633555),(1788,463918595274121235),(1789,128106796458149),(1790,495452590436966473),(1791,495452590638293065),(1792,8117233970811685617672),(1793,66496380738436621734060102),(1794,9408979012556504359090),(1795,1324083581899038729),(1796,423386199231766547),(1797,9371914347487110922366),(1798,463918595878494230),(1799,508962288800735305),(1800,13503584176538181550119),(1801,88255274414892394825711620),(1802,563003284634443793),(1803,563009333559263261),(1804,4827785482278566801817606686490711),(1805,131947905556497),(1806,72846303851795110653861975),(1807,53332421533776),(1808,62127776063527),(1809,2150190453584401461496005454520324),(1810,140204511772897),(1811,2515298598550835422096582739853378),(1812,2292162378722577750530310229311524),(1813,69826371084375),(1814,1153061709118447799),(1815,2576128491667288936085707345477676),(1816,1013429776952729733),(1817,10847144905045612494854),(1818,77380587633869427217891501),(1819,124809335308436),(1820,53332622811168),(1821,20771337619641134942900394858547036164),(1822,463924642588180487),(1823,76775645023141753464930473),(1824,2028404386586195586886435954900998),(1825,32038674249289998237229062),(1826,508967237542551600),(1827,136905774579814),(1828,1008926177124515936),(1829,262470492037476332790507159556),(1830,1148557005348339736),(1831,999917878961954963),(1832,454892702778335252),(1833,9445746396616157954201),(1834,262472305979671133941301526556),(1835,549710667369995814319500083332),(1836,1153051809486839968),(1837,9371756706103030153236),(1838,572024230469533775),(1839,572004986935435337),(1840,8560329705974398263431),(1841,119687567288493311217205314),(1842,990907379897245829),(1843,572025879736934462),(1844,454892702644117512),(1845,3726571094802407170073),(1846,4990062091780815668180820811907206),(1847,563003286044237904),(1848,1071983720276615337),(1849,572025878663061566),(1850,572024229798355023),(1851,391858250309730311),(1852,2854839792378200236552105402412161196328558620),(1853,1148550411634647206),(1854,999917878962077849),(1855,76473265944723366846775390),(1856,68726724984891),(1857,328789163828871193),(1858,311994441502579288907440308268),(1859,2150173129678439523142843855552528),(1860,1121522765952377038),(1861,477416199010238508),(1862,15089896041998809366534),(1863,68723436593188),(1864,90713736257586),(1865,810742502202318997),(1866,1080924390957080656),(1867,436899746758729745),(1868,508967237542346769),(1869,463918595744276548),(1870,17614096554156082120614521895129235460),(1871,1013430876867526816),(1872,9445746396616225063057),(1873,88512363937800),(1874,810717210481524788),(1875,279808000370424893023302664236),(1876,486445391383273513),(1877,4612194981816908029993),(1878,69827377856572),(1879,144296506903556983148246651605430898327556),(1880,1328598175166021636),(1881,255045269358210324930184134660),(1882,30226798351064124178899015),(1883,436865108451426312),(1884,4685981958111746515017),(1885,19949416080169151068422148),(1886,42041399453609834305227330568326480022),(1887,495452590168531017),(1888,2150158270771006118244577354039340),(1889,4685981954812607651913),(1890,76170591758970140002713796),(1891,454917443333464069),(1892,144296507065823687013159030495050421387270),(1893,17614360255194815450199064448174727207),(1894,279807395833728110513388732462),(1895,4169401060404647665689),(1896,126457663250575),(1897,21103644603738431038246131261432184836),(1898,441397847553171506),(1899,69825095983174),(1900,572013783632502857),(1901,277331515939669825596911108140),(1902,25994340330651076257693700),(1903,463926292795170823),(1904,436891499951816712),(1905,684616420914790424),(1906,14462706743492684611590),(1907,1824010627858006032),(1908,4058770141607484596265),(1909,62129655373895),(1910,123315119627687931564097602),(1911,88859811332358983263518726),(1912,490917101146767368),(1913,901257829432690471489281269780),(1914,18777495625972224684323762183325532164),(1915,10200973336),(1916,69825297096763),(1917,1148550411634647238),(1918,1139536058506838112),(1919,262474119626695511910847709250),(1920,9408843893572164059160),(1921,1153061709319880887),(1922,14610330271413866733609),(1923,153825243944818340661019213899207897399302),(1924,9408830365177606012952),(1925,1148541614803255456),(1926,17047134334),(1927,17046683700),(1928,71335072983970160288530573),(1929,307042076661112988413951754284),(1930,140204712902839),(1931,141304223744096),(1932,238715522013962260),(1933,15089733919010300411908),(1934,9445881521099398504638),(1935,1153061709118423223),(1936,391853304319385607),(1937,15033172020),(1938,490918750682685448),(1939,1139532763596046388),(1940,77380587593330983257538729),(1941,77380587593326033307549858),(1942,1085497268072390852),(1943,54407786769205916978675764),(1944,626467786025566774630070681732),(1945,108099036849946628),(1946,1482776),(1947,906210194089666827543739220009),(1948,10805313560),(1949,9408852910117267865652),(1950,69827377356839),(1951,999898081779482676),(1952,119860593524918),(1953,633901773195425334797720059920),(1954,1384476),(1955,1135026966690889852),(1956,1035947774888738918),(1957,10804756496),(1958,10805313564),(1959,981897982156111924),(1960,8892375604550803234985),(1961,1085493419445690537),(1962,981897982156013608),(1963,1153061708514443439),(1964,10847149439983603220503),(1965,563000534983155748),(1966,125358352932996),(1967,563012082606833700),(1968,1148557008301260840),(1969,1148541611312906280),(1970,1148539962045464616),(1971,14462711280079942778886),(1972,119860593524764),(1973,4169401049959085973511),(1974,508963388110798895),(1975,6641507992001781465140),(1976,12215132256),(1977,15033868384),(1978,1842045369547112454),(1979,572024230469156911),(1980,391858252457476103),(1981,490925348289396781),(1982,76473450434700800018735264),(1983,572019282331172911),(1984,10884056434532395089986),(1985,1842006885767995438),(1986,77380144632758791256162464),(1987,8486312982319238668340),(1988,274855635860932423614562992156),(1989,1044962114592628775),(1990,20097297922269850417383403600602045900750103691268),(1991,596757225156310956348273868950),(1992,9150598490336890331256),(1993,1117016417612955768),(1994,9335137992517053178016),(1995,77380144848943670346776751),(1996,9335178533710396661980),(1997,9335137994716478775460),(1998,1004359347591594057),(1999,2150175607069896720337864199553028),(2000,9076843046387410321519),(2001,572024230469533743),(2002,391853301433532423),(2003,9482766000939929952343),(2004,2150158273491163044391430960373764),(2005,97314363244624),(2006,5172633493308612027649046307143830),(2008,1112516666678870180),(2009,4685981958110806876182),(2010,77380144799410672119685280),(2011,633901773822875877823340552312),(2013,238708374114541573),(2014,633901773822614611312606175319),(2015,436889300727111688),(2016,495452589698260999),(2017,140202699489462),(2018,1139536611148849264),(2019,1121528814003601508),(2020,633902378470293669817414828194),(2021,9445881522749001294014),(2023,2292174759330531198236552450867206),(2024,2150098844208105591414070947512326),(2025,5192928284428276727175450773946513),(2026,8228243265655498244148),(2027,16711581748),(2028,2039860),(2029,77380661434357071432089762),(2030,851279296895164548),(2031,77380587363618262116221088),(2032,631419546256495266526410383522),(2033,11342733336),(2035,1153025970829393953),(2036,119860593524808),(2037,1384611),(2038,3549684143876860696452596303560710),(2039,77380587593330981109899426),(2040,77380587593332631719747760),(2041,8892407130847169839230),(2042,328780366661976081),(2043,8892267488468502978696),(2044,5192893616968946859784893688610984),(2045,71335183677961894102442152),(2046,752156666665181192),(2047,1153061709319430239),(2048,140202699489352),(2049,5192923327529889708908190853595304),(2050,319768769226514436),(2051,184665178586136583),(2052,30830043577577798159613956),(2053,77380587633869427754893521),(2054,26296830121021715370909700),(2055,270245118056177705),(2056,328789163828887559),(2057,633901773527669425849033752729),(2058,1130507972356915350),(2059,314470926228392185669124931588),(2060,508967235126427693),(2061,238718270792957957),(2062,1080917242319282204),(2063,4685909895568966672416),(2064,9408843900169234055220),(2065,9445872500154771898528),(2067,124809201172684),(2068,1153060608063275196),(2071,29139474219027),(2072,391830761445163027),(2073,391830761445163015),(2074,21103725760611526509206193100902744108),(2075,1067408640581115924),(2076,9150125515057358118932),(2077,626464157735029014700755763281),(2078,1139547611433074913),(2079,77380587534781988809244705),(2080,1324114368627269641),(2081,1153060608667255003),(2082,626470506182461410585037144232),(2083,68010268698602297288294545),(2084,1139532215585407016),(2085,819677674317488148),(2087,2039836),(2088,1080925489729904665),(2089,9445881522749001294007),(2090,76471199377912325420539956),(2091,16711942240),(2092,684626314707345432),(2093,2292174759331785761493245459988488),(2095,16711483432),(2096,100062067957785),(2097,819708460173262856),(2098,1148557008704340130),(2099,33551454954395203388096516),(2100,21103786597939839796506819550280466436),(2101,8560320698775479451781),(2102,9445818437715709255840),(2103,633901772789628505770020831377),(2107,215426351327753424556980846596)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2742652,get4 s2742652 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2742652 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13bc7a68d791d5d 0x3b92195c4e109da 0x307c07c8ee58e32 0x2a340ee822f0656) (w 0x213c42a8079032e 0x216442584d9208a 0x189c2bb884510a6 0xabc7a280d901c2)) (q (w 0x3e32157c19b01be 0xfec761811b097a 0x13a45ec80d5142a 0x2174425832b909e) (w 0x3d1407080df108a 0x3ebe0cd80df055e 0x39e628c84691cf1 0x14940af81671e85))) (q (q (w 0x21244228e79097a 0x3ebc3138f4509d2 0x66c06f80d5055e 0x1c2c566819a855f) (w 0xcac4224e79855e 0x212442e884b056e 0xe72195c0e101be 0x1c24195484b8242)) (q (w 0x3d0e3ca83608657 0xabc0cd832b1cf1 0xcae1e28398855f 0x275c03c806520cd) (w 0x401a73cc12708ea 0x3e464c4f4581f2 0xfcc2228bf29933 0x11d452c847113ae)))) (q (q (q (w 0x28544594faf89d2 0x11942268f4e9f73 0x1ff41ac8431086e 0x49c20781611782) (w 0x13840bb84890a86 0x3f3603c84d90e16 0x3e34244c1770911 0x136445983fb1f9a)) (q (w 0x223c46088af117a 0x39e407c90689f1b 0x22dc82a8163142a 0x37415b888f1f1a) (w 0x66c06a857701ae 0x211c15788c1115a 0x8e44c24f8d855e 0x307e60f89d708e2))) (q (q (w 0x22cc06e8fcd0912 0x189c45780d5108e 0x12262bb82b7111e 0x3e440084111165) (w 0x38e42938b9b1cf2 0x35c06e81630a4a 0x223c45788bd0d4e 0x211c2bb9055056e)) (q (w 0x22b47c68489116e 0x2b42157c19b055e 0x12263818497157e 0x66c15780df209d) (w 0x125c69484889cf3 0x39e47ec82ae8913 0x210c11f8852855f 0xabc4314e7990c6))))) (q (q (q (q (w 0x41927c6c19b01be 0x21227e6c0df1086 0x3da430c85151516 0x37c7e684d509ba) (w 0x3e360cd8f8d0d36 0x3e3443482af1b15 0x3d3c28a89f29b17 0x15dc6c584d509ba)) (q (w 0x27ce7c682af118e 0x362e26a84dd1e9d 0x11c1b98e0108dd 0xeb43d6872316ba) (w 0x141427d8db10786 0x380641a882709c2 0x2be01e8037015d 0x7741e682151725))) (q (q (w 0x288c58a8b3d1d5e 0x20d441387f5168a 0x11142384fcd9072 0x1b0a803c4ed1fcb) (w 0x2fdc34e85f717aa 0xcec5a68db1038a 0x3f348378431086e 0x1a9c7008543081e)) (q (w 0x5dc41c83fb09b2 0xadc410831b0e16 0x40342384bf7903e 0x2fdc276844508de) (w 0x35440d80e301b6 0x20fc411819b104a 0x27cc41589f3105e 0x307c802846e97ef)))) (q (q (q (w 0x3f3641384ed088a 0x397c70186531809 0x3aba802c4ef06da 0x33fc2a18a23081e) (w 0x136441a88271c02 0x20c47e690050e0e 0x208482280e301b6 0x3542bb82b71036)) (q (w 0x27cc26c88230336 0x7a267fc1770c4e 0x326c02182cd14be 0x3e6423281370616) (w 0x113425d86c70d86 0x150c21a8db10d3a 0x13640bb8f950e0e 0x31cc308864a83d3))) (q (q (w 0x32dc58c869f169a 0x13ec2968db10bca 0x2e9c7ca8cff03d2 0x66c06a846902ee) (w 0x1c1c4f984d9103e 0x20bc41f8bf71056 0x209c07241e993e6 0x18dc2e985c481cb)) (q (w 0x1eb4782841b0c72 0x2ec01280e48b8b 0x110c1ac847116e2 0x380c230846706e6) (w 0x127476184bd0282 0x3542348421142a 0x20e441584e90a32 0x27cc0cd883f03d2)))))) (q (q (q (q (q (w 0x3c845958a128ba7 0x36c60f8739009e 0x3542bb881b01c6 0x1e02595c4e9104e) (w 0x1e0671c85271736 0x1464234849d1655 0x66c70e88211056 0x2cae31389f31046)) (q (w 0x20fc0f485d3104a 0x50476141e993e6 0x206c21084e90a4e 0x354244882f1072) (w 0x7a44f9819b107e 0x7622e9c9f31056 0x307c0d9873900d2 0x13a4413857714f2))) (q (q (w 0x65c40d80e301b6 0xaf441088671062 0x354244882f1046 0x168c313883f0336) (w 0x27cc6948687136a 0x27cc41281e90ba6 0x207c3798b8483d3 0x7a44f985d38cf6)) (q (w 0x2b2433c2b90e73 0x2ecc2208095812a 0x38d46c28b4d0676 0x6c34e844d0d8e) (w 0x1c2c2a3886b1ac2 0x4b409587ef0032 0x3b4074849909b2 0x334a4dac8670e72)))) (q (q (q (w 0x13643858ad110d6 0x12645a5844d1972 0x26d639c89b502e2 0x234253ccb790b89) (w 0x36124dac867136a 0x7c1e0835506a2 0x225421a801b002a 0x126426c854710d6)) (q (w 0x2e9e0b88b858e0e 0x282a5fbc739136a 0x171c47e4acb9596 0x32e665d86c3126a) (w 0x23b467fc0d516cd 0x39dc7254e019082 0xb41ad8fcd1cbe 0x23b4151865b050a))) (q (q (w 0x387641381971416 0x65c47689090545 0x30b63b58c2c9213 0x1b2c34f85e71f09) (w 0x38c3904e5f8d8e 0x177c6674f8581b6 0x2fdc43388d09f33 0x3f361b48d8490cf)) (q (w 0x151c6b28d610cd2 0x1c0c076812b0b3e 0x19dc244903d09b2 0x324a095c49b1a52) (w 0x171c5794f859f0a 0x401633f905295e7 0x19ec1da8a011789 0xa145fa4a019112))))) (q (q (q (q (w 0x113422f4bc58546 0x374457d500d89aa 0x171c2f58948a04b 0x2fe445284dd133e) (w 0x37c14988db056e 0x3f6a815c83910ba 0x279c3734fdb876a 0x3d54824850d136e)) (q (w 0x279e1918d1b191e 0x26dc58e84d51821 0x2122816cc8f0d36 0x19fc7e1504581be) (w 0xc8c5a681df1eae 0x166c20283889f87 0x413600c8189031a 0x183434d8d031fb6))) (q (q (w 0x37c5504fdb8cf6 0x247482ec16320ab 0x229c833c85f1076 0x2372834c2b9056e) (w 0x28144a65071856e 0x11a441d8c4d01be 0x41c445382930a32 0x177c2ce8da0940b)) (q (w 0x368615c88dc989b 0x2816176885f140a 0xffc1fe809f1cd9 0x1b14325865f0cce) (w 0xd1418a831f0bce 0x39b630782b902de 0x2382838c65708dd 0x3e47e85073856e)))) (q (q (q (w 0x37c091907581be 0x2e8c6258818a0f3 0x238283dc0df1b8a 0x41fe41f907d8572) (w 0x171c0cb81f11e91 0x26dc5bf902d09aa 0xc8c68d8c8f1f86 0xbb4700502d93ce)) (q (w 0x11346bf89b710fe 0x40b443283c109aa 0x35fe1918d1b191e 0x26dc15b84d51e81) (w 0xc8c68d8c8f1f86 0x1134702886c9f87 0x3f0c0c5818d0782 0xc8c6478d1b1afe))) (q (q (w 0x8b40b190789aff 0x22341768b4d10c6 0x23a2702c90b12d6 0x106445f4cff99fe) (w 0x3f0e1618868917f 0x3d3c104850d1ead 0xc24185830310d2 0x1fba840c3231a36)) (q (w 0x3d3c00f80150566 0x42044db84d50036 0x323e1918c8f1a36 0x271426e8bf911b5) (w 0x15ca5fccc8f1182 0x1274230445d88ba 0x205403a891ca103 0xc2c4c181dea107))))))) (q (q (q (q (q (q (w 0x4216226867283bf 0x421e0c5818d0782 0x77c4c185e718d5 0x2440584c6b8cea) (w 0x422e213880aa113 0xca6194832f0521 0xd54846c0f308c9 0xf0400f80150036)) (q (w 0x117a847c5eb19a6 0x1b0c67690919936 0x27604e8152a127 0xaec0b180df2095) (w 0x54e510905f209e 0x54a84ac22f17d9 0x368c34641538596 0x425e82e88629b47))) (q (q (w 0x197c33186892125 0x3ca434e8cd28cc7 0x3aa449b46899976 0x3ca645b889b126a) (w 0x3f4284cc01f01e5 0x32e284dc0df161a 0x23a265cce010cd2 0x171c232909d86b2)) (q (w 0x1b1c365909f8cd2 0x210406a8cb905da 0x428615c882e9973 0x428e15180df11a2) (w 0x6747d2cfa511e1 0xbb45a682a3045a 0x37c4f681771cbe 0x211445088651126)))) (q (q (q (w 0x19646e18cb6a14b 0x13647008a0b0cd2 0x427c3634dc3832e 0x3546e182ed1632) (w 0x426a6e1c4d91082 0x2d3442a909b845a 0x23bc43f894705da 0x57c321812891df)) (q (w 0x1a7c1928c73068a 0x23bc58c86c70bce 0x20c4489887f00f2 0x190e5d384d91b86) (w 0x10d462e80152131 0xcf42a3886b112a 0x292a84ccba709b2 0x22ec5ad8dff14ae))) (q (q (w 0x22cc45c888f0b5e 0x185c66b839694af 0x1aec2b98e4906b2 0x24441b890a3031e) (w 0x214c65d86670d3a 0xcec17688b70bbe 0x313449b887b169a 0x20241b88ab899af)) (q (w 0x192c20784331222 0x135426e8e490c2e 0xcec5a6893719ae 0x226c43d85df189a) (w 0x427e15c88d099af 0x1e4094831b1fcd 0x427c166882f01be 0x21ec66b89111fde))))) (q (q (q (q (w 0x335e45b88531136 0x3f9e23280d516ad 0x10bc7be840b0c95 0x15cc7498464a14f) (w 0x2d346398f969d27 0x13e46814f978606 0x103c66f8936a153 0x185c323864b0b3a)) (q (w 0x11740d5887b0412 0x3924161882f00f2 0x199c335869d09ba 0x2c747f78c5313be) (w 0x177c43d83091222 0xf040bb8e5e99bf 0xc245b38bdca157 0x397a5b3c3f90cd2))) (q (q (w 0xacc184886d1ee2 0x26ec72f4bdd89b2 0x12647db50ad9112 0x3cae5a68f2a9f6f) (w 0x392268dc3231a35 0x2d32857c4d509ba 0x34226b6c2791ada 0x37fc41550b18642)) (q (w 0x5844cb50b39066 0x6744f68fa4a16b 0xbb44668fa58546 0x212406f8f711cbe) (w 0x2e9c464882511ae 0x234c26c8f2b045a 0x317285bc2b7115a 0x267644a899d0bca)))) (q (q (q (w 0x317626c8ced1f99 0x267c4e285c71e51 0x3f364a1887b20ca 0x3f3485cc2b711a1) (w 0x13842fb8ebe9f9b 0x234478a8f032177 0x244443d9065126e 0x346285ec943215e)) (q (w 0x401446850bf8bee 0x42f64a190bd2183 0x261a6e8cdd115b1 0x20c2861c49902f6) (w 0x431e41090c59d52 0x431c7b18ea911dd 0x174c4194ea98d4e 0x39e673c88568ba7))) (q (q (w 0xa8c7b181971df9 0x3aa42e98e7901be 0x361c2e386cd0d4e 0x3a9426c89c305da) (w 0x430c4e286cd0d4e 0x174e26c869b2016 0x39e645288fd1295 0x5400f83551b09)) (q (w 0x13e44868cd30782 0x17ac26c849919e6 0x3c54166490d9b0e 0x2714486908f09f2) (w 0x117a679cd8709b2 0x35841e0801b06a2 0x404c33480ed01d2 0x5ec6b28ad10a8e)))))) (q (q (q (q (q (w 0x21026b2c4d90932 0x2102752c94b1506 0x3aa641f84d9158a 0x230204ac07d0129) (w 0xbb45a6885d2136 0x136434e86c71ab2 0x221c4af88ff114a 0x199c3348e929ec7)) (q (w 0x2c64361830b0612 0x3d8c63e8cd30bd6 0x231a7b1c4d91072 0xbb45a688632136) (w 0x25ac26c86c71ab2 0x21aa809c88d1216 0x42c284dc49902f6 0x21b45a650b18c3e))) (q (q (w 0x13644e190052162 0x5640678138a18f 0xc5405180cf82b6 0xc0c5a681770a0a) (w 0x28e44383b90616 0x4940af80f51d79 0xc945418ebd8252 0x17b444388c111b6)) (q (w 0x246c03c866b1632 0x20e445284d90d8e 0x71c1c2859aa193 0xacc46d43858c3a) (w 0x136484d80a32192 0x37c83a81248147 0x2d3443188c7045a 0x242c4b582ed0612)))) (q (q (q (w 0x2b1475e461d911a 0x223446388e1064a 0x187458c85ed0cd6 0x1364809892100f2) (w 0x402a30ec8ab107e 0x1a6c26c90c3121a 0x3af615b88da921b 0xd7c6ff85b91f49)) (q (w 0x32942ae8d4b0f3a 0x196432d8285033e 0x37c14f82a31dfa 0x8b415b88d51092) (w 0x171c3669065169a 0xf0c4e182ed1b0e 0x1b2434d84d9132a 0x27147f582b7115a))) (q (q (w 0x3d44f546c989b2 0x1b9c2fb8dbb15b2 0x20ac190883306e2 0x32963538f091be2) (w 0x1b9c14f85f718ed 0x41944c180df11aa 0x3fac79388cd1092 0x3c544e289650d9a)) (q (w 0x1b2484784f9194a 0x270c4e282ed121a 0x2d32486c4d91b0e 0x13644e190b11fd6) (w 0x31de06480f29387 0x329626c909b1ac9 0x35961a28d950b25 0x3a4132809506a1))))) (q (q (q (q (w 0x11846768b4d1766 0x113480686c71c6a 0x358422088fb0d3a 0x12640bd909b0a8e) (w 0x210204ac88909b2 0x199c1524d8781be 0x177c65d89df1786 0x19a462e42a58b52)) (q (w 0x2c6436385e51787 0x151a6cac4d92132 0x1b1c8058df1867a 0x35846f88df29c6b) (w 0x38d43348c5d08be 0x36126cac4d91b2a 0x1b1c64d8df18cd2 0x326e15380f11632))) (q (q (w 0x14f271ac6250c95 0x2674221842f1f3a 0x3bf624b84d91a46 0x13644ce842f1a81) (w 0x326e26c8c9a933b 0x40fc03c8bcd1df9 0x1a347e38ba71062 0x244c24b84d90cc6)) (q (w 0x197c81e4bcd913a 0x13642d48cbb1a83 0x13646a18d229dfb 0x159c6f84d23892e) (w 0x159e26c8b190d8e 0x334c8478d5f1b09 0xf041aa4d4389b2 0x1b1c2b38d409abf)))) (q (q (q (w 0x2f7a2b3c49709b2 0x282c0f8835b1462 0x35062a58197146e 0xc126a9c42f1aa5) (w 0x21944f3430d861a 0x3f6c440902c9be3 0xea46d34f0988d2 0x37fc5a0897b046e)) (q (w 0xa0c0168bf50e36 0x282c151865b017a 0xf342e38b7f05da 0x65c76f8a370abe) (w 0x2fd63668d110a96 0x3c245fa887f2059 0x2fe42348fdb1be2 0x219c49b4da78c4e))) (q (q (w 0x11143018d409be3 0x3c264bd8dff0cb6 0x1d646d784190ef5 0x3d6422286031042) (w 0x262c4bd8dff0572 0x22444558aa906e2 0x11a444988971142 0x381483d4f278a96)) (q (w 0x238415c883f10c6 0x13d46e28bf29f3b 0x58c06f8b9b0a4e 0x233415c882b109e) (w 0x1a9c7ce84e91e12 0x2ee4688854b0c4e 0x28dc0cb81f1079a 0xae40f44d119e4e)))))))) (q (q (q (q (q (q (q (w 0x3e9644f88911e4f 0x3f1e4ae8f2711c1 0x215c15c905d1065 0x30747364fdb91aa) (w 0x13742918f410846 0xbb472f84bd09aa 0x46415c816f1c3a 0x2ee43138fdb03d2)) (q (w 0x3f1c2748fa5032e 0x3c9c4664c1d8526 0x34441498c1d122a 0x220415c8b2a983b) (w 0x344460e888d10da 0x3502595c2930d0e 0xd7427683ad1e36 0x28dc76f8f09079a))) (q (q (w 0x219c1f489371e52 0x244465c90af1286 0x2cac47589391136 0xa4c6d386270d4e) (w 0x2a7c625880a9657 0xc4415c883111de 0x234c274897b130a 0x30747938944983b)) (q (w 0x244c44e895111a6 0xa4c6d38b2b126a 0xbb41408a0a9657 0x19a40789090983b) (w 0xc241fc8b670d96 0x215c0b1883296cf 0x2a7c13e87fc9973 0xae40f4882314ae)))) (q (q (q (w 0x418479a4d11915a 0x2d9c25e85250566 0x11a468882c3093a 0x2cac78784e90d0e) (w 0xacc4594b679b4e 0x2cac5b38d11919a 0x14a25b3cb2b1e46 0x369e20c8d41898e)) (q (w 0x2e5278dc0dd0f79 0x22aa595cb2b16ce 0x1c8a4f3c86513ce 0x40cc1d68bf300d6) (w 0x2e6c06f81292062 0x1ae27485271c72 0x35fa2eec5dd1041 0x171c5654b679a06))) (q (q (w 0x65c363899f05da 0xa4c6474acb8d36 0x9f404c8030972b 0x58c4214f278ff2) (w 0x3c6c6e24f29903e 0x3e960b188469e37 0xdc46a24fc79046 0xd6466988971f2e)) (q (w 0xc246268e93113e 0x199c334869d0616 0x21942ef8cbb13be 0x208415c88909fb7) (w 0x1494806c1632017 0x279c2748fdb097a 0x35fa4f3cb2b108a 0x3e742ef89db189a))))) (q (q (q (q (w 0x3e7464788c69f3b 0x323c5ca8f0c991f 0x323e19d864a972b 0xffc293815f019d) (w 0x334c647840f0806 0x1a7c33485df1fce 0x1b442fb89df0d3a 0x32ec34786d50622)) (q (w 0x3512067cb9509d2 0xd6432588b316b6 0x31344348e9318e6 0x277c2ef83090616) (w 0x32ec34f86690cce 0x1a3c36885f7019e 0x33e5ca84e91976 0x7c15c81630fe5))) (q (q (w 0x27bc7a0801b002a 0x313626e84d51f2e 0x210c1e081651e4d 0x313400e80130032) (w 0x57c26e84d50616 0x210c0b287f8989b 0x3fbc00e80130032 0x1b442fb864b04fa)) (q (w 0x177c6268b1d0d1e 0x8940184c4d89d2 0x103c6264c8f8166 0x33c25e85250a46) (w 0x2cac4f38b9509d2 0x1a1c66f8cd6819f 0x33e067889b1656 0x149c2ab84c11465)))) (q (q (q (w 0x3d942708a150a4a 0x7c427a855d033e 0x4194422889f0a96 0x228445288ab111e) (w 0x1a9c449889d10ca 0x89c2f883c30b8e 0x2b2c78188d2833f 0x18c4210891293cf)) (q (w 0x23f44a889e70bee 0x279e2e382ed1cf2 0x2b2e4638f031159 0x2b2c2fb8ee90c65) (w 0x21a446390651176 0x67c4f388c11172 0x2dd4648419f8b8e 0x21140b287fb1597))) (q (q (w 0x57c4328303169a 0x59456587fc9657 0x21a41818b4d108e 0x57c59589e71597) (w 0x17c41f283d7033e 0x5cc059419f844e 0x1fec4f3cb75012e 0x22945298303169a)) (q (w 0x244a5cac4e910ca 0xbb473c88fd142a 0x41040eb4c4d89d2 0x279c3fe4c9183ba) (w 0x21a45298303169a 0x171c5ca8c4d1182 0x89c2f883e507ae 0x20c20cfc19f09d2)))))) (q (q (q (q (q (w 0x279e46988ef0572 0x2cac56582ed11fa 0xf5c1f2819f02be 0x67e2e382270be2) (w 0x25444558e01118d 0x16440e383889597 0x227c0e3c5b30b26 0x21944528adf169a)) (q (w 0x18a44a54b2b88d2 0x149c1768c4d1c02 0x3ee44604b9589d2 0xbb470089e6989b) (w 0x2d7c0e38b4c93cf 0x17dc59589e710d2 0x1a3c56584e90da2 0x1b0c32f86670cd2))) (q (q (w 0x1a1c234819f133e 0x67e067830905da 0x2dd404d81790061 0x149c3fd840f038f) (w 0x2cae43283af14a6 0xc41fe85b30b21 0x1fec66bcb750136 0x7a4595815f02ca)) (q (w 0xc2c5a6889f108a 0xebc43288a515be 0x71c3fe4b2b89d2 0x109c1858b4d03d2) (w 0x23044348b5f081e 0x17dc5958b950a4e 0x19a456584e90da2 0x1a3c34f869b05da)))) (q (q (q (w 0xebc4ca865f0cce 0x335c3fe41c78d0e 0xc2c5a6884702ca 0x57c4f3886916be) (w 0x1b442fb8b2b038e 0xbb43438acb09d2 0x1a3c33486670cbe 0xebc4ca869b0d3e)) (q (w 0x67e067819f0612 0x71e190861f1a31 0x26e5ba809b0061 0x57c0b2840f0ff6) (w 0x71c55485250a46 0x2114181830b169a 0x12f423488652092 0xed47a4432189ba))) (q (q (w 0xf047a78bcf17ea 0x187c37349959822 0x187e1858b4d1306 0x38a24f3d00510da) (w 0x2d3432c8283045a 0x231c4b981971416 0x279c4a8888d1216 0x139c27182ed132a)) (q (w 0x279a565c4e109d2 0x38c83b49e78a2a 0xa8c32d82851336 0x381443181971416) (w 0x26544f38951118e 0x195451c499585da 0x31f47a78a0b11fa 0xb483b49e79822))))) (q (q (q (q (w 0x196c142899b0236 0x23b40cb8a0b0546 0xc0c04d8b4c9473 0x1ff4434809b8616) (w 0x2cae20788c1084e 0x21fc4a5809b2115 0x26544f38b2b1472 0x1494291815f081e)) (q (w 0xc8418482ed1596 0x67c25e84d509ba 0x57c5eb419f819e 0x1fec0b98ba8932b) (w 0x2654294840f084e 0x41242f8821d0452 0x276c4db83e1097a 0x5e483749e7914a))) (q (q (w 0x294c0b288449597 0x22944328acb0ff6 0x2e5615988909657 0xc4444f8b2b03d2) (w 0x1b1c34786d515be 0x279c55488ab114a 0xcd405a4b2b88d2 0x12f476188969753)) (q (w 0x22944f388ab1656 0x2cae67f884093cf 0x25442e386691e1e 0x2f5e4db86cb0d8e) (w 0x17c45fac3231cb1 0x248266bc15f13b6 0x335c4b98cdf8842 0x407266bc5250a46)))) (q (q (q (w 0x1e64391855701b6 0x195c73183ad1cee 0x2ee42af8767078a 0x139c0cb88e511d2) (w 0x5bc1a24cff89c6 0x35161668d198646 0x276c78a85f1043a 0x39e62708e018d0e)) (q (w 0x7745d280631751 0x2064317809902e6 0x231c0cb842719fe 0x25444468973179e) (w 0x2e7e5cf840f1cf2 0x2e9210ec21d1a31 0x59440c8ba99746 0x57c700888d10c6))) (q (q (w 0x335c2708b9f0a52 0x2f5c26e84d5097a 0x3f4c3fb4b9f93ce 0x3b8c0b1816710c6) (w 0x14940af82c31e52 0x335e14984bd0d4e 0x199415580d52095 0x17c41118f1517a6)) (q (w 0x138419184dd13b6 0x19940af8bf48ccb 0x276c2f882c31dc6 0x1a9c66b829309ba) (w 0x19964f38bd7173e 0x330440c81731751 0x22344b982c31dc6 0x1a9c14984bd0cca))))))) (q (q (q (q (q (q (w 0x19964f38bd7173e 0x4fc2928cff0a51 0x7a25cfc8fd11ca 0x294c4a2880b1596) (w 0x1b3443f894b15be 0x202e363868f09d2 0x294c0f48acb0ff9 0x2cac460886916be)) (q (w 0x1b2c2e386cd1016 0x1b5418886d10cd2 0x202e363868f09d2 0x2cac4a48adf1289) (w 0x354097819b16be 0x17c46f9846508be 0xc44405815f1cb2 0x171c27486d50da2))) (q (q (w 0x1b1c34786690d96 0x20e452987f4825f 0x66c6e287fe8337 0x2e2c1a2419b89d2) (w 0x1a7c0cd80a702e6 0x562053c2b30d8e 0x17c411e83af0a2e 0x3ca472c83450412)) (q (w 0x3ac053813902be 0x1b54188908101aa 0x1a7c34e812f0586 0x1b2c36386690d1e) (w 0x1b344f3868708d2 0x33c0cf866509d2 0x66e72c85f0825f 0x65c0ee80a91715)))) (q (q (q (w 0x2e943fe40a9849a 0x8f64608869084e 0x21fc4a58ba52115 0x1b1434f823d0152) (w 0x57c1a282b90336 0xf1466488c08153 0x26142af855d032e 0x252c20e8cc8847b)) (q (w 0x171c2f8820b047a 0x261434786510d8a 0x2f6468286d513ee 0x58c41c423d89d2) (w 0x1ce465c85f910ba 0x1a3c36880a90a2f 0x8f4188819b0d8a 0x13a4292852302be))) (q (q (w 0x58c0b387f68153 0x58c6d8419ba0b2 0x8a4059809913de 0xc5436a868f0d8a) (w 0x66c5d28311066a 0x57c20782c31e52 0x137405485250a46 0x279c09784bd09aa)) (q (w 0x33c0cf866509d2 0x15740cc85568153 0xdf450986570abe 0x18b43d687990f46) (w 0x149c71c8a151736 0x225a097cc8909d2 0x13847b2419b942a 0x1a9c45288ab0336))))) (q (q (q (q (w 0x40ac15c88da833f 0x33c4b983091182 0x17dc78188cc8453 0x267c2e38a150c66) (w 0xcd615c88cc847b 0xdf646b90791049 0x3c7c802850d211d 0x1a6c176833506fa)) (q (w 0x285411e8251133e 0x5cc647423d9a7e 0x285411e88b286fb 0x3da48028848847b) (w 0x8f442c8ac7093e 0x105c71c85250d4e 0x267c2f58d3f0a4e 0x8f650a89210612))) (q (q (w 0x199631885f7177d 0x36ec1becb7506f9 0x21b43ff83030dce 0x103c2138ba30f4a) (w 0x138434d8f1f0cca 0x19964cf85c70bd6 0xc244638e0520fd 0xc2442346658cca)) (q (w 0x8a4332823c8d8b 0x67e06780a9033e 0x3c54436861f1e81 0x21a430f8f4e847b) (w 0x138411e46658612 0x2641be47a58a4a 0x22345e788190606 0x14a420784270f4a)))) (q (q (q (w 0x67c25e84d509ba 0x10f4647419f8452 0xc844cf85eb038e 0x5943fd8b75012e) (w 0x22ac1818b4d108a 0x57c05480cf10ca 0x13c23741c7833e 0x8cc32d899b11ea)) (q (w 0x18e414f8f190b72 0x34fc29081410c62 0x401415c8f008643 0x148c21088cd1e3e) (w 0x171c34d81630642 0x14347b4437d933e 0xdf44248f1f200a 0x33da1bec69b05da))) (q (q (w 0xdf4270851f1746 0x267c2f5899f0b8e 0xc46ad843c86fb 0x34745a68b75012e) (w 0xc0c18488690ffa 0x5944cf85eb12ca 0xc60af837d0d8a 0xdf6431816320fd)) (q (w 0xd5c36040318062 0x6c00a8cd3003e 0x187a360c4dd09aa 0x1b04210851510ea) (w 0x145400a81ae8c3f 0x8f427085230c3e 0xc2c26e84d5097a 0x199211ec2930152)))))) (q (q (q (q (q (w 0x135411e83092042 0xffc55b423d89ba 0x206404b809b063e 0x2d340b18165107e) (w 0x22344318bcf0606 0xc426a84dd047a 0x67c0af80a9019e 0xd12018c1c70452)) (q (w 0x1b9c0b985f719b2 0x149421384e10ff6 0x42fc319409b8a52 0x412404d8995049a) (w 0x276c4db85c7097a 0x219445288ab1a3a 0x18cc1268d448137 0x67e19186e70bee))) (q (q (w 0x71e63e900511b5 0x138429184212001 0x3c7c0cf4229897a 0x276c2f585c70452) (w 0x71c0cfc69b0d8e 0x17ac06786870526 0x1b1c26a80a913b6 0x71e5fc80310d36)) (q (w 0x9341a281730ffd 0xc8c37385f70c66 0x14a427084271e3e 0x12f44ed85c70a4a) (w 0xc40e3869b0d8e 0x1b9c28a89ee8453 0x18cc72685f702c6 0xc8c1a2824d0586)))) (q (q (q (w 0x276c2e38687033e 0xc40e3869b0d8e 0x67e114815f0152 0x25cc59a8cbd1031) (w 0x8a60b9906e838f 0x171c2f68315038e 0x14a20e3c88d0d96 0x25cc0e384bd19be)) (q (w 0x1084594409b8136 0x67c1be809a838f 0xc605480cf0062 0x211480684e90335) (w 0x41e441c409b914a 0x236c5a6822d0572 0xbb45ec888710ba 0xc4a0cfc4e91a0a))) (q (q (w 0x8f64fd8adf05ba 0x1e4419a81e91066 0x1b345cd9079075a 0x378c71c8d0517b2) (w 0x8b42748a150a4e 0x7a456f885686fb 0x2b1c15c84278d2e 0x1b34353837d1092)) (q (w 0x34141768bd90612 0x149c6f18e390a4a 0x21d45a6437d89d2 0x13a40cf8a1506fa) (w 0xc2404d84e9189a 0x58c15c8838833f 0x336a1bec85d11b6 0x3c6414f8b930caa))))) (q (q (q (q (w 0x131c0a083210982 0x2332190cd0509d2 0xae442483211d86 0x3cca30fc2ed0d4e) (w 0xa7c14e811b032a 0x275c32a86510012 0x145c0f48cb90da2 0xbb427486cd0c3e)) (q (w 0x300a30fc37d0612 0xae445646658d1e 0x58c3d2c8230d83 0x26c2a9861f0d8a) (w 0x2a4018819f0612 0x194c4bd409b819e 0x66c45240a995be 0x386c409419f89d2))) (q (q (w 0x1a3c36a83111596 0x149429384bd0d8e 0x2f44550461f910e 0x20e4343891b093a) (w 0x149425e86c70cd2 0x13a430f84e908d2 0x33c018809b033e 0x21d456588048c3f)) (q (w 0x203444082288d8b 0x420406a80a68453 0xc4436282290e72 0x19a43478adf0daa) (w 0x149452984bd0d8e 0x11a40cf861f142a 0xc427480cf0d0e 0x171c2b640a78136)))) (q (q (q (w 0x8a616188c0833f 0x2f8230fcc3f0d8d 0x18e436a86c5849a 0x1b2c36385c70d1e) (w 0x13a42108ec3097a 0x204e0af83351017 0x20aa4a4c2c31165 0x204c40589859756)) (q (w 0x26c01880cf06fa 0x1e32018c0a702be 0x3bc232409b83ee 0xdf601890bc814f) (w 0x2ce2405c1972145 0x400a332cadf0cca 0x15dc59c85c70b62 0xdc448848138d0e))) (q (q (w 0x265685181d10b0e 0x219c49b85f91026 0xc2445b880b126a 0xbb41be830b10a6) (w 0xc444d80cf127a 0x38c0dc872293af 0x64478c81d701b6 0x18dc1e483ad1726)) (q (w 0x276e2fc8b391c56 0x219c49b85f9132a 0x202c4eb90af07d2 0x1a9c1848853116e) (w 0x24f444d893911d6 0xdf417680cf0062 0x19a45958f229017 0x226c36586c70b8e))))))))) (q (q (q (q (q (q (q (q (w 0x265601889351016 0xa140168a251be1 0x23b415185cd0506 0x24e447588fd1416) (w 0x275e0cb8a2b0526 0x152c0db8e2b1c51 0x275c1778df10bf2 0xa4c1f488eb1456)) (q (w 0xa0c81a49d7832e 0x23f450585cb0c56 0xa52315c25704a2 0xae441780df0626) (w 0xbbc46887610f16 0x275c12882570c56 0xfa449c88eb032e 0x24d44ca90af1e46))) (q (q (w 0xdf4067893d1136 0x312440442958062 0x1b4c126825b0622 0x219c49b85f91026) (w 0x1b2c36385ed0d1e 0x33c018893d1136 0x219a315c37d1016 0xc6c62448138062)) (q (w 0x93412d880911a2 0xfa4409893713b6 0x1a9c149862b215e 0x24f444d893911d6) (w 0xdf440580cf0062 0xc414a8f230aa6 0x225a018c03110a6 0x19546e442958842)))) (q (q (q (w 0x2bd456f804900f6 0x294c09490310bf2 0x58c06f889f142a 0x223c4498821055e) (w 0x22ac44e829313a2 0x229423486f31552 0x1ee28c80310e12 0x1ec157cb95111d)) (q (w 0x2e0466e407b908a 0x10746a0437d955a 0xe9e7dd83a68c57 0x38720e3c063038d) (w 0x155a405c4e91e12 0x3bcc476855781c6 0xf246028bde9027 0xbd472888e50caa))) (q (q (w 0x1f263e484ce90cf 0x3c6c5f948fd8f76 0x378c1be83ad1f5e 0x58c5cd8e390a4e) (w 0x1c24018437d89d2 0x204a4ebc519132b 0x3bcc0a388271016 0x1eb43ef87990452)) (q (w 0x252c5f18de30f52 0x46441386a712be 0x155c151480b8982 0x23922abc19711da) (w 0x155c17681472076 0x2f643d687991292 0x12f408c88271242 0x285420b89130de6))))) (q (q (q (q (w 0x1ec28c80311016 0x149c29284c11c72 0x2de4433455793ae 0x51409f813b0a46) (w 0x252c5f182291472 0x1ec28c80310d4e 0x155c08c882713ae 0x5140a082a28453)) (q (w 0x282c5e288ec9017 0x12b46e54813832e 0x196c142899b01f6 0x4fc09d8e510caa) (w 0x28ac0ee80491026 0x2e7c20e84210c5e 0x65c5dc880b0a46 0xb0c36044ad904e))) (q (q (w 0x252607786c090cf 0x155c11484ad10cd 0x8a64eb807b0232 0x8a611482b911a5) (w 0xc427486f320f9 0x2122114c2290a32 0x218a114c2290572 0x20e22abc4e90de6)) (q (w 0x2dda1becbe306fa 0x4a401484c10f7a 0x28dc29285270246 0x20fc4ae816301be) (w 0x276e0cb8bb91a7e 0x173440982d11d95 0x2f2476f8a7713f6 0x38e450a8b9b1912)))) (q (q (q (w 0x65c5dc84ad1066 0x279e03687bc895b 0x2e6c091812916ee 0x12b40b180df0a4e) (w 0x7a45dc837d13b6 0x34fc3538293032e 0xdf64af837c895b 0x1a64128825713c9)) (q (w 0x40ec09786d10c66 0x149c5cd84bd1bc6 0x2f6469f8e390a4a 0x10742638522825f) (w 0x58c19f812e898f 0x1bcc2568f0f1dee 0x4be3538d3f06fa 0x48c09380651001))) (q (q (w 0x1b45c0433f8f7a 0x29fa400c33f095b 0x22e419f89db80da 0x378c5bb88d30566) (w 0x254429285271736 0x251c41886f302c6 0x34fc1be84c7025e 0x194391412f8d4e)) (q (w 0x1ef4091812701ae 0x58c31583ad095a 0x1bcc485883f12d6 0x138c19fc6a717c6) (w 0x4bc51cc4e909ce 0x1ec1148863025f 0x146401886f313ae 0x8a4097885c94a7)))))) (q (q (q (q (q (w 0x275c28c803100f6 0x152c397823c94ff 0x7a428b88570dae 0x1df4292878d175a) (w 0x1bcc69f86a70f92 0x4bc5298a7f17b2 0xc403d89d70452 0x1c7c3e241e98a32)) (q (w 0x133c12882570d32 0x17fc29186370da2 0x4bc35381e9082e 0x1464018807b0452) (w 0x29fc4eb8a5317b2 0x1bcc5d6842683d3 0x8a40978a5314fe 0x1464018807b13ae))) (q (q (w 0x13c07b9016884f 0x157432b8a1308e2 0x23f41e581991782 0x10742e585230c62) (w 0x206c21381e9073e 0x1a9c5298bd914fe 0xc403d8229025e 0x21544eb8d3f0a32)) (q (w 0x1ec4eb8229025e 0x20720f4c5190062 0x4bc2ab44278126 0x7a403d89d70452) (w 0x25aa03dc5190062 0x354472412f97b2 0x8a6274886283d3 0x29dc4fd82350479)))) (q (q (q (w 0x1bcc554819a899f 0xc438488a508d2 0x8e4303419b8a32 0xae421545178da2) (w 0x285419a442b8d4e 0x1c41b046078856 0x20762108a47072e 0x3cdc30581eb1725)) (q (w 0x1e543f2881d06e2 0x389c2dc87790ef6 0x1bcc490460b8842 0x13a45f1860b09d2) (w 0x209c27186a70aa6 0x181e30384e70232 0xcfe29284c1067d 0x2f6441588010759))) (q (q (w 0x13042108417067e 0x34fc292852706fa 0x182a19fc6070d4e 0x28e419f460b97f6) (w 0x4074293433f8c0e 0x1ec0cd89d7067e 0xcfc42785190062 0xc403d819b13ae)) (q (w 0x275c19f85570a32 0x66c03d85190062 0x2f8c31585568337 0x1a9c0cd8e3909d2) (w 0x278a0cdc5190062 0x11bc701865b053e 0x5140a0860b06da 0x148c25e84c70982))))) (q (q (q (q (w 0x154c35388630842 0xc860a28320867f 0x108429186a710ce 0x1c6c3a38168898f) (w 0x3c845b88b1500e2 0x111422387c90796 0xb6432e4557904e 0x1d0c3df87890626)) (q (w 0x181e08c81690e8a 0x15cc2ba854f0b61 0x7741ac85c7031e 0x96c03b8b330c72) (w 0x3be415188668c17 0x5a479987450ec2 0x180412b81d500e2 0xf2c318863916e2))) (q (q (w 0xdcc41387c9079e 0xfec2ab847108de 0x1bcc09784210a46 0x181a3dfc6a70232) (w 0x1a5c4fb8e2b0472 0x131c2ab860b0f7e 0x148c19f83fb0152 0x1a9c097842b0842)) (q (w 0x66c03d85530d0e 0x1c2437989d10232 0x41f219fc5190062 0xc4379833f09d2) (w 0x1d0c0b4433f8a32 0x1c6c3a3442b8ef2 0x299c1be885c898f 0x1c2419f86a7114a)))) (q (q (q (w 0x3bda1bec5190062 0x58c41f8ec30642 0x215c5d687388643 0xc437988630152) (w 0x177419082290a32 0xc435386f306fa 0xcfc0cd807b0aa6 0x1c24452407b8a32)) (q (w 0xc8603d83348453 0x66c190807b1309 0x195c7ac847480f7 0x14920cdc97b06e2) (w 0xb1c03d43218982 0x14942608b76866b 0x38c4f6433f8a4e 0x13062fc8e2a86fb))) (q (q (w 0x11143ad8e750f59 0x2f644bd819b0ca6 0x155e1b68ef48337 0x254a2eec7091a9d) (w 0x3a52303c5b91bfe 0x329a3dfc5b70b72 0x37fc5a0877b046e 0x1bcc5df46078c0e)) (q (w 0xe5c01483609003 0x1bbc5b3481d8736 0x398a47ec69b09c2 0x40aa4c2c81d0f32) (w 0x1b343538be31afe 0xf3c3e449d78e72 0x3643914a398c62 0x28e42944a5381c2))))))) (q (q (q (q (q (q (w 0x299e839807a9473 0x1ec53fc1cf13a9 0x195c2358580955b 0x2b2e15b88cc956f) (w 0xcd403d89d7142a 0x2c5615b88ac93af 0x41ca4ebc07b13ae 0x34fc03d81cf0336)) (q (w 0x1c643dc83a69657 0xa0c189878b0f1a 0x15e407c80f70cba 0x38ac238846f0472) (w 0x2b1c22284a513ee 0x2cac533901f00d6 0x4bc29385251c72 0x2ab44eb86a71a7e))) (q (q (w 0x1e2c715877a80d7 0x105c83984cf0bf2 0x4bc2938e3900d6 0x1ae4eb807b1a7e) (w 0x73c71c819b1165 0x1ac46388af00f6 0xadc03d406b93ae 0x1ce41d3c8d50337)) (q (w 0x236a035c06b066a 0x3d62252c6f31ffe 0x11b43de80271196 0x37c013c1230252) (w 0x398c1d687c90eb6 0x28e431584e309ce 0x1ee627184e70a52 0x352a013c75f004d)))) (q (q (q (w 0x9e01380e101b2 0x9c2718b770f71 0x3c5446b4027956e 0x1ee46b380268f73) (w 0x23f425288010bee 0x138403d81cf0d4e 0x1a9c79f9073155a 0x1ac27484e100f6)) (q (w 0x2adc6c08584804f 0x1ce401383a680d7 0xb0403d4027866a 0x66c5569061004e) (w 0x1ee39c8832804f 0x66e1eb83d30ad9 0x5400d83570ad9 0x3584200801f19a6))) (q (q (w 0x1c242ee8647112a 0x208a19ac5df04f2 0x2e9c41088311b86 0x33c5ee83a78e12) (w 0xb32252c0270e12 0x129625281190d0e 0x91c326842f2155 0x1a746f48f71068a)) (q (w 0x136418483f904ce 0x33c26c84a5061a 0x33e43680270e12 0xc36383802717b9) (w 0x33e34385af019d 0x5dc7498f9519a5 0x199c252cb190616 0x177c65b86690d3a))))) (q (q (q (q (w 0x1c1c06784d90b5f 0x1c1c25245dd932a 0x32dc334869d0cce 0xc242ee44a58bbe) (w 0x33c2ef87071632 0xdc452d40cf932a 0x13642d783a68bbb 0x429444e43a78e0e)) (q (w 0x136444b888f1fb6 0x31cc52b45af8e0e 0x370c477480190d2 0x232e38383031002) (w 0x1b1c34f86431001 0x1c1c26c86871196 0x33c4ca83a70b5e 0xe9c26c84a4874f))) (q (q (w 0x33e06782b3132a 0x41aa10fc21f1d25 0xd642b68f310d7e 0xae4417849d0bba) (w 0x3ae46fe89350a92 0x226c343846911a2 0xc478b89110bf2 0x24f40138f73004e)) (q (w 0x33c2d88027126e 0x3ae445543a78d0e 0x1c2c013889d0ba6 0x138405444a5914a) (w 0x103c5ea8a728b5f 0x5dc321c5430a92 0x2a42fc84e11bfa 0x1c2c2528f611156)))) (q (q (q (w 0x16c444f8897114a 0xe9c26c8687019e 0x20e475c88308d7f 0x9c2e98ca5107e) (w 0x232e75288c09003 0x32944638ea912a1 0x13845c6854291df 0x109447780a91d72)) (q (w 0x2004525840f1196 0x136401383710ba6 0x200606f884e8ba7 0x244c65288411056) (w 0x174e26c85d31166 0x1ec465c0df10ad 0x22ec4a28ca51082 0xe9c26c80cf0ba6))) (q (q (w 0x110c6c245d38d7e 0x13841cb897b06b2 0x12642a38541081e 0x23be1b884d902f6) (w 0x23f634390c719e5 0x13846fe8f390c85 0x20e430e80a90bf2 0x23f426c802711de)) (q (w 0x3fa42e390428c87 0x151c2078d610c62 0x17e40bd909b0932 0x190c490891b1056) (w 0x3d8a321c8fd09b2 0x3dd479840a38146 0x16ec2a481b9075a 0xf141fd8dfd0b0e)))))) (q (q (q (q (q (w 0x17746fc8a4b06b2 0x17e47158bfb06e2 0x1a6412b809a91df 0x2b7c33284cf036e) (w 0x369458c409b94ee 0x150c20786310b8e 0x245c0bb809b09c2 0x187405185f911de)) (q (w 0x136447e86430232 0x35848118f488137 0x5ec84d84990a8e 0x89480144cf89b2) (w 0x14b42f583e71632 0x13ec6a18cd31e92 0x3f4230ec4d90a0a 0x2d3442b822d01be))) (q (q (w 0xdcc406906f05da 0x150c2078a4b0c16 0x255c440895311e6 0x136418d861d02ee) (w 0x133c46a807b1176 0x16c42e9809b122a 0x1afc1d38687019e 0x225a04dc3a70e16)) (q (w 0x322446944a5894a 0xacc25288e111b6 0xc2458c85c7138a 0x129606783a709b2) (w 0x13840bb831102b1 0x17e405480a10da6 0x22ac7aa8cd5060a 0x28626c8865112e)))) (q (q (q (w 0x2d14188817d0689 0x17e459c86d3049a 0xaa42b844cf938e 0xc2481485dd06b2) (w 0xc440be8aba8ba7 0x17e459c86d31692 0x28426785d31242 0x17b405180eb0272)) (q (w 0x1a9c2528cb50bd6 0x1a3c4e286870b62 0x2c642e3869d0d3e 0x356433489b90612) (w 0x33c1d3809b09b2 0x28415988d48143 0x5d42a1409b8136 0xe9c385809a8143))) (q (q (w 0x6e401789608137 0x292c56181dd0836 0xdc46fc80790bba 0x33e0768d748147) (w 0x20fa1d3c70b1949 0x44415844a593c6 0x9c163882e899f 0x9c85b45d38136)) (q (w 0x1c24160881f0c3b 0x190e2e9809b174e 0x42ca1d3c5d3074e 0x1c2c364883f0bf2) (w 0x190c1d388311072 0xe9e04d80270ba6 0x174e01390b90135 0x18767f582930c39))))) (q (q (q (q (w 0x21a2321c2b711a5 0xb0458a46658582 0x174c04d861d0d7f 0x430485745d38e12) (w 0x2f2478b89431f9a 0x24d449e891106e2 0x3ae446d461d804e 0x1b2483982b7119a)) (q (w 0x9c08c861d0e16 0x174c1d3809b0c86 0x174e0378c40874f 0xde607c837908e9) (w 0x3aca30ec4471c11 0x23fa321c3711bf2 0x35b434446c99ad6 0x177c2d584d91af6))) (q (q (w 0x2432344c6271f8a 0x1c2434448ef9386 0x23f653f809a8d13 0x42e2486c2c3116d) (w 0x1a244774945804e 0x251483980271e2e 0x106c037839a91df 0x6ec3ac877b0e32)) (q (w 0x19442dd86d3046a 0x3f047158dfd0b0e 0x1b2475e85f907f6 0x73c1b88df911de) (w 0x23f456589450d12 0x2a021d3c09b074e 0x1d643ae8719178e 0x26c15b88d48d13)))) (q (q (q (w 0xa4c4da409b874e 0x9c01887090136 0x9c4178027121a 0x4647b989f28063) (w 0xc601380310136 0x23be013882f058e 0x23bc08c82c113e5 0x11d2018c09b0062)) (q (w 0x9c5fb45578aae 0xc2013c0310136 0x36c2186c027061a 0x37cc23248ef870a) (w 0x1b2c11186690be2 0x1c2c1848be51ab2 0xc34018802709b2 0xe1418f8d6491fb))) (q (q (w 0x2dcc182490d94aa 0x1ffc5c5890d0126 0x2a8402a815f02c2 0x224446688490fde) (w 0x1a7c1598f3510da 0x356436590290cbe 0x16cc3858309138a 0x35407580f10d0e)) (q (w 0x9c26c809b11fa 0x6f202ac30d0062 0x724267430d846e 0xb061608026899f) (w 0x2ec072405580aa 0x13641848cb491fb 0x1c2c02a8031004e 0x23bc3f9490d8062)))))))) (q (q (q (q (q (w 0x1fbc18a809c91df 0x57c09280f50566 0x8244778aa100f2 0x1a7425c85eb0bda) (w 0x3564365865f0d3e 0x3545ca854f0612 0x243407580f10e16 0xc401382c309b2)) (q (w 0x21b204ec09b00aa 0x9c04e869f8566 0x3fa41c28304813b 0x3c42f585ed109a) (w 0x1b2c32f869d01d6 0x1c2c1848d59196a 0x153c013809d10ea 0xc426c809b00aa))) (q (q (w 0x3e9c05440278582 0x26f448e895912de 0xc638287090d4e 0x237202ad057127d) (w 0x2a204dc02720d2 0x54c04d409d89d2 0x233202ac02700aa 0x3f64461409b8576)) (q (w 0x156013805501e3 0x20e20a9c4190735 0xc841d642c1813a 0xc1609480dd0f7a) (w 0xc864bb8eb912dd 0x198c3464385929a 0x125c6ca4663892e 0x1c1c01388a711df)))) (q (q (q (w 0x9c6e1894c921b 0x370c5e649458e0e 0x15448689450e0e 0x327475c8976921b) (w 0x25344b7802711ba 0x198e26c8663004e 0x198c38186f10709 0x154013890d0b5a)) (q (w 0x198e38188ee870b 0x154013838512b2 0xe14331891c870b 0x230a1c2c055004e) (w 0x9c02a83850cc6 0x154161883a80ab 0xe1602a82c5004e 0x104420c8305024d))) (q (q (w 0x58c46e8fbd0a4e 0x258c453885f00f2 0xe14013893f1206 0x9c0188055058a) (w 0x247416280548063 0x152018c031004e 0x2e5a182c027172e 0x26745684385804e)) (q (w 0x15418284971936 0xc844ac40558062 0x1c1c378891d129a 0x9c01880550e06) (w 0x108c0b285268063 0x39b413e881500ab 0x5bc72f885f08ae 0x28044bb8a0509d2))))) (q (q (q (q (w 0x9c46187391112 0xe140138031123a 0x3b0c405852682cb 0x65c182c4e90842) (w 0x149a190c0271186 0xe16161883b02c6 0x9c42f896f0842 0x25bc4a6832109d2)) (q (w 0xc8601388a710be 0x5941908a0112ed 0x9c48e893f0062 0x9c35389bc82cb) (w 0x13a41c2885e8643 0x24fc4b784210642 0xc1442f4321804e 0x230c0cb896f127e))) (q (q (w 0xc844de8027129a 0x9c48e88a70d4e 0x5960b2870902ca 0xb14182c2cb0e71) (w 0x59601881650643 0x122464d812b0e71 0x5940188703092e 0x9c5cb87388257)) (q (w 0x594652812b0062 0x115e0138fb6870b 0x115c39c83092159 0x136428c8031070a) (w 0x1c2c013812b02ca 0x101c310416582ca 0x405424582450b1e 0x19fc37286e70cd2)))) (q (q (q (w 0x164451f8208870b 0x199c35086a31862 0x1bf43068b470b4e 0x65c5dc4457863a) (w 0x10843df4489928e 0x37c42c458f92be 0x13fc3428b1a8b4f 0x23be08a89a08f7f)) (q (w 0x16ee2dd85b90b01 0x2e3a486c58f122d 0x132442c4945818a 0x1ee24a3c9671bae) (w 0x24a44b589470a26 0x251e24684808f73 0x1efe46b87bf1271 0x11fe23d847f11dd))) (q (q (w 0x11fc477c44b128d 0x1efc46b84ff0d0a 0x25ac49487b91272 0x4bc2708a0688ff) (w 0x2d3a3dcc8d70d9a 0x24ac49447bf8c1e 0x24ae494850111ae 0x292c28f85a71541)) (q (w 0x228461c86cd025e 0x138408a8917056e 0x20d43668685025e 0x24ac15988bd1272) (w 0x235c23f89290f72 0x8ff 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,8412530502476195242009),(4,56631425687559),(6,1805979735667294212),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,729663412976517148),(19,16979533911),(24,1139537164864127063),(28,66800826099900788803485832),(41,999917878961578119),(42,436900845800628241),(46,74357498236005667501695111),(53,60814736668099663551592576886139109446),(61,9334863232799689334808),(74,77380587624862228298276984),(77,2039880),(78,4685981958111478079561),(79,999912927468396679),(80,9445746397716005126289),(81,2292167331087087098876283347869721),(82,113260906021007),(83,990907379897245849),(84,4685981958111276752969),(87,7674732831760427630725),(103,574473397016998188673163010197),(114,1033125766064871882756),(120,12080578612),(127,810732055700734004),(129,54407860317458441519177748),(132,74356907868128918665355417),(149,1139547610224590935),(151,17046528094),(158,22542538678277),(165,56631627227183),(166,115461875015701),(169,436891499952128008),(178,139103523110999),(191,170161456337575601869779096912309474443270),(192,68725651152941),(193,70126220951341721758015622),(194,37782953708079925550268453),(205,1044961022799651021),(207,1044961022799544429),(208,10773348923201055662084),(209,10773348927599370608644),(210,8560068465856640852101),(215,810742502202318980),(216,1026919682362613892),(221,1324083581899038726),(222,1324114368627269638),(227,887284450722586697),(229,819750800968704134),(230,1035923583082487942),(239,9408979023553701060770),(240,283753167957860360),(244,671095724884533289),(247,19949194611137382822494212),(248,59380540940324),(251,1806001728584532012),(255,563017030878879803),(258,1148548761964495038),(259,71335183677961894102401192),(260,102266259734690),(265,37480611401557445557133340),(269,563012083211083824),(270,9445881513949015679129),(271,4787215711312213245700122248380584),(276,1157564203730337832),(286,11732701250161270833198),(287,1148557008704381090),(293,8781505959783715618961),(314,77380587593332631719485585),(319,549493036447842323),(323,1819486138784964626),(328,837769598330101906),(330,756666866315436072),(338,77380587629366377950445736),(342,88859811116179601865359365),(343,11274715176),(352,594257162724064806676216750104),(365,508963389318750249),(367,572019282331623504),(368,77380587633858430155210914),(370,8191336241416805433486),(371,1108009767241474203),(372,563017031214342189),(384,103915996954786),(386,1139547610426015831),(390,1324119320187691014),(391,138551150149807),(394,12819202210),(400,139104932913239),(402,105015642783906),(403,1148522920622260386),(404,1148522920420991122),(405,364833905914200072),(406,4685981958109867147281),(408,633902377990552182424973082774),(410,9335137996365947928745),(415,1010193228122421062063626649629),(419,80273342496835),(420,123314603001751481291939888),(421,262470492369517729969126883367),(424,887298196832829572),(425,896305396087570564),(426,950348591616016516),(427,124804368744580),(431,1459208065542299652),(432,1459221259950268420),(436,125358017388676),(444,463922444504342535),(445,309519165997544756919495245870),(446,454903698095841285),(447,12027736550504854511622),(450,633902377990552206066352316566),(452,117661570228358),(453,126457663250566),(454,126458200121478),(467,1139537157682946135),(468,463924644064911433),(470,15053020595190753755202),(472,923326993851793540),(474,1148557008704086178),(475,932334193106534532),(477,549711271242537766875483488391),(478,986377388634980484),(479,139103322169540),(480,119860593524899),(483,418877101442646084),(488,4169419074803425943564),(506,38387453479846891496267846),(508,1153060609606779061),(509,572019280922140745),(518,72240992499850645983035528),(527,563003284902903825),(531,8191210153272293859463),(533,2150158270771006118228082464849936),(548,1751949738842415122),(555,77078097884011944035672226),(558,584376917884796147473245946020),(575,876630),(577,999917878962077846),(580,125351506649129),(594,1143996227424518168),(597,2662705),(598,184665178854596613),(603,9408956502255955804280),(604,139105066508434),(608,572019281995980887),(611,1301576577401798660),(615,9076838520244908998791),(633,311992929976338370547801489474),(634,463924644199129120),(651,906210496653181138927253831743),(678,213861857525859),(680,15436906723),(683,2292174759029812583532866251702276),(691,9445872513349582594236),(710,616568497283720817802066059390),(711,131948576776265),(714,1071984270166769830),(716,1148557009912176828),(727,8227819876156455968841),(730,68726725271643),(733,7181492294),(734,7181320242),(735,68726724976693),(736,20771378196846996932004104412875571244),(737,1010196855158174857030877593632),(738,65799361937179488204363274760380432425),(745,454903699236659205),(746,563005485335814217),(748,13429734148748914294828),(749,13429788193594314162220),(750,3800421132488487018521),(760,1080994217999302828),(761,623994323909329235073576566948),(762,633901471333153050184327495884),(771,313080715180081920597080500675855549800514),(772,13503584177088541343790),(773,5030631862141673035567899817091089),(782,51682885181459),(783,9445872497405791338684),(784,1080995317645164718),(785,1144046262788145326),(786,1144045712428351662),(789,508960089374457885),(794,4169450593401734242312),(797,74357461319990176701268134),(798,32989308690452),(801,2089330851720652086712960571981828),(817,1139547610225057972),(818,11342733364),(836,730406688509696678035254820870),(847,1482915),(852,436892599463755784),(853,4612240016713468903485),(861,1139536614974398628),(863,1384500),(864,12080848948),(866,1153024869437792305),(868,131949919002691),(883,1153061708313116862),(884,1144045712428294318),(906,1751936540138848260),(907,436900847075696665),(908,1769950938648330244),(909,1787965337157812228),(910,67793203930858071529938000827497652290),(911,1751958533056086060),(912,1823994134176776196),(913,1842008532686258180),(914,9224412492627606724791),(915,1319590975911280644),(917,140203907317905),(918,138553766846531),(919,56631426015279),(920,1135029716073300092),(921,77380661380308928101482672),(922,3350805),(923,3186967),(924,1139537711398584407),(925,3252503),(926,59380540940356),(927,3350807),(928,3318043),(932,3318049),(933,3350817),(935,3219749),(936,3252517),(938,3350821),(939,8301967182756507205777),(941,3252519),(943,3350823),(944,1769972931565568044),(945,1787960941393371154),(946,1783483730447679532),(947,486444287844851717),(948,1819512527466643500),(949,1842030525603495980),(954,3350833),(955,68726255394893),(956,14352044320389790793794),(957,14499618272979467206722),(958,14794766178158820032578),(960,8032148671856153285989410246230045),(961,37480611392548597035008028),(963,3350845),(964,3187007),(968,3350847),(969,135255031472278),(971,3219781),(972,3252549),(973,3318085),(975,3187015),(977,3252551),(978,12080021528),(980,14942340130748496445506),(981,1787978535861379090),(982,14610298737421724516418),(983,1801492083522560018),(984,218259904036963),(985,224307217989731),(989,55531578957860),(990,15089828501747556081668),(991,74357830281905344760897734),(992,222108194734179),(993,3187055),(996,307041169708493860410606764060),(997,3318109),(998,170158797678754987868579696304014959689772),(999,3318111),(1000,80273342496875),(1001,756685010740740136),(1002,1026900988382969956),(1003,729663412976517192),(1004,1134987379439861884),(1005,1143994578694602878),(1009,1080944183911415920),(1012,963850593599782998),(1015,100065357119620),(1016,1035908187637710950),(1017,684627416702812184),(1020,657604719426961424),(1024,39585975574549),(1025,80273342496796),(1029,418863904819781661),(1032,15101255863),(1033,30528181174660752589791238),(1038,11953940563712092479558),(1043,548888),(1044,1008886589873487968),(1051,2150158270771006118243477641109550),(1056,77380587498685011130130452),(1061,2951807851951936446485),(1062,80273342496840),(1069,62129789599789),(1075,1253428),(1077,9445746396616225054880),(1079,11732701255109542625326),(1081,810728206269186100),(1083,69827176046639),(1086,138003474841748),(1090,139103322169477),(1098,1153060609002791128),(1105,119989097659022580941733892),(1112,12819284140),(1119,454916893846347846),(1125,1035883992945205269),(1132,91816603738182),(1138,486444288650321940),(1140,486444289657053225),(1142,454900949786730537),(1143,1108009218291196102),(1144,2150098844208105591415719610859524),(1146,2150098844208105591415721020260358),(1147,8389484636),(1148,563017031214809165),(1149,1117012568181407864),(1150,1033125767164584837124),(1152,8560329705973257527462),(1154,1116972980930379896),(1156,8117540225481078906921),(1158,16107004001),(1164,52232104517700),(1181,508946893221715985),(1186,3173213815732541898756),(1188,10268876852),(1194,77380144857966263972266129),(1200,30225949706249592599789572),(1202,1153061709319733421),(1204,140754603065569),(1206,67627347927078),(1213,463922444504809545),(1214,436896998114320454),(1215,69827377741886),(1216,77380661380308377741394082),(1217,140200551743650),(1218,17614299425299583302691257629165535298),(1219,9408852908468805959840),(1220,9408812373322977894598),(1221,463922444504735766),(1222,563003286044123168),(1223,1071984270166614182),(1224,572024230469492798),(1225,1153061708313116883),(1227,328780366661992465),(1228,1013432525396541492),(1229,51682885394454),(1231,1153061709319864540),(1232,9408852906269715611798),(1233,17114521753),(1234,84122774044758),(1235,1148557009912430812),(1236,71334740735372763992096820),(1237,76471790025011701868167220),(1238,141303955292256),(1239,1153060609405583580),(1240,138549270642784),(1241,60480052568134),(1243,140204712886460),(1245,136350247354464),(1246,141295700902008),(1247,12950091770787864870978),(1248,977373488384573480),(1252,9408852909568586088608),(1253,140202833838296),(1254,1148557009912398040),(1255,77380550740384577997488252),(1256,1253416),(1257,10200875032),(1258,327704),(1260,120960776331412),(1261,238713322386694149),(1262,102266461036706),(1263,9445872508951536042172),(1264,1153060608666992819),(1266,262470492037476332793191841836),(1267,123615875086324775648419849),(1268,896315842521899142),(1269,140202833264782),(1270,454903698095767557),(1271,139103053660188),(1272,8412399913481976782872),(1274,1013428677844189334),(1275,69825498669118),(1276,77380587521269540660576461),(1277,572019281996005438),(1278,9445881507354093682848),(1279,140754200363223),(1281,563017030140600349),(1283,122060220588185),(1284,69827377725500),(1285,454896551270432809),(1286,9408843893572164288564),(1287,9076816018191838306482),(1288,68725651243059),(1289,572010484829143110),(1290,508960090515644448),(1291,4685981954812271992864),(1292,1139547611433074904),(1293,2271904730338006202848682145497134),(1294,118761350266973),(1295,9445881522749001547998),(1296,16711352344),(1297,83572547723273),(1298,2150190453584585897409895756611588),(1299,76171182117838041390874820),(1300,5172623582532897940802930366758982),(1301,454892702644117542),(1302,115461875466333),(1303,5608373201692807921688),(1304,55531914371117),(1305,11990861078954968186946),(1306,68726255132717),(1307,463926291520200745),(1309,1153025970023956541),(1310,508960090381426720),(1311,633898146676441616215547707565),(1312,9445818464106941382829),(1313,118210654806169),(1314,1148555905367113890),(1315,508960089106333704),(1316,4169401049959085973529),(1317,360328107062009881),(1318,7342313101425507639321),(1319,16912310332),(1320,9187550532977523703905),(1321,15089733919008555704326),(1324,436871705521209361),(1325,328801260268757017),(1326,563017029805252677),(1327,1040433780048076967),(1328,1044961022798503973),(1329,9408947487359112798355),(1330,508960089106333764),(1332,88512363921416),(1333,75318694191124),(1334,8560320698774472466596),(1335,572025879736918076),(1336,756683907134595081),(1337,5192923327529889708911492072898728),(1338,69825297104947),(1339,572019281996005414),(1340,4415720431528954822450699637223627376784908314),(1341,633902378470275652120437309614),(1342,16711860310),(1345,1080925486777049109),(1346,594278926303732231058777817224),(1347,1044961022799282309),(1348,328785314934104086),(1349,1148555359906676919),(1350,454892702174330888),(1351,819724959559196725),(1352,563000534983155732),(1353,562979093835128857),(1354,572010485164728400),(1355,121502545084448),(1356,238708374383042582),(1357,572025878662783005),(1358,999887088206897294),(1359,436900845800595473),(1360,328785314934104084),(1361,999903581619470359),(1362,8117513256110117003314),(1363,3726571094801937383449),(1364,9371909852130196578344),(1365,1126035161940942995),(1367,810716658913746996),(1368,1148553160883421371),(1369,563017031214735452),(1370,311992929939422362203222278210),(1372,360328107062009873),(1374,136903761772640),(1375,1153058409308528856),(1376,1153058410315186401),(1377,328789163828887577),(1378,1143983578141630485),(1379,2515281262251981717995589676318748),(1380,68010194893611054185111712),(1382,1008859096646098965),(1383,118761685811348),(1384,77380587588826834210062484),(1385,9445818464106941358256),(1386,7674638247921580048417),(1387,60480052420678),(1388,495452589698629654),(1389,508946894765039624),(1390,1044962122512277637),(1391,572024230469492830),(1392,1121523316177813670),(1393,631419243840446821342454792354),(1394,74357239914028594649227462),(1395,123709488136340),(1396,508950742452011053),(1397,1108004270018969750),(1398,262470492037476336092465086468),(1399,508960090515800137),(1400,9445881518899301171379),(1401,1031448570488528965),(1402,60480052568102),(1403,628947897750361596845895303334),(1404,314470321470415540720478142508),(1405,463922444504735782),(1406,8781695141208258961583),(1407,67627347927110),(1408,9445872500154570506400),(1409,69827377872990),(1410,77380144799411771631329440),(1411,9445746394417134698656),(1412,77380144799408473029337248),(1413,563017031214735420),(1414,391835709247488007),(1415,105011884302430),(1416,118760410349661),(1417,508946894630821896),(1418,12080980020),(1419,609133602644441497256705409062),(1420,1153060608667295932),(1421,1108009218291196054),(1422,9445872513900143747260),(1423,1148557009711120574),(1424,972892981387763865),(1425,572025879736934494),(1426,9445881518900173889726),(1427,77380661366797577248817318),(1428,108307264643080),(1430,69827377856604),(1431,8892371100950437871782),(1432,8449626707038779580580),(1435,495452589698654246),(1436,572019282331623472),(1437,9408965512751395758175),(1438,508966136420106257),(1439,56631627399206),(1440,463926292795432998),(1441,76472675504764283819761758),(1442,8855121781692070961176),(1443,1148550411634221218),(1445,1139534415280095380),(1446,139100905914530),(1448,69827377872958),(1449,77380661402831873436385442),(1450,1130533264211607716),(1451,633901773564567414845756317716),(1452,360328107061878801),(1453,1035926876180766772),(1454,119989355976491107170304004),(1455,8855473082259450224692),(1456,77380144799411771899838671),(1457,9408924968811891458255),(1458,508929300297359377),(1460,4612194980714644938793),(1461,131400163344446),(1462,69825296998447),(1463,563009333827960868),(1464,508960089106317320),(1466,102266460979345),(1467,123314603042287727034376258),(1468,572007736318550042),(1469,32038784983802034472189980),(1470,508967237811044429),(1471,140204713017532),(1473,1751951388109856789),(1474,1139543211976687769),(1475,68725651243067),(1476,968371786755506323),(1479,3173137230899041058820),(1480,108312969494662),(1481,307042076661112988414421516332),(1482,12148080680),(1483,16644481144),(1484,4501496501875354673202),(1485,572010485097168925),(1486,9445881522747390746814),(1488,4501460462632102674469),(1489,1564798),(1491,139104395993241),(1493,53331146055705),(1495,972895727079120967),(1496,17114833111),(1497,13221855373),(1498,68725651234845),(1499,1134975282328117273),(1501,968378385771675814),(1502,981897982156251268),(1504,360328106927792153),(1505,9335183030162929942732),(1507,14942159953224739758086),(1509,4169419068205819101221),(1511,1144034165945630846),(1513,1148557009710989502),(1514,130299712094288),(1516,8523702366),(1517,7584178256),(1519,307042983687519092713074475052),(1521,141295700902000),(1523,311992929939435873002104389698),(1524,109406776270856),(1525,9445881516150925017278),(1526,33853833920188962826453008),(1527,56631627014151),(1528,2271892347914856037619194541916176),(1533,4899495977),(1534,11252991316006586122306),(1535,120960709066900),(1536,120960708673605),(1539,572024229395554336),(1540,563017030409003053),(1541,19949194611138482535448580),(1542,26391030702085),(1543,436889300592893960),(1544,1026940575633997924),(1545,901258132033129809413424119852),(1546,454889953395154949),(1547,91812442480648),(1548,90712930852872),(1549,9408965512754819219646),(1550,851278742642139177),(1551,2576143349063638848935083852873732),(1552,1144011620587798544),(1553,69826370846779),(1554,9298167939327409668244),(1555,9445881522748665594029),(1556,62127776047141),(1557,2271899778577775274351287710793772),(1558,277332120402588641210264829996),(1559,68725651497020),(1560,8892375605650314944687),(1561,981902380337037398),(1562,887253111956381721),(1563,1108007568553853078),(1565,62128782958640),(1566,9408947495606255190178),(1569,56631627382820),(1570,32988905766931),(1571,563017029805285453),(1573,1153054008510218385),(1575,1026939476390346884),(1576,138553499295951),(1577,9445872508951535780027),(1578,9445872513900143411373),(1579,108306794856456),(1580,981897982156251301),(1581,563003286043729945),(1582,9335079445721628950732),(1583,8412697201091672653972),(1584,633902378211985201893505482950),(1585,122408425186410819356295234),(1586,119688342092277903713206338),(1587,436900846203641888),(1588,136903963369620),(1589,9408979025202968518818),(1590,122602056712224),(1591,1004364845820747808),(1592,77078245480477032680317118),(1593,132503634845858),(1594,9076798001593969074199),(1595,810731505945059460),(1596,74357461274957479163379847),(1597,99515802632220),(1599,68726725247067),(1600,9076770979996205965510),(1601,609136625549358428175966994566),(1602,972892981387763859),(1603,633902378470248625024578281678),(1604,4685981960860659916841),(1605,69823657410009289765077124),(1606,9371914346387263750270),(1607,62871669742819887916654734),(1608,10847144908894574551076),(1609,14905446626656480772125),(1610,436889300592959505),(1611,436892599463739424),(1612,391853301903335431),(1614,140204712927415),(1615,463914747386470468),(1616,2990405),(1617,56631426162767),(1620,7674638256168252850309),(1621,1148538315999994054),(1622,68725651431484),(1623,1148554809681158351),(1624,131407076188294),(1625,14315177864286972772396),(1628,1035911484024823841),(1629,9445872513900143747292),(1631,122602056810576),(1632,508960090381033489),(1633,74357424381469331744276614),(1634,9187514495383337353363),(1635,9335178527112722612397),(1637,8892375604550803300525),(1638,572025879736918108),(1639,1085497268072390820),(1640,1121526065091354820),(1641,125908712800453),(1646,17614177713508382658974751463701684228),(1648,1148557009912316094),(1649,140204511797470),(1650,508946894630887441),(1651,508946894765105169),(1652,972895730301067399),(1653,136904097587350),(1654,120960776290437),(1655,436899746758762521),(1656,436878302859436054),(1658,9445881516150320775343),(1660,62128917127235),(1661,8302034753246813487257),(1662,1148550411231920273),(1664,69827377520690),(1665,9445881521099398504670),(1667,5839020054),(1668,9445881514501254799550),(1669,9445881516150522241214),(1670,391853304252145685),(1671,8523368657784919343254),(1672,589876),(1673,1067452079008948356),(1674,8892344075504718577824),(1675,1153061708313141438),(1677,140754603090127),(1678,1148557008569884834),(1679,77379554490087314904318097),(1680,9076770979996205965462),(1681,9445872513349582594196),(1682,118761350340756),(1683,131398552535110),(1684,1139547611097522392),(1685,9445881507353825247377),(1686,1108007568621101254),(1687,9076798002144061571207),(1688,8191327264457945694343),(1689,136904097587335),(1690,72846340682231216505757705),(1691,9335137996365948010660),(1692,9076770979996205637767),(1693,119859250946183),(1694,71637304344289428509073540),(1695,6308945987),(1697,5192923325414011220623764684701848),(1699,81917643235378),(1700,114905475432540),(1701,1012666085185398941849200246788),(1702,1130525566757953671),(1704,77380661308244735987212496),(1705,9445818456959042052256),(1706,138554573168781),(1707,1040457421158686884),(1708,1139548159779504309),(1709,1153061706366836926),(1710,4990022473165680938140083596443780),(1711,65894242622850078675615876),(1712,1153060607324987597),(1713,9445746397715736690841),(1716,9076798003793396162695),(1717,69826572509251),(1719,609136020754362200886062203014),(1720,9076622340864584368191),(1721,9076798003793396162710),(1723,9408947463717465145494),(1724,9445746397716004733009),(1725,9335137994716412084412),(1726,7932955736241568268438),(1728,13503584177088541343783),(1729,118210654576788),(1731,633901772789227611178028736537),(1732,8302025743848535490655),(1733,1139532215585505332),(1734,77380661420849021799112919),(1735,32040297616812779986280454),(1736,98967322140813),(1737,1148518522240155798),(1738,9445872501804441993396),(1739,9408911461862038323398),(1740,441403896880578610),(1741,572025878461669447),(1742,9408924972660920205478),(1743,63475837320039799584268320),(1744,16644251768),(1745,5192923331459230677564811543740584),(1747,436891499951816733),(1748,10847149439983603220486),(1749,1040457421293019305),(1750,4612235519709502054470),(1751,29319919473868721944207383),(1752,981897982155882520),(1753,17614238560735380151456110419145769004),(1754,563017029805056045),(1755,8449626711987856973988),(1756,563000534513369133),(1757,131957436235919),(1758,423386199231766535),(1759,121504558719036),(1760,563012082607030308),(1762,436871705521192977),(1763,9076653868810755031091),(1766,490936345016475718),(1767,262470492332655769768214151186),(1768,633902376145341804362129260566),(1769,4686036006804967399511),(1770,572025879535558743),(1771,16912310364),(1772,140202833797270),(1773,9076798001593970114713),(1774,130618134431408136),(1775,74357498236005668575559814),(1776,131399223705680),(1778,140204713033911),(1779,633902075796053850299794063534),(1781,139103322169492),(1782,168797668190788820784223236571619326476292),(1783,463893304023654407),(1785,1153060606586691772),(1786,114903864623112),(1787,47833453633555),(1788,463918595274121235),(1789,128106796458149),(1790,495452590436966473),(1791,495452590638293065),(1793,66496380738436621734060102),(1795,1324083581899038729),(1797,9371914347487110922366),(1798,463918595878494230),(1799,508962288800735305),(1800,13503584176538181550119),(1801,88255274414892394825711620),(1802,563003284634443793),(1803,563009333559263261),(1804,4827785482278566801817606686490711),(1807,53332421533776),(1808,62127776063527),(1809,2150190453584401461496005454520324),(1810,140204511772897),(1813,69826371084375),(1814,1153061709118447799),(1815,2576128491667288936085707345477676),(1816,1013429776952729733),(1817,10847144905045612494854),(1818,5192925804921273132636621099106478),(1819,124809335308436),(1820,53332622811168),(1821,20771337619641134942900394858547036164),(1822,463924642588180487),(1823,76775645023141753464930473),(1824,2028404386586195586886435954900998),(1825,32038674249289998237229062),(1826,508967237542551600),(1827,136905774579814),(1828,1008926177124515936),(1829,262470492037476332790507159556),(1831,999917878961954963),(1832,454892702778335252),(1833,9445746396616157954201),(1834,262472305979671133941301526556),(1835,549710667369995814319500083332),(1836,1153051809486839968),(1837,9371756706103030153236),(1838,572024230469533775),(1840,8560329705974398263431),(1841,119687567288493311217205314),(1842,990907379897245829),(1843,572025879736934462),(1844,454892702644117512),(1845,3726571094802407170073),(1847,563003286044237904),(1848,1071983720276615337),(1849,572025878663061566),(1850,572024229798355023),(1851,391858250309730311),(1853,1148550411634647206),(1854,999917878962077849),(1855,76473265944723366846775390),(1856,68726724984891),(1857,328789163828871193),(1858,311994441502579288907440308268),(1859,2150173129678439523142843855552528),(1860,1121522765952377038),(1861,477416199010238508),(1862,15089896041998809366534),(1863,68723436593188),(1864,90713736257586),(1865,4787215711312213245700121644335272),(1867,436899746758729745),(1868,508967237542346769),(1869,463918595744276548),(1870,17614096554156082120614521895129235460),(1871,1013430876867526816),(1872,9445746396616225063057),(1873,88512363937800),(1875,279808000370424893023302664236),(1877,4612194981816908029993),(1878,69827377856572),(1879,144296506903556983148246651605430898327556),(1880,1328598175166021636),(1882,30226798351064124178899015),(1883,436865108451426312),(1884,4685981958111746515017),(1885,19949416080169151068422148),(1887,495452590168531017),(1888,2150158270771006118244577354039340),(1889,4685981954812607651913),(1890,76170591758970140002713796),(1891,454917443333464069),(1892,144296507065823687013159030495050421387270),(1894,279807395833728110513388732462),(1895,4169401060404647665689),(1896,126457663250575),(1897,21103644603738431038246131261432184836),(1898,441397847553171506),(1899,69825095983174),(1900,572013783632502857),(1901,277331515939669825596911108140),(1902,25994340330651076257693700),(1903,463926292795170823),(1904,436891499951816712),(1905,684616420914790424),(1906,252559716803036370987714134020),(1907,1824010627858006032),(1908,4058770141607484596265),(1909,62129655373895),(1910,123315119627687931564097602),(1911,88859811332358983263518726),(1912,490917101146767368),(1916,69825297096763),(1917,1148550411634647238),(1918,9445872513350387933409),(1919,262474119626695511910847709250),(1921,1153061709319880887),(1922,14610330271413866733609),(1923,153825243944818340661019213899207897399302),(1925,1148541614803255456),(1927,17046683700),(1928,71335072983970160288530573),(1929,307042076661112988413951754284),(1930,140204712902839),(1932,238715522013962260),(1934,9445881521099398504638),(1935,1153061709118423223),(1936,391853304319385607),(1937,15033172020),(1938,490918750682685448),(1940,89620399005729),(1941,9445872508950931685538),(1942,1085497268072390852),(1943,54407786769205916978675764),(1944,626467786025566774630070681732),(1945,108099036849946628),(1946,1482776),(1947,906210194089666827543739220009),(1948,10805313560),(1949,9408852910117267865652),(1950,69827377356839),(1952,119860593524918),(1953,1747451636101980164),(1954,391835709717291015),(1955,1135026966690889852),(1957,10804756496),(1958,10805313564),(1959,981897982156111924),(1960,8892375604550803234985),(1961,1085493419445690537),(1962,981897982156013608),(1963,1153061708514443439),(1964,10847149439983603220503),(1965,563000534983155748),(1966,125358352932996),(1967,563012082606833700),(1971,14462711280079942778886),(1972,119860593524764),(1973,4169401049959085973511),(1974,508963388110798895),(1975,6641507992001781465140),(1976,12215132256),(1979,572024230469156911),(1980,391858252457476103),(1981,490925348289396781),(1982,76473450434700800018735264),(1983,572019282331172911),(1984,10884056434532395089986),(1985,1842006885767995438),(1986,262463237855265752723526688774),(1987,8486312982319238668340),(1988,274855635860932423614562992156),(1989,1044962114592628775),(1990,76473081297118850762317849),(1991,596757225156310956348273868950),(1992,9150598490336890331256),(1993,1117016417612955768),(1996,1139543212379906212),(1997,9335137994716478775460),(1999,2150175607069896720337864199553028),(2000,9076843046387410321519),(2001,572024230469533743),(2002,810701262730567705),(2004,2150158273491163044391430960373764),(2005,97314363244624),(2006,5172633493308612027649046307143830),(2008,1112516666678870180),(2009,4685981958110806876182),(2010,77380144799410672119685280),(2015,436889300727111688),(2017,10939998260),(2019,810731502320386081),(2020,633902378470293669817414828194),(2021,9445881522749001294014),(2023,2292174759330531198236552450867206),(2024,2150098844208105591414070947512326),(2026,8228243265655498244148),(2027,16711581748),(2028,2039860),(2030,851279296895164548),(2031,77380587363618262116221088),(2032,631419546256495266526410383522),(2033,11342733336),(2034,51683154124822),(2036,119860593524808),(2037,1384611),(2038,3549684143876860696452596303560710),(2039,77380587593330981109899426),(2040,77380587593332631719747760),(2041,8892407130847169839230),(2042,328780366661976081),(2043,8892267488468502978696),(2044,5192893616968946859784893688610984),(2045,71335183677961894102442152),(2046,752156666665181192),(2050,1153061709319626935),(2051,69825095983126),(2052,30830043577577798159613956),(2053,11274616856),(2055,270245118056177705),(2056,328789163828887559),(2058,1130507972356915350),(2060,508967235126427693),(2061,238718270792957957),(2066,633902376145377837557194760230),(2067,124809201172684),(2071,29139474219027),(2075,1067408640581115924),(2076,9150125515057358118932),(2082,100059115102229),(2083,68010268698602297288294545),(2086,9076870067984973611171),(2087,2039836),(2088,1080925489729904665),(2089,9445881522749001294007),(2090,2693463348083981262873),(2091,16711942240),(2092,684626314707345432),(2093,2292174759331785761493245459988488),(2094,3578997142212260896793),(2095,16711483432),(2096,100062067957785),(2097,819708460173262856),(2098,1148557008704340130),(2099,9150269673680505577513),(2102,9445818437715709255840),(2103,633901772789628505770020831377),(2104,54432134520902),(2105,17047036030),(2110,17046904958),(2111,17046683672),(2113,1116971880478351369),(2114,1126035161941237938),(2115,1126035160598937763),(2116,515044718053547153251739172996),(2118,66498668594120055833378948),(2119,626469297182814283415147675800),(2121,77380587633862830148223186),(2122,33853833920188962692194320),(2123,76771438561924826987307033),(2126,887268506998317097),(2127,15033639008),(2128,123157584019480),(2131,5192923329041194539364670300881056),(2132,77380661420846272550281435),(2135,1139533865859792992),(2138,328778717394550801),(2141,1076482913400971337),(2145,1148541614803255449),(2146,68914380014677658823893016)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2742652 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c6c3d684c301c9 0x134423045a7904e 0x13ec268853e8f73 0x119c067845e8a7f) (w 0x24ae2829046819f 0x41c24a3c3cd0bb1 0x11024a9cca307da 0x14f41d983b9112a)) (q (w 0x2656269854102ea 0x26760938c750735 0xa7c023806f1db9 0x4924dac1230252) (w 0x56c03c89b981ea 0x201c15b80971132 0xc7c4da8161119e 0xb8c113820902ee))) (q (q (w 0x1b0c48784bb05da 0x22d422680df0d8e 0x21e44738851105a 0x356401384d30d3a) (w 0x265424684d30d3a 0x19ca18fc9950932 0xac24e1c18b031a 0xc2c36549c580c2)) (q (w 0x2dd47ef45e78bce 0x12344ca49c7812e 0x3c7a4ebc70b09ee 0x9c43c49e389f2) (w 0x24bc27d831e93e7 0xc7e4eb870b0576 0x3eca196c24d0659 0x11044e389d79546)))) (q (q (q (w 0x25bc05484e10a86 0x25dc018891d1976 0xaec199888912b2 0x5dc4f183b30772) (w 0x46439c86c70606 0x1c2c34e84d307f2 0x229a181c1cf063e 0xc0e18182bb056e)) (q (w 0x1c2c41d8ba70129 0xc7c01383030576 0xacc39c8030812b 0x275a181c2b70063) (w 0x2a427085430806 0x24744ac896f12ee 0xc94802886b092e 0x1b1c361830b211e))) (q (q (w 0x1ce401384d91976 0x1c2c04a83030566 0x334c85385b08607 0x3a4c53982bb0676) (w 0xadc04a830b0d7a 0x136438582b30cce 0xcb440a431f8cd2 0x25bc192906f068a)) (q (w 0x17b44ac8977123a 0xc7c36585671af6 0x1ce434d802709b2 0xc4181870b0566) (w 0xaec4444031856e 0xaec4dd4303804e 0xc0c0188519004e 0xc0e6c388508063))))) (q (q (q (q (w 0x123444280f31695 0xc0c492431f8896 0xc0e45a882d1132 0xcb600e831f10f1) (w 0xfe6385848d1b29 0xc0a2f6c0df10a1 0xc0e38584d907f2 0x1e4546822f03b9)) (q (w 0xacc18143f9832e 0x393c6ae43038062 0x22146a184fd11de 0x1af6342844b091a) (w 0x103c218860b100d 0x57c7be8543125a 0x136448780790252 0x22d42f685051132))) (q (q (w 0x25435e882d0576 0x19a410f49c78e16 0x17ac3618b190cce 0x1af44e38cd31866) (w 0xacc196830309b2 0xadc01880950e16 0x256203864a8063 0x87e2b78221040d)) (q (w 0x225a052c0a52029 0xc0e0948a711446 0x422196c7570ff9 0xae401841098d0a) (w 0xff400d838a8063 0xf041a883be8d7b 0x10dc718801b003e 0x2e146b08440938f)))) (q (q (q (w 0x150443584f7138e 0x5ec38584d91ca6 0x13f468f4441892a 0x265627b899493af) (w 0x280627585ff0dad 0x365a23dc47b0719 0xd42502c6190702 0x390251cc117021e)) (q (w 0x48a52ac5d10b92 0x1642012c127004a 0x295e33b854f0b3e 0x18677d80611cf5) (w 0x334c533c4d708bd 0x29fe17b900e94e7 0x1612540c6711a49 0x2fbc09380490096))) (q (q (w 0x275c4e38b00951b 0x275e2648802938f 0x2df2305c4250c15 0x167c2b8441d883a) (w 0x1ad4349837a9547 0x2792556c4c9176a 0x14247a74ab78baa 0x9c45a4abb8a1e)) (q (w 0x2c0622589c29597 0x29ee33a86ed14f5 0x2c661b890250b0d 0x377a580c69b1601) (w 0x2cae0c681890032 0x2cce22284a108dd 0x20721e3c3cb078d 0x395259ac5c90c5e)))))) (q (q (q (q (q (w 0x26fc2784b49879e 0x2d3e3509086937f 0x15be0c681870add 0x2c025b3cca3193d) (w 0x19f44e14b018cfa 0x1bbc58e4b738d1e 0x177c2b946ef8d36 0x27925bec18d030e)) (q (w 0xbe44014b8187e2 0x184c1c5848a970b 0x19f437286e70cd2 0x2e361fe838a9717) (w 0x745cfc2b90fdd 0x2e9640f80190026 0x2e9e0c4818b1775 0x16cc2fb8bd50ae5))) (q (q (w 0x22043418b2b0b36 0x2f041b5837106b2 0xadc3f987d31492 0x6240c386270572) (w 0x4c43c8421031a 0x2e9c15d8019003a 0x4c00e87ef0636 0xbe45b44b2b8032)) (q (w 0x4845948bfe974f 0x334c2b94b2981aa 0x2ea631886190b8e 0x2d3e1dc83b3169d) (w 0x6340c385f71751 0x210e17c88429753 0x21d25d6c4bf18fd 0xaec3f74b2b9656)))) (q (q (q (w 0x6400e80131773 0x2efe0bb8b069777 0x15025e2c481171a 0x13442a04bc987aa) (w 0x2f4634287ee979b 0x1c8422284ed1b79 0x38406f80d9099a 0x8d41a54bd58f96)) (q (w 0x76c1cc8b511c56 0x2f0403c862f0c52 0x38fc3e982b90fe6 0x173c44182010c4e) (w 0x61c2b9884d06b2 0x22343f785c7031a 0x2eec48280271116 0x220e00c801d0026))) (q (q (w 0x220c5ebc2b70b61 0x21fc2e3856f0fde 0x1a443138b0b0d66 0x2414013888b111a) (w 0x6400e80131776 0x222c34f88731086 0x4c5dd8905004e 0x2b62421c019003a)) (q (w 0x3aac0518a4b0c5a 0x3fac6c987d301ea 0x62c5d283710fde 0x1a7c43988710312) (w 0x2eec48280271116 0x210c009801d0032 0x21fc5a78ba890e3 0xf0243fc6310b92))))) (q (q (q (q (w 0x27f2441c4d709a2 0x270a4fec6ff02ee 0x151435a84550d1e 0x27f425e88830a06) (w 0x9c44582f90dfe 0xff431d445582ee 0x21fa31dc18d0312 0x18ec1c4859b0bee)) (q (w 0x220433d8455081e 0x624401884d10e2 0x21cc595887b031a 0x9c44584690d3e) (w 0x740098bbb120a 0x2f120c6c8430032 0x115637f84ff0cfa 0x1a1408a831b0561))) (q (q (w 0x2a8415b88648c77 0x7400c80130fde 0x62c31d87ee8d3f 0x4c0c687e90312) (w 0x1fba0c6c019003a 0xd4c421c48b022a 0x21c60c6886586aa 0x21fe24a810513e9)) (q (w 0x2132441c4911b61 0xd4c24584e1142a 0x1ac24e1c18d06aa 0x123472449f58b9e) (w 0x2d3e08284869657 0x28724d2c4691349 0x148c0c6835506a2 0x21fc7248fe90842)))) (q (q (q (w 0xec41de83b706a6 0x28762708491031a 0x28745d4c4910905 0x26960c68353134a) (w 0x3da23ebc18d0fad 0x1e7c1bf4a1d82c6 0xd842e387951dd6 0x3f3c0c7802f0ae6)) (q (w 0x270c291811b0796 0x122c15984e110e6 0x1f441ab80f5009e 0x11a41aa835306a2) (w 0x1fcc03c8553031a 0x2eee3f7884d0842 0x45425e8cbf0915 0x2eec09281271652))) (q (q (w 0x10845248b710fde 0x2f440c6835506a6 0x26943f9884d00f2 0x2f1624684629777) (w 0x14042454bdd81aa 0x39245ee812501ea 0x21343e980791776 0xd541a983510b42)) (q (w 0x6341d883bd076e 0x15dc5e889a50fe6 0x16441228622934b 0x123c2314bbb8b2e) (w 0x269415d85b297bb 0xedc3668bd11776 0x189c1ab818d06a6 0x210a4d2c7ef056e))))))) (q (q (q (q (q (q (w 0xd541a98b0309c2 0x1fc42fc8bd1031a 0xc43f74843934a 0x210e42187d917c3) (w 0x21960c68bd110c9 0x1d845bb82570c6d 0xadc3c587910fa6 0x17e41a387d1047a)) (q (w 0xb743f78adf0d2e 0x138453b8adf046a 0xef44218e4910ca 0x1fc40c683b1076e) (w 0x123422f423d934a 0xd4c2488b4e85bb 0x28744e1484386aa 0xefc72487ef022a))) (q (q (w 0xd44270897f0fb2 0x1fcc1d883bd076e 0x63411e8bd11086 0x1f6a11ecbd110e2) (w 0x2132421c23d0a26 0x6341aa83511b3e 0x122c07a812301aa 0x6341aa83531086)) (q (w 0x219611e87db0cfa 0x21940b1818d0041 0xec41de83b71106 0xd541a988430902) (w 0x8f43ed867d031a 0xedc1d884811656 0xd541a98843077a 0x8f43ed867d031a)))) (q (q (q (w 0x8f606a8b108043 0x3ea2421c5c911c9 0xad43f7486589c6 0x21c610c8b30856b) (w 0xad423182cb01e5 0x6341a88355092e 0x12f4345845e9107 0x1fc433b8bbb0a46)) (q (w 0x189c3ed809d09d2 0xd541a9835106ae 0x392421080211866 0xef41d883b71106) (w 0x21ca345c7d7031a 0xb243e982b503d2 0x119425e8b6e83d3 0x6341aa835103d2))) (q (q (w 0x1f4c15a8873032e 0x3b120f4c5c90592 0x29243f949a58936 0x1fc41b889a51387) (w 0x7a46088a270b3e 0xd441ab86270d4e 0x30cc4418e4906aa 0xb243e987d70042)) (q (w 0x6341de83b70762 0xa4415f89c283d3 0xdc41948a7b0406 0x3cc4339859f0fe2) (w 0x7a43ec81650d36 0x220c724868b0cea 0x189c15a82c90fa6 0x30cc1aa835106ae))))) (q (q (q (q (w 0xef41d883b70042 0x2a420f4c7d7031a 0x200c15ac2f901be 0x17e46fe42bf897a) (w 0xafe15f908c8653 0xbcc17d8fa313c9 0x1fba345c4cb0986 0x26963e98883856e)) (q (w 0x1fbc15982bf10e5 0x9c3ec835506a2 0xec41db80211866 0x7a4482818d077a) (w 0x16d423742bf8fe6 0x130c7b449c3888a 0x2c845c28872943b 0x138c2914a7b8932))) (q (q (w 0x29ec7248b118842 0xd443498a1d0d6a 0x30cc01387d906aa 0xef41d883b70042) (w 0x1f5c0f48905031a 0x38840eb4a1d857e 0xb4c3e9837b04a2 0x3ad43f8865d0b42)) (q (w 0x63c40e837108d6 0x398c51385730f32 0x30442e385cf09ce 0x2acc35a86b10a46) (w 0xd1c3e883570c4e 0x30cc01387d906a2 0xef41d883b70042 0x28740f48905031a)))) (q (q (q (w 0x3da23e9c7d70842 0x9c3ec87d30992 0xec41db80211866 0x7a4482818d077a) (w 0x392424c845e8fa7 0xedc15f83550fa6 0x6341a883bd0762 0x12f45c286b48faf)) (q (w 0x126459088730fae 0xd541a887d31c92 0x8461980270fb2 0x6341de83b1076e) (w 0x1f4e15f81e9120a 0x17246088e910ae5 0x200c17c86b90b8e 0x9c3ec835106ae))) (q (q (w 0xec41db80211866 0x7a4482818d077a 0x137a3ebc7d30caa 0x2c8407784650932) (w 0xd541a887d710e6 0x7a44828027057e 0xec41db80211866 0x28b4077c18d077a)) (q (w 0x351c0c6835106aa 0x12f435680a710e6 0xafc3e9865501de 0x7a448280270fb2) (w 0xec41aa80211866 0x6341de8351076e 0x29e27b8d2e8043 0x11ca077c17b1391)))))) (q (q (q (q (q (w 0xbec35941e98ca6 0x3a8215fc76b06f6 0x1aca3e9c7130876 0x95617d82551e4a) (w 0x2cb472e868b1615 0x1c62345c5c90d22 0x37ec23147d781b2 0x284450549c99a4a)) (q (w 0x125c6918ad0943b 0x1bc0338642945b 0x29ee0b188628c87 0x14a2568c0f51511) (w 0x2cae20c8b21898a 0x25723dfc3810f7d 0x88c6f34b319886 0x238210cc1f90432))) (q (q (w 0xbe41514b4f8576 0x63c4318bbb81be 0x2f9617c886297a3 0x24825f7c0df1d6d) (w 0x2d3c4bb4bf3a12e 0x2fd60b68818969f 0x32325fbc50b1ae5 0xfc5ee4bf9821a)) (q (w 0x2f3a5eec44b0086 0x13f427b8cd314ce 0x2f944634a678896 0x2a8415b88aa97cb) (w 0x218c018894302c6 0x23841518be512f2 0x63c41f82a9118e 0x1af2154c0d51242)))) (q (q (q (w 0x15042a284d109ae 0xaa683e82a897cb 0x2141a0821f0165 0x4c42a282c70586) (w 0x1af41c1840902f6 0x13442418c8b19a6 0x3494230888d14ce 0x382c2b585651392)) (q (w 0x112c24884630086 0x108c5fa421f8552 0x12f4098815f0a52 0x118c0218e0b08c2) (w 0xaa4490844b0922 0x3162161c21f1286 0x1924241840b095e 0x9344b9840f06d6))) (q (q (w 0x7745b8839d0732 0x3494230818f1156 0x382c2b583591392 0x112c24884630086) (w 0x87c4a182a91242 0x2062163c2c300c6 0xd641638083181e 0x2484225849108c6)) (q (w 0x18c10f89430552 0x101466940838586 0x112c6458487095e 0x102c240421f8d02) (w 0x25ca161c6810b22 0x10c5fc42c7942a 0xe0e154844b08c6 0x15963138c210c91))))) (q (q (q (q (w 0x2fd6203840b0905 0x300e40c84330ac9 0x2ebe1cb8baf0a45 0x395c04880530161) (w 0x12bc0fc82690492 0x15945fa8c590c4a 0x2ebc207842112e6 0x20fc4908c951032)) (q (w 0x15ac1ac8d250106 0xe0c10f89c9097a 0x112c23184610086 0x2382029c88d0552) (w 0x299c58d89c98d0a 0x14e1c180531286 0x9a412480632111 0xdac374839903f2))) (q (q (w 0x9244e4848a8493 0x1bc05c871a8493 0x1eb41cc87db00ce 0x122c24f836b070e) (w 0x159412486811fe6 0x325c6d3840f12e6 0x58c2648529147a 0x2064485896b10c6)) (q (w 0x9264a18979192a 0x106424f80b91c95 0x1f6c033806f0822 0xe1c1cc839718b2) (w 0x1a04245836b0702 0x10c1ac890b12d6 0x10c1ac824884d3 0x14c24683630ad6)))) (q (q (q (w 0x112c4908083107e 0x122c5f189ae8493 0xd645b8839906d6 0x12344a184590ad6) (w 0x1a9c225892100a6 0x127c7c042498492 0x161c62c822d0376 0x19242fb84070dd2)) (q (w 0x108420c897304f6 0xdac1cb840f0822 0x25ac47086850916 0x22ac4ae83591216) (w 0x15ac124807900ce 0x9a41ac8c951032 0x14c246894306c6 0x112c4908083107e))) (q (q (w 0x9262058c028377 0x926124850b18b1 0x15ac1248a7b058d 0x250c2708359192a) (w 0x20c41f89210376 0x6ee0298363091a 0x3c3a069c66b01a5 0x25e435c886305f2)) (q (w 0x2ffc25e85c70bbe 0x49a124c1bb0552 0x36a4134c067009a 0x8dc30487ed0ebe) (w 0x122c1b585850b02 0x29ec29284e10752 0x189c25e844b039e 0xc9419c82188707)))))))) (q (q (q (q (q (q (q (w 0x7640d988e11afa 0x25741c188ab00f2 0x3cb4330866f0a92 0x63c44682490ada) (w 0x6ec1548bff1242 0x20fc029848d1286 0x29ec29442198106 0x12f410c89730842)) (q (w 0x248415481bb17fe 0x12344a18083107e 0x29ec41f41bb80a6 0x14c24689430106) (w 0xb405d89608433 0x2a846f78399024e 0x122c455836b00f2 0x10644b984e10b56))) (q (q (w 0x242c2948a3d0a4a 0x24842a9844b031e 0x12344a18083107e 0x15a45ff84bd00a6) (w 0x272410c82a90376 0xaa603c899c8493 0x22ac210833989c2 0x16742d08973058e)) (q (w 0xb1c124895c858f 0x112c0dd82191392 0x250c041883f1242 0x2382029c053091a) (w 0x320a029c053022a 0xfc231405d80ba 0x2b920ddc0430107 0x2fe210cc6810702)))) (q (q (q (w 0x6ee225848d0376 0x218c2488cf1107d 0x3d422588c708c6 0xfc02181bb1286) (w 0xb1e002883e8493 0x9241c1c4691486 0x6ec4a188ab0086 0x382c16381b08493)) (q (w 0x11a40dd89430492 0x124462741bb9156 0xa4c00284a5107e 0x22ac22584690362) (w 0x10c6c1424980a6 0x2fcc41f42c7807e 0x10c1c188c7058e 0x92602988ab0492))) (q (q (w 0x20e246844b0105 0x2f3c3ed84fd1a61 0x118c26b84d101d6 0x112c04181b108be) (w 0x322c5984083891a 0x25440c78501111a 0x20c0218359091a 0x14c0dd82491286)) (q (w 0x14e22587b88087 0x20e0588151016d 0x10a058c4d71f69 0x31b44ce4043a0e6) (w 0x2402075c391071e 0x2f444bc41518a9e 0xacc4638933004e 0x3212021c043169e))))) (q (q (q (q (w 0x10c47041b1889e 0xbec2e886b88087 0x10e021907e8377 0x9263d685a7185d) (w 0x31da163c3c506c1 0xe0e2258b4b110a 0x35ca1c8c70b1b29 0x153c55143a989ee)) (q (w 0x159638789fe894b 0x368a2b4c6510d55 0x12ea2b5c5a90e02 0xea427b80cb0cbe) (w 0xa8a029c44b00a6 0x295a106c20f041a 0x16362a78e470b1a 0x1cca2d4c5011cad))) (q (q (w 0x14c07946ab8df6 0x12342308ced18ee 0x208a029c45109a2 0xbb439544519d6e) (w 0xffc1ea8f4e8dd3 0x13447a747b9895e 0x10dc2188f4e9033 0x258626b8f4e9203)) (q (w 0x40443949af89fa 0x137422f49c9820e 0x3f2c2848cd31e9e 0x2314376867519c2) (w 0x21a468e844b091e 0xe042d64a43918a 0x166426a8f4f1312 0x31ac4c1833312ca)))) (q (q (q (w 0x1bb44ff88690592 0x290c225848f118a 0x3d3c26e90928b33 0x16646708fcb0a12) (w 0x19d4247844b1486 0x166646286ed0d36 0x22d409582bd1159 0x22b2095c8c50b32)) (q (w 0x34747e54599865e 0x19d48298d8a93ff 0x3f2c5064a438dda 0x25942f5832719c2) (w 0x4ac4568a431352 0x19d436688690d0e 0x211a095c8c50dda 0x12f441187178e2e))) (q (q (w 0x15ac152849b12cb 0x13a404e88c10e02 0x23140b2812b118e 0xc1445d42a59166) (w 0xa9616488c5054a 0x3202182c4391fe1 0x2fa424049a98702 0x31b4225848f0cf2)) (q (w 0x22cc03c88c10842 0xa9445a82c9111e 0x290e00780f2941b 0x3484662838b18be) (w 0x112c2478679090e 0x299e08a88ac94af 0x15ac44a8ad114ad 0x123c50687011a52)))))) (q (q (q (q (q (w 0x22cc462811902c6 0xb2444782a5116a 0xb2c41142a5908e 0x10d47a742a5854a) (w 0x198c45b456b885e 0x198e2a988c5054a 0x1502380c4930721 0x230405484e1067a)) (q (w 0x125c26c8efd0ace 0x22cc09588c7116a 0xa9445b88c50e06 0x3482054c6631172) (w 0x26542258d430706 0x22e405486790926 0xb2c46287030cc6 0x1c02054c2a5116e))) (q (q (w 0x1ce445a8493157e 0xb2c38180a91176 0x2a646282a5116e 0x15042a384f70ad5) (w 0x4ac58489608257 0x1ff2095c12b09a2 0x103c212854502fa 0xcf621d8bbe854b)) (q (w 0x22e445d8b5b167d 0x124e6fe88b28707 0x22cc2b3cab90ff9 0x15fc2fa840f0876) (w 0x2c41c184930bee 0x152c2348acb111e 0x270a1c1c8bb1172 0x1c6c32287ad0b8e)))) (q (q (q (w 0x3b1c2fb8603081e 0x37e42ea8dff1496 0x126441188b316b6 0x22ec2a588bd115e) (w 0x223c45c8edf0706 0x11a456588c51176 0x198e2e48c888707 0x223c45c83831182)) (q (w 0x11a456588c51176 0x18c425e8d788707 0x2cd40514a0d965a 0x126441188b316b6) (w 0x1ff252bc8bb115e 0x134431b890104b6 0x295c2a28541081e 0x13bc3d68799141a))) (q (q (w 0x23e45918e2b09c2 0x22f445788c116be 0x2b2c46288bb0d22 0x2d6c2b34a0d88d2) (w 0x159e207843b1166 0x3fec2a485f70925 0x150a249c64f0c8a 0x178459684bd1332)) (q (w 0x28342b384930b8e 0x223c0bb83830aa6 0x11a456588c51176 0x150a1c1cfd91186) (w 0x2c541c144939b7e 0x191621288b28707 0x94459a81ff0625 0x154c4598b5b0146))))) (q (q (q (q (w 0x1e443d6879916a2 0x38ac59184ef075a 0x1a4445d88f9117a 0x22bc2348acb118a) (w 0x223c33188b90f4a 0x1c4c4608b5f162a 0x11a456588c50706 0x28e7ec88c31176)) (q (w 0x2942095c48d0255 0x33720ffc675164a 0x95c31c43838d26 0x266621086308f4b) (w 0x3fba506c5f71605 0x3f52133c267169a 0x15d46978d210bc2 0x27240d788731f62))) (q (q (w 0x118c06780ed01d2 0x3d3a067c44b0922 0x12d43394a5794e6 0x33606480cd090a) (w 0x12c410f80d10ce5 0x112c066846108c6 0x1efa066c54f0d02 0x1784796421f8d02)) (q (w 0x34c25d47bf99a6 0x1164669850b026a 0x1ac2069c44b08b6 0x23142e38691155e) (w 0x3f8222dc9ab0ada 0x33b47b74a6394c6 0x13441d480a708c2 0x1a04225821914ae)))) (q (q (q (w 0x29ce00880cc814f 0x19cc31182030521 0x12d455d859b19d2 0x112c69c8d2f070e) (w 0x40a101c3b30d02 0x208c6ab88b302c6 0x354076803f108e 0x80c439836708c6)) (q (w 0x153c225886914e6 0x121a081c0a7116e 0x21cc07983871392 0x58c55042038d02) (w 0x22cc10180e91046 0x15cc2d0803f111e 0x3541f088470ada 0x3d3c6698d2508be))) (q (q (w 0x22dc2a7844b0206 0x1a0422589a9014e 0x2dc47d280ea8207 0x112c44780791492) (w 0x22cc24888230d02 0x2304081848d116e 0x102c289862281d7 0x11dc2cb8591037e)) (q (w 0x80e2d0854f0d02 0xa3c1e18a0f1e9d 0x164c3ca8a5f103a 0x1bc03385f70e2a) (w 0x154c457839b0c62 0xdac05c88c10842 0x15b42e38d57034e 0x1a04245838101a6))))))) (q (q (q (q (q (q (w 0x22dc101810d0896 0x22cc2488823091a 0x40c7308add10e6 0x2e607585a10a9e) (w 0x116c069c10d01a5 0x15dc2a9848d116e 0x298c463821f0c4e 0x2b74439844b0d02)) (q (w 0x2e42ce8f511cc2 0x116a075c8690a9e 0x29c06688b719a6 0x189c2bb855301d6) (w 0x1a0453188c7043e 0x398456e88730896 0x153c05c859d1ea2 0x334c23140a790d2))) (q (q (w 0x112c24880e9019a 0x34e0698a7281d7 0x6bc2f085711e9e 0x87c2a78869040e) (w 0x4405380b90b3a 0x15b40698cd28207 0x153c43481030bc6 0x34e05c859d043e)) (q (w 0x1e40ec8a610731 0x3bec0d988b306d6 0x15dc2a988c71e5e 0x40e2ce86270a9e) (w 0x12f401fc03f08c9 0x171c2f18b2d035e 0x26ac7968571118a 0x189c2a785770aa6)))) (q (q (q (w 0x72445642038b3a 0xd9c4398387165e 0x40c069844b0406 0x34e05c80a7111e) (w 0x27240758c790779 0x112c434836719a6 0x178c06740eb8d02 0x3aa067c59d1e5a)) (q (w 0x34c41180cf0922 0x2e42ce821f014e 0x32ac6b4838a814f 0x33e08688728173) (w 0x120c4348a391159 0x1e41ac839906d6 0x454342848a81a7 0x40e033871a81d7))) (q (q (w 0xa3e4ce820780de 0x78c1cd859516b5 0xff4459808503ce 0x103c4808f4f0802) (w 0x134403180170022 0x3fc098846107aa 0x3a4227801102e2 0x3fe2258dda810b)) (q (w 0x2b2c3dc83fd1cf9 0x22dc67788230922 0x12f420784d9108e 0xe220b8cd8b1596) (w 0x10f20f1cefb00c2 0xc6c456440b98a2 0x1ff485a80f502b6 0x211c7a789010806))))) (q (q (q (q (w 0xf543dc853909a2 0xf5420588b31046 0xf5440c440382e2 0x156c30588b888b7) (w 0x1dc0ee8b130c72 0x2304343888f04b6 0x94c12c8ab688ef 0x18e432886930d2a)) (q (w 0xeda12cc5c91566 0x1a0445a808515ba 0x16842ca85910386 0x22bc12c88b90a9e) (w 0xfa42078869117a 0x10c43fe83fd0802 0x116c21887fd08ee 0x230425e840f0a62))) (q (q (w 0x100c4598171118a 0x2160b883d50816 0x2140e1c4d10ad5 0x100e37e8d0284b3) (w 0x208c24881051ae5 0x116e340884702c6 0x3fc3fe8e971045 0x12f420783fd0866)) (q (w 0x1a0412c88b70f72 0x116c29440ff810a 0x12f420780ff1e9e 0x96445b83d50f72) (w 0x137c258840281ff 0x22d429184e9118e 0x1ee425e840f01fe 0x96445b808507aa)))) (q (q (q (w 0x3e94294408582e2 0x55207fc4bd081e 0x120c5c6805f0126 0x2143dc8491020a) (w 0x10cc7a784b302be 0x12f4207852907aa 0x2ea20aac0ff1046 0x55421f83fd020a)) (q (w 0x1ee428c80ff1046 0x14e409540ff87aa 0x3fe07f88b70a6e 0x18da095c9931311) (w 0x2d7c73382ed0d8a 0x100409588c71412 0x14e42688f4f0d7a 0x1ee425e840f0a6e))) (q (q (w 0x22ec07f88c107aa 0x102c0b888c5010a 0x5560b880ff07aa 0x3fc0aa85310815) (w 0x356a07fc17107aa 0x14dc2688f4f0646 0x189c1ea840b07aa 0x3c7c456415582e2)) (q (w 0x1bf46ad8f4f0962 0x1ee40aa88c10646 0x94c717415587aa 0x1ff456f85cf0c6e) (w 0x24044608b5f176a 0x22dc26881c3108e 0x28245968217152a 0x22d40aa88c70d22)))))) (q (q (q (q (q (w 0x231404288bb01fe 0x103c45e88af02e2 0xff40954085897a 0x21407840ff8802) (w 0x19e42478d2c810b 0x5563cc881c8257 0x5c61dc84f71d11 0x3d3a0e1caaf116d)) (q (w 0x99a129c50b0a22 0x19f44ff42598e12 0x5cc04b8c8e84cf 0x19f47e4440b84ca) (w 0x1bcc133443f8de6 0x116e300876884cf 0x87a23bcfa5116d 0x145c36a421f8b3a))) (q (q (w 0x1b441f98396890f 0xdfa1f9c4eb0822 0x12c61cb839d0096 0x12ce27584110a45) (w 0xb443588f891605 0x12d6348897f1412 0x1502048c2250121 0x373a112c545010a)) (q (w 0x2d205fc4a7017e 0x19f461e451782e6 0x14c40ef8c268a63 0x343a298c7090cfa) (w 0x16ac19a4537870e 0x3e9429343359182 0x1ff413e85168a73 0x292420784231182)))) (q (q (q (w 0x2c5444780790736 0x16e02b805b06d6 0x231428bc7091e55 0x164625e88690992) (w 0x178e13e871312a9 0x1af627f86ff0449 0xd4a362c27d016d 0x4ac6998ceb0192)) (q (w 0x138436089648257 0x1ee44d788b68f73 0x44c06747b9895e 0x1ee63dc89d8819f) (w 0x211c67784210669 0x12f43608823118a 0x16c1c543359166 0x19240678bf50906))) (q (q (w 0x22cc45b827b0b56 0x13941188ec080b7 0x2c8c7228e670b9e 0x85c02d88c116be) (w 0xcd45048b2d0b8e 0x3254259888f0ffa 0xd9c45d88b301a6 0x208c45e88af014e)) (q (w 0x21425e83590d82 0x5cc362405b916e 0x1ff401b803d01a7 0x23041ac8c9506d2) (w 0xf645c86911566 0x362c04c8173015d 0xda43fe803d118a 0x21402d88b3192a))))) (q (q (q (q (w 0x1b0441188b7097a 0x112c23083590f72 0x14940b184b4807b 0x112c01e846280b7) (w 0x3394067832c807b 0x2f14459835906ce 0x2acc73388b90622 0x5dc58387131182)) (q (w 0x22ec34886c11046 0x112c5a588c50432 0xcb639786d2815f 0x21426880af1e9d) (w 0x112c230803d097a 0x22b201ec44b1a4a 0x299c057c4850d0a 0x211c0b1852509c2))) (q (q (w 0x112c25e84d7116e 0xc4a19ac6c11046 0x1b5458182391df2 0x12ce3d4878f0d22) (w 0x20a324caaf00b5 0x2854460827b14d6 0x2a8472b888f09c2 0x211c0798163002e)) (q (w 0xf4c1ef8c950ffa 0x22cc22f8ced06b2 0x208c2258869116e 0xebc01e80d50d82) (w 0x5c2d44083866a 0xebc434804101e6 0xcd401e86c108be 0x2c2020c44b0106)))) (q (q (q (w 0x10d474f40838e26 0x22f4457868b1182 0x231442388b9066a 0x112c1d78a57063e) (w 0x10406486c10766 0x57c091427b807a 0x354360882304f6 0x9ee01e804101ea)) (q (w 0x48c18fc6c11f8d 0x10407a827b116e 0xf406a86c11046 0x9ee00b8a428083) (w 0x48c07a844b015d 0x354411884702c6 0x10412986c1007a 0x13dc27e8f4e815f))) (q (q (w 0x26401c8e9e866b 0x58403187fd1202 0x208c091812502be 0x2b222d4c0d50d82) (w 0x1d43fe81750072 0xe620483fd00c6 0x4a40af8a9d05c9 0x120c20488b30072)) (q (w 0x1b0441185a901ea 0xcd401e8f4f01aa 0xe602080af116e 0x22dc01c86c100a5) (w 0x223a01cc847015e 0x22cc0b18aa1162a 0x123445b86c11046 0x106423803d8072))))))))) (q (q (q (q (q (q (q (q (w 0x7042d281a51f1d 0x49c08187ac80a7 0x211c0b180d71736 0x22f445784190822) (w 0xa3c63240af8046 0x58c06b8da70a4e 0x22f445780af108e 0x33c23e80f50896)) (q (w 0x22cc24688b70082 0x2be36088230072 0x1e02067c167132d 0x369c38d810398ca) (w 0x49c033884701ae 0x22f44578fa5004a 0x10445986c11046 0x9601c848d116e))) (q (q (w 0x4d614681351711 0x2cb44628d8b17fd 0x14c44781d90ab6 0xe047a7813510e6) (w 0xb1c4608b3f1176 0x3ac210851b06b2 0x13c456839b0732 0x1e6438d804504d2)) (q (w 0x21a445e88af18ca 0x2ec05780d50896 0x9408d811d1dc2 0x22dc02086c11046) (w 0x11601c88b3091a 0x1c6c0278c5717fd 0x22bc2928781097a 0x123445b88b3117a)))) (q (q (q (w 0x13c7df40538072 0x3194022871b0ffa 0x22f445780dd00a6 0x47477080bb01aa) (w 0x1b0441180250236 0x22cc24688b70082 0x2e62012c8470072 0x1a445da8b2d050e)) (q (w 0x231426e8bfe8083 0x146c1ac83610082 0x13c631839b0732 0x1c6c033812700a6) (w 0x2e6c08187990f56 0x211c0b180d701ba 0x11a445e88af01aa 0x22dc45986c11046))) (q (q (w 0x941e18039091a 0x10613d8bfe804b 0x9642380250079 0x27dc4bf8591158d) (w 0x22f445783110632 0xb340f38304807b 0x16444628ff70e12 0x211c0b9827d0992)) (q (w 0x91480a40459182 0x1794795864b0d86 0x192446240538e12 0x11413e803d00a6) (w 0x1ff443488bd097a 0x138423c8823153e 0x94c1e1848f0d82 0x2304208840f004a))))) (q (q (q (q (w 0x22cc24688b70842 0x1b0441187170072 0x138401c848d116e 0x942708539004a) (w 0x208c01c848d116e 0x123435e40258d82 0x11dc01cc025118e 0xf6360882302be)) (q (w 0x23044c18c6f1739 0x1bcc45981df0616 0x21a426488c5136e 0xf401288c70cfa) (w 0x22ca01ec847097a 0x103c1b5882316b2 0x89429e817d0ffa 0x123427f86ff11de))) (q (q (w 0x94463867d0d82 0x14e37e8bea808b 0x12f4022803d116d 0xb841238a1e807b) (w 0x31a2057c69b0dca 0x112c2478ced0256 0x40e268896081bb 0x3843eb4045808a)) (q (w 0x6961f58952826b 0x77e22284471e0d 0x16542cd854f0b65 0x18b41b581db0366) (w 0x1e40e78bc10732 0x18cc0d98fa083cf 0x3c441f3424583b6 0xa1e2f6882c84a7)))) (q (q (q (w 0x171c3ca89c30ef1 0x63c0178575058e 0x270c3e6428f86b2 0xb1a170cb2d1d5a) (w 0x8542ad89471942 0x15dc30342e5805e 0xcd6014835e8633 0x11d423786571eb1)) (q (w 0xe242028c7086bf 0xd9404683e687d7 0xd960138906811b 0x71457e82470561) (w 0x3e6444342478d06 0x61e4458187031a 0x221a23bc0210fc5 0x29a42a1418d831a))) (q (q (w 0x38ca23cc40f072a 0x1e541b08001005e 0x11f63bd87790eb2 0x133a29cc6a315c5) (w 0xcbc57844cf8d06 0x135c1f3853b1b26 0x1494566882e8a77 0x10425e80a70542)) (q (w 0x19cc140834502be 0x138436d86df0db2 0x14ec24e844b0916 0x724341859b15c2) (w 0x153c2b98d91031e 0xac2020cdab0566 0x10229dc6730dba 0x3f740d788710572)))))) (q (q (q (q (q (w 0x6c1598cd30ae6 0x11dc088854f1b56 0xc9c14584ce8083 0x186c02085ef0412) (w 0x7242a786830b36 0x1060c684770036 0x17bc088ccd30ad9 0x162430d82090b23)) (q (w 0x405415886e30516 0x153c341831d0dfe 0x6340e4801b00be 0x33422d4c4770082) (w 0xaf466984a51a26 0xe1c15985a9093a 0xae4020c4770082 0x16a613d8a80857b))) (q (q (w 0x72415986831aee 0x11dc02f82bd0036 0x34f425242bd8572 0x167c2a78cd30222) (w 0x134426b8f548bcb 0x181e06f8ddc8bdb 0x18b62568f450e35 0x26ca2c6c59f0b19)) (q (w 0x36ca324cb3f1b02 0x38e42928527097e 0x194469386ea8d7b 0xf246e646c38d1e) (w 0x2c0a362c3c7165a 0x23ea36cc97f0472 0x63236dc4d109ae 0x1bcc80246dd96fa)))) (q (q (q (w 0x1c5e37e8d1a8dbf 0xe9a3c0c4d9215d 0x17c23d43a78aee 0x16362bb858c88f7) (w 0x278a3abc1750ead 0x1c0c51647ab8d42 0x3fe28780fe8f73 0xb0a22bc67f08ad)) (q (w 0x199c29c42c38702 0x1f362dc8c2c8a73 0x2d72198c18d0661 0x36481747d79a7e) (w 0x190e03c86428fc7 0x155a1c6c4550719 0x46418144559a7e 0x12ce5ec84b28607))) (q (q (w 0x42a22abc1cf0c15 0x3ab2305c6fb0d42 0xeb240cc2ed0b8e 0x3dc3de8ebb0b7a) (w 0x8ec2c9487181f2 0x8ee33d8667148a 0x1972443c01508ed 0x121a2dec5bd1dfe)) (q (w 0x3bb43f683ad09da 0xafc2668b2c92a7 0x1f141d6869106f6 0x4243f742bf8ef2) (w 0x1ad2084c35306aa 0x1f324aac6930942 0x2be411c862907de 0x25864bf8b030a46))))) (q (q (q (q (w 0x259633e84ff1a5d 0x264e2808bc9160d 0x366a4cbc68511a9 0xf2c4fa49a987e2) (w 0x4fc0a08a089357 0xfbc1f68b02935f 0x276671b85709393 0x19bc1458f530411)) (q (w 0xe9e1d3886093c7 0x161a4fac0271151 0xe624ffc2350472 0x2f32507c39b058e) (w 0x3fc2a24a2d89f6 0x15041ea854481ff 0x28e640888de87ab 0x3d1a521c61b1489))) (q (q (w 0x237a52bc4d109ae 0xe246414a5f8576 0x1bd430681fe94c3 0x1a8428686e483ff) (w 0x298e0ca87228deb 0x1cca1f1c3e30165 0x33c443047338dfa 0x1c8c731833e94cf)) (q (w 0x2682534c1ef0e36 0x40624a810108a6 0x114e09189e70251 0x138c1d68b771641) (w 0x3ab224ac5c309ce 0x12d22e1c5d71462 0x2de42928a090276 0x1b6225ac4e9097e)))) (q (q (q (w 0xc8c02949e789d2 0x2ad43748c2e94d7 0x106421188c10ffa 0x11a445788bd147a) (w 0x14941f68025118e 0x22cc01e831f0a52 0x2304289853087db 0xf443485290842)) (q (w 0x22cc18f8025118e 0x18da18fc3ed118a 0x33021f6c5231676 0x2b2c46287fd155e) (w 0x391445946e981e2 0x58c0734a73849a 0x1c8c39a8b0d1e8a 0x2eb460a863916ee))) (q (q (w 0x2a0645788bd0b92 0x2f0431c818f15e5 0x153c45984211d06 0x138430e8a811172) (w 0x1a8c4c1867b0dd6 0x7f456588c510d2 0x1c8a540c0f1116a 0x2ddc7a28453181a)) (q (w 0x16c30e86390a42 0x17fc25a84e906f6 0x17dc54088c70c02 0x1ba413b888f14e6) (w 0x22d445788bd059e 0x9340788acb118a 0x303453446e99046 0x59c20f80f901ee))))))) (q (q (q (q (q (q (w 0x223c3fe8a591b8a 0x208c37489dd16ea 0x22d445788bd10d2 0x9340788acb118a) (w 0x1ae32b806a883f 0x1ac4456868f1515 0x131420c8397079a 0x22bc45e87e50ef6)) (q (w 0x231c27184e709c2 0x1bf437346e989d2 0x231c27088ad065e 0x223a4eec8c109d2) (w 0x6dc45c82b113c6 0x17dc2c38dff0366 0x2304434822d13ba 0x13a4463867f06e2))) (q (q (w 0x6cc80a8c1a93bb 0x3d427085f70b0e 0x22b433f832f1c1a 0x278e27488c706e2) (w 0x2a2c30488d92029 0xcbc4ee89e30dd2 0x230470688ad01ea 0xdc42348acb118a)) (q (w 0x13a446384e709c2 0x1dec10381528dd3 0x1ba403587e50fce 0x22f427484e709c6) (w 0x208c6fc8371115e 0x2a84290805a80d7 0x1fac016835f0c12 0x1ea466e83990eb6)))) (q (q (q (w 0x106432182370f5a 0x11146d78581034a 0x25ec23a8afb0cae 0x208c45788bd00d6) (w 0x11a456588c506e2 0x395412a8c2a80b7 0x174c5048ead17e2 0x1c6c259835f0736)) (q (w 0x1eb407c875b040e 0x22f436286031316 0x11a456588c5115e 0x160422384450ca6) (w 0xe6a035c65706e2 0x1f9c3bd82070656 0x381a0a9c6090fca 0xa403387190eb2))) (q (q (w 0xfbc5b3839b1496 0x22bc45e806b02a6 0x160411b8447088a 0x1ae32b83710b0a) (w 0x1bec0588f3b0449 0x173c7538dfc844b 0x1ad435c86510d26 0xd7e18f88b68657)) (q (w 0x2a44618acb0062 0x15a2054c8ad118a 0x1ae40cc869315da 0x15a62e48b6f1566) (w 0xdac1c98c170b29 0x1d6634588468dd3 0x7ba3f2caaf0151 0x6640ea8129028e))))) (q (q (q (q (w 0x1a3c1228b0b1566 0x231c7198e250cce 0x1a2c3448683116e 0x1ef460588ad092a) (w 0x22ec45788bd1e8a 0x1a1c31385530b66 0x2ec2e48767039e 0x22cc5508079024e)) (q (w 0x22da0f7c0a901e2 0x9418f88c71bb2 0x49c07a81ef116a 0x22da0f7c8b300f2) (w 0x7ba01cc31f0072 0xe0c2b442459f4a 0x21c423843839566 0x194e32986930d2a))) (q (q (w 0x1c840ed875d0619 0x270c238804f023e 0x2c2c0a28e550946 0x1ddc1f783830ca6) (w 0x22f460a821b0c72 0x187412285c9115e 0x57c01c88b50152 0xc74166430d83de)) (q (w 0x1a3c7124383868a 0x1bfc1c182ed1616 0x3c434383838cf6 0x1a2c77c8b7a87df) (w 0x95c1f788c714de 0x22f4186824d04a2 0x57c45d81cf115e 0x91445b80a903de)))) (q (q (q (w 0x22f43ac430d9046 0x231a1f7c0a9115e 0x73c12683ef0706 0x7bc0af86871176) (w 0x91445b80a901e2 0x1ba417043839046 0x16cc0c982371c22 0x73c2a98e831586)) (q (w 0x86c2fb86870c4e 0xb862e486390eee 0x15a421481611ca9 0x1de43f587b505c2) (w 0x18e461d87770f52 0x91418685b50706 0x7bc0af8039116a 0x172445788bd1046))) (q (q (w 0xe605480f11176 0x13e448040f18d82 0x12640bc898701de 0x198c46384bd0386) (w 0x86a077c0a901e2 0x22ca0e1c5c91dd2 0x1a4c34a8ea706b6 0x1cf445780ef1566)) (q (w 0x70c2e481f10326 0x18e2077c0a901e2 0x3bc3fe825b0c8a 0x392a077c0a90b92) (w 0x3b7c1b88df91386 0x1a3c37f8d8c8327 0xf418f8ab3116e 0xd6c0c988b50cfa)))))) (q (q (q (q (q (w 0x3bc41188af117a 0x66433188c70e7a 0x17ec2fb85c903e2 0x22cc07880a90386) (w 0x2a63868ac0807b 0x3a8a077c0251169 0x231c4d0822501ea 0x3c6012844b091a)) (q (w 0x64e2fb860d1f0d 0x141c0ccc5990dcd 0x3c445a81930df6 0x231c01e88c100f2) (w 0x174c2e18a248327 0x2d6c2a58df91682 0x70e45788bd1176 0x49409389af01cd))) (q (q (w 0x37dc4a987350f7a 0x39e45788bd0d8a 0x254c1d087771d5d 0x1ddc1ce41ef8e46) (w 0x1554596422586b6 0x35c05e8e550cba 0x1874223812509da 0xdcc1ae81ef0f7a)) (q (w 0x254c3488a4b1782 0x39a122c079044a 0xbf2073c38f06ba 0x39545968a090bae) (w 0x49460f80d709da 0x254c3c387bd03de 0x7be45788bd044a 0x305443b8c090ed5)))) (q (q (q (w 0x9140738f2103de 0x1a440e1857712a6 0x146445788bd0326 0x230407888b5044a) (w 0x231a073c079007a 0x10544e487fd19fa 0xfa41b681030736 0x230407888b501ce)) (q (w 0x1aa2073c079007a 0x17dc6ea419386da 0x326439141c394a2 0x188452286ea83df) (w 0x121c3148eac85c3 0x13a43488dd50966 0x1ea43f584c5097e 0x22bc45e8527180e))) (q (q (w 0x12fc27486910aee 0x46439c88c5098a 0x231c7d284e90a4a 0x223c52588b285fb) (w 0x7044c782b0861b 0x11d407a830d0b4a 0x26a44e483110bee 0x2314341897f1606)) (q (w 0xc3627781190e72 0x192c50d849f0ad5 0x31cc50485c7079e 0xc4c16782d11d02) (w 0x2c0c3f685f70f22 0x22f443484870db2 0x23043898691115e 0x22e41ac82028707))))) (q (q (q (q (w 0x15ac1228bc1089a 0x15dc45788bd081e 0x1ce446288b71182 0x25fa101c88f0232) (w 0x80c2a184e10706 0x15dc38981771166 0x1ce446288b71182 0x230418682b70232)) (q (w 0x91638985f48407 0x171c2a7859d1ff1 0x39c3898b2d1172 0x1a4444786b505e6) (w 0x211c08c8739118a 0x1694738824481cf 0x40c30788b301ce 0x80c25e808509ae))) (q (q (w 0x22dc08c87391182 0xb6405e8762810b 0x11b43d685bd024a 0x38ac36988f908d6) (w 0xdac2cd85f71606 0x1a442bb88af117a 0x153c08c8739118a 0x3b5c23e40bd9172)) (q (w 0x39e03c8a5b0d8a 0x79c01787271c25 0x22bc30e8b030bee 0x7642bb80390c4e) (w 0x46439c88c500f2 0x3b9c3a941e79fae 0x49409e89af1c26 0x6cc0f3846d024e)))) (q (q (q (w 0x155c0738373017a 0x223c03c80391172 0x22bc45e83fb056e 0x1ce446286830aee) (w 0x2143138fd70232 0x3bc45988c705fa 0xae44114039918e 0x114201cc039010b)) (q (w 0x22dc24e8c2501aa 0x208c03c88470a0e 0x19a435088b30572 0x183437e80530dc6) (w 0xe4341803d1182 0x230c56582b7111e 0x167422b40bd9fae 0x104c20d828e81cf))) (q (q (w 0x1e45258a5b03b2 0x164c1b581b31166 0x1a0c45788bd1b2e 0x23042a7888f0072) (w 0x2f445c8acb118a 0x3f5c45a88c31046 0x1bfc3d5413d856e 0x3c45b82bd03cf)) (q (w 0xdac1c48a49002e 0x39c46082b7111e 0x80e45988690072 0x334c43986a11555) (w 0x7640c78571150e 0x80c0a881b30392 0x4f430c88b300f2 0x39c2a7888f0d06)))))))) (q (q (q (q (q (w 0x2f445c88690072 0x14ea09ec2b71046 0x21cc146844f0216 0x91601c854f0d06) (w 0x1047a785a9099d 0x109a020c0170072 0x914020850d02e6 0x155c3fe858b0c32)) (q (w 0x39c460813d1166 0x22e47eb88690072 0x10615b888f017a 0x9166698db71e9d) (w 0x211c0a281471541 0x23142e386b10d66 0x1bfc2818198828f 0x15cc1ac8b71116e))) (q (q (w 0x1a845228245028e 0x21cc0c78aab0d1e 0x6cc0e281c903b2 0x153c34180410b36) (w 0x2b2c46088b300f2 0xe407388c31046 0x2f445c8fd710d2 0x51a020c2b7111e)) (q (w 0x1d342b9871f0d2a 0x384c0c7825104ae 0x166c0d981d91586 0x23042a788bd0c32) (w 0xd9c0118079118a 0x19a471241479172 0x6662338465093a 0x3540198ad50251)))) (q (q (q (w 0x1bfc59341998332 0x18cc45b81b30bee 0x664126841f1586 0x3f5c2e383e107ae) (w 0x66641188b300f2 0x1c94167844320b5 0x7640d9853915c6 0x153c2bb818f035a)) (q (w 0x7262648cee835b 0x22dc42382458842 0x6647a786a11c4a 0x51c0d685731aaa) (w 0x1a0c45e804106ce 0x155c3fe80790a9e 0x2b2c46288c11166 0x39c45a88c31046))) (q (q (w 0x22e47eb88690072 0x10615b888f017a 0x29242028205116d 0x1041b585890406) (w 0xadc447813d1166 0x22e407388c11046 0x1064348039017a 0x2f61048a450e49)) (q (w 0xd7a020c2b90081 0x1b04411807901e2 0x22e401e88c11166 0x10415b888f014e) (w 0x3ea01cc039065e 0x25ec39f804d088e 0x106428f83ad15f6 0x1060d283ac807b))))) (q (q (q (q (w 0xdac5ad88ef1169 0x39e33f8a28814f 0x3c62628c470a45 0x16a07dc31f1169) (w 0x22ec7eb88c30572 0x108407d813d8072 0x16a07dc7e50a52 0x1084222803d0232)) (q (w 0x148c4bd898b034a 0xe445d88af117a 0x230c18f88b501f6 0x26ac4c2403d9fae) (w 0x231c33f86c31566 0x147c274813d072e 0x2d6c462803d09c2 0x22f418f88b51596))) (q (q (w 0x3f5c461831b115e 0x1f9407d80391176 0x40c2a1403d9166 0x159c38985070e2e) (w 0xf445b803902ee 0x3a0a02dc2b7111e 0x1ac41a282e5049a 0x150c24984bd05da)) (q (w 0x1ac4bd40fb8d22 0x177452580fb09c2 0x231c2b3862706e2 0xae4411831b00b6) (w 0xc446288bb02ee 0x22dc38982b7111e 0x3f5c4618039007a 0x1ae077805b9166)))) (q (q (q (w 0x13fc37386130089 0x22d403588c7063a 0xf445b871300b6 0x22d424682a4808b) (w 0x3d44478e0d1496 0x195c0d982b1056e 0x17dc33585810b0e 0xc743738f1f014e)) (q (w 0x11445988c10cfe 0xf445b80391176 0x22d45eb80a280b7 0x22dc01c8045004a) (w 0x16a012cfd7007a 0x9446385070dfe 0x96042803d116e 0xe6014802f03b9))) (q (q (w 0x78a01ec5d10f49 0x139c29140458e2e 0xdac477405b882e 0x9601288ac80d7) (w 0x27a042c4091da1 0x2b41ec843d07fe 0x1f6049807d016a 0x9204fc5031609)) (w 0x137461940a38602 0x29e36f8f15095e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,8412530502476195242009),(4,56631425687559),(6,1805979735667294212),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,80273342496881),(18,1474612),(19,16979533911),(24,16980385975),(28,37936372719621),(30,563012081197359145),(31,990907379897114757),(32,1010191112391524742975638306882),(33,17047003262),(34,1148550411634647254),(41,1148550411634589886),(42,436900845800628241),(45,508960090381541455),(46,609136625549358428175966994583),(48,1148550411634647175),(53,1108009218291195975),(61,9334863232799689334808),(62,72543814110944277977768071),(65,1085491219751608480),(66,15436669071),(70,8707854109071897665669),(72,112162870763652),(74,77380144848943670346965168),(77,2039880),(78,4685981958111478079561),(79,77380661380305078804144288),(80,9445746397716005126289),(81,103915527094324),(82,75867696095160893629923471),(83,9408979009807993725014),(84,1121531563320606945),(87,77380661434359819607441570),(88,9445818456959042035872),(92,631423777459952433327488295118),(94,631419243840500862888850063522),(95,262472003489930288054682533909),(102,571997517233665424536315781252),(103,436889297707253777),(105,1085481869137510536),(110,1121518367771648162),(114,1033125766064871882756),(115,631416522429119541329473060934),(117,999917328870719671),(120,563017030140936269),(127,633902377437149884406499500192),(128,1148541614467260563),(132,65289927088808932613865604),(136,8707908163813708087502),(149,9187478466033005797508),(151,17046528094),(154,14499438108649850052614),(165,56631627227183),(166,115461875015701),(168,8560329707622524969126),(169,1405099412452998438134860474997095350292127762),(170,14647165198473687015494),(178,139103523110999),(184,1121522766153736407),(191,170161456337575601869779096912309474443270),(192,68725651152941),(193,70126220951341721758015622),(194,37782953708079925550268453),(195,127008962273404),(198,1966243),(201,436896997912944648),(205,1044961022799651021),(207,1044961022799544429),(208,10773348923201055662084),(209,10773348927599370608644),(210,56630687965263),(215,810742502202318980),(216,118760410620051),(221,563012082002665501),(222,1324114368627269638),(225,616564265785070670788873166935),(227,887284450722586697),(228,563003285104205849),(229,819750800968704134),(230,1035923583082487942),(239,153825243883983492761725020421144304754694),(240,283753167957860360),(241,9408924972111030304974),(243,140202833830071),(244,67625804152854),(247,1012661248965539572982898376708),(248,59380540940324),(251,1806001728584532012),(255,77078208564476386293039201),(259,14647043593583743614985),(260,102266259734690),(262,29140346839060),(265,37480611401557445557133340),(268,8523409190731657134287),(269,563012083211083824),(270,9445881513949015679129),(271,1085494519158989007),(274,563005483926495240),(276,1157564203730337832),(285,631425288912419899384035377314),(286,118760409899029),(287,1148557008704381090),(290,4612194978516493901849),(291,70126220964835477874401430),(292,4415717708106377011541859512675432844937445380),(293,8781505959783715618961),(297,4787215711312213236697871265726632),(298,37783433071195672006500360),(300,1139543212245262498),(307,9408979014206107541666),(308,328784215422476295),(314,77380587593332631719485585),(317,98966248267911),(319,549493036447842323),(323,963853888912793621),(328,837769598330101906),(330,756666866315436072),(340,4990022472863264430258460295430169),(342,88859811116179601865359365),(343,11274715176),(346,563000534513197081),(351,172884213875445636268416117091897860112430),(352,594257162724064806676216750104),(353,70126220951342823417462991),(355,1459221260285812740),(365,508963389318750249),(366,1013430876867543236),(367,572019282331623504),(368,42374132432687432042625728914939805858),(370,504463087085592613),(371,1108009767241474203),(372,563017031214342189),(385,756683904383131668),(386,77380587593332631518183569),(391,138551150149807),(394,12819202210),(396,20937612818534210775861838628795260994),(400,139104932913239),(402,105015642783906),(403,1148522920622260386),(404,4685981958111545188425),(405,20771479601467979749581632342684287020),(406,4686022494356817854511),(408,77380661375799826956157078),(410,1459208065542299657),(412,4990005140187314409279372042436633),(414,9445818456959042117777),(415,1010193228122421062063626649629),(419,80273342496835),(420,123314603001751481291939888),(421,262470492369517729969126883367),(424,887298196832829572),(425,896305396087570564),(426,950348591616016516),(427,124804368744580),(432,1459221259950268420),(434,68177841807427),(436,125358017388676),(444,463922444504342535),(445,309519165997544756919495245870),(446,454903698095841285),(447,12027736550504854511622),(450,633902377990552206066352316566),(452,117661570228358),(453,126457663250566),(454,77077507516135193789915270),(456,1139536065151566004),(467,558512881160347676),(468,9076811514592278274198),(470,15053020595190753755202),(472,923326993851793540),(474,1148557008704086178),(475,932334193106534532),(477,549711271242537766875483488391),(478,986377388634980484),(479,139103322169540),(480,119860593524899),(483,51132458672198),(488,4169419074803425943564),(490,9445746397715736666272),(497,66800826302577616448790670),(501,77078245480472634096861318),(502,5172633493306766826251792895574064),(505,4686022487208381456452),(506,38387453479846891496267846),(508,3726571094802340061209),(509,572019280922140745),(513,1148555360108077278),(517,936860885364105361),(518,72240992499850645983035528),(526,508967237811183693),(533,2150158270771006118228082464849936),(543,77078356178959722744570018),(544,139103322169497),(548,1751949738842415122),(553,123615875086324776118198292),(554,279806489139381418888288976900),(557,122106193763040056773656620),(558,584376917884796147473245946020),(571,131951194325124),(572,5192853998656005970490258956165140),(573,126458401448087),(575,876630),(577,999917878962077846),(579,110621398517234025747955790),(580,125351506649129),(585,633893310382759229058416877628),(586,1010196855158174857030407831584),(594,1121523316177797284),(597,2662705),(598,184665178854596613),(600,98531217821736868141146180),(602,38388006936217796607664180),(603,9408956502255955804280),(604,139105066508434),(608,572019281995980887),(611,1301576577401798660),(615,1040435979809603719),(633,311992929976338370547801489474),(634,463924644199129120),(651,1139543211641258146),(664,9408979020803647135906),(667,8523368657784918950023),(671,1013430327178821792),(678,213861857525859),(680,15436906723),(683,74962256284648831390654481),(690,136905372795095),(695,129757943210147),(710,1121527164602982526),(711,131948576776265),(712,70126147164367627486863533),(714,1071984270166769830),(723,20771337599837721755763337266649415684),(724,7969916776734197481607),(727,8227819876156455968841),(730,68726725271643),(733,7181492294),(734,2474706541639984282934696663859250),(735,68726724976693),(736,20771378196846996932004104412875571244),(737,572025878931587117),(738,65799361937179488204363274760380432425),(745,454903699236659205),(746,563005485335814217),(748,13429734148748914294828),(749,13429788193594314162220),(750,3800421132488487018521),(753,1085498367919530129),(754,5050891988826462662457761843183748),(755,1153060609002799277),(758,1013431426019033128),(760,1080994217999302828),(761,623994323909329235073576566948),(771,238706724847099912),(772,13503584177088541343790),(773,1148550411634614491),(783,9445872497405791338684),(785,1144046262788145326),(786,1144045712428351662),(789,508960089374457885),(790,982950687764323439362969903122),(794,4169450593401734242312),(797,118209782366374),(798,32989308690452),(801,31133455808768452505837577),(804,110621361578704934185582662),(818,11342733364),(837,38388006967747942472499229),(847,734126873583493140),(853,77077913376038260135559344),(861,1139536614974398628),(862,20771337609746077662833545067477958688),(863,1384500),(865,77078097798420454123036742),(866,572025877320769606),(868,131949919002691),(876,69827377741871),(877,1117016417478754424),(878,139103590449315),(879,140204712779959),(883,1153061708313116862),(887,1148557009375502524),(890,1153061708849963198),(896,9335174022963675193524),(906,1751936540138848260),(907,17114734799),(908,1769950938648330244),(909,1787965337157812228),(910,67793203930858071529938000827497652290),(911,1751958533056086060),(912,1823994134176776196),(913,1842008532686258180),(917,140203907317905),(918,138553766846531),(919,56631426015279),(920,1135029716073300092),(921,9408924972660920287408),(923,3186967),(924,1139537711398584407),(925,3252503),(926,59380540940356),(928,3318043),(932,3318049),(933,3350817),(935,3219749),(936,3252517),(938,3350821),(939,1013423728363749521),(941,3252519),(943,3350823),(944,1769972931565568044),(946,1783483730447679532),(948,1819512527466643500),(949,1842030525603495980),(954,3350833),(956,14352044320389790793794),(957,14499618272979467206722),(958,14794766178158820032578),(960,139103053660256),(961,37480611392548597035008028),(964,3187007),(968,3350847),(969,135255031472278),(971,3219781),(972,3252549),(973,3318085),(975,3187015),(977,3252551),(978,508966136889843753),(980,14942340130748496445506),(981,1153061707440677047),(982,14610298737421724516418),(983,1801492083522560018),(984,218259904036963),(985,224307217989731),(988,1139547611030364308),(989,55531578957860),(990,15089828501747556081668),(991,8892371100950639263949),(992,222108194734179),(993,3187055),(996,307041169708493860410606764060),(997,3318109),(998,33854018585804027250196524),(999,3318111),(1000,80273342496875),(1001,1085491220020134033),(1002,1026900988382969956),(1003,14647138180724011745284),(1004,1134987379439861884),(1005,1143994578694602878),(1009,29139474259987),(1012,963850593599782998),(1015,100065357119620),(1016,1035908187637710950),(1017,684627416702812184),(1020,657604719426961424),(1024,39585975574549),(1025,80273342496796),(1029,418863904819781661),(1032,15101255863),(1033,30528181174660752589791238),(1036,130304812507261),(1038,11953940563712092479558),(1043,548888),(1044,1008886589873487968),(1051,2150158270771006118243477641109550),(1056,77380587498685011130130452),(1057,4612194980714175078420),(1061,2951807851951936446485),(1062,80273342496840),(1069,62129789599789),(1074,17614238573116594006839822203404607492),(1075,1253428),(1077,9445746396616225054880),(1079,11732701255109542625326),(1083,69827176046639),(1086,138003474841748),(1087,123709488152729),(1089,92918531539076),(1090,139103322169477),(1091,8855419053362740609158),(1098,1153060609002791128),(1105,119989097659022580941733892),(1112,12819284140),(1119,454916893846347846),(1125,1035883992945205269),(1138,486444288650321940),(1140,486444289657053225),(1142,454900949786730537),(1143,1108009218291196102),(1144,2150098844208105591415719610859524),(1146,2150098844208105591415721020260358),(1147,8389484636),(1148,563017031214809165),(1149,1117012568181407864),(1150,1033125767164584837124),(1154,1116972980930379896),(1156,8117540225481078906921),(1158,16107004001),(1164,52232104517700),(1173,8302025743848468381841),(1181,508946893221715985),(1186,3173213815732541898756),(1187,13429734148748914237484),(1188,10268876852),(1193,8275537588913694137928542201675842),(1194,68725852823612),(1200,172884213794293714328713229763336450031660),(1202,9408852906269715611783),(1204,140754603065569),(1206,67627347927078),(1213,463922444504809545),(1214,436896998114320454),(1215,69827377741886),(1216,77380661380308377741394082),(1217,140200551743650),(1218,17614299425299583302691257629165535298),(1220,9408812373322977894598),(1221,463922444504735766),(1222,563003286044123168),(1223,1071984270166614182),(1224,572024230469492798),(1225,9445746394417134674080),(1226,9445872500154771898583),(1227,135805122830438),(1228,508967238280945737),(1229,51682885394454),(1230,4990022472863264430258459691393032),(1231,1153061709319864540),(1233,17114521753),(1234,80273342496808),(1235,1148557009912430812),(1236,69827377619015),(1238,141303955292256),(1239,572025874367619093),(1240,138549270642784),(1241,60480052568134),(1242,212947752088533837111596621844),(1243,140204712886460),(1244,83014805782536),(1245,136350247354464),(1246,141295700902008),(1247,262472306053458114634320543810),(1248,977373488384573480),(1249,563009333156831302),(1250,74356280566225577106915463),(1251,633901772974222062693402280081),(1252,69827377635407),(1253,140202833838296),(1254,1148557009912398040),(1255,77380550740384577997488252),(1256,1253416),(1257,10200875032),(1258,327704),(1259,5387052824449413554269),(1260,8560320695475333529748),(1261,238713322386694149),(1263,9445872508951536042172),(1264,1153060608666992819),(1266,262470492037476332793191841836),(1267,572025878663061551),(1268,896315842521899142),(1269,140202833264782),(1270,454903698095767557),(1271,139103053660188),(1272,8412399913481976782872),(1273,139102583545977),(1274,756672915240050728),(1275,69825498669118),(1276,77380587521269540660576461),(1277,572019281996005438),(1278,140202833838288),(1279,56629546967087),(1280,572019281593229374),(1281,563017030140600349),(1282,9408884439714182652111),(1283,122060220588185),(1284,69827377725500),(1285,454896551270432809),(1286,131400163369054),(1287,11953940559863398596612),(1288,68725651243059),(1289,572010484829143110),(1290,508960090515644448),(1291,4685981954812271992864),(1292,1139547611433074904),(1294,4612140932571314167849),(1295,9445881522749001547998),(1296,16711352344),(1297,83572547723273),(1298,2150190453584585897409895756611588),(1299,76171182117838041390874820),(1301,454892702644117542),(1302,1153045214363582624),(1303,5608373201692807921688),(1304,55531914371117),(1305,11990861078954968186946),(1306,68726255132717),(1307,463926291520200745),(1308,138553566355580),(1309,1153025970023956541),(1310,508960090381426720),(1311,633898146676441616215547707565),(1312,9445818464106941382829),(1313,9408970012505484394658),(1314,1148555905367113890),(1315,508960089106333704),(1316,4169401049959085973529),(1317,360328107062009881),(1318,7342313101425507639321),(1319,16912310332),(1320,9187550532977523703905),(1321,15089733919008555704326),(1322,20771479616315401206964439781539463174),(1323,1135030815988236412),(1325,328801260268757017),(1326,563017029805252677),(1327,16913473660),(1328,4990047236500344315688310736748678),(1329,123615100264526885496700934),(1330,508960089106333764),(1331,9297717512833278877718),(1333,140203907670238),(1334,8560320698774472466596),(1335,572025879736918076),(1336,756683907134595081),(1338,69825297104947),(1339,572019281996005414),(1340,4415720431528954822450699637223627376784908314),(1341,1143983581094486041),(1342,16711860310),(1343,562979093835259945),(1345,1080925486777049109),(1346,594278926303732231058777817224),(1347,1044961022799282309),(1348,328785314934104086),(1350,3800484196624749502471),(1351,819724959559196725),(1352,563000534983155732),(1353,562979093835128857),(1355,121502545084448),(1356,238708374383042582),(1357,572025878662783005),(1359,436900845800595473),(1360,328785314934104084),(1362,8117513256110117003314),(1363,3726571094801937383449),(1364,9371909852130196578344),(1366,2535581007852144903101537122107421),(1368,1148553160883421371),(1370,311992929939422362203222278210),(1374,136903761772640),(1375,1153058409308528856),(1377,328789163828887577),(1378,1143983578141630485),(1380,68010194893611054185111712),(1382,1008859096646098965),(1383,118761685811348),(1385,9445818464106941358256),(1387,60480052420678),(1388,495452589698629654),(1389,508946894765039624),(1391,572024230469492830),(1395,123709488136340),(1396,508950742452011053),(1397,1108004270018969750),(1399,508960090515800137),(1402,60480052568102),(1403,628947897750361596845895303334),(1404,314470321470415540720478142508),(1405,463922444504735782),(1407,67627347927110),(1408,140204712845475),(1409,69827377872990),(1410,77380144799411771631329440),(1412,77380144799408473029337248),(1413,563017031214735420),(1414,391835709247488007),(1415,105011884302430),(1416,4169401060405856100425),(1419,609133602644441497256705409062),(1420,77380661150554418940813350),(1421,1108009218291196054),(1422,9445872513900143747260),(1423,1148557009711120574),(1425,572025879736934494),(1427,77380661366797577248817318),(1428,66498852539084404294885397),(1429,563003284903239712),(1430,69827377856604),(1431,8892371100950437871782),(1433,51133398310982),(1434,802222928558244470100425490481),(1435,495452589698654246),(1436,572019282331623472),(1438,508966136420106257),(1441,76472675504764283819761758),(1442,8855121781692070961176),(1443,1148550411634221218),(1444,269902968640626434001976442908),(1445,1139534415280095380),(1446,139100905914530),(1448,69827377872958),(1449,77380661402831873436385442),(1450,1130533264211607716),(1451,633901773564567414845756317716),(1456,77380144799411771899838671),(1457,9408924968811891458255),(1458,508929300297359377),(1460,4612194980714644938793),(1461,131400163344446),(1462,69825296998447),(1463,563009333827960868),(1464,508960089106317320),(1465,1148536116573659259),(1469,32038784983802034472189980),(1471,140204713017532),(1472,2150170653798176453410861072367660),(1473,1751951388109856789),(1474,5387052824449413259317),(1475,68725651243067),(1477,5192928280801130306443336580513926),(1479,3173137230899041058820),(1480,108312969494662),(1481,307042076661112988414421516332),(1482,12148080680),(1483,16644481144),(1485,572010485097168925),(1487,84122438516868),(1488,4501460462632102674469),(1489,1564798),(1490,1335320),(1491,4612194980714175078429),(1493,53331146055705),(1494,68726725288027),(1496,17114833111),(1497,13221855373),(1498,68725651234845),(1499,1134975282328117273),(1500,136898996650116),(1501,562979092895604761),(1502,981897982156251268),(1503,1153045214162247888),(1504,360328106927792153),(1505,9335183030162929942732),(1507,14942159953224739758086),(1509,4169419068205819101221),(1513,1148557009710989502),(1514,67294743390343628106073905321132367893),(1517,7584178256),(1518,136903627415685),(1519,307042983687519092713074475052),(1520,1139534410581852292),(1521,141295700902000),(1522,77379738971042150021128352),(1523,311992929939435873002104389698),(1526,33853833920188962826453008),(1527,436878302859436040),(1528,2271892347914856037619194541916176),(1531,1108005919353659542),(1533,4899495977),(1534,11252991316006586122306),(1535,120960709066900),(1536,120960708673605),(1539,572024229395554336),(1545,901258132033129809413424119852),(1548,90712930852872),(1550,851278742642139177),(1551,2576143349063638848935083852873732),(1553,69826370846779),(1556,62127776047141),(1557,2271899778577775274351287710793772),(1560,8892375605650314944687),(1561,981902380337037398),(1562,887253111956381721),(1563,1108007568553853078),(1565,62128782958640),(1566,9408947495606255190178),(1570,32988905766931),(1573,1153054008510218385),(1576,138553499295951),(1577,9445872508951535780027),(1578,9445872513900143411373),(1581,563003286043729945),(1582,9335079445721628950732),(1584,633902378211985201893505482950),(1585,122408425186410819356295234),(1586,119688342092277903713206338),(1587,436900846203641888),(1588,136903963369620),(1590,122602056712224),(1593,132503634845858),(1595,810731505945059460),(1597,99515802632220),(1603,633902378470248625024578281678),(1608,10847144908894574551076),(1609,14905446626656480772125),(1610,436889300592959505),(1612,391853301903335431),(1614,140204712927415),(1620,7674638256168252850309),(1622,68725651431484),(1623,1148554809681158351),(1624,131407076188294),(1625,14315177864286972772396),(1628,1035911484024823841),(1629,9445872513900143747292),(1633,74357424381469331744276614),(1635,9335178527112722612397),(1637,8892375604550803300525),(1638,572025879736918108),(1639,1085497268072390820),(1641,125908712800453),(1646,17614177713508382658974751463701684228),(1649,140204511797470),(1650,508946894630887441),(1651,508946894765105169),(1653,136904097587350),(1654,120960776290437),(1656,436878302859436054),(1658,9445881516150320775343),(1660,62128917127235),(1661,8302034753246813487257),(1662,1148550411231920273),(1664,69827377520690),(1665,9445881521099398504670),(1667,5839020054),(1668,9445881514501254799550),(1669,9445881516150522241214),(1670,391853304252145685),(1672,589876),(1674,8892344075504718577824),(1675,1153061708313141438),(1678,1148557008569884834),(1680,9076770979996205965462),(1682,118761350340756),(1684,1139547611097522392),(1685,9445881507353825247377),(1690,72846340682231216505757705),(1691,9335137996365948010660),(1693,119859250946183),(1700,114905475432540),(1701,1012666085185398941849200246788),(1702,1130525566757953671),(1704,77380661308244735987212496),(1705,9445818456959042052256),(1706,138554573168781),(1709,1153061706366836926),(1711,65894242622850078675615876),(1713,9445746397715736690841),(1717,69826572509251),(1719,609136020754362200886062203014),(1720,9076622340864584368191),(1726,7932955736241568268438),(1732,8302025743848535490655),(1735,32040297616812779986280454),(1740,441403896880578610),(1742,9408924972660920205478),(1744,16644251768),(1747,436891499951816733),(1750,4612235519709502054470),(1752,981897982155882520),(1754,563017029805056045),(1756,563000534513369133),(1757,131957436235919),(1760,563012082607030308),(1763,9076653868810755031091),(1767,262470492332655769768214151186),(1768,633902376145341804362129260566),(1769,4686036006804967399511),(1770,572025879535558743),(1771,16912310364),(1772,140202833797270),(1774,130618134431408136),(1776,131399223705680),(1778,140204713033911),(1781,139103322169492),(1782,168797668190788820784223236571619326476292),(1783,463893304023654407),(1785,1153060606586691772),(1786,114903864623112),(1787,47833453633555),(1788,463918595274121235),(1790,495452590436966473),(1791,495452590638293065),(1793,66496380738436621734060102),(1798,463918595878494230),(1799,508962288800735305),(1801,88255274414892394825711620),(1802,563003284634443793),(1803,563009333559263261),(1804,4827785482278566801817606686490711),(1807,53332421533776),(1808,62127776063527),(1809,2150190453584401461496005454520324),(1810,140204511772897),(1814,1153061709118447799),(1815,2576128491667288936085707345477676),(1817,10847144905045612494854),(1818,5192925804921273132636621099106478),(1819,124809335308436),(1820,53332622811168),(1821,20771337619641134942900394858547036164),(1822,463924642588180487),(1824,2028404386586195586886435954900998),(1825,32038674249289998237229062),(1826,508967237542551600),(1828,1008926177124515936),(1829,262470492037476332790507159556),(1832,454892702778335252),(1834,262472305979671133941301526556),(1835,549710667369995814319500083332),(1836,1153051809486839968),(1837,9371756706103030153236),(1838,572024230469533775),(1841,119687567288493311217205314),(1842,990907379897245829),(1843,572025879736934462),(1844,454892702644117512),(1845,3726571094802407170073),(1847,563003286044237904),(1849,572025878663061566),(1850,572024229798355023),(1851,391858250309730311),(1853,1148550411634647206),(1855,76473265944723366846775390),(1856,68726724984891),(1857,328789163828871193),(1858,311994441502579288907440308268),(1859,2150173129678439523142843855552528),(1860,1121522765952377038),(1861,477416199010238508),(1862,15089896041998809366534),(1863,68723436593188),(1868,508967237542346769),(1869,463918595744276548),(1870,17614096554156082120614521895129235460),(1871,1013430876867526816),(1875,279808000370424893023302664236),(1877,4612194981816908029993),(1878,69827377856572),(1880,1328598175166021636),(1884,4685981958111746515017),(1887,495452590168531017),(1889,4685981954812607651913),(1892,144296507065823687013159030495050421387270),(1894,279807395833728110513388732462),(1895,4169401060404647665689),(1897,21103644603738431038246131261432184836),(1898,441397847553171506),(1900,572013783632502857),(1901,277331515939669825596911108140),(1903,463926292795170823),(1904,436891499951816712),(1905,684616420914790424),(1906,252559716803036370987714134020),(1909,62129655373895),(1911,88859811332358983263518726),(1912,490917101146767368),(1916,69825297096763),(1917,1148550411634647238),(1921,1153061709319880887),(1922,14610330271413866733609),(1925,1148541614803255456),(1929,307042076661112988413951754284),(1930,140204712902839),(1932,238715522013962260),(1934,9445881521099398504638),(1935,1153061709118423223),(1936,391853304319385607),(1937,15033172020),(1940,89620399005729),(1942,1085497268072390852),(1945,108099036849946628),(1946,1482776),(1947,906210194089666827543739220009),(1948,10805313560),(1950,69827377356839),(1952,119860593524918),(1953,1747451636101980164),(1954,391835709717291015),(1955,1135026966690889852),(1957,10804756496),(1958,10805313564),(1962,981897982156013608),(1963,1153061708514443439),(1964,10847149439983603220503),(1965,563000534983155748),(1966,125358352932996),(1967,563012082606833700),(1971,14462711280079942778886),(1973,4169401049959085973511),(1974,508963388110798895),(1976,12215132256),(1979,572024230469156911),(1980,391858252457476103),(1981,490925348289396781),(1983,572019282331172911),(1985,1842006885767995438),(1986,262463237855265752723526688774),(1989,1044962114592628775),(1990,76473081297118850762317849),(1992,9150598490336890331256),(1993,1117016417612955768),(1996,1139543212379906212),(1997,9335137994716478775460),(1999,2150175607069896720337864199553028),(2001,572024230469533743),(2005,97314363244624),(2006,5172633493308612027649046307143830),(2017,10939998260),(2024,2150098844208105591414070947512326),(2028,2039860),(2033,11342733336),(2034,51683154124822),(2036,119860593524808),(2038,3549684143876860696452596303560710),(2042,328780366661976081),(2043,8892267488468502978696),(2046,752156666665181192),(2051,69825095983126),(2052,30830043577577798159613956),(2053,11274616856),(2056,328789163828887559),(2058,1130507972356915350),(2060,508967235126427693),(2061,238718270792957957),(2067,124809201172684),(2075,1067408640581115924),(2076,9150125515057358118932),(2082,100059115102229),(2086,9076870067984973611171),(2087,2039836),(2088,1080925489729904665),(2090,2693463348083981262873),(2091,16711942240),(2092,684626314707345432),(2094,3578997142212260896793),(2095,16711483432),(2096,100062067957785),(2097,819708460173262856),(2098,1148557008704340130),(2099,9150269673680505577513),(2102,9445818437715709255840),(2113,1116971880478351369),(2114,1126035161941237938),(2119,626469297182814283415147675800),(2122,33853833920188962692194320),(2123,76771438561924826987307033),(2126,887268506998317097),(2127,15033639008),(2128,123157584019480),(2138,328778717394550801),(2141,1076482913400971337),(2145,1148541614803255449),(2146,68914380014677658823893016)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2742652 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2972056c3090049 0x140c61940b58796 0x10bc61940ef89f2 0x2c42a0854509a2) (w 0x153c2ce8cca81f7 0x4f6308824a8207 0x51e18382710689 0x66633d86a10dc9)) (q (w 0x27920d6c70713f1 0x3ddc6154203816a 0x25fc36983f713ca 0x112c2468c5c840b) (w 0x221407484768497 0x14da138c44b1696 0x280c4274107820e 0x18342c6428d8d22))) (q (q (w 0xa960cb8bba851f 0x2e1a15ec2f91035 0x12f450e42fd85e2 0x1abc84e84668603) (w 0x35c7cf4309897a 0xbe42648a10861b 0xd7e42e831f9526 0x1444075438392e2)) (q (w 0x1c541e78cb2871f 0x396c78c8ead032e 0x37c17c8bbb161a 0xacc01243ef804a) (w 0x9fe142827e87ff 0x11da202c65b1525 0x2efa087c117021e 0xbe475644098e26)))) (q (q (q (w 0x107e06f88e4882b 0x94549828507dd 0x213a1f7cbbb032a 0x109e4028a230c0e) (w 0x10a662588190bc5 0x2c0c2fb84270e26 0x1384283882b1242 0xacc2a18499004a)) (q (w 0xc6c0bb88970162 0xc448f8713056e 0x109e48d84d7086a 0x3fa21f7c3ef109d) (w 0x10f638987ab1a16 0x248415b83ef112d 0x238c415831b087a 0x944878031123e))) (q (q (w 0xae448d84270566 0x109e2e3841487df 0x28921f7c81107dd 0x3fdc5a6443d8072) (w 0xadc18181731896 0x213c06f812900c6 0x94415870910ea 0x2eac294840f0566)) (q (w 0xc0e488882b0636 0x277c36590371225 0x3fb44274451912e 0x225c22882ed169a) (w 0x1c2448b88e310ea 0x48c0948047056e 0xacc01288011756 0x24444158303097a))))) (q (q (q (q (w 0xc0e10a82a28247 0x213a228c2f71d5a 0x247c4158457863e 0x244448d82b90246) (w 0x2582091c3ff07de 0xbcc25a8b2d01e2 0x13243488a0905f6 0x11f6013892685f7)) (q (w 0x181a257c0271245 0x201c42884b380e6 0x140e745897e896b 0x167c2a785f30949) (w 0x375447044a5835e 0x17dc46f8abf0df2 0x14e62cf854f14a2 0x209229dc5911e81))) (q (q (w 0x14e446845678596 0x14e655f8711119e 0x1761c3805d0a6d 0x3d0466981b10bc9) (w 0xb0c43687ef019a 0x167c164844b00ba 0x2a1a02ec6770a9e 0x167c2a7805d17ba)) (q (w 0x17655f87050a72 0x123c46782c50e71 0x172066c05d0936 0x38474e41b1957a) (w 0x2914350853a8587 0xa44842438790da 0x3c25281fd0a76 0x19dc1c38a61002e)))) (q (q (q (w 0x1b3414782c9019a 0x6c4528861b195e 0x174247859f0a9e 0x167c2a781c2801f) (w 0x33446f800f11c2 0x123c467400f8362 0xb1402e800f019b 0xa7c06c8e40801f)) (q (w 0x3e15d800e80bb 0x7ba0d8c4f90331 0x21220e1c0e101b2 0x7be4698025174e) (w 0x2dbc47280d50611 0xb140f7428f832e 0x3c46d82c91122 0xb161478b6883df))) (q (q (w 0x92c1df82a71be5 0x1446887030f72 0x418c468424b919e 0x92c0128391208a) (w 0x2244466816500f2 0x7bc46f800f0592 0x123c0b288ce8497 0x3c0f788df0496)) (q (w 0x21220f7c5670592 0x1724162424b848a 0xc061808908858b 0x10441d681c308a5) (w 0x14942938e39097e 0xc2603281dc8387 0x921c3c4530929 0x1e40924005800a)))))) (q (q (q (q (q (w 0x7be15d81ee8723 0x168c33b80a920ad 0x2e8c0ff40a983de 0x2a40f785a311c2) (w 0xdac7fe859483ff 0x7bc2d18a1300f2 0x2a40ff800f11a6 0x7fc0548dd50bee)) (q (w 0x159446744118ace 0x7bc2d18411092b 0x38472544119fb2 0x4a44c68c9918ce) (w 0x2c3c625449b80f2 0x1c3c24d81670ffe 0x1114274829d05da 0x2a40f781ff088e))) (q (q (w 0x104432d88d71192 0x3f6400788d3032e 0x159c0f785a3092a 0x3c1648890801f) (w 0xc8446f400f8136 0x237c69480cd001e 0x243a007c1ef001e 0x3a054c91f0e72)) (q (w 0x9a4772400f8576 0x7be3178bc0819b 0x7fe225848f08bd 0x3422190c2e90b81) (w 0x12843e444118c32 0x1bb405744958a4e 0x129600a8d5e8937 0x297a27cc01b110d)))) (q (q (q (w 0x7c27c4537999a 0x14e634b89be89f3 0x14ee30c850f143d 0x1292271c4e31cdd) (w 0x17fc1bd45658036 0x135426e84f88ad3 0x271a2c0d0650ad7 0x5dc4c9458782fa)) (q (w 0x162e3bc8f428b13 0x1aca2c6cfab0689 0x3d522c8c2f71ef6 0x5dc51680831aa6) (w 0x1666669845e8b2b 0x173c40e459b8bda 0x334c0ff459f8b92 0x101c50f41ff8ad6))) (q (q (w 0x168e33e850f1312 0x170618f89a31041 0xa5626482950a45 0x229c5d880271131) (w 0xc7c1ff45e5a0be 0x179445482b91042 0x118a2f2c891108a 0x179445545f38cd2)) (q (w 0x1bc07081248bcb 0x13fc24685448beb 0x22ac2f2889b0dfe 0x22742a48a268c1f) (w 0x227c2d885c91bfa 0x116444b84110c66 0x15142a184d70bda 0x229c4fa86a70c4e))))) (q (q (q (q (w 0x226c28388aa88b3 0x28ec19546118bca 0x104422c889f049a 0x17dc44b81bb176a) (w 0x150c37384bd0bda 0x22ac37f88930c22 0x183c44c89f5108a 0x417c45385e51136)) (q (w 0x2d520ddc8ab0646 0x1eac78f818f19a6 0x2e5401282cd1776 0x18c42e385c9113a) (w 0x1bfc6ad86e70bee 0x14b420788451156 0x27d44e088210376 0x417c453848d1132))) (q (q (w 0x22ac19185e51136 0x356c2f689ca8657 0x179444d86ff0646 0x5dc455832b0376) (w 0x37d20ddc5e51136 0x17b444f854306e2 0x141c191871700a6 0x229445586ff02ee)) (q (w 0x226c24688990376 0x17944e0882114e2 0x342c2f68cfc8657 0x1bfc1958891063a) (w 0x229445585e51136 0x1bfc2ca88970376 0x229445585e51136 0x395466641bb8376)))) (q (q (q (w 0x116634588448657 0xd6c44b452d913a 0x67476689e50aba 0xacc44d802513ee) (w 0x180445088930062 0x27922f2c1bb0bfe 0x170c250855d0796 0x17944548ccd0b92)) (q (w 0x17fc30088a11126 0x18da2aec1bb0d9e 0x18c22e1c60116da 0xbbc2ac855b0aba) (w 0x207414289b50542 0xdac10380df072e 0xacc075899d004a 0x31943cc88910d0a))) (q (q (w 0x228444981630c56 0x13a427088970842 0x6ec3668aa90896 0x9fa2aec1630a4e) (w 0x10d40d645e58d2a 0x183e2898b52835b 0x2e61dc85090171 0x81a1dcc65b0b21)) (q (w 0xbc422d46119bf2 0x1a441748b0b0e3a 0x187647c83ac88b7 0x1da436c860109da) (w 0x1d4c22d81a11d1e 0x3e407b87bd0e42 0x5aa22dc69105d2 0x109401787451776))))))) (q (q (q (q (q (q (w 0x23e431b83990ef6 0x180443b84ed08da 0x1bc34883fb0db2 0x11b43628e2e8c43) (w 0x7dc3c6831312fe 0x3a041418a5483ef 0x4a431081f705e2 0xfec174845b00de)) (q (w 0x38407c80f70d22 0x2244159802508b6 0x6ec1fd88a11126 0x11d46fb8ed283ef) (w 0x21dc31b42b38d8a 0x29bc02e445b8c02 0x1a4417482f10506 0x31c549813288eb))) (q (q (w 0x13b4235828501b2 0x1da43eb871b0e82 0xe4c22d84750eca 0x19c34882e90566) (w 0x259a099c3fb1a0e 0x1c242f342b3804e 0x85610a8b3888d7 0x279415f84210079)) (q (w 0x2d420d839c8bcf 0x16f406184728c43 0xe5438d89ff03be 0x171447c821b0726) (w 0x180443b8f7708b6 0x1a41fd869103e6 0x30e03c882700e2 0x103c2708cfb1271)))) (q (q (q (w 0x203c097858f02f2 0x1e4313883517b6 0x1ecc13f412f80ee 0x1e945bd876b11d2) (w 0x23e420d84cb0bf2 0x17142f3871b016a 0x3ab459684bd025e 0x1a4436680c306f6)) (q (w 0x209c038806907f6 0xf474540c380f2 0x11bc4bf86d90726 0x30c1d5844509da) (w 0x4be17c88508187 0x920efc2930521 0xaac01241f3860e 0x3ce14980f28523))) (q (q (w 0x92153c2a70049 0x6ac01242898512 0xaae14982cc8357 0xc3a0d7c293035d) (w 0x2e5c01242cd8526 0xc3e63d8024860f 0x922c7c9e90049 0x3cd401245c59cca)) (q (w 0x19161498f8c8bcf 0x423a22ec45d0049 0xa4c03d46538526 0x198e149873880f7) (w 0x1c0233bc29318ed 0xa4c2d446898526 0x94e14982528b53 0x9213dc29304f5))))) (q (q (q (q (w 0xa4c0544147828e 0x9608180248153 0x1b4c4bf83f7137d 0x26a41cd41038d22) (w 0x1a1c2ab42939392 0x64415146958c4e 0x20b453886068d53 0x1b0640382b9056e)) (q (w 0x1b02367c0750c0d 0x282449946c18876 0x3ec2a380ef097a 0x3ee389817b0932) (w 0x3bc2f18a0d1265 0x5f42a185c709c2 0x195440384bd0d66 0xa1c54986cf1522))) (q (q (w 0x1c4c36080fb105a 0xc4498885105f2 0x2c0c785893281df 0x150c2f184e10bee) (w 0x201c359817d0b8e 0x20b454986cf0caa 0x24c442882f90e26 0x126404140fb8062)) (q (w 0x135c21a80fb02f6 0xffc1f7892d01de 0x49a077c8cf0107 0x38480d40fb935e) (w 0x1b0634588508bc7 0x16d41688877106d 0x2d447568e5d0c66 0x18ce34888f91606)))) (q (q (q (w 0x1ba6246844b0b31 0x30da205c40b0145 0x5dc74f46eb8cfa 0x1c0e07a87928e03) (w 0x2a42382cced0ced 0x1424370471d85f2 0x3ab2284c67d0d42 0x64417b81d70422)) (q (w 0x1c6c71c87ac83af 0x20f208dc0e10236 0x84601388df0572 0x1b864a08a391261) (w 0x26544358df31779 0x22140bb8b4d0e16 0x21b424683bf09b2 0x39fa392c031119e))) (q (q (w 0x3924270845f07ba 0x34845fb84850f02 0x4542258685169a 0xadc44d472790f6) (w 0x1c9c248882f1586 0x1c9449188d11222 0x2b0c4fa47258dc2 0x9c46f82b70422)) (q (w 0x1c94013891f0e4a 0x8b411882350472 0x3fe27f80fe8423 0xcd2118c1911de1) (w 0x15841e68e21072a 0xa14391879d11ca 0xa0c4738e231b1e 0xa8c51889290092)))))) (q (q (q (q (q (w 0x28ac0cb8e510cb2 0x4bc2ed42359132 0x12439187e1046a 0x239c0ee8a2b0072) (w 0xf341518a31050a 0x65c72886590ac2 0x24b201cc89911ca 0x333a024c6870aae)) (q (w 0xf3c2ec42358b8e 0x14a421188068473 0x8e20bcc15f02f2 0x7b474785bf032e) (w 0xcd615c88ce8473 0x24c42b0c31f10a1 0x1762377c6ef0bb3 0x1bbc2ecc879169a))) (q (q (w 0x74c01c46ef905a 0x249457a82870252 0x17641a2815f0dde 0x17dc306892707fe) (w 0x20b444c831d0dfa 0x24c42b083fe8073 0x19fc18e8039163e 0x12d41ff4039905a)) (q (w 0x2264491803904fa 0x316c4284039905a 0x33d4416892309c2 0x24b437e80830072) (w 0x18547818931063a 0xcd449686fd0072 0x233c15b88cf0106 0x20e32a86b28073)))) (q (q (q (w 0x237a19ac29f11be 0x1c7225ac84905f2 0xb6c47845618992 0xa7c0c881950cb2) (w 0x9447b642db8546 0x409c2ef81108bb3 0x10544bb44df89be 0x135426f461590be)) (q (w 0x113c226856489bf 0x17e02f89c48acb 0x2122377c0391265 0x132442f471d863e) (w 0x1c9e4c186e28e4b 0x102c132809707c5 0x114a132c1730146 0x294a1f1c62d01ae))) (q (q (w 0x217a205c4531e8a 0x2b5c237445385f2 0x11be27385fb06ee 0xbea39ac0df10bd) (w 0x1b3c157473989d2 0xc44214873f8ff6 0x1c4c581897f0bee 0x27d462d889b0376)) (q (w 0x165638985948853 0x211421488210932 0x2a6c17d4429912e 0x22840dd84291136) (w 0xbee4fa88451126 0xaba214c8111121 0x12f40dd8a0905f2 0x27d442281751256))))) (q (q (q (q (w 0x225a3a0c4291132 0x1bec685473f8e7e 0x402c39f88448eb3 0x159423047418e82) (w 0x1d9e23383d30ec7 0x4940378133055d 0x225c28c88a103ee 0x27d40dd8595114a)) (q (w 0x275406a84291132 0x4ce3a085ed0ece 0x11842268cd30a59 0x17b444988a108ce) (w 0x27d42ca88a50e82 0x11360dd84291132 0x6ec44988a108b1 0x22644fa8595114a))) (q (q (w 0x5f46c444598852 0x14640fb873f08e2 0x252421382528a5b 0x19b4422852d1042) (w 0x22741b1859b0886 0x1d042f683b308b2 0x225c4fa8595114a 0x6ec09984291132)) (q (w 0x5ec29f4253889a 0x1d0412984f90266 0x5f429f44278b2a 0x4cc21388210e7e) (w 0x16543a0825309f2 0xbe41ff4133908a 0x22644fa8891108a 0x1e4418942538852)))) (q (q (q (w 0x3f9415f442792a6 0x27d40dd842703ee 0xdc41b688a11126 0x229421d8d14884f) (w 0x255472a82bf0e7e 0x5dc25e842709c2 0x3ab434886b5079e 0x126441081bb04a6)) (q (w 0x2284449851913ea 0x2264099889706da 0x2a4c1ff44278852 0x224c45089551caa) (w 0x1a4435a83cf0a32 0x2f5414f44438376 0x224c24383ff0fd6 0xaba226c1bb0a32))) (q (q (w 0x2244221844d08ea 0x1a4435a83cf05b2 0x20840dd82531d5a 0xdb444989f50932) (w 0x10a444c837306e2 0x49216cc133112e 0x116c157839301be 0x395423684991042)) (q (w 0xdb445086d912aa 0x1ad41e78519112e 0x6ec1298ead0d22 0x10a444c89f50266) (w 0x10ec24944439126 0x1cfc22188a50e26 0x1b6427089551caa 0x5dc1b682d9084e)))))))) (q (q (q (q (q (q (q (w 0x3ab434886b5079e 0x208444b81bb04a6 0x22644fa81330932 0x228444985190852) (w 0x395421d873e85b3 0x228427084ef0a86 0x12f40dd85191126 0x1e243e244278e26)) (q (w 0x101415744438626 0x7dc1fd84731caa 0x208428c88931142 0x2ccc75683cf0932) (w 0x1a4412986b5112e 0x22644fa81330376 0x109c17d41f78852 0xb6459981f7114a))) (q (q (w 0x1a4435a83cf02ee 0x20840dd82531d5a 0x22644fa81330932 0xdcc23a42d98852) (w 0x18040fb82af0ed2 0x109c3d488a50ba2 0x25fc369895509de 0x1ad41e7817705b2)) (q (w 0x6ec34882531d5a 0x4cc24c8821112e 0x2284214889913ea 0xbec45241339126) (w 0x6ec27489f5052a 0x6ee42281331136 0x226409985c11135 0x7de42288ab0376)))) (q (q (q (w 0x226c0fb8a9b1089 0x26720fbc2af0266 0xaaa129ca9f09c2 0x22941148c4b0636) (w 0xa56210855c8453 0x1fec4da82ed0451 0x1a1c44986cf01be 0x6ec14a82af0232)) (q (w 0x58c44b81f71152 0x402c099889b108a 0x4cc82f88a68267 0x6ee2d181fe8267) (w 0x2820fbc6750935 0x1e8425840a18876 0x116c710896c83ff 0x8bc4b642298bf2))) (q (q (w 0x3c0b8422f90ee 0x7fe3bd81fe82e3 0x1b4c36b84a909e1 0x1b1c6f98bc2852b) (w 0x1f2157c4d90c3e 0x1594232407d82da 0x1eb45f8815482db 0x180c27783f482ab)) (q (w 0x289471e42d99392 0xa0c142819505b6 0xb6e14f82a30cb2 0x20e43fa8b451d31) (w 0xfd62df876885f7 0x233a202c04f171d 0x29c46744278062 0x149c0a08522814f))))) (q (q (q (q (w 0x18c42fb86e709c2 0x10a6428890f0842 0x6e42c185f71bc9 0xa7c7e88659119e) (w 0x8b417688e71252 0xed423e8851169a 0x171c21443b590f2 0x260c05383b5133e)) (q (w 0x248c37988790616 0x1632053c039084e 0x3474487842102f2 0x248c01c86f310f2) (w 0x12f45bf85c7084e 0x8742f84179936e 0x2dfc1f086f302f2 0xe431380a7136e))) (q (q (w 0x26dc2b586df0556 0xe43138687039e 0x2dac3254039814e 0x1ae402d8aac814f) (w 0x172449a405b8992 0x5e612d8695167a 0x193210ec2f91c2d 0x18340f18b4707fa)) (q (w 0xc2e2ce86fd1df6 0x143c50286670805 0xf862898a6a876b 0xc2e1f0887b0615) (w 0x2b4c3998d5b1c91 0x1b8c350887b168e 0x1bf4306867b0646 0x6cc55390a08807)))) (q (q (q (w 0x133c1ff8389164e 0x244433d86e30cd6 0xc8c38b88d10266 0xc2c49a86fd0c1a) (w 0xc2e20185a507c2 0x39221c4c2d11845 0x1f321f0c5110a16 0x8447bb440387ee)) (q (w 0xb7e2e782de8853 0x2142226c02b11f9 0xd4c0754459804e 0x238a1a9c4a5002a) (w 0x9c467447397f6 0x12640bd8a2c8927 0x13dc27e83c08937 0x129651b80048783))) (q (q (w 0xe72204c48d0811 0x14f43fc840f00ea 0x1ac425e87130fa6 0xf04246856f0b8e) (w 0x1a44426835106b2 0xe763ed836308ee 0x112c246838d11dd 0x1f621c6c67d09fe)) (q (w 0xd5c23b8d37073a 0x39ec1c6439d9722 0xe741a8818908ee 0x10221c6c351174a) (w 0x4cc1ac8bc1081e 0xd441c68ba50b56 0x16221c6c84d08ee 0xe7624684770e26)))))) (q (q (q (q (q (w 0xda21e0c6fb1aa1 0x207a1c6c38d073a 0x3bbc1ff439d8572 0x17741b689530ebe) (w 0x3c841ce807914b6 0x4ca1cec2b70266 0x10265d287f10bba 0x1f44010839d0fdd)) (q (w 0x1f541e18359068e 0xe343f48363109a 0x27f4446439d86a2 0xd441ed83d3073a) (w 0x16ac2ce8408873b 0xf0e1a8835908ee 0xdac1b881511101 0xd64099886d14b6))) (q (q (w 0x1fa41e183510312 0x2e944268883071a 0x5461ce836906a2 0x38d21c6c27908ed) (w 0xe341b48f5d075e 0x1cf42e3820108ee 0x1f541ac83510fe2 0xd4444584770e12)) (q (w 0xd643f884a50266 0x20a43f48b010faa 0xe361a8888b02a2 0x2b42d288ed0265) (w 0x9f46f9830505da 0x32543fc83590e12 0x11dc1c6884d06d2 0x54441487d506b2)))) (q (q (q (w 0xe621c6c3511116 0x1fe452d81331a6a 0x11dc2cb8c9506d6 0x6245c8835906ae) (w 0x6260a8882906a2 0x3a3c1fc821717d9 0x65c4768e830ac6 0x16940998005192a)) (q (w 0x11dc340884d0312 0x1fa41ac87d10042 0x544414838d0faa 0xf0e18f8802873b) (w 0x4cc0a888290d7e 0xe341ce87f1094a 0x1f540a8882906b2 0x23b21c6c351174a))) (q (q (w 0x1f547f18133170a 0x9c3ec8fc306b2 0x207c1c682cb120a 0x34c3fc439d86a2) (w 0x3d7404383df192a 0x11dc0e7884d06d2 0x4640a8882906b2 0x60c3f740d3873a)) (q (w 0xe641b888810b4a 0xd5c0b980b700c6 0x34c099827906a2 0x1fe41ef8f5d08ee) (w 0xe741ac884d192a 0x11a41b481511052 0x1a0c3f740d3871a 0x213423b859d0312))))) (q (q (q (q (w 0x37c401418381a6 0xda61a88ba50313 0xa4417689d70d71 0x3540c585c706d2) (w 0x2e441a881511052 0xe363428d7086d3 0xe760a889d71051 0x282435a8b731119)) (q (w 0x2e4414882ed073a 0x62e22583510316 0x12fc3498db51825 0x38439187e1075a) (w 0xdd420c818b01b2 0x296c5e087e906de 0x15bc2d581330bba 0x2e940c187f106d2))) (q (q (w 0x1f44010847701aa 0x20a44268359068e 0xd44069855302a2 0x5441e188288043) (w 0xda635f8132868f 0x1fa40b1830f0315 0x1afc09985dd1542 0xd640c187f1068e)) (q (w 0x2e940a88829109a 0x1892010c3510042 0x9f43258bb3081a 0x2f043fc840f0e12) (w 0x2c0408c8087192a 0x177c4f98ba50266 0x8444581871f36 0x2e441ac835708ee)))) (q (q (q (w 0xd44426820103f6 0x24140a8882901a6 0x3ca434f40219772 0x464426880301be) (w 0x2f844148fe30cca 0x415409940d38fb2 0x8436e8165000a 0x2f8441481630266)) (q (w 0x2e7c40f415190ea 0x1f64069880302a2 0x13841a987ee81a7 0x3cc23284bd0a4a) (w 0xef41db83550042 0x200c0b181190762 0x5441ff87ee82a3 0x1fa45f0882901a6))) (q (q (w 0x23ea0a8c7d9004e 0xedc1de81511772 0x4220a8c0d30762 0x241401387e90922) (w 0xedc0a88db10596 0x1f6406983b1077a 0x426164813281a7 0x19120a8c8671dc5)) (q (w 0x14041f041658232 0x61e0078e888307 0x14ea0c5c3af0f7d 0x19f405c41fb8cf6) (w 0x8060ba892a8173 0x9c2164c69b087d 0x16e474242718932 0xd1e33e860e861f))))))) (q (q (q (q (q (q (w 0x2fa1a8c5b71db5 0x16dc61540bf869a 0xd4e4ca8586869b 0x8ba1aac4d909bd) (w 0x18042b4422f8466 0xb661bb82d8873b 0x2a321bbc5cf1669 0xa3c18043b18a96)) (q (w 0x9ae1358132851f 0x4ca136c26d0265 0x984099426f84de 0x9de13b813284c3) (w 0x4ca13cc2790265 0x168409943b78b56 0xf4e2d28132877b 0x4ca15bc2b70265))) (q (q (w 0x204099426384c6 0x1fe03f81328103 0x4ca0f2c1e50265 0x70409941bf837e) (w 0x69e0d381328383 0x72a099c1a90265 0x73c0e641a9839e 0x6be0e781ae8397)) (q (w 0x16c20e6c1cf0b65 0x73c2d643db839e 0x21e0e7808687bf 0x155a0e7c1cf0555) (w 0x16e40a942ab8c4e 0x8162db820482a7 0xf8617b82311d59 0x15b42b88223035d)))) (q (q (q (w 0xcb6302832c8447 0x5367ad814d0545 0x1acc25e86551549 0x63c2b985c70d72) (w 0x9040d4414d829a 0x3a3c0268e3a8353 0x65c55383f91cd2 0x28d484a424180f2)) (q (w 0x34a204c1dd03b2 0xf0e5cf87f30786 0xbe450485070fb5 0x200c23384bd01a6) (w 0x10365cf802101e6 0x28243ed8f1f0fdd 0x119c2f982f9097a 0x1c4c20680f31006))) (q (q (w 0x2e7c010847701a6 0x1fbc0cb82b681e7 0xc6c3f7440d8546 0x9347358278887f) (w 0x11dc20682ed068a 0x103621f8b9f0fe6 0x88c0d786410ae5 0x1f6a233c27904e6)) (q (w 0x171c31f8ead13fa 0xa8c0c785710ae6 0x1f54233834505da 0xd5c010843f081a) (w 0x5dc23b871301a6 0x2e7c3f98189109a 0x1f542e38b548313 0x63c2068f1f0d6e))))) (q (q (q (q (w 0x2a4c5dd87ef0caa 0x37c17c8a090fb6 0x14d4299852b1006 0x3cc4268189097a) (w 0x34c5cf87f30042 0x204c32d8e768043 0xf0c4144189853a 0x114474540218042)) (q (w 0x23c407c899a86af 0x14c5c543c3853e 0x1c0c093440d8646 0x2e7c3f987ef0d0a) (w 0x10fc03c89a4887f 0x10fe4268b9f0fe6 0x5843fc87130679 0x11dc21f848d1006))) (q (q (w 0x1fb219ecb9f0fe6 0xc6432484451a96 0xffa18ccdf906e2 0x3b2221fc7ef0042) (w 0x1d140b544679db2 0x9b404080b688ef 0x44043408b8116 0x10a44b840118232)) (q (w 0x3c644a783c30bc2 0x37c14f865511ca 0x28c2e3890712ce 0x141c43082ed12f2) (w 0x222c0ab82eb09c2 0x9b652f89750a32 0x27f41288f7f12f1 0x1c6c2f0876512e2)))) (q (q (q (w 0x494586894f01ee 0xa4406f88e51e32 0x241c4b382e310c2 0x171c26b82cf1262) (w 0x49406f80a2859f 0xbac136886101ea 0xcc046887d059e 0x34c0118035006e)) (q (w 0x24c40ba84d70022 0xa2c19280630126 0x4644580970412 0x13ec09b86a50975) (w 0x442b28f4709a2 0x26404b888b0412 0x1594113808c8023 0x34e14485c50522))) (q (q (w 0xa0c5128e771dc9 0x2a9c0cb865b050a 0x15cc176894f1416 0x24c448389670456) (w 0x17bc0b641378416 0x171c430841f129e 0x247c71b80d3026e 0x8c01a80370066)) (q (w 0x46404380b700c6 0x24c05b82b70022 0x295c0ba80b30132 0x460ba80b30132) (w 0x8e13782630411 0xde2f083630ae9 0x193a031c44b05b9 0x26613c8713076e)))))) (q (q (q (q (q (w 0x37f44bb85f70e4d 0x24bc059c8890652 0x34e2a486670cc2 0x256437f832912ed) (w 0x420c56d41378a92 0x4dc059416d902a 0x19843338549034e 0xecc1d781110aea)) (q (w 0xd8c031892f12b2 0x2644b7891d09ae 0x2ce24b83e507b2 0x217c40a90831bb9) (w 0x38dc06a80d3011e 0xd8c03184991076 0x2644b7891d09ae 0x34e24b83e507b2))) (q (q (w 0x34c09bc1e50ae5 0x125c1f2836312b2 0x4dc05940d38166 0xca2059c36307ca) (w 0x1bfc4bb80b30a92 0x18c497895901a6 0x25bc48e84d706c6 0x125c1f283d90132)) (q (w 0x34e0b6891c8167 0xc544bb85af02ad 0x32c064888913fa 0x25bc22784650193) (w 0x1fc2f085ef087e 0x10dc05b83e70102 0x18c497817d04ee 0x125c48e84d706c6)))) (q (q (q (w 0x10d42f0809880ff 0x135c05983e68103 0x3e44069409986c6 0x126441d83b30132) (w 0x18c497895906e2 0x25bc48e84d706c6 0x34a04cc4970102 0x1fc48e895906e2)) (q (w 0x25bc04c85eb1aaa 0xd8c031892f0102 0x256424c883b09ae 0x125c183407f892e) (w 0x2474064843e8103 0x88c71b827b02fa 0x276204cc063125e 0x25da01ac0350066))) (q (q (w 0x2dc4fe824d1672 0x5f40408099006a 0x34c24b89590932 0x35542f7896f07b6) (w 0xdc42e385e107ae 0x20ec03f88dd0062 0x24bc4ac891d0932 0x125c26b836300c6)) (q (w 0x217c36783fe806b 0x126441d88dd102a 0x72a04cc497123a 0xd1413d82b1059a) (w 0x1c4c13e83ff0cee 0xf6c330866f1c6e 0x125c24c85750ae6 0x202059c17d0062))))) (q (q (q (q (w 0x23c19280b3035e 0x26421b808d07ce 0x222403f88dd006a 0xd624b84d706c6) (w 0x207203fc79d141d 0x1c8c3d6879d0826 0x2060378067040e 0x2363738a430dc9)) (q (w 0x1852047c2b711b9 0x171c24b809993fa 0x20ec0b2897507ce 0xd8c031892f0932) (w 0x2ce01a849709ae 0xf942b98221035d 0xd4047854f0166 0x15ca059c363092e))) (q (q (w 0x26205bc3e50076 0x2cc05b83e70b8e 0x20ec0b289750a9e 0xd8c031892f0932) (w 0x18e01a849709ae 0x20542b9825b1831 0x153c0318f9107ae 0x1e41d9818b12de)) (q (w 0x126441d891d011e 0xd624b803506c6 0xf9c110803b035d 0xd4183403b8ae6) (w 0x262c4664035892e 0x21a031c8cf11aa 0x23d423a40338066 0x21e178800101c2)))) (q (q (q (w 0x68204cc0271079 0xa0c747829f0056 0x2ce3a7876105e2 0x2de26884d71b61) (w 0x3b92064c0311049 0x4941428e23009a 0x1e40cb8e5113da 0x95c56680d3954e)) (q (w 0x24f449c88eb1d06 0x49209bc911032e 0x6ea025c04b009e 0x4cc54341658896) (w 0x2b3a099c3bd0a9e 0x2140ad416d86ce 0x112c66141758906 0x86c11b8a2a835f))) (q (q (w 0xbc431e41bb84a2 0x3a3c53183ac83cb 0x18c2105c37b0b9e 0xd82110c03d061e) (w 0x1eb40008f210f32 0x82e2e485cf0416 0x26cc581872f1701 0x1a442a58af90da6)) (q (w 0x175c0ce855e844f 0x8ae2748378833b 0x252131c0f51b8d 0x8cc561409587fa) (w 0x160c02588f51222 0xadc0d981910b0a 0xa8c14086590562 0x24dc49c88eb053e))))))))) (q (q (q (q (q (q (q (q (w 0x2b34119c31d0616 0x20bc08a82ed0cfa 0x9b646883ff213e 0x21ec0e581f9068d) (w 0x98c54941f98616 0x7e441788531532 0x19f415c83ff056e 0x9cc1a341f9863a)) (q (w 0x98e43d815f068a 0x214c17c80df0465 0xffc13181f9022e 0x234418e82b9105e) (w 0x45e4a0867d04da 0x44c35183bb0dd5 0x273c39883230dea 0x103200bc67d002e))) (q (q (w 0x8ce07a81f98e62 0x7e646f811503f1 0xcf20fdc1fb0b01 0x134c00a801b003e) (w 0x13f45b0426389b6 0x9be01888cc84db 0x19f427f89651add 0xe6c0d2831884e7)) (q (w 0xdc432185d50ba6 0x290411d42778a96 0x29b211dc60d0d56 0x13e430d8209034e) (w 0x1b940cc86e70d46 0x51a0c6c54f031a 0x101c139414782fa 0x112c24688ef0dce)))) (q (q (q (w 0x135c01f417d89fe 0x19a451385710446 0x6c427c403f8cce 0x6c01041998822) (w 0x27c010c015003e 0x10fa04fc0b10936 0x5600f801b002a 0x1ccc569801b885e)) (q (w 0x183430583d304f2 0x10d42f4864a803f 0xd140e782a6834f 0xf74232845f0a5e) (w 0x135c21a90c30c96 0x1a8c00a904d18e6 0x3c7420884ff0cd2 0x19ec306860b00a6))) (q (q (w 0x12646b1401f803e 0x10bc26880148363 0x5ec0d880b10a82 0x2c2400a41b18932) (w 0x5dc139c993145a 0x12341394289891a 0x11142f18cdc84e7 0x52145c97b0cb6)) (q (w 0x2c4148ca2d0a0a 0x6c60bd84990362 0x153c01b8a870121 0x63c21d80110b3a) (w 0x34c1518817129e 0x218406f86cf1e32 0x259c483834505da 0x4646f831b04e6))))) (q (q (q (q (w 0x120201bc20f15d1 0x1b9c3348d4d1962 0x3662048c67d0dca 0x1bd400a42a78946) (w 0x2ba158c6fb0eb2 0x8dc72140af84c6 0xb365d8883c84c7 0xb3e19185130121)) (q (w 0x18aa064c0c91079 0x10d400a42dd82c6 0x340c333823b140a 0x8ee30586fb09fe) (w 0x1bf428483b50029 0x19ec63042e38c1a 0xc3e1c0801485d7 0x18341e98ad305c5))) (q (q (w 0x2ba171c2790dfa 0x632057c4ff0de2 0x28fa0c6c411077a 0x2ac44c082eb0046) (w 0xf4c306867b0a0e 0x4042011c6fb0c16 0xdd47b542eb8372 0x90e12181ca864b)) (q (w 0x3fe1ea80ff0029 0x27c2046c3230119 0xcf612d8b3d0d2a 0x292c31b81cd1f15) (w 0x96c21286951586 0x3bac19041cd8d0e 0xd2a1a3c1bb0b92 0xd9e2108e2109c6)))) (q (q (q (w 0x1c7c2a685e50e29 0x9440ca83610f2a 0xd9c5538ac303b2 0xdc4210803d00f2) (w 0x18d4110436786e6 0xdc41b385cf0b7e 0x1e45248bc10326 0x16412142218842)) (q (w 0x35e06b862c80b3 0x14a2121c8671049 0xd9e1ca807702d2 0x237a08bc6fd022d) (w 0x1840d44379865e 0x85c35840619cf6 0x1a8400a41a98d6a 0x19f437d87590dca))) (q (q (w 0xffc3ff421789fe 0x6260cb8188872b 0x2021d7c421145d 0x135400a43b38b92) (w 0x4c00c843e876b 0x1bcc6434013803a 0x98419182e08033 0x212200ec01304d6)) (q (w 0x5cc5424261856a 0xe6c02b8075102e 0x10841b580850716 0x3d453340579282) (w 0x112c4a080570916 0x19f400e801913aa 0x15e38e88d0803b 0x247a00ec9d5003a)))))) (q (q (q (q (q (w 0x74135c91108ae 0x24f200ec01913aa 0x6400e82e18706 0x3440ef401d93aa) (w 0xc5c20386730916 0x1bcc5e98a1f0aa2 0x112c33e869b04ce 0x2f9c51e40d18026)) (q (w 0x21840b1862b142a 0x1b34234894112ce 0x3441f488c913aa 0xb844ea8057003a) (w 0x9ac00e80d113aa 0x764ea801d01a2 0x123437f8ba30121 0xda415b86cd003a))) (q (q (w 0x218467882cc803b 0x99e0b38ff483bf 0x7ee00986f303f5 0x9ae412805711bd) (w 0xb364e8801d03f6 0xb8672a8db913c9 0x2be009867d015d 0xa141e384c30765)) (q (w 0x2a4c0928a91066a 0x237c42484b501be 0x236c23f88cd104a 0x376407a88c908d2) (w 0x2bc33e88ef06d6 0x74225848d0432 0xe6200ec9a3059a 0x125429440af840e)))) (q (q (q (w 0xda415b801c859b 0x5c11981de803b 0x20920efc6fd0d9a 0x34ec0ae405780ae) (w 0x576042847b0716 0x1fdc7a584390115 0x44c08680cf087e 0x206c0ae848b01ea)) (q (w 0x1a3c0ef8a03109e 0xb3c37a86e5002a 0x112c4d183230e2e 0x30f40fe86fd0a62) (w 0x45c009801d0cfa 0xb8c009801d0a62 0x16fa045c369003a 0x5f2086c1ed069a))) (q (q (w 0xf4c11d4113829e 0x376413981130026 0x19f400e808b0df6 0x237c0688018803b) (w 0x1c8417e87688033 0x49459480d9097a 0x176424580f50bea 0x1e41b5803d0552)) (q (w 0x235452483250842 0x112c46d88cd104a 0x7433e890d1192 0x664d1801911a2) (w 0x22e2108bb70551 0x19f40fd891f107a 0x6400e89a30896 0x3440fd897081a3))))) (q (q (q (q (w 0x7ec4a040d18032 0x268c02b801901a2 0x3461af88388033 0x44e524836b01d5) (w 0x112c78a891f107a 0x5f600e8019140e 0x25c20fdca831541 0x5f600c817d1e2a)) (q (w 0x640be8f151281 0x5362a7814c82fb 0x1a4c0ea8c3b1569 0x1ad47ad85230b9e) (w 0x291c17c84c9043a 0x1084075836b1036 0x11fc22586cd1056 0x74503847308d2))) (q (q (w 0x213c225811283ab 0x640be81d5063e 0x6450380d1003a 0x32a411140d182fa) (w 0x39c20783590a92 0xd041a18a4b14b6 0x122c1c2836b010a 0x741ed844b0cfa)) (q (w 0x202408a831d0d0e 0x24dc7558179126a 0x74488893d02fa 0x6450380d1105e) (w 0x2da40a6893481cf 0x296c1ac885305f2 0x112c33e848b06d6 0x24f4503882f02fa)))) (q (q (q (w 0x3444888019003a 0x6600c811501ce 0x6429889a303bd 0x268c41240d18026) (w 0x7e2068c0d10e3a 0x3aa00bc6fd002e 0x19f461e81fd02ba 0x14c0488f1f0d42)) (q (w 0x1bf418e86e70c26 0x34400c844b0026 0x4c00c8531022e 0x19f404589708033) (w 0x54400282c90896 0x4c00e84690d9a 0x14164891f002e 0x74366815108d2))) (q (q (w 0x90a00bc0130032 0x92c46d40538032 0x68a029c01700a6 0x14c466408b8ea6) (w 0x1cac70a839480a7 0x19f461e81f31092 0x14c00b80190026 0x234400c83ff119a)) (q (w 0x14e1348b8e802f 0x5e00c83ff002d 0x237c412853104e1 0x4c246844b12ca) (w 0x12d41804019802e 0x3cc076816d11a6 0x112c4b288250202 0x5c00c86a7091a))))))) (q (q (q (q (q (q (w 0x3545734019803a 0x296c03c8359024a 0x376407a801d0032 0x19f400b88ef06d6) (w 0xd6452d82428033 0x642c7836b159e 0x123433e88ef12ca 0x4c00e80170896)) (q (w 0x5e00b8811119a 0x2ffa00cc0ed173d 0x144c00b401d99a6 0x3466318a14802f) (w 0x1e0a073c4330029 0x2d0c4cc40ed8712 0xa041c68a7481e7 0x180c1b78afe8203))) (q (q (w 0x6e40ec41139cea 0x944722411780d2 0x84c150414d8c02 0xd841f94151853e) (w 0x1f7c0ca834d0f36 0xbc411c8e8f1416 0x1a440f682830b7e 0x520aec4bf098a)) (q (w 0x191c33386170336 0x9ec0d7416d8c9e 0x123c6348ced0cee 0x5e633c800f0896) (w 0x5f621884370029 0x23720cdc4bd02f1 0x9b400a41a39022 0x6b638381ad132a)))) (q (q (q (w 0x2bda0eac70508c1 0x182c05c41df848e 0xf045b18435002a 0x32ec2ef816c83e7) (w 0x7e617b86a882db 0x7f61b783750585 0x84e0cd9067127d 0xd820b6c69d02d9)) (q (w 0x84c0474223805e 0x384150419b8336 0x2372109c3610446 0x26ec56442338062) (w 0x75413d84831cae 0x146425e8ced08c2 0x4c0cd848d0896 0x13dc27e86e88477))) (q (q (w 0x66c280823a848f 0x92e38982888477 0x140400984bd01b9 0x3720cdc19b0476) (w 0x36840cd40dd8026 0x9a638982728477 0x66e0cd82cb0475 0x247211dc0971509)) (q (w 0xbdc3b2426d9d9e 0x40e4047427185e2 0x20ec06f893f02c6 0xc6c0e742a990be) (w 0x2fb40ed42c39896 0x68e0d182a88593 0x3ac33880591af9 0x4c1044059810a))))) (q (q (q (q (w 0x8260098314810b 0xc9a051c0130145 0x4c5a642a98026 0xc560098b4685c7) (w 0x145a11fc013047d 0x4c09543178026 0x96600982588257 0x99205ec0130179)) (q (w 0x4c0fb42658026 0x8e009802283ef 0x6b2009c0130119 0x23624684d9048e) (w 0x34845fb856b0b31 0x36840d141ad8896 0x16602c815a8347 0xc9e18d8325822a))) (q (q (w 0xd060db822f03b5 0xd0e4fd81b71d15 0x68a1afc48f0345 0x1bb40b243618212) (w 0xe0e1ef8a1882cb 0x26e433c8a4d15d5 0x30d4231438580f2 0x1084225838501aa)) (q (w 0xe2e15d88da870b 0xb3e00786f9059d 0x6b21c2c3850715 0xe1451041ad822a) (w 0xe161af81a306c2 0xd7c33c81ad1199 0x19e41c181a3070a 0x68c1b0800f06be)))) (q (q (q (w 0x27340b283de835b 0xa3448f41658172 0xe140d682cf1242 0x23520d6c35f0346) (w 0x2382146c9371022 0x204441242cf9022 0xe1640888da8707 0x5e46288513030d)) (q (w 0x91c09541798346 0x415c5a5888509b2 0x16a40c1412b8896 0x2bac67581af00be) (w 0x234473381150622 0x3c49b893d1286 0x61e0958a5f0cf2 0x13f412384d70029))) (q (q (w 0x61c4088260835f 0xd7c0cd812b14be 0x26b2095c1a3035a 0x24f44a18935199a) (w 0x4ac1ef868d0e22 0x6b41af86790336 0x4ae0d1800f06c2 0x206c52f82f91411)) (q (w 0x20bc0d780dd09b2 0x20c4344853681bb 0x20bc41f817101ba 0x6b40cd812b1072) (w 0x3c0b240dd8346 0xd7c1b080dd02f2 0xcdc07f412b8346 0x2e427f86f70122)))))) (q (q (q (q (q (w 0xd7c06e812b001e 0x2460d182cb0346 0x2e665c905510ad 0x209403c8bef1091) (w 0xd840d182bb0136 0x2344387828881bb 0x2440d180dd0576 0x2ba048c1a30596)) (q (w 0x2a4c5dd82850446 0x37626587ad0f32 0x8cc4ac809d127d 0x3fe048892f0cc6) (w 0x2eea095c0df0721 0x4ae09587bd032a 0x59626184cb075a 0x217a0b8cbd50f81))) (q (q (w 0x25bc4bb83fb02ca 0x240c4b18091125e 0x25bc4bb80ff12ea 0x5e641d891d011e) (w 0x61e2ff84ef1605 0x25bc4ba80ff1239 0x4ac0b540ff92ee 0x794189412b8816)) (q (w 0x1b644bf8cdd01c2 0x4920cdc77d0f1a 0x282407f41a388da 0x3fa0bcc17912ee) (w 0x3a2a07fc17908a6 0x5e6276897f0db2 0x6b63488e8b1321 0x171c46e8de11bc9)))) (q (q (q (w 0x24fc21084bd133e 0x58c51e891d0466 0x26f4119885f127e 0x3fc366896f12ea) (w 0x12da130c83b123a 0xadc5b4894d006a 0x1c9449f86ff0332 0x3fc18e826112de)) (q (w 0x256413088dd08a6 0x20ec39a8a90866f 0xcde19b826108a6 0x24fc42f84c904d9) (w 0x4e2136c96f1076 0x26ec4f581590216 0x1b9435181e70a32 0x36ec37f867f063a))) (q (q (w 0x1bfc18e85770dce 0x3fc130833704da 0x984136850711ba 0xef42c940ff81fe) (w 0xada085c54f0382 0x20ec48e80df0722 0x217a09cc8dd10be 0x23c41d807917de)) (q (w 0x1b3c40a408f923a 0x20520acc83b0eae 0x98641d80df1bba 0x3e4c01a82a51299) (w 0x1b6c13080a10fa6 0xadc03c885f02b2 0x24fc119871312ea 0x3d448e80ff011e))))) (q (q (q (q (w 0x20ec09c88dd0636 0x17c33383ea806b 0xcbc6ce8593131e 0x368401a405f8382) (w 0x167c2fd8a32806b 0x41b2047c6390c6e 0x3fe23583170412 0x29200cc0e90031)) (q (w 0x2961978e2d0822 0xa82074c1cb2029 0x213a09cc29d1f0a 0x217442b8863013a) (w 0x72e04e88cc82b3 0xd2119c2bb0069 0x285c53e42618596 0xd41c580350122))) (q (q (w 0x58c1608cb884db 0x24453e815904da 0x72a0acc035001e 0x3c48a891b0576) (w 0xd40488a7d02b2 0x415c01a82bb11c2 0x7da048c261006a 0x10846368421152e)) (q (w 0x24415d803511b6 0x171c8624159806a 0x4242b589a70ca6 0x32e4671850d0a2a) (w 0xd4007815902c6 0xd2007c0910d36 0x26c0078091a09e 0x415c01a82cb006a)))) (q (q (q (w 0x9142b3400f806a 0x3c01a88db11be 0x20aa0acc0910466 0x247c4278261063e) (w 0xd2007c00f02b2 0xa42007c00f20ae 0x5f42a2854709ae 0x3dc43ff8497145a)) (q (w 0x146446687110d9e 0xd415d800f006a 0x3c2b38034801f 0x3e04880350576) (w 0x139417481fd11e9 0xdd421085d90d22 0x27ac6dd8d168123 0xd20acc8e11746))) (q (q (w 0x5b465d41098212 0x4114550810882db 0x26e01a809b20c2 0x28b41488b050029) (w 0x3dc4058c4970162 0xd4007870f11a2 0x46405c400f8136 0xd415d800e8137)) (q (w 0x2e65668aa0801f 0x161203fc7bd00fd 0x29041544109846e 0xd20e5c7590c26) (w 0xd4165800f1442 0xd60dc8afa801f 0x2c20dcc51b1309 0x283a058c70d02ee)))))))) (q (q (q (q (q (q (w 0x369c068417780a2 0x2bbc1e88c6281a3 0x324c06881450286 0x7de3628c628287) (w 0x3f2119c20f2031 0x13a4092839b0096 0xa7c1428a75040e 0x91639d842119f2)) (q (w 0x59c130c25d0691 0x3641038ee116e2 0x27dc50087a9048a 0x1dac38f8e8b0eda) (w 0x91667c87650ed2 0x156c067825d0c71 0x1dbc21084b1171e 0x237a136c7190f42))) (q (q (w 0xa960138291856e 0x9b402e42a9801e 0x36414e802b19f2 0x387c22442bb853e) (w 0x6843a6854d0cba 0x97470f8bfc8583 0x156c2ac86390cba 0xe6c02780cf06b6)) (q (w 0x33e415d806716e2 0xa7c01580d90582 0x91434c8283053a 0x13ac36840cf8842) (w 0x13140cd42bb8bfe 0x13a476182a91cde 0x91434c82bb019e 0xeb2067c42119f2)))) (q (q (q (w 0xac391805d083a 0xae14f80d9053a 0x19c5b8855b1e25 0x1954348829d0056) (w 0x116c4cc84e509d6 0x33e406786010b86 0x1a0c085405d8842 0x33e42b88551092)) (q (w 0x33a085c2b7119d 0x17342af42cb81be 0xa7415186590596 0x17442d85f71852) (w 0x58c068405d8842 0x34667c87690f06 0x6841bf879f0e99 0x28f4166806f078e))) (q (q (w 0xcde2108cf90252 0xd26037802f16e1 0x1dc40b382610961 0x1d543a883370f3e) (w 0xb040d080070e9a 0xd242ff86010842 0x1dd43d340078542 0x22fc31c837f04ba)) (q (w 0x33e47fa82cd0b96 0x9862ff86010842 0x4945b880c51741 0x9745e584b08583) (w 0x1ea43d687730f46 0xb0408f80c71c1e 0x33e4136826102ce 0xd242ff86010842))))) (q (q (q (q (w 0x12c1cd40c78542 0x31c003404b80ce 0xbbc16982d513ee 0xaa4068869905a2) (w 0x1084025805d006e 0x80c25840078c02 0x3a2c3d189f71ce6 0x1c34882f104e2)) (q (w 0xdc67c86010bfe 0x12c2003c42100ba 0x6841e6874d0f3e 0x156c0ff40c79726) (w 0xa841a480c7083a 0x116c27284eb0caa 0x33e415480d10b86 0xe244cc8421006e))) (q (q (w 0x2d4422d8e8a818f 0xe24063811f8d22 0x108402e8037000e 0x18e43b8825c800f) (w 0x3b841e78075040e 0x108467c8a3d059a 0x9742aa8638818f 0x1ea405f87730cba)) (q (w 0x59c1658b7106b6 0x3be44fb80c70242 0xaa4068869905a2 0x37c210803719f2) (w 0x174003829701b2 0x2fe2ff86010bee 0x81c4fb862113c9 0x1a4417882711d16)))) (q (q (q (w 0x33e430085ff017e 0x364210805d006e 0xf3425840bf800e 0x1e142758c630f3e) (w 0x34417f85c30efe 0x108401b8cf90552 0x2fc4cc8389023e 0x17401b800701be)) (q (w 0xadc46d40078842 0x1e4868007006f 0x238202ec31f10c5 0x1e00380bf856e) (w 0x31e1ba80670735 0x2b7c73a84e50055 0x8a412286990506 0x108406385f910b6))) (q (q (w 0xe240d680d08057 0x17e4114885b0056 0x1b2448680370842 0x2342003c007017e) (w 0x2754003802b856e 0x108419c8a14800f 0x124c340844b20c2 0x1c46a826b001e)) (q (w 0x139427587c8818f 0x285451e8ee101be 0x34603c84731542 0xb8a08fc44b01d5) (w 0x542090c33b0476 0xdfc4fb87a71f06 0x48407985ff0f92 0x2ffc025827b0066)))))) (q (q (q (q (q (w 0xd6452484731652 0x1084013815f029a 0x3440b181670fee 0x2bbc1e584bd121a) (w 0x1444007807916e2 0x29241b5811f09c2 0x3440b1802710a2 0x58c430800f121a)) (q (w 0x31c003890d01a2 0x12e043858a8067 0x25fc25f8e8b068e 0x5345b8847315de) (w 0x1e43108421007a 0x21e52489a90d22 0x13941a3804b13c9 0xf431089a9010e))) (q (q (w 0x243423980330d22 0x1e45b884211492 0x1f22019c007029a 0x3b8406f84a107e2) (w 0x11cc5508a15147a 0x29ec025ca4900f2 0x1c486803300ba 0x17682881fa8067)) (q (w 0x1f22019c0070066 0xdbc56f8aef0d2e 0x11cc02581631492 0x2dc42fc8999079a) (w 0xe24505408780f2 0x13944f28b930506 0x266442d83cd010e 0x17645b884730bf2)))) (q (q (q (w 0x29241b780790842 0x2434025816310c6 0x3a2c16880908097 0x29247338b2305be) (w 0x11cc210803d0bb2 0x2434025831f10c6 0x1c02e80070066 0x2ffc06584b88067)) (q (w 0xb8c0428359198e 0x25c52d8781007b 0x56c1b5838105ce 0xc6c340811f02ae) (w 0x12e257844b0a9e 0xa840ec81b30201 0x13840c186bb031e 0x234407a84af0096))) (q (q (w 0x214c03c80df024a 0x4dc49a854f001e 0x24f449b81cd1012 0x250400780b902be) (w 0x12e0198943000e 0x164270834314ed 0x57c07a82ef0636 0x2a8478c812505b6)) (q (w 0x23442bb807901be 0x12bc42984731272 0x250c4a0804b001e 0x12e0038033127a) (w 0x814745825103c1 0xad420a81e50986 0xba423980df174e 0x16603c86910c42))))) (q (q (q (w 0x17649e893910a6 0x1e6c390817703b1 0xbf435a87690536 0x7847bb408788e6) (w 0x174025409184a2 0xce00380331286 0x3c025c687039d 0x324c06a8c4480bb)) (q (w 0x318c3e48bff0e36 0xd64034807118ca 0xdac532839b078e 0x13ac25e805d01d6) (w 0x285429484e109ca 0x534210883508e6 0x20f403d882d0896 0x29942b5803c8173))) (w 0xdac1c0809705ce 0x1a04245815b02ae 0x1ec54f0896 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(2,8412152194057900466201),(3,9372026976505222832168),(4,56631425687559),(6,1805979735667294212),(7,983093),(8,2854838430085455234852993545599158465990041625),(9,9445881518899704086700),(10,14631420108),(11,17114521721),(12,10268876934),(13,1085491219885859020),(14,8449599697538193670292),(15,633902378285785688437067071670),(16,119860593524789),(17,1148550411634614312),(18,1085494519158644788),(19,16979533911),(21,15033172008),(24,16980385975),(25,76775644991574217492701209),(26,3800452665382795550727),(27,16107044904),(28,77078356016770753403199529),(29,4787215711312213236697871264686121),(30,23112671044177686758426537817982564848380049891401),(31,5111788738564051705308681278496809),(32,1010191112391524742975638306882),(33,17047003262),(34,1148550411634647254),(36,594280437755906915858330755089),(37,819738703185748009),(41,1744467985108494335787663125266436),(42,436900845800628241),(43,1008906382290690101),(44,2576175538829648931558838912655385),(45,309519165554809381754111377437),(46,100065759109161),(47,5172623588277066692124414475427880),(48,77077913371533558714646569),(49,1035945574253969430),(53,1108009218291195975),(61,9334737104521325355032),(62,8855446058464407855239),(63,2028456383997481747951180197199876),(64,153825244147672148165283821447890308579337),(65,68726724984883),(66,12483674284),(67,93547249921238058656281232940617538218084760964628484),(69,14905419600110310170628),(70,1139543212245655767),(71,170159960956100154507344685960306933383216),(72,4686022496002326732808),(74,9445818463005751959728),(76,684615321202122776),(77,69516998200521513880592409),(78,4685981958111478079561),(79,633902378027459205560395833397),(80,9445818456959444811921),(81,12685000756),(82,633902377658524305943591780495),(83,633898146602546530435076145214),(84,8523359615945275932725),(86,16980090932),(87,119988581136676068924792850),(88,16712081633),(89,973058653721331985961728704552),(90,68727664648261),(91,1013431426018902040),(92,206912783097662267458087135082439600504856),(94,77077544414123640489361580),(95,17046683688),(97,314474553079705560948094083081),(100,123705259687960),(102,138847336247944987162983787179521521811460),(103,1071912793118408732),(105,2150185503940344128653622616727572),(107,982950687764323439362969903125),(110,1393940871248974858511862697911946785419665433),(114,1033125766064871882756),(115,1085487370991141009),(116,621515419966475741585923424297),(118,314474250737655754643588087836),(119,123709420339286),(120,563017030140936269),(125,38388006589401038250483720),(127,9445872508950931800224),(129,2576175536713659888931101622157374),(131,8523368657784918974599),(132,499956190064197679),(133,14362001448),(134,2535578529251724983796537707946037),(135,1080982120351064196),(136,8707908163813708087502),(137,572013784035090505),(139,463910896545333255),(141,1182071540700742911100902374766373612128714758),(145,12281839688),(149,556749807026042494438337089338391289602064),(151,963839045505884213),(153,127008962027560),(154,14499438108649850052614),(156,262463237560104336745761579014),(158,72846303883324159557943441),(161,172882219891462712570256426164636120104989),(163,9445746380120664449076),(165,56631627227183),(166,4685981954811332255785),(169,171520924371664293196915263360373226676242),(170,152464114680003253823326610698850307424272),(172,77380107928443269334351998),(174,21104030011613884623624963593869893673),(178,170158797617892900150191289141105355104281),(182,633901773564580930594052374703),(184,1416236171929756455955419371997393741968252949),(186,69521425955105634350530710),(188,38388006936214497804107820),(190,123709689569425),(191,170161456337575601869779096912309474443270),(192,68725651152941),(194,37782953708079925550268453),(195,572025879736803407),(196,30528587021051370249035817),(197,1085494519159013581),(198,42540468488705282509891115557338988584),(201,436896997912944648),(204,77380661375804778315612350),(205,1416267478904332752227632456591638303437398041),(206,563005485335617581),(207,1044961022799544429),(208,10773348923201055662084),(209,3505273226206736711688),(210,56630687965263),(211,77380144857960215316136109),(212,68727664771117),(213,125905692565556),(215,1031448024693031127),(216,140753663434905),(220,17614299425299583524083711711071748162),(221,4612194980714175127593),(222,1324114368627269638),(223,127005338427432),(224,127005875298344),(225,170158797699039872445431060293658591100953),(227,887284450722586697),(228,563003285104205849),(229,633902378027490735708811419831),(230,594281038787686289516949348369),(234,8117540285410637439029),(235,4686035973815725793318),(239,345767763420896643920425420857400486051990),(241,9408924972111030304974),(242,68723436593172),(243,140202833830071),(244,67625804152854),(247,34156176123121502349762585),(248,59380540940324),(249,9408924968811891458263),(251,8214690364031748017890644839678018),(252,562979093499682836),(254,17614360255191490793514664174337335317),(256,1013430876934627473),(259,14647043593583743614985),(260,1564844),(261,11419241682132122102779394201258668717117832241170),(262,29140346839060),(264,4686031507602916499503),(265,97926681079911213450018841),(266,4685981958108189401125),(267,9408924968811555815614),(268,8523409190731657134287),(269,563012083211083824),(270,563009333559205917),(271,1085494519158989007),(272,171523084407761882716683370577889256087577),(273,1459221259950268453),(274,563005483926495240),(275,21104029996760417836154294109888528428),(276,572019281995890735),(277,4685936918815997894663),(279,69825900978223),(280,490921499461754888),(281,62129789444141),(282,1085494519158571117),(284,110016861775403971802210345),(286,118760409899029),(287,140204712976609),(288,170158797780117511030789220672765228630020),(289,12214239256),(291,1031448024693047511),(292,4415717708106377011541859512675432844937445380),(293,16175079639),(297,40878122108415084103726418137956098056),(298,37783433071195672006500360),(300,139104396026033),(305,33551602465282556351012870),(306,995409879542931508),(307,436889297707237393),(308,132506252402848),(311,16980385864),(313,1153054010859249824),(314,77380587593332631719485585),(315,2555893128923655251886275522215961),(316,16174686248),(319,549493036447866899),(323,963853888912793621),(324,140753663434967),(325,144296839291685567187284862469377897078809),(326,126458266435680),(327,7969556449176353939497),(328,16912449576),(329,572025877454987272),(330,105785695184723516353790014),(338,68177841807400),(339,53882311630898),(340,68175559827496),(341,9150616447001911697425),(342,88859811116179601865359365),(343,9445872501804441993404),(344,9408947495606456778942),(345,68177841971287),(346,563000534513197081),(347,1499176),(349,572024230469443663),(350,684615866931126296),(351,172884213875445636268416117091897860112430),(353,633900262407108211587747848233),(354,7969556451925133008937),(355,1459221260285812740),(356,2271892336428437271148201213296648),(358,2515281263460538589216845594886172),(359,139653077983358),(364,572025879065714767),(365,18777495630917637206067979594068467732),(366,508960089374433305),(368,1393940870584299983679428142381370126870364188),(369,16980091054),(370,504463087085592613),(372,563017031214342189),(373,463910897015136263),(381,72541157635654984176836632),(382,68725651234869),(384,7969556445325311778857),(385,490925348289355796),(386,77380587593332631518183569),(387,16643981364),(388,216195324518277127),(389,1148550411634606176),(390,144295842390971137499199812168315419279364),(391,1040451375120089287),(394,140203907670193),(395,139104395952302),(396,171520924209432253768833766933943132823556),(399,563003283292266521),(400,170161456479584663999728471862468642512942),(402,69521425950588290358050857),(403,8486502191233452212265),(404,4685981958111545188425),(405,172884213875445637779794806583364554342428),(406,572024229798363183),(408,77380661375799826956157078),(410,9297978727659450310676),(414,376371555339239573461573763089),(415,1010193228122421062063626649629),(416,572013780679335944),(419,170161456479579710728414046813134543822889),(421,262470492369517729969126883367),(422,277331515718263861816842534956),(424,33853944789819433645621292),(425,9445872500154570563729),(426,76473450466229845768126668),(427,314474552821343049278430756884),(434,68177841807427),(435,5841574154027289832412287569428489),(436,426024),(443,97927603583770076715204657),(444,140204645539964),(445,309519165997544756919495245870),(446,454903698095841285),(449,123709487775768),(450,131956496588912),(451,20771479608897131142536893335381155860),(452,69826370838587),(455,968389382498730167),(462,314474553079813667132507963450),(467,558512881160347676),(468,9076811514592278274198),(470,15053020595190753755202),(471,45943793340334425132761112),(472,463926289104052231),(474,139103053660364),(475,132506789388328),(476,563017029201076269),(478,128108608659496),(479,139103322169540),(489,132506789404712),(493,1117024664621465641),(496,4686035973815725793288),(497,1012754941233068545756077727769),(502,5172633493306766826251792895574064),(503,123707339964488),(506,122106119953543011462660140),(508,3726571094802340061209),(509,572019280922140745),(511,1499188),(513,33854018585813373099032620),(514,3173159772537013551108),(516,2535578531065519451496867065626632),(520,9445881510652964102334),(522,572025879400980509),(531,139103322161238),(532,38387970114800438842490927),(533,2150158270771006118228082464849936),(542,17614360203194986275473738957488185362),(544,139103322169497),(545,191869007380526),(550,1365185175439756402694),(552,572025875709927444),(554,279806489139381418888288976900),(555,563003284567531545),(556,139102583201820),(557,572024230469304367),(558,584376917884796147473044504628),(563,11601851326022682699033247564116769755898589626374),(567,508963389251969103),(569,548905),(570,2576175538828173128982547298197510),(571,1765463832702189584),(572,5192853998656005970490258956165140),(574,1139537163924217958),(575,876630),(579,110621398517234025747955790),(580,125351506649129),(585,139102583701625),(597,2662705),(598,184665178854596613),(599,1139533865389334624),(600,98531217821736868141146180),(601,238713322185367569),(602,138550679412789),(608,572019281995980887),(611,1301576577401798660),(633,311992929976338370547801489474),(634,463924644199129120),(641,38388006936216145125294124),(668,2576170584953502769928000296812610),(678,213861857525859),(688,563003283292266516),(693,139104328851662),(709,262473514794756239832709087236),(712,563017027187785773),(723,20771337599837721755763337266649415684),(730,68726725271643),(733,7181492294),(734,2474706541639984282934696663859250),(735,68726724976693),(749,13429788193594314162220),(750,3800421132488487018521),(753,238718270792998917),(755,426008),(762,328791911534084101),(771,238706724847099912),(772,13503584177088541343790),(776,119989688017884433942257673),(782,8275532640176109835900290660417602),(784,4612235519709502054408),(785,1144046262788145326),(786,1144045712428351662),(789,508960089374457885),(793,38388006967750141965844546),(797,118209782366374),(837,38388006967747942472499229),(861,1139536614974398628),(862,20771337609746077662833545067477958688),(864,529876724821110505599297830978),(865,77078097798420454123036742),(866,572025877320769606),(868,131949919002691),(871,328791911802544145),(876,69827377741871),(880,138546787385430),(883,1153061708313116862),(887,117656200806486),(896,123709823836368),(906,1751936540138848260),(907,17114734799),(909,1787965337157812228),(911,1751958533056086060),(912,1823994134176776196),(918,138553766846531),(919,56631426015279),(923,3186967),(924,314474552821496187609552420893),(932,3318049),(933,3350817),(935,3219749),(939,1013423728363749521),(940,1148550411231813822),(941,3252519),(943,3350823),(944,1769972931565568044),(945,990910679103406228),(946,1783483730447679532),(948,1819512527466643500),(949,1842030525603495980),(954,3350833),(956,14352044320389790793794),(957,14499618272979467206722),(961,37480611392548597035008028),(971,3219781),(972,3252549),(973,3318085),(977,3252551),(980,14942340130748496445506),(982,14610298737421724516418),(983,1801492083522560018),(984,218259904036963),(985,224307217989731),(989,55531578957860),(992,222108194734179),(993,3187055),(997,3318109),(998,33854018585804027250196524),(999,3318111),(1009,29139474259987),(1024,39585975574549),(1029,418863904819781661),(1032,15101255863),(1038,11953940563712092479558),(1043,548888),(1056,77380587498685011130130452),(1057,4612194980714175078420),(1061,2951807851951936446485),(1074,17614238573116594006839822203404607492),(1075,1253428),(1079,11732701255109542625326),(1083,69827176046639),(1087,123709488152729),(1098,1153060609002791128),(1105,119989097659022580941733892),(1112,12819284140),(1125,1035883992945205269),(1142,454900949786730537),(1146,2150098844208105591415721020260358),(1147,8389484636),(1148,563017031214809165),(1158,16107004001),(1164,52232104517700),(1181,508946893221715985),(1186,3173213815732541898756),(1187,13429734148748914237484),(1194,68725852823612),(1204,140754603065569),(1213,463922444504809545),(1214,436896998114320454),(1215,69827377741886),(1221,463922444504735766),(1227,135805122830438),(1236,69827377619015),(1239,572025874367619093),(1240,138549270642784),(1242,212947752088533837111596621844),(1247,262472306053458114634320543810),(1249,563009333156831302),(1252,69827377635407),(1256,1253416),(1257,10200875032),(1261,238713322386694149),(1263,9445872508951536042172),(1264,1153060608666992819),(1266,262470492037476332793191841836),(1267,572025878663061551),(1269,140202833264782),(1270,454903698095767557),(1271,139103053660188),(1277,572019281996005438),(1278,140202833838288),(1279,56629546967087),(1281,563017030140600349),(1284,69827377725500),(1285,454896551270432809),(1287,11953940559863398596612),(1289,572010484829143110),(1290,508960090515644448),(1294,4612140932571314167849),(1298,2150190453584585897409895756611588),(1301,454892702644117542),(1302,1153045214363582624),(1306,68726255132717),(1307,463926291520200745),(1309,1153025970023956541),(1310,508960090381426720),(1316,4169401049959085973529),(1317,360328107062009881),(1319,16912310332),(1321,15089733919008555704326),(1325,328801260268757017),(1335,572025879736918076),(1339,572019281996005414),(1340,4415720431528954822450699637223627376784908314),(1343,562979093835259945),(1345,1080925486777049109),(1348,328785314934104086),(1351,819724959559196725),(1353,562979093835128857),(1356,238708374383042582),(1357,572025878662783005),(1360,328785314934104084),(1363,3726571094801937383449),(1377,328789163828887577),(1378,1143983578141630485),(1383,118761685811348),(1388,495452589698629654),(1391,572024230469492830),(1397,1108004270018969750),(1399,508960090515800137),(1404,314470321470415540720478142508),(1405,463922444504735782),(1409,69827377872990),(1414,391835709247488007),(1416,4169401060405856100425),(1419,609133602644441497256705409062),(1420,77380661150554418940813350),(1421,1108009218291196054),(1422,9445872513900143747260),(1425,572025879736934494),(1429,563003284903239712),(1430,69827377856604),(1431,8892371100950437871782),(1433,51133398310982),(1435,495452589698654246),(1444,269902968640626434001976442908),(1448,69827377872958),(1451,633901773564567414845756317716),(1458,508929300297359377),(1460,4612194980714644938793),(1473,1751951388109856789),(1479,3173137230899041058820),(1481,307042076661112988414421516332),(1485,572010485097168925),(1489,1564798),(1494,68726725288027),(1498,68725651234845),(1507,14942159953224739758086),(1514,67294743390343628106073905321132367893),(1517,7584178256),(1519,307042983687519092713074475052),(1521,141295700902000),(1522,77379738971042150021128352),(1526,33853833920188962826453008),(1528,2271892347914856037619194541916176),(1531,1108005919353659542),(1533,4899495977),(1535,120960709066900),(1536,120960708673605),(1539,572024229395554336),(1550,851278742642139177),(1551,2576143349063638848935083852873732),(1560,8892375605650314944687),(1565,62128782958640),(1573,1153054008510218385),(1577,9445872508951535780027),(1578,9445872513900143411373),(1581,563003286043729945),(1585,122408425186410819356295234),(1586,119688342092277903713206338),(1587,436900846203641888),(1608,10847144908894574551076),(1609,14905446626656480772125),(1614,140204712927415),(1622,68725651431484),(1629,9445872513900143747292),(1638,572025879736918108),(1641,125908712800453),(1646,17614177713508382658974751463701684228),(1650,508946894630887441),(1651,508946894765105169),(1656,436878302859436054),(1662,1148550411231920273),(1664,69827377520690),(1667,5839020054),(1670,391853304252145685),(1672,589876),(1680,9076770979996205965462),(1682,118761350340756),(1685,9445881507353825247377),(1700,114905475432540),(1701,1012666085185398941849200246788),(1717,69826572509251),(1747,436891499951816733),(1750,4612235519709502054470),(1754,563017029805056045),(1756,563000534513369133),(1760,563012082607030308),(1767,262470492332655769768214151186),(1768,633902376145341804362129260566),(1769,4686036006804967399511),(1770,572025879535558743),(1771,16912310364),(1772,140202833797270),(1781,139103322169492),(1782,168797668190788820784223236571619326476292),(1783,463893304023654407),(1788,463918595274121235),(1790,495452590436966473),(1791,495452590638293065),(1793,66496380738436621734060102),(1798,463918595878494230),(1801,88255274414892394825711620),(1804,4827785482278566801817606686490711),(1810,140204511772897),(1815,2576128491667288936085707345477676),(1817,10847144905045612494854),(1825,32038674249289998237229062),(1826,508967237542551600),(1832,454892702778335252),(1834,262472305979671133941301526556),(1836,1153051809486839968),(1838,572024230469533775),(1841,119687567288493311217205314),(1843,572025879736934462),(1850,572024229798355023),(1851,391858250309730311),(1856,68726724984891),(1857,328789163828871193),(1859,2150173129678439523142843855552528),(1861,477416199010238508),(1862,15089896041998809366534),(1863,68723436593188),(1869,463918595744276548),(1875,279808000370424893023302664236),(1877,4612194981816908029993),(1878,69827377856572),(1880,1328598175166021636),(1884,4685981958111746515017),(1887,495452590168531017),(1898,441397847553171506),(1900,572013783632502857),(1903,463926292795170823),(1904,436891499951816712),(1906,252559716803036370987714134020),(1916,69825297096763),(1922,14610330271413866733609),(1932,238715522013962260),(1935,1153061709118423223),(1936,391853304319385607),(1937,15033172020),(1942,1085497268072390852),(1945,108099036849946628),(1947,906210194089666827543739220009),(1948,10805313560),(1950,69827377356839),(1954,391835709717291015),(1958,10805313564),(1963,1153061708514443439),(1964,10847149439983603220503),(1967,563012082606833700),(1971,14462711280079942778886),(1976,12215132256),(1980,391858252457476103),(1983,572019282331172911),(1996,1139543212379906212),(1999,2150175607069896720337864199553028),(2001,572024230469533743),(2006,5172633493308612027649046307143830),(2024,2150098844208105591414070947512326),(2028,2039860),(2043,8892267488468502978696),(2051,69825095983126),(2052,30830043577577798159613956),(2058,1130507972356915350),(2082,100059115102229),(2092,684626314707345432),(2094,3578997142212260896793),(2123,76771438561924826987307033),(2127,15033639008),(2138,328778717394550801),(2141,1076482913400971337)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2742652 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x54405818f0d75 0x1384285851115de 0xf60af854f007a 0x20c40cb81430545) (w 0x11cc82c831b007a 0x45441c814d106a 0x20bc41e883f1036 0x3002063c0070066)) (q (w 0x20c41c088ed0ad6 0xc6c270803d0916 0x4fc0a0905915de 0x45422586811072) (w 0x20f4063881b01aa 0x1740038033105e 0x20f403d882d0172 0x20e4003882f107e))) (q (q (w 0x88a01ec0331066 0xc842588e8f0b92 0x13a43cc87a30ed2 0x28546328c6309ca) (w 0x2e634884211656 0xf4063ca9b1035 0xf6019882f107e 0x2bbc29381d11015)) (q (w 0xc94270881b14ee 0x39142bb842102e6 0x17418d809d105a 0x20fc01e85f905f6) (w 0xcc41c8007105e 0x3c00b8492800f 0x15c00382b711be 0x11f44ad4033856e)))) (q (q (q (w 0x27622c8860807b 0x3c00b80270071 0x1c00b809c8073 0x32e007803320ba) (w 0x3460f2823d05f9 0x1b34065822110a1 0x41742398007002e 0x32e0078033121a)) (q (w 0x3d140e180d91f3d 0x11cc4ed8aa11656 0xdcc0ca8e8c81d7 0x12fc1cd8cdd075a) (w 0x11cc28e8521098a 0x3ce07580790326 0xcc82e80cb10b9 0x40682e809c8197))) (q (q (w 0xe00180fd0be9 0x5aa07ec0cb0055 0x104c525411f898e 0x59415a412186da) (w 0x23ac49c8853026f 0x3f409084af1282 0x24f400380171246 0x262a065c00f0196)) (q (w 0x26207ec3711ba2 0xfb20a1c00f075e 0x132402d868f04a2 0x2c4202dc2f91406) (w 0x173c3bd414d897e 0x1d0c3e187451e6e 0xe7c1b6881c82a3 0x5463a2879702a2))))) (q (q (q (q (w 0xc8c0a1805b02d1 0x544419867b067a 0x108404c814d058a 0x209c41a8017105a) (w 0x1274019800f0d9a 0x5c41788390d0e 0xce00780cb000e 0x52c1bb8a3507e9)) (q (w 0x1ea4047858b0f32 0xa61cd80290f5a 0x161402681d31c85 0x19440f485fd0302) (w 0x36b417e86310c72 0xe6c01484c50b9e 0xcc23783711d36 0x20b42108099029a))) (q (q (w 0x209c41c8835105e 0x3c00380170196 0xa63408996800f 0x1ffa019cdeb10c1) (w 0x1234385803106a6 0x16c1ac8ce480b7 0x1464370808f877e 0x109c49840cb800e)) (q (w 0x32e00380cb0287 0x296c07a836b15d5 0xefc06a8359024a 0x1a0403c848d1bd6) (w 0x37c17c89b48297 0x188c2e480ce82af 0x1a4411688771efe 0x5964088848819f)))) (q (q (q (w 0xadc464415782ae 0x26fa0abc15702ef 0x3a2c58188771876 0x173c2618103073a) (w 0x37c20a82b503ca 0x1ac67341038d22 0x1d244bf816b09c2 0x1ae28c87691d16)) (q (w 0xd640598ce508ed 0x1ac17880d114de 0x1a441748103019e 0x55c14682190052) (w 0x2fc246844b0a32 0xa0408781de80d7 0x3404099854f077a 0x242c39686850382))) (q (q (w 0x1a9c03588c911e6 0xadc424406b8216 0x32c03580068167 0x1c02c816480d7) (w 0x1c16780cb00d6 0x76414c82a6819f 0x1f2c5078051099a 0x1da43cc87b10e36)) (q (w 0x36403c84730eca 0x1e431082e9010e 0x164428405181b2 0x32c03580cf1266) (w 0x37ac370405988fe 0x106c29c89fa80d7 0x8a410884290826 0x83410a82a28197)))))) (q (q (q (q (q (w 0x35406f8032819f 0xce2fc8233019e 0x1b3c28c805b0dc1 0xa0c74586d280b7) (w 0x17e4076829f0caa 0x3c28c80cb00b6 0x35428c806a80b7 0x1c0a1803300b6)) (q (w 0x33a019c0590d92 0xc4470405b8466 0x1c019897900d7 0x8a41c989fe8067) (w 0x399c0f281291d16 0xe6a065c69105d2 0x26fc0fe89c90102 0x172434888f91646))) (q (q (w 0x33e06c85f90c66 0xdd41c98b8f024d 0xbc4745822913fe 0x38406c80cf12aa) (w 0xba45918e670196 0xc0d040cb8d22 0x1d143a1874f0e6e 0x19641ba816b0542)) (q (w 0x8a439789ff084a 0xba47338e8b0206 0x17e431985c90d22 0x47a001c1e50196) (w 0x8a44ff842506ea 0x33c4aa82f11d16 0xc08180e101b2 0x2c8c34882e90196)))) (q (q (q (w 0xcc05f86c91cce 0xe02c80070a32 0x50a02dc5f900b5 0x79474540cb9bd6) (w 0x33c25080868207 0x24408180e101b2 0x399c591869105d2 0x33e755807908e6)) (q (w 0x2e8c280832511c1 0x2b14550815f0aee 0xc01980cf1266 0x11fc02c80070a32) (w 0x5c11f89308007 0x5c0854033801e 0x135c01d4059801e 0x664669817d1cb2))) (q (q (w 0x19ec37f81e70026 0xcbc3ab80138a9e 0x3d40248807119e 0x210c092815f124a) (w 0x5c02c80791542 0x1c283800f0066 0x3c00b82870006 0xc00b89270006)) (q (w 0x32744674033801e 0xee00780171262 0x1640fc812f05b5 0x239c49480070076) (w 0x3c0198003002e 0xcc00b82868067 0xa94001c003001e 0x19542144033801e))))) (q (q (q (q (w 0xee007829f1fa2 0x1263ad82ad0e35 0x51409d82ef14f1 0x3c1b282b30076) (w 0x49407b804910c2 0xcc03c8aa1161a 0x1464013897907f6 0x3c0018365000e)) (q (w 0x16601389788077 0x10a436983891d15 0x16c32c8651053e 0xec02c85f90652) (w 0xc00385190566 0x81c0d1403b801e 0x39543d6819b01ba 0x29bc14f85cf050a))) (q (q (w 0x16e1fd8a091d5a 0x5e402d82f90165 0x5dc0f2851908a2 0xadc46b405b817e) (w 0x24ec561405b80b6 0x4dc3b28f0502d6 0x33e3a3812108e6 0x25ac47b84150999)) (q (w 0x3762db83a30756 0x3dc02487c7019e 0x2a840fc8b0d024a 0x146402d847300f2) (w 0x27fc745405b83ca 0x40e0f28e6708a2 0xba46fe890b1d4d 0x132c26186550cb2)))) (q (q (q (w 0x40c4318a93056a 0x16c1b885bb03ca 0xee00180070076 0xec06f802710c1) (w 0xe6202dc00f0006 0x40e2c587ad1146 0x401c0bc80f908e9 0x40a085c69105d2)) (q (w 0x173c7d1410f8c42 0x81c23a87ad0eca 0x47e34882e900ce 0x47c310832b021d) (w 0x42e1fd86910216 0x2f5414187c1054d 0x384043810f00a2 0xba41fd80d901be))) (q (q (w 0x1a4403c86210122 0x11542da832080a3 0x188402885c90482 0x38408580790122) (w 0xfec34880d901be 0x218c06f88591a1a 0x16c06f80070a32 0x43a028c0030076)) (q (w 0x3ae476c86c50102 0xdc42dd869107f6 0x16c686805110c6 0xec07080df01b2) (w 0x141c009403b8006 0x65c4f68ee480a3 0xde43ab8051129e 0x237c40b80f501ee))))))) (q (q (q (q (q (q (w 0x2c340e6812502be 0xf401980791542 0xec0138469000e 0xce007800306ca) (w 0x3a2028c6ff12d1 0x56c7d680970126 0x3d4145837909c2 0x4940af867f0836)) (q (w 0x48455088df1496 0x339c40b82a900f2 0x9c019857706e2 0xc1b282b30076) (w 0x37c04e4033801e 0x3c00184690066 0x212436787fe8067 0x215c367880c80b7))) (q (q (w 0x141c191818c8103 0x1bfc46a88d30cf6 0xadc25a83350b92 0x3c0018033004e) (w 0xa7a049c0070076 0x37c05940838106 0x1332049c093012f 0xeac47b8a4f028a)) (q (w 0x1243e380cf0746 0x7e4586812501ee 0x1e423981e51542 0x215c0e687f68167) (w 0x24c05980df001e 0xc00780270066 0x27f2067c0070a32 0x2ca074c1e702fa)))) (q (q (q (w 0x146400780271196 0x66426b89fc8167 0x1740f3831d02fa 0x24c37f80cf0166) (w 0x1c001803b0066 0x56407a80fc8127 0x24c2bb86cd0646 0x1c01d86ff0006)) (q (w 0x47403f40b3856e 0xbf421e8b3680ff 0x2ccc17486290c5e 0xa2c27986931386) (w 0x17740908a4b0836 0x37e42dd80b308e6 0x1b34019809306e2 0x1c28c80030076))) (q (q (w 0xce01888da8007 0x3a2c4bf840316a1 0xc1c280068077 0xde00180368127) (w 0x13bc23686c50f59 0x2ce3b281790db2 0x141c20880130149 0x2cc4b986ff13d6)) (q (w 0x3dc4a580490636 0x4940af80d301ea 0x2a8458681e503f2 0x25c446d807912ae) (w 0x23fc4af800f004e 0xa640da817e8027 0x13bc74181db0536 0x36403c86d910ee))))) (q (q (q (q (w 0x2f543ef40a58d22 0xec2df8239079e 0x3640708079010e 0x307a043c0a50d22) (w 0x9041128e8f1c5e 0x2941f08087032e 0x21e06c80e100f2 0x24b401b8a830025)) (q (w 0x4e00180070126 0x2be44f289ff16a1 0xb6476c86c508a2 0x89a049c1e506e2) (w 0x40c32d82fd1b72 0x37c3088d4b1caa 0x24c3d683ad01c2 0xdc416c8ed90d8a))) (q (q (w 0xcc00340a59bf2 0x140419340b38006 0x2a840af857711b6 0x252c01f8e24819f) (w 0x34c1ac89730cfe 0x24b42ee809311b6 0x257c47f81f9019e 0x3c343857707b6)) (q (w 0xdc0598a8312e2 0xe00380030026 0x324003401393a6 0xe0c00340378006) (w 0x3cca01fc003105a 0xe6c56c802d008e 0x13cc20985fb1232 0x380a059c371104e)))) (q (q (q (w 0x2ce0598ebf0c52 0x4a067d0070b79 0x140a025c00f0096 0x30c31080911c5e) (w 0x33a061c69105d2 0x3c842d38f33088e 0x20c42a7857306b2 0x63c0ca85c70b9e)) (q (w 0x3a3c2df82fd16d2 0x30c178828303ca 0x20e441383fb0d22 0x20f44198013106a) (w 0x33e001803f00f6 0x18640be80b713f9 0x33c41f805103ce 0x20e4025833d0fea))) (q (q (w 0x1ec41e88330026 0xc0078007007e 0x27fc05d820a8097 0x17e4733863315b2) (w 0xdc41fd8ed90126 0x12f459980b280f7 0xb6c35a86b301aa 0x1b0c1748dad057a)) (q (w 0xdc400385190a0e 0x1ec41f867f0636 0x4c0258037007e 0x20944138839106a) (w 0x39c13a40038006 0x312c07f820909aa 0x94a003c70902e6 0x4f2009c1670846)))))) (q (q (q (q (q (w 0x1c1718333037e 0xf4c13c8709060a 0x235482282670ffe 0xde00188d111be) (w 0x189c389828901dd 0xde0018037007f 0x12e467801711c1 0x1ee09384050731)) (q (w 0x256a01bc2b7006d 0x62c00a40b38062 0x25e400b8930819f 0x3c152803681cf) (w 0x2352081c09b006f 0x2ce08189370166 0x296c0d9836b165d 0x3cb40c7835903b2))) (q (q (w 0x40e03c85df1f32 0x33202ec05d006d 0x2a9c03c847313b6 0xb0a066c1970fc6) (w 0x1a1c3fb863b183a 0x3340b38709001e 0x40c42a8aa70366 0x34a066d05d0006)) (q (w 0x42e23980df1e32 0x174066893510a6 0xdc00181030912 0x4174428405d8166) (w 0xdc007805d095e 0x1740a5814280bb 0x218202ec0370166 0x17401b894120ba)))) (q (q (q (w 0xc02e89310496 0x11a4080800e80bb 0x26c413e80108167 0x250438986cf102e) (w 0x11a401e80b3013a 0xdc0138003001e 0x612008c00f00ba 0x175c75640379b9e)) (q (w 0x15c008405d85ee 0xea059c2b7013b 0x65c1fc80cd9d1e 0x76a080c07907c2) (w 0x40e34888771e7a 0xec087c15d05f9 0x1e408183e108e6 0x16fc0c78234823b))) (q (q (w 0x40401d89351d1e 0x24dc03c810307c2 0x4408ec627023a 0x2ce059847f0006) (w 0x3ba08fcf4d04e5 0xa077c0030c4e 0x2cc467812f8496 0x2e0c32e40b3856e)) (q (w 0xbf411c87dd0a9a 0x40401d828303ca 0x1e408183e10d22 0x44001862708fe) (w 0x79401d40b38166 0x12f4050403b88a2 0x212417c805b1412 0x411401d86d909c2))))) (q (q (q (q (w 0x189c04e88d70e26 0x24e202dc0110006 0x16a04ec5b91baa 0x2d2417e405b856e) (w 0x27408e41018b7e 0x11cc043803a813b 0x2d4201dc0790206 0x7d42dc80dd0886)) (q (w 0x40c04e85190076 0x1b34008805b00f2 0xee00186270166 0x12a009c0750025) (w 0x1d6007805b856e 0x21e3778017212d 0x27600780750c4e 0x5c04e812f1285))) (q (q (w 0xec00186270dde 0x5c431409d801e 0x248c00b89428167 0x40e84b894281bb) (w 0x47649b831f10ad 0x19ec306805f00ad 0x44001811d07a6 0x235202fc09d08d2)) (q (w 0x2fc02f8023056e 0x24da011c03b0006 0x65c204405f8136 0xc02288548137) (w 0x3cc0b382fd0136 0xc2c82e807901d6 0x274234805f0206 0x4401186270076)))) (q (q (q (w 0x114244409b8006 0xc02f81030136 0x8c04e84690076 0x20426b8cfc80bf) (w 0x235438b81e7002a 0x8d44a8408192ba 0x37c17c810b0106 0x10e021886312d6)) (q (w 0x10c04dc60d00a1 0x44001805f0102 0x1892008c0230076 0x193c20089ef02da) (w 0x8e1db85df0c8e 0x10e44da82ed000d 0x193c0b188c90ffe 0x1c242ef8023056e))) (q (q (w 0x99c14883b704f2 0x21843848022800f 0x1e13c800701be 0x1ca425e80890291) (w 0xbd43bc80c101fe 0x26d427a8b8f05da 0x5cc2a5837d0762 0x58c6788da71736)) (q (w 0x232442487ff11a6 0xa441338709056e 0x25c2bb86cd000e 0x11fc01580110006) (w 0x1c01f8002800f 0x15a003c00f00b6 0x7da011c007056e 0x3a2c390897f06ea)))))))) (q (q (q (q (q (q (q (w 0x2d4425402b8ed2 0x7f201dc4191656 0x2d4458189ff09ca 0xfe348803b0c0a) (w 0xbf425f80370219 0xde1418e8f0b7e 0x7f43d6858b015d 0x39d402e8db5097e)) (q (w 0x1a4401d80d901c2 0x11fc01f80370056 0xec06c80e11cea 0x10d400d402b8d22) (w 0x127c2da85c7014e 0x25fc3e7860309e2 0x1a44745876916a2 0x28ea00dc47f0a32))) (q (q (w 0x1964549829f1e9a 0x18145a883110e5e 0x79438985190036 0x47a00dc27908a2) (w 0x3bc389801b01be 0x4400180230a32 0x9a44a14007800e 0x1e00380748037)) (q (w 0x81c1ba83b1141d 0x8e3b2879b0e42 0x1c8401bc375141d 0x8c3b4403b8f36) (w 0xfe05988508047 0xa92021c0271281 0x3c1b885bb0126 0x262c301811a80af)))) (q (q (q (w 0x37e4274822b1d7e 0x16e76c83710b76 0x15c02d80a50551 0x237a02bc3710b76) (w 0x19c507405b8926 0x1d343a987150f36 0x3834026826280bb 0x196432d8dfd0b0a)) (q (w 0xdc42dd81a10542 0x37f41318584809b 0xa8c15082f70cb2 0x40378399005e) (w 0x60f283710b76 0x13417b83030105 0x79413b800100ba 0x189c1548df906e2))) (q (q (w 0x4240a9400180ae 0x2b6432b844507ee 0x37e41b8898b1c1a 0x1fc09a8f66805f) (w 0x4070802f01f2 0x61b8862700ae 0x390c3f684510c11 0x3d640f282370ebe)) (q (w 0x341c6868dfd0b0a 0xe94005834f06ca 0x1c1b885bb0002 0x3c00880030c4e) (w 0x8bc10687828003 0x178c74182a30506 0x3b52003d05d032a 0x2e07687830af2))))) (q (q (q (q (w 0x1f8c062829f0322 0x4940038b8f050a 0x1e41a0847308fe 0x2d42003c37520ba) (w 0x2fb474581db0afe 0x11fc00381e503f2 0x1e13380790682 0x2fb432c8ef9053d)) (q (w 0x1e0a026c2eb0012 0x13602688f51df2 0x15e0c8820d1d05 0x147c02681e50a05) (w 0x417413380071496 0x11fc02b81251542 0x1e03c834108e6 0x1f3c0ed857f0529))) (q (q (w 0xbbc6498bed1d16 0x23d41b780070d9e 0x1e41a0805706ea 0x2a026c47308fe) (w 0x1e0c14185e3128a 0xdd447a8125009a 0x11fc03c834100ae 0x1964004400b88e6)) (q (w 0x3a0a004c8f5053e 0x324c5f6879b0446 0x15c00486cf05de 0xf142398079024a) (w 0x76a026ca5b1496 0x1d2c2bd816b0156 0xb1c253879d0cba 0xb5c77c85e3137e)))) (q (q (q (w 0x3b43c186030506 0x1c0698aa1009a 0x15c23f83410012 0xf142398079024a) (w 0x2e0058a5b1496 0x13c41d083510b69 0x1b5436987cf0c06 0xbc434887691d16)) (q (w 0x34c00380090016 0x494239847f0682 0x21c003c05700f2 0x5c00d800f0c4e) (w 0x1c550815f0dde 0x44001800f0c4e 0x12ac12f40078002 0x108c17583b10426))) (q (q (w 0xa0c1668b8f00f6 0xd0454480231dc2 0x44c239847f00f2 0x2e51282c88013) (w 0x15f436887af0cb9 0x1dbc12f81db0afe 0xa0c1ba8135001a 0xd0423f800b0d32)) (q (w 0x11cc03c80e101b2 0x1dd412f82ea801b 0x283c3ca879d0e2a 0x292c28f8ef91416) (w 0x59c0058283001a 0x37c070802b0012 0x11fc03c834101b2 0x2a9c01d400988e6)))))) (q (q (q (q (q (w 0x1e42398a250ed2 0x214a005c0d901c2 0x37c06a86e10196 0xda004c6270012) (w 0x1f743ef87150f36 0xbc417e8a0b0472 0x189c00582830012 0x1e41a080d901c2)) (q (w 0x21ba004c47308fe 0x1e2c32a8a0f0afe 0x294c09a829d0f3a 0x37bc0ec81f1041e) (w 0x7b40c882311d06 0xd0423980e10012 0x37c01f400980f2 0xc003800f0012))) (q (q (w 0xe9a003c0010022 0x13a40528bf10c0e 0xa2c03c86271db2 0x69423985dd078a) (w 0x3c1b885bb1496 0x135c1bc82b08013 0x16423c867f004e 0x189c021805b17c6)) (q (w 0x93c095400b88d2 0x3a0c0f283510e96 0x270c4a382e50fc2 0x3c23986270016) (w 0x34c2798057078a 0x138455080570a3e 0x6942ee83c50516 0x241b885bb1496)))) (q (q (q (w 0xc6403f400b88e6 0x24017800b01c2 0x177452581a5078a 0x4239800706e2) (w 0x600186270022 0x2e6c6318c670f51 0x135418b40079b4e 0x44e940098222)) (q (w 0x1c4c79c82728017 0xbd440d400d905e 0x6e2a5819c8023 0x13141cb83cd0d71) (w 0xee450940238832 0x30c4004402b8d22 0x87c2a7859d0bbe 0x541c0838e8013))) (q (q (w 0x3545ff84dd09aa 0x65c47682a306b2 0xc41280091062 0x2600580010896) (w 0x3cb44ef836306a9 0xbe10f859d0bbe 0x137426a838f0029 0x1c64940378896)) (q (w 0x210418b813f045a 0xc3c01b403b8e12 0x209c01d84dd09aa 0x20c400b883f106a) (w 0x2c00482ed005e 0x40018709001e 0x32441788251036 0x31c017c001107a))))) (q (q (q (q (w 0x3c00b883f1066 0x3cf451540378002 0x2c6a01dc69110ee 0x123405b81d5048e) (w 0x20c410f80010896 0x20bc00188330d02 0xc02021c001006e 0x2c000848d057a)) (q (w 0x20bc419802f0086 0xe3a017c001006e 0xde384844b012a 0x7665d869d0039) (w 0x2d5a021c4dd0769 0x7434e80d519a6 0x209401b80431976 0xc38485df04b2))) (q (q (w 0x4e200ec001105a 0x206c38a832d050a 0x176c5ef87dd0d2e 0x45c0f8835b06ba) (w 0x20c40cb8a370a96 0x3244178113003a 0x20d441380030c4e 0x3c0058017107e)) (q (w 0x441e882d005e 0x20b400b883f018e 0xc0068001001e 0x22006c001105a) (w 0x20f4006882d0022 0x138458b40098002 0xc4c31d86d50366 0x1e3c4128685022a)))) (q (q (q (w 0xa0432a86590e42 0x3c6409c80e301b6 0x7ac0f68835104e 0x20fc0068191022e) (w 0x3c005844b002e 0x20cc40d8001105a 0x18ea004c0010012 0x75c41282810366)) (q (w 0x20fc006800914fe 0x2c000882d002e 0x1dc0b44009801e 0x1f343b081930e8a) (w 0x13a46ea810f0d7a 0x3641389e71536 0xd644d489c9072d 0xf3c2618f2d069a))) (q (q (w 0xbe420a8a090b8e 0x209c418881b0c4e 0x3c00480010132 0xec06640118006) (w 0x2644198011032e 0x20d40058009001e 0x4600080030c4e 0x171c3578d490c95)) (q (w 0x146424e828f0602 0x26423480030d0e 0x3c00580090002 0x7140d380bc803b) (w 0x7c3ac8e19002a 0x19ac350801d105e 0x20c427086670cd2 0xc8c18a86e70dc6))))))) (q (q (q (q (q (q (w 0x19ec30680450dfa 0x423480030d0e 0x402200ec00f0012 0x75c142806900e2) (w 0x442c881eb07c2 0x209c00e883f0d22 0x3c00580090132 0x182008c0011066)) (q (w 0x167421784110396 0x1da200ec6fb03c6 0x279200fc9e7021e 0x55408680770682) (w 0x3a3c113402f8d8a 0x1ea400f802f032e 0xdc476c82d90d8a 0x20744e18040803f))) (q (q (w 0x1dac3ce837106a2 0xe6c17c8366805f 0x10642628023072e 0x209c3b48749005e) (w 0xd4226402386e2 0x3a3c26284c90372 0xdc441381e505fa 0x3c7c85d86e2805f)) (q (w 0x6cc412867f202a 0xc8c07e80f51632 0x2400080030dfa 0x1dc0aa40358022) (w 0x7c00d83e10056 0xdc476c82d90d8a 0x6c01a883e8037 0x2c00480990022)))) (q (q (q (w 0x189c0008827106a 0xa7a000c00f0006 0xcfa001c28305de 0xc3b5876918c6) (w 0xe06f816305ba 0x2600082b71199 0x37c54c80470251 0x460a189228017)) (q (w 0x4400b806b1285 0x5c4b9401181ce 0x39445c9401f925a 0x18dc5c78417050a) (w 0x276c12886011efe 0xc315800b1736 0xe23f8cf102c6 0x48c4718469109e))) (q (q (w 0x200446680311222 0x449080010012 0x3ac2005c00f002e 0x774648830900da) (w 0x48c0c881eb04ae 0x1f8c00088e3119a 0x247c00580090322 0x4054400b8002)) (q (w 0x2e007800b007a 0x213c06f8f190005 0x400580091ad6 0x2332001c00f004e) (w 0x4001800b8246 0x400480391242 0xc13789108007 0xe000891f0002))))) (q (q (q (q (w 0x2332018c1e506ad 0xde488803587de 0x187201cc4f308e1 0x2044466403b94a6) (w 0x244201ec001121e 0x401e804188ae 0x1b4024403d8006 0x399c3d9827f0e42)) (q (w 0xc43b4876b0eca 0x1a441748b0d03ca 0x1cc47c8e868063 0x244300845b09de) (w 0x7940bc80310db2 0xc6421869105d2 0x1eec72e817905c1 0x172466682f1052e))) (q (q (w 0x14645b481970376 0x11e06f869105d2 0x173c2608171054d 0xa0c17e85bf0202) (w 0x12606f81870a32 0xc201ac0010069 0xc647189170a32 0x3d1414d8b6502d5)) (q (w 0xdec3a1871b1d5a 0x1a44174871f0eca 0x36406f80e1030e 0x1804032803a809b) (w 0x1240bc804d0122 0x61c34882e9008e 0x245c01a80310a32 0xc004803d11c6)))) (q (q (q (w 0xc00080410002 0x29fc32a82e88063 0x201425e80e8806b 0x213c25982b5119a) (w 0xc449080090006 0x1eec0c440098002 0x102018c197143a 0x20ac00080030012)) (q (w 0x1c4c0d840018002 0x2622088de8007 0x315201dc9d10001 0x121419982090cbe) (w 0x3fda01ec70902ea 0x118418b8439025a 0x15402180150ffe 0x225401e84e10a22))) (q (q (w 0x5bc08288cd0e12 0x5600088490896 0x6409881c7159d 0x93412d87ff00fa) (w 0x5446d85f91c8a 0xec00488df11a2 0x2334007801711c2 0x40b7810511aa)) (q (w 0x5c54788e08013 0x236a00ac009001e 0x5d438983111cce 0x234443f850117ca) (w 0x3c00b88e1002a 0x40b7810511aa 0x2600084910012 0x2fdc6908d250041)))))) (q (q (q (q (q (w 0x41c00c8681020a 0x424880090896 0x16c004c0010572 0x39dc0724015801e) (w 0xa8c32d828506ba 0x4640cb8a0b11da 0x92200cc03b0002 0x408c88270e36)) (q (w 0x36d425f834a8043 0x6c006802b03ae 0xec0008119104e 0x3c446689e70d22) (w 0x235c000909f09d2 0x543488009119e 0xe46d80010006 0xbc32d8a7f0045))) (q (q (w 0x18c4bd8afb046e 0x5401d81191d7e 0x233484f88cf11ae 0x2384004804511aa) (w 0x236c00088d30006 0x37f432c8a7e801b 0x6dc01785f70046 0x2e8c58c80fd0dce)) (q (w 0x11446a800d09c2 0xec08c88d3119a 0x1bf446788d7002a 0x427c46d800311c2) (w 0xc2006c0090002 0x54353803b096a 0x6e0068009119e 0x12d400c84c91439)))) (q (q (q (w 0x484f800d0036 0x233c00a86a70076 0x126404f400d8012 0x238437e800d02f6) (w 0xe00088db0006 0xaec078842b0171 0x2a6c4f384e91ba6 0x408c88270d22)) (q (w 0x3601d814d006a 0x1d140a8846f0ef5 0x285426284c902d2 0x408c882715de) (w 0x660a684210076 0x173c010858b1ef1 0x87406d80e3195a 0x212425a85610992))) (q (q (w 0x5343538119104e 0xaac006801909ce 0x235c00188cd11a6 0x3c01d8687002a) (w 0x244678001213e 0x195c4be89e4801b 0x157c1ad86ad068e 0x370474788cd175a)) (q (w 0x2da42e481bb1ebe 0x209c84f800d032e 0x233c46b80010232 0x2400a8003006a) (w 0x8043b1400d8076 0x34406a84bd06c6 0x424c81e505fa 0x34ac516817c8033))))) (q (q (q (q (w 0x6406188e10dfe 0x234c46682ab0ffe 0x340bd8499058a 0x5446b88cf0006) (w 0x1a1c0008119104e 0xae4007803b0012 0xe43380018002 0xdc4093802d00fd)) (q (w 0x2603c85dd1542 0x237a006c00106d1 0x312a007c00107fe 0x5621d80a104ca) (w 0x344200cc3ff00b5 0x42f3401b8002 0x192c21987fe8043 0x6ac042861707fe))) (q (q (w 0x199c021801308ba 0x2c744f086cb0cbe 0x1c2412c80ad18a6 0x3c00085df0896) (w 0x2122009c01b0042 0x384a011c00107fe 0x2a243a980bb00a6 0x58c25680071542)) (q (w 0x1e401385530046 0x1e000890d08e6 0x28f402783f11bd9 0x369c5508a89142a) (w 0x292401f8163095a 0x4c4868007003e 0x84239800f004e 0x3c8a003c00d0036)))) (q (q (q (w 0x40078007011a 0x7e0008f228027 0x1c00f808f0065 0x4c007801b0042) (w 0x3e00083fe800f 0x1e00080070031 0x3f64003800f11b9 0x47ec40078002)) (q (w 0x20d439c881a8027 0x13ec06740198002 0x1b140aa401b8a0a 0x6a41e4834c8057) (w 0x13240e48b9b165a 0x6ba016c691180e 0xbe2468b1b0752 0xc62e784cb1659))) (q (q (w 0xb2019c0010485 0x21242648163147a 0x1c2a9804b119a 0xb646880211192) (w 0x12b47a2830d070d 0x21240b18c5b05ba 0x12b44328a88806b 0x7240b18c5b0832)) (q (w 0x233403c81931092 0x1c468800d005a 0xb646b88c90042 0x3a2a01dc24b119d) (w 0x26fc2e884c3176a 0x399c2fc8adf0c66 0x49201ec0310d22 0xa401780f501f6))))))))) (q (q (q (q (q (w 0xec46d8091007a 0x233442480790526 0x1c02588cf0d22 0x146446b88c90042) (w 0xaa014c00d005a 0x241b88ed902c2 0x3b92015c0790526 0x3d1407b8bc70116)) (q (w 0x42d412a8aa1095a 0xbe000807902c2 0x22c401780150ffd 0xac46a80250036) (w 0x23242a986910e26 0x2124466851911ae 0x560008627000e 0x1ffc5d180a31895))) (q (q (w 0x3d5c46a800902c2 0x238437d801d0a0e 0x11a44648553002a 0x260008849119a) (w 0xd643198549033d 0x17742fc832907b6 0x35c55040158aee 0x2b0c11181ee8037)) (q (w 0x26bc58681bd1c66 0x1e541798e810036 0x1de43d682bf0eba 0x24401881210f52) (w 0x3a2a00ec0790d22 0x25fc012cbb50352 0x5400e84ed0986 0x23242a986910122)))) (q (q (q (w 0x233403c851911ae 0x2124016800911b6 0x1c010800d0052 0x1a4c2e78038802b) (w 0x50435a86b9195a 0x3d40928127027e 0x141c37f81470662 0x5cc00a88e11746)) (q (w 0x236c15581210ffe 0x212446680790012 0xb428c88d71192 0x1c0148021001a) (w 0x398a003c00f0002 0x58c00d8da71bae 0x2fec35384c918b6 0x400383068013))) (q (q (w 0x405640078026 0x6e00080a2802b 0x24fa000c0010009 0x4010400581ba) (w 0x7600f8007001a 0x3c014c05b11b9 0x62015c01d08d2 0x8a001c003104e)) (q (w 0xac00184e918b6 0x236a001c013003a 0x37e42334019801e 0x7a00ecedf0a96) (w 0x7e12580038006 0x8e003800f11a5 0x6400f800f119d 0x11a4007805a803f))))) (q (q (q (q (w 0x8a017c01f005b 0x292a00ec01f003a 0x26bc216812508da 0xf8c3db848702c2) (w 0x1ea43d6877b0fd6 0x1a440018519075a 0x1e41128293003a 0x9200ec01f0046)) (q (w 0x13b4261897f0db2 0x235c01b8849003a 0x1a4400185191192 0xbc010800f003e) (w 0x2c400788dd001a 0x212200ec0190006 0x1234157401f8d16 0x237c38580150286))) (q (q (w 0x560078003000e 0x7a011c00711a5 0x8c00e80151192 0x2f6c2078700804b) (w 0x8c66684bd004a 0x3c00e80150006 0x24a447386c08007 0x5400e8003124a)) (q (w 0x7a001c02d000e 0x74464802311ae 0x2372001c00f0006 0x3c00180158026) (w 0x3c00ec8e10007 0x237c0048848803f 0x1bbc468800d004e 0xcc00a8003002e)))) (q (q (q (w 0x26007801f0016 0x9cc26b814f042d 0x1bec6ec848d03e6 0x17dc6ff88d4802b) (w 0x1bbc04d802300a2 0x2c00e8003002a 0x2600c800f0012 0x1c00180010009)) (q (w 0x11a40144001801a 0x235c01a88d0800b 0x4464802b0012 0x6007800d0042) (w 0x428c80050021 0xc02540058006 0x186c00d8344800f 0x37fc10d88d5049a))) (q (w 0x3dc45d186ff0bee 0x233401188e100a2 0x14640048005000e 0x237400780030002) (w 0x13001e 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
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
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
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
  intro h27 h28 h44 h52 h58 h59 h64 h78 h79 h92 h96 h100 h106 h122 h188
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2742652 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3904,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1065 85),(R u101 Z1987 101),Z2815⟩,⟨⟨Z179,Z4004,Z179,Z179⟩,Z1235,Z2217,(R u121 Z3039 121)⟩,⟨⟨Z542,Z4096,Z542,Z542⟩,(R u96 Z1527 96),(R u79 Z2415 79),Z3301⟩,⟨(R u21 (R u1 Z842 1) 21),Z1808,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3599⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3922,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1108 85),Z2028,Z2855⟩,⟨⟨Z345,Z4028,Z345,Z345⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u37 Z2278 37),(R u121 Z3143 121)⟩,⟨⟨Z576,(R Z4113 u100 100),Z576,Z576⟩,(R u96 Z1588 96),Z2450,Z3325⟩,⟨Z906,(R u37 Z1875 37),Z2677,Z3644⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3941 u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1166 85),(R Z2060 u100 100),Z2898⟩,⟨⟨(R u1 Z417 1),Z4046,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u96 (R u92 Z1431 92) 96),Z2333,Z3204⟩,⟨⟨Z684,Z4139,Z684,Z684⟩,(R u96 (R u92 Z1650 92) 96),Z2484,Z3447⟩,⟨Z971,(R u101 (R Z1904 u69 69) 101),(R u101 (R u85 Z2742 85) 101),Z3701⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3959 u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u96 Z1213 96),(R (R u106 Z2166 106) u122 122),(R u121 Z2936 121)⟩,⟨⟨Z473,(R Z4064 u27 27),Z473,Z473⟩,(R u85 Z1475 85),Z2382,Z3258⟩,⟨⟨Z788,Z4155,Z788,Z788⟩,(R Z1737 u42 42),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3517⟩,⟨Z1022,(R u101 Z1939 101),Z2791,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3909,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1997 101),Z2830⟩,⟨⟨(R Z270 u5 5),Z4012,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u121 Z1265 121),Z2221,(R u92 Z3088 92)⟩,⟨⟨Z548,Z4100,Z548,Z548⟩,(R u96 Z1539 96),Z2420,(R u96 Z3305 96)⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z1813 u100 100),Z2626,Z3606⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3927,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1112 85),Z2033,Z2862⟩,⟨⟨Z371,Z4032,Z371,Z371⟩,(R u92 Z1328 92),(R u37 Z2290 37),Z3166⟩,⟨⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z4127,(R (R (R Z591 u28 28) u44 44) u140 140),(R (R (R Z591 u28 28) u44 44) u140 140)⟩,(R u79 Z1595 79),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3372⟩,⟨Z925,(R u37 Z1882 37),Z2684,Z3661⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z3945 u27 27) u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1171 85),(R Z2086 u42 42),Z2908⟩,⟨⟨(R u65 Z434 65),(R Z4051 u27 27),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u96 (R u92 Z1438 92) 96),Z2345,(R Z3209 u122 122)⟩,⟨⟨(R Z693 u142 142),Z4143,(R Z693 u142 142),(R Z693 u142 142)⟩,(R u37 (R u1 Z1666 1) 37),Z2488,Z3473⟩,⟨Z982,(R u37 Z1908 37),Z2764,Z3746⟩⟩,⟨⟨⟨Z151,Z3984,Z151,Z151⟩,Z1218,Z2170,(R u121 Z2940 121)⟩,⟨⟨(R u106 Z489 106),Z4084,(R u106 Z489 106),(R u106 Z489 106)⟩,(R u85 Z1493 85),Z2388,Z3262⟩,⟨⟨(R (R Z798 u15 15) u32 32),Z4159,(R (R Z798 u15 15) u32 32),(R (R Z798 u15 15) u32 32)⟩,(R Z1761 u100 100),Z2583,Z3524⟩,⟨Z1038,Z1958,Z2795,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3913,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1080 21),Z2016,Z2839⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R Z4018 u27 27),(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,Z1282,(R u106 Z2253 106),(R u57 Z3106 57)⟩,⟨⟨(R u79 Z555 79),(R Z4105 u100 100),(R u79 Z555 79),(R u79 Z555 79)⟩,Z1553,(R u79 Z2426 79),(R u96 Z3309 96)⟩,⟨Z894,Z1822,Z2641,Z3612⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3932,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1131 21),Z2046,(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨Z402,Z4037,Z402,Z402⟩,Z1393,(R u101 Z2310 101),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨⟨Z613,Z4131,Z613,Z613⟩,(R u79 Z1599 79),Z2472,Z3413⟩,⟨Z933,(R u101 Z1890 101),(R Z2698 u100 100),Z3668⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3951 u78 78),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1189,(R u121 Z2102 121),(R u57 Z2923 57)⟩,⟨⟨(R u65 Z446 65),(R Z4056 u27 27),(R u65 Z446 65),(R u65 Z446 65)⟩,(R u21 Z1449 21),(R u106 Z2356 106),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨⟨(R u79 Z759 79),Z4147,(R u79 Z759 79),(R u79 Z759 79)⟩,(R u101 (R u65 Z1692 65) 101),Z2537,Z3491⟩,⟨Z990,(R Z1931 u166 166),Z2768,Z3756⟩⟩,⟨⟨⟨Z157,Z3991,Z157,Z157⟩,(R u96 Z1222 96),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z2944 121)⟩,⟨⟨(R u106 Z505 106),Z4088,(R u106 Z505 106),(R u106 Z505 106)⟩,Z1507,(R Z2404 u15 15),Z3293⟩,⟨⟨(R u79 Z810 79),Z4163,(R u79 Z810 79),(R u79 Z810 79)⟩,Z1773,(R Z2591 u122 122),Z3547⟩,⟨(R u21 Z1050 21),(R u37 Z1969 37),Z2802,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3917,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1103 85),Z2022,Z2849⟩,⟨⟨(R u79 Z335 79),Z4024,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1296,(R u106 Z2262 106),(R u57 Z3118 57)⟩,⟨⟨Z565,(R Z4109 u100 100),Z565,Z565⟩,(R u96 Z1584 96),Z2435,Z3319⟩,⟨Z899,(R (R (R Z1842 u44 44) u52 52) u164 164),Z2645,Z3635⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3936,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1144 21),Z2053,(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨Z406,Z4042,Z406,Z406⟩,(R u96 (R u92 Z1426 92) 96),(R u101 Z2322 101),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨⟨(R (R Z669 u69 69) u78 78),Z4135,(R (R Z669 u69 69) u78 78),(R (R Z669 u69 69) u78 78)⟩,(R u96 (R u92 Z1639 92) 96),Z2476,Z3424⟩,⟨Z946,(R u101 Z1895 101),(R u37 (R u21 Z2716 21) 37),Z3692⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3955 u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1198,(R u106 Z2154 106),(R u57 Z2927 57)⟩,⟨⟨Z462,(R Z4060 u27 27),Z462,Z462⟩,(R u21 Z1458 21),(R u106 Z2367 106),Z3245⟩,⟨⟨(R u79 Z774 79),Z4151,(R u79 Z774 79),(R u79 Z774 79)⟩,Z1712,Z2551,Z3500⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u101 Z1935 101),Z2776,Z3773⟩⟩,⟨⟨⟨Z161,Z3998,Z161,Z161⟩,(R u96 Z1226 96),Z2203,(R u121 Z3028 121)⟩,⟨⟨Z521,Z4092,Z521,Z521⟩,Z1519,Z2411,(R u96 Z3297 96)⟩,⟨⟨(R u96 Z820 96),Z4167,(R u96 Z820 96),(R u96 Z820 96)⟩,Z1785,Z2606,Z3557⟩,⟨(R u85 Z1060 85),(R u37 Z1974 37),Z2811,Z3899⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3905,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1066 85),(R u101 Z1988 101),Z2823⟩,⟨⟨Z184,Z4007,Z184,Z184⟩,(R u57 Z1242 57),Z2218,(R u121 Z3040 121)⟩,⟨⟨(R u79 Z543 79),Z4097,(R u79 Z543 79),(R u79 Z543 79)⟩,(R u96 Z1530 96),Z2416,Z3302⟩,⟨(R u21 (R u1 Z847 1) 21),Z1809,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3602⟩⟩,⟨⟨⟨Z35,Z3923,Z35,Z35⟩,(R u85 Z1109 85),Z2029,Z2856⟩,⟨⟨(R u79 Z346 79),Z4029,(R u79 Z346 79),(R u79 Z346 79)⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u37 Z2281 37),(R u121 Z3144 121)⟩,⟨⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z4124,(R (R (R Z588 u28 28) u44 44) u140 140),(R (R (R Z588 u28 28) u44 44) u140 140)⟩,(R u96 (R u79 Z1589 79) 96),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3327⟩,⟨Z908,(R u37 Z1876 37),Z2678,Z3645⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3942 u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1167 85),Z2064,Z2901⟩,⟨⟨(R u1 Z420 1),Z4047,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u96 (R u92 Z1432 92) 96),Z2339,(R Z3205 u122 122)⟩,⟨⟨Z685,Z4140,Z685,Z685⟩,(R u96 (R u92 Z1651 92) 96),Z2485,Z3469⟩,⟨Z972,Z1905,(R u101 (R u85 Z2745 85) 101),Z3703⟩⟩,⟨⟨⟨Z141,(R Z3960 u78 78),Z141,Z141⟩,Z1215,(R (R u106 Z2167 106) u122 122),(R u121 Z2937 121)⟩,⟨⟨Z476,(R Z4079 u100 100),Z476,Z476⟩,(R u85 Z1481 85),Z2383,Z3259⟩,⟨⟨Z790,Z4156,Z790,Z790⟩,(R u106 Z1755 106),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3519⟩,⟨(R u92 Z1023 92),(R u101 Z1940 101),Z2792,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3910,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1076,(R u101 Z1998 101),Z2832⟩,⟨⟨Z285,Z4014,Z285,Z285⟩,(R u121 Z1274 121),Z2222,(R u92 Z3098 92)⟩,⟨⟨(R u79 Z550 79),Z4101,(R u79 Z550 79),(R u79 Z550 79)⟩,(R u96 Z1541 96),(R u79 Z2421 79),(R u96 Z3306 96)⟩,⟨(R u85 (R u65 Z873 65) 85),(R Z1814 u100 100),Z2627,Z3608⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3928 u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1128,Z2034,Z2863⟩,⟨⟨Z373,Z4033,Z373,Z373⟩,(R Z1339 u122 122),(R u37 Z2291 37),Z3167⟩,⟨⟨(R u92 Z603 92),Z4128,(R u92 Z603 92),(R u92 Z603 92)⟩,(R u79 Z1596 79),Z2462,Z3373⟩,⟨Z927,(R u37 Z1885 37),Z2686,Z3663⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3947 u78 78),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1180,(R u121 (R u106 Z2093 106) 121),Z2909⟩,⟨⟨(R u65 Z437 65),(R Z4052 u27 27),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u96 (R u92 Z1439 92) 96),Z2349,(R Z3210 u122 122)⟩,⟨⟨(R Z694 u142 142),Z4144,(R Z694 u142 142),(R Z694 u142 142)⟩,(R u37 (R u1 Z1672 1) 37),(R u57 Z2490 57),Z3475⟩,⟨Z983,(R u37 Z1910 37),Z2765,Z3747⟩⟩,⟨⟨⟨Z152,(R Z3985 u27 27),Z152,Z152⟩,(R u96 Z1219 96),Z2181,(R u121 Z2941 121)⟩,⟨⟨(R u106 Z495 106),Z4085,(R u106 Z495 106),(R u106 Z495 106)⟩,Z1496,Z2390,Z3263⟩,⟨⟨(R (R Z801 u15 15) u32 32),Z4160,(R (R Z801 u15 15) u32 32),(R (R Z801 u15 15) u32 32)⟩,Z1765,Z2586,Z3525⟩,⟨(R u21 Z1044 21),(R u37 Z1959 37),Z2796,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3914,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1081 21),Z2017,Z2840⟩,⟨⟨(R u79 Z331 79),Z4020,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1288,Z2255,(R u57 Z3111 57)⟩,⟨⟨(R u79 Z556 79),(R Z4106 u100 100),(R u79 Z556 79),(R u79 Z556 79)⟩,(R (R (R Z1574 u15 15) u27 27) u32 32),(R u79 Z2427 79),(R u96 Z3310 96)⟩,⟨Z896,Z1825,Z2642,Z3613⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3933,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1133 21),Z2047,(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨Z403,(R Z4038 u100 100),Z403,Z403⟩,(R u96 (R u92 Z1421 92) 96),(R u101 Z2311 101),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨⟨(R (R Z642 u5 5) u15 15),Z4132,(R (R Z642 u5 5) u15 15),(R (R Z642 u5 5) u15 15)⟩,(R u96 (R u92 Z1633 92) 96),Z2473,Z3417⟩,⟨Z936,(R u101 Z1891 101),(R Z2699 u100 100),Z3670⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3952 u78 78),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1192,(R u121 Z2106 121),(R u57 Z2924 57)⟩,⟨⟨Z455,(R Z4057 u27 27),Z455,Z455⟩,(R u21 Z1452 21),Z2358,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨⟨(R u79 Z771 79),Z4148,(R u79 Z771 79),(R u79 Z771 79)⟩,(R u101 (R u65 Z1698 65) 101),Z2541,Z3495⟩,⟨Z995,(R u101 Z1932 101),Z2769,Z3765⟩⟩,⟨⟨⟨Z158,Z3992,Z158,Z158⟩,(R u96 Z1223 96),(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R Z506 u78 78),Z4089,(R Z506 u78 78),(R Z506 u78 78)⟩,Z1510,(R Z2406 u15 15),(R u96 Z3294 96)⟩,⟨⟨(R u96 (R u79 Z811 79) 96),Z4164,(R u96 (R u79 Z811 79) 96),(R u96 (R u79 Z811 79) 96)⟩,Z1774,(R Z2592 u122 122),Z3550⟩,⟨(R u21 Z1052 21),(R u37 Z1970 37),Z2803,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3918 u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1105 85),Z2023,Z2850⟩,⟨⟨Z336,Z4025,Z336,Z336⟩,Z1305,(R u106 Z2265 106),(R u121 Z3132 121)⟩,⟨⟨Z566,(R Z4110 u100 100),Z566,Z566⟩,(R u96 (R u79 Z1585 79) 96),Z2437,Z3321⟩,⟨Z900,(R (R (R Z1843 u44 44) u52 52) u164 164),Z2646,Z3639⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3937,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1156 85),Z2057,Z2888⟩,⟨⟨(R u1 Z408 1),Z4043,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u96 (R u92 Z1427 92) 96),Z2325,Z3187⟩,⟨⟨Z674,Z4136,Z674,Z674⟩,(R u96 (R u92 Z1643 92) 96),Z2478,Z3425⟩,⟨(R Z957 u27 27),(R u101 Z1896 101),(R u37 (R u21 Z2719 21) 37),Z3694⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3956 u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1201,(R u106 Z2158 106),(R u57 Z2928 57)⟩,⟨⟨Z465,(R Z4061 u27 27),Z465,Z465⟩,(R u21 Z1461 21),Z2369,Z3251⟩,⟨⟨(R u79 Z775 79),Z4152,(R u79 Z775 79),(R u79 Z775 79)⟩,Z1724,Z2560,Z3501⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u101 Z1936 101),Z2777,Z3774⟩⟩,⟨⟨⟨Z164,Z4000,Z164,Z164⟩,Z1227,Z2205,(R u121 Z3036 121)⟩,⟨⟨(R (R Z533 u15 15) u27 27),Z4093,(R (R Z533 u15 15) u27 27),(R (R Z533 u15 15) u27 27)⟩,Z1520,(R u79 Z2412 79),Z3298⟩,⟨(R u96 Z822 96),Z1787,Z2607,Z3559⟩,⟨(R u85 Z1061 85),(R Z1983 u167 167),Z2812,Z3900⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3906 u100 100),(R u1 Z6 1),(R u1 Z6 1)⟩,(R u85 Z1068 85),(R u101 Z1995 101),Z2824⟩,⟨⟨(R Z190 u100 100),Z4008,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u57 Z1245 57),Z2219,(R u121 Z3041 121)⟩,⟨⟨(R u79 Z545 79),Z4098,(R u79 Z545 79),(R u79 Z545 79)⟩,Z1533,(R u79 Z2417 79),(R u96 Z3303 96)⟩,⟨(R u21 (R u1 Z849 1) 21),Z1810,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3603⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3924 u27 27),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1110 85),Z2030,Z2858⟩,⟨⟨(R Z349 u69 69),Z4030,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u92 Z1325 92),(R u37 Z2284 37),(R u121 Z3150 121)⟩,⟨⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z4125,(R (R (R Z589 u28 28) u44 44) u140 140),(R (R (R Z589 u28 28) u44 44) u140 140)⟩,(R u79 Z1591 79),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3328⟩,⟨Z921,(R u37 Z1878 37),Z2680,Z3649⟩⟩,⟨⟨⟨Z88,(R Z3943 u78 78),Z88,Z88⟩,(R u85 Z1168 85),(R u57 Z2076 57),Z2906⟩,⟨⟨(R u1 Z421 1),Z4048,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u96 (R u92 Z1433 92) 96),Z2343,(R Z3206 u122 122)⟩,⟨⟨Z687,Z4141,Z687,Z687⟩,(R u96 Z1656 96),Z2486,Z3470⟩,⟨Z980,(R u37 Z1906 37),(R u101 (R u85 Z2746 85) 101),Z3742⟩⟩,⟨⟨⟨Z149,Z3982,Z149,Z149⟩,(R u96 Z1216 96),(R (R u106 Z2168 106) u122 122),(R u121 Z2938 121)⟩,⟨⟨(R Z481 u42 42),(R Z4080 u100 100),(R Z481 u42 42),(R Z481 u42 42)⟩,(R u85 Z1487 85),Z2385,Z3260⟩,⟨⟨Z792,Z4157,Z792,Z792⟩,(R u106 Z1756 106),Z2577,Z3521⟩,⟨(R u92 Z1030 92),(R u101 Z1941 101),Z2793,Z3820⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3911,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1077 21),(R u101 Z2000 101),Z2837⟩,⟨⟨Z286,Z4016,Z286,Z286⟩,(R u121 Z1277 121),(R u106 Z2250 106),(R Z3099 u122 122)⟩,⟨⟨(R u79 Z551 79),Z4102,(R u79 Z551 79),(R u79 Z551 79)⟩,Z1544,(R u79 Z2424 79),Z3307⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z1815 u100 100),Z2630,Z3610⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3930,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1129,Z2035,Z2869⟩,⟨⟨Z400,(R Z4034 u27 27),Z400,Z400⟩,(R u92 Z1373 92),(R Z2299 u173 173),Z3168⟩,⟨⟨(R u92 Z605 92),Z4129,(R u92 Z605 92),(R u92 Z605 92)⟩,Z1597,Z2466,Z3380⟩,⟨Z928,(R u37 (R Z1888 u5 5) 37),(R Z2696 u100 100),Z3665⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z3948 u78 78),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1182,(R u121 (R u106 Z2096 106) 121),Z2910⟩,⟨⟨(R u65 Z440 65),(R (R Z4053 u27 27) u100 100),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u92 Z1444 92),(R Z2351 u42 42),Z3211⟩,⟨⟨(R Z695 u142 142),Z4145,(R Z695 u142 142),(R Z695 u142 142)⟩,(R u37 (R u1 Z1677 1) 37),Z2511,Z3488⟩,⟨Z985,(R u37 Z1911 37),Z2766,Z3752⟩⟩,⟨⟨⟨Z155,(R Z3986 u27 27),Z155,Z155⟩,Z1220,Z2188,(R u121 Z2942 121)⟩,⟨⟨(R u106 Z500 106),Z4086,(R u106 Z500 106),(R u106 Z500 106)⟩,Z1500,Z2394,Z3291⟩,⟨⟨(R u79 Z808 79),Z4161,(R u79 Z808 79),(R u79 Z808 79)⟩,Z1770,(R Z2588 u122 122),Z3545⟩,⟨(R u21 Z1046 21),(R u37 Z1960 37),Z2797,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3915,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1083 21),Z2018,Z2841⟩,⟨⟨Z332,Z4021,Z332,Z332⟩,Z1293,Z2256,(R u57 Z3112 57)⟩,⟨⟨(R u79 Z557 79),(R Z4107 u100 100),(R u79 Z557 79),(R u79 Z557 79)⟩,(R u96 (R u79 Z1582 79) 96),(R u79 Z2428 79),Z3317⟩,⟨Z897,Z1831,Z2643,Z3632⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3934,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1140 21),Z2051,(R (R Z2882 u52 52) u184 184)⟩,⟨⟨Z404,Z4040,Z404,Z404⟩,(R u92 Z1424 92),(R u101 Z2316 101),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨⟨(R u79 Z657 79),Z4133,(R u79 Z657 79),(R u79 Z657 79)⟩,(R u96 (R u92 Z1637 92) 96),Z2474,Z3420⟩,⟨Z942,(R u101 Z1892 101),Z2700,Z3689⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3953 u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1194,(R u106 Z2144 106),(R u57 Z2925 57)⟩,⟨⟨Z459,(R Z4058 u27 27),Z459,Z459⟩,(R u21 Z1455 21),(R u106 Z2361 106),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨⟨(R u79 Z772 79),Z4149,(R u79 Z772 79),(R u79 Z772 79)⟩,(R u101 (R u65 Z1703 65) 101),Z2547,Z3496⟩,⟨Z1001,(R u101 Z1933 101),Z2770,Z3767⟩⟩,⟨⟨⟨Z159,(R Z3994 u100 100),Z159,Z159⟩,Z1224,(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z3026 121)⟩,⟨⟨Z512,Z4090,Z512,Z512⟩,Z1517,(R Z2408 u15 15),Z3295⟩,⟨⟨(R u79 Z812 79),Z4165,(R u79 Z812 79),(R u79 Z812 79)⟩,Z1775,(R Z2593 u122 122),Z3551⟩,⟨(R u21 Z1057 21),(R u37 Z1971 37),Z2804,Z3895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3920,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1106 85),Z2025,Z2851⟩,⟨⟨(R u79 Z343 79),Z4026,(R u79 Z343 79),(R u79 Z343 79)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R Z2274 u100 100),(R u121 Z3137 121)⟩,⟨⟨Z567,(R Z4111 u100 100),Z567,Z567⟩,(R u96 Z1586 96),Z2439,Z3322⟩,⟨Z901,(R (R (R Z1844 u44 44) u52 52) u164 164),Z2674,Z3641⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3938,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1158 85),(R Z2058 u100 100),Z2895⟩,⟨⟨(R u1 Z414 1),Z4044,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u92 Z1429 92),Z2329,Z3193⟩,⟨⟨Z678,Z4137,Z678,Z678⟩,(R u96 (R u92 Z1644 92) 96),Z2482,Z3427⟩,⟨(R Z962 u27 27),(R u101 Z1898 101),(R u37 (R u21 Z2720 21) 37),Z3696⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3957 u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1203 u32 32),(R u106 Z2161 106),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨Z470,(R Z4062 u27 27),Z470,Z470⟩,(R u21 Z1462 21),(R u106 Z2372 106),Z3252⟩,⟨⟨(R u79 Z776 79),Z4153,(R u79 Z776 79),(R u79 Z776 79)⟩,Z1728,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3505⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u101 Z1937 101),Z2778,Z3810⟩⟩,⟨⟨⟨Z172,Z4001,Z172,Z172⟩,(R u96 Z1228 96),Z2206,(R u121 Z3037 121)⟩,⟨⟨(R (R Z538 u15 15) u27 27),Z4094,(R (R Z538 u15 15) u27 27),(R (R Z538 u15 15) u27 27)⟩,(R Z1521 u32 32),Z2413,(R u96 Z3299 96)⟩,⟨(R u96 Z823 96),Z1788,Z2610,Z3560⟩,⟨(R u85 Z1062 85),(R u101 Z1985 101),Z2813,Z3901⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3908,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1073 85),(R u101 Z1996 101),Z2829⟩,⟨⟨(R Z191 u100 100),Z4010,(R Z191 u100 100),(R Z191 u100 100)⟩,(R Z1256 u27 27),Z2220,Z3052⟩,⟨⟨Z547,Z4099,Z547,Z547⟩,(R u96 Z1537 96),(R u79 Z2418 79),Z3304⟩,⟨(R u85 (R u65 Z862 65) 85),Z1811,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3604⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3926,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1111 85),Z2031,Z2859⟩,⟨⟨Z353,Z4031,Z353,Z353⟩,(R u92 Z1326 92),(R u37 Z2287 37),Z3158⟩,⟨⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z4126,(R (R (R Z590 u28 28) u44 44) u140 140),(R (R (R Z590 u28 28) u44 44) u140 140)⟩,Z1592,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3351⟩,⟨Z922,(R u37 Z1879 37),Z2682,Z3651⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z3944 u78 78),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1170 85),(R u57 Z2080 57),Z2907⟩,⟨⟨(R Z429 u137 137),Z4049,(R Z429 u137 137),(R Z429 u137 137)⟩,(R u96 (R u92 Z1437 92) 96),Z2344,(R Z3207 u122 122)⟩,⟨⟨Z690,Z4142,Z690,Z690⟩,Z1659,Z2487,Z3471⟩,⟨Z981,(R u37 Z1907 37),Z2753,Z3745⟩⟩,⟨⟨⟨Z150,Z3983,Z150,Z150⟩,(R u96 Z1217 96),(R (R u106 Z2169 106) u122 122),(R u121 Z2939 121)⟩,⟨⟨(R Z484 u42 42),Z4083,(R Z484 u42 42),(R Z484 u42 42)⟩,(R u85 Z1490 85),Z2387,Z3261⟩,⟨⟨Z795,Z4158,Z795,Z795⟩,(R u106 Z1758 106),Z2579,Z3522⟩,⟨(R u92 Z1035 92),Z1957,Z2794,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3912,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1078 21),Z2011,Z2838⟩,⟨⟨Z289,Z4017,Z289,Z289⟩,(R u121 Z1280 121),(R u106 Z2252 106),Z3105⟩,⟨⟨Z554,(R Z4104 u100 100),Z554,Z554⟩,(R Z1551 u78 78),Z2425,(R u96 Z3308 96)⟩,⟨Z883,Z1819,Z2639,Z3611⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3931,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1130 21),Z2045,Z2875⟩,⟨⟨Z401,Z4036,Z401,Z401⟩,(R u92 Z1375 92),(R u101 Z2304 101),Z3178⟩,⟨⟨(R u92 Z607 92),Z4130,(R u92 Z607 92),(R u92 Z607 92)⟩,(R u79 Z1598 79),Z2468,Z3412⟩,⟨Z930,(R u101 Z1889 101),(R Z2697 u100 100),Z3666⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z3949 u78 78) u100 100),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1188,(R u121 (R u106 Z2100 106) 121),Z2911⟩,⟨⟨(R u65 Z443 65),(R Z4055 u27 27),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1447,(R Z2354 u42 42),Z3231⟩,⟨⟨(R u79 Z756 79),Z4146,(R u79 Z756 79),(R u79 Z756 79)⟩,(R u37 (R u1 Z1678 1) 37),(R u121 Z2516 121),Z3489⟩,⟨Z989,(R u37 Z1913 37),Z2767,Z3755⟩⟩,⟨⟨⟨Z156,Z3989,Z156,Z156⟩,Z1221,(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z2943 121)⟩,⟨⟨(R u106 Z501 106),Z4087,(R u106 Z501 106),(R u106 Z501 106)⟩,Z1506,Z2399,Z3292⟩,⟨⟨(R u96 (R u79 Z809 79) 96),Z4162,(R u96 (R u79 Z809 79) 96),(R u96 (R u79 Z809 79) 96)⟩,Z1771,(R Z2589 u122 122),Z3546⟩,⟨(R u21 Z1049 21),(R u37 Z1961 37),Z2798,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3916,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1085 21),Z2019,Z2842⟩,⟨⟨(R u79 Z334 79),(R Z4022 u100 100),(R u79 Z334 79),(R u79 Z334 79)⟩,Z1294,(R u106 Z2261 106),(R u57 Z3117 57)⟩,⟨⟨Z558,(R Z4108 u100 100),Z558,Z558⟩,(R u96 Z1583 96),Z2429,Z3318⟩,⟨Z898,(R (R (R Z1839 u44 44) u52 52) u164 164),Z2644,Z3633⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3935,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1142 21),Z2052,(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨Z405,Z4041,Z405,Z405⟩,(R u96 (R u92 Z1425 92) 96),(R u101 Z2317 101),(R (R Z3183 u58 58) u190 190)⟩,⟨⟨(R u79 Z660 79),Z4134,(R u79 Z660 79),(R u79 Z660 79)⟩,(R u96 (R u92 Z1638 92) 96),Z2475,Z3422⟩,⟨Z943,(R u101 Z1894 101),(R u37 (R u21 Z2710 21) 37),Z3690⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3954 u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1195,(R u106 Z2148 106),(R u57 Z2926 57)⟩,⟨⟨Z460,(R Z4059 u27 27),Z460,Z460⟩,(R u21 Z1456 21),(R u106 Z2366 106),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨⟨(R u79 Z773 79),Z4150,(R u79 Z773 79),(R u79 Z773 79)⟩,(R u101 (R u65 Z1704 65) 101),Z2548,Z3498⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u101 Z1934 101),Z2771,Z3769⟩⟩,⟨⟨⟨Z160,Z3997,Z160,Z160⟩,(R u96 Z1225 96),Z2201,(R u121 Z3027 121)⟩,⟨⟨Z516,Z4091,Z516,Z516⟩,Z1518,Z2409,Z3296⟩,⟨⟨(R u96 (R u79 Z813 79) 96),Z4166,(R u96 (R u79 Z813 79) 96),(R u96 (R u79 Z813 79) 96)⟩,Z1782,Z2594,Z3555⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1972 37),Z2806,(R Z3896 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3921,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1107 85),Z2026,Z2852⟩,⟨⟨(R u79 Z344 79),Z4027,(R u79 Z344 79),(R u79 Z344 79)⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2276,(R u121 Z3138 121)⟩,⟨⟨Z570,(R Z4112 u100 100),Z570,Z570⟩,(R u96 (R u79 Z1587 79) 96),Z2444,Z3323⟩,⟨Z903,(R u37 Z1873 37),Z2675,Z3642⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3939,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1159 85),(R Z2059 u100 100),Z2897⟩,⟨⟨(R u1 Z415 1),Z4045,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u92 Z1430 92),Z2332,Z3198⟩,⟨⟨Z683,Z4138,Z683,Z683⟩,(R u96 (R u92 Z1645 92) 96),Z2483,Z3430⟩,⟨Z969,(R u101 Z1901 101),(R u101 (R u85 Z2736 85) 101),Z3697⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3958 u78 78),(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1206 u32 32),(R (R u106 Z2164 106) u122 122),(R u121 Z2935 121)⟩,⟨⟨Z471,(R Z4063 u27 27),Z471,Z471⟩,(R Z1470 u157 157),(R Z2379 u78 78),Z3257⟩,⟨⟨Z777,Z4154,Z777,Z777⟩,(R Z1734 u42 42),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3506⟩,⟨(R u92 Z1020 92),(R u101 Z1938 101),Z2790,Z3816⟩⟩,⟨⟨⟨Z173,Z4002,Z173,Z173⟩,Z1231,Z2211,(R u121 Z3038 121)⟩,⟨⟨(R u79 Z539 79),Z4095,(R u79 Z539 79),(R u79 Z539 79)⟩,(R Z1524 u32 32),Z2414,(R u96 Z3300 96)⟩,⟨(R u21 (R u1 Z836 1) 21),Z1791,Z2613,Z3598⟩,⟨(R u85 Z1064 85),(R u101 Z1986 101),Z2814,(R Z3902 u27 27)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
