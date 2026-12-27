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
private def s2742652 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17046986878) (lf 57349) (lf 57349)) (lf 11879686285) (lf 1080978823360118928) (lf 811091)) (node (node (lf 84122371432581) (lf 15772336214) (lf 84122371432581) (lf 84122371432581)) (lf 103915996995749) (lf 68725987057755) (lf 9445881521099734106334)) (node (lf 10805780629) (lf 1548449) (lf 1859683) (lf 3309867)) (node (lf 55528894275589) (lf 1053962173398220994) (lf 68727060930605) (lf 138548129792016))) (node (node (node (lf 1597587) (lf 13087703092) (lf 1597587) (lf 1597587)) (lf 7449600047) (lf 120960776290500) (lf 16712130791)) (node (node (lf 114908697059465) (lf 131956697071716) (lf 114908697059465) (lf 114908697059465)) (lf 2039961) (lf 1135030266232520908) (lf 141304224751841)) (node (lf 33537319477269) (lf 55530505183301) (lf 1062977070778040484) (lf 3342661)) (node (lf 56627600613383) (lf 15906480325) (lf 8855504637150434525356) (lf 16107372656))) (node (node (node (lf 11074183301) (lf 15033172035) (lf 11074183301) (lf 11074183301)) (lf 62125695672337) (lf 9076798002144061571270) (lf 8255135803)) (node (node (lf 10403094675) (lf 17046683755) (lf 10403094675) (lf 10403094675)) (lf 68723570860085) (lf 15101321431) (lf 3293443)) (node (lf 999903581619536014) (lf 56630687883271) (lf 9076870068535266394310) (lf 3318163)) (node (lf 26391030824968) (lf 14027448519) (lf 132507192058031) (lf 16107044892))) (node (node (node (lf 13355835527) (lf 17046683715) (lf 13355835527) (lf 13355835527)) (lf 434227) (lf 1794139) (lf 68726725247036)) (node (lf 12147925125) (lf 1564735) (lf 53332622934096) (lf 3178785)) (node (lf 303139) (lf 43985364615176) (lf 1117024664621465768) (lf 3342715)) (node (lf 1532077) (lf 44535388905489) (lf 62129789829200) (lf 15033172003)))) (node (node (node (node (lf 155655) (lf 11274879016) (lf 155655) (lf 155655)) (lf 15906218149) (lf 6107586579) (lf 2056439)) (node (node (lf 112161729912964) (lf 139652339056726) (lf 112161729912964) (lf 112161729912964)) (lf 846776247694688404) (lf 53332555702301) (lf 9445881518900173848766)) (node (lf 7969714099905612644488) (lf 2105505) (lf 8634112179769926238370) (lf 3309873)) (node (lf 125906229469349) (lf 7315529805) (lf 110016382146554406048989228) (lf 1335448))) (node (node (node (lf 2483101701) (lf 125356405981236) (lf 2483101701) (lf 2483101701)) (lf 16040468655) (lf 120960776175764) (lf 16577781975)) (node (node (lf 7674638256168252850316) (lf 15435915366) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 4094124083) (lf 53332690001999) (lf 17249050849)) (node (lf 51131384602653) (lf 11953940561512599404548) (lf 1892455) (lf 3293511)) (node (lf 127005338443943) (lf 15906480269) (lf 69826572574823) (lf 286748))) (node (node (node (lf 1105927) (lf 15435874371) (lf 1105927) (lf 1105927)) (lf 11879702697) (lf 9076798002144061472918) (lf 16980598971)) (node (node (lf 12013756563) (lf 139654083887216) (lf 12013756563) (lf 12013756563)) (lf 68723570810909) (lf 140202699612375) (lf 3211529)) (node (lf 158331889221648) (lf 118211393151111) (lf 9076870068535266164902) (lf 3178861)) (node (lf 15637815465) (lf 14966972615) (lf 140203773452495) (lf 11274616867))) (node (node (node (lf 1122313) (lf 15301640264) (lf 1122313) (lf 1122313)) (lf 417811) (lf 6376087579) (lf 1153060609606910140)) (node (lf 5838659591) (lf 1564859) (lf 53332622835744) (lf 3178789)) (node (lf 1351843) (lf 745551) (lf 909419) (lf 98965710602256)) (node (lf 1532067) (lf 53331750363153) (lf 62129655382064) (lf 15435874339)))) (node (node (node (node (lf 1106053) (lf 126455112319016) (lf 1106053) (lf 1106053)) (lf 1433647) (lf 1728659) (lf 2056419)) (node (node (lf 13892722831) (lf 15772418144) (lf 13892722831) (lf 13892722831)) (lf 4161159190) (lf 12839492372788972978204) (lf 141304359002337)) (node (lf 12550627475) (lf 581699) (lf 59930162274341) (lf 3277117)) (node (lf 125905692565637) (lf 7315628109) (lf 132507057823949) (lf 1597592))) (node (node (node (lf 4630683653) (lf 131953475846196) (lf 4630683653) (lf 4630683653)) (lf 12819226767) (lf 47834326425623) (lf 16712016089)) (node (node (lf 1543675923) (lf 138553901154406) (lf 1543675923) (lf 1543675923)) (lf 12819341499) (lf 69825364418639) (lf 17248952545)) (node (lf 3394471143134332092428) (lf 1630279) (lf 60480052543558) (lf 3244363)) (node (lf 1384489) (lf 6376005711) (lf 69826572574767) (lf 548892))) (node (node (node (lf 2617434119) (lf 1597547) (lf 2617434119) (lf 2617434119)) (lf 11879686289) (lf 14564384921) (lf 2072701)) (node (lf 29139004465171) (lf 12685107381) (lf 14967038159) (lf 3178773)) (node (lf 1319057) (lf 1035941177349128326) (lf 128108608659625) (lf 3211631)) (node (lf 368675) (lf 16040714383) (lf 8855513644349823500462) (lf 548899))) (node (node (node (lf 22541129293829) (lf 16107044936) (lf 22541129293829) (lf 22541129293829)) (lf 837768498751226002) (lf 16846135515) (lf 2089087)) (node (lf 10268893319) (lf 2089151) (lf 141302345474257) (lf 3211559)) (node (lf 1351717) (lf 1679555) (lf 1958123) (lf 117657408552976)) (node (lf 3288703013) (lf 123709085573265) (lf 9445818464107210014896) (lf 1335403)))) (node (node (node (node (lf 1204359) (lf 136350717116456) (lf 1204359) (lf 1204359)) (lf 4228243495) (lf 14832836805) (lf 1859763)) (node (node (lf 113811198697607) (lf 139653010145376) (lf 113811198697607) (lf 113811198697607)) (lf 1482905) (lf 15101305037) (lf 141304358904033)) (node (lf 18143888236565) (lf 1630403) (lf 59380406452260) (lf 3178821)) (node (lf 3154452519) (lf 14832771277) (lf 139104127590605) (lf 15302066276))) (node (node (node (lf 11074084997) (lf 589891) (lf 11074084997) (lf 11074084997)) (lf 1450033) (lf 47834259308566) (lf 8389615707)) (node (node (lf 3422740499) (lf 16643981419) (lf 3422740499) (lf 3422740499)) (lf 16845856923) (lf 140202833862875) (lf 3195139)) (node (lf 855771900466610318) (lf 56630687899719) (lf 131407277777095) (lf 3277139)) (node (lf 26940786647049) (lf 5302181903) (lf 110621361578709332567638062) (lf 15033171996))) (node (node (node (lf 10134560903) (lf 16643981379) (lf 10134560903) (lf 10134560903)) (lf 16174686377) (lf 15101272217) (lf 68726792364093)) (node (lf 10268876947) (lf 16980091061) (lf 1843297) (lf 3227927)) (node (lf 123705863905425) (lf 44535120437257) (lf 132506789388457) (lf 3342703)) (node (lf 876603) (lf 62127843434569) (lf 62129856946257) (lf 589859))) (node (node (node (lf 9740061023700435124228) (lf 123159664394326) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 32988906012708) (lf 14698569883) (lf 69827176546398)) (node (lf 14429642887) (lf 1564849) (lf 9445746397716005191840) (lf 3162411)) (node (lf 55528894308389) (lf 1794255) (lf 68727060930661) (lf 9664552976)) (node (lf 7315234853) (lf 132505178579089) (lf 9445818463007429755056) (lf 16644333688))))) (node (node (node (node (node (lf 155653) (lf 98967321215016) (lf 155653) (lf 155653)) (lf 15906250925) (lf 1728595) (lf 811059)) (node (node (lf 92919001391241) (lf 131955757547606) (lf 92919001391241) (lf 92919001391241)) (lf 12685058213) (lf 53332555816989) (lf 9445881521099734106302)) (node (lf 10268876937) (lf 2105533) (lf 6913040483) (lf 3326251)) (node (lf 88255274378863047984037892) (lf 1679437) (lf 62129722466349) (lf 139647641436176))) (node (node (node (lf 873787397950718084) (lf 12080185396) (lf 873787397950718084) (lf 873787397950718084)) (lf 4058562945784431820814) (lf 120960776290452) (lf 16712130775)) (node (node (lf 6493974569610265067656) (lf 136354743648356) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 16711491737) (lf 1826911) (lf 17249050873)) (node (lf 51129505521685) (lf 42336097181701) (lf 1044961022799544484) (lf 3162439)) (node (lf 6912598055) (lf 13758931085) (lf 9298240007368015970476) (lf 16644243576))) (node (node (node (lf 13221666949) (lf 15033983072) (lf 13221666949) (lf 13221666949)) (lf 62125695639569) (lf 8191327264458147414166) (lf 114248139091603012690067514)) (node (node (lf 12013707411) (lf 17047576702) (lf 12013707411) (lf 12013707411)) (lf 68723570860061) (lf 140202833862863) (lf 3326211)) (node (lf 999903581216882830) (lf 98531217785703672605851654) (lf 9076870068535266394278) (lf 3228003)) (node (lf 11342766217) (lf 14966989007) (lf 140203907735759) (lf 16643981340))) (node (node (node (lf 11208417415) (lf 17047249022) (lf 11208417415) (lf 11208417415)) (lf 3959857203) (lf 6376104027) (lf 139105067180253)) (node (lf 810731505810817156) (lf 8523341883) (lf 436900847076114464) (lf 3211553)) (node (lf 319523) (lf 647245) (lf 1117024664621449384) (lf 10201726992)) (node (lf 1925293) (lf 62128917192781) (lf 62129789829168) (lf 15033720928)))) (node (node (node (node (lf 548871) (lf 117659019165736) (lf 548871) (lf 548871)) (lf 12684992653) (lf 12470404365078690807826) (lf 2023651)) (node (node (lf 9731956871) (lf 125359358771296) (lf 9731956871) (lf 9731956871)) (lf 4228276247) (lf 68725987057693) (lf 9408965512754617893054)) (node (lf 1269787) (lf 1153025970829394080) (lf 1876069) (lf 3178813)) (node (lf 125905424130181) (lf 6241755205) (lf 110016824881924623630434348) (lf 11275534376))) (node (node (node (lf 4630585349) (lf 126455917625396) (lf 4630585349) (lf 4630585349)) (lf 12819226791) (lf 1761367) (lf 1144050661371723990)) (node (node (lf 7674638256168252850312) (lf 15772467302) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 4228341787) (lf 69825498701911) (lf 141303956250849)) (node (lf 51131384569877) (lf 15369609413) (lf 61029808365607) (lf 3342663)) (node (lf 127004935774343) (lf 8707854109071898083468) (lf 62129856897103) (lf 1335324))) (node (node (node (lf 1543577607) (lf 15436636262) (lf 1543577607) (lf 1543577607)) (lf 11879702673) (lf 9076798001593970114710) (lf 17114816731)) (node (node (lf 14161240211) (lf 138555109113976) (lf 14161240211) (lf 14161240211)) (lf 68723570745373) (lf 14967070935) (lf 3326217)) (node (lf 10805780625) (lf 127007486173319) (lf 9076870067985174806694) (lf 3309933)) (node (lf 15637749897) (lf 16040714439) (lf 140203773452463) (lf 11275624488))) (node (node (node (lf 22541129293831) (lf 15435874376) (lf 22541129293831) (lf 22541129293831)) (lf 12550840499) (lf 4501428942933745877018) (lf 1153060609606779068)) (node (lf 1252047976952643590) (lf 17114325179) (lf 53332488618016) (lf 3195173)) (node (lf 1368227) (lf 876635) (lf 876643) (lf 9664225296)) (node (lf 1925307) (lf 62127843385361) (lf 132507192107217) (lf 15436374118)))) (node (node (node (node (lf 1204357) (lf 11275165736) (lf 1204357) (lf 1204357)) (lf 3288719399) (lf 14698602707) (lf 2056403)) (node (node (lf 113811198713999) (lf 131956428636256) (lf 113811198713999) (lf 113811198713999)) (lf 3355754518) (lf 15101305051) (lf 17249067261)) (node (lf 14698111123) (lf 680003) (lf 59380406698052) (lf 3211583)) (node (lf 6641602578041397330052) (lf 7315496973) (lf 132507057823917) (lf 1245256))) (node (node (node (lf 4630814725) (lf 136351522422836) (lf 4630814725) (lf 4630814725)) (lf 16040583343) (lf 52232641372183) (lf 1153058410315186392)) (node (node (lf 1812111379) (lf 139653412798566) (lf 1812111379) (lf 1812111379)) (lf 12685107355) (lf 12913288357932669026382) (lf 9482770506747171700960)) (node (lf 10805764239) (lf 47834058006599) (lf 60480052543526) (lf 3260747)) (node (lf 26940786663461) (lf 7449747535) (lf 69826438291535) (lf 1597468))) (node (node (node (lf 4764917767) (lf 1925315) (lf 4764917767) (lf 4764917767)) (lf 16174686381) (lf 136904298930391) (lf 68727732019293)) (node (lf 29139004465157) (lf 16980091067) (lf 17114587351) (lf 3227925)) (node (lf 15100813457) (lf 44535120453701) (lf 136905372803303) (lf 3244399)) (node (lf 483373) (lf 8781650092566125265038) (lf 9372026984762365821102) (lf 1597475))) (node (node (node (lf 40133315338245) (lf 16643981384) (lf 40133315338245) (lf 40133315338245)) (lf 1482805) (lf 14832853147) (lf 69827243663455)) (node (lf 14429659287) (lf 17114325179) (lf 123709890896033) (lf 3227943)) (node (lf 29140078370853) (lf 1794253) (lf 1925347) (lf 123154966773776)) (node (lf 4094042157) (lf 132505178595473) (lf 8892402629997261095088) (lf 1925283)))) (node (node (node (node (lf 1335431) (lf 138549740404776) (lf 1335431) (lf 1335431)) (lf 3154436111) (lf 14832836757) (lf 1728691)) (node (node (lf 13892968591) (lf 126459138850916) (lf 13892968591) (lf 13892968591)) (lf 2039989) (lf 16980386013) (lf 17249067249)) (node (lf 33537319477275) (lf 1728707) (lf 130307766132933) (lf 3195205)) (node (lf 56628003282983) (lf 15906513101) (lf 139104127590573) (lf 15436284006))) (node (node (node (lf 13221568645) (lf 1597512) (lf 13221568645) (lf 13221568645)) (lf 62125695688745) (lf 51682885550102) (lf 8389615675)) (node (node (lf 5570224147) (lf 16644923512) (lf 5570224147) (lf 5570224147)) (lf 9224227824150620029082) (lf 15101321435) (lf 3227907)) (node (lf 999887088542466190) (lf 47833655336967) (lf 128108608413863) (lf 3178845)) (node (lf 26391030841380) (lf 7449862223) (lf 110621361574202983892762670) (lf 15301640220))) (node (node (node (lf 11208302727) (lf 16644595832) (lf 11208302727) (lf 11208302727)) (lf 16174686353) (lf 16711884953) (lf 68727664902236)) (node (lf 12147925139) (lf 16980091053) (lf 53332690051153) (lf 3277079)) (node (lf 15100813465) (lf 43985364631620) (lf 136905372803241) (lf 3252619)) (node (lf 10994736881380318609442) (lf 62128917192783) (lf 62129856946225) (lf 1335368))) (node (node (node (lf 9740205138888510980100) (lf 125358687682646) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 32988906012692) (lf 16846119067) (lf 69827176546366)) (node (lf 963853893275631750) (lf 1564833) (lf 9445746397716005126304) (lf 3195179)) (node (lf 55528088969221) (lf 1925327) (lf 62129722662989) (lf 15771762704)) (node (lf 7315365933) (lf 132506252353681) (lf 1007715) (lf 16912449571))))) (node (node (node (node (node (lf 286725) (lf 11274838056) (lf 286725) (lf 286725)) (lf 12684992677) (lf 6107619411) (lf 679987)) (node (node (lf 756683911430455428) (lf 136353804124246) (lf 756683911430455428) (lf 756683911430455428)) (lf 12685058197) (lf 68725718605853) (lf 9445881521099733975230)) (node (lf 14563877013) (lf 1450145) (lf 106993846205060452603936802) (lf 3178801)) (node (lf 88255274414894044026257412) (lf 5436448837) (lf 68726792429645) (lf 1245212))) (node (node (node (lf 1089541) (lf 117659824472116) (lf 1089541) (lf 1089541)) (lf 11879702695) (lf 118761350267028) (lf 17114783975)) (node (node (lf 7674566190327676371080) (lf 138553766936676) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 136351522816152) (lf 53332690034775) (lf 141304224686305)) (node (lf 33537319477261) (lf 55530236715013) (lf 1062975421309026468) (lf 3211591)) (node (lf 6912532487) (lf 15906611405) (lf 9298226494919463764140) (lf 16912679036))) (node (node (node (lf 13221798021) (lf 15301640259) (lf 13221798021) (lf 13221798021)) (lf 11215841098488869093392) (lf 9076798002144061571222) (lf 17114833147)) (node (node (lf 10403111059) (lf 136355548954736) (lf 10403111059) (lf 10403111059)) (lf 33538661785629) (lf 15101321423) (lf 3350935)) (node (lf 1318945) (lf 98531217821735768159698950) (lf 8781695141208057757862) (lf 3309923)) (node (lf 15637749927) (lf 16040730831) (lf 140203907735727) (lf 16912449564))) (node (node (node (lf 13355901063) (lf 14362001480) (lf 13355901063) (lf 13355901063)) (lf 3557187603) (lf 6241869907) (lf 139104127525053)) (node (lf 1237015) (lf 8523341871) (lf 53332622934048) (lf 3244321)) (node (lf 417827) (lf 630851) (lf 1925227) (lf 10939924496)) (node (lf 1433763) (lf 53331750395921) (lf 508967238280806448) (lf 15301640227)))) (node (node (node (node (lf 286739) (lf 123156577386536) (lf 286739) (lf 286739)) (lf 15906349229) (lf 1761491) (lf 2023635)) (node (node (lf 96216999387271) (lf 126458870415456) (lf 96216999387271) (lf 96216999387271)) (lf 4228177943) (lf 68725718491165) (lf 141304359002361)) (node (lf 32437539397651) (lf 1597507) (lf 59930162520101) (lf 3195197)) (node (lf 99517413499013) (lf 7315497029) (lf 110016824868412175078228012) (lf 12080840756))) (node (node (node (lf 2483134469) (lf 12080472116) (lf 2483134469) (lf 2483134469)) (lf 11745419407) (lf 52232641470535) (lf 2039929)) (node (node (lf 7674638256168252833928) (lf 131956831289446) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8254906427) (lf 69825498701903) (lf 17249018097)) (node (lf 3394471143134332141580) (lf 15369543813) (lf 56631493189671) (lf 3162443)) (node (lf 127005338427527) (lf 1695823) (lf 62129856897071) (lf 11274616860))) (node (node (node (lf 2617319431) (lf 876611) (lf 2617319431) (lf 2617319431)) (lf 16174686383) (lf 15101272279) (lf 17114816699)) (node (node (lf 7748434236364146507923) (lf 139654620758136) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11658617006051033448476) (lf 17114587355) (lf 3178765)) (node (lf 1319065) (lf 127008023044231) (lf 132506789404901) (lf 3342701)) (node (lf 8560081976655523119240) (lf 13893165199) (lf 131407143362735) (lf 12080021539))) (node (node (node (lf 40133315338247) (lf 876616) (lf 40133315338247) (lf 40133315338247)) (lf 12148170899) (lf 14967087323) (lf 1139548160517701820)) (node (lf 10268893331) (lf 1564847) (lf 123710025179345) (lf 3227941)) (node (lf 1466531) (lf 12175328519692063703106) (lf 1007723) (lf 13087408144)) (node (lf 1053944579064430754) (lf 62128917192721) (lf 132507057660081) (lf 876579)))) (node (node (node (node (lf 1335429) (lf 15771959336) (lf 1335429) (lf 1335429)) (lf 4228259887) (lf 14430134419) (lf 2056371)) (node (node (lf 11745222791) (lf 136354475212896) (lf 11745222791) (lf 11745222791)) (lf 4161060886) (lf 139103322218715) (lf 141304358969585)) (node (lf 14698373275) (lf 811075) (lf 59380406698020) (lf 3277119)) (node (lf 8412490009117514285188) (lf 3984911095072614285324) (lf 139104396091597) (lf 14362542166))) (node (node (node (lf 2508919334607006007301) (lf 138550545711156) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 16040452239) (lf 51682885648454) (lf 2056315)) (node (node (lf 3422724115) (lf 16107044971) (lf 3422724115) (lf 3422724115)) (lf 12819325083) (lf 12913288357382577635406) (lf 3162371)) (node (lf 12819112087) (lf 56630151028807) (lf 56631426072614) (lf 3293515)) (node (lf 22542605918217) (lf 6375989319) (lf 69826438291503) (lf 589852))) (node (node (node (lf 4765048839) (lf 16107044931) (lf 4765048839) (lf 4765048839)) (lf 132503030833297) (lf 123709622509721) (lf 68727732019261)) (node (lf 1243008891726479364) (lf 139100906021045) (lf 17114587343) (lf 3277077)) (node (lf 1843361) (lf 40136939708425) (lf 132506789404841) (lf 3285391)) (node (lf 876591) (lf 1712209) (lf 9372022478413690945710) (lf 1335363))) (node (node (node (lf 40134925950981) (lf 16912449608) (lf 40134925950981) (lf 40134925950981)) (lf 33538661834773) (lf 16846151899) (lf 69827243532351)) (node (lf 118207768879239) (lf 17114325167) (lf 9445746397716005191888) (lf 3309863)) (node (lf 55528357437477) (lf 1925325) (lf 2056427) (lf 125353990062096)) (node (lf 7315267629) (lf 132506252353741) (lf 9445818464107209818288) (lf 16107044899)))) (node (node (node (node (lf 1597575) (lf 139649252048936) (lf 1597575) (lf 1597575)) (lf 7449468967) (lf 14564237461) (lf 1126035161941164210)) (node (node (lf 927837190414786694) (lf 15301697636) (lf 927837190414786694) (lf 927837190414786694)) (lf 1384601) (lf 139103322218701) (lf 17249067233)) (node (lf 33537051025429) (lf 1859779) (lf 130307497435301) (lf 3227973)) (node (lf 2751782919) (lf 14027432077) (lf 130307497500845) (lf 1245291))) (node (node (node (lf 11074117765) (lf 14362001475) (lf 11074117765) (lf 11074117765)) (lf 62125695688721) (lf 122610110881991) (lf 8523833435)) (node (node (lf 3025491222364862709779) (lf 16912449643) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 1548349) (lf 123710025162959) (lf 3252619)) (node (lf 999903581619568790) (lf 56629748359175) (lf 127008828350631) (lf 3277149)) (node (lf 22542538801160) (lf 7449731087) (lf 140203907735783) (lf 15435874332))) (node (node (node (lf 13355786375) (lf 16912449603) (lf 13355786375) (lf 13355786375)) (lf 8855234388183685070992) (lf 136904298930329) (lf 68727664902204)) (node (lf 10268876933) (lf 139100905971885) (lf 53332690051105) (lf 3277083)) (node (lf 15100813457) (lf 40136872591368) (lf 1080992019110461608) (lf 3187075)) (node (lf 1433773) (lf 53331750395977) (lf 62129856716849) (lf 14362001443))) (node (node (node (lf 84122371432583) (lf 126458199326806) (lf 84122371432583) (lf 84122371432583)) (lf 29140413874196) (lf 9224371956933029675162) (lf 69827176415294)) (node (lf 10268893321) (lf 2105535) (lf 9445746397715736690848) (lf 3244331)) (node (lf 29140078338053) (lf 1794243) (lf 62129722662957) (lf 131951059927056)) (node (lf 7315234829) (lf 1080987069898670284) (lf 1007699) (lf 16912769148))))) (node (node (node (node (node (lf 548869) (lf 13087604776) (lf 548869) (lf 548869)) (lf 11611185293) (lf 5839151123) (lf 67076786634802)) (node (node (lf 9887797121270329483268) (lf 138552827412566) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12148056213) (lf 68725987057741) (lf 9445881521099197104318)) (node (lf 14563877001) (lf 2105521) (lf 15504023779) (lf 3211569)) (node (lf 125905692598437) (lf 6241787981) (lf 68726792429613) (lf 1245219))) (node (node (node (lf 1409359877) (lf 123157382692916) (lf 1409359877) (lf 1409359877)) (lf 11879702671) (lf 120960373522580) (lf 17114783959)) (node (node (lf 7674638247921714299016) (lf 139653278580836) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 4228358203) (lf 69825498701915) (lf 17249050865)) (node (lf 51129505521677) (lf 11953832472922519257092) (lf 1062977070777794724) (lf 3227975)) (node (lf 88859811084653856798556166) (lf 14832738445) (lf 1957999) (lf 17046896766))) (node (node (node (lf 7231862348606289805445) (lf 15302418532) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 11216124826914795126800) (lf 9076770979996205891734) (lf 16980599003)) (node (node (lf 12013723795) (lf 138554572243056) (lf 12013723795) (lf 12013723795)) (lf 68723570810925) (lf 17114603743) (lf 3178761)) (node (lf 53328528777233) (lf 127008023109831) (lf 9076843046387410583718) (lf 3342691)) (node (lf 15637749925) (lf 14027448463) (lf 132507191861423) (lf 17046683676))) (node (node (node (lf 13356032135) (lf 15033172040) (lf 13356032135) (lf 13356032135)) (lf 483379) (lf 8255168603) (lf 1153060609606910172)) (node (lf 5838659603) (lf 1432213954964701230) (lf 436900847076114464) (lf 3293473)) (node (lf 811043) (lf 647235) (lf 893035) (lf 92368640737296)) (node (lf 1532079) (lf 62128917192777) (lf 62129789599792) (lf 15302156388)))) (node (node (node (node (lf 9518817198302440767492) (lf 125355600674856) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 15906218125) (lf 1794259) (lf 2023603)) (node (node (lf 11745239183) (lf 15033262176) (lf 11745239183) (lf 11745239183)) (lf 4161159206) (lf 12839366271999406604316) (lf 141304359002353)) (node (lf 1270064576834265106) (lf 565315) (lf 55531981545509) (lf 3244349)) (node (lf 125906229502117) (lf 5167947789) (lf 139104396091621) (lf 1245251))) (node (node (node (lf 2483200005) (lf 15772057652) (lf 2483200005) (lf 2483200005)) (lf 16040452263) (lf 52232641470487) (lf 17249018073)) (node (node (lf 1204243) (lf 136354877866086) (lf 1204243) (lf 1204243)) (lf 4501284810151336230938) (lf 69825364451415) (lf 17249018081)) (node (lf 3394471141484863324172) (lf 1026932878448541828) (lf 61029808136231) (lf 3195211)) (node (lf 783718705347707014) (lf 5436465223) (lf 69826572574799) (lf 12080021532))) (node (node (node (lf 4764803079) (lf 1925187) (lf 4764803079) (lf 4764803079)) (lf 11879686313) (lf 16711885015) (lf 9372081034554964132026)) (node (node (lf 1220629) (lf 139654889193596) (lf 1220629) (lf 1220629)) (lf 11658900734477227884572) (lf 140202699579599) (lf 3326221)) (node (lf 15100813465) (lf 963883583311200390) (lf 136904835916005) (lf 3162479)) (node (lf 385069) (lf 16040845519) (lf 140203773255855) (lf 12080930868))) (node (node (node (lf 40134925950983) (lf 1925192) (lf 40134925950983) (lf 40134925950983)) (lf 12550824083) (lf 14832853203) (lf 1153060608667254972)) (node (lf 118207768879251) (lf 17114325167) (lf 123709890961617) (lf 3309861)) (node (lf 1859747) (lf 1695949) (lf 1941739) (lf 9664266256)) (node (lf 1417261) (lf 132506252353743) (lf 9445818464107210014928) (lf 1925155)))) (node (node (node (node (lf 1597573) (lf 131952670539816) (lf 1597573) (lf 1597573)) (lf 7449485359) (lf 14832836819) (lf 1859795)) (node (node (lf 13892706439) (lf 138553498501216) (lf 13892706439) (lf 13892706439)) (lf 1482921) (lf 16980353243) (lf 17249067257)) (node (lf 119859250946194) (lf 1614019) (lf 55531914428452) (lf 3350935)) (node (lf 1368103) (lf 14027432133) (lf 139104396091565) (lf 15033630816))) (node (node (node (lf 9463472261) (lf 139650057355316) (lf 9463472261) (lf 9463472261)) (lf 8781505959783715618958) (lf 51682885648406) (lf 8523849851)) (node (node (lf 5570207763) (lf 16108052592) (lf 5570207763) (lf 5570207763)) (lf 12550824091) (lf 123710025195735) (lf 3187075)) (node (lf 14966546575) (lf 43435608825863) (lf 60480052314150) (lf 3342667)) (node (lf 26940786663433) (lf 7449731143) (lf 110620845065368920025317422) (lf 14362001436))) (node (node (node (lf 9597689991) (lf 16107724912) (lf 9597689991) (lf 9597689991)) (lf 11879653521) (lf 16711950553) (lf 68727731888189)) (node (lf 1243022085866012676) (lf 12685058221) (lf 9371954918371161194702) (lf 3211543)) (node (lf 10805780625) (lf 44535120453641) (lf 136905372803301) (lf 3309935)) (node (lf 483363) (lf 53331750412361) (lf 1974385) (lf 1597603))) (node (node (node (lf 40134926016521) (lf 17046683720) (lf 40134926016521) (lf 40134926016521)) (lf 33538661720085) (lf 14967070875) (lf 69826438225983)) (node (lf 14429642899) (lf 1564861) (lf 8302034753247350751392) (lf 3326247)) (node (lf 29139809902597) (lf 1695939) (lf 1941613) (lf 126453501706256)) (node (lf 4094009381) (lf 123709085556881) (lf 9445818464106941382832) (lf 16107462768)))) (node (node (node (node (lf 1335443) (lf 12080144436) (lf 1335443) (lf 1335443)) (lf 4228243471) (lf 14832672917) (lf 17114800375)) (node (node (lf 26940249612297) (lf 15772450916) (lf 26940249612297) (lf 26940249612297)) (lf 2039977) (lf 16980353229) (lf 141304224751857)) (node (lf 51129237069845) (lf 1613893) (lf 1062977070778040516) (lf 3293509)) (node (lf 6912548903) (lf 14832738501) (lf 139104127393965) (lf 1925272))) (node (node (node (lf 13221601413) (lf 14362894422) (lf 13221601413) (lf 13221601413)) (lf 62125695672361) (lf 135804653068487) (lf 8523833403)) (node (node (lf 10134659219) (lf 16913358972) (lf 10134659219) (lf 10134659219)) (lf 33539064504349) (lf 140202833862871) (lf 3260675)) (node (lf 999903581619568782) (lf 56630687948871) (lf 131407143297191) (lf 3211615)) (node (lf 26391030841352) (lf 4058707078566841466894) (lf 132507192058063) (lf 1925148))) (node (node (node (lf 11208351879) (lf 16913031292) (lf 11208351879) (lf 11208351879)) (lf 1466419) (lf 1117015867454570648) (lf 68727664771132)) (node (lf 12147957909) (lf 1135011022429913260) (lf 53332689952801) (lf 3326235)) (node (lf 1335331) (lf 43985364631560) (lf 1117020816129425576) (lf 3219847)) (node (lf 1417379) (lf 62127843418185) (lf 62129722499121) (lf 14362632278))) (node (node (node (lf 92919001325703) (lf 14362173526) (lf 92919001325703) (lf 92919001325703)) (lf 32988905898004) (lf 1810525) (lf 69826371108926)) (node (lf 14563877015) (lf 1548465) (lf 9445746396616225063072) (lf 3260715)) (node (lf 55528894341157) (lf 1925339) (lf 68727060930637) (lf 136349106503696)) (node (lf 11879686309) (lf 1008921229322190992) (lf 1007667) (lf 17046683683))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x10d2321c56d0c85 0x12a421a48d18672 0x18dc33e48d3867e 0x235e17781ec91ab) (w 0x17f433e48d985d6 0x237634e84fe91b7 0x237e31384cf0881 0x238629a86030525)) (q (w 0xa3a471c3390875 0x76c17288e58332 0x1af437486fd0306 0x3c35a86bb0d6e) (w 0x23a62d4867a91cf 0x23ae30686130d01 0x108c2c78043065d 0x103c32386670842))) (q (q (w 0x131425d838091db 0x23c6302843691df 0x23ce33386130845 0x199a47ac2610521) (w 0x189c22248f78c8a 0xd4247dc0f311f3 0x23f622184450c52 0x23fe07680f10045)) (q (w 0x110e221860d0891 0x20a2224c68d11ed 0x240641888350b1e 0x7b2481c6090ccd) (w 0x14c2174c2e905da 0x116c43949058a06 0x1a4c33549078f26 0x37c21149098c8a)))) (q (q (q (w 0x24360aa88949217 0x243e34b86a3119d 0x2062488c75f0e5d 0x2032489c2a1053a) (w 0x1914335491588b2 0x246616c8908922f 0x13e248dc7a50f4e 0x554263891d8d3a)) (q (w 0x103426988f8923f 0x2332490c825106e 0x243e48788cb0d26 0x244c3c5829f0f45) (w 0x249626084449247 0x10d4493c5fd0cf1 0xa6414b878a9253 0x24b632286689257))) (q (q (w 0x1eba48bc691122d 0x1b5c075492f81be 0x93e12781ec9263 0x86e10f821b051d) (w 0x139a10fc26104f9 0x163c33744e78946 0x24d630a86689267 0xa6449bc29d1005)) (q (w 0x24ee06f88369273 0xdb438087410e69 0x30c011493d83b6 0x15c42e281ec927f) (w 0x8a4a0c2d305b6 0xef4494494381b6 0xb6433543b98772 0x76c3628702877b))))) (q (q (q (q (w 0x24a620684228e07 0x145a4a2c2f10281 0x19240f649478c06 0x23ee26988fa9293) (w 0x8a36cc75b0db1 0x19ba42dc7f910b6 0x15e43cc494b8b2a 0x253e0ad8826929b)) (q (w 0x19ba4a8c15b10f1 0x130422149538aee 0x255e31e867c92ab 0x13fa380c70103b5) (w 0x126c48b495988fe 0x53c26384fc92b7 0x257e2d4867e92bb 0xe024b0c47309f1))) (q (q (w 0xf244b1c46d073e 0x17da4b2c4fd09fe 0x131c4a2496784b2 0x20fc47f494582aa) (w 0x9c247fc0f30fbe 0xa7c14d81af03ce 0xb2432f496982d6 0x3844a1496b8916)) (q (w 0x25b62bc86609287 0x197a4b7c26104f5 0x11fc32f49718916 0x25d6196842492e7) (w 0x108a4bbc40d0889 0x197a4b1c42512c6 0x258c47e49798c6e 0x258e316892291fb)))) (q (q (q (w 0x135a4bdc17904f1 0x4e41e4897d88ee 0xb2413c497f8282 0x260e35187a49303) (w 0x2616255868b0f4d 0x24fa4c3c5ff0cbd 0x128421084230086 0x5ac26c861d0d46)) (q (w 0x10d41708984927f 0x12ac21a4985851e 0x100c13089849313 0x65c1988319127e) (w 0x260a49fc63300ce 0xf9c27449838592 0x262e3518632930b 0x18d44c589710f49))) (q (q (w 0xd3c1bc83c9127e 0x260c03383190856 0x2fc011493f8c66 0x108421184450086) (w 0x25c6206847108ea 0x25a406380c311f9 0xe044b8861d11fb 0x24fc3ca8347081a)) (q (w 0x14fc033816b0632 0x14ec310879f0a7a 0x103447e493f8f1a 0x1a5c0f3864e91fb) (w 0x23f430e81af0d46 0xd3c4b1840d0362 0xc6449f836f06e6 0x1e7c29e806702d6)))))) (q (q (q (q (q (w 0x14f629d86210c66 0x1d4247ec1450281 0x24fe2db836d1222 0xd6a4b4c47f09c1) (w 0x14f43c24971863e 0x260e23f84208a7b 0xa3a29ec29b0a79 0x1914340498d84c2)) (q (w 0x5040a284e8931f 0x12ac1f3829301ca 0x1a242fb87a70f42 0x1e34115822504c2) (w 0x248c0d8829b035e 0x5ac310862d0c5e 0x1dc3b1462f832e 0x1bf43ad86ba9323))) (q (q (w 0x8242d14993801e 0x7b24cac51f0a46 0x5e40dd499785ba 0x266e23f84269333) (w 0x13aa16ac2d5132d 0x5144cbc7850916 0x267e2bc85e8933b 0x1cc24d0c26104f1)) (q (w 0x17ec28a49a38eb6 0xf041e4862e934b 0x113c3ca834f079a 0x19c18c87930a7a) (w 0x145a29ec53f0a76 0x1b14361462f82f2 0x1b162ec86788d87 0xc2a4d3c6470c39)))) (q (q (q (w 0x80c2f749a9857a 0x10f431949ab8bee 0x113c319443d8d12 0x17bc4d585a4935b) (w 0x26c632681ec935f 0xa4a4d9c3e706bd 0xfb427449b584c2 0x1af435d800e936f)) (q (w 0x8ac112830a8d77 0x17dc1cd85a48d7b 0x1c0c3ac45a58be2 0x26ee1c6865a9373) (w 0x76a4dec1a903d9 0xfa427549939326 0x1934137861c937f 0x27061f3835a84df))) (q (q (w 0xa3a37ec6fd03b5 0x17ec28949c38c06 0x1cc6398836c938b 0x1482168c2d103d9) (w 0x32413849c78b3a 0x27262cd85208193 0x3a4e5c5ff0cf9 0x26c235ac6b70d6a)) (q (w 0x191434146b78aea 0x33c23f84229363 0x10e43028292939b 0x27461968522939f) (w 0x27024e9c6050871 0x261c13d49d5863e 0x27661d2842093af 0x9ea4edc0e50525))))) (q (q (q (q (w 0x12ac27049dd8592 0x278631b896a93bf 0x5024f1c32d0851 0x12ac40e49e581ca) (w 0x122c3d749e79016 0x14f6150853c93d3 0x27ae03b8243037d 0x196a4f6c06906bd)) (q (w 0xadc30e49ef8af2 0xb1c32e42b98572 0x39421c49f18b02 0xdb4488873e93e7) (w 0x17f421a44b5896a 0x4fc07681169223 0xb5c16849f58282 0x27de2d8867885a3))) (q (q (w 0x10f434483c9069d 0x1174319443d8632 0xa8c0d7445d9132 0x5ac22e843d0456) (w 0x115c3cb42a380ce 0x188429d853d0c66 0x11763108632887b 0x14fc29e82a30879)) (q (w 0x18ca151c6210a76 0xe84290443d88ae 0xc7c214453b8a46 0x14f435788988a7f) (w 0x103421249f98546 0xa8c34b89f893f7 0x27e630185148547 0xe6c2f849fd84fa)))) (q (q (q (w 0x180429849ff8bee 0x19e2501c4391403 0x141c2a34a058b52 0x7b2503c6210a9e) (w 0x12f42204a098b96 0x283622689fa9417 0x1082507c40f022d 0x131c3424a118656)) (q (w 0x285618f85249427 0x1c6a50bc5030a65 0xf2c2e9471b8ebe 0x16cc2da893c9433) (w 0x287630085349437 0x14da4a1c3191285 0x28862d48a1f833e 0x13f2511c473022d))) (q (q (w 0x18dc33c4a258946 0x208441788ee944f 0x28a61f784fc91df 0x13f2515c4c109f9) (w 0x2562516c3ef097a 0x15e432e495987aa 0x28c601d8424945f 0x1dc519c3eb06c1)) (q (w 0x28de0478236946b 0x19ba51cca1d0871 0x11344bb4a3b8936 0x8ac03181ae92ef) (w 0x28fe2c78668947b 0x289a520c0df0849 0xc7c1b04a438b52 0x291e2068a40948b))))))) (q (q (q (q (q (q (w 0x3a524c39b09fd 0x12dc22146c38d86 0x293631b865a9497 0x1e0a527c07706c1) (w 0x14da528c8c90486 0x22c0554a538672 0x23e625f88f894ab 0x1a2a52bc5a90bc5)) (q (w 0xfac2f44a598b4e 0x2976281853494b7 0x18d43364a5f8672 0x90c3d04a618aee) (w 0x1adc3414a638ec6 0x16c02f80a294cb 0x299e24d842280b7 0x29a616d82d303d9))) (q (q (w 0x19ea535c5070a81 0x171435b4a6d8c6e 0x1c72537c6890d0a 0x14924d1c36d1346) (w 0x29ce3338a718c22 0x1adc0f682f30d09 0x1a1c304868894eb 0x1a260b58a3c8d0f)) (q (w 0x193a138c16d04e1 0x15c42ea464f8aea 0x17462b885d08bab 0x14221a8c31906a1) (w 0xc641a74509863a 0xcbe18b832e869f 0x174a0d7c16b035d 0x15bc2d045d38ae2)))) (q (q (q (w 0x168e2b785a28b43 0x64a0cac1690329 0x188c4d6419382d2 0x32615b80c8935b) (w 0x286215bc451148d 0x159c2c64a198ae2 0x162e2b3858a8b1b 0x69a2c4c5670b11)) (q (w 0xc4c20541a782c6 0xca618783288817 0xd0a1a2c3110689 0x15a42dc43438622) (w 0xc9e18783268b73 0x16da2ddc5690b75 0x15ac28245b78ad2 0x60e0b081828a0b))) (q (q (w 0x25920c2c1610309 0xdf44764965862e 0xee625883b891db 0x239a50dc5691435) (w 0x1b0400748e782c2 0x1ae635c800e8d83 0x76a007c6bf001d 0x1bec0ed46bf8df2)) (q (w 0x76e37f81da8df3 0xdb237dc72d06d9 0x1ccc1b646ff8e5e 0x1cbe39a836c8e5b) (w 0x102a1b6c73706d9 0x1d0c282440b8e72 0x1cd63a385048e67 0x190a282c7450a09))))) (q (q (q (q (w 0x1d7439146438ec2 0x1cde3ae874e8e47 0x1bea35fc75d0d7d 0x1d7c37546fb8eba) (w 0x1c363af870c8dd7 0x1be235cc75f0d71 0x1d7c37f46f98ebe 0x1b4e3ad86d28dff)) (q (w 0x1bca376c75b0dd9 0x1d6c38e46f38eb6 0x1c9e3ad87268e3b 0x3a399c75b0e65) (w 0x1d540ed400f8eaa 0x1cb63aa872c83b7 0x1c7a373c7410dcd 0x1d04394471f8e82))) (q (q (w 0x1b063a086c08e53 0x1b7a397c7410e5d 0x1c5c37b46df8e2e 0x1b2e38b86ca8def) (w 0x8a367c7170d9d 0xddc011471790a6 0xc6e18d802286ef 0x8a18bc3170045)) (q (w 0x214401147398fa6 0xc3618680228e83 0x8a18cc3190045 0xdc4011431d863a) (w 0xdf61be802286e3 0x8a3a1c8070045 0x20ec0114745908e 0x1d3e42f80228e8f)))) (q (q (q (w 0x8a3aac8630045 0x20fc011475b90ae 0x1d7e42580228ebb 0x8a3b0c7910045) (w 0x208401147919086 0x1db63b680228fa7 0xe02011c7b30045 0x1f5c1c040218042)) (q (w 0x5e00b83808f67 0x1eca00ec01d0701 0x1fcc38b43818fe6 0x14260b785088e2f) (w 0x1ce2064c16d0191 0x1fc43a0415f82be 0xc363ea830c8e73 0x1cd218ec16f0639))) (q (q (w 0x59c282473582ce 0x1cce0b387328a0b 0x1d123a0c7cb0e85 0x1f6c3a347438fce) (w 0x1d3e3fe874e8e8b 0x1d6a3aac8010ea9 0x1f7c3ae475b8fee 0x1d7e3f5875e8ebb)) (q (w 0x1e423b0c7890ec1 0x1f3c3e947918fc6 0x1d963b2876c8f67 0x23b2011c7ab0045) (w 0x5e44fe476d86e6 0x19842bb85248fa7 0x10a4212847f0c2e 0x201e0bc85188faf)))))) (q (q (q (q (q (w 0x20860bc894704f1 0x5dc13282631325 0x216a41dc27f04f6 0x22ec00b801d0042) (w 0x210e4fc8278907f 0x211e25c84c30039 0x1684425c20d0cd5 0x10a41d0861310a3)) (q (w 0x214e24d88f30846 0x215e06c80dd0e81 0x217e41183391055 0x10ec203833b0d75) (w 0x16a44154863886e 0x214433348bb9062 0x23b621083a110a3 0x25ea4fcc31f084d))) (q (q (w 0x19ea4feca2f0bfe 0x184431a854b0b4e 0x14542fd865a947b 0x29de1f38360948f) (w 0x252253cc3e309d5 0x2526337866b0406 0x29ee0cd81a11325 0x7b253ec6450d09)) (q (w 0x14ca53fc2510496 0x2a0628185a9033e 0xdb24abc4a712ad 0x11aa541c3db07c6) (w 0x184c2234a858c7a 0x2a260cf8a16950f 0x2a2e2b385690bc5 0x2a360b181610375)))) (q (q (q (w 0x2a3e20a80f70199 0x1636397874b0b19 0x1392548c2690521 0x189c53e4a93894e) (w 0x144c2bb892c952b 0xc3c18a884510c2 0x19a41d285a0952f 0x2a6e30282909533)) (q (w 0x2a254ec6490cd5 0xbc454a4a9f8122 0x2a4a550c69309a6 0x2a8e5418a938906) (w 0x14d2552c3a30111 0xbc43434aa7833e 0x19aa555c4a31553 0x125c41f4aad874a))) (q (q (w 0x1914496866b074a 0x1344265883e955f 0x2ace2d485309563 0x298433c4ab58a06) (w 0xa3a55bc5e114c3 0x6741494ab98bfe 0x5c00e87549577 0x1a4c53e4abd9186)) (q (w 0x2b06178830a957f 0x2b0e2b385690bc1 0x5840b385150fc9 0x2b162d485e08fcb) (w 0x211442e85790a25 0x28ba563c30f062a 0x1c2c1664ac98c6e 0x2b2e31c8a82859b))))) (q (q (q (q (w 0xa9c17381db0e29 0x2b36170830a8e2b 0x181a567c56d0cb5 0x13442214ad184ce) (w 0x2b5631d865e95a7 0x189c3454ad78586 0x3dc07c885a95b3 0x85410b867a95b7)) (q (w 0x2b7e349892c95bb 0x159c37d87490b15 0x2b8e174830a95c3 0x8541098ab915b9) (w 0x2b9634d8ac09573 0x91e12386bf0e09 0xa3a382c0310a31 0x1c82573c26705c6))) (q (q (w 0xc3c01883270d86 0x2bae2b5851495d3 0xa52576c5b70cf5 0xa3a577c2150426) (w 0x159c5674af1842a 0x58c0b081bc959f 0x2bd60f9866095e7 0x196a57bc15115c9)) (q (w 0x2be62c28385138a 0x14d2286c50d0c0d 0x84c50b4afb80a6 0x140c28a4afd842e) (w 0x2c061dd853095ff 0x145a57dc05115f5 0xe141934b038062 0x1e0c0a88ae2960b)))) (q (q (q (w 0x17da571c8011186 0x140c2894b078b7a 0x1c160bd87049613 0x1462585c3d70e61) (w 0x2152586c38b0722 0x19aa587c85d0d4e 0xb64588c2890c2a 0x15b42b486789627)) (q (w 0x2c5e31f867c962b 0x2c6634986a71191 0x2c64463869b119d 0x2c6e2de86869633) (w 0x199a58ec40d084d 0xecc33c4b1f8aee 0x2c8e25684e91643 0x1972575c56715d5))) (q (q (w 0x2352592c58703e6 0x194c2864b2785c6 0x194e4e2865c8a1b 0xc5a594c3d706bd) (w 0x26945924b2b808a 0xbc0de4b258b0e 0x8400e8742965b 0x7d457a4b2f802e)) (q (w 0x295612d8a5495eb 0x110a595c1691655 0x5c428c4b318946 0x2cd635388709667) (w 0x39459bc3311661 0x2cee3a985b69673 0x2cf63c1825b1191 0x4b259fc63f0cf5)))))))) (q (q (q (q (q (q (q (w 0xe7c2504b41821e 0x165c4964b43884a 0xd1c1e94b4585ba 0x134404883f30b7e) (w 0x1cbc3a58588968f 0x2d2e3ac85b69693 0x2d125a6c6390cbd 0x743ae4b4f8d1e)) (q (w 0x2d464408021002e 0x112a5a9c6110d15 0x2ac42214b55881a 0x23645374adb95b6) (w 0x23645324a6f8d36 0x299634d8253049a 0x145a5abc6130841 0x127c41f4b598a06))) (q (q (w 0x2d761c4865a96b7 0x96c5afc1510615 0x2d8e2d3867896c3 0x29e0568133014d) (w 0x394099c3310885 0x2d9e1bc84a096cb 0xd725b4c6490cd1 0x2db62128b6b863e)) (q (w 0xe7c5b7c017065d 0x1cba5b8c423084a 0x1cc25b9c4ad094e 0x13a25bac4ad094e) (w 0x8455e4b7787ae 0x113c2114abd9186 0x16ec2f14b79881a 0xf961f284ea96f7)))) (q (q (q (w 0x94e129824d03d9 0x29325a2cb4511b1 0xa2c3034b7d88fe 0x2e061a6844696ff) (w 0x1d6a5c1c0e10045 0x2e1645b8021003a 0x11025c3c6390cb5 0x36c5c14b8989a2)) (q (w 0x5b44d383809707 0x6ba4d3c31d0632 0x2e2e2a38541045e 0x6ea284c5730a11) (w 0x8cc2e84b8d833e 0x178a54aca95131e 0x2e3e28a8a170366 0x23da5c8c4150635))) (q (q (w 0x2a25c9c595093e 0x67c2dd4b95811e 0x107e20f8288972f 0x2e3e28185a9171d) (w 0x16e25ccc3c50ba5 0x2c024dcc1a31372 0x16142894b01866a 0xe841974b9b8642)) (q (w 0xcd619a835a973b 0x14c25cfc1a50525 0x144a5d0c3b3075e 0x16e25d1c30f062a) (w 0xd6c41c4ba58ea2 0x20fa5d3c311061e 0x13242204ba9872e 0x150415185429757))))) (q (q (q (q (w 0xd42151c61f0ce2 0x14e629c8bad8796 0x124c05f80170631 0x19421084250932) (w 0x147628e8426975f 0x2a405580370111 0x4ec118809c806f 0x15e42f1409d827a)) (q (w 0x2ec635286668463 0x10a25d9c4a30869 0x163c3334bb58936 0x18942de8a64976f) (w 0x1154079892494cb 0x2ee62bb8512924b 0x17a25ddc6931361 0xf241a84bbd87da))) (q (q (w 0x19b25dfc447088a 0x18fc49e4bc18b36 0x19fc33e83b70b62 0x28744684bc3886a) (w 0x164c0c78520943b 0x2f1e2bc8a4c978b 0x14f62a0853d0a85 0x147a5e4c5070a41)) (q (w 0x1d025e5c54f0a0e 0x17d25e6c0e101b6 0x8e42f14bcf87aa 0x153c283853c97a3) (w 0xee41df4bd38c42 0xefe2d783330773 0x29f25eac40d0841 0x1a5c3424bd78c3e)))) (q (q (q (w 0x58c0b2828e97b3 0x218431b885c97b7 0x13e45eec69d0d52 0x2f86283861c97bf) (w 0x108a5f1c44f0889 0xc32021c4210086 0x98430340c18182 0x13e25f2c3150626)) (q (w 0x17143434be7829e 0x1a1c11a814097d3 0x2fb6177814d17d7 0x2182060c0dd0181) (w 0xa6440f4bef9312 0x16f4298884897e3 0x21843408bf38b4e 0x2b1c42a86070c6e))) (q (q (w 0x194418a83130622 0x242e22c890a958f 0x2fd618783111381 0x2fe65878bf79072) (w 0x15dc2c785131089 0x13da5fdc315061e 0x15e45d14bfd88b2 0x300631b860697ff)) (q (w 0x27ce189831113e5 0x1a0631285bd0d01 0x300e18983111311 0x23ee206845111f5) (w 0x13da602c4510211 0xc4421c4c0787aa 0x1a41ae4c098626 0x303618783111817)))))) (q (q (q (q (q (w 0xc32607c4c30d0d 0x20e2608c021002e 0x5340848c13981a 0xc3c188835c982b) (w 0x30663148446982f 0x306e18a830f0c5d 0x1dac41c8077182d 0x2014609810902ae)) (q (w 0x1094196830d018a 0x2112609c40d0182 0xa6440f8c131836 0x64a609c29d100a) (w 0x39460a4c1d8412 0x30418983110872 0x1a1a060cc13107a 0x2184178869b17e6))) (q (q (w 0x215421a89890946 0x1144420883d17ee 0xc440608bf388b2 0x2fca060c3150626) (w 0x2fce18a83130622 0x304e18a8311154d 0x30425efc4bf17bd 0x13e421483970786)) (q (w 0x213c0ad845909fe 0x307e2638686982b 0x170c610c4d50d0d 0x30965fb88409847) (w 0x166c32282db0cd1 0xc4c31a8606984f 0x3043c74c29862a 0x11141e484468183)))) (q (q (q (w 0x2f8e3118be29857 0x10925ebc68d17ad 0x108a616c423073e 0x26fc3b54b439686) (w 0x304c40249bf9072 0x169c2984c2f9092 0x30ce20689249863 0x30d631085530c65)) (q (w 0x10a261bc54f08b9 0x10342204c398932 0x110403284449877 0x30fe1d085a0987b) (w 0x3e4620c3490885 0x311624e801d1887 0x188c206844f1879 0x312632a8512988f))) (q (q (w 0x2ace42a8ab310c1 0x15040d683cf0ba5 0xf0c00e4c4b8a8e 0x313e07c844a989b) (w 0x188c22986ab0c65 0x31462c785208c67 0x64a031c063088d 0xc4421a459d8b3a)) (q (w 0xa0c2904c538626 0x163c2ca832e8507 0xf0c1fa801c98ab 0x315e27c84ff08ee) (w 0x1f5a62cc3d506b5 0x9e413d8171019e 0x3176067827a98b7 0x2ac10082b511ad))))) (q (q (q (q (w 0x52c04580a50282 0xf541f480690ed6 0x1f541888ba706ba 0x80641c830f109e) (w 0x302421a80e50946 0x2fbc18983110f1e 0x235e06083130622 0x45a1a4c3490895)) (q (w 0x2fe223dc64908f6 0xc240844bef8ca2 0x18dc5f28bf08613 0x23ec4308bef10ba) (w 0x235e46b883d0f1e 0x19a433382b31445 0x20e45fa885517f6 0x2f9431a863710ba))) (q (q (w 0x218400c8299103e 0x184c3354a2391f6 0x235c51180c097df 0x2184078820091af) (w 0xc4421a84a31312 0x11cc21142018626 0x80441e447988f2 0x1382100c0c111ae)) (q (w 0x8043c748d787aa 0x5544f981408403 0x45c176809508ee 0x1aa433582b314d2) (w 0x210442787d50936 0x30400c847b0402 0x2fcc5d984f88567 0x31324f9c3130622)))) (q (q (q (w 0x199c27f84f90742 0x18243098c3c9447 0x2fe63528c569767 0x2aca524ca490cdd) (w 0x311427c8bf90d22 0xc544278311029e 0x1154221834d1092 0x1aa45f34ab381ea)) (q (w 0x1304559847317cf 0xacc41e878f08aa 0xace10088410182 0x39407a8c091079) (w 0x9ec16487b09567 0xa6440f8bf984c2 0x2acc22c8109019e 0x2772559cc0d02b6))) (q (q (w 0x11dc4b04bfb84c2 0x1e3c559883892c3 0x80442082b310ba 0x131c27d40c18182) (w 0xace22c878e8403 0x30ba559c6b109fd 0x3042606c54d0ab2 0x163c5b44c11803a)) (q (w 0x30464278c1096d3 0x3102617c4c509f9 0x1aa41de4c4181ea 0x31360348108988b) (w 0x1a1a62bc2990f1d 0x20f262fc3c3078a 0x1e3c0ad89f317be 0x56c5118c1493e7))))))) (q (q (q (q (q (q (w 0x10a4533878f081e 0x19ac15e827b019e 0x27cc430863710ba 0x2f9431a8261109e) (w 0xf1c050809c93e7 0x15e09d810900ae 0x2f941598bdd13e5 0x305a04ecc57103e)) (q (w 0x20e460480e5189a 0x1e3c0a788fb107a 0x18dc13d8861019e 0x27424d885d0592) (w 0x98415987b117ca 0x300204ecc57103e 0x199a050c3150626 0xe6c21082b38c26))) (q (q (w 0x56c27e47b1872e 0x288e0a784fe93e7 0x1ec25eec4131879 0x1b6407547b18732) (w 0x1c3e369870e97bf 0x3092600c0cf12dd 0x171c2f84c15813a 0x28fc534824d184b)) (q (w 0x1f541308c29161e 0x21542c78651109e 0x2154606878f17e2 0x127c24b8c11182a) (w 0x304c5a3884897e3 0x1dac3a686cb00f2 0x2e9c0fc83e90b16 0x1c2898c170a2e)))) (q (q (q (w 0xd9418a830f0016 0x20e442a809d1082 0x6c42af40078ca2 0x2fc400388448017) (w 0x127c24b8c11182a 0x50c1e88686800f 0x39434980c105e2 0x10d460488610946)) (q (w 0x210418983111312 0x3044003883d013a 0xc32003c49f092e 0x26e20a1c0f501de) (w 0x18ec52e853102fe 0xc4405086070a2e 0x21343e8831306ce 0x9845ff8315061e))) (q (q (w 0x128c34d8ac686cb 0x1894285863504c2 0x2ffc42a83651092 0xd965f2863710c2) (w 0x10d41b3c8fb1079 0xc4c18883650d97 0x2f9431b88610f1e 0x1b2a1b2c00710ba)) (q (w 0x1b2e3c783130622 0x11140a180dd12e9 0x50e228840d0c4e 0x4f40a2814b137d) (w 0x20f460480e505e2 0x30436584a30286 0x11fc3c7809d1082 0x21745f2863710c2))))) (q (q (q (q (w 0x1e1b28845000e 0x1e3a0a1c03b065d 0xbc409e43658296 0x1c62b881e8d97) (w 0x21261a88440800f 0x315c40f80cf17f1 0x30241b3484d90ba 0x1dac1b2810901ca)) (q (w 0x305c1ad806907d2 0x1e3c18783111072 0x210413080a110c2 0x217462b881f013a) (w 0xd943654367909a 0x10d43b580e50946 0x20e441e83e91812 0x21841b38451174e))) (q (q (w 0x30418983110142 0x315c40f82610f1e 0x28604e884110ba 0x128c178814d0279) (w 0x302421a886101ca 0x30418983111312 0x30604e88410f1e 0x24a2189c5771745)) (q (w 0x20f415e896f019e 0x1e3c0038bf30182 0x98461480070cda 0x24a2189c3130142) (w 0x207c1b2c0df08a2 0x1c3c788450626 0x199a060c0c1107a 0x207c1308c29161e)))) (q (q (q (w 0x163c328800718ae 0x2fdc05080c110aa 0x1112003c09d1082 0x307428f409d8826) (w 0x24ca050c6170a46 0x1a3c33340c18d4a 0x1082189c6450b1e 0x1a4447b43678936)) (q (w 0x81c0c946cb8936 0x1e3e47882928ed7 0x110c222834d1721 0x8a42e948398c52) (w 0x93e124824e8453 0xd3a426c6250a81 0x21762a185450c52 0x25d61c8846306d9))) (q (q (w 0x26e617182e51279 0x8144dfc0450325 0x18442908ac78a3e 0x1a7c2c789330cce) (w 0x196c1c5835a961f 0x1d825c8c57f07be 0x1e7c00b801d0042 0xad615a81169747)) (q (w 0x199c10682b103d9 0x5c5c242b18cd6 0x1b0c4ba4b85916e 0x197c13d865d005e) (w 0x104c5d5497584f2 0xad409d4ba78c4e 0x2f9606c84249757 0xb8c1d987031695)))))) (q (q (q (q (q (w 0x2fc633e867905ca 0x1bb40748abb0305 0x2fce38086fd0d82 0x1982233c4670c85) (w 0xf442e8464383f2 0x190c13c4bf7846a 0x15421c4643858e 0xd0a5fcc0e90526)) (q (w 0x58c1494bff875e 0x1ea2604c0e502ca 0xcc421d47a99302 0x1f962bb87e4981b) (w 0x2a32608c45b1481 0x15e45234c138486 0x305e2bb8514982b 0x199a493c927086d))) (q (q (w 0xa643c34c1d8936 0x16f431289b09853 0x315e1c6835a989b 0x102a630c147136d) (w 0x128c343440b8e5a 0x15dc5e44c638b4e 0x319e309844a98cb 0x12ac33c4c698d16)) (q (w 0x122c4974c6b8c6e 0x31be312868498db 0x25de269862712ed 0x2172638c4510881) (w 0x169242ec5450782 0x102a2d2c69b0b7a 0xf2c1a7440b88ca 0x1f340b087a898e7)))) (q (q (q (w 0x17823d4c1651852 0xaf44a94c758b4e 0xea410785a092a7 0x31e6392834298ef) (w 0x109a5e5c4191795 0x33c29f4c7b8c26 0xc2c15e82788a7f 0x1f340b08165029a)) (q (w 0x31f611c82e11852 0x31f4546829d0f91 0x17145344a8d97b6 0xb3c38686e297b7) (w 0x261427081290292 0x1f2460987d907ce 0x1fd42558279053a 0x1a4c35387e10ffe))) (q (q (w 0x7440b081650d52 0x1f343d487fb03ae 0x1e1c54687871852 0x126c5f78a668e1b) (w 0x1c3c06a4a8d88b2 0x7440068005059e 0xf0c27f400583ae 0x740ad8be703a3)) (q (w 0x191c0af83670742 0x19ac06e80d90c26 0x1fbc15e8a8d1476 0x57e13c849b08b2) (w 0x2c8c1d785fd1311 0x1f340b0815e83af 0x102a0afc1651852 0xd6c30385af0716))))) (q (q (q (q (w 0x128c198867909c2 0x191422284470ffe 0x59430486130c6a 0x1fb43e88167001a) (w 0x361f3870d0fba 0x110c084833113d9 0x138427584a3028a 0xf9c006866b08fe)) (q (w 0x33c15e815f0fc2 0x594604827d04f2 0x1f3438687dd02c2 0x17e2006c7d91852) (w 0x320afc59507ea 0x1fd438687dd08a2 0x1274524400d8f0e 0x28fc3f286688817))) (q (q (w 0x9e422282bd0c26 0x1f740b081651812 0x3461487cd0e1a 0x30240998534801b) (w 0x58c00686290fd2 0x114438687dd02ce 0x363c3870d0fba 0x14095812109c9)) (q (w 0x9e413e800d0946 0x30a43e681610ff6 0x13043f0400582ca 0x1f743fd800d000a) (w 0x2c72002c7a90e1a 0x11443c3400d93aa 0x87a099c70d0fba 0xa743c34163819e)))) (q (q (q (w 0x4cc604830882cf 0x9f40678af300d2 0x5940b387c9000a 0x1e1c0b08c290f9a) (w 0x4ce18a8504800b 0x1cd20b0c3150e65 0x10345f14165862a 0x14163498c2682cf)) (q (w 0x2bda386c68f1899 0x188429e470f84b6 0x1cce30f8bd88a7b 0x163239ac4970ed9) (w 0x189c54a458d8ace 0x1e1e34d8b448edb 0x2c923d4c6091479 0xdbc5b347c983e2))) (q (q (w 0xefe25883be8f9b 0x15162a2860b0a91 0x2be22a4c557161d 0xf641df47d1870e) (w 0x1f660bc821e877f 0x1472317c5030c5d 0x19ac3378b110c26 0x1f764c887928a3b)) (q (w 0xa9c0588afb1325 0x6ec13e8279042a 0x67c130898d0526 0x7cc13c47e1800a) (w 0x67c13087e10376 0x1f84013827c8fc3 0x67c0de800704c2 0x2a242b481790a06))))))))) (q (q (q (q (q (q (q (q (w 0x1cc438e83268fc3 0x1bf42be85b88fcb 0x1fa600287530ad2 0x1b0c3f6c1650c0d) (w 0xcec19c80e70516 0x1c21a843711aa 0x60413e47ef800a 0x1fee348898e8feb)) (q (w 0x9562cb82550bf1 0x19ba3ffc19f0525 0xf541af49918742 0x27560cf8a5e9327) (w 0x27b615382a9051d 0x8544e1c9c30a65 0xce42984a3d842e 0x27e254ac5031493))) (q (q (w 0x10d41ad8af38806 0x19143498c6e95ef 0x2c3e44f8b2e95f3 0xb762cb82dd0cdd) (w 0x12ce37f873f0965 0x144a39fc3390871 0x2c8e30083210af6 0x2c9607382690525)) (q (w 0x3182597c21d0b75 0x51c2754b458956 0x2f6624583e916cf 0x1a2a5f1c48b0cc1) (w 0x26945174bef8b96 0x15c450449a58af2 0x21c2504c6250a96 0x1d92604c3ed07d2)))) (q (q (q (w 0x1dec00e80170042 0x7460e884f88ef7 0x179a609c68d131d 0xd9a109c213043a) (w 0xbc45094c27889a 0x179c0fa858c9427 0x1440754c298bc2 0x110a626c291051e)) (q (w 0x24f2630c05900ba 0x145c28a838d0afa 0x12bc33c4c6f800a 0x1cac1a14c7d8c7a) (w 0x12bc258893c8e57 0xfc400b4c7f800a 0x166c3334c8187ee 0xe1c2724c8390a2))) (q (q (w 0x1450d4c8589d2 0x20ee002883a9437 0x1ad253dc00514f5 0x1400746b5800a) (w 0x1ae600286b8801f 0x1aea361c0050d85 0x1436046bb800a 0x1c0600287008d83)) (q (w 0x1bf2381c0050e05 0x1435f46fd800a 0x1be600286f88d7f 0x218a0edc00503b5) (w 0x1449e4863800a 0x91e0028246927b 0x1c52574c00515d1 0x145e14715800a))))) (q (q (q (q (w 0x2fc60028bf09787 0x25d24dcc0051371 0x145f94975800a 0x1e8c2288884800b) (w 0x113c22d879497e7 0x144a5f9cbf3190f 0x69a644c93d0642 0x1cf2645c6c10dea)) (q (w 0x1b04380472d8e5a 0x16dc35d87528e7b 0x23444c483b70676 0x21d41f48780991b) (w 0x1b1e35a86c68f03 0x323e0c186c10ddd 0x179a609c61f1825 0x743c84c9187ce))) (q (q (w 0x324e4488021002e 0xd6a64ac6c306d9 0x2e8a64bc3d70666 0x2eec64cc46d079e) (w 0x2b7c48c83a514de 0x1e7c3c4878705b2 0x297c3c94b4f969e 0x2d3c3138795033e)) (q (w 0x1e1c386892b0f36 0x1e1e3cc87890f3e 0x29f42e4846d1745 0xe9434986251776) (w 0x2d3e16c8adf1232 0x1a4c5dd8c9914f9 0xb6456f8919074a 0x1a4c51f87869933)))) (q (q (q (w 0x14ca3c3c2d90c8a 0x2f4264dc2930c06 0xa4a64ec7a10aee 0x14dc27286030866) (w 0x24ac0a2819f0a66 0x126c3cb8c9d0616 0x2b7c23f86930b4e 0x2464313879505b2)) (q (w 0x2d3c3cd8c990f0e 0x11b426a8ba28f0f 0xe9434987870d0e 0xbc416c8adf1232) (w 0x68c172898c8f0f 0x26461cf8990969f 0x2eea64cc17904f9 0x115427f4bdb97b6))) (q (q (w 0x5ac4de4c9d82b6 0x283a64fc545137b 0x318408440cb8196 0x1cec2474a0f81ea) (w 0xd442214ca18df6 0xbc6474ca39072 0xc2a647c27904f6 0x1782652c20d0406)) (q (w 0x329e2d786790762 0x32a625883330869 0x151a655c17f04f1 0x32b631481ab069a) (w 0x32be25484a50e61 0x23a2658c2170b6d 0x5e40e048e98c6e 0x32d60d7854a9967)))))) (q (q (q (q (q (w 0x32de2b785750cd1 0x1efa65cc4ab11a9 0x1741a74cbb8592 0x87435f8718997b) (w 0x17a42f1802b160a 0xb044cc81c10a32 0x5e42bc89fd058e 0x33062a68542997f)) (q (w 0xd0e39887270685 0xa3a627c34d189d 0x32ec45f4cc3833e 0x330e1308cc2998b) (w 0x3252663c521113d 0xd82664c0e701d2 0x67c0df4a15942a 0x21bc666c0771997))) (q (q (w 0x96c3bd88150472 0x333e1ba837f06f6 0x188c623840d1091 0x15bc2b0852099a3) (w 0x5c45c64cd38ae6 0x333c294823919a6 0x24f25c6c815113e 0xa845d14ccf8b02)) (q (w 0x33561bf837b06ea 0x67c4da4b8d971a 0x336614c882e99af 0x336e11c81bb02f2) (w 0x1e7a66ec0d90e2d 0x2e3440a819f19b6 0x336e0cf8998971b 0xdfc1bd829d1745)))) (q (q (q (w 0x2e365c68cdf86ea 0xd6a670c2c112dd 0x18943414ce38672 0xdec1bf8ba299cb) (w 0xb8c0024ce786ea 0x1cae361872a99d3 0x33ae381857f1695 0x21bc58780771965)) (q (w 0xdfc1bd83750a9a 0x5c40bc8cc69967 0x8e403b8cc78382 0x205412d877b0ade) (w 0xdec1bf857304b2 0x15bc6634ced86ea 0x26fc28f4cc78ae6 0x15bc0f189bf8a42))) (q (q (w 0x33b44374cef8ae6 0x17a41ac880699db 0x19a445f8cbf0af2 0x5e413c82bd060e) (w 0x331c6778b0f04c2 0x33b445b8cdf102a 0xdec1ba85750472 0x9cc2b7856506fe)) (q (w 0x175c2858562997f 0x33b62038606998f 0x1c0c38081650d82 0x1d413c82c70582) (w 0xb8c63f4cf1836a 0x101c05887ef0522 0x33ce31b884f0aca 0x33cc0028975164d))))) (q (q (q (q (w 0x9dc4bc865d0722 0x18dc130884f0aca 0x33ce0b08606964f 0xb0447386fd080e) (w 0x5cc0bb8b2704f6 0xefc31b8cf10382 0x331c65b886f117e 0x213c2b28199033a)) (q (w 0x33a2593c261102a 0x2c940b9817705ca 0x2c9c0dd8999051e 0x98440a884f0aca) (w 0x1bf405d8cf2964f 0x1bc17282e311ce 0xa4c147817302ee 0x331e13081bb037e))) (q (q (w 0xf5444884551455 0x181a674c35f1366 0x1bf43608161016e 0x9e416382c10e02) (w 0x33a40da8075043e 0x18dc6638199033a 0x158c2858cb7117e 0x18a42a5833110de)) (q (w 0x8e42eb8b2716a2 0xdfc1bd83750ae2 0x22ac42785730aca 0x1dea593c261102a) (w 0x2c9c45b825b1966 0xbfc1508ce51186 0x15d411c8307060a 0xdfc1bd83750ae2)))) (q (q (q (w 0x339c5c688ab05f2 0x4f2182c815197e 0x10dc05e84a30216 0x331a593c0e7080e) (w 0x32dc46188bf0c6e 0x21bc18382ff19ca 0xc140cb81bb02f2 0x15c42ba8239102a)) (q (w 0x22ac17c884f0aca 0x39c21b4305971a 0x32ce3128bba971b 0x336465f81c90609) (w 0x272c14741c999ce 0x272e2068c26860b 0x309e24d840d0085 0x10d265fc0dd19b9))) (q (q (w 0x7ec28a4cc7880a 0x1ae44984cd983ee 0x287619c8a1c9263 0x28e203dc6c700f5) (w 0x2872363c34101d2 0x128c4408a39833e 0x15d434186870c4e 0x1bb437e4cdd8ae2)) (q (w 0x33a622c895c99cf 0x18a678c0f30885 0x1c0c3ac406380ce 0x33d60b8827899e7) (w 0x2bfa67bc5ad1279 0x18dc32e4cf982f2 0x33f60b8827e99f7 0x294a67fc3391569))))))) (q (q (q (q (q (q (w 0xf9c4ef4d01833e 0x341625084209a07 0x341e2be857b1279 0x110a684c06106a1) (w 0x1040c94d0b889a 0x343e24084e09a1b 0x136c2408a1b0cf1 0x98c13c4d118c6e)) (q (w 0x12b42d986789a27 0x101425784349a2b 0x1afc3a44d178672 0x346653d85348e93) (w 0xd060d0834114b9 0x15bc2ba86a91839 0x285c0d98afe983b 0x347613982a49a37))) (q (q (w 0x347e37e819d0d75 0x196a690c3e710dd 0x1972691c63908c6 0x1bf2692c63b0582) (w 0x7cc49e4d278b62 0x179c0fa85e09a53 0x34ae19d86ba83eb 0x15fc32d83870bc1)) (q (w 0x180433b84349a5b 0x3a401486ba9a5f 0xa5459281bb037e 0x1d442db8cb1043a) (w 0x213c2b287310dfe 0x34c614c879e9963 0x3002699c4590f3d 0x48c3df4d35857a)))) (q (q (q (w 0x1cc466181609a6f 0x1fbc65484631372 0x108c201886f0c0e 0x18dc427856502f2) (w 0xbc067847f04c2 0x1fbc14e88148fdf 0x9e40fc83911a66 0x1e7c32f896f0cba)) (q (w 0x307445f82610c6e 0x22fc65d8d31105e 0x1fbe698882f183a 0x328a699c0f30f3d) (w 0x1ac408484010102 0x33c27c84f7141e 0x1fcc32f896f08fe 0x11540ad837b06ea))) (q (q (w 0x13046998cbb0f3e 0x22fc31b87ef1102 0x2244698882f183a 0x1fbe1788c1e86eb) (w 0x230c448869d0ae2 0x11fc681437586ea 0x28142fd85329123 0x5dc0024c1d8b52)) (q (w 0x87c3ec8b271977 0x1afc38582cf0242 0xb84130884f0aca 0x1efa593c2e505c6) (w 0x2a8c16747bf858a 0x1afc593870b09d2 0x1acc32887bf0e06 0x213c2b282bd0616))))) (q (q (q (q (w 0xdd425584d90392 0xb84698882f19aa 0x175c46182e505c6 0x101c012873c8d67) (w 0x10dc38b87bf033a 0x39407680f10526 0x12ac42785650d66 0x9843cf814d06ea)) (q (w 0xb941718d31105e 0x39c43146b39186 0x5cc43780050dfa 0x25bc13c802f02f2) (w 0xdd4255884f0aca 0x1c5e17282e304c2 0x52439ec07706bd 0x2fc42db84e90666))) (q (q (w 0x28e41ba84ab0aca 0x1c0c373875910de 0x31ac4f082c70e02 0x22dc35388bf0c6e) (w 0x1c5c15e86b30616 0x159417082e305ca 0xdd446184ab0392 0x1e7c0a68d31105e)) (q (w 0xaf469b896e8d67 0x340c4c2847f0cda 0xdd4255856f0aea 0x227c58684e08dcf) (w 0x32342a683dd02ee 0x21bc37388b71962 0x39c19883b70a8a 0x65c0cc89891156)))) (q (q (q (w 0x255c6618291117e 0x23544c688db0cfe 0x213c2b882610d66 0x20bc1ba88c30956) (w 0x1e7c14e88151a62 0xa346068a088d67 0x7ac3f981e3032e 0x121c1f241e38ae6)) (q (w 0x1b9e11085e687cb 0x78e0cf81e31155 0xdb238bcd31105d 0x334c44f47bf894a) (w 0xaf413c817102f2 0x15c43498cb30616 0x1fce40a8cd50392 0x1ea504c0e90d75))) (q (q (w 0x213c64885e707da 0x122c06a4aa386ea 0x2b2c32f4b2786ea 0x1b0c3688b2709c2) (w 0x2c943c780e90d6a 0x2b2e1ba884f0aca 0x152c19889b310dd 0x67c0da88ab0c4a)) (q (w 0x9e40bb8acb032e 0x1acc2b9857112de 0x2b2e1ba871704c2 0x6fc0dd81771545) (w 0x1e3c11d822101d2 0x15940f18715164a 0x78e35987170ce2 0x5dc12180710381)))))) (q (q (q (q (q (w 0x1c0437186c10292 0x3a407381990df2 0xb240f18291051e 0x159456582c1058e) (w 0x2a8e38b8261109e 0x884593c71512e9 0x10cc29a85370bf6 0x67c3638b250526)) (q (w 0x190c31288ab1986 0x128c25484dd0d16 0x15942b885751546 0x1c5c1308671109e) (w 0x1c0a551c3750d66 0xb0416381e311ca 0x2b2c24083db06da 0x159427284e9190a))) (q (q (w 0xdd438b8261109e 0x8844f88b2683c7 0x10cc29a85370bf6 0x67c3638b250526) (w 0x1a2c31288ab1986 0x2a8c0f184a30952 0xbc40a687f3117e 0x15942b88575116e)) (q (w 0x984338879f109e 0x1acc1ba8717102a 0x22ac66e886e83c7 0x15d4178869b19ca) (w 0x78c35988150ae2 0x1ad436880d483c7 0x78e66f81e28d67 0x14ca363c1a50d8d)))) (q (q (q (w 0x301238bc2190442 0x1fce067879f00d2 0x1b6e626800f0db5 0x1494198806916d5) (w 0x103422884470212 0x5143cf85730ade 0x78c44080cf10de 0x91c3f98cca91cb)) (q (w 0x158417182e50bae 0x18a467788c31156 0x20542b288e50c4e 0x78c440814519aa) (w 0xfa403b8a148acb 0x15cc2b7886f0aca 0x34422b2c81506ea 0x1a6c45f88c305c6))) (q (q (w 0x15342fa88ab0d4e 0x213c2b785710be6 0x7261ea83750392 0x32140e48d21116d) (w 0xdd42b284e509d2 0x5e40b9889f1a62 0x25bc699827902e2 0x2204698882f04c2)) (q (w 0x1e7c14e881503c6 0x21bc4d988b68393 0x150c44f83310a9a 0x5e40da86290a96) (w 0x330c13c81971156 0x15cc2b88261131a 0x7240f1888106ea 0x337c698882f102a))))) (q (q (q (q (w 0x15960fd85e88393 0x13822b8ccbf0f3d 0x22dc23f857387ce 0x15d465b86a70cda) (w 0x21bc66283750ade 0x34c441781c9057a 0xdec50783508393 0x110c2228629029a)) (q (w 0x128c206879f08a2 0xdd60e481e31102 0x15c408b80610275 0x110c0a6837501b2) (w 0x1e7c1bf81eb08a2 0x72425181e31102 0x1e7c0f1888101e6 0xeec1d885e68393))) (q (q (w 0x7ae07486c283c7 0x10d41bac3b7144d 0x2ffc21a437b8962 0x15be02a81bc86ff) (w 0x2be2173c71305cd 0x18d433c457185e2 0x18ec32e45758cda 0x1e7e2f088b48e27)) (q (w 0x1c423f9c2390615 0x7cc388c2cf03b6 0x20be1338700902b 0x24f2427c4b91745) (w 0x1e9a437c33f0336 0x22063c687a50f0e 0x19bc58885771665 0x22ae0138b2c913f)))) (q (q (q (w 0x22de013802f0381 0x22fe2b6856b0c0d 0x230e1d783b70bc1 0x1f4c13f81fb0b15) (w 0x5cc473458b82f2 0x166c29248e584c2 0x23960bc88e4941f 0x285631f82a70cf9)) (q (w 0x8ec0df821d0bc9 0x16f4283884c8bcb 0x1cbc0994aa38a9a 0x2be619983391597) (w 0x1bf2588c1330c0d 0x344a596c23f0476 0x29a44844b338582 0x2dae0e487890f4a))) (q (q (w 0x225a332c6650a49 0x2fc644c88271232 0x29ca5ffc5ff0cb5 0x163c49982bd19fa) (w 0x30161ea8a4e94e7 0x6f22b7c04f0add 0x15bc21c80510096 0x30361c685e88adf)) (q (w 0x1dae292803d0ed5 0x30365418c0d06d9 0x313634986a91131 0x32360b982c504fd) (w 0x10e205ec0e70179 0x19d43f64cb181ce 0x1fb61498291033e 0x330265bc5bd19c9)))))))) (q (q (q (q (q (q (q (w 0x32fe31285070b7a 0x330619d806f06b9 0x331641386a51061 0x19ce33985a91621) (w 0x1fea588c6110a3d 0x147a669c6250b96 0xfd427d4cd58a9a 0x2a460738a9099bb)) (q (w 0x1b0c019802b0379 0xa643d34cdf964a 0x33f62cd819299df 0x3352677ccef106d) (w 0x24044188cd58a0e 0x2362480c8291056 0x7240f648d98392 0x25960e4896483db))) (q (q (w 0x2652174c1c905d1 0x72416849958392 0x26be0e489ae85a3 0xb52534c1c914d1) (w 0x72453a42d58392 0x5e0e4801694eb 0x29fa4a4c1c91291 0x72400e4a7f8392)) (q (w 0x860e48020803b 0x2dc2423c1c9108d 0x7245374b718392 0x2dbe0e48b6e94df) (w 0x2eba129c1c904a5 0x7245324baf8392 0xac60e482b094cb 0x3202127c1c9049d)))) (q (q (q (w 0x7242d24c818392 0x327e0e48c9e8b4b 0x2f6a4dec1c91379 0x15c441541c98392) (w 0x32fc3f54571906e 0x5ac3f388010fee 0x16ec11d85e897b7 0x18ec5684d118bc2)) (q (w 0x5340aa879695a3 0x348600b87b29a27 0x12ca166c6bf0599 0x743af4d319372) (w 0x2fe2699c0170042 0x18ec1664d3784c2 0x8400e8d209a73 0x61c2c985209a43))) (q (q (w 0x1b6036835e9a77 0xd7a69ec23d0291 0x34f437e4d3f8096 0x843a04d3d8dca) (w 0xbd45f44d41802e 0x25c5d581409a87 0x17fc13c409781e2 0x351638181649757)) (q (w 0x1724158849d1745 0x18943fd8a7d0b96 0x1fee34886450f12 0x5026a3c33b0871) (w 0x1894179868717ee 0x2faa6a4ca7503da 0xbd45f74beb85ea 0x169c3434bef8c4a))))) (q (q (q (q (w 0x35265f58d489a97 0x14626a3c0e91a8d 0x740114d4d8af2 0x35026a7c0170042) (w 0x16b42f34d41803a 0x354e10c81a69aa3 0x1eca6aacb251522 0xb840a04d57817e)) (q (w 0x356e4de85429ab3 0x9e26aec5b10cf5 0xfbc27d4d5f83f2 0x16c42f14d618d4a) (w 0x15642c78b109ac7 0xe1c1ad4b11976e 0x3596129830a870f 0x24126b3ca190a85))) (q (q (w 0xb326b4c82b10be 0x35b61108d6b83f6 0x4fa52cc4a314b1 0x61c4e44d6f97ee) (w 0x3b4078885a9393 0x35ce2e085429ae3 0x35826bac4c5107d 0x171c2fa4d77898a)) (q (w 0x35ee266883e9af3 0x2eda6bec38906b5 0x15642904d7f8d4a 0x27144f74d818b1e) (w 0x14841d085a2938b 0x361635d8cae9b07 0x2144333839b1445 0x361e56e8d629447)))) (q (q (q (w 0x14ca6c4c1f10bc5 0x333a2d6c5ad0346 0x3b43d94ccf8afe 0x1cce17887329b17) (w 0x35ea6c6c2131915 0x12746904d7b89aa 0x169c2a24d8f892a 0x364e11c85e89b23)) (q (w 0x148a6cac33b1929 0x86438a4d978c16 0x1d242c44d998526 0xdfe1bf84e08e93) (w 0x13fa6b7c6251add 0x35bc5094d9b87ea 0x317c41f864b12c2 0x55427c84fd0732))) (q (q (w 0x35be17884c70d0e 0x2aa6c8c3311b21 0x339c0c14d9d8122 0x125424e883e99cf) (w 0x36861e2883e9b3f 0x263a6d1c34f0a95 0x9244a44da58b92 0x369e0fb87108493)) (q (w 0xac26d4ca1917a5 0x29f43fd8cd3092a 0x148a3fdc7890c8a 0x36043fb4cd382e2) (w 0x2d8c29e4d8182d2 0x23960bb88e496c7 0x293a6d5c061069d 0x141446c4dad87d2)))))) (q (q (q (q (q (w 0x1a0a6d8c6851b5f 0x1eac53488d90b96 0x36ce32282db0f7a 0x29f26dac0771365) (w 0x29f63228683079e 0x25225c5cc731715 0x92c12886491532 0xc2a54cc30b14fe)) (q (w 0x11b46904c7385d2 0x9fc4a987d29b6f 0x24b42cb88d89b73 0x33f4291470d8e1a) (w 0x172c6594cfd8a3e 0x36ee2e585429967 0x1e626dec29d0f11 0x17042f8858f053a))) (q (q (w 0x36fe12c8dbd14d2 0x32ca6e0cd670a8d 0x32ce53482db11b2 0x1d126e1c2e91ac9) (w 0x37160108017003a 0x94a124c2490615 0x26f46dd4b6996d2 0x17e26ddc62503da)) (q (w 0x16fc55e4dc78b2a 0x165c0f64dc98b7a 0x26fc0ff85209b97 0x36460cb8d9083ff) (w 0x180c13282631a31 0x2f262a68bc89a33 0x2d8e308863516c5 0x37122e8c5d11361)))) (q (q (q (w 0x26fa4d8c4cd09aa 0x9e26e6c6670c22 0xe6c4284dcf91ca 0x174653e85d09ba3) (w 0x14926e8cdd10ccd 0x1bc4d94205840a 0x33de2d58cf69ba7 0x6fa6eac17304f1)) (q (w 0x8d46d14dd780de 0x2a9211ac09b012a 0x11346134aa5807e 0x284e34e8a12984f) (w 0x36020afc6a502bd 0x113c6684d8182de 0x1ee003807a99a3 0x1caa480c6511201))) (q (q (w 0x9a405e472b8622 0x368e3498db2817b 0x2be21a1c3110685 0x6404b4315862a) (w 0x2be62b38cce812f 0x35ba667c5671a0d 0x15a467b4d078d3a 0x8b6116823499ef)) (q (w 0x355211ac1a31479 0x18943fd40098012 0xc46188886e8ff7 0x31ba437c30f1819) (w 0x101c05e4a3d95d6 0xc562b58314817b 0x1fea04bc379012d 0x2a2c43747fb8d22))))) (q (q (q (q (w 0x2a2e2668ba290df 0xf042a04c0d89aa 0x355603a86c298df 0x32561ef80751929) (w 0x19ac33786491b95 0x36ce1708cc29adf 0x372e32384951445 0x1caa6bac4bb1ae9)) (q (w 0xd72395c5af0b52 0x24b264ac35b192a 0x45415d4aad955a 0x36963128da49bb3) (w 0x16ea63cc6f918f1 0xf9c3e04ddb99e6 0x153c2e482a29bbb 0x35d451442a38a0e))) (q (q (w 0x35d224ec49d1b3e 0x127427f84f907ea 0x26c0d7449d829e 0x377e26a8d208137) (w 0x19fa34fc69f1869 0x12ac4c483051b22 0x125425d84f8986b 0x141c5638bc89b23)) (q (w 0xb5454e81ec958f 0x8400b831c85ab 0x18443354a9d803a 0x362e0788d8a9bc3) (w 0x24f26dcc1791b71 0x1a8421e4de398fa 0x379e3d888ee9bcb 0x15226f4c6470ccd)))) (q (q (q (w 0x2f2e34f858f1796 0x37ae24b849f1a81 0x15c625184ab0ae1 0x37b63b181470f09) (w 0x25226f7ccb31211 0x23da4a4c30b0496 0xc2a425c6451096 0x1f4c4504df1849a)) (q (w 0x10145414df39062 0x15d21bfc4e106fe 0x2e8a2bac5770bb2 0x22626fac497093e) (w 0x5026fbc6a50d1e 0x37ee2628df98122 0x2440a083c30155 0x166419585249bfb))) (q (q (w 0x2d6e24b8b5a9bff 0x2e665cc83c10a95 0x380624b849f1a9d 0x380e283818b13a1) (w 0x3816308816f0561 0xac47028d670f51 0xf7c1ca47a985c2 0x2a126b3c57b0642)) (q (w 0x1c02542c4af080a 0x251a702c2bf058a 0x251e0c087f5064a 0x218c2028b230e61) (w 0x12ac1df8b23886e 0x38261788a7c9c0f 0x8743cc87f51915 0x2a4433d859b00a2))))))) (q (q (q (q (q (q (w 0xb84174898d0522 0xa9431a81b10492 0x344c15e866b0cde 0x9843c4800712de) (w 0x126c6f787a70f1a 0x1e2429484d90d52 0x169c4e48d5a8493 0x108433c8b9d0a36)) (q (w 0x184c31a86490086 0x19ac3378de10c12 0x16fc2aa89669393 0x13845d187a107aa) (w 0x11fc24b849f1a06 0x12ac215845f1392 0xa943c989678f2e 0x1e34124896f057a))) (q (q (w 0x37bc53e8df49393 0x1e9c3128c8b85e2 0x88a4e4c7891392 0x86c55c85b10426) (w 0xb3c38586bf05ca 0xf9c68189850252 0x30d2167c4ab142a 0x10ea35fc4ab11b6)) (q (w 0x156074829300aa 0x1e843d382cf0f25 0x7dc4e486a70d26 0x9243cb821f12de) (w 0x1e34130879d0ca2 0x13fc3d88ba28493 0x13646898d9103a2 0x1a8422b870b8936)))) (q (q (q (w 0x19ac20c85229393 0x9ec13e82bd02e2 0x141c2a78c3716c6 0x12ac1308c990f32) (w 0xa7c3c589c90f2e 0x2d8e12486a30f1a 0xbd42e48df50561 0x1e242518bd71826)) (q (w 0x1e825ebc68d0c8a 0x32cc386847f0ae6 0x1a343c98bd71bde 0x27243cb8b630f4e) (w 0x15124e4c7890492 0x17b42f581cd197a 0x7362aa84fb1ac2 0x179a5b1c3c50a95))) (q (q (w 0x5e44214bd787be 0x7401083169087 0xcb41958c138702 0x8418d8426986b) (w 0xe0400e801716de 0xd7c1908d9496df 0x2bcc1ae4cbd86c2 0x218c1db8b3a95e7)) (q (w 0xca259dc43b124e 0x26144114d5b8e32 0x10dc11088da9b2b 0x12493cb3b124e) (w 0x214a59dc17902e6 0x1a7c3508457186e 0x98459d4c3788ae 0x127c6904b3b800e))))) (q (q (q (q (w 0x2bcc21a4df5892e 0x1b0c431804b0676 0x2e8c1c1836d0e62 0x1c25184c50976) (w 0xec05248638f3a 0x7e42c64af3807e 0x296c65e81c1071a 0x1d8c53187dd146a)) (q (w 0x382e3d0879d000e 0x18442a581c50a81 0x154464f41c58c12 0x19ac4288c8305a6) (w 0xf04705878b038a 0x126c32883f1078a 0x109a0e2c3d50d52 0x327e1cb839b0566))) (q (q (w 0x10da036c3eb00d9 0x38362578e0b880a 0xe6c32381c51745 0x1aa424d8a3b0cd6) (w 0x16455280a29c1f 0x504213811301f6 0x23c323840f08fa 0x10ac0e284011746)) (q (w 0xbdc3c48a6905b6 0x218c27d8e0f05fe 0x327c24d86a902aa 0x55424d886309f6) (w 0x32ac37e40598d52 0xb8c0998e0501f7 0x181c2d886c10d76 0x18f463e8d370cfa)))) (q (q (q (w 0x14a402c84af080a 0x1e841df879d000e 0x344069878504c2 0x1e344e480cf0f0a) (w 0x1663c987970f4e 0x11415289bd0399 0x109c08a82db173a 0x11f433586671afe)) (q (w 0xfd45d18647081e 0x5546bb86a509f6 0x17042fa41c58936 0x28ec3248a6904a6) (w 0x13b45d185951762 0x1c2c6bb81c50976 0x2724067842b02aa 0x164352849b0f12))) (q (q (w 0x1c35940598f2e 0x179c2c18d26838b 0x1cc459683df0bd2 0x7140178278839b) (w 0x2c401381c489db 0x100c18f843714ee 0x2bdc21184290676 0x117c681847f0246)) (q (w 0x33c21583e7130a 0x1e843c984ab09b2 0x160e4e487a700b2 0x2c2a31ec4071719) (w 0x1ace64284e91526 0x36fc17282e301f5 0x15544b386bf057a 0x1a9c13084d90f3a)))))) (q (q (q (q (q (w 0x163c403879881f7 0x10a4479831f0aee 0xf5c54287308d7f 0x1394270811907ba) (w 0x3ec3c586bf08fe 0x1e1406986bb0d4e 0x1c067842b08be 0x15431e84d90f3a)) (q (w 0x160c3c982610956 0x1e343d389c900b2 0x13a40918d0280b3 0x1e843c283e70956) (w 0x1e9c0678c370f2e 0x3ee3c980591392 0x26322c1c12112f5 0x1c2e17286bf8332))) (q (q (w 0x3a435d85830d65 0x34c13084ab124e 0x2f2c3cc886381a2 0x241c3c28923053e) (w 0x14a407d85d70d3e 0x18b43ce878d000e 0x33c02c8c370f2e 0x322a02cc7a71392)) (q (w 0x3ee31287890d26 0x22c05248f380b2 0x18d44fb8b3a814b 0x128c33581770c7a) (w 0x2f9c15e82bf0e82 0x87c4b786a9053a 0x1d6c3aa87390046 0x23604680a2920f)))) (q (q (q (w 0x29a417f8aa50802 0x103c3358c8306ce 0x7443d8801d0c8e 0x241c00d86a909fe) (w 0x116424d81030202 0x23cc06e80d9019e 0x214c0e88c34920f 0x103c5da849b0d52)) (q (w 0x241c0a7845914ce 0x379c27f490791e6 0x126c4a786a917ce 0x241e48388f308b2) (w 0x12bc33b8bd71371 0x1fb410c8702924f 0x39c5928a910c7a 0x9843ec88e5080e))) (q (q (w 0x1fb610f896f03ee 0x1fb44b3c0e91575 0x1b0433947ed84c2 0xa44548819d085e) (w 0xb8c4f68b3f142a 0x87c3ec81770fda 0x2a140e649bd84c2 0x34408e812b0d76)) (q (w 0x19ca08ec2bf01a6 0x2cfc148867d085e 0x239436082e30c7e 0x249a339c26112ce) (w 0x259c08e49278366 0x223c003829d101a 0x5cc493411d84c2 0xefc08e87b8924f))))) (q (q (q (q (w 0x223c00389bd10ce 0x249a08ec29d101a 0x2a4431e88670962 0x25ec0178673164a) (w 0x203408e896f04f2 0x9844478007053a 0x241c41388991126 0x33c6dc411d91e6)) (q (w 0xc6c18b8366920f 0x7400b80210702 0x13fc0e8873507ea 0x249e35284590936) (w 0x23cc08e89c9829e 0x2aee06789f893ef 0x9fa585cdb91042 0x14fe0bc88210a7e))) (q (q (w 0x370a5a5c7031695 0x19ac33786490b2e 0x34406986c0971b 0xafc70287ed176b) (w 0x9844b3888f0f72 0x163c5e44bcb8e16 0x25ec0b8888b1907 0xa744068bcb04f2)) (q (w 0x2264479800704c2 0x23ca5e5c11d13ee 0x4745e588271392 0x322e19783669797) (w 0x13fc51187b10c26 0x1a8406e81010a9e 0x188461b8de50936 0x3812080c45b0d3e)))) (q (q (q (w 0x9844bd469f976a 0x327e15087a6976b 0x2aba655c0d30fe9 0x1fe43128cb31c12) (w 0x9fc1328ae89a4f 0x2b7c15e82791a6f 0x2bfc1a08577071a 0x23da6dfc62f02f2)) (q (w 0x13546bd8b5b0b32 0x287c6318a1c9b87 0x382616287149bcf 0x2422386ccb30e19) (w 0x29a4707cba3092e 0x17163c485c50b86 0xbc42e28c0d0d0d 0x250434345c59726))) (q (q (w 0x37ac4a0c4cd1212 0xbc46118b931a82 0x28fc24b8b0e981b 0x38465c986451212) (w 0x384453489b117d5 0xbc46118b931b7e 0x9840cf829301ca 0x2fac19c8de697d7)) (q (w 0x25025f5c2f1033e 0x30345f58d33092e 0x308c0a68b93053a 0x1cd41c0494185e2) (w 0x17141788c231282 0xf241a745c59726 0x6c0b5816f0a96 0x16f432286810e1a)))))))))) (q (q (q (q (q (w 0x1714215870d8c4a 0x4e423b81168b8b 0x36418b80950282 0x25621080430846) (w 0x2b1a23bc29d0f45 0x32f24a0c58f0a9a 0x138c19283330906 0x1dc1f48dad06be)) (q (w 0x254065813889c7 0x8dc0cb829301ca 0x25044bd88a2812b 0xaf423b881904c2) (w 0x25c65a447784e6 0x182430883c30782 0xbb42cb86690bea 0x16fc0a6830b05d2))) (q (q (w 0x29745b488a6958f 0xa4c17084330616 0x534130819f1986 0x207440088b30f4e) (w 0x26c451c8d3297d7 0x29a46a184a3099a 0x34ca65ac2f11846 0x125c2bb817915fe)) (q (w 0x32d44848adf1c22 0x30341788c231726 0x29a45458d42996b 0x2c2a545c2f11846) (w 0xc4c48487e7057a 0x1f2c1c08497081e 0xbc46118b93196a 0xa745458e0e9b7f)))) (q (q (q (w 0x36f41788c231726 0x2aec4034a8b9b7e 0x4e44be81409577 0x1f3a4bec08f1bfa) (w 0x13346a14dbf8532 0xb4c3e78d2103da 0xbc461182d905b6 0x1a1c58284e69bcf)) (q (w 0x297c66f85a70e42 0x5ec28986c71512 0x140c003819f15fe 0x51c14b8c0d09cf) (w 0x1dec6998d210702 0x11fc24b8e010aee 0x242456f870f1c22 0x2e4c3868c231bce))) (q (q (w 0x205a3bdc2f10856 0x329414b814509ce 0x246423f850b0b42 0x139e31288ad0aee) (w 0x3946a4814d0f0d 0xa5c40b819f1936 0x22b427388a10a0a 0x29f434386250b4e)) (q (w 0x125c24f8b8509aa 0x1fdc16c891915be 0x139e178877b1062 0x33ba20fc41f0a49) (w 0x117c2114cef89ce 0xb6c46c81c89bcf 0x383e207861c8393 0x38460b6816f0702))))) (q (q (q (w 0x9c2709c3ed0ee9 0x38c21342f385e6 0x8400b801d0636 0x38562cc8c350702) (w 0xbd632282f50561 0x28fa70bcb9d0841 0x191c61a4e198c22 0x38a588cbb71622)) (q (w 0x308c6494e1b8042 0x2b7c365849705ee 0x38762c78b930626 0x28ec18089270f4d) (w 0x38762c78e1d1132 0x109c70fc31f100d 0x1a7a710c6130aee 0x984385821f12ce))) (q (q (w 0x223c42089a11c47 0x180c60b8bb09c4b 0x126c585897b0c26 0x38843354c1782f2) (w 0x33c60b82bd1476 0x386a60bc49b1b72 0xfd45b7cb6f002e 0xc0427f81d10e6a)) (q (w 0xd6a70dc9c90936 0x324c18f85c7179e 0x26840b88dff0a4a 0x184432388670672) (w 0xaf4413858f176e 0x22343f18a6905fe 0xbcf9282 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,144296340689158281091032394228289358675972),(3,67),(4,1324114371378741267),(5,1117020816129425449),(6,66498852845351173483995206),(7,1805979735667294212),(11,119860593524869),(14,119860593524871),(16,119860593524883),(17,80273342496796),(27,62871669684270893737582734),(33,120960776290437),(42,51682885386247),(43,549710667148427715454281367700),(44,9372085527155850805335),(45,6494006103054195196039),(49,9076770979996205637767),(54,508946894765039623),(61,2656412220204165152772),(70,53199193144125146398785671),(74,2654088163001044584274914437197638435888807986),(75,999912927468396679),(77,932337493050777734),(78,9076798003793396162710),(80,70126147096801536703266948),(82,7674566190327542120583),(83,7674638251220450508936),(94,47830500802579),(96,9335137994716412084412),(100,12081062043),(101,14161494171),(125,140204712976536),(128,1139547610426384537),(142,76776124679021165869269079),(153,222108194734179),(161,125358017388681),(175,9335137996365679403184),(176,218259904036963),(177,9999654948),(178,224307217989731),(179,136904097587350),(193,10773348923201055662084),(194,10773348927599370608644),(201,810742502202318980),(202,1026915284316102788),(211,10847144907794660253702),(215,95668787273862),(226,126112335646474244),(228,9408979023553701060770),(230,65799361937179488204363274760380432425),(232,9445746396616225054880),(235,4685909891720273322016),(237,1806001728584532012),(241,62128782958640),(245,15089828501747421822980),(246,102266259734690),(250,62129789599789),(255,71335183677961894102442152),(256,9445881507354093682848),(258,8707894651363545030829),(265,62127776063527),(269,3355828239),(271,3557064724),(276,1144046262788145329),(278,9076838540038198648975),(280,563012083211083824),(282,6912614447),(291,33853833920188962826453008),(292,76473708716116335408111636),(295,102266461036706),(297,132503634845858),(298,77380587593332631719485585),(311,9408947487359112798355),(312,102266662445202),(321,8707908163813707849909),(337,1148554809681158351),(344,77380587633858430155210914),(345,1153060608667254995),(346,119859586490514),(347,118210654806169),(348,1108009767241474203),(358,32038784983802034472189980),(359,21104009731682881281256439944944435244),(360,103915996954786),(362,77380587498728999716487330),(366,9445872508950931742893),(371,1765480327390117934),(372,12819202210),(377,1148522920420991122),(378,9445881522747256332450),(386,69825297104934),(388,9482599315528928624776),(390,80273342496835),(392,17614360255194815450199064448174727207),(393,1148557009375502556),(394,30226798351064124178899015),(395,887298196832829572),(396,896305396087570564),(397,950348591616016516),(398,124804368744580),(403,1459208065542299652),(404,1459221259950268420),(407,125358017388676),(410,463914747386470468),(416,463926292795170823),(417,262474119257666047147497807878),(418,12027736550504854511622),(420,74357129229057803783684231),(423,117661570228358),(424,126457663250566),(434,120960708944025),(435,1139534415280095428),(438,15053020595190753755202),(440,923326993851793540),(442,572025878461669447),(443,932334193106534532),(445,572025877991931983),(446,986377388634980484),(447,4549795767484207653078654483685065601673871366),(448,119860593524899),(451,418877101442646084),(476,38387453479846891496267846),(478,1153060609606779061),(479,572019280922140745),(498,563003284902903825),(517,77380587521266241387331744),(527,584376917884796147473245946020),(542,1153058410315186401),(545,999917878962077846),(548,1148557009912430812),(558,1153058409375654104),(563,15053110685878018891834),(571,76473708761180371711623221),(572,120411020026004),(573,139105066508434),(590,633901773822875877823340552312),(601,311992929976338370547801489474),(602,311992929939422362203222278210),(625,1182076985717155296459112654789294965095809041),(627,77380661434286143938682932),(630,18135842874286626773811206),(642,140204712960173),(644,15436906723),(646,37782953708079925550268453),(654,77380587539282837779161236),(668,131407277514886),(669,1044961022799618212),(670,9187550532977523703905),(671,8117540225481078906921),(674,1071984270166769830),(676,76473745654667421699965096),(690,508950742452011053),(695,391858250309730311),(696,76471199377912325420539956),(697,508960090515800137),(698,626464157735029014700755763281),(705,30527332525343723445526549),(708,13429734148748914294828),(709,901257829432690471489281269780),(710,307042076661112988414421516332),(718,71637304344289428509073540),(720,1080994217999302828),(721,1135039063399170220),(722,631425591254555267487008948396),(726,62129319985199),(731,13503521126143398363182),(732,13503584177088541343790),(733,13503584176538181550126),(738,77380661434357070424629301),(744,633902378470275652120437309614),(745,1144046262788145326),(746,1144045712428351662),(754,4169450593401734242312),(791,463926291520200745),(793,1121528813937500375),(798,6308945939),(801,563000534513369133),(807,1144052860663316666),(809,563009333827764284),(818,76473007717346079250292900),(825,172882219891460233667604993392690105303044),(832,9445881521099398504670),(835,1153061708313116862),(836,105014636109975),(847,262463237855265752723526688774),(857,8032148671856153285989410246230045),(858,1751936540138848260),(859,1148555905367113890),(860,1769950938648330244),(861,1787965337157812228),(862,1153024870445277344),(863,34088417615913),(864,1823994134176776196),(865,1842008532686258180),(866,4686022496006487916625),(867,6912925703),(869,140204713017569),(871,3350797),(873,3252501),(876,3252503),(877,25994340371182922812669956),(879,3350811),(883,508950742586228783),(885,3219749),(886,3252517),(889,3252519),(891,3350823),(892,1769972931565568044),(893,14352044320389790793794),(894,1783483730447679532),(895,14499618272979467206722),(896,1819512527466643500),(897,1842030525603495980),(898,486444287844851717),(901,69822545518633),(902,9445881522748665946326),(903,140203907317905),(904,37480611392548597035008028),(905,68726724984891),(906,4649056922774018572332),(907,56631426015279),(909,3219781),(910,3252549),(911,3318085),(913,3187015),(915,3252551),(916,3318087),(917,314470926228392185669124931588),(918,12876304794493026664514),(919,14942340130748496445506),(920,14610298737421724516418),(921,140204511797470),(922,1153060609002791128),(923,3187055),(924,80273342496875),(926,360328107062009873),(927,463918595878494230),(928,756685010740740136),(929,1026900988382969956),(930,80273342496840),(931,729663412976517192),(932,277331515939669825596911108140),(935,1134987379439861884),(938,1143994578694602878),(941,1080944183911415920),(942,963850593599782998),(943,1035908187637710950),(944,83572682702980),(946,657604719426961424),(949,71335072983970160288530573),(950,633902378470248625024578281678),(957,77380661434357062438674484),(960,1134986279256858705),(963,140204712566936),(967,51682885287958),(968,1008886589873487968),(975,1080924390957080656),(980,23386858736341294033610822425920878059817255846015),(984,1153060607324987597),(985,810728206269186100),(991,1010191112170186332089059213378),(996,68726255132717),(998,138553499295951),(1000,68726255394893),(1001,486444288650321940),(1003,69218973049173059629457468),(1004,55528894308372),(1006,83572547723273),(1008,56631627259945),(1010,262470492037476336092465086468),(1012,980486596373007170792585642030),(1014,314468809722737115787770011668),(1015,140754603065569),(1017,1153025970829262897),(1018,454892702778163205),(1021,9408979015306290380952),(1023,56628204609558),(1027,486444289657053225),(1034,37480611392548597236351004),(1040,454900949786730537),(1047,1819512526996881452),(1052,69823657410009289765077124),(1053,2150098844208105591415721020260358),(1055,1117012568181407864),(1057,486444289120182313),(1059,1148541615004549255),(1060,609136020754362200886062203014),(1061,1153061709319733421),(1062,9408911461862038323398),(1063,9408852910117402280088),(1064,77380587633869427754893516),(1065,77380587588826834210062484),(1067,756688860038086696),(1069,1116972980930379896),(1070,71939646596776409890603142),(1071,1035926876180766772),(1073,11601918232341832908325397179029296979515766186005),(1079,123314603001751481291939888),(1088,83571340443700),(1096,8154032899861215109193),(1103,633901772789619494721535385668),(1109,22542538678277),(1115,26391030702085),(1117,8855473082259450224692),(1119,7181320242),(1121,62129655373895),(1128,463922444504809545),(1129,463924093772251215),(1130,69827377741886),(1131,114905475432540),(1132,140200551743650),(1133,69825297276990),(1134,9408852908468805959840),(1135,9408812373322977894598),(1136,56629546762262),(1137,463922444504735766),(1138,2576128482901506729126833940480006),(1139,172881056695185275556332245608118544809988),(1140,572025879736934462),(1141,1153061708313116883),(1142,5192923331761425261497770068082898),(1143,1013432525396541492),(1144,51682885394454),(1145,1139537711398584407),(1146,4161183766),(1147,1153061709319864540),(1148,9408852906269715611798),(1149,17114521753),(1150,999903580948381729),(1151,84122774044758),(1152,76471790025011701868167220),(1153,1153060609405583580),(1154,60480052568134),(1155,77380587498711402630520873),(1156,140204712886460),(1157,1013430876531761305),(1158,136350247354464),(1159,141295700902008),(1160,67626274054214),(1161,10268639272),(1162,977373488384573480),(1163,1148557008301686972),(1164,140204712886453),(1165,990891434025402492),(1166,9408852909568586088608),(1167,140202833838296),(1168,7969804170247281492020),(1169,983080),(1170,1108009217821393049),(1171,1139543211976687769),(1172,120960776331412),(1173,1482792),(1174,1153061709319864508),(1175,84122639171612),(1176,3173137230899041058820),(1177,9445872508951536042172),(1178,1153060608666992819),(1179,98966314582056),(1180,10268082216),(1181,1143998427991883828),(1182,262470492037476332793191841836),(1183,2271904730338006202848682145497134),(1184,76473450461726243993059496),(1185,896315842521899142),(1186,140202833264782),(1187,454903698095767557),(1188,633901772789628505770020831377),(1189,9445872508950931939516),(1190,1026904286313717869),(1191,810736453881167924),(1192,963858841211764822),(1193,1153060607592603709),(1194,1013428677844189334),(1195,69825498669118),(1196,9445746394413442768977),(1197,140204712927420),(1198,9445881507353825247385),(1199,572019281996005438),(1200,9445746396066468855963),(1201,2039848),(1202,77379554463061318557016224),(1203,47832111587335),(1204,121502545199184),(1205,563017030140600349),(1206,563012082607030332),(1207,4026966036),(1208,108307264643142),(1209,121504424476732),(1210,170161456337575601869779096912309474443270),(1211,140202833797270),(1212,69827377725500),(1213,454896551270432809),(1214,42207532655818064223487422742362464392),(1215,628941247698974383220416757902),(1216,562979093835186205),(1217,118761350266973),(1218,508960090515644448),(1219,68725651243059),(1220,572010484829143110),(1221,1139547611433074904),(1222,4161183782),(1223,9445881522749001547998),(1224,1153060606586691772),(1225,114903864623112),(1226,76171182117838041390874820),(1227,684615869347266592),(1228,454892702644117542),(1229,115461875466333),(1230,725163111279763536),(1231,563012082606932016),(1232,4026966052),(1233,11990861078954968186946),(1234,563012082606768164),(1235,5132058759699407531524040141357188),(1236,1153025970023956541),(1237,9445818464106941382829),(1238,140754200363223),(1239,633901471333153050184327495884),(1240,140202699489352),(1241,508960089106333704),(1242,3557081110),(1243,508960090515308561),(1244,314468809833471633322033012780),(1245,563017029805252677),(1246,2576145826152384890311040775299092),(1247,71335183677961894102401192),(1248,508960089106333764),(1249,60480052248614),(1250,4612194984565687418948),(1251,8560320698774472466596),(1252,139104395993241),(1253,139103322169540),(1254,118761349423125),(1255,47833453740054),(1256,1044961022799282309),(1257,47833453846550),(1258,463926292795433001),(1259,563000534983155732),(1260,1067471873037148356),(1261,10133848102),(1262,562979093835128852),(1263,572010485164728400),(1264,572025878662783005),(1265,1031445275443626117),(1266,999903581619470359),(1267,9371909852130196578344),(1268,810716658913746996),(1269,508946892819054609),(1270,4094124070),(1271,563017031214735452),(1272,563017031214342189),(1273,9445746397715736690841),(1274,67103426624814251081146510),(1275,76776124638485470688051287),(1276,120960373129285),(1277,118761685811348),(1278,4612194980714644938793),(1279,9445818464106941358256),(1280,60480052420678),(1281,495452589698629654),(1282,572024230469492830),(1283,1121523316177813670),(1284,14647106643978392584196),(1285,74357239914028594649227462),(1286,123709488136340),(1287,9335083949869669654692),(1288,1031445275444134093),(1289,140204511772897),(1290,69825297096763),(1291,60480052568102),(1292,1144046262788087982),(1293,314470321470415540720478142508),(1294,463922444504735782),(1295,60480052314153),(1296,572019281995808809),(1297,5192923331761425220963724154306713),(1298,9445746394416664543327),(1299,69827377872990),(1300,77380144799411771631329440),(1301,9445746394417134698656),(1302,77380144799408473029337248),(1303,563017031214735420),(1304,972892978166177925),(1305,508946894630821896),(1306,508946894631018513),(1307,8781505959783715618961),(1308,463922444504735785),(1309,1153060608667295932),(1310,2292162378722577750530310229311524),(1311,9445872513900143747260),(1312,972892981387763865),(1313,572025879736934494),(1314,108307264643080),(1315,563009333827960868),(1316,495452590436966473),(1317,8302021240249378193558),(1318,69827377856604),(1319,360328106927792145),(1320,9372026932528314458153),(1321,495452589698654246),(1322,8892267480221159063687),(1323,572019282331623472),(1324,9408965512751395758175),(1325,508966136420106257),(1326,56631627399206),(1327,463926292795432998),(1328,76472675504764283819761758),(1329,1080947483116707881),(1330,1148550411634221218),(1331,1139534415280095380),(1332,139100905914530),(1333,9076870068535266418886),(1334,69827377872958),(1335,9408947495606255190178),(1336,1130533264211607716),(1337,633901773564567414845756317716),(1338,77380661402821424854696098),(1339,508960089106317320),(1340,508960090381459488),(1341,2150190453584585897409895756611588),(1342,9445881522749001294014),(1343,102266460979345),(1344,572019281996062761),(1345,123314603042287727034376258),(1346,572007736318550042),(1347,9261373529272213880982),(1348,60480052568105),(1349,77380661434357071364153397),(1350,9445872500152691007636),(1351,968371786755506323),(1352,5838979091),(1353,572010485097168925),(1354,495452590638293065),(1355,9445872501801958228035),(1356,5192923328738667778912251490336913),(1357,5570543638),(1358,124809201172684),(1359,7674777876553801015436),(1360,17114833111),(1361,1148550411634647238),(1362,13221855373),(1363,56631426072617),(1364,140754603065566),(1365,140754603065439),(1366,9445881522749269713084),(1367,77380661434360918045065336),(1368,1117015317564457080),(1369,8892344074404938514592),(1370,572019281996062790),(1371,626464157735029014700822872144),(1372,8523227183),(1373,66498668197759851270840341),(1374,1144034165945630846),(1375,1148557009710989502),(1376,1153061704957296800),(1377,7584178256),(1378,572019282331623504),(1379,42540427911503953844973941933762429081),(1380,572025879736918076),(1381,262474119626695511910847709250),(1382,1153024870512328767),(1383,8389484636),(1384,68726054076475),(1385,972895730905170070),(1386,68725651243067),(1387,68725651234845),(1388,9408965508355497582782),(1389,74961370777932934717407352),(1390,69827176046639),(1391,140204713017532),(1392,307042983687519092713074475052),(1393,77380624248099210146070544),(1394,1148550408748531872),(1395,8523309094),(1396,2804229396311583113222),(1397,7181475876),(1398,906210496653181138926179958830),(1399,3288719382),(1400,27491079413798),(1401,7674732831760427630725),(1402,68725651152941),(1403,66496380738436621734060102),(1404,309519165997544756919495245870),(1405,56631425687559),(1406,56631627227183),(1407,59380540940324),(1408,463924644064911433),(1409,454917440850272261),(1410,1459210814321369092),(1411,77380661380308928101482672),(1412,59380540940356),(1413,633901772789718529926966452265),(1414,55531578957860),(1415,1026940575633997924),(1416,77380587593330983257620649),(1417,9445872497403442266260),(1418,8523702366),(1419,69825297104955),(1420,141295700902000),(1421,9445881516150925017278),(1422,120960709066900),(1423,1153060609606778989),(1424,572024229194244175),(1425,18777495625972224684323762183325532164),(1426,5838782483),(1427,94295812969522609358311713080224275525216212688715782),(1428,436892599463755784),(1429,108312969494662),(1430,14610330271413866733609),(1431,13503584176538181550119),(1432,972895730300797023),(1433,68723436593188),(1434,141304223629384),(1435,972895727079120967),(1436,972895723387936791),(1437,2150150837085292667578302660231172),(1438,1144011620587798544),(1439,69826370846779),(1440,5719867316400044381368080398434316),(1441,9298167939327409668244),(1442,4685981954812271632401),(1443,1085494518219399313),(1444,2271899778577775274351287710793772),(1445,277332120402588641210264829996),(1446,68725651497020),(1447,69825901010991),(1448,981902380337037398),(1449,9408947493957323702462),(1450,1108007568553853078),(1451,138003475005636),(1452,56631627382820),(1453,1139547059999326328),(1454,563017029805285453),(1455,1153025970829394065),(1456,1153054008510218385),(1457,74357461319990176701268134),(1458,999917878961037335),(1459,436899746758762513),(1460,77380587593330981109899426),(1461,1148538862936719484),(1462,7969939277133034078216),(1463,68916889267324277317075096),(1464,8412697201091672653972),(1465,122408425186410819356295234),(1466,119688342092277903713206338),(1467,436900846203641888),(1468,136903963369620),(1469,906210194089666827543604756526),(1470,121504558719084),(1471,549493036112404503),(1472,74357461274957479163379847),(1473,99515802632220),(1474,1080983771162443888),(1475,68726725247067),(1476,9076770979996205965510),(1477,609138741206458775317888958598),(1478,77380587593326033307451552),(1479,4685981960860659916841),(1480,4612235519709502054470),(1481,1153061709319905485),(1482,7674638264415596716172),(1483,110621361574187586971574311),(1484,5152341178370925285346085134778534),(1485,563005485335814217),(1486,130307430326404),(1487,56628204453895),(1488,56631426162767),(1489,119860593524888),(1490,14462814868921438027822),(1491,1148538315999994054),(1492,9150566960191495512184),(1493,67623992074276),(1494,131407076188294),(1495,557138307421240675575851663511),(1496,9335178533710866424028),(1497,1130525566757953671),(1498,55529364168745),(1499,9445872513900143747292),(1500,130298906689604),(1501,1148557009711120574),(1502,508966138030718993),(1503,74357424381469331744276614),(1504,9335178527112722612397),(1505,172882219891445379294602827415091591757868),(1506,8892375604550803300525),(1507,572025879736918108),(1508,1085497268072390820),(1509,9372085527155850346583),(1510,815243901531111464),(1511,348491185451035443276984774336566254108759),(1512,97314363261036),(1513,1121527164602982497),(1514,120960776331460),(1515,508967236200374320),(1516,563003284634443793),(1517,734156016010969188),(1518,9076798003793396162695),(1519,1787976332609732614),(1520,9224480049372071608498),(1521,563009333559263261),(1522,972892981387534483),(1523,9335065933273747882137),(1524,9445881516150320775343),(1525,348491351847953544008439824722355846570037),(1526,9445881505701805891734),(1527,1148555359436914863),(1528,8265132206217455468596),(1529,14563606614),(1530,62128917127235),(1531,131957436235919),(1532,47834259144711),(1533,68723033743380),(1534,8302034753246813487257),(1535,68726725247027),(1536,9999712309),(1537,69825498636355),(1538,941292458858586129),(1539,8302034753247350358097),(1540,131947905556497),(1541,75321446023236),(1542,77380661434357067204018216),(1543,9445881514501254799550),(1544,1121511769090990233),(1545,981897982156251268),(1546,563012082607030308),(1547,77380587593328776247156777),(1548,8523368657784919343254),(1549,55529833930793),(1550,572019281996005414),(1551,1153061708313141438),(1552,1153061708312993982),(1553,1153061708514320574),(1554,77380144848956864486310063),(1555,139103322169477),(1556,2515298598550835422096582739853378),(1557,9076770979996205965462),(1558,118761350340756),(1559,9445746394416664928416),(1560,131398552535110),(1561,135255031472281),(1562,125908712800453),(1563,1139547610426384532),(1564,1013428677173084308),(1565,1108007568621101254),(1566,9076798002144061571207),(1567,1080994217999245484),(1568,8191327264457945718919),(1569,999917878962151559),(1570,1139548159779504309),(1571,136904097587335),(1572,4612240016713468903485),(1573,5152341178370962201361577613508743),(1574,141304223744096),(1575,9076838537839242788999),(1576,9335137996365948010660),(1577,6308945987),(1578,1139543212782297220),(1579,490936345016475718),(1580,114903864623172),(1581,69218973049151613246545970),(1582,81917643235378),(1583,1153061706366836926),(1584,999917878961578119),(1585,1153061705090981983),(1586,1044962122512236653),(1587,9261373532570748764310),(1588,631423777755100336306609701014),(1589,572025879535558743),(1590,5645374791625588056116),(1591,74357719601440902302277839),(1592,9076798001593970114713),(1593,9445579739237803376800),(1594,131399223705680),(1595,131957302001805),(1596,2150187981331801415933833607741446),(1597,138003474841748),(1598,69826371084375),(1599,2576128491667288936085707345477676),(1600,1013429776952729733),(1601,1139543212379906212),(1602,53332622811168),(1603,16711884886),(1604,147019596829555599771721415410340885545004),(1605,76472970819351584364396676),(1606,238715522013962260),(1607,2028404386586195586886435954900998),(1608,508967237542551600),(1609,1008926177124515936),(1610,153825243944818340661019213899207897399302),(1611,436896997912944708),(1612,454892702778335252),(1613,60480052051990),(1614,9445746396616157954201),(1615,17047691390),(1616,262472305979671133941301526556),(1617,549710667369995814319500083332),(1618,1153051809486839968),(1619,572024230469533775),(1620,572004986935435337),(1621,454892702778236933),(1622,8560329705974398263431),(1623,119687567288493311217205314),(1624,47834259308563),(1625,1148557008704086178),(1626,5192928284428313629659802330914869),(1627,9445881521099398504638),(1628,572025878663061566),(1629,1182075622925584638698644215465821036920217618),(1630,144296506903556983148246651605430898327556),(1631,1148550411634647206),(1632,391853304319385607),(1633,56629010014249),(1634,9482765963555997745204),(1635,51683154124870),(1636,262470492369526738817313333252),(1637,56628070391816),(1638,463910897015136273),(1639,279807395833728110513388732462),(1640,1121522765952377038),(1641,1044961022799544357),(1642,1085497268072390852),(1643,56628405936150),(1644,55531914371117),(1645,463926290513526825),(1646,77380144799411771899748512),(1647,123615875099849319499743238),(1648,68723436593172),(1649,463918595744276548),(1650,9445881521099197178046),(1651,262473513614020486333089488900),(1652,1153061707440586905),(1653,20771439051508284711458845205685714988),(1654,549493036447842323),(1655,77380587075352696424423476),(1656,999917878962077849),(1657,1652879341253935148),(1658,90713736257586),(1659,279808000370424893023302664236),(1660,486445391383273513),(1661,69827377856572),(1662,626467786025566774630070681732),(1663,4685981958111746515017),(1664,495452589698654249),(1665,4685981954812607651913),(1666,76170591758970140002713796),(1667,9408956502255955804280),(1668,126457663250575),(1669,1013431976379072662),(1670,810742502202318997),(1671,563003286044237904),(1672,906210194089666827543739220009),(1673,1319008),(1674,572024229798355023),(1675,572013783632502857),(1676,2150190454793806905467598824349700),(1677,4058770141607484596265),(1678,136350717378613),(1679,2150098843603384418182525842767876),(1680,981897982156111924),(1681,68726725271643),(1682,68726724976693),(1683,9445881522749135708280),(1684,2150158270771006118243477641109550),(1685,119989097659022580941733892),(1686,563017031214809165),(1687,4685972948712528855103),(1688,2150173131189928839054456693186604),(1689,1035947774888738918),(1690,12684795957),(1691,188188649182051792399852929030),(1692,309522188201282710365987504156),(1693,8892375604550803234985),(1694,980482667179396270340092207132),(1695,360328107061862407),(1696,981897982156013608),(1697,1153061708514443439),(1698,32040297805993102333558828),(1699,47834259333127),(1700,633902377990552182424973082774),(1701,1153061707239112815),(1702,563012082606833700),(1703,119860593524764),(1704,508963388110798895),(1705,10847144917140509089798),(1706,123615358577490711311097862),(1707,6641507992001781465140),(1708,999887088273965119),(1709,1747451636101980164),(1710,572024230469156911),(1711,490925348289396781),(1712,76473450434700800018735264),(1713,572019282331172911),(1714,77380144641767090962055328),(1715,4169419074803425943564),(1716,8486312982319238668340),(1717,32947139568993738032529436),(1718,274855635860932423614562992156),(1719,77380587593326033307549858),(1720,1116976830361927800),(1721,74357830281905344559308966),(1722,1117016417612955768),(1723,9335137992517053178016),(1724,77380144848943670346776751),(1725,1148554259388268664),(1726,490934695480574020),(1727,9335178533710396661980),(1728,1139536611148849264),(1729,623994323909329235073576566948),(1730,2150175607069896720337864199553028),(1731,572024230469533743),(1732,508967238280519717),(1733,810732055700734004),(1734,2292164849161604518157858751168516),(1735,9335065932723052249140),(1736,9445872500154771898528),(1737,97314363244624),(1738,6641336826625954054176),(1739,1112516666678870180),(1740,38085074311364760412979222),(1741,77380144799410672119685280),(1742,7674777876553801015432),(1743,9335169517714511872120),(1744,9150661540731674001528),(1745,9408979023550210687004),(1746,9445881522747994783951),(1747,37480611392548597034950684),(1748,628948804444721803116825395297),(1749,117661570228367),(1750,436889300593090577),(1751,1148557008569884834),(1752,633902378470293669817414828194),(1753,105010273099817),(1754,4169401049959085973521),(1755,8228243265655498244148),(1756,77380587498685011130130452),(1757,631419546256495266526410383522),(1758,1384611),(1759,10939998260),(1760,628947897750361596845895303334),(1761,77380661434360919588855928),(1762,119860593524808),(1763,77380587593332631719747760),(1764,8892407130847169839230),(1765,633901773527669425849033752729),(1766,5192923327529889708908190853595304),(1767,21103644531929747772438322035992707078),(1768,77380587633869427754893521),(1769,4169401049959085973511),(1770,270245118056177705),(1771,328789163828887559),(1772,9224358429639392583858),(1773,311994441502579288907440308268),(1774,1080917242319282204),(1775,9408843900169234055220),(1776,1153060608063275196),(1777,21103725760611526509206193100902744108),(1778,1139547611433074913),(1779,74961665948361610570694804),(1780,1153060608667255003),(1781,1139532215585407016),(1782,83572548182049),(1783,1148557008704340130),(1784,9445818437715709255840),(1785,72543961702884874863845396),(1786,1139532215585505332),(1787,1157564208629399648),(1788,8191286718314249896081),(1789,8301967182756507205777),(1790,62568921720526574835605640),(1791,1139536614974398628),(1792,139103053660188),(1793,1044962122512277637),(1794,14905446626656480772125),(1795,21103786607844569405611934390459482116),(1796,38085074311364760614322205),(1797,51683154124822),(1798,69825095983126),(1799,1126035161941237938),(1800,1126035160598937763),(1801,8412363878087015538769),(1802,626469297182814283415147675800),(1803,8744783632614144229508),(1804,9445872508951536099516),(1805,633901773564562913996251308212),(1806,9445872508951535272032),(1807,887268506998317097),(1809,2576128489248662466044210817826845),(1810,554635524536789832090729611293)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2742652,get4 s2742652 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2742652 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x219c3b983390e79 0x171c2fa83d507e6 0x2f3c24b849f1926 0x250417f8a69111a) (w 0x2f3e40687e30b1e 0x2f241858db31119 0xa947128171029a 0x20343f18bcf16d2)) (q (w 0x2f3e413858f0f72 0x29ce21380cf14e5 0x34362928d0d084d 0xb4c53482531af1) (w 0x388625c86809af3 0x35da712c2990f2d 0xa645d18e279a26 0x28ec2ca83bd0c8e))) (q (q (w 0x227a714c49b05b2 0xef430982d913f2 0x1fe44868b8c913f 0x127622c849c9c57) (w 0x308a6b7ca691add 0x127c6494c2385e2 0x38be5888e2d892e 0x309612c8c2514d1)) (q (w 0x1512718c2ef181d 0x187431585550352 0x442808271069e 0xc7c19785130026) (w 0xaf413d80cf084e 0x103c5d8866b0aee 0x79c24d83730c8e 0x272424d8b6e8c57)))) (q (q (q (w 0x16541fa85f496df 0x18ae12c862b16de 0x2dbe3cd8a950f25 0x98431585a70b82) (w 0x126c6b789c90856 0x27243c6462b8ce2 0x38cc31587989c67 0xbd4343462b9392)) (q (w 0x1e9c3c485c30986 0x126c0218c8a85eb 0x16ac4fc8c948b87 0x25bc50f8b25019e) (w 0xce4130819f12ce 0x37bc446888f1082 0x219c48482bd0fc6 0x1664649840f08c2))) (q (q (w 0x19447168bf111ee 0x35224fcc80d1132 0xa4c0728d1309aa 0x2fc60cf87e304c2) (w 0x209a645c5a71841 0x22345f88e339c4a 0x27e44068a7d0c4a 0x14143f18daf1126)) (q (w 0x318c50149f99132 0x318e14e879697e3 0x38d622c815b11b9 0x1e2c71bccf90f31) (w 0x38e407d879a9c73 0x194444086cb0aee 0x19146e88e350ce2 0x210c45040fb8936))))) (q (q (q (q (w 0xc6c1b34e39902e 0x30d41c080170042 0x11645f384b9108e 0x211e36585990936) (w 0x2f9e24d8919054a 0xe0400e83170841 0x184c06e80d90f62 0x288c42984ff1b96)) (q (w 0x214e24d845902b6 0x2361be807d0119 0x288e22c815b03a1 0x288c5b585cf1c61) (w 0x45a6e5c49b0ca2 0x3160a0813f018a 0x17340d6834b0a95 0x38d44238dd08697))) (q (q (w 0x2eea2e6c6450936 0x2ba43068a950b4e 0x1b1c06780d1084e 0x211e281851312de) (w 0x1e146f788d90f36 0x19443cc87891102 0xaf42bb884b0ce2 0x21441d08383122e)) (q (w 0x245e36586450936 0x2fdc50180e51289 0x1e6c19c86870b4e 0x2dac3fd879305de) (w 0x245c70a84b90ca2 0x126c36589190b9a 0x19146e88ce88b9b 0x183421346cb8936)))) (q (q (q (w 0x2dae05f80e28ff7 0x214e24d8a2310a5 0x8a618582290a85 0x24cc2a486110505) (w 0xa0e2ab858f176e 0x19ac21182bd18b9 0x33a630985c28a93 0x386c51d866b0b2a)) (q (w 0xc0427f4e1b8936 0x38d63358dd11c63 0x10843d88e311321 0x386c71a86130b86) (w 0x184c1b34e1b8936 0x28ec3358b9d1c63 0x38d624d828501c2 0x126c6e887b119d1))) (q (q (w 0x37463048de499d3 0x28ec335851b1c61 0xacc1b3451b8936 0xace24d8c351c2a) (w 0x37426f2c3810635 0x115c24d866b0a36 0x30be1f78c2e8a37 0x1c0216ec2dd05a9)) (q (w 0x38c63608dd185c6 0x32d271dc7cb1819 0x38f6215870d0fd6 0x234410e8b010fd1) (w 0x2ba435d8a9514be 0x181405a82630062 0x2b7c15e897b04fe 0x18bc28a838d0aee)))))) (q (q (q (q (q (w 0x306c28181790682 0x1f9c65a40b58ce2 0x1c3471d8e3d016a 0x139c719462f8856) (w 0x236a317c5d70c5e 0x287447188d1051a 0x202440e89e70e1b 0x1f8440687e98856)) (q (w 0x1f6443187bc95d3 0x21ac40888a91166 0xdb2431c5d7000e 0x2a1427083dd07ae) (w 0x1aec35981190246 0x25bc13c802f0d86 0x98402a863d000e 0x51c12d87668d67))) (q (q (w 0x11fc6f584e5158e 0x1eb435982bd171a 0x279c0a688130f96 0x1642158809103a) (w 0xf746574b0184e6 0x48427586bb09ca 0x1f1c23f80d101a6 0xaf443b814d171a)) (q (w 0x71440a88b69837 0x388c50a863d102b 0x259c00384ab0e16 0x200460d4cb584c2) (w 0x25ec4b38aeb196a 0x16458081790fb2 0x984139865110c6 0x2f2c4464863800e)))) (q (q (q (w 0x9cc57488631603 0xb1465d48638c5e 0x1eec3598e23142a 0x2274130870b0c7a) (w 0x203c45384ab108a 0x18bc431888b10d2 0x218e2eb8cee908b 0x2ba640182990f15)) (q (w 0x306e41182990f25 0x165401b4cbb93aa 0xf543b485f5011e 0x7743d784e909c6) (w 0x254083897c89c7 0xc143c7828b01ca 0x23c04ac237032e 0xbb427181470ed2))) (q (q (w 0x35bc0f3824d0b82 0x12ac58a863d0856 0x1640a687cf0f5e 0x2b1c16d8036846f) (w 0xfa43b4825b0122 0x127c2708d2107aa 0x53411b847f092e 0x12ac3e7882b00b2)) (q (w 0xc9403a8034846f 0x1cc435d803582f6 0x48c24183330676 0x138457b8489024e) (w 0x184c0708e1689c7 0xb641de889f0cde 0x17d42cb80368f1f 0x1d8c2df825b0122))))) (q (q (q (q (w 0xfa40a2879b1746 0x127c27084e507aa 0x1cd4255878f08fe 0x10ac11b829908be) (w 0x2ba465d80070c5a 0x306c422862f10c6 0x21147194237908a 0x12242754237846e)) (q (w 0x1e623c7c3dd0c5f 0x8dc44fc8290532 0x303440e4237908a 0x1a0454548458f96) (w 0x2d44464c0d8c8a 0x35e419c8c589837 0xc7c61a88091977 0xb644a08d0d1022))) (q (q (w 0x1844309864705b6 0x1f2c2c78bb71266 0x2b1c3f4881099df 0x1d9c12d83f31af2) (w 0x37ac27281470f16 0x19c42558cef08fe 0x163c3e587ad108a 0x32ec43b47e9846e)) (q (w 0x3434459831f186a 0x191c16d82d91282 0x24cc40086110c26 0xc4e2c78313176e) (w 0x2faa422c4a31819 0x35e45b485f90a9a 0x163c4228801157a 0x2116189849f092e)))) (q (q (q (w 0xf5442284e7106d 0x11fc2eb84e509d6 0x250454548458626 0x22ca545c58f125a) (w 0x35e46e4830b1b66 0x1e0c59e83f30bea 0x20043e38abd028e 0x125c2c785d71516)) (q (w 0x21140a28313093e 0xc4c3bd88368627 0xc4c13988628627 0x18f41718dce8627) (w 0x17d23bdc26112ce 0x514062484585fe 0xf541e383c309d2 0x163c5398c35108a))) (q (q (w 0x24cc32386490c26 0x19f417086790b4e 0xc4c2558bb70c6a 0x208c42f8c58908b) (w 0x3434129831f0bea 0xb6416d89410f9e 0x184c30889330b1e 0x169c4228bb70c92)) (q (w 0x12ac5db86350cf2 0x2c5c47248458626 0x18f43bd827912ce 0xaf43bdcb1504c2) (w 0x250660184ab10c7 0x6c3d581470ec9 0x96c5b4801f002a 0x18d433c85a70bea))))))) (q (q (q (q (q (q (w 0x12ac2c78941147e 0x2a4105803694e7 0x1f3c6bc8d209517 0x107c3e74b1785b2) (w 0x169c2fa8b6902d2 0x184430a86350cf2 0x125c2c78b17147e 0x13841ea8a73093e)) (q (w 0x12ac422847f09ca 0xc4e11b87e90626 0x18b47128bcf1c39 0x204211bc313046e) (w 0x23646f787ad108e 0x203c3e5881d1006 0xe841c18577057a 0x1fea189c20d0b42))) (q (q (w 0x23644b78bbb019e 0x17841f388688fd3 0x1f9c45387e90b4e 0x15dc15e8e391086) (w 0xe8610685a10742 0x37bc41589d51045 0xe8441488370f9e 0x29fc5ca43138626)) (q (w 0x1eb40a387670743 0x5143e582d314d2 0x51c1d087688fd3 0x1f3c1698a690f5e) (w 0x23c0a880a88743 0x29a43b387fb94fe 0x1f2c40b89b705a6 0x261443448458956)))) (q (q (q (w 0x12ac15e8e391086 0x29a43fd8768908f 0x20c43e789b705a6 0xe6c2bb8845108e) (w 0x12ac10685a10752 0x25041d047fb8626 0xc4c3fd81450fd2 0x8342d0839b0752)) (q (w 0x20745858836841b 0x6b41a74313914e 0x6b62b185430a82 0x205c5028a691022) (w 0x22821d0c42b0f96 0xaf44238b0b0bb2 0x20c21d4c4ab09d2 0x6b453447e99b2a))) (q (q (w 0xe8443187cf1176 0x12ac60186790b4e 0x184430986350626 0x83447b86670c12) (w 0xb6415e862d0856 0x55c01b41ad846e 0xf54106ca7f0126 0xdbc4db84e90ece)) (q (w 0x158c2a043a18f96 0x29fc04980370782 0x5140a387670ff7 0x20443d680590742) (w 0x205c50282db14d2 0xe86255836f0f96 0x29a402c820d0ed1 0x22ec1ea83ed05b6))))) (q (q (q (q (w 0xea427488310f9e 0x12ac33c85a70742 0x191415e86130626 0x182430886350c92) (w 0x836316836f10a2 0x1ebc0a387fb0ed1 0x1f3c45d82db14d2 0xe84106814510c6)) (q (w 0x12ac60186790b4e 0x182415e862d0626 0x192431a86130c22 0xb641b788510c8a) (w 0x30820d6c237035a 0xda106c2ef0b9e 0x1d9c049ca7f0126 0x13840a2814707aa))) (q (q (w 0x29a410689e709ca 0x37ac3d682d305b6 0x127c23f842b0f96 0x2d46598d3285df) (w 0x2c3c1c08d21157a 0x23642e78686816b 0x1f3a189c2db14d2 0xaf418987e7176a)) (q (w 0x98c1088a3c8743 0x5e44bd8a690c06 0x200443088371192 0xaf405a83a1114e) (w 0x128c25584a9094a 0xe8626a83a08753 0xe844538bb5106d 0x1b1205ac2bd016a)))) (q (q (q (w 0x34844bd88430bfe 0x29a21d0cb0f170a 0x24e16d82d30126 0x20c41f687690f9e) (w 0x300c1d0877b07aa 0x13942708145016a 0xbbc16c82bd0752 0x6b423f8497093e)) (q (w 0x51456040b5846e 0x1d9c0a88a9e835b 0x6b427583d507da 0x37ac2d08203041e) (w 0x24b448483a508fe 0x55c4a443a1902e 0x26dc0a387ac8753 0x205c3e583a90ece))) (q (q (w 0x18d433e82e10f16 0xe844f3881d0cd6 0xbe405545cf8856 0x11fc68188088d8b) (w 0x205c1d0881d0b9e 0x173e55d8db88743 0x20dc3fdc2991101 0x15dc30985cf108b)) (q (w 0x2424337866b114e 0xbc465248478ca2 0x21460a2892d0b42 0x2324431c3e710ed) (w 0x214627284e110a2 0x1b0c58280d11bb9 0x32bc1b6856f0e3a 0x145438283850c02)))))) (q (q (q (q (q (w 0x5e43e9880715d6 0xc2a382c4a50952 0xa94539c2f1029a 0x24b42d08203153f) (w 0x1a43624abb8c5a 0x2440a881c11532 0xfb438287830bbe 0x232455e883702f2)) (q (w 0xf5455d88a71002 0x80c53946c5952e 0x9842c187d8952f 0x2aec45387c7106e) (w 0x11fc42886c509d6 0xe84423849f092e 0x9cc32887fa8b07 0x1c1427545838b06))) (q (q (w 0x210c3e9812109ca 0x1dd41d480588d8b 0x228450289b71136 0x18d425586710fce) (w 0xea43b447058cd6 0x1f3c45d89b700b2 0x19c438285cf1062 0x19e4309866f0aee)) (q (w 0x18d4255867d05c2 0x281444d47058cd6 0x92445d85cf1be6 0x109c21080cf020a) (w 0x51465285a11322 0x19f433c82e10e0a 0x19bc2bb84ab0c5a 0x41633586350c26)))) (q (q (q (w 0x12ac3d089b70ec5 0x5443c489488493 0x135c09f42498492 0x7b42d0822706de) (w 0x5143c48ca50616 0x379c06d8249022e 0x41414c867d05c2 0x184c31a86490c8e)) (q (w 0x18b4215866f0cd6 0x160c25586710742 0x1682082c237016a 0x32d43ec44d7994a) (w 0x2c54601877b02f2 0x2a643b447058956 0x1dd641887cf07da 0x1f9c4508a991c25))) (q (q (w 0x51432887750e0a 0xe145e188308e0b 0x236c28a851302f2 0x22841f18bc28a27) (w 0x15dc2d081ef0a26 0x236c31a85fb0cd2 0x2c54601867d12ae 0xb8438241ef8956)) (q (w 0x12ac27284e103de 0x2a40488ba283df 0x19f431a8669041e 0x2a6417082f905d2) (w 0xf5414c87891bda 0x7bc27284e1028a 0x41423f8497093e 0x2d42c184ab0742))))) (q (q (q (q (w 0x261440440b5846e 0x3446c48c8e820b 0x25bc36385a704f2 0x414251868704c2) (w 0x204417788f70aee 0x36bc65987ad1006 0x1f2c40b881d05b2 0x7be15e850b100a)) (q (w 0x22b40cf8a1d10e1 0x128c0728bec8743 0x9840cf83a10526 0x32cc41887a1115a) (w 0x1fdc4648a6905b2 0x34c36143a1846e 0x18f4130896f12ce 0x144c4368a828a27))) (q (q (w 0x261415e8513800e 0x1456272848309d2 0x208a2c1c1511515 0x71228ac9850a2a) (w 0x25bc13c896702ee 0x1ebc15e863d04c2 0x2aa228ac2d90a2a 0x2d02382c5e10b4e)) (q (w 0x1b74541808703b2 0x1ad400786c30d9a 0x259c06980d102e6 0xf8c130896f04f2) (w 0x29fc2c1400f87da 0x1c1426d800e83b3 0x128c00384a5057a 0x287c2198c9a8b07)))) (q (q (q (w 0x36bc0cf86870b4e 0x128c2c187cf0ae2 0x15c647b857705b2 0x1b0c43b878f06d9) (w 0x25bc4b380d301a2 0x20dc43088c104c2 0x12a415e857105b2 0x2c940e24571894a)) (q (w 0x160e1308967033e 0x1b366d186250f79 0x67c4b788ab0b05 0x1b7616c87ae8b07) (w 0xaf42c1c5830d99 0x15c43e386dd0d9b 0x2d40f783a10a2a 0x3c2c14515846e))) (q (q (w 0x129427582bd000e 0xc4c690400f89ca 0x3c2b8c2d90f9e 0x762007c4e50946) (w 0x2af43c182d30122 0xf541f6800f1002 0x11fc24b849f09d6 0x8dc0f783a10a2a)) (q (w 0xff4545400f816a 0xbbc47b8599041a 0x51c3b38a7f011e 0x20741698a690f5a) (w 0x51405a82370f96 0x1c5c38041d9801e 0xdfc2fd86411986 0x144c1b5840508d6)))))))) (q (q (q (q (q (q (q (w 0x46409184e107ce 0x1b0c360817312de 0x1c31e86b90e4a 0x9844b3827902ee) (w 0x16ec6d986868233 0x17842f485a7042e 0x128c25484df0eae 0x1c06881190d82)) (q (w 0x9e40bb896712de 0x18f40e241ef84c2 0xaf40f78582841b 0xff20f7c8f70aee) (w 0x29fc047803718be 0x1f3c3b48daf14d2 0x166442582d305b2 0x7bc36e814711ee))) (q (q (w 0x11ec2a44037828a 0x4fc07680ff0196 0x98408c84a30282 0x1e9c3c1808f05d2) (w 0x29a43e38837028e 0x200416982db05b2 0xde0a282bd006e 0x30d4010831d0cc9)) (q (w 0x127c24b801d002e 0x13543ed831281db 0x4fa08cc0ed07ce 0x45c3b282f10122) (w 0xc4c00f80150036 0x3b408c84e10946 0x1b3413c814702e2 0x11fc0a282bd04c2)))) (q (q (q (w 0x3b605a82d3092e 0x3b416c8ddf0ae1 0x27d2076c49f092e 0x23c04982ed0786) (w 0x29a40a387a70f06 0x20043e38abd05a6 0xdc24b849f01da 0x3c0a280b5046e)) (q (w 0xc2a007c1d90742 0x1a1c0a885a717a2 0x13941f684a30ece 0x322c2f1403789d6) (w 0x37ac01b81ad0472 0x24b4484857708fe 0x1f2c40b881d1b5e 0x67c0728c9a806f))) (q (q (w 0xf44456814d0282 0x1a1c31287a10b4e 0x1fdc5c28daf14fa 0x178c11c8a9e8127) (w 0x3b617886870b4e 0x139425182730c5a 0x24e27284a30126 0x98445680e50ffd)) (q (w 0x29f431284d51a92 0x5143fb8b851b5e 0x13841f389b08233 0x15dc076847f0946) (w 0x1914335892d0b32 0x9cc049811901db 0x15dc11b80370c5a 0x2d449685990b36))))) (q (q (q (q (w 0x1914335849708fe 0x1e1a049c4e7001e 0x24c31680ed0532 0x1e0a049c0b5001e) (w 0x3b64648a51177a 0xba407681511291 0x200433785770b36 0x11fc43184ea81db)) (q (w 0x46601b88c901da 0x19a42bb88630bd1 0x2b8c11c8a7f0c92 0x1f1c0a387831002) (w 0x10941f38a44835b 0x1a4083810310ee 0x22cc0cb8b990156 0x184c1708cc3131a))) (q (q (w 0x19a418586090c22 0x6b40ee859b04a2 0x51c3d387830122 0x125c24f87c7157a) (w 0x3b60a288c901da 0x46407686511089 0x8dc00780370126 0x1acc404400f816a)) (q (w 0xb643d68803006f 0x24e15e84ab1026 0x24c25589410fd1 0x10ac04a40ed85b2) (w 0x2c7a04ac08f0ce2 0x169c33c85e10c6a 0x12ac270847f012a 0x2541f38822812b)))) (q (q (q (w 0x1e343b4824b05da 0x20c43e7814714d2 0xb4c04989410dba 0x3c076814505b2) (w 0x17f44684093846e 0x30243be4095940a 0x18d433e82e10752 0x1394274847f0cd6)) (q (w 0x24c25587a10fee 0x32d2076c237001e 0x300c3bd89bd04ee 0x1dba08cc4ab162a) (w 0xb8412487db0752 0x11fc33586350cfa 0x3b44c284e5136e 0x24c00784ab046e))) (q (q (w 0x1fb44728cb481db 0x98402a863d142a 0x19440d6c4ab0ef6 0x76640b88b510aa) (w 0x7640f7c2991061 0xba43f941d98f42 0x19bc2bb859b0bd2 0x9261f38d0308fe)) (q (w 0x2022177cb570cd5 0x9260a287cb0492 0x19f4189c2391599 0x19ac2bb86350bd2) (w 0xf9c681847f0cde 0x464124437f8956 0xa6441142498ca2 0x514124837f0743)))))) (q (q (q (q (q (w 0xea60cf8c1c8493 0x764124837f0f25 0x24c00780b5046e 0x326a007c0ed028a) (w 0x306c4134093833e 0x20343f182d91966 0x3b606f8426816b 0x27e400780b51115)) (q (w 0x2d611b800f1132 0x295c2bb85611b99 0x219a0ecc62d0a52 0x6cc124c5370672) (w 0x16a40ec837f9342 0x222c3388bcb111a 0xb6c16c8827176a 0x8dc44982bd016a))) (q (q (w 0x1b0a273c00f101a 0x6ec06880d30342 0xdb42c68173191a 0x295c63e85e70712) (w 0x16a41bf81a18b52 0x38b41d68bcb111a 0x1ee44138bb509ce 0x223c420865105b2)) (q (w 0x8dc0078893101a 0x2d605a8671057a 0x16841018a730f2d 0x24b41d2823713f2) (w 0x2d444c86450cd6 0x173c7194203801e 0x19bc33585770c26 0x3c44580b5101a)))) (q (q (q (w 0xc453d8b0086ff 0x9fc2be826304ca 0x2104421897b1042 0x5e44cc8273111e) (w 0x66c63e8a3c89cf 0xafc58085a90a06 0x19c4420899909ce 0x66e0bc8273075a)) (q (w 0x15ec2ed82631bc5 0x8fc11d884312f6 0x21040bc819b1c46 0x38b471983ad111e) (w 0x224c406888b06fe 0x66e0078203046e 0x90c1708b5f0ee5 0x16a40ec867b0472))) (q (q (w 0x166c31a8bcb111a 0x224c406866f0cd6 0x19c405a8237001e 0x3c5e541d98406) (w 0xc2a1bfc2030ce2 0x1dcc3cb81571b66 0x22340d082390486 0x76471683ad06fe)) (q (w 0x223c420865104e6 0x8dc0078893101a 0x2d62858203016a 0x38ca0d0c5a90125) (w 0x1ee4007819b016a 0x204c01b400f801e 0xb141678808806f 0x20744098261006e))))) (q (q (q (q (w 0x202205ac42b13ce 0x194405a419b87ce 0x3c35388170d26 0x2d63d68ae909b2) (w 0x2a520ecc3e30c5d 0x12ac35942038b4e 0xdfe0698b04859f 0x138a273c58b1042)) (q (w 0x2c8457044e392d2 0x32643e985ff0712 0x1cb42484513858a 0x1456353800e8923) (w 0xb3c273454989b2 0x1c740f7858b0256 0x75c39787310e96 0x194445a88a11632))) (q (q (w 0x9fa0ebc483000e 0xb3e0bc882106fe 0xaf409585750fa5 0x1cc438e83a1059e) (w 0x11fc0038877162a 0x26141ed88690d26 0x2d426c800f03ae 0x13a42728483190a)) (q (w 0x2a1428941d78a92 0x4a4090811b09c2 0x228458c81ef0ef6 0x2d426c800f0ca2) (w 0xb3e0eb80070a92 0xdfe094812304fd 0x5e44bd8d371041 0x139c09087d889cf)))) (q (q (q (w 0x177c4cc81c1009a 0x138436283e307ce 0x144e003817906fe 0x24ec271c63d09c5) (w 0x138a2b8c0071182 0x1b0a271cb15000e 0x1ecc024863d006a 0x138c06f80dd01b2)) (q (w 0x15c458a83bf06da 0x49c2418489000e 0x3c34984e10246 0xb3c28983a109b2) (w 0xd62a480b503ae 0x144c01a83e70741 0xb3c0eb8549016a 0x46414c8828806b))) (q (q (w 0xb3c01a8693114e 0x2d426c800f0ca2 0x34c4b386ba806b 0x1cc43ec826101a2) (w 0x12a4003817915d6 0xa6441b4127894a 0xb3e255869303af 0x12ac58c81d9024e)) (q (w 0x15ec36243a18ca2 0x12ac58c8007024e 0x3c1d084dd0ca2 0x152405a82cf09b2) (w 0x49e26c800f006a 0x12ac0938693114d 0xd626c800f006a 0x1a4c3e386510231))))))) (q (q (q (q (q (q (w 0x49c14c87ae824f 0xc9453b41278f82 0x49c00742cf80ea 0xd42a480b509b2) (w 0x12ac34987c6806b 0x139c1538310824f 0xd0460e895f0afa 0x26145498b8f156a)) (q (w 0x2bac289879b190a 0x1643d087a702f2 0x1944440431184e6 0x314c31e81ea8743) (w 0x7ac478805483d7 0x138e31e8c530d86 0x180446d82e31479 0x40bd83431312))) (q (q (w 0x314c1b68a8109c6 0x7ac70344e7962a 0xb3c244848306da 0x2c546298d03077e) (w 0x16c42d784e683d7 0x138423f8ab68a27 0x19fc17284e707b6 0x122427044e78a26)) (q (w 0x5ec0dd448987c6 0x1384029872b0bba 0x120c4c48437051a 0x139c202895718fa) (w 0x1e3416c863d03d6 0x1a4c18883a10912 0x1e9a0f5c7990f42 0x7ac188c4ab0d26)))) (q (q (q (w 0x3c05a80350f0a 0x230201ac54909b2 0x101c21c40b5962a 0x1a4c4f3810483d7) (w 0x3c35388170856 0x8842db410589b2 0x1c0d643a18cf2 0x7bc45a86511632)) (q (w 0x10dc0298342835b 0x46441141ef886a 0xa644c286510233 0x6b44c2869310ee) (w 0xd6c03a83288687 0x1632273c3e71366 0xce468885bb039e 0x1bfc38c875109ce))) (q (q (w 0xf9c61485690df6 0x144e3498876839f 0x12ac58c81cf0956 0x1c25286510a16) (w 0x23021a1c3430952 0xf9c3c945718d26 0x15d61a184e90f42 0x15d20e7c007039d)) (q (w 0x4142a483430622 0x41626c800f006a 0x12ac58c81d9024d 0x3c3288105190a) (w 0xdc49c410589b2 0x3c34989e7103a 0x414094842b09b2 0x1a9c40b881d1a06))))) (q (q (q (q (w 0x1eb426c800f0d26 0x49e35381ac806f 0x2bdc302827b1275 0x48c0e78333086a) (w 0x11fc24484830252 0x19443e383e709c2 0x8fc4dc41ad8a16 0x1d453b80330382)) (q (w 0xdb420388db0d86 0xa3411f8bc283b3 0x29dc0198cdf0382 0x10dc1b684e300ea) (w 0x139c19d83bf03b2 0x122424186fb0e32 0x1a4c05a800703b3 0xc461df83e709c2))) (q (q (w 0x1d435d86e50291 0xe2c6608a77146a 0x1c20284070922 0x1d411f81be8687) (w 0x522241c6b90df2 0xb8c24186e313d6 0x120e003863d051a 0x149429385070ac1)) (q (w 0x70418f857702e2 0x90c03b8a4f0bd2 0x6dc24183048913 0x17842f48a770b62) (w 0x1c24883910716 0xd0c21b84350676 0x2d41f384e1077e 0x120a182c6510d26)))) (q (q (q (w 0xc144ab8c7d0442 0xd0c21a84370676 0x13840d683bf0622 0x194405a812707ce) (w 0xdc08280350a16 0x49e26c800f0d26 0x1d440db85351a21 0x1bc1c686b90bd2)) (q (w 0x10b44d9835b00ea 0x12a42558601080e 0x2f406881d6835b 0x1d4437c86b9021a) (w 0x17a468885e5047e 0x1c53b838d0646 0x6d47048278821b 0x98414882930332))) (q (q (w 0x10e419d810d03ae 0x35c097410d8e7e 0x27b414782ab04f2 0x1aec3688b2d04ce) (w 0x17a400380e70d6a 0xe342f481b9036e 0xd6c03a806f071e 0x6b408684331366)) (q (w 0x12ac25484a5039e 0x1f1c00386510a16 0x137c26e8b190ae2 0x194434981270956) (w 0x41401a84d9001e 0x1ad438c4037806e 0x1a9c01b87a081af 0x762082c4d9001e)))))) (q (q (q (q (q (w 0x1e9c2558d03077e 0x1e2c3c28bf50f3a 0x142c0078693020a 0xd626c8037006a) (w 0x3a01bc6a7102d 0x41601a84d9166a 0x144c32882990231 0x3c01a8809020a)) (q (w 0x185c292410589b2 0x41401a8792821b 0x25ba082c29d006b 0x138408cc1290246) (w 0x251a093c98507ce 0x3743d941cf81a6 0x766276896e83af 0x2822155c3331645))) (q (q (w 0x13435d430581ce 0x38244b780d1197a 0xc1414982910432 0x12a4255878f195e) (w 0x73e0e78261094a 0xc462b48a951151 0xd0e2b385690f3d 0x297c37f821d1749)) (q (w 0x2aa2188c311152a 0xac194438f8d26 0xa4a241c35f06b6 0x120c2198339165e) (w 0x1bfc38e87511852 0x129425484ab195e 0x1c7465744e387ce 0xd6c1c584e78906)))) (q (q (q (w 0xc140f544ed89d6 0xc941908caf0d76 0x7ae19c86c706b6 0x1b2435c84071961) (w 0xd6c1af802b00f2 0x1e600383390d8e 0x152a289c0d112dd 0x17143d045498c22)) (q (w 0x15c633886511632 0x1c0e7878f09c5 0x175c1f3834304c2 0x169c1c741cf930a) (w 0x73c24883910bc2 0x128c25484a509d6 0xd0c0038651130a 0x117c2b885d707ce))) (q (q (w 0x41426c842b0c5a 0x51c03c879a839f 0x15c41f381cf0f0a 0x1364316842b08be) (w 0x9cc47980350362 0x22040828793020a 0x73e33881050ca2 0x1e320ecc26103b1)) (q (w 0x1c343c9438f9256 0x12ac13980590f36 0xe3c08281cf0f4e 0xd608280350362) (w 0x166014802b0a31 0x147a082c8f30f35 0x1e320e7c39b072e 0x27243c58799182e))))) (q (q (q (q (w 0x1a9c11b8e290d4e 0x18b41524237806a 0x1e6c4ea8798871f 0x12463c9878b0737) (w 0x138e35280351c51 0x5546868d771869 0x191c3088a3b05b6 0x126c2c78bb10c26)) (q (w 0xb6428a86a5046e 0x8dc2c786a51476 0x81468642378a2a 0x3c5108c4c840b) (w 0xd44338339101a 0x8dc01a888d1126 0x1e8467f87988a2b 0x3ee07d88530f4e))) (q (q (w 0x3ee07d88530f25 0x8dc07d88530209 0x100c1b340fb8a2a 0x128c1ad88d1063e) (w 0x116427f84f907aa 0xd9e19c849b02b6 0x15c63168dcb17cd 0xd9e31683670549)) (q (w 0x17846e285771bd1 0x116427f83d50f62 0x1e4c2d4815b1446 0x126c1b3887710e2) (w 0x364469943678ae2 0x288c22c84ff0f62 0x4142bac49b02b6 0x145411b80fb06ce)))) (q (q (q (w 0x124207dc5150d52 0x126c62286131216 0xb8409f43678a2a 0x26433d84a302aa) (w 0x2f3416a85a9012a 0x1f2c404881d1a82 0x57418540998936 0x19ec11c8a6305c2)) (q (w 0x26448d85a914ae 0x166c3d080db022e 0x19441b3851d0b32 0x191c32486351232) (w 0x242c16c8a3b0aee 0x3ec24d8c450c26 0x242c3cd82370a2a 0x145424d8c450c26))) (q (q (w 0x54c27d409981f6 0x1454354809881f7 0x28606e80a08133 0x1e9a11bc6a910a5) (w 0xd463143679276 0x1a1a28ac0990923 0x1e9c5c982f1109e 0x18aa17ac49b05ea)) (q (w 0xd431682f51c4e 0x169c14b849b0f12 0x1e643538793152a 0xbd628a80991392) (w 0x2dba11bc515046e 0x1aa448b87a70b52 0xbd411b87990f42 0xa5c3e742378a2a))))))))) (q (q (q (q (q (q (q (q (w 0x15ee54d873e85eb 0x2c422bec0e10ec1 0x156424d80c1184a 0x160e2eb8d810b1e) (w 0x22647178c2515bd 0x37dc2c785590b06 0x17322c5c5d71b02 0xa743d345b79b96)) (q (w 0x31342c584910b6e 0x26411b8491806a 0x280c14685368b17 0x160e35385828b6f) (w 0x1e4a2e2c29d0131 0x1e842d485b70672 0x14542c1858b0b8a 0x1e4a2e6c099046e))) (q (q (w 0x16a433d85fb1492 0x160c2e685c50f42 0x162c11b80990a2a 0x8de14c88268133) (w 0xd444686a90ae9 0x1b2a28ac0990f36 0x9cc08e45758d22 0xd400786a70a2a)) (q (w 0xd43cb8035046e 0x4fa007c00f0d26 0xb842a583d1079e 0xa4c1488117032e) (w 0x97c30c826d04d6 0xa74007411d8c1e 0x10ea007c0350f2e 0x15d44fb42378556)))) (q (q (q (w 0x145447980351392 0x184c622425f801e 0x3c12f849b1216 0x97c271800e84d7) (w 0x138e1a58ba28557 0x184c2d08991084d 0x2c4c622866f0412 0x97c24d86a905b2)) (q (w 0x8a22bac2ab001e 0x8a635e834b05da 0x1a2402f84c50275 0x32942cf87a91746) (w 0x1d84689822905aa 0x378433789190f12 0x191c30486a905b2 0x311423d8367188a))) (q (q (w 0x126c28a80351232 0x158c007826b04e6 0x97c07080db0c5a 0x97a02fc2ab0aea) (w 0xb7202fc05f052e 0x712114c1e903ce 0x19c4248425f8162 0x17c28a82971796)) (q (w 0x1a4c2b8426b806a 0x17c28a80351796 0x126c16c851c806b 0x1aa402f800f006a) (w 0x138c3b042ab801e 0x191c2cc859b03da 0x311433786090c92 0x36c07086a905b2))))) (q (q (q (q (w 0xa6424d85070556 0x145402f800f006a 0x3c01a82990f12 0xa84439400f84d6) (w 0x20644ea88ae806b 0xd4150800f1146 0x1a7c4bd4035801e 0xd43c5405f9932)) (q (w 0x9ac1cd879284d7 0x12ac04a4035806a 0x1e8a135c7a1012b 0x51c27442ab8532) (w 0xd2e3bf82d587d2 0x1f0c5ad8ac704b6 0x11dc255814d171a 0x23cc3fc8d27119a))) (q (q (w 0xd4439800f1066 0x3c1554367801e 0x13a21b3c3670557 0x12ac1f38d0306fe) (w 0x3c419817906ff 0x1f0c46288a30556 0x23321cdc00f1032 0xd41b3839b1a4e)) (q (w 0xd9e0078873112a 0x231444a837f0f85 0x3c451883302f2 0x206432882ab121e) (w 0x1a9c1b3800f10e6 0xa8447942ab86ce 0xaae01a82ab0536 0x30dc71a810111e5)))) (q (q (q (w 0xaac01a86a108ae 0x40400787a28203 0x12721b3c2ab10a6 0xb64715437f801e) (w 0xd41b3837f11e6 0x404155849b09b2 0xd615586a9001e 0xaae31f82e30cf9)) (q (w 0xd9e44e817915d5 0xd0e45a83e70685 0x1134220437f90da 0x15a4299439b881a) (w 0x16fc53544778ad6 0x12460cc8d1e88f7 0x71224ec63b131a 0x1c35d8731090a))) (q (q (w 0x12ec24984f689c7 0x10a405084208a2b 0xe4e1c980868143 0x100228ec1a3142d) (w 0x13d41b983790e6a 0x125624a84f902a6 0x1e522b8c2bd12dd 0x5bc30e4575801e)) (q (w 0xb6c337416d82da 0x1f7a2c5c5970b07 0x741a845c5801e 0xc5c4e545cd8782) (w 0x320400e80210702 0x1ec420045cf87ee 0x74425b85cf124e 0x1aa424d8c9d09f2)))))) (q (q (q (q (q (w 0x12522e7c45502b6 0x18245434495896e 0xb2c38a45db8cce 0x12b42d7867e8bbb) (w 0x17241a3884c8bcb 0x7840f3825c8c57 0x2a8c0338cbe8c5f 0x30d424c842080cf)) (q (w 0x19961638dd48c83 0x30b233fc9610569 0x2dfc21b461b8c36 0x2be437e846502c2) (w 0x281415585af0442 0x160431b8a2711aa 0x2b44217829088cb 0x23a40b0870104ce))) (q (q (w 0x26e4398872f1aba 0x18dc23284b108c6 0xdb21c8c5810722 0xc6c22044658902) (w 0x34e432d46898632 0xfac24446918cc2 0x1ace2a785228913 0x197c362c63915f1)) (q (w 0x1b12364c48b15ae 0x33dc2f046c58c76 0x1b365cd893c8d97 0x1b4626784c91a41) (w 0x5b236ec00f1049 0x36a45034705881a 0x1742386c1e502d6 0x13f22e8c61f0d1a)))) (q (q (q (w 0x1914382468d88aa 0xe1e1c583868e0b 0x177e2bc85df0905 0xcac395c64b1c21) (w 0x1cb62bb8525186a 0x1d2e214847f0cc1 0x1d9e0b781690a41 0x14a431b86390621)) (q (w 0xc7c288874a8623 0xcd65d083348e97 0x1c123b7c4d10701 0x104c1c047058c4e) (w 0x19143478a3e8827 0x5a42c785248eeb 0xed449e477b82de 0x69419e85368efb))) (q (q (w 0x1dbe265876e834b 0xd4421f83cd0281 0x1034294801b177e 0x30d44ec85248f07) (w 0x110c26584d10ede 0x1d0466182e10f06 0x5340b78169053a 0x543c48451081a)) (q (w 0x1f2a3b7c01b003e 0x1dbc3a187e1053a 0x6c00f80150f12 0x5400f875d11fe) (w 0x8a3b7c7890036 0x1f2a3c1c0cf13ba 0x8a3c3c7e11b7a 0x7c3c1479f8592))))) (q (q (q (q (w 0x12723c1c01b002a 0x323c38085fb0e2e 0x122c3218ad70cbe 0x34c36082610fe2) (w 0x1f54164896f01a2 0x1a741718800893b 0x8e411a830b0e02 0x330c3328ccb05c2)) (q (w 0xa74084874100d2 0x1b0424e87e308b2 0xb244b780d101a6 0x7c0ef802305be) (w 0x1f540f4801b002a 0x1e0c0a682730fe2 0x1e1c3c482610ffa 0x26629480990d8e))) (q (q (w 0x1fe416fc2a10f11 0x1ffc3a040998132 0x6c00a801f053a 0x1dbc04c80e504c2) (w 0x2be42f040998f12 0x1dbe1e08350893b 0x2663c480991b7d 0x1a3634e84bf0d19)) (q (w 0x168c0b781690a75 0x104c4d3453b8a42 0x5400f854b068e 0x104e0b7816b0036) (w 0xd3a3c1c48b0f55 0x6c3868a070546 0x77c29d470d82d6 0x40229dc16f02d2)))) (q (q (q (w 0x3c3fc829f0e1a 0xb244fe41018856 0x1ff43c184e08e1b 0x175c04c87eb0202) (w 0x464011478787ce 0x138423f83650f66 0x1e1c3ae83e7130a 0x1e2400d801f002a)) (q (w 0xcc44b885248f0f 0x18d424389ee8f53 0x18943a8868b0dfe 0x7ac3f585bb05e2) (w 0x348c25187f10faa 0x85c3c383bb0b4e 0x15e41f385e90bc2 0x11443b041eb8ce2))) (q (q (w 0x7ac3f4c75d0f83 0x1fce00d8015003e 0x1fcc40084ab0fd1 0x1e1c00d8015003e) (w 0x15e43c18a4c8fd3 0x6c00a801f0e86 0xd6c19084b48f07 0x103431384410662)) (q (w 0x1e0c40081eb0eba 0x348c2f083bb0fd2 0x5400f87430af2 0xf9c3f887d50036) (w 0x7ae3fe87870946 0x543ae88fb0ec1 0x13b225ac01b003e 0xcc41a783cd11fa))))))) (q (q (q (q (q (q (w 0x128c3f887d50036 0x30d429244ed8856 0x1e0e2f085c90aee 0x6c00a801f0ec1) (w 0x169c39685e08fd3 0x13b40a0854b07a2 0xf9c0b7816b02d2 0x1caa1e8c50b0946)) (q (w 0x1e0a276c37906e6 0x1cae0b781690b4e 0x1bc20381ad1b09 0xcc41af843900ea) (w 0x394276872b0a96 0x1fac2a8874107a2 0x7c3f4814d0132 0x5bc0b5801b002a))) (q (q (w 0x14ec1f387f10faa 0x1e1c17885d703d6 0x2643af41ad896a 0x7c0d6862507a3) (w 0x12720d6c01b002a 0x16a453682e305ca 0x6c00a801f0ebe 0x127640087fd0faa)) (q (w 0x174c2d187a90a95 0x5b4327837906e6 0x1d74206849d0c52 0x200425384ab095a) (w 0x77c2eb81eb035a 0x5a400d8015003e 0x7a40f2816f02d6 0x11020d6c78707ce)))) (q (q (q (w 0x18a42098a190f82 0x37fc25181e50bae 0x10340d6816f02d2 0x1e1c40084ab0eba) (w 0xf4400d801f002a 0x77e00d8015003e 0x4043fc82f10ba1 0x79438287df001e)) (q (w 0x7961718b3e8203 0x16a42d685e1199e 0xf9c3ea875f0a06 0x1d0c40084ad094e) (w 0x1e1c0d6810103be 0x6c00a801f0bae 0xb8c1728cce83d3 0x69a0f5c67b0bc2))) (q (q (w 0xbd437a898d009a 0x158c5b9835f0362 0x152c2a183830662 0x169c2d886770826) (w 0x5bc0b5862d03d6 0x129c1f387f10faa 0x14a40ef8743095a 0x7a4314816d0c6a)) (q (w 0x2004255875d081a 0x543c385d70202 0x4060d6801b003e 0x4043fc82a10ec1) (w 0x40600d8015003e 0x2e1a0d6c2c90f55 0x4043ed41df8902 0x7a61cc84f88203))))) (q (q (q (q (w 0x1e220f5c49309f1 0x15dc52642f58532 0x197c1c8865c87a3 0x18dc3f887d5145e) (w 0x216c00787fd1002 0x6c00f801505be 0x1ff417a87b3035a 0x5416f885b001e)) (q (w 0x1caa0d6c01b003e 0x17842bc87e709da 0x126424983808827 0x1a740aa82008703) (w 0x105c31a816c8403 0xe0426184fd0cbe 0xb2434e820108fe 0x5b60aa800f0ffa))) (q (q (w 0x5bc0b583c116c5 0x152c2d384128403 0x5b41ea8201069e 0x8c04c87eb0c4a) (w 0x4043f1816f02d6 0x1ff421582f50f66 0x5416f885b001e 0x5b60d6801b003e)) (q (w 0x2643f586291865 0x1d7408087e30f12 0x6c00f801502da 0x115407989548203) (w 0x5be21588fe82db 0x40418d83171305 0x324c6e283e709c2 0xdf41bb831902da)))) (q (q (q (w 0x128c228810106e2 0x8062288442835b 0x40418c816f035a 0x4043a3416f8ec2) (w 0x150411785d2835b 0x113c21242df8a8e 0x104e226842085eb 0x27c4163817f1755)) (q (w 0x122c5c18426882f 0x30443b0449d88fe 0x12d6080831b062e 0x12d421282a101c5) (w 0x40418b831b08ae 0x11fc318842089db 0x1d7c31082df09c2 0x175c3aa80950956))) (q (q (w 0xc6c18c8317063a 0x324c1f3816f16a2 0xdf41b8837709da 0x341229dc1ad0202) (w 0xc5c328876108b6 0xdf41b884ed0636 0x79c138445b8202 0x153c17985d109db)) (q (w 0xd43228cfd0c3a 0x14ec30f845b0e9e 0xc742eb84b5053e 0x5bc5a8831b062e) (w 0x4041be837106ee 0xb2c6c3893c853f 0xbce24684850586 0x116e2028d230869)))))) (q (q (q (q (q (w 0x1eca25ac4851a9d 0x14ee22c8a410f3e 0x16b61f384a509c1 0x12d432f853b1926) (w 0x1d3c18d83170c72 0xddc0b78b51001e 0x216c080837d06e2 0x12d63b081ad053e)) (q (w 0x2be411d82130375 0x181c2a882a90e82 0xce421683150ebe 0x149438e81710906) (w 0x15fc2548caf132a 0x196c2708b0f0aee 0xc742eb89ef0cbe 0x1d3c18b830d0e72))) (q (q (w 0xddc0b78b51001e 0x216c080837d06e2 0x6b41f384b5053e 0x6b42458d4e835b) (w 0x5bc5a8800f0e9e 0x4041be837106ee 0x10820d6c29f10b6 0xc6c0d68c9308b2)) (q (w 0xdf41b883770ec2 0x197a25ac101062e 0x1ecc25a847f0f3e 0x6b464984591482) (w 0x3c3a7831b062e 0xdc41bb816f16a2 0xa7c42d810106fa 0x33d429241ad8ec2)))) (q (q (q (w 0x19842bb8579161e 0xc5c18e80230592 0x5bc5a8800f0e9e 0x4041be837106ee) (w 0x6b42ff829f10b6 0x2bd410b8690896b 0x14ee32a85e10bd2 0x37c21384590941)) (q (w 0xc5c25a87b31482 0x216c00787610636 0xddc0b78b51053e 0x12d6080837d06e2) (w 0x40418b831b1336 0x195c07687b318ba 0x6b42ff84b508fe 0x216c007874f0ec2))) (q (q (w 0xc6c0b78b51053e 0xdf418b837706e2 0x53c04b40ed8202 0x12dc61e416f898a) (w 0xa7e0ad891c835b 0x197225ac64b1c1d 0x17463818af90596 0x293465382f3145d)) (q (w 0x25ea179c5790c6e 0xccc39745ff930e 0xf7424384ea8c63 0x11ee1a3847a8c9f) (w 0x28a32bc2c90f8d 0x147a1e3c0ad078e 0x272348c5570b22 0x5c410f47058996))))) (q (q (q (q (w 0xbd620682f48e57 0x13f424984990b99 0xf2461a472d89f2 0x103441c844708da) (w 0xf3c22047418c52 0x3323a3c6290a82 0xd1c50547838c2a 0xe5c2fa47878c52)) (q (w 0x1eae24c8d9a8f53 0x23d23e0c47f1639 0x1efc27247d585c2 0x1f6e16084908f7f) (w 0x1f9e16585810cc1 0xa42103c2071549 0x138c5a647e99b32 0x276c08447f18e62))) (q (q (w 0xca23f9c069036a 0x1aa470d4329870a 0x1fee25b809c870b 0x30d2359c5070d65) (w 0x1ab44d648018996 0x21162fd8c489087 0x211e20880db0845 0x197a426c699160d)) (q (w 0x101431c846b0236 0x122c657873109ca 0xcec074843a88d7 0x214615e870e909f) (w 0x4b433081fd010d 0x1b7c367810f10a2 0x12ac26f836d106e 0x1da435d884f094a)))) (q (q (q (w 0x20c42458ad717b2 0x20d41eb846b07ce 0x207c416842b0dba 0x1b7c087812e810f) (w 0x145c1b6802f005a 0x20aa016c325192e 0x12a4188869b0d02 0x175c40f84e10946)) (q (w 0x21a087c6350916 0xb6416881f005a 0x21e09880b30259 0xe4c04384df0c79) (w 0xdb4367802d0006 0x15e4418810f07ae 0x17ec31c85850b0e 0x20dc56b865f0cc2))) (q (q (w 0x20b440f897917b2 0x3482016c48b1052 0x21e23683c30732 0x3482087c32b1871) (w 0xfc4690412d8926 0x1264690412f87ee 0x3d407787b28263 0xc46150878c83fb)) (q (w 0x371a1c9cdaf14f9 0xd1c5c443f987f2 0x3e407b868888d7 0x4407144df9072) (w 0x1b3e03783448d13 0x28b46c78d9b1a41 0xfd469046df892a 0x156c319483987de)))))))) (q (q (q (q (q (w 0x13fc25b88388ab7 0x28b4098463389f2 0x18ce31984930c66 0x20a4415885f14b9) (w 0x214e524882290a3 0x208c39ec73d0ed1 0x14bc4d783d507f6 0x1eac42888530b4e)) (q (w 0x140c21586dd1006 0x1e32428c82b1052 0x2146428885588b2 0x20c4430c579171d) (w 0x20ac401882910a2 0x214621586dd106a 0x179c09782430ed1 0x13f427c83d50926))) (q (q (w 0x22ec52184a310aa 0x1b7441a882b1062 0x217c39e48638856 0x1cf61ea83fb1046) (w 0x7fc28085a710a5 0x13ea0ffc5f90bde 0x1644526847f11de 0x218c39e81ff0aee)) (q (w 0x20ac401815510a2 0x20cc21586dd106a 0x24e43c641ff8622 0x7fe0ff873d8362) (w 0x287a428c3eb1045 0x22ec39e880310be 0x7fe41581ff0d62 0x287c198816d0549)))) (q (q (q (w 0x20ac0ff8803104a 0x18ca152c3111176 0x1ac40aa8633889a 0x7fe0ff8825054a) (w 0x20ca152c2670921 0xcc450f473d8622 0x8fe11f85e890a7 0x1da2431c3e70bc1)) (q (w 0x299412d882b199a 0x2da2434c7cf0472 0x36da44ec24d14d2 0x149c61e8c2b0b22) (w 0x7f40c987b31b2e 0x109405080dd01b2 0x3482050c40d08a2 0x11d430e46418c82))) (q (q (w 0x2fe05f80c3088a 0x11c43a080c70c39 0x103405f8423084a 0x11ea05fc5070c52) (w 0x164466a40c38c52 0x1e0c23e447b986a 0x106461a84cb0226 0x196a3a0c40d083a)) (q (w 0x20d42bb863713d2 0x36ea3c1c9010a3e 0x10c6ab426f84de 0x124c3fd81ad0846) (w 0x18a420687870c82 0x1fee00980be835b 0x152c30e84ed0ba5 0x30f41a684750da2))))) (q (q (q (q (w 0xdcc314840d00c6 0x109406e878c80c7 0x1fec03187b3065a 0x18e283840d0f9e) (w 0x38c1a681fd088d 0x1e3223ac6290f66 0x1494020847501b2 0x30d46168421074a)) (q (w 0x141c20680631a42 0x106314840d08d6 0x10602084510f19 0x209c3c180f70e81) (w 0x175c294850b089a 0x18a413788370186 0x32b470187b3081a 0x141c020854d1a76))) (q (q (w 0x30d43c140638f9e 0x18c0d680bf104e 0x30c2eb85290a16 0x1034314826f106e) (w 0x34ec6568e030f66 0x1f3c28380410a9a 0x2fc61a842480c7 0x2fe206845101b2)) (q (w 0x7f405f8b8106f9 0x10343e7832d186a 0x164c05040bf8c52 0x2fa050c54d19aa) (w 0x18c3c680a108a2 0x106020854d0186 0x18e5d38bdd06a1 0x217a050c4190cd9)))) (q (q (q (w 0x72c0e1835f0a8a 0xf141e08823010a 0x4c1ea812f1a42 0xe6424980690032) (w 0x53c6c581090846 0x2fe06c84110026 0x33c20d6c40d18e1 0x114436e80870782)) (q (w 0x70e6fa86dd0f1a 0x72e5518067069d 0x4b20fec7cd07f9 0x1224414412d8732) (w 0x70451985e90a22 0x18b4401824300ee 0x904366426f9062 0x17ec31c863b047a))) (q (q (w 0x9062bc89ef0bd2 0x209405f8e0306ed 0x15142a081ab0c52 0x90441485070aa2) (w 0xf543e7882d103e 0x1da41e083c5075a 0xfc43b4826f07e2 0x11fc1ea84ef025a)) (w 0x208c0e188351062 0x70c1cc81fd0f1a 0x17f 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,144296340689158281091032394228289358675972),(3,67),(4,1324114371378741267),(5,1117020816129425449),(6,66498852845351173483995206),(7,16979533911),(11,119860593524869),(14,119860593524871),(16,119860593524883),(17,80273342496796),(22,37886649023120343084883426583972839453),(26,139103523110999),(27,1157564203730337832),(32,1040457422433845300),(33,120960776290437),(42,51682885386247),(43,549710667148427715454281367700),(44,59380405968901),(45,6494006103054195196039),(47,2150185501824244315472405742198790),(49,631423777459952433327488295118),(51,1148550411634647175),(54,508946894765039623),(60,3800421136337113251856),(61,2656412220204165152772),(67,1004424226965717044),(70,36391186522030295863961056291794813060),(73,60480052076566),(74,4685981958111478079561),(75,999912927468396679),(76,1335399),(77,932337493050777734),(78,9076798003793396162710),(80,9335178530960812056764),(82,7674566190327542120583),(83,7674638251220450508936),(90,17046528094),(94,47830500802579),(95,72544072568050232989786164),(96,9335137994716412084412),(97,8892375605650516533455),(98,8191336257911895883918),(100,12081062043),(101,14161494171),(107,1463706163987136516),(118,80273342496881),(125,9445746397716005126289),(128,1335409),(130,1139509671972618327),(134,1062975420302393508),(135,1031448024223162516),(140,51130847731741),(142,571994192244858543053206716438),(147,4169401061504159490077),(151,8302016732799110881332),(152,8302030248547540434996),(153,222108194734179),(161,125358017388681),(175,9335137996365679403184),(176,218259904036963),(177,9999654948),(178,224307217989731),(179,136904097587350),(182,123709488152729),(183,123708950913159),(193,10773348923201055662084),(194,10773348927599370608644),(201,810742502202318980),(202,1026915284316102788),(205,756666866315436072),(208,572019281995571222),(210,60480052338695),(211,10847144907794660253702),(214,1108007568553853081),(215,95668787273862),(225,9335047911725727686708),(226,126112335646474244),(228,9408979023553701060770),(229,9408924972111030304974),(230,65799361937179488204363274760380432425),(231,1044961022799651021),(232,9445746396616225054880),(235,6641516999201841528884),(236,270245116579561478),(237,1806001728584532012),(239,68726725288027),(241,62128782958640),(242,8523726907),(244,77379554490087315038904480),(245,9445746397715938082976),(246,102266259734690),(247,2150187986168168849249794175631432),(250,62129789599789),(254,9298240000220318015692),(255,70126184053331282006892596),(256,999917328065044630),(257,1076416942569087049),(258,4787215711312213245700122248380584),(259,13221798029),(262,3468379714419549061124),(265,62127776063527),(269,3355828239),(271,3557064724),(276,9445872508950931792053),(278,9076838540038198648975),(280,563012083211083824),(282,6912614447),(283,2292174759029812583532866251702276),(287,508966136889843753),(291,33853833920188962826453008),(292,8264636797612181872678),(295,102266461036706),(297,132503634845858),(298,77380587593332631719485585),(303,126113435359428612),(309,72541157559089942221217865),(312,102266662445202),(321,77380587629366377950445736),(335,9408852909568586088601),(337,1148554809681158351),(338,262463237486290336104581316612),(341,8523595835),(344,77380587633858430155210914),(345,5192923325414011220623764684701848),(346,119859586490514),(347,118210654806169),(348,1108009767241474203),(358,32038784983802034472189980),(359,4169419077551936315397),(360,103915996954786),(362,436900845800628241),(366,77380587593326032837787810),(367,628947897750361596845895565510),(371,1765480327390117934),(372,12819202210),(375,9445872497405791338684),(377,38388006967747942472499229),(378,136903627669652),(386,1787976885251268612),(388,9482599315528928624776),(390,80273342496835),(392,16711581748),(393,1153024869437792305),(394,30226798351064124178899015),(395,887298196832829572),(396,896305396087570564),(397,950348591616016516),(398,124804368744580),(403,1459208065542299652),(404,1459221260285812740),(407,125358017388676),(410,463924642991120452),(416,463926292795170823),(417,131948576776265),(418,12027736550504854511622),(420,74357129229057803783684231),(421,74958714018885525089886237),(424,126457663250566),(434,120960708944025),(435,125351506649129),(438,15053020595190753755202),(440,923326993851793540),(442,572025878461669447),(443,932334193106534532),(445,572025877991931983),(446,986377388634980484),(447,16107004001),(448,123709890871459),(450,1139536065151566004),(451,51132458672198),(455,98967322034297),(456,2576175538829759760667910886580290),(457,77380661434359820077097122),(461,1108009218291196102),(464,906210496653181138927253831743),(468,572019281996005417),(476,38387453479846891496267846),(478,1153060609606779061),(479,572019280922140745),(483,7637744768020833730696),(488,130300651741276),(498,563003284902903825),(508,77380587593332631518183569),(517,77380587521266241387331744),(521,1013430876867543236),(523,563012082606710829),(527,584376917884796147473245946020),(542,1153058410315186401),(545,999917878962077846),(548,1148557009912430812),(557,563009333156831302),(558,1153058409375654104),(562,1010196854899879905402200621122),(563,15053110685878018891834),(570,4685771473528018399737703962804276),(571,7181492262),(572,120411020026004),(573,8892371100950639263949),(577,11953940563712092479558),(580,614090803484090946724127121425),(584,262463237744544753136515039236),(586,9445872500154771898583),(590,63475837468670134038831197),(601,311992929976338370547801489474),(602,1148553160078090418),(619,77380107959970117470109856),(623,74357461301979627019059332),(625,2535563671855190644012429787316228),(627,17614299425299583302691257629165535298),(642,140204712960173),(644,15436906723),(646,37782953708079925550268453),(649,32988905840659),(650,1013430327178821792),(653,9445872513349582594236),(654,60480052568111),(668,131407277514886),(669,2535605767862188534773082482966556),(670,9187550532977523703905),(671,8117540225481078906921),(674,1071984270166769830),(676,9261373541367915528358),(685,1121528813467656361),(690,508950742452011053),(695,391858250309730311),(696,12684009492),(697,508960090515800137),(698,139102583455865),(701,463918595274424342),(702,815235105438187654),(705,1153060608667254957),(708,13429734148748914294828),(709,1153060609002799277),(710,307042076661112988414421516332),(718,71637304344289428509073540),(720,1080994217999302828),(721,1135039063399170220),(722,631425591254555267487008948396),(726,4169401060405856100425),(731,495452589698629695),(732,13503584177088541343790),(733,13503584176538181550126),(737,9335079445721628950732),(738,139102583545977),(742,1035947775090065607),(743,139103322169497),(744,556722723944823243670832252445381093605405),(745,1144046262788145326),(746,1144045712428351662),(749,633901773380059439514267467926),(750,38085775481295445602713629),(751,802222928558244470100425490481),(754,572019281593229374),(767,4612140932571314167849),(781,118761014583444),(789,9408884439714182652111),(791,1080966726785761424),(792,1002763471676183598563062243394),(793,77380144799407920924327988),(798,6308945939),(800,567044548113810797914299465780),(801,563000534513369133),(807,563003284903239712),(809,563009333827764284),(811,1143983582973763637),(818,562979093835259945),(825,172882219891460233667604993392690105303044),(831,77379554463051970090590354),(832,9445881521099398504670),(835,1153061708313116862),(836,810731505810817159),(838,9408852905719489626265),(840,9187564042126802657476),(847,262463237855265752723526688774),(857,1121523316177797284),(858,1751936540138848260),(859,1148555905367113890),(860,1769950938648330244),(861,1787965337157812228),(862,1153024870445277344),(863,34088417615913),(864,1823994134176776196),(865,1842008532686258180),(866,37783470270965980770877486),(867,6912925703),(868,2535581007852144903101537122107421),(869,2292179711394285029385142635282476),(871,807167736395659413864101257225),(872,9408843898519966613556),(873,3252501),(876,3252503),(877,25994340371182922812669956),(878,1139528365549494324),(879,5192923329040788670459901453271092),(883,508950742586228783),(885,3219749),(886,3252517),(889,3252519),(891,3350823),(892,1769972931565568044),(893,14352044320389790793794),(894,1783483730447679532),(895,14499618272979467206722),(896,1819512527466643500),(897,1842030525603495980),(898,1108005919353659542),(901,69822545518633),(902,4612194980714175078429),(903,140203907317905),(904,37480611392548597035008028),(905,68726724984891),(906,4649056922774018572332),(907,56631426015279),(909,3219781),(910,3252549),(911,3318085),(913,3187015),(915,3252551),(916,3318087),(917,11073396756),(918,77379738971042150021128352),(919,14942340130748496445506),(920,14610298737421724516418),(921,140204511797470),(922,1153060609002791128),(923,3187055),(924,80273342496875),(926,12080578612),(927,463918595878494230),(929,1026900988382969956),(930,80273342496840),(931,574474002033400409435856822470),(932,277331515939669825596911108140),(933,65287455058441276850929701),(935,1134987379439861884),(938,1143994578694602878),(941,1080944183911415920),(942,963850593599782998),(943,1035908187637710950),(944,83572682702980),(946,657604719426961424),(947,129757943210147),(949,71335072983970160288530573),(950,633902378470248625024578281678),(951,126457864577158),(954,1148557009375502524),(957,1139543212245418147),(958,2150170653798176453410861072367660),(960,1134986279256858705),(963,8523409190731657134287),(967,436891499951816733),(968,1008886589873487968),(975,5387052824449413259317),(980,77380144857966262630260912),(981,9445818456959042035872),(984,1153060607324987597),(985,810728206269186100),(991,8275485590898055752009130818682912),(992,118210654535773),(996,68726255132717),(998,138553499295951),(1000,68726255394893),(1001,486444288650321940),(1002,12818227222),(1003,69218973049173059629457468),(1004,55528894308372),(1005,20771337532983820851159295846537904132),(1006,83572547723273),(1008,56631627259945),(1010,262470492037476336092465086468),(1011,563012082002665501),(1012,4649056921673768730646),(1014,314468809722737115787770011668),(1015,140754603065569),(1016,539028040540329225041730897541738329587716),(1017,534838459649439110713926000649),(1018,454892702778163205),(1021,69823915677937673893593235),(1023,56628204609558),(1024,1031446924644434117),(1027,486444289657053225),(1034,20605184021130399021559871264281214982),(1040,454900949786730537),(1047,1819512526996881452),(1052,8892344073304956895284),(1053,2150098844208105591415721020260358),(1055,1117012568181407864),(1057,136905372795095),(1058,563017580164972605),(1059,120960776052883),(1060,609136020754362200886062203014),(1061,1153061709319733421),(1062,77077913376038260135559344),(1063,51682885574663),(1064,810710060769902609),(1065,109408789782569),(1066,123709622222900),(1067,756688860038086696),(1069,1116972980930379896),(1070,71939646596776409890603142),(1071,1035926876180766772),(1072,4686036006804967432233),(1073,508967238280945737),(1076,77077913141821382496518185),(1079,123314603001751481291939888),(1088,83571340443700),(1096,8154032899861215109193),(1102,9445872508951535689890),(1103,15301640244),(1109,22542538678277),(1115,26391030702085),(1117,8855473082259450224692),(1119,7181320242),(1121,62129655373895),(1128,463922444504809545),(1129,463924093772251215),(1130,69827377741886),(1131,114905475432540),(1132,140200551743650),(1134,9408852908468805959840),(1135,9408812373322977894598),(1136,56629546762262),(1137,463922444504735766),(1138,2576128482901506729126833940480006),(1139,172881056695185275556332245608118544809988),(1140,572025879736934462),(1141,1153061708313116883),(1142,5192923331761425261497770068082898),(1143,1013432525396541492),(1145,1139537711398584407),(1146,4161183766),(1147,1153061709319864540),(1148,9408852906269715611798),(1149,17114521753),(1153,1153060609405583580),(1154,60480052568134),(1155,77380587498711402630520873),(1156,140204712886460),(1157,1013430876531761305),(1158,136350247354464),(1159,141295700902008),(1160,67626274054214),(1161,10268639272),(1162,977373488384573480),(1167,140202833838296),(1168,7969804170247281492020),(1169,983080),(1170,1108009217821393049),(1172,120960776331412),(1173,1482792),(1175,84122639171612),(1176,3173137230899041058820),(1177,9445872508951536042172),(1178,1153060608666992819),(1179,98966314582056),(1180,10268082216),(1182,262470492037476332793191841836),(1183,2271904730338006202848682145497134),(1185,896315842521899142),(1186,140202833264782),(1187,454903698095767557),(1188,633901772789628505770020831377),(1189,9445872508950931939516),(1190,1026904286313717869),(1191,810736453881167924),(1192,963858841211764822),(1193,1153060607592603709),(1195,69825498669118),(1196,9445746394413442768977),(1197,140204712927420),(1198,9445881507353825247385),(1201,2039848),(1202,77379554463061318557016224),(1203,47832111587335),(1204,121502545199184),(1205,563017030140600349),(1206,563012082607030332),(1207,4026966036),(1209,121504424476732),(1210,170161456337575601869779096912309474443270),(1211,140202833797270),(1212,69827377725500),(1213,454896551270432809),(1214,42207532655818064223487422742362464392),(1215,628941247698974383220416757902),(1216,562979093835186205),(1218,508960090515644448),(1221,1139547611433074904),(1222,4161183782),(1223,9445881522749001547998),(1224,1153060606586691772),(1225,114903864623112),(1226,76171182117838041390874820),(1227,684615869347266592),(1228,454892702644117542),(1230,725163111279763536),(1231,563012082606932016),(1232,4026966052),(1233,11990861078954968186946),(1234,563012082606768164),(1236,1153025970023956541),(1237,9445818464106941382829),(1238,140754200363223),(1241,508960089106333704),(1242,3557081110),(1244,314468809833471633322033012780),(1245,563017029805252677),(1247,71335183677961894102401192),(1248,508960089106333764),(1249,60480052248614),(1250,4612194984565687418948),(1251,8560320698774472466596),(1252,139104395993241),(1253,139103322169540),(1254,118761349423125),(1255,47833453740054),(1256,1044961022799282309),(1257,47833453846550),(1258,463926292795433001),(1259,563000534983155732),(1263,572010485164728400),(1264,572025878662783005),(1265,1031445275443626117),(1266,999903581619470359),(1268,810716658913746996),(1270,4094124070),(1271,563017031214735452),(1272,563017031214342189),(1273,9445746397715736690841),(1277,118761685811348),(1278,4612194980714644938793),(1279,9445818464106941358256),(1280,60480052420678),(1282,572024230469492830),(1286,123709488136340),(1287,9335083949869669654692),(1288,1031445275444134093),(1289,140204511772897),(1290,69825297096763),(1293,314470321470415540720478142508),(1294,463922444504735782),(1295,60480052314153),(1296,572019281995808809),(1297,1153045214430617753),(1298,9445746394416664543327),(1299,69827377872990),(1300,77380144799411771631329440),(1301,9445746394417134698656),(1302,77380144799408473029337248),(1304,972892978166177925),(1307,8781505959783715618961),(1308,463922444504735785),(1309,1153060608667295932),(1311,9445872513900143747260),(1313,572025879736934494),(1315,563009333827960868),(1316,495452590436966473),(1317,8302021240249378193558),(1318,69827377856604),(1321,495452589698654246),(1322,8892267480221159063687),(1324,9408965512751395758175),(1325,508966136420106257),(1327,463926292795432998),(1328,76472675504764283819761758),(1330,1148550411634221218),(1331,1139534415280095380),(1332,139100905914530),(1334,69827377872958),(1335,9408947495606255190178),(1336,1130533264211607716),(1337,1153061704957296793),(1338,77380661402821424854696098),(1339,508960089106317320),(1340,508960090381459488),(1341,2150190453584585897409895756611588),(1343,102266460979345),(1344,572019281996062761),(1345,123314603042287727034376258),(1346,572007736318550042),(1348,60480052568105),(1350,9445872500152691007636),(1351,968371786755506323),(1352,5838979091),(1353,572010485097168925),(1355,9445881513949015679129),(1358,124809201172684),(1360,17114833111),(1361,1148550411634647238),(1363,56631426072617),(1365,140754603065439),(1366,9445881522749269713084),(1367,77380661434360918045065336),(1368,1117015317564457080),(1369,8892344074404938514592),(1372,8523227183),(1375,1148557009710989502),(1377,7584178256),(1378,572019282331623504),(1380,572025879736918076),(1381,262474119626695511910847709250),(1383,8389484636),(1384,68726054076475),(1385,972895730905170070),(1386,68725651243067),(1387,68725651234845),(1388,9408965508355497582782),(1389,74961370777932934717407352),(1390,69827176046639),(1391,140204713017532),(1392,307042983687519092713074475052),(1394,1148550408748531872),(1395,8523309094),(1396,11274715176),(1398,906210496653181138926179958830),(1399,3288719382),(1400,27491079413798),(1401,7674732831760427630725),(1403,66496380738436621734060102),(1404,309519165997544756919495245870),(1405,56631425687559),(1406,56631627227183),(1407,59380540940324),(1409,454917440850272261),(1411,77380661380308928101482672),(1412,59380540940356),(1414,55531578957860),(1417,9445872497403442266260),(1418,8523702366),(1420,141295700902000),(1421,9445881516150925017278),(1422,120960709066900),(1426,5838782483),(1427,94295812969522609358311713080224275525216212688715782),(1428,436892599463755784),(1429,108312969494662),(1430,14610330271413866733609),(1432,972895730300797023),(1433,68723436593188),(1435,972895727079120967),(1436,972895723387936791),(1437,2150150837085292667578302660231172),(1441,9298167939327409668244),(1442,4685981954812271632401),(1443,1085494518219399313),(1444,2271899778577775274351287710793772),(1445,277332120402588641210264829996),(1447,69825901010991),(1448,981902380337037398),(1449,9408947493957323702462),(1450,1108007568553853078),(1452,56631627382820),(1453,1139547059999326328),(1454,563017029805285453),(1456,1153054008510218385),(1458,999917878961037335),(1459,436899746758762513),(1461,810731505945059460),(1462,7969939277133034078216),(1464,8412697201091672653972),(1465,122408425186410819356295234),(1466,119688342092277903713206338),(1467,436900846203641888),(1468,136903963369620),(1469,906210194089666827543604756526),(1470,121504558719084),(1477,609138741206458775317888958598),(1479,4685981960860659916841),(1480,4612235519709502054470),(1481,1153061709319905485),(1483,110621361574187586971574311),(1485,563005485335814217),(1486,130307430326404),(1487,56628204453895),(1489,119860593524888),(1492,9150566960191495512184),(1494,131407076188294),(1495,557138307421240675575851663511),(1497,1130525566757953671),(1498,55529364168745),(1499,9445872513900143747292),(1500,130298906689604),(1503,74357424381469331744276614),(1504,9335178527112722612397),(1506,8892375604550803300525),(1507,572025879736918108),(1508,1085497268072390820),(1513,1121527164602982497),(1514,120960776331460),(1515,508967236200374320),(1516,563003284634443793),(1517,734156016010969188),(1519,1787976332609732614),(1520,9224480049372071608498),(1521,563009333559263261),(1522,972892981387534483),(1524,9445881516150320775343),(1527,1148555359436914863),(1528,633902376145341804362129260566),(1529,14563606614),(1531,131957436235919),(1532,47834259144711),(1533,68723033743380),(1534,8302034753246813487257),(1535,68726725247027),(1536,9999712309),(1538,941292458858586129),(1539,8302034753247350358097),(1541,75321446023236),(1543,9445881514501254799550),(1545,981897982156251268),(1546,563012082607030308),(1548,8523368657784919343254),(1550,572019281996005414),(1551,1153061708313141438),(1553,140754603090127),(1555,139103322169477),(1557,9076770979996205965462),(1558,118761350340756),(1559,9445818456959042052256),(1560,131398552535110),(1562,125908712800453),(1565,1108007568621101254),(1566,9076798002144061571207),(1567,1080994217999245484),(1568,8191327264457945718919),(1569,999917878962151559),(1570,1139548159779504309),(1571,136904097587335),(1573,5152341178370962201361577613508743),(1575,9076838537839242788999),(1576,9335137996365948010660),(1577,6308945987),(1578,1139543212782297220),(1579,490936345016475718),(1581,69218973049151613246545970),(1583,1153061706366836926),(1584,999917878961578119),(1586,1044962122512236653),(1587,9261373532570748764310),(1588,631423777755100336306609701014),(1589,572025879535558743),(1590,5645374791625588056116),(1591,74357719601440902302277839),(1593,9445579739237803376800),(1594,131399223705680),(1595,131957302001805),(1596,2150187981331801415933833607741446),(1597,138003474841748),(1598,69826371084375),(1599,2576128491667288936085707345477676),(1601,1139543212379906212),(1603,16711884886),(1604,147019596829555599771721415410340885545004),(1606,238715522013962260),(1607,2028404386586195586886435954900998),(1608,508967237542551600),(1609,1008926177124515936),(1610,153825243944818340661019213899207897399302),(1611,436896997912944708),(1612,454892702778335252),(1613,60480052051990),(1615,17047691390),(1616,262472305979671133941301526556),(1617,549710667369995814319500083332),(1618,1153051809486839968),(1619,572024230469533775),(1620,572004986935435337),(1621,454892702778236933),(1623,119687567288493311217205314),(1625,1148557008704086178),(1627,9445881521099398504638),(1628,572025878663061566),(1631,1148550411634647206),(1633,56629010014249),(1634,9482765963555997745204),(1635,51683154124870),(1636,262470492369526738817313333252),(1637,56628070391816),(1639,279807395833728110513388732462),(1640,1121522765952377038),(1641,1044961022799544357),(1642,1085497268072390852),(1643,56628405936150),(1644,55531914371117),(1645,463926290513526825),(1646,77380144799411771899748512),(1648,68723436593172),(1649,463918595744276548),(1650,9445881521099197178046),(1651,262473513614020486333089488900),(1652,77380587588826834210062545),(1653,20771439051508284711458845205685714988),(1654,549493036447842323),(1657,1652879341253935148),(1659,279808000370424893023302664236),(1660,486445391383273513),(1661,69827377856572),(1664,495452589698654249),(1665,4685981954812607651913),(1667,9408956502255955804280),(1668,126457663250575),(1669,1013431976379072662),(1671,563003286044237904),(1672,906210194089666827543739220009),(1673,1319008),(1674,572024229798355023),(1675,572013783632502857),(1676,2150190454793806905467598824349700),(1677,4058770141607484596265),(1678,136350717378613),(1680,981897982156111924),(1681,68726725271643),(1682,68726724976693),(1683,9445881522749135708280),(1684,2150158270771006118243477641109550),(1685,119989097659022580941733892),(1686,563017031214809165),(1687,4685972948712528855103),(1688,2150173131189928839054456693186604),(1690,12684795957),(1694,980482667179396270340092207132),(1695,360328107061862407),(1696,981897982156013608),(1697,1153061708514443439),(1698,32040297805993102333558828),(1699,47834259333127),(1700,633902377990552182424973082774),(1701,1153061707239112815),(1702,563012082606833700),(1704,508963388110798895),(1705,10847144917140509089798),(1706,123615358577490711311097862),(1708,999887088273965119),(1709,1747451636101980164),(1710,572024230469156911),(1711,490925348289396781),(1712,76473450434700800018735264),(1713,572019282331172911),(1714,77380144641767090962055328),(1715,4169419074803425943564),(1716,8486312982319238668340),(1717,32947139568993738032529436),(1718,274855635860932423614562992156),(1719,9445872508950931685538),(1720,1116976830361927800),(1721,74357830281905344559308966),(1722,1117016417612955768),(1724,633901773564598933446817456290),(1725,1148554259388268664),(1726,490934695480574020),(1727,9335178533710396661980),(1729,623994323909329235073576566948),(1733,810732055700734004),(1734,2292164849161604518157858751168516),(1737,97314363244624),(1742,7674777876553801015432),(1743,9335169517714511872120),(1744,9150661540731674001528),(1746,9445881522747994783951),(1747,37480611392548597034950684),(1749,117661570228367),(1750,436889300593090577),(1751,1148557008569884834),(1752,633902378470293669817414828194),(1753,105010273099817),(1754,4169401049959085973521),(1758,1384611),(1759,10939998260),(1760,628947897750361596845895303334),(1761,77380661434360919588855928),(1762,119860593524808),(1768,14905541226988338266156),(1769,4169401049959085973511),(1771,328789163828887559),(1772,9224358429639392583858),(1773,311994441502579288907440308268),(1776,1153060608063275196),(1778,65894242622850078675615876),(1781,1139532215585407016),(1782,83572548182049),(1783,1148557008704340130),(1784,9445818437715709255840),(1786,1139532215585505332),(1788,8191286718314249896081),(1789,8301967182756507205777),(1790,62568921720526574835605640),(1792,139103053660188),(1794,14905446626656480772125),(1796,38085074311364760614322205),(1797,51683154124822),(1798,69825095983126),(1802,626469297182814283415147675800),(1804,9445872508951536099516),(1807,887268506998317097),(1808,77380661420846272550281435),(1816,2576128482901691165044021636677636),(1817,15033172020),(1819,8412399904135456399401)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2742652 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2fc096c4931071 0x90634d86808357 0x1e3422880f30139 0x6b43c6409d8c52) (w 0x6b631480870782 0x21c0d6809d1a41 0x11c4120409d8732 0x138425588370942)) (q (w 0x11fc1ea809d104a 0x209c05f8399010e 0x4ea04ec1c30356 0x110c3b780650116) (w 0x274043845101e6 0xfcc6908473028a 0x11fc1ea84eb0732 0x3cc10040bf8f1a))) (q (q (w 0x1e3405f83ff0782 0x2fe1cc808709b2 0x209c27884f30c65 0x23ac46f40bf817e) (w 0xaf418985e68357 0x20dc4bc88bb11d2 0x34842e683c50356 0xf5427884f30926)) (q (w 0x20c41cc808708fe 0x20d404e882b017e 0x2fc1cc81fd0386 0x13bc0fe41ad8386) (w 0x70c1cc80bf035a 0x34841788c5e817f 0x7f41cc84f10926 0x6b60e185d70732)))) (q (q (q (w 0x1e3407280931271 0x34842d38473027a 0xbc434d8c5f0d0e 0x4b441384eb028a) (w 0x11fc1ea81ad1062 0x2744158399010e 0x179c11e8c7e810f 0x2b5c3b48a050afe)) (q (w 0x1ebc09788311176 0x277c4138493025a 0x18dc4bc8a4d03f6 0x2fc4128087106e) (w 0x70c41a809d1056 0x11fc1ea882d103e 0xf141e081aa810f 0x21e043873c8127))) (q (q (w 0x276311844f1875 0x2fe1bc84b719a1 0x1b7a096c9e9104d 0x20cc36e8459029e) (w 0x2e7a0d5c8350622 0x1b4434041ad95f6 0x132c2688d208387 0x806353889c83fb)) (q (w 0x36c211ec6270725 0x3072137c6930c4e 0x67c64d80e51662 0xc4e18888330dba) (w 0x110a11ec6930479 0x30a1a7c0f303fa 0xe8433e40c38a9a 0x19e41db835a8727))))) (q (q (q (q (w 0x2921d0c4ad07ae 0x51c3b480a580fa 0x7e45708a93028a 0x140c58483350a2e) (w 0xe0c1cb83a31056 0xc7c19784750f66 0x108402180d9125e 0x10342288df50846)) (q (w 0x1b744148823103e 0x194418888330bae 0x209c66281aa866b 0x6ae2eb8651066a) (w 0x20dc19ac68f1725 0x1b4403143a38356 0x189c1d18d210386 0x191418888330dba))) (q (q (w 0x11440d588370d1e 0x6ae18888330dba 0xd6c1b0804f0689 0x12b41eb84e08387) (w 0x196c6b68a26868b 0x18dc46a8979054e 0x22610580888747 0x82e27e808709f1)) (q (w 0x35ba1dbc34d1831 0x37451843ff8d4e 0x11c617e814088d7 0xd441e6814f0416) (w 0x103422184450c52 0x12de26080f308a2 0x12f4320855f03fd 0x17463083b71496)))) (q (q (q (w 0x103425b80f500fe 0x20da03fc62d08a2 0x2db203fc07f11f6 0x318419887b301b2) (w 0x208c23584d1069e 0x1a42068df5093e 0x2f943d941ff88a2 0xcc41ae846b063e)) (q (w 0x10340fe834f18c2 0x2a21a7c06908a2 0x20c4088813704a6 0x138430d85d9019a) (w 0x1ecc25180d9144e 0x53403e80811946 0xe9c3d78bd90ed2 0x1f3c526834f06de))) (q (q (w 0x2484043847f081a 0x20d4228842b01e6 0x40c49440a983fe 0x1fc41388230152) (w 0x11b4609407f88a2 0x3645bc82f5185a 0x111c615805d0f66 0x20cc311816708d6)) (q (w 0x3cc228840d00fe 0x1fe34e820a80bb 0x114421586711241 0x28440d540a981e6) (w 0xf5452a40cd893e 0x208c5ec84e10ed2 0x24bc06c81d70916 0x33441a814d0212)))))) (q (q (q (q (q (w 0x7f426884c1104e 0x174228840d0946 0x1846ac40cd81e6 0x36430187b3051e) (w 0x67c084853501ba 0x1741988939029a 0x1114314882b0886 0x3cc228840d019a)) (q (w 0xea459b8a1e819b 0x20a4020882b1176 0x207c3d7893905e6 0x20c40798451105a) (w 0x1060548837019a 0x20ac45d88530625 0x42406e80d908ea 0x11442068939029a))) (q (q (w 0x2a441b80f300ba 0x10441a80cd1062 0x1762518a428083 0x1eaa054c0410f19) (w 0x6434440cd8d62 0x4de0898a8e8223 0x59e1788c750d15 0x263a0d5c69b1635)) (q (w 0x191434282b10466 0x7f607c834883af 0x108a098c4930261 0x101c64a41ff97e6) (w 0x1dac1d542f5880a 0x28541108cf28627 0x12bc63e88d50726 0xac19343498c6e)))) (q (q (q (w 0x40464187f6864f 0xd3e3fe816982d2 0x1fda1d5c0ed0eb5 0x127c336446d8202) (w 0x172425a801c88eb 0x12de0c78a0e896b 0x1aca276cc350a3d 0x141c61a84ed0b3a)) (q (w 0x3741bb44ef8a9e 0x12646a044f181b2 0x36c2be44f38926 0x15f61538d6a8a2f) (w 0x136027804d139d 0x18bc12e82270189 0x89e2cf8582818b 0x166192805906c1))) (q (q (w 0xa4412ec6051a8d 0x160e54883050d82 0x164e1488d530525 0x18d42fd8c310d15) (w 0x29341918d7c8b3b 0x286c38083870d82 0x14ac147459f8b6a 0x167c217826715a2)) (q (w 0x2354548857b095e 0x1b1c19c80070ad2 0x2344202859e8af7 0x15ec17186770c7a) (w 0x1c2b483390d8e 0x1624192835a8af7 0x15a439783bf0766 0xc941b18cea864b))))) (q (q (q (q (w 0x15a4381874d0e02 0xecc02c84828c37 0x186c52683870e5e 0xb94380871f0d82) (w 0x3a4217859f11aa 0x16620380070ad2 0xe1c526838918ad 0xecc69f86ba8b3f)) (q (w 0x1014203893d064a 0x1d34513843b086a 0x1c0438186fd18fe 0x23541108a26864b) (w 0x124c24c883e8c37 0x4060808bda8c5f 0x308a319c77b08d9 0x37c28b46418d36))) (q (q (w 0x54e0a98dfa8a2f 0x1a3228dc6a10a35 0x133c049467d82b6 0x1a261a387468127) (w 0x15f226fc62909bd 0x15a45a5457d8ace 0x1a3e2368d488d1b 0x8da350c6a71af1)) (q (w 0xde408e423798a6 0x14ee561853a823b 0x3882244c1b10911 0x150a366c6990c96) (w 0x189430886b7044a 0x150e00b83aa844b 0x1b4645f8acb0c0d 0xb1c67d81f91341)))) (q (q (q (w 0x17442478a4c8dbf 0x1cec1b6863715f2 0xb2c650448f8df6 0x6ea2e8ca4d19f6) (w 0xecc346471f95e2 0x138450d82210bb2 0xa422ecc8d5144e 0x30f2154c2a9054e)) (q (w 0x371239dc627097e 0x28ea3a0c4930932 0x7a451546a58d4a 0xed41ba41e98982) (w 0xecc1d88a2686eb 0x1d1e007881a8763 0x1d6e10c82210a6d 0x1dae1af832906b9))) (q (q (w 0x13f20f5c4bb03d5 0x1ada3b7c4f90732 0xa6c188477b8b96 0x1f3e15087a48f07) (w 0x119a3fbc19f11c1 0x13343424467855a 0x12c02647fd8c96 0x268434f821e809b)) (q (w 0x214e34d8b069073 0x227620784931215 0x1154077841511f1 0x67c65f88b081df) (w 0x27a441a4415832e 0x82c06688ee917f 0x161c66c8cfa91b7 0x25e408d83a291c3))))))) (q (q (q (q (q (q (w 0x12ac2408a8509ca 0xe8e255861a8237 0x6aa272c0411049 0x29642f348eb85e2) (w 0x18e40f748f189c2 0xf6c45f865b0bfa 0x20b42f483e707c6 0x2bda0f7c8351062)) (q (w 0x292245fc4e118da 0x17ec31c857f19ee 0x1fa47cc65f0cc2 0x1b7203fc827129e) (w 0x23f641a86dd8152 0x20ca47fc3111066 0x211236ec3110dba 0x19840bd86390fca))) (q (q (w 0x24062bc8a4713de 0x20dc3d7c2f30f5d 0x245e4f488fe9217 0x1cf248cc6351425) (w 0x1eba1c7c1b1071e 0x1cf647f881f105a 0x1fc27b8b7d106d 0x1fe413894f08b2)) (q (w 0x1fc1f384db1201 0x15e440f882d0946 0x23fc3e883d5071e 0x21141a9843480ff) (w 0x27bc33089010bfa 0x242a1a9c7d10af2 0x11641a9847f11ba 0x1fc0f78827129e)))) (q (q (q (w 0x8c42f483b307aa 0x19442eb881f105a 0x13941c788ff0af2 0xc14149407f871e) (w 0x5ec0d9863b165a 0x20b452389ef17fe 0x209403f8579103e 0x10647f838f0082)) (q (w 0x12e409741ef922e 0x4be0ab88dd053e 0x1164097873d106d 0x10423f81ef104e) (w 0xe3c03f82430ed2 0x4b422c812e8083 0x104430883708fe 0x346c118407f91fe))) (q (q (w 0xc84411412d8af2 0x27bc31c863b19ee 0x5d4584881f00fe 0x104096857915fe) (w 0x21442f4404191fe 0x15e402087690486 0x2092020c78d11fe 0x16f46b4407f8152)) (q (w 0x1f441b0412d8b4e 0xccc594412f8642 0xd4e4e9829083df 0x72a1c7c603154d) (w 0x169c63543b38546 0x12a45bb44e58a7a 0xf4623f83d089ef 0x138229ec48d0cc1))))) (q (q (q (q (w 0x359239ec48716ba 0x2dcc51347af8d4e 0x21162c0823e8fa3 0x1d5c24183390b75) (w 0x1294657872f0e3a 0x2e5c4f648518952 0x24f439787130eae 0xccc45f878c8eaf)) (q (w 0x138423f84810eae 0x17a42f0821710a2 0xf9c422881f105a 0x1d431e80d6842f) (w 0x7bc2548483009a 0x27a427040d78666 0x88414a41ef87ce 0x2be411d81991922))) (q (q (w 0x10b418a843315a2 0x1294657871d0906 0x20b410b80d703de 0x7be1f38803103e) (w 0x17741ca83230b05 0x8ec37e81250e02 0x19842f4863b0a76 0x121c2bf84eb0cb6)) (q (w 0x20b41f3884503de 0x287a0f7c803103e 0x20ac42f82178b4e 0x190417881cb0d0e) (w 0xc8e34d88250946 0xe561988aa310bd 0x20ac29dc6410395 0xe5421a8601154e)))) (q (q (q (w 0x200c0f788310646 0x20a40548825106e 0x1ea421341ef9046 0x1974497847f0aee) (w 0x29cc15e802d0cbe 0x2a441283111066 0x184c31a878d0d36 0xbc43fe8ce51a42)) (q (w 0x208c434869b0c82 0x20ac3128803104e 0x20c4411812d13aa 0x20940f7850b0082) (w 0x20dc40188270152 0x16bc42289b8805b 0x238406b412d87ce 0xf5c300843b00b2))) (q (q (w 0x28e449f8ca90666 0xaac39e8823025a 0xe8c635811b11aa 0x2a431b88250956) (w 0x209c40f882d005a 0xb636e88351006 0x2be202cc09f0489 0xa7401640d7894e)) (q (w 0xf6c25484e0805b 0xb6016878c825b 0x1ac446d81ef88b2 0x1e3401684d9129e) (w 0xe5648f802c8647 0x55427e43db810e 0x1a741ca81310986 0xb442a802d07b6)))))) (q (q (q (q (q (w 0x10449b4395906e 0x1f9a020c3231062 0x43c381892f090a 0x7bc020882902ca) (w 0x10dc145878d0c0e 0xaac1c1848f080a 0x20b425188ef11aa 0x14a431b84d9103e)) (q (w 0x209401685af0b62 0x23fc19188310152 0x22c23841ef872a 0x208c244876907b7) (w 0x554105829d1006 0xb419188310622 0x20406e830888e3 0x4c417e81528613))) (q (q (w 0x1ecc06c84110846 0x208a0a9c02d0612 0x1da414e88030912 0x554105847102a6) (w 0xb419188310622 0xf4c04d854a82a7 0x109404381310c1a 0x37414e832d0852)) (q (w 0x169c0a98d8b01e2 0x1e34283802d03de 0x1e32043c02d10aa 0x21e04388290082) (w 0x31f425885810ba1 0x26e054882518fe 0x34b417182e5144e 0x207c416808714da)))) (q (q (q (w 0xc8c418802d09b2 0x21e1ca88ff0c6e 0x136440f882d0135 0x18dc696809b805a) (w 0x289c53682e505c6 0xe5419188bb1062 0x1b42043c8ff010e 0x1e3421782670082)) (q (w 0x208c2cf8353091e 0x207c4168825095e 0x21c198802d09b2 0x16bc2d886370a52) (w 0xe5446a83231062 0x331c41240418152 0x20b42cf848f0152 0xcc401684d9103e))) (q (q (w 0xe542d785b1010e 0xb8c41183231062 0xb61ca80410cee 0xc8c418809b144d) (w 0x34b417182e5072a 0xe5431b802d14da 0x20cc47e83231062 0x16dc03f402d8622)) (q (w 0x22ec29885fb0cf6 0x21c198802d1056 0x3422016c323072a 0xf0c04b4041879a) (w 0x2ac051839d07fa 0x7fa03fc08b00fa 0x66438f40878c5a 0x28e35086688137))))) (q (q (q (q (w 0x157a054c2990059 0x35842fb83c90a96 0x1ebc5a8823307de 0x1824323824d0d7a) (w 0x378416e82290b2a 0x126c51d8c451266 0xb414b82d90fbe 0x3c616c802c8157)) (q (w 0x36aa098c38b1375 0xb8c1574153879a 0x2f120f7c63f04ce 0x28da105c5070a9a) (w 0x94418542298b82 0x192c342423385ae 0x9744b342998c4a 0x50417e872c84bb))) (q (q (w 0x119a16cc6290082 0xab615686750e06 0xeda16ec0550419 0x9a4152430981ea) (w 0xc461648784854b 0x58a191c2a10f25 0x1cf44dc435382e2 0xe2e31b86df11aa)) (q (w 0x16d40d182350445 0x88a1cac2e50436 0xb0456a42239572 0xede23f85fe873b) (w 0x11fc32c8e1f0851 0xf262a4868a8787 0x7b417886b70575 0xf4e1328cec8577)))) (q (q (q (w 0x157a1fec2c919f5 0x119e2fb85f50b22 0x17e2238c57707f9 0x1a9c2a6858f0402) (w 0x33ec0fc827e8987 0x1cf42ec41f9858e 0xb2c161811b149a 0x46e245863712f2)) (q (w 0x21e22a4c00f10f9 0x3c43d455f801e 0x141c6c186b28b07 0x23ca2e8c1930a9e) (w 0x1940a045d98536 0x153c28384e48ceb 0x12e625c829889cb 0x291c3e980cf0785))) (q (q (w 0x1a2e4fe83c382f2 0x2c3465046a18af2 0xede1db853e8d67 0x14fe1a384d10895) (w 0xc921e7c3cf0a89 0xd1c2a243258666 0x33c3ec46bd8b7e 0x1c7e2528e0a8dbb)) (q (w 0x2761a384d10139 0xb2396c5791389 0xefc4dc468b8d16 0x1d5e0d889628e7b) (w 0x10f23b4c2a10f29 0xa843cb443d8d5e 0x1e8221ec43d0f1b 0x1a843c547a98542)))))))) (q (q (q (q (q (q (q (w 0xa6c01684570eae 0x1e342a782a10f32 0x188421e85530f52 0x115c14d83848f1b) (w 0xa843cb843d0a9e 0x10f6310878d0f9e 0x1c14882a50529 0x1e362e48c0e854b)) (q (w 0x13fa3d7ccd91911 0xaba3d9c49b19d2 0xeec346893f08d2 0x1f3e164897a88d3) (w 0x1c04d896700bd 0x1f6a02fc17904c2 0x2b4a3e9c007058e 0x1f6e1a387d981e6))) (q (q (w 0x13ba272c4e50879 0x78413884b506e6 0x327c151829b0ba2 0x4400c865109ca) (w 0x1d5c21e8bd31716 0x18842a785070856 0x31ac64f40198bae 0x1e9400c87a10766)) (q (w 0xa845e985a70bb2 0x1e1200cc43d0856 0x98401a87a51302 0x643cc802d02f2) (w 0xa6c15087570f16 0x321c14d868a8033 0x1e2c3d080190af2 0x21a151c7570542)))) (q (q (q (w 0x1a8c206878b120e 0x2745d140878f2a 0x1d5c0438497093e 0x21e15080190f2a) (w 0x1e0a04ec0e51855 0xa8c15087a5010e 0x103434485d2810f 0x17842bb89bf03ba)) (q (w 0x643ca845d0d2e 0x153c283875707ce 0x21c3cc8bd30b4e 0x113c150843d0f42) (w 0xa6c15080190f2a 0x21c2a98842810f 0x1e4c15080190f2a 0x1d2c4d240198542))) (q (q (w 0x292043c5790ca6 0x37c01640a58296 0x77624581c481bf 0x103c5f082810cd9) (w 0x3792140c647092e 0x742a142a3802e 0xf841b643b38042 0x1724267898e87c3)) (q (w 0xa8e00e82a2887b 0xa44152858117fd 0x11762d78af8854b 0x12d624b849f0765) (w 0x5540f444e59bde 0x150e37d8d5a89df 0x19722a7cd930615 0x19aa2a9c2c71abe))))) (q (q (q (q (w 0xa0c1c245d19bd6 0xa6c35684570936 0x3346178d408507 0x108214dc15503d6) (w 0x188627985d9986a 0x194e2bc857f0905 0x133c46f83cb131d 0x30d461f44cf8c4e)) (q (w 0x212c21081c90992 0x37ac2e888f703ae 0x202c313840d099e 0x1f2c3498645001e) (w 0x1e2a0e4c9631032 0x174640e81d791f6 0x1aec64785850e61 0x18e406880d317f2))) (q (q (w 0x197c4b786610bfa 0x1a2e13082c90c86 0x205c495802d025a 0x122c40988050d47) (w 0x234a37dc1c91036 0xb24345865f0bfa 0x2d64407474b8916 0xa2415d8171031e)) (q (w 0xc7c3a5802d05a2 0x183c5a1842508f2 0x2fa434288110c1a 0x201437d869b0d02) (w 0x206c26c87cb1026 0x2d0a15dc0cf0392 0x33c15d86130c96 0xaee0e482f109b2)))) (q (q (q (w 0x2fec168c92b0059 0xaee0e4881b0576 0x1a2c32f83af1221 0x1e2c49c83af8592) (w 0x202c15d84a309c2 0x72440d848b0ba2 0x72640e8813100a 0x204c402874b15d1)) (q (w 0xaee4b188190e8e 0x2aac27083af05a1 0x1a6c15d88110b7a 0x1d1c2458813100a) (w 0xaee4b188191016 0x66e245819b09c1 0x1d1c24582bb0d45 0x206440988051016))) (q (q (w 0x11443c542bb92c6 0x72640e81c90576 0x1b9a15dc49d0059 0x7243d6449d95de) (w 0x174626a8df88393 0x1a7425f844d09f9 0x183640e81c9101a 0x292440785011329)) (q (w 0x178c40885610af2 0x13cc20c88090f1a 0x175c27e84fb0932 0x1a8e40c87470ca2) (w 0x72440684c71039 0x8e44d488f88dcf 0x2b5c3c686a31022 0x13cc2d388090fce)))))) (q (q (q (q (q (w 0x1b9c27d868708fe 0x1eb440e869d100a 0x2034306880b0e8e 0xbc44b188190392) (w 0x24543c5460d903a 0x13cc48f46a38392 0x203434e82f118be 0x2074351860d0392)) (q (w 0x18360e4880d02aa 0x203434e86a30535 0x183440b881d0392 0x183617987ac8393) (w 0xb9424746a3901e 0x29b40f28d2d0962 0x1b9e31b8c7d144e 0x14c417085fb0cf5))) (q (q (w 0x10440881410b52 0x111422186290662 0x14c60e484a301e6 0x11fc1b281190059) (w 0xf9c298898509c2 0x534228840d1012 0x1d441c941198f5a 0xd961eb84db0dfe)) (q (w 0x18a1ebc0cf1639 0xb2031c3790992 0x2b742f3426d84da 0x3c45e45318b62) (w 0x162e353858a8df7 0x24f424783e71089 0x4c41ef83608e97 0x1b4405c84388eaf)))) (q (q (q (w 0xd6435d875b05ea 0x734696823106ae 0x16c456e8d5d0a62 0x1bc1df863703aa) (w 0x223a0eac00700ea 0x55c1ea84a317fa 0x2b0c3bc80b50686 0x2d603b85d70f3a)) (q (w 0x1c0c403816507a5 0x12342d4823f059a 0x1aec0988d2d07be 0x11fc05a81cd0e96) (w 0x75457c8cfb149a 0x1bc1df86370ce2 0x1bf205ac00700ea 0x10dc1ab8845060a))) (q (q (w 0x101425784350c36 0x1c03a80b506d6 0x73616480a8816b 0x24e33e869d0125) (w 0x9c20c6c18d0059 0xb5c01641d584e6 0x8fe144802c8463 0xb2071c27301c5)) (q (w 0xa1401640db81b6 0x386070802c84e3 0xb2142c2870059 0x6240164287852e) (w 0x63e0c7802c8313 0x3220c9c2730325 0xadc01640c984e6 0xa5e589802c8513))))) (q (q (q (q (w 0xb215bc3bd0059 0x107c01642cd9286 0xbd61398e1485af 0x4121a1c2730709) (w 0x9cc102410584e6 0xace13982b2840b 0x2daa08ec11d0059 0x211c016436b84e6)) (q (w 0xc4e1398312870b 0x4421dec5170059 0x12dc016411184e6 0x107e44e802c84e7) (w 0xb2119c2330059 0xa04016420b8416 0x18e22a8062805b 0xd7a140c23b1bad))) (q (q (w 0x122225bc3b106ea 0x239228bc5d70c5a 0xbcc3db474b85c6 0xa9c56e8d288ef3) (w 0x33ec65385e31a46 0x18dc6968a2714da 0x107c60084229007 0x74220fc459081e)) (q (w 0x116426c89510606 0x60c0ce82808607 0x1cbc1b686ef0d86 0x34431c857f0d8a) (w 0x1edc321865f0cc2 0x11fc24d8887033b 0x43c1d983ad0606 0x116441e887f0a16)))) (q (q (q (w 0x9e401780cf0bae 0x1eca140c96f04c2 0x21ec04388870d52 0x33c2eb845912a2) (w 0x2a32043c4d912de 0x11fc0ce43038d52 0xbc130883d10fe 0x7bc2948d44833b)) (q (w 0x148438580b30ac2 0x15dc2bf880b09c6 0x33ec14e86070cbe 0x222402486370dbe) (w 0x185c208869d0eba 0x67421181d10806 0xc0c44387d7065a 0x43c14083b3075a))) (q (q (w 0x5c401780870a16 0x9844b780cf04f2 0x11644a8862d10fe 0x2a42eb84d90f2a) (w 0x124c20f40498f2a 0xeca024c7950092 0x21e354840b03a2 0x1382059c48b0d15)) (q (w 0x15b405984a9075e 0xb24003848b0cbe 0x6763138b548167 0x275a140c0dd13c5) (w 0x31ac37343038592 0xe3e1c7828e875b 0x272a1d7c9b914d9 0x102e3528c2718aa))))))) (q (q (q (q (q (q (w 0xe3a1f2c14707c9 0x352c50f438f833e 0xa7a20fc38f05c2 0xa7e25f867d0732) (w 0x1dc233ec14509d5 0x5140ab84eb07d2 0x1a960728cd68d17 0x2632373c7691109)) (q (w 0x339a10ec21d0442 0x190c330863b0af2 0x8742f347d78cbe 0x2fec3db48078476) (w 0x207e13480ea9023 0x27fc2a68bb510f5 0x13345728b51057a 0x1f7c0d58a650b7a))) (q (q (w 0x208e32082f10d36 0x2d44432899308cd 0x107c50f84cd0b4e 0x2c4498804b00a6) (w 0xaf417f896f1156 0x1904316869b107a 0x208c43e819f136a 0xa7440586e70152)) (q (w 0x2c44084467829a 0x332c038806b1262 0x1dd43b88239110e 0x21ec233870f15ca) (w 0x21f40cf89b50fc2 0xa74405883d1046 0x1c6441814d0152 0x119e4b788ab1261)))) (q (q (q (w 0x11a038c0710f29 0x11e0c88525041e 0x12820c8c48b0605 0x8ec6a8420f8732) (w 0x1dd61f68b668607 0x13b2408c0cf0321 0x208e2508a9d0b1e 0x208a412c9e11199)) (q (w 0x103c1514823892e 0xff43dc42a38822 0x182e3058b52904f 0x1f0a414c0711111) (w 0x2784465482b8916 0x20c616487c2905b 0x16ac19f8a010869 0x12ac08d48338952))) (q (q (w 0xa6e358829a906b 0x46a41bc78b08b2 0x72441b880d13c2 0x1d1c3d688051026) (w 0x3cc16c816c8237 0x10340a789250982 0x46a0a7c78b089a 0x202c1f786b1144a)) (q (w 0xe4467d42d9829e 0x205c17981cd12f2 0x1e2c0e4815b05b2 0x1d1c40288130f5a) (w 0x108a16cc14f1016 0xe4621483970546 0x1e2c06f8bfb0f59 0x33c0a7880b0e8e))))) (q (q (q (q (w 0xe4616c84f30722 0x108c2078c350d45 0x13cc40288130852 0x1d1c14d881705b2) (w 0x103e0e4814f1016 0x72440288130c19 0x202c3a3829b102e 0x11c4189460d829e)) (q (w 0x185c3d6878b01be 0x1834407832b0c42 0x1d1c16c84f306e6 0x7241c8814f1016) (w 0x56c28a40df881e 0xb6406f83b30722 0x1e2a06fc78b0536 0x1b0a06fc0df08b2))) (q (q (w 0x46c40b414f809e 0x72425587470336 0x46e3d680df101a 0x207408d81d71015) (w 0x72610e867a8337 0x20340cd89e10f59 0x66e3c580a901be 0x1840a682e90271)) (q (w 0x2e72030c0f5088e 0x1843048903176e 0x79c42b80d9022e 0xffc21184210086) (w 0x1cd420687cb0b16 0x46440b8451006e 0x202c06f880d0f16 0xde0cd881b0236)))) (q (q (q (w 0x1f6408483311815 0x27ec18f80f3029a 0x37ac2688c4109e2 0x20243c58451006e) (w 0x206c08d880b0f96 0x258c40c40378336 0xfec07d4037806e 0x2fe00c80be80c3)) (q (w 0x1464c6805111e9 0x18d42fd8bb90cd9 0x3d61b5844281bf 0xd0c0e883010a35) (w 0x3ee24d86a908ae 0x13d421183c101e9 0x12f4613840d089a 0x3ec3d1800f0f2a))) (q (q (w 0x3d6354849b1446 0x14da07dc29d006d 0x30d4102411996ca 0x35fc30886130c8e) (w 0x126c01a858f0182 0x248a08dc0f50dce 0x176a08dc11b0362 0x16540af85f50a72)) (q (w 0x20fc088836b0f62 0xffc24a8a67049a 0x367c613840d089a 0x173c07a86a90ff2) (w 0x156c141415f8236 0x13ba08dc11b02be 0x125415985c30d52 0x27243ca840d089a)))))) (q (q (q (q (q (w 0x3d4354811b001e 0xecc2b889908237 0x11345338495019e 0x3d435489cb081a) (w 0x57e00787950236 0xd4127890d18e5 0x19241778457110a 0x28ec33589910b32)) (q (w 0x57c08d846d09b2 0x66e354849b044e 0x115c18082b30f65 0xdcc0cd87a30d52) (w 0x66e0af811b01ea 0x7aa0afc15f0f45 0x19ac0af84570602 0x1aa40cd83b30c8e))) (q (q (w 0x57e24d811b01ea 0x125415981550f65 0x3d4354815f089a 0x1164043415f8236) (w 0x56c354866b0c8e 0x66e0af849b0236 0x29fc53380d90119 0x100404483b30546)) (q (w 0x1ecc27f82810f62 0x66c1698a6908b2 0x11b40af815b0936 0x22635480f50236) (w 0x13ec2a483c518dd 0x220c44484c5171e 0x21ec2b18b51110a 0x256c2cd8227006a)))) (q (q (q (w 0x182451d85771bc2 0x115c2268287006e 0x191c0788155010e 0x1aa4044849b056e) (w 0x220c52d8770811b 0xecc2cc803510ca 0x252411c80c5098a 0x113404682e90616)) (q (w 0x28ec2bb846d010e 0x126c15b864701e2 0x2240aa82870d52 0x1e0c01a80aa810f) (w 0xa1c043840b0182 0x22407886a902aa 0x16641d940878936 0x1fe0a5807e8113))) (q (q (w 0x72201ac0830069 0xa843cd408d85ca 0xdcc20040ab8032 0x12c41dc40c186f2) (w 0x197a062c3b10b66 0x9c0a740f5939a 0x23c208dc36106b6 0x120a7c2510d6e)) (q (w 0x2684069811f03de 0x25e436f808d12de 0x1616482610c6e 0x57e17286df1ba1) (w 0x107a0cdcd250e01 0x119c02984b509aa 0x25bc0cf829301a2 0x175c349883d04c2))))) (q (q (q (q (w 0x15243db82bd00e2 0x1382029c7df1966 0x1a1c25184e90246 0x21941f385e10b4e) (w 0x15c447b85770f6e 0x1f7c16d88d900a6 0x1c404388790d26 0xf9c345854e80a7)) (q (w 0x1a4c3ef8daf10ca 0x15dc043887900e2 0x48e484847f15be 0x1a4c0918a970b41) (w 0x14c4848adf074a 0x6c468e80710bae 0x52c6fc40538c5a 0x48e0c4803680e3))) (q (q (w 0x1b220c4c0990fd5 0x7262458661025a 0x10d4242848d0965 0x16ac2fd86010cbe) (w 0x67c19c8a1f0a6a 0x67c2558a1c83af 0x7be476866683cf 0x2f8a07ac0f512dd)) (q (w 0x1a9c39a42058592 0x2b440eb8164844f 0x10c464a41d78592 0x1c644da83d90652) (w 0x2cec35a87d3100e 0x9844b3817702f2 0x9361608405080e 0xc43ab863106b9)))) (q (q (q (w 0x26c0e2870100ea 0x764160824d043e 0x1c2fe8407080a 0x766130866512ce) (w 0xf7c30386390e5d 0xd846a681650666 0x22ac018819f06ba 0xf7c688424d80ea)) (q (w 0x18dc31c86550e5e 0x27bc69186b2849f 0x93c30381650af2 0x18f421c873f076a) (w 0x1d6412686bb060a 0x2ccc37e87010e06 0x259c10f809b1342 0x2dea126c2610cca))) (q (q (w 0x6cc30386370d8a 0x1c0c59281610eb2 0x5dc1308b3b0dfa 0x118c18a424f82f2) (w 0x25bc32f820d0afe 0xb0431d8d2515a2 0x6fa141c26112ce 0x201c0cc823b06ae)) (q (w 0x1c19c8283049e 0x5dc0ec82610cca 0x9dc3f6428382f2 0x22642bb8cfb1a4a) (w 0xce44468aa31792 0x5c444780070662 0x2232143c1791116 0x22640d5869b083e))))))))) (q (q (q (q (q (q (q (q (w 0x6d44c682e10e96 0x39c35a87190ed6 0xa1c21a84390946 0x223c003817702f2) (w 0x17da14dc26112ce 0x16f40e58a650782 0xace2a6869b1546 0x1c04d88390f71)) (q (w 0xb4e1308967111e 0x26343a582b31131 0x2a9c3b5888d036a 0x101c35a82870e32) (w 0x5e414d888b0c02 0x10ac4b382d302ee 0x9843f1888f000e 0xa6e26988ea850f))) (q (q (w 0x27fc4298c5f1925 0x1a0c32587e314ca 0x1a6c2de862505e2 0xdc1438e328567) (w 0x21e4433855f112e 0x155400c88950536 0x180c66c429b8566 0xace6d3871104fa)) (q (w 0xb4e26884cb1925 0x2b12049c4550125 0xbc12f42d98afe 0x1eda16dc05104bf) (w 0x4c458442ef801e 0x191455643018b0a 0x114436e84248627 0xc5c18d800f0eba)))) (q (q (q (w 0x62218ac0370e86 0x116455943298a9a 0xe7c26c87891a26 0xd0e1d58317072e) (w 0x1d9c2f5885d0311 0xcbc18b816b063a 0xcbc19483ab0686 0xdce1a183170756)) (q (w 0xde618b83290755 0x13f44b283cf0701 0x62422c815b09fe 0xc5c0b583790f12) (w 0xcbc1b983ab0d62 0x208401b416b8686 0xfe415e80f10aaa 0xc7c353825b1322))) (q (q (w 0x1d3c0e680228687 0x25ec6d687650686 0x1d141978dbd006e 0x1e240c48dbf04c2) (w 0x1e4418b831f0756 0x46a0e6c74302d6 0x9d41b686d1016e 0x33ec243848106ca)) (q (w 0x18dc1d08577149a 0x6246df81011792 0xeac28587890132 0xc7c186873901da) (w 0x5ac3c887451656 0x1b3a08dc317039a 0xd841ad83a30e4e 0x12041b2893d0e62))))) (q (q (q (q (w 0x15dc5268d25090e 0xdc31b81f90742 0x36f46df81011792 0x46c3c480990312) (w 0xc3439c80ed0756 0x1d142858b2b063e 0x5ac3c881cd062e 0x2641a781888133)) (q (w 0x27ea04cc1cd062e 0x216c2e2845102c6 0x1e246df82a102f2 0xdc04c86330e86) (w 0xc52080c74f1b7a 0x216c3a78101053a 0x149208dc0a90542 0x33c08d858f0e56))) (q (q (w 0x3c3ae845113f6 0x2e8c05482a110b6 0xddc04c831d0756 0x1d3c080837106fa) (w 0x46e05488808203 0xb4a0b1c4d11885 0x15b4156416b8982 0x5a60b484c2839b)) (q (w 0x10f20fcc36f08f5 0x115414f42758c4a 0x9be322826e853b 0x376a031c62700c5) (w 0x159c3a4429f8ad2 0xb4e2da851c855b 0x1f9218ac5671691 0x126c411430f861e)))) (q (q (q (w 0xcbe2d8845c862f 0x312051c6a70145 0x5dc59d40c5867e 0xd0e2bf85de867f) (w 0xd221a7c0071261 0xf0c1db434986d2 0x95e12b803686cb 0xda12cc259006d)) (q (w 0x154401b43698ab2 0xdce2aa803686df 0xda041c083006d 0x6a401b41c7838e) (w 0x61e0c380368353 0x6ba01bc18b006d 0x6c40ca418b8362 0x64e0d88192832b))) (q (q (w 0x15820d7c1b10ac5 0x6c42ae43798362 0x2160d880848703 0x11a20d8c1b11a39) (w 0x175c24443918ad2 0x38e0718a0c873f 0x8a0cec4d30339 0x3940ce875513c2)) (q (w 0x67c0808319136a 0x1e440b680e28743 0xc6404c83a101c7 0xeac1b4854d0ebe) (w 0xe8c14487608747 0xe8414443a38132 0x2643b0816d1926 0xddc1be83710632)))))) (q (q (q (q (q (w 0x1504117818a82db 0xc6418e86290a8e 0x5b43af422f8746 0x48c291416d845e) (w 0x48c10280228247 0xc7427685770132 0x4041d1837d06ee 0xc740b6812301c6)) (q (w 0x38e1d183190132 0x147c29182090325 0x8742548b268247 0x330c33285fb164a) (w 0x2a9c0cf8a1f1472 0x5b613086c70672 0x3ec080879f076d 0x48a0c9c75d08a2))) (q (q (w 0x64c3a180e30652 0x3ec18e80990756 0x7743c840e38eba 0x99422c80310ade) (w 0x20842ff827f0c0a 0x4040bc897b076e 0xc340f3816c8327 0x48c2a6875f0e72)) (q (w 0xeac3a2831d0132 0x5b6071810101f6 0x9ec64681771a31 0x109416480cf04fe) (w 0x5b43c884590046 0x6243af831b0672 0xc343a281230a9a 0xc7404c83ab0e72)))) (q (q (q (w 0x8e07180fb0202 0x64a04cc22b0315 0x1d0c07181010f3e 0x8e05480fb0046) (w 0x21bc53b40e38ec2 0x136c298893c8203 0x48e31b8487095a 0x8400e801701c5)) (q (w 0x1dbc51680bf002f 0x149a00ec4530d56 0x104a010c5910656 0xf6424140bf881a) (w 0x1a1c3bd868482db 0x115c22c87a28313 0x12616480488327 0xff44bc848515f1))) (q (q (w 0x79e00787a483bb 0x60a0eec2c903b9 0x98c599827b005e 0x82637586f90582) (w 0x8ae24984991745 0xdbc283803713a1 0x17602e8c46806f 0x212117c32d13f5)) (q (w 0x91a132c46b00e2 0x33e40de81fb00ee 0x67c0bc8bb519b6 0xa26020814084ff) (w 0x10345df430d8886 0x6f403a88668633 0x2c940af874b0d82 0x3ec0cf86c71986))))) (q (q (q (q (w 0x225c44788410152 0x10ac15088950abe 0xb04548897482bf 0x98431b82ab05c6) (w 0x5940ec8606863b 0xefc18e870303ba 0x2104143825d1126 0x98436f815f111e)) (q (w 0x157c44b8637011a 0x77621582a1112a 0x1bc400480050f71 0x1b7c04681dd0412) (w 0x225c31b888f1082 0xa8444a842b0abe 0x2a4433815f0a16 0x15e463f8392800b))) (q (q (w 0x1c0c3ac86370b0a 0x14445888f104e 0x210431b808d0dbe 0x22542af889702be) (w 0x2c0a0afc42b0542 0x10ec18287f50302 0xdec25883750c02 0x222c44786fd02be)) (q (w 0x23413086df000a 0x157c44b88410c6e 0x1621582a1112a 0x12c4548805112e9) (w 0x1415582e30582 0x18dc447884104c2 0x2254215855f112e 0x30d2002c0a90542)))) (q (q (q (w 0x325407285d108c2 0x55c2928b25136a 0xd641ab877302e2 0x375c03b83d90376) (w 0xdbc2838867037e 0x179c2bb85791116 0x210414d88930bc6 0x10ac2af8897111e)) (q (w 0xb8405480051132 0x22541108219042a 0x924446415f8542 0x88410c815f03bb) (w 0x88410c81dc82bf 0x1484103851e83bb 0x55c12b8083015a 0xfac44587730a0e))) (q (q (w 0x179c2bb857907aa 0x157c44b88670bc6 0x3192041c29b1126 0x6ec2f1888b02e2) (w 0xa6c44980831332 0x864110815f03ba 0xa8444a842b042a 0x1afc05480051132)) (q (w 0x87a041c0fb0152 0xb9a018c0330062 0x105c69280338df2 0x10c40b641578af2) (w 0x75c38c857f09c6 0x1ad43618d2515ae 0x5dc19f825f10ce 0x55c38a89a112de))))))) (q (q (q (q (q (q (w 0x259c041888f1082 0x10ac2af88970cca 0x224c07d80a904c2 0x225400288990536) (w 0x2b5a0afc0e70542 0xcfc31d82af023e 0x47e13082c91072 0xcfa0b6c1d90499)) (q (w 0x77610f896f0582 0x57c0ee811f0f71 0x20c447884101ce 0x10ac2af889712ce) (w 0x225407d80a904c2 0x5b4433411f8542 0x225c44788411072 0x259c041842b0abe))) (q (q (w 0x57e150889504c2 0x138c43383330ed5 0x349456b87190afe 0xcfc0da86b5038a) (w 0x21040af817902ee 0x10ac2af8897111e 0x26d413089670106 0x219a0afc2a1112a)) (q (w 0x157c44b888f0506 0x81e15088950856 0x81c599824d18f1 0x18f42038439076a) (w 0x223c420815f01a2 0x225c33289670106 0x10ac15088950abe 0x78c127415f84c2)))) (q (q (q (w 0x6cc160863d080e 0x57c10f896f03ba 0x3ec332811f136a 0x20c447884104c2) (w 0x157c44b85290152 0x224c15088950856 0x47e00288990536 0x57e21c83b5086d)) (q (w 0x78e422829f0bc1 0x2a9c449860103ad 0x97c19c82870d86 0x25bc4338177067e) (w 0x39c33287151342 0x98466189670fc2 0x20c002888f1082 0x225c08f888d0152))) (q (q (w 0xa8444a842b0abe 0x47c44680a919ae 0xc1411b400581f6 0x289c38b877c8107) (w 0x140c50d867b120a 0xb4276411f8c6e 0x320c283854d0186 0x91a016c6290b1e)) (q (w 0x12444cc81bd00d6 0xb1415f883901a2 0x2ed40bc8c990136 0x1e5a035c2611956) (w 0x128c51c41d791f6 0xc62103c339083e 0x6a46b942198d4a 0x3c4334422186e6))))) (q (q (q (q (w 0x132404488f6846f 0x22611e826f096a 0x270a124c27509c9 0x3864628424d833e) (w 0x12fc39d884884af 0x26ac112426f8c4e 0x271a112c5bd109a 0xecc2e581ed030e)) (q (w 0x1a1414c86870c9a 0x12e20c3c50708da 0x24c14e83b305e2 0x5760ae823284eb) (w 0xe6c34383cb04dd 0x8ce25f840d089a 0x9be3c684b90765 0xa740498063002d))) (q (q (w 0x1e6c680879280c7 0x27fc1f780168127 0x1b341b9825910a6 0x11644f942878b7a) (w 0xfbc24980168533 0x56c14c87ab09f2 0x28b400b429d88b2 0x5540f4c1e903d6)) (q (w 0x11340f442af889a 0x7ac262801683d3 0x116414e87ab05cf 0x335c3cd431d82b6) (w 0xd5e00288788653 0x11020f9c1f30ac9 0x1a1c3098bb3175a 0x1e921acc6270d0a)))) (q (q (q (w 0x134c1ac43719542 0x9c10f437785e2 0xdee0188a770052 0x120424386590d95) (w 0x33841638ce686fb 0x1aea1d0c96f043e 0x24f439882bf0a26 0xec61ab87968747)) (q (w 0x89431583f5002d 0x1a6425f86810c22 0xf9c6c642258d9a 0x1b21dac00706f6) (w 0x2435d406d8676 0x34f44cf43b78de6 0x338437781f70306 0x834360821f12de))) (q (q (w 0xe82106c0b30c7a 0x23d406a849d02ae 0x1b4c37983050012 0x61e1b781868773) (w 0x3941988c670d09 0x330c66b841f05c2 0xcf46e943c38c4e 0xf3c1bd834e879f)) (q (w 0xcdc1af43df99ae 0x1c5219bc3d900de 0x1a7413a43d983e6 0x626178818884eb) (w 0x90c52d85171299 0xfae2438a788487 0xfd6130809b1071 0x9844b381c503b9)))))) (q (q (q (q (q (w 0xff60bb807a87f7 0xa4a03dc07b037d 0xd3a134c2690162 0x394634404b8096) (w 0xe3c14a85a70662 0x936313819f049a 0x19e65f80670131 0x196a04cc2610cc9)) (q (w 0x1f521a7c65f03f6 0x189c1ac844501ca 0xf9c4cb440b881a 0x104e24b8016881f) (w 0x7c00a801b01c5 0x6e349876c802b 0x7e55080fb0f49 0xf5c4b78ce106f9))) (q (q (w 0x27042ce831f13e2 0x11fc1f380070c4e 0xdf433e814086fb 0xcc4020835100ca) (w 0x1963c983e70f36 0xcb406787c10fad 0xf643cc83a11342 0x38c0abc1a302ae)) (q (w 0x3e407b89b511ea 0xbc4032819d01ca 0x1e74130837b07ce 0x1e4c3d087970f36) (w 0x19600f867101f6 0x1e6428f81c714e1 0xc7c32d89ef0aee 0x16741be8ad90c16)))) (q (q (q (w 0x189c19883cb1382 0x55c1d541a385e2 0x39407b89b511ea 0xf9c0fe81a3033a) (w 0x1e5c3cd879d06f6 0x98407d87930f42 0x189c338801f00ca 0x1a74205401f881a)) (q (w 0x7e168801f089a 0x196020867506a1 0x187422580c703a9 0x263c28482eb0796) (w 0x191411e8693157e 0x31e00a840d0c4e 0x5419882cd0019 0x543498248801b))) (q (q (w 0x13b4064847c82af 0x1e641b7850717c2 0x137a0cec5770af2 0xdc283851f0832) (w 0x15e40ce879906de 0x103431381670aee 0x59e00a879307ce 0x30d458e83530a45)) (q (w 0x1641af419d86de 0xeec4618707130a 0x178410e829f0df2 0xf9c2bc899f1a4a) (w 0x13b41d2819c80b3 0xecc02c879906de 0x184431a864b13e2 0xdfc294867102ce))))) (q (q (q (q (w 0x7c3c981570f4a 0x65c1e440598f42 0x39447a89b505c2 0x189c2e483470896) (w 0x3ec00f8059081a 0x3284321893c80b3 0x3ec02c879682cf 0x2ebc1cb84f480b3)) (q (w 0xb8434e826f0932 0x1e1c313839b11ea 0x39400f840d089a 0xb4400a805912ee) (w 0x1664b58784803f 0xbc4342863506e2 0x7c313869b11f6 0x34920cec2d103ae))) (q (q (w 0x8ca0d1c1d3062a 0xdcc1124135826a 0x25dc0f48135002a 0x189c00f819d0d32) (w 0x1e94063801a803f 0xf6441d401b91f6 0xf3c1f38269100e 0x1e4c1ef819f1986)) (q (w 0x2641bf87a10f36 0x7c00386710856 0x6e47d801b0f2e 0x6c47d81570f49) (w 0x1c0419b86c08037 0x81456b86c901a2 0x31e164848b0322 0xdec1f388070f0a)))) (q (q (q (w 0x1e4c00f837f0132 0x1e8447d801b000e 0x6e47d879711f6 0x16209ac8fb06e1) (w 0xf0c3cd82410c6a 0x6c00f88fb0d36 0x46a00dc1d7026a 0x93202cc01b0ce2)) (q (w 0x122c56b803305e2 0x1e7433883030f0a 0xf9c00f88450152 0x2b411c814e8237) (w 0x12841078069074e 0xcc404784731366 0x189c2258141027a 0x4d600a82f107ce))) (q (q (w 0x94152849d0065 0x3b607280f701da 0x3b422581350019 0x1e142458ad7189e) (w 0x46c3cd840f028a 0xf9c1218763108a 0x189c338879d0f42 0x7c02c8651081a)) (q (w 0x2a43c9801b0152 0x2f643b1400d8036 0x8c41788b610f0a 0x189c054869b14de) (w 0x5400680590036 0x6e47d8792801b 0xeca006c1d7001a 0x12e43c681ab09de)))))))) (q (q (q (q (q (q (w 0x23d4170869d0466 0x25dc072844d0c4e 0x2bcc0114059801a 0x1e6c3bb80ef02b2) (w 0x3941ae80770fee 0xc7c1e083cd12ee 0x5c3c3833113f6 0xb342118493185a)) (q (w 0x189c1cd873b00b2 0x7c006840d089a 0x8a006c01b002a 0x134c006401b81ba) (w 0x7e5b98984801b 0x70a011c3f3002d 0x9f439481650a1e 0x2c437a86f70c0e))) (q (q (w 0x16a41da81a70176 0x84c130863f03ca 0x2c6530886280b3 0x2ee2d8823b1921) (w 0x18442e381cf002d 0x38a076c5f90be2 0x3be20680d90612 0x4461b581110631)) (q (w 0x20fa08dc36f0a41 0x200209ac0c303f2 0x10c088414f89a2 0x64206844f16f2) (w 0xfdc00b41118c46 0x11fc088415787e2 0x2edc2c780ec82b3 0x33e44a98bb481db)))) (q (q (q (w 0x6465fb868682cb 0x1e8a076c64701d9 0xdc071415982b2 0xde2068629189e) (w 0xaba0cec629189d 0x3ec0ac41ab8d62 0x2b6c6d98064838f 0x22bc0a68163029e)) (q (w 0x228c195842b17e6 0x3bc07182611932 0x10c21080cf01b2 0x10ac2068bf303fe) (w 0x1960e3815908fe 0x1920e3c6b103d1 0x88a032c1590542 0x566172821b0426))) (q (q (w 0x2b20e7c0f70895 0xb1c37e40ad8732 0x330c45741d38582 0x75e12381be83ab) (w 0xba20f6c01503d9 0x5453441ff802a 0x86e00a8a748427 0x94a111c0150635)) (q (w 0x541584225802a 0x8ce00a83fe8463 0x137a11cc0151291 0x543fd423d802a) (w 0x80600a82008483 0x28a124c01509e1 0x5404440a3802a 0x5600a81888113))))) (q (q (q (q (w 0x1e8a0c4c9791199 0x12d42ec424d9226 0x94e2068c2b0e0a 0x110c25a814f0841) (w 0x9be079840d0fb2 0xb84137843f0511 0x94c31488af1986 0x1e8c5f980f3029a)) (q (w 0x90407142898856 0x2dc402180ee8483 0x30ac38284b501df 0x10ac5f9840d0c52) (w 0x1e8c54088af01e6 0xa2614488a3118a 0x2240f784cf0969 0x1914215840d17e6))) (q (q (w 0x93414488cd121e 0x20b444a40898ca2 0x23ec3d141ef8f86 0x37606e822e8513) (w 0x7bc117c2891199 0x18c0c440898112 0x1e8c2e788cb00ca 0x18c13a818880c7)) (q (w 0x1942e788cb0592 0x18e3e180890f46 0x50445182f7147d 0x11140208609176a) (w 0x10ac5f9840d0886 0x1063d1814d01e6 0x594210832b1145 0x28fc0a14065893e)))) (q (q (q (w 0x182415e89fb0212 0x111402080970492 0x18c079814d1562 0x10ac3d18bf3081a) (w 0x89c1268065107e 0x103445780630d4e 0x1f0c416842b17e6 0x3ba020c22f112a)) (q (w 0x10ac5f9840d16b6 0x2fcc39a81350fb6 0x1a9c03187a30856 0x374120406580c6) (w 0x10ac5f98309026a 0x1f3c4514089881a 0x1f0c3d18089012f 0x194465826100c6))) (q (q (w 0x162a020c041049a 0x56c0e3406596b6 0x10603187a30082 0x98406880d30db5) (w 0x2265da88a280c7 0x10206ec44f0081 0xe044c540ef92c6 0xa4c0728252826b)) (q (w 0xdda0a1c261033e 0x50a0c4c0190d2e 0x4d400c879b0c46 0x86209ac0190c46) (w 0x643cd862300ba 0x4d43d287a10f4e 0x37402080ef0312 0xb6202ec0410542)))))) (q (q (q (q (q (w 0x3762538b731506 0x127c00b809d0525 0x188c4528111044e 0x113c206826100ba) (w 0x27400b41118082 0x594113849f0652 0x188c00c81110f4a 0x113c206805d0d5a)) (q (w 0x276077819f0082 0x44645389e10f75 0x2ed416082d304fd 0x44467c85670f4e) (w 0x175c19180ab013a 0x3bc02e80410aae 0x10402e86ad135a 0x1e5c35682ae813b))) (q (q (w 0x17602e8041013a 0x10402e844f0311 0x7417d835880bb 0x1a5400c8453097e) (w 0x104150805c803b 0x1760c9810e8083 0x15dc04ec5070235 0x17e43d88da081df)) (q (w 0x25fa087c7350be2 0x1d2c4d0411182a6 0x98419d82910c7a 0x22e402088850956) (w 0x21cc255843b10b2 0x349a08dc041110a 0x22bc08d88cd121e 0x93446582610ffe)))) (q (q (q (w 0x170420c82328237 0x33542a685f1021e 0x8b2087c2010b1e 0x4d63128bef0c22) (w 0x179c32985ab1345 0x20ac2b941438bd2 0x121c4f8873c82a7 0x18dc46a85731a1e)) (q (w 0x2f20b2c3e70956 0xe0c65786bb01a2 0xae420182a31a8e 0x37f409a810b03da) (w 0x128c3128141027a 0xa8c1d380a6817b 0x10943e6846f041e 0x11c05e80ff0502))) (q (q (w 0x194426c8025065a 0xe9c05640258a0e 0x187441f8c3518f6 0x37f420880c90226) (w 0x946b883ab027a 0x1e8c45c885900fe 0x1dd43bf84a31022 0x141c31287c30916)) (q (w 0x21cc26c89fd1146 0x964628041110a 0x92c12883070435 0x128c3ba877f004a) (w 0x18943e1848b0ae6 0x53413087ff115e 0x1e8c0b288cd05e2 0x10444288c510e6))))) (q (q (q (w 0x2d0a023c8591172 0x20423c83ab0822 0x1dfc09e807d014f 0x40c2b987750946) (w 0x11c245810701fa 0x19440a682f10f86 0x22e44628165119a 0x221443987a310b2)) (q (w 0x22ba023c4d90082 0x11c08d40ad99ae 0x23ac4664047849a 0x25a05ec4a30956) (w 0x1ffc45788250a76 0x11c3e1804104c2 0x2212023c11b049a 0x20fa04bc041168a))) (q (q (w 0x2f042cc81ed1bb2 0x152c304860f0cda 0x174c2a281af0a0e 0x37f40c5821316b6) (w 0x444465807f12fa 0x224411c40c9829a 0x136406482ff060e 0x25445788cb029a)) (w 0x21cc4628885119a 0x193 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,123155570753623),(3,67),(4,1324114371378741267),(5,1117020816129425449),(6,17114521721),(7,16979533911),(10,9445881518899704086700),(11,14631420108),(12,2040039),(13,84122639941766),(14,1148554810352214231),(15,8214690360404970559036311955062816),(16,1085495068914720932),(17,1085487370991141009),(18,1563331049240208918932274980149548655929549022960242040873),(22,9335137995816192106548),(24,4630945797),(25,4649056922773817245740),(26,9335079406134445023319),(27,8523427208428700975144),(32,14429388853),(33,120960776290437),(35,9150125545845562974230),(36,4564072036941836472122829577822237),(37,387322213545615364),(38,5838544903),(40,4161183751),(41,77078356016770753403199529),(42,51682885386247),(43,549710667148427715454281367700),(44,11601929370461608082513965800526280429485764567046),(45,6494006103054195196039),(46,1031448023484498040),(47,3911164655021102276637),(48,9445818456959444811921),(49,25994340371184572818432006),(50,9335169526509597991032),(51,9408924972111030116393),(53,33853834113853093121957917),(54,508954591547760647),(56,8191286718313780134033),(60,3800421136337113251856),(61,178277874279734295862272114692),(63,8855446058464407855239),(65,8052396419138852539725947049885700),(66,648593671881523241),(67,2072801),(68,9150611947249702707241),(70,69827176079407),(73,1035911484561612841),(74,4685981958111478079561),(75,614056647308048918604318744593),(76,68723033874473),(77,27490945146916),(78,1062976521021718568),(80,9335178530960812056764),(81,9335178533710866284751),(82,936832844864520327),(83,41875550200192151710661017835922333830),(84,1253428),(85,2039910),(86,9150620954448487587862),(88,5131994380165357688429141170045001),(89,4612122915423555747869),(90,314474553079705560948094083081),(93,4685981954811332255785),(94,74962293187148027966251095),(95,123709823836356),(96,131956093886608),(97,1085494519158989007),(98,572025879065714767),(99,1393950400152250729172352332620871290178478084),(100,23204104111739334570777898258783712109018447880233),(101,14161494171),(102,1085491219751608480),(107,21104030014093391627327606410210394158),(109,10000425012),(110,67798842475394741524407004547374637122),(111,9335043396577402855492),(112,10000310324),(113,9798992004),(118,5192923332063693587372126399496367),(119,1040457419010711592),(120,16980090932),(122,7969939264491938611253),(125,1253416),(128,1010193227790348134743839997960),(130,1139494275454263349),(134,1062975420302393508),(135,77380587624862778457366648),(140,67103352950386161659199511),(142,69823103926602493841539094),(143,21104029996760417836154294109888528428),(145,172884213875445636570832106997983241257004),(147,4169401061504159490077),(150,508960090381541455),(151,563005483926495240),(152,68727664648261),(153,222108194734179),(155,986406527840714899),(161,170159960956100154507344685960306933383216),(167,125909048418501),(169,74958013042619520421445705),(171,123709689569425),(172,4685981961958627622959),(174,9445746380120664449076),(175,47834259382294),(176,218259904036963),(177,118761685901447),(178,2576175538829649039663923815006261),(179,1393940870584299983679428142381370126870364188),(180,1139543212379906256),(181,122609976574048),(182,170159960956082822439842026461461194506268),(183,123708950913159),(193,10773348923201055662084),(194,10773348927599370608644),(195,42540468488705282509891113906997805096),(197,95668719894569),(198,95118829854772),(199,125905692565556),(200,77380661375804228358357135),(202,1026915284114505769),(205,122106119953543011462660140),(206,1040453574143393927),(208,572019281995571222),(209,2535578529251724983796537707946037),(210,60480052338695),(211,10847144907794660253702),(212,127005338427432),(213,16175079639),(214,56631425908743),(215,1117024664621449257),(216,136349642825769),(225,98531217821736868141146180),(226,126112335646474244),(228,309519165554809381754111377437),(229,9408924972111030304974),(230,4575346525265165926444),(231,9076798001593970114707),(232,9445746396616225054880),(233,14610384314609596538926),(234,9150620954449091665961),(235,2271892336428437271148201213296648),(236,2535581006945081626030937007792156),(237,1806001728584532012),(238,309517049565537041295142453266),(239,68726725288027),(241,20937876514619975096159613612529664041),(242,8523726907),(243,83571206201431),(244,1153054010859249824),(245,1153045214363582624),(246,12483674284),(249,62127776178221),(250,62129789599789),(252,1085494519159013581),(254,9076798001593970188423),(255,1564844),(256,139104396026033),(257,1076416942569087049),(258,563009333559205917),(259,9445881440274957803561),(260,973058653721331985961728704552),(261,1085494519158644788),(262,296333799213793275710032869716519967236456757556461572),(265,16980091054),(267,131398552305705),(270,7449518127),(271,3557064724),(272,9076883578784056729640),(273,116008275722372),(274,16174760113),(276,72846303883324159557943441),(277,123709890871448),(280,9445872513898734149806),(281,139104395952302),(282,6912614447),(283,1153060609606910004),(286,1040453574210543748),(287,846774597487591476),(289,45943793376372018244821009),(291,33853833920188962826453008),(294,16643981352),(295,93546427826569781451740217099514396704659667100704805),(297,76473634969699379547136150),(298,77380587593332631719485585),(299,77380587593332633128894628),(300,16174686248),(302,47833655091207),(303,166648580919173126),(306,36890458403503189655368872271664955433),(308,2550308883),(309,72541157559089942221217865),(310,12013690932),(311,76473413559223752238612633),(312,12684795956),(313,9335083949869669654580),(320,1031445275443667077),(321,170159960956060536799051818001595504042012),(322,11074183220),(323,9445881516150925041704),(331,9445872497402301284404),(332,1153045214564843673),(333,1148550411634606176),(334,1153054010859307161),(337,14161658060),(340,4094124054),(341,8523595835),(342,33853944789819433645621292),(343,140753663434967),(345,2515281264668763342472035533291540),(346,119859586490514),(347,1153060609606778932),(348,1108009767241474203),(349,63475837256996001871011892),(359,4169419077551936315397),(360,426024),(361,69825901404207),(362,436900845800628241),(363,584376917884796147473044504628),(365,2287634976263079387157),(366,3468379726514646851588),(367,628947897750361596845895565510),(371,9445746398265492471968),(375,139102583201820),(377,38388006967747942472499229),(378,626469297182814283415147446325),(384,563017030543646797),(386,1787976885251268612),(388,8523368657784918974599),(390,69521425955105634350530710),(391,32039854985043498058162180),(392,83571272818741),(393,1153061709319610556),(395,76473450466229845768126668),(398,140753663434905),(402,1416267479403036632132161567823651467765858348),(403,1459208065542299657),(407,314474553079813667132507963450),(410,140204713058509),(415,262469584605138265085242023954),(416,463926292795170823),(417,97927603583770076715204657),(418,572010485164662857),(420,2576175538527417607280464620920876),(421,74958714018885525089886237),(423,68727664771117),(427,123159664861280),(434,7969556449176353939497),(435,125351506649129),(436,132506789388328),(438,15053020595190753755202),(439,128108608659496),(441,132506789404712),(442,69827377619015),(444,1117024664621465641),(445,508960089106194437),(447,16107004001),(450,120960775774260),(451,51132458672198),(453,2576175536713696800435846708215861),(455,56629546958889),(456,1360497922055856074592170103423649145459949612),(457,110621398517234025747955790),(458,69825900986415),(462,68725651234869),(463,9150616447001911697425),(464,309517050045152387211523686404),(465,144294678971646624732074257953136798908420),(468,572019281996005417),(469,131951194325124),(470,38388006967750141831471170),(471,2576175537922954643422806941384748),(472,15034138720),(474,2292164854299797564484410998407174),(475,119989651124392436487471108),(476,36264914493380497043284524382595654713779553533956),(478,10000318516),(479,572019280922140745),(483,7637744768020833730696),(488,130306959990909),(489,549493036447866899),(493,9482626340974983520391),(496,1010191111911868859714204352529),(498,563003284902879249),(501,563012082338471968),(506,32038969428718725445689350),(508,77380587593332631518183569),(509,2535563670040879442289807514025988),(510,178279385437004310549113151494),(519,5608373210490042130464),(521,139103053660364),(522,77078319244939172101038119),(545,999917878962077846),(548,1148557009912430812),(557,563009333156831302),(562,1010196854899879905402200621122),(565,972892978501722245),(570,1139548160517578940),(571,7181492262),(572,120411020026004),(577,11953940563712092479558),(583,172884213875445636268416117091897860112430),(584,262463237744544753136515039236),(602,139104328851662),(603,572025877454987272),(619,77380107959970117470109856),(625,2535563671855190644012429787316228),(627,17614299425299583302691257629165535298),(630,8707908163813708087502),(635,436896997912944672),(642,140204712960173),(646,37782953708079925550268453),(650,1013430327178821792),(669,1148550411634647254),(670,563009332217085981),(671,9076838533990616522902),(673,262473514794756239832709087236),(674,1071984270166769830),(676,1139537163924217958),(681,563017027187785773),(697,508960090515800137),(698,139102583455865),(701,38388006958739093010849836),(702,4021673968383801278492),(705,1139536064412590180),(708,13429734148748914294828),(709,139104395952301),(710,307042076661112988414421516332),(713,10847144909993683369990),(719,572025877320769606),(720,1080994217999302828),(721,1135039063399170220),(722,631425591254555267487008948396),(726,4169401060405856100425),(731,495452589698629695),(732,13503584177088541343790),(733,13503584176538181550126),(742,1035947775090065607),(743,139103322169497),(744,9408771827179080302737),(746,1144045712428351662),(750,38085775481295445602713629),(754,572019281593229374),(773,1148548762098712766),(781,69827377741871),(791,1117016417478754424),(798,6308945939),(800,17114734799),(801,563000534513369133),(807,563003284903239712),(811,1143983582973763637),(825,172882219891460233667604993392690105303044),(831,77379554463051970090590354),(835,1153061708313116862),(836,70126220951342823417462991),(838,33854018585804027250196524),(839,77380661375799826956157078),(840,9187564042126802657476),(847,262463237855265752723526688774),(848,7969556451925133008937),(858,1751936540138848260),(860,1769950938648330244),(861,1787965337157812228),(862,8892375605649576943782),(864,1823994134176776196),(865,1842008532686258180),(867,6912925703),(872,2474706541639984282934696663859250),(873,3252501),(876,3252503),(879,69827377405997),(883,14362280022),(886,3252517),(889,3252519),(892,1769972931565568044),(893,68177841971287),(894,1783483730447679532),(895,14499618272979467206722),(896,1819512527466643500),(897,1842030525603495980),(898,1108005919353659542),(901,69822545518633),(902,4612194980714175078429),(903,140203907317905),(904,37480611392548597035008028),(905,68726724984891),(909,3219781),(910,3252549),(911,53332421566486),(913,3187015),(915,3252551),(918,563012082607030340),(919,14942340130748496445506),(920,14610298737421724516418),(921,140204511797470),(922,1153060609002791128),(923,3187055),(928,123709890871368),(939,4612235519709502054408),(941,56629546967087),(948,16711860310),(949,11953940559863398596612),(954,508960090381066257),(956,529876724821110505599297830978),(960,1134986279256858705),(961,2039860),(963,8523409190731657134287),(966,9445881510652964102334),(967,436891499951816733),(980,16712073328),(981,9445818456959042035872),(983,147019596829555599771721415410341086969902),(991,8275485590898055752009130818682912),(996,68726255132717),(1000,1002769819828112259811612655682),(1004,972895730905170073),(1006,83572547723273),(1008,56631627259945),(1011,563012082002665501),(1012,4649056921673768730646),(1015,140754603065569),(1016,539028040540329225041730897541738329587716),(1017,534838459649439110713926000649),(1022,1153061708849963198),(1023,56628204609558),(1025,38388006967750141965844546),(1027,508950741915131945),(1032,671105070464933917),(1034,20605184021130399021559871264281214982),(1039,1252047978831732742),(1044,117656200806486),(1045,1116961435118477405),(1047,1819512526996881452),(1048,1116961435118182453),(1049,508963389251969103),(1050,314474552821496187609552420893),(1052,32038969428721474224758790),(1055,1117012568181407864),(1058,563012081197359145),(1063,51682885574663),(1065,9408924972660920287408),(1073,508967238280945737),(1096,8154032899861215109193),(1103,15301640244),(1109,22542538678277),(1115,26391030702085),(1128,463922444504809545),(1130,69827377741886),(1131,114905475432540),(1136,572025878931587117),(1137,463922444504735766),(1139,172881056695185275556332245608118544809988),(1140,572025879736934462),(1144,5172633493306766826251792895574064),(1146,4161183766),(1159,141295700902008),(1161,10268639272),(1164,140204243165307),(1167,140202833838296),(1169,983080),(1177,9445872508951536042172),(1178,1153060608666992819),(1182,262470492037476332793191841836),(1186,140202833264782),(1187,454903698095767557),(1189,9445872508950931939516),(1195,69825498669118),(1196,9445746394413442768977),(1198,9445881507353825247385),(1201,2039848),(1203,47832111587335),(1204,121502545199184),(1205,563017030140600349),(1206,563012082607030332),(1207,4026966036),(1209,121504424476732),(1212,69827377725500),(1214,42207532655818064223487422742362464392),(1218,508960090515644448),(1222,4161183782),(1230,725163111279763536),(1231,563012082606932016),(1232,4026966052),(1242,3557081110),(1244,314468809833471633322033012780),(1248,508960089106333764),(1256,1044961022799282309),(1258,463926292795433001),(1264,572025878662783005),(1266,999903581619470359),(1270,4094124070),(1271,563017031214735452),(1272,563017031214342189),(1277,118761685811348),(1278,4612194980714644938793),(1295,60480052314153),(1296,572019281995808809),(1299,69827377872990),(1300,77380144799411771631329440),(1308,463922444504735785),(1311,9445872513900143747260),(1313,572025879736934494),(1316,495452590436966473),(1318,69827377856604),(1321,495452589698654246),(1327,463926292795432998),(1334,69827377872958),(1339,508960089106317320),(1341,2150190453584585897409895756611588),(1344,572019281996062761),(1348,60480052568105),(1352,5838979091),(1353,572010485097168925),(1361,1148550411634647238),(1363,56631426072617),(1367,77380661434360918045065336),(1377,7584178256),(1380,572025879736918076),(1383,8389484636),(1387,68725651234845),(1390,69827176046639),(1391,140204713017532),(1395,8523309094),(1398,906210496653181138926179958830),(1404,309519165997544756919495245870),(1406,56631627227183),(1407,59380540940324),(1414,55531578957860),(1418,8523702366),(1420,141295700902000),(1422,120960709066900),(1426,5838782483),(1429,108312969494662),(1430,14610330271413866733609),(1433,68723436593188),(1436,972895723387936791),(1441,9298167939327409668244),(1443,1085494518219399313),(1447,69825901010991),(1452,56631627382820),(1453,1139547059999326328),(1456,1153054008510218385),(1464,8412697201091672653972),(1465,122408425186410819356295234),(1466,119688342092277903713206338),(1467,436900846203641888),(1470,121504558719084),(1480,4612235519709502054470),(1485,563005485335814217),(1489,119860593524888),(1492,9150566960191495512184),(1498,55529364168745),(1499,9445872513900143747292),(1507,572025879736918108),(1508,1085497268072390820),(1514,120960776331460),(1515,508967236200374320),(1516,563003284634443793),(1519,1787976332609732614),(1528,633902376145341804362129260566),(1531,131957436235919),(1533,68723033743380),(1535,68726725247027),(1536,9999712309),(1538,941292458858586129),(1539,8302034753247350358097),(1546,563012082607030308),(1551,1153061708313141438),(1557,9076770979996205965462),(1558,118761350340756),(1562,125908712800453),(1566,9076798002144061571207),(1573,5152341178370962201361577613508743),(1575,9076838537839242788999),(1576,9335137996365948010660),(1581,69218973049151613246545970),(1583,1153061706366836926),(1589,572025879535558743),(1595,131957302001805),(1599,2576128491667288936085707345477676),(1601,1139543212379906212),(1607,2028404386586195586886435954900998),(1608,508967237542551600),(1611,436896997912944708),(1613,60480052051990),(1615,17047691390),(1616,262472305979671133941301526556),(1618,1153051809486839968),(1619,572024230469533775),(1620,572004986935435337),(1623,119687567288493311217205314),(1627,9445881521099398504638),(1628,572025878663061566),(1633,56629010014249),(1636,262470492369526738817313333252),(1637,56628070391816),(1639,279807395833728110513388732462),(1641,1044961022799544357),(1642,1085497268072390852),(1643,56628405936150),(1646,77380144799411771899748512),(1648,68723436593172),(1649,463918595744276548),(1661,69827377856572),(1665,4685981954812607651913),(1667,9408956502255955804280),(1669,1013431976379072662),(1672,906210194089666827543739220009),(1673,1319008),(1674,572024229798355023),(1675,572013783632502857),(1685,119989097659022580941733892),(1686,563017031214809165),(1687,4685972948712528855103),(1688,2150173131189928839054456693186604),(1690,12684795957),(1694,980482667179396270340092207132),(1697,1153061708514443439),(1706,123615358577490711311097862),(1713,572019282331172911),(1715,4169419074803425943564),(1720,1116976830361927800),(1722,1117016417612955768),(1725,1148554259388268664),(1742,7674777876553801015432),(1746,9445881522747994783951),(1754,4169401049959085973521),(1760,628947897750361596845895303334),(1761,77380661434360919588855928),(1771,328789163828887559),(1776,1153060608063275196),(1782,83572548182049),(1784,9445818437715709255840),(1792,139103053660188),(1794,14905446626656480772125),(1796,38085074311364760614322205),(1798,69825095983126),(1816,2576128482901691165044021636677636),(1819,8412399904135456399401)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2742652 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x18242cd81af1b81 0x2244118866f1bc2 0xbdc17c807f0316 0x32417682fd03fe) (w 0x13643e180970efe 0x1e8c023824d01ca 0x233404a88af1196 0x21cc4628041110a)) (q (w 0x3264b4842280ff 0x1f603e80810445 0x1f43bf80970f85 0x41c08180c90822) (w 0x1e8c46684ab00fe 0x23141f38041110a 0x370c347407d90e6 0x228a03fc6930a0a))) (q (q (w 0x1f0c03f808180be 0x93407288b900fa 0x232c3d18047029a 0x84a03ec041110a) (w 0x25e12d8b6112fa 0x7fc03283f31b39 0x22ba032c25b012e 0xd408780979472)) (q (w 0x12ac16a877f00ca 0x21cc3d1814d119a 0x232c3e184d9110a 0x350c11940c98082) (w 0xcd43208d7b16b6 0x39403e86a70192 0x1f64658047049a 0x21ca064c4331b69)))) (q (q (q (w 0x21cc06487c305aa 0x3260208885118a 0x148c1d581131869 0x182c4d0817113a2) (w 0x27f4451837917ee 0xc1c34740fd918a 0x41c05340ff84a2 0x1e8c40880fd004a)) (q (w 0x22c251865109b2 0x4f40a080ff0f86 0x3243bf85d10946 0x1e8c0a680e505e2) (w 0x2334462887302a6 0x22e442c88c502ca 0x21cc03e8047049a 0x197a012c041110a))) (q (q (w 0x29e46686371056 0x10cc3438217115d 0xbc434d84a3017a 0x22205ec041110a) (w 0x2f404b80410a76 0x1044428873014e 0x1f4023824d004a 0x11e21984e6804b)) (q (w 0xf9c255812909d1 0x233446280250f86 0x340c020888510e6 0x22144668873118a) (w 0x7fc6f8407d8082 0x202044c58b0466 0x22e447188af021e 0x233443987c30956))))) (q (q (q (q (w 0x752040c041110a 0xfcc01a82e102d2 0x104442806516c2 0x3941a587a3029a) (w 0x1f0c0448b5b0102 0x12ac01282bd0d4e 0x1364489814d10e6 0x1e8c0208885119a)) (q (w 0x20c4465403580fa 0x2b201ac025006a 0x135c6d2807f01ca 0x1e8c0a682f11af6) (w 0x2b7c18987a31226 0xaf4338890f155e 0x190401a88cb004a 0xaf4465890f155e))) (q (q (w 0x20c401a8671004a 0x36400d4025804a 0x23c08a81ec8037 0x1c40a0813d107e) (w 0x7445d440358296 0x302032c1eb09fe 0x30d46ba851507b6 0x196317832b00ca)) (q (w 0x21c46582c91801 0x432038c025112a 0x214235803b0072 0xd60ff85a3006a) (w 0x11e40658265107d 0x19fa01dc109027a 0x55c02b80850026 0xec17e81eb09fa)))) (q (q (q (w 0x424043803503c2 0x1746ba845902b6 0x18bc03284288027 0x1164038801302de) (w 0x1e8c0ad870d1146 0x9444a80871196 0x4e3e188c5049a 0x9444a84591a0d)) (q (w 0x25cc14040358f46 0x934164870d1146 0x9444a84590c6e 0x21c46587c30f46) (w 0x1e8c6b88025112a 0xec01a88cc8077 0xa72009c013118a 0x56c35880cd1aea))) (q (q (w 0x1e8c012889508b2 0x1a7c13e40138026 0x2543c9402584f2 0xee4f087b6806b) (w 0x1e6a02bc2a10025 0x64020876904d6 0xd4438405d8026 0x1da402e801910d6)) (q (w 0xec43d380130082 0x38da01ac0570082 0x12d422482f50aee 0x1ccc26684d512c6) (w 0x191400980190f36 0xd600982a1006a 0x11a02ec0410dcd 0x1ffc33085730afe)))))) (q (q (q (q (q (w 0xb24245896d12c6 0xf9c130879d0f4a 0x4c15080190f36 0x1ea401a805d000e) (w 0xa843c240358026 0x1e4a01ac013006a 0xd601a804780ae 0xd601a80410761)) (q (w 0x358a02bc2a10f31 0x64202ec58d0476 0x3944a284c705e2 0x288464f8cd700cb) (w 0xce400c86af1246 0x10437382a10f26 0x6601a80130156 0xd62d485b711d1))) (q (q (w 0x6600980190f51 0x4a038c1570801 0x1844628407d92c6 0x3b45db407f976e) (w 0xb9c51480168103 0x21622b87ab03d6 0x23e00b8c350d21 0x327c2558a390155)) (q (w 0x1f402086e70026 0x23c52f8056812b 0x1b9c25187330c22 0x1ff4055819f0082) (w 0x4c34a861f05e2 0x2ac51c80190c82 0x25402086e70026 0x212023c04700fa)))) (q (q (q (w 0x4c02bc6ab02aa 0x10402383b10032 0x661018c1e8027 0x180c2808cd304f1) (w 0x7c40578c8e8083 0x27042f48037009e 0xc7c2bb814f14ee 0xdbc28385230a42)) (q (w 0x1e6c3cb879907ce 0x1c316845f0f42 0x4c4d0817104c2 0x1a2425a8422806f) (w 0x1e643d2836f0a0e 0xdc3ca840d0f36 0xde130827b019e 0x1e9c3cc80ef19f5))) (q (q (w 0x5c401b80478f36 0x11c0f340379342 0x4c4d08171006e 0xed402589b4806f) (w 0x34453b89c1009e 0x9145b98708809f 0x11fc2d887750ae6 0x144421388630bd2)) (q (w 0x1c027831f0642 0x5fc1f380cf005e 0x79c3ca840d0f0a 0x1e5c3d380371592) (w 0x268413d87a10f3a 0x70a01bc01304c2 0x16c42d781d303ce 0x15dc18f872310c6))))) (q (q (q (q (w 0x148429186e90dda 0x7cc3ce81710306 0x141c1b7801307ce 0x13aa027c79b0f32) (w 0x1e1403ec12b0242 0xf9c3d3804f043e 0x13e3cb87a106f6 0x2dca00fc78f003d)) (q (w 0x4a409285731ace 0x8740ac401f803e 0x7c702408584c2 0x329c397401f800e) (w 0x15e438084870902 0x23e31b82c1178e 0x27b42f2805100b1 0x79c38882a70552))) (q (q (w 0x13c042801f011e 0x1e5c3d383e703e6 0x1c01b87a10f3a 0x167c5b940378026) (w 0x87411a8c90809f 0x9ec068878480b3 0x7c159408584c2 0x98413e8183011e)) (q (w 0x1bf4376837b000e 0x23e06e8a42803f 0x21400f807d0e21 0x1e740f283e703ea) (w 0x1c0438186bb011e 0x7d40d281e50dfa 0xf9c1bd85a900b2 0x1e843ce87970f4e)))) (q (q (q (w 0x19e200fc007006e 0x6c201bc5af095a 0x1f600980598c5a 0x7a042c4d103f9) (w 0x27843c2401f80fa 0x23e2a488b080fb 0x238a04ac2ef0f89 0x1e8204bc33917e2)) (q (w 0x343ca81e7081e 0x29e3cb8013003e 0x190c2bf8d3d0bd1 0x83426e8caf073a) (w 0xee4372814900da 0x1c130837b0166 0x1e843ce867107ce 0x343ca81e70f2e))) (q (q (w 0x1b60538013003e 0x29e009840f03cd 0x10e43f482831341 0xfec0ec80e702be) (w 0x9841bd8807018e 0x2ae1f38845000e 0x72431a823b11e1 0x2b6164896b0916)) (q (w 0x1bfa05ec4810b59 0x1cdc3718d110afe 0xccc24140c18dc2 0x1b8c38d80c106c6) (w 0x29c05681488183 0x1e6c312824305e2 0x79c05e86a10182 0x1e74006879507ce))))))) (q (q (q (q (q (q (w 0x1b40098671000e 0x1e5c3d0862d08be 0x1b6009801f001a 0x2bf41a187c90335) (w 0x1cbc0a185430e3a 0xae1af802b0e62 0x27c29a81b700f1 0xfac5c885e90bf6)) (q (w 0x338c1af802b0afe 0x2f403688330672 0x1e5c3ca83e703ce 0x3400387a10f3a) (w 0x221a00fc013003e 0x17449e402b810e 0x1b600788ce80bb 0xd7203cc2c90f79))) (q (q (w 0x27e2a187311a56 0x1fba053c45b1941 0x3062d380ad8d3a 0x1e92064c19d01c5) (w 0x2fec3c240cb810e 0xd72066c01f0196 0xa430385930862 0xe840b080010062)) (q (w 0x74c379821f04c2 0x103407a40d992de 0x18dc3c282c9089a 0x376009800d0f4e) (w 0x11e4d08171008d 0x7c06580dd0f29 0x10143ab848e81bb 0x58406a8607004e)))) (q (q (q (w 0xb2416081d30da6 0x8243788009008e 0x3343ce800709b2 0x1e844f883bf0ce2) (w 0x18dc06e808d04c2 0x20a004c01f0196 0x1464586803118fe 0x2f1c160827703a6)) (q (w 0x2340048ac90af2 0x27c4066879d000e 0x37400f80cb0c6e 0x131c0c340098f42) (w 0x1972023c78d0c4a 0x1e642bc89190622 0x189434e82f1008e 0x7c06580090f4e))) (q (q (w 0xd2004c79b0f42 0x243d081e70672 0x25a01ac0dd0026 0x7c34e82f100ca) (w 0x1e9c06e80090a52 0x7641274009806a 0x1c5fd821f19c2 0x7e38583bf0132)) (q (w 0x101c0738e0d0da1 0x26842bf81770ce6 0xd631b826119f6 0x1c164827702d9) (w 0x11c4fe8034808f 0x7e00383bf003e 0x2600980590011 0x7fc24b802304a9))))) (q (q (q (q (w 0x1a9c0a88b610112 0xbdc0d482288047 0x1a9c1fc80230426 0x5a01ac37304b2) (w 0x34443404783f2 0x2dd41c94065919e 0x6ac00440838ea6 0x15a4635888e819b)) (q (w 0x3b600687c681bb 0x3be43c800d1131 0x175207ec5bd0159 0x17e41e28e010102) (w 0x2061b4858f0be2 0x47a07fc36904ad 0x3b43db41038812 0x41e53d81d681db))) (q (q (w 0x2a4c5b98b770e5d 0x1af400b41098f1e 0xa3c24f8497032e 0x42e10882e50466) (w 0x4364b781f7043d 0x88427684970465 0xdcc06185070b1e 0x37b4084410f8c52)) (q (w 0x1e7400380350f0a 0x1e740048701006b 0xd437a41118f36 0xb8c1478051034e) (w 0x32c3cb810b0222 0x1e9c13083730f4a 0x4c004879b001a 0x4c00687a700fa)))) (q (q (q (w 0x344c0f440358f2a 0x1e5401a87970d62 0xb143c240358012 0x43c3cc817f1342) (w 0x343d386df0f4a 0x1e6c01a80130012 0x12ac69840358f2a 0x213c028812f0962)) (q (w 0x1bf41a483b7009a 0x33844b780d90302 0x13631b808d043e 0x1a340e28031192d) (w 0x31ac31e82ab00aa 0x23413084ab0166 0x10b41ad40558c6e 0x14342888a2700fb))) (q (q (w 0x17e43cc85a707aa 0x5c42bb809d0be2 0xdcc4bc89a119f6 0x4143d280090f36) (w 0x1ac41888261006a 0x175c02680550f2e 0x4143d2879d000e 0x13601a800904b2)) (q (w 0xf54652899d0535 0xbc42f885a5050e 0x16f429d869b10a6 0x96408287a506e6) (w 0xd4004879b0856 0x1e9c36f804c80ab 0xd408287a500aa 0x244072813a806b)))))) (q (q (q (q (q (w 0x5c15a829109a2 0xc2c24f849705c2 0x5146f680af0112 0x1e1470281090d82) (w 0x343d3879d000e 0x4c13080090d4e 0x140c4a381ad057a 0x5c415e80ff0f32)) (q (w 0x1a9c12c821f12de 0xe543cb80090f4a 0x343d380cb006a 0x20e2026c2610026) (w 0x169c0d281e511ce 0x163c06880d30be2 0x243cc83690102 0xd4294879d000e))) (q (q (w 0x18a02ac2610f4e 0x1e1406880d31c62 0x343d3879d000e 0x140c0d680130f2a) (w 0x9841ca804d00aa 0x243d286a704b2 0x1e5400687a7006a 0xf743e8404d8026)) (q (w 0xd741b089b50a5e 0xc4014805581d6 0xa600380030002 0x2e6c30381030d81) (w 0xa41d08503035a 0x338437c87010dae 0x2d3c1308007043e 0x9c02a40298c6e)))) (q (q (q (w 0xe00380030062 0x14ac296804f144d 0x18dc13480b70c0e 0x4001402784c2) (w 0x1c0436a802701aa 0x27845a7800703b6 0x2ccc16d82908003 0x2001c26105c6)) (q (w 0xa400186f90dae 0x1e9c5a7879d13c2 0x4c01a8795001a 0x406687968003) (w 0xc5a000c04d0f2a 0x1fc2f882130b8e 0xda42c780ff0042 0x9640b8817f0f32))) (q (q (w 0x1e62010c0090d4e 0xb140fd808115fe 0xd429480091342 0x40098795001a) (w 0x43d286a70042 0x1e9c36f800904b2 0x40098795001a 0x3142bd83ae8003)) (q (w 0x8668b83390b3e 0x40f3879d000e 0x1e5a013c013006a 0xb240598c8f0032) (w 0xbc404b80e70f0a 0x79c00382610d8e 0x1a6c00980350002 0x6601387a70012))))) (q (q (q (q (w 0x400981e70dbe 0x29241dd88d0804f 0xe1c2fd85fd09c6 0x39c321855302fa) (w 0x984363810d1342 0xbc404b82c70672 0x6401387a70d36 0xd40f3879d0012)) (q (w 0x1982000c0010026 0xf74243835b071a 0x4c02c80008013 0x6624f84128003) (w 0x1a640e580670f19 0x98c15f827a804f 0xd601588788053 0x136453800d10f5))) (q (q (w 0x21fa027c0531111 0x3c01a40538df6 0xcbc0918a4c80ab 0x16653688d512ae) (w 0x1efc03fc48708c9 0x600087928103 0xea466b8b39143d 0x25e358831c811b)) (q (w 0x2024c0490f6d 0x97c13d409d812e 0x98407480b384f2 0x9e401782dc816f) (w 0xd82017c26104f6 0x422039c3e900e6 0x3ec00040c5828e 0x2362d4808d019b)))) (q (q (q (w 0x33445887e11149 0x1384052878081ab 0x11fc1d383990036 0x225c00b842113f6) (w 0x130426884cb029e 0x330c170830d0946 0x3cc06688b101aa 0x2962068001029a)) (q (w 0x5342118d350111 0x28a06ac6a70002 0xc3430481ff0b2e 0x1f642688c2b0b9a) (w 0x1cd406a849f0032 0x3cc20680a50d4e 0x42288001029a 0x29341c182ac8147))) (q (q (w 0x1344265807f002e 0xb84171830d0e06 0x330c3f08d1508ee 0x1c2c04c8007033e) (w 0x5340798637019a 0x2964f087bd0002 0xe0c21082ad16f9 0x132c0b5888b186a)) (q (w 0xb8c18684c109a2 0x26466187e105c2 0x53407980cd0e16 0x356052840d0002) (w 0x29406a81ab1119 0x28c00084510bae 0x30d432b8c5a814b 0x3418684d10996)))))))) (q (q (q (q (q (q (q (w 0x1144000814d0026 0x394170804d01b3 0x22cc66b8cc30fc2 0x10ac00080a3014a) (w 0x98400980cd001a 0x127c1958bd48147 0xc3426884cb002e 0x23417088a1118e)) (q (w 0x3cc0668cc30fc2 0x402052c001029a 0xa40da81b30e06 0x255c0318839021a) (w 0x1c2f2898d00a2 0x49a014c0cd0e16 0xa4170830d0946 0x22b42e7888d0f7a))) (q (q (w 0x29443588a91162 0x10ac00080f3029a 0x23406a40638146 0x103403c80f4811b) (w 0x11440318637011a 0x10fc12940638002 0x194228826f061a 0x40a680130856)) (q (w 0x394170804d01b2 0x22cc66b8cc30fc2 0x413080a300c6 0x4c066800d0856) (w 0x30ac6168016809b 0x6c31480f30e0a 0x1144026840d0612 0x27944da401b8002)))) (q (q (q (w 0x105403384d5079a 0x6c06681cb1546 0x87c0128814809b 0xaac31e833f1342) (w 0x14c00389670956 0x1c2c13080130036 0x330c5764025819a 0xb8431a8751068a)) (q (w 0xc2c51f86f908fe 0xaf416282bf0112 0x3343858001029a 0x41a031c2010d4e) (w 0x12c1718701018a 0x320c0478cd71986 0x344069817102e6 0x2194031896f1342))) (q (q (w 0x220c3db806b0b06 0x221c3858053000e 0x6c00980cd004a 0x4c00d80948097) (w 0x1bc0dc883880c7 0x333c02e838d14ee 0x19dc648886303ea 0x49c17184ad094e)) (q (w 0x21941f380630052 0x1c38580250096 0x4c00d8053019a 0x81c026808e804b) (w 0x4c0668b19118e 0xa6467801b110e 0x382415f8a91067d 0x6cc648404b819a))))) (q (q (q (q (w 0x201c661898d0b76 0x102026c0cd07ce 0x338c1bc8aa7063e 0x33431685290672) (w 0x1f2020c5d70026 0x4cc6888607071a 0x1d4c02681cd0082 0x25bc06886bb0d82)) (q (w 0x12a425283a30096 0xa41f38127100e 0x229443a817302ee 0x259c031805f07ea) (w 0x14c0668007110e 0x94000814d04c2 0x13a014c01b0026 0x3340128029001e))) (q (q (w 0x2f5a012c0130036 0x38340d98d310cee 0x39c5928a910c7a 0x5cc0bb83bf0ce6) (w 0x18c02f83f510ea 0x14c0038097118e 0x259c02a800106ae 0x334130801b006a)) (q (w 0x317c03840298026 0xbc44ae81eb0932 0x10634e891f012e 0x56c22c802900da) (w 0x40128357006a 0x3382012c0130036 0x6c01d40038006 0x23d402880b28053)))) (q (q (q (w 0x3b4009403584c2 0xf9c1bd8807018e 0x21fc014882910ca 0x33404c801b000e) (w 0x10ec1ba838a8053 0x1aec455828d0e3e 0xc31e86fd03ba 0x278465c84ab01ba)) (q (w 0x136404c80070e16 0xee066826112ce 0x162410a83e500f5 0x1b0c248874d131a) (w 0x344069839d067e 0x2fec245820507ea 0x26400387b500be 0x334130802912ce))) (q (q (w 0x22dc03982468097 0x39c18281dd0062 0x1c16081d30fd2 0x136066809904c2) (w 0x12a41ce84870345 0xd4017871f0066 0x264003804d016e 0x202017c03b019a)) (q (w 0x1dc0a4864f09ee 0x1ad410a86e1037e 0x2c944c681770d86 0x1c01781990136) (w 0xbe066826112ce 0x5e45da809b0099 0x1382019c261019a 0x16241c480090866)))))) (q (q (q (q (q (w 0x1b0c248874d136a 0x81406880d3073a 0xbc5fd848b0592 0x264003804b0066) (w 0xec066826112ce 0x2ac3da402f8052 0xa401d80cd005e 0xfb459283fc8067)) (q (w 0x201c0cc809b037e 0x33413089670476 0x1c16481c8806b 0xbc05580350066) (w 0xbe014803b019a 0xdfc524853b1151 0x15ac460836710da 0xa401d802f0ad2))) (q (q (w 0x220a014c0cd0036 0xa41ab809d0092 0x6c43280010026 0x404b88708027) (w 0xd841f08246805f 0xc403a88b7096e 0x181c0ee83fb080a 0x1bf4381816107a6)) (q (w 0x18dc38582610006 0x1c06680990042 0x123425b809e8007 0x34c4bc87f3090a) (w 0xb241fa80cf01a2 0x4003800317f6 0xe066826112ce 0xd242c2832502cd)))) (q (q (q (w 0x2ed403583651666 0xbc010800302f2 0x56c04c8261000e 0x6c014835708b2) (w 0x4c066870b0002 0xc04b88b48007 0x400d802906ae 0x34406986728007)) (q (w 0x259c0038bfb07ea 0x7a017c0cd04c2 0x1c01787b50042 0x116406686a10132) (w 0x7e000801b06ae 0x2b0c23f84a3180d 0xc00f8acf162a 0xa41ab845902b6))) (q (q (w 0xe00980010036 0x124c14c83c5002d 0x131c056869d0932 0x116404e88c9123e) (w 0x401483570002 0x5e00d80250006 0x1a743a083c50531 0x21dc48f84c7015a)) (q (w 0x1043e3401f88b2 0x86000845902b6 0xbe00386bb0fe1 0xccc017857f0a79) (w 0x1fcc36187210ed6 0xfd406780d101a6 0x7c0108bfb0592 0x4c4b3815b000e))))) (q (q (q (q (w 0x5c350800304c2 0xa41ab8459019a 0x4e01280010036 0x2b3c561869d12b1) (w 0xc00b80131182 0xa41ab815b08b2 0x6012801b0002 0x2a2001c075096d)) (q (w 0x416840138002 0x6e00987a4802f 0xb200fc0130f25 0x53c06440218002) (w 0x30f2012c40d065a 0x38c206841d029e 0xa600080db01c2 0x38c00c841b02c5))) (q (q (w 0xb600080db01c2 0x6f40ff8b610fb9 0x184416b8171031e 0x3c44998a3f126a) (w 0x843cd819f0d4e 0x282010c0010b1e 0x110c225851f0c12 0x128c19885770a02)) (q (w 0x287c431853301ca 0x67c2d481a10752 0x1034316879b06f2 0x3c43d0800d0f4e) (w 0x73a017c0010042 0x27041988025029e 0xc6314840d063e 0x3dc019c2b9022d)))) (q (q (q (w 0x112c0ff8091027e 0x13ac1a384a3028a 0x11fc24b80190ae6 0xd631483e7081a) (w 0x67409c84cb0065 0x5440ff808b01f2 0xd458e80db077a 0x18a4283803104e6)) (q (w 0x1e841cf8763005e 0x4206862d0042 0x4c00b801f0036 0x8406587968043) (w 0x15d400d40218026 0x1e52010c0130042 0xb4335402f8026 0x43078609047e))) (q (q (w 0xce314853e805b 0x8401dc0130f45 0x1e0a010c0010f06 0x2f7c37e40418002) (w 0xa3c2da833d0172 0x67c536838f052a 0x1bb403a81848093 0x91c37e8ccb0376)) (q (w 0x40cf804905ca 0xa413681368097 0x153466a84ed004a 0x1e6c28386290186) (w 0xd3c56b85770096 0x1e142458bd9149a 0x1e543ce86370f2e 0x2a428587930bae))))))) (q (q (q (q (q (q (w 0x1e540d580010042 0x1e5a014c0010152 0xa4c25380e51a16 0xcc41ba86031372) (w 0x34b429984a30b02 0x16a41d48803143e 0x18dc003819f11d2 0x2b5c3c2404b8f3a)) (q (w 0x1642518c4f0576 0x10343ce800711aa 0x15ca026c0010c52 0x1c0c03f8a4d01ae) (w 0xdc422804d05c6 0x1c1f380bb0062 0x12c3cd879d0c6e 0x92018c7930042))) (q (q (w 0x1e1c11580bf070a 0x1e6c0188797089a 0x103401487a10096 0x405480210f2a) (w 0xe3c6978534804b 0x1e6c0498339033e 0xc641a87848053 0x1d8a025c0010f3a)) (q (w 0x18427d831f180a 0x136151822b084e 0x13e27d83d10bdd 0x1361158cdd0099) (w 0x1341f785bf009d 0x131425d8046809b 0x17b420e84fc808f 0xa141858bc90a46)))) (q (q (q (w 0x1ac4023804d04e2 0x7fc02587971a26 0xa4283820b0a9a 0x2a400380210f26) (w 0xc2014c001004a 0x4054879d000e 0x1c2d483ac8063 0xa4421786d0808f)) (q (w 0x18dc003848f04ce 0xaa405a404b895e 0x2e443ab8cfb0866 0x18dc46a804b0afe) (w 0xeb42d883bf008e 0x584596404b800e 0xa3414581bf0c0e 0x1d5c24784051c1a))) (q (q (w 0x16c402582e3016a 0x11c3c983bf075a 0x9401487a10062 0x142c00b80a90f3a) (w 0x40108637000e 0x196c2ee857c804b 0x1d4437f84870012 0x2a9c3ad85fb0b72)) (q (w 0x294c25484a5071e 0x1c0cf8a390672 0x8ec0f140098002 0x14ec3cd40298bd2) (w 0x1e543ce85d70012 0x4c2004c7a7001a 0x338c55384e70bf6 0xf9c00383391472))))) (q (q (q (q (w 0x2c946aa81be808f 0x15fc11d819906da 0x4b456b802915f2 0x2f402387850916) (w 0x97400487a107ce 0x1c2858797003e 0x343ca80210f3a 0x4c3d180250f4e)) (q (w 0x81c3cd4009802e 0x863ca80270d32 0x1e5429480c10125 0x6644174027801a) (w 0x52014c2950522 0x1a7426382f102ba 0x1d8c013879b0c4a 0x1e4c01087a1073e))) (q (q (w 0x1e9c00680170012 0x401280130f46 0x862468a4c8013 0x632004c0410011) (w 0x411f40258002 0x11e0008270804f 0xa5a025c00101e1 0x415b404d8002)) (q (w 0x146000811c809f 0x8da029c0010779 0x40ae40598002 0x6000889e80bb) (w 0x225202fc1191935 0x163cb800501de 0x7f2030c0130f09 0x640ca84d1005a)))) (q (q (q (w 0x103402c804f0b2e 0x2435380110096 0x644a58ba28023 0x443048647010a) (w 0x12c20680130d4e 0x151463b805a8023 0x5146f68475060e 0x2e8c3088de10b4e)) (q (w 0x132c62580b109d2 0x6741a680190946 0xf9c3cd86290066 0x443d081af1502) (w 0x12c206867101f2 0x2400980010f26 0x2d841f487628023 0x165c23f81ff09d6))) (q (q (w 0x12c0098059009e 0x1140ca402d8d4e 0x116004858b084e 0x17e42fa85bf0015) (w 0x6433184eb07aa 0x9c112804508fe 0x12c01686150c92 0x2435380130f26)) (q (w 0x2d1c0058022805b 0x37b40448019093e 0x4c353802d028a 0x8e004804b081a) (w 0x1c9c213831f0385 0x13ac2568b7508fe 0xb61f3878f130a 0x186418383c705bd)))))) (q (q (q (q (q (w 0x2cac01f8027009a 0x1c9435c80af01c6 0x1a403783310386 0x37c53b89c1006e) (w 0x1c3388427063e 0x416780530096 0x4c3cd87a107ce 0x184402c40378012)) (q (w 0xf1c2d08035060e 0x9c01c803d004a 0x39407b805101c6 0x6424f8033068e) (w 0xb40a28ded006e 0x6bc540879b0c52 0x4402980230f42 0x12c206879d000e))) (q (q (w 0x4c00080610f26 0x235c2f940118012 0x2a2402485a70cee 0x15dc3ce879b0016) (w 0x1e4c31b865b0b0e 0xb94346400b8012 0x207a00cc8d5144e 0x66456e828f1bae)) (q (w 0x2dcc49e89b90052 0x20c36c8019094e 0x1d8c12d800b0a52 0x16143c98bd9068a) (w 0x196c56b87a10b0e 0x6c31b848b05e6 0x1e7400380610022 0x5c00480010026)))) (q (q (q (w 0x2c00987968017 0x1e8a005c041005e 0x46005801303ce 0x10400880310015) (w 0x2c21583b08023 0x24000400b8022 0x1ac4157802e8023 0x8e009800b0f42)) (q (w 0x14c021849316e1 0x13040ce823d0f0e 0x96004844d081a 0x6a010c5850041) (w 0x2c21584d900aa 0x2d62014c023004f 0x1b040bd81bd064e 0x2b9c38187010e42))) (q (q (w 0x67c4708477164a 0x27541a082d30602 0x18dc01180110a06 0x6400186c0805b) (w 0x8c3808c7f0c7a 0x79416183908007 0xc17182670556 0xe00880210c6e)) (q (w 0x12c4257817b1991 0x2b7430d82950376 0x97400182e50332 0x8c010802d0c6e) (w 0xe00380610022 0x29a00cc0130f39 0x180416583551952 0x33ec28c8b0d0382))))) (q (q (q (q (w 0x5d41a787c911c2 0x136400f80030b0e 0x8c00880170016 0x6400380290c6e) (w 0xe00580570076 0xc010c0130f41 0x8e012800a8007 0xa600480871149)) (q (w 0xac04380251161 0xc5408016804b 0x2a014c00b0052 0x226a012c029004a) (w 0x113402f40238046 0x16a41d4819f0946 0x5c011800b0006 0xbcc030400b8012))) (q (q (w 0x2c011c0070032 0x1de2005c003004a 0x2c43d887f107a 0x9c00480250006) (w 0xec00880030046 0x343d340038082 0x1c4a005c0030f2a 0x4c3d340118586)) (q (w 0x184c5a140238006 0x189465b87fd008e 0x1d8c34d82f10e1e 0x2f64009845f0f36) (w 0x3c00d89d500c2 0x18b400680051052 0x2400180170002 0x94020803a804b)))) (q (q (q (w 0x960108023003e 0x20a4005801d0075 0x1e6a005c0030046 0x2c00b89d501fa) (w 0x240118001012e 0x2e0108025003e 0xf8c1828b2d133d 0x2ffc0bd830f0fd2)) (q (w 0x4b439687e70cc2 0x77c2458011182a 0xc00b800b0af2 0x64000800700c2) (w 0x34017800f0036 0xc002803b0046 0x17ec3d7401d8012 0x440e489ef025a))) (q (q (w 0x267c11d80610916 0x140ef801d07ce 0x6c2bc8019000e 0x8c006802f001e) (w 0x5c000800b0076 0x1d8a001c0090006 0x1894121801500ba 0x4c3cd869d05e2)) (q (w 0x6c00f89d5098e 0x340178003001e 0x401d800b0046 0x208009002e) (w 0x0 0x0 0x0 0x0)))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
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
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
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
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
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
  intro h12 h27 h28 h44 h52 h58 h59 h64 h78 h79 h92 h96 h100 h106 h122 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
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
  have u91 := (R u27 Z1341 27)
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
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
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
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2742652 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4016,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1105 85),(R Z2060 u100 100),(R u57 Z2926 57)⟩,⟨⟨Z178,Z4128,Z178,Z178⟩,Z1319,Z2332,Z3258⟩,⟨(R u92 Z603 92),(R u96 (R u92 Z1644 92) 96),Z2488,Z3524⟩,⟨Z903,(R u101 (R Z1904 u69 69) 101),Z2768,Z3916⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4037,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1144 21),(R (R u106 Z2164 106) u122 122),(R u121 Z3027 121)⟩,⟨⟨Z386,Z4144,Z386,Z386⟩,(R u96 (R u92 Z1439 92) 96),(R Z2379 u78 78),Z3302⟩,⟨Z683,Z1724,(R Z2589 u122 122),Z3641⟩,⟨Z946,(R u101 Z1937 101),Z2802,(R Z3936 u12 12)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4085,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1198,Z2217,(R u57 Z3124 57)⟩,⟨⟨(R u65 Z437 65),Z4160,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1507,(R u79 Z2415 79),Z3325⟩,⟨(R u79 Z775 79),Z1785,Z2641,Z3756⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u101 Z1985 101),Z2839,(R Z3957 u78 78)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4101,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u57 (R u27 Z1239 27) 57),Z2276,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u106 Z505 106),Z1553,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3469⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R (R Z1844 u44 44) u52 52) u164 164),(R Z2698 u100 100),Z3872⟩,⟨(R u85 Z1062 85),Z2024,(R (R (R Z2880 u52 52) u64 64) u184 184),Z3999⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4022 u100 100),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1109 85),(R u57 Z2083 57),(R u121 Z2935 121)⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z4132,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,(R Z1339 u122 122),Z2344,Z3262⟩,⟨Z613,(R u96 (R u92 Z1651 92) 96),Z2537,Z3550⟩,⟨Z924,(R u37 Z1908 37),Z2776,(R Z3921 u12 12)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4042,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1159 85),(R (R u106 Z2169 106) u122 122),(R u121 Z3039 121)⟩,⟨⟨Z403,Z4148,Z403,Z403⟩,(R u21 Z1452 21),Z2387,(R u96 Z3306 96)⟩,⟨Z687,(R Z1737 u42 42),Z2594,Z3649⟩,⟨Z969,(R u101 Z1941 101),Z2811,(R Z3941 u78 78)⟩⟩,⟨⟨⟨Z88,Z4089,Z88,Z88⟩,(R u96 Z1213 96),Z2221,(R u121 Z3138 121)⟩,⟨⟨(R u65 Z449 65),Z4164,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1519,Z2420,Z3352⟩,⟨(R (R (R Z798 u12 12) u15 15) u32 32),Z1809,Z2645,Z3810⟩,⟨(R u92 Z1033 92),(R u101 Z1995 101),Z2849,Z3981⟩⟩,⟨⟨⟨Z141,(R Z4106 u100 100),Z141,Z141⟩,(R u57 (R u27 Z1251 27) 57),(R u37 Z2291 37),(R Z3206 u122 122)⟩,⟨(R u27 Z532 27),(R u96 (R u79 Z1582 79) 96),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3488⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1879 37),(R u37 (R u21 Z2716 21) 37),Z3901⟩,⟨(R u85 Z1069 85),Z2029,(R (R (R Z2885 u52 52) u64 64) u184 184),Z4003⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4027,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1129,(R u121 (R u106 Z2100 106) 121),(R u121 Z2939 121)⟩,⟨⟨(R u79 Z335 79),Z4136,(R u79 Z335 79),(R u79 Z335 79)⟩,(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R Z2354 u42 42),Z3293⟩,⟨(R u79 Z656 79),(R u37 (R u1 Z1672 1) 37),Z2560,Z3602⟩,⟨Z928,(R u37 Z1913 37),Z2791,(R Z3927 u12 12)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4046,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1169 85),Z2185,(R u92 Z3098 92)⟩,⟨⟨(R u1 Z408 1),Z4152,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1475 85),Z2399,(R u96 Z3310 96)⟩,⟨(R Z697 u142 142),Z1765,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3665⟩,⟨Z989,(R u37 Z1960 37),Z2815,(R Z3947 u78 78)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4093,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u96 Z1222 96),(R u106 Z2253 106),Z3158⟩,⟨Z465,(R u96 Z1527 96),(R u79 Z2426 79),Z3412⟩,⟨(R u96 (R u79 Z811 79) 96),(R Z1814 u100 100),Z2677,Z3820⟩,⟨(R u21 Z1045 21),(R u101 Z2000 101),Z2855,Z3989⟩⟩,⟨⟨⟨Z153,(R Z4110 u100 100),Z153,Z153⟩,(R Z1282 u91 91),(R u101 Z2310 101),Z3211⟩,⟨(R u79 Z543 79),(R u96 (R u79 Z1589 79) 96),Z2475,Z3500⟩,⟨Z883,(R u101 Z1890 101),(R u101 (R u85 Z2742 85) 101),Z3908⟩,⟨(R u21 Z1077 21),Z2046,Z2907,Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4031,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1140 21),(R u106 Z2154 106),(R u121 Z2943 121)⟩,⟨⟨Z345,Z4140,Z345,Z345⟩,(R u96 (R u92 Z1432 92) 96),(R u106 Z2366 106),Z3298⟩,⟨Z672,(R u101 (R u65 Z1698 65) 101),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3632⟩,⟨(R u27 Z941 27),(R u101 Z1933 101),Z2796,(R Z3932 u12 12)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4079 u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1182,(R (R (R Z2194 u44 44) u59 59) u171 171),(R u57 Z3111 57)⟩,⟨⟨(R u1 Z420 1),Z4156,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u85 Z1493 85),Z2411,Z3319⟩,⟨(R u79 Z771 79),Z1773,Z2626,Z3703⟩,⟨Z1001,(R u37 Z1971 37),Z2830,(R Z3952 u78 78)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4097,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u96 Z1226 96),(R u106 Z2262 106),Z3178⟩,⟨(R u106 Z489 106),(R u96 Z1539 96),Z2435,Z3425⟩,⟨Z821,Z1831,Z2686,Z3825⟩,⟨(R u21 Z1057 21),Z2017,Z2862,(R Z3993 u100 100)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4124,(R Z162 u12 12),(R Z162 u12 12)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u101 Z2320 101),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z556 79),(R u96 (R u92 Z1637 92) 96),Z2484,Z3517⟩,⟨Z898,(R u101 Z1895 101),Z2764,Z3912⟩,⟨(R u21 Z1083 21),Z2053,Z2911,Z4012⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4017,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1106 85),Z2064,(R u57 Z2927 57)⟩,⟨⟨Z184,Z4129,Z184,Z184⟩,(R u92 Z1325 92),Z2333,Z3259⟩,⟨(R u92 Z605 92),(R u96 (R u92 Z1645 92) 96),(R u57 Z2490 57),Z3525⟩,⟨Z906,Z1905,Z2769,Z3917⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4038 u100 100),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1154 u151 151),(R (R u106 Z2166 106) u122 122),(R u121 Z3028 121)⟩,⟨⟨Z400,Z4145,Z400,Z400⟩,(R u92 Z1440 92),Z2382,(R u96 Z3303 96)⟩,⟨Z684,Z1725,(R Z2591 u122 122),Z3642⟩,⟨(R u27 Z954 27),(R u101 Z1938 101),Z2803,(R Z3937 u12 12)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4086,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1201,Z2218,Z3129⟩,⟨⟨(R u65 Z440 65),Z4161,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1510,Z2416,Z3327⟩,⟨(R u79 Z776 79),Z1788,Z2642,Z3769⟩,⟨(R u92 Z1023 92),(R u101 Z1986 101),Z2840,(R Z3958 u78 78)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4102,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u57 Z1242 57),(R u37 Z2278 37),Z3192⟩,⟨(R Z506 u78 78),(R u27 Z1566 27),(R (R Z2457 u44 44) u176 176),Z3470⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1873 37),(R Z2699 u100 100),(R Z3895 u12 12)⟩,⟨(R u85 Z1064 85),Z2025,(R (R (R Z2881 u52 52) u64 64) u184 184),Z4000⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4024,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u85 Z1110 85),(R Z2086 u42 42),(R u121 Z2936 121)⟩,⟨⟨(R u79 Z331 79),Z4133,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u27 Z1353 27),Z2345,Z3263⟩,⟨Z618,(R u96 Z1656 96),Z2541,Z3598⟩,⟨Z925,(R u37 Z1910 37),Z2777,(R Z3922 u12 12)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4043,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1166 85),Z2170,(R Z3050 u91 91)⟩,⟨⟨Z404,Z4149,Z404,Z404⟩,(R u21 Z1461 21),Z2388,Z3307⟩,⟨Z690,(R u106 Z1755 106),Z2607,Z3651⟩,⟨Z972,Z1957,Z2812,(R Z3942 u78 78)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4090,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u96 Z1216 96),Z2222,(R u121 Z3143 121)⟩,⟨⟨(R u65 Z450 65),Z4165,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1520,(R u79 Z2421 79),Z3359⟩,⟨(R u79 Z808 79),Z1810,Z2646,Z3816⟩,⟨(R u92 Z1035 92),(R u101 Z1996 101),Z2850,Z3982⟩⟩,⟨⟨⟨Z147,(R Z4107 u100 100),Z147,Z147⟩,(R u121 Z1268 121),(R Z2299 u173 173),(R Z3207 u122 122)⟩,⟨(R (R Z534 u12 12) u15 15),(R u96 Z1583 96),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3489⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1885 37),(R u37 (R u21 Z2719 21) 37),Z3904⟩,⟨(R u85 Z1073 85),Z2030,Z2888,Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4028,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1130 21),(R u121 Z2102 121),(R u121 Z2940 121)⟩,⟨⟨Z336,Z4137,Z336,Z336⟩,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R u106 Z2356 106),(R u96 Z3294 96)⟩,⟨(R u79 Z657 79),(R u37 (R u1 Z1677 1) 37),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3608⟩,⟨Z930,(R u37 Z1915 37),Z2792,(R (R Z3928 u12 12) u100 100)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4047,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1170 85),Z2188,(R Z3099 u122 122)⟩,⟨⟨(R u1 Z411 1),Z4153,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u85 Z1481 85),(R Z2406 u15 15),Z3311⟩,⟨(R u79 Z755 79),Z1770,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3666⟩,⟨Z990,(R u37 Z1961 37),Z2823,(R Z3948 u78 78)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4094,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u96 Z1223 96),Z2255,Z3166⟩,⟨Z476,(R u96 Z1530 96),(R u79 Z2427 79),Z3415⟩,⟨(R u79 Z812 79),Z1819,Z2678,Z3821⟩,⟨(R u21 Z1046 21),Z2009,Z2856,Z3990⟩⟩,⟨⟨⟨Z154,(R Z4111 u100 100),Z154,Z154⟩,Z1288,(R u101 Z2311 101),Z3225⟩,⟨(R u79 Z545 79),(R u79 Z1595 79),Z2476,Z3501⟩,⟨Z894,(R u101 Z1891 101),(R u101 (R u85 Z2745 85) 101),Z3909⟩,⟨(R u21 Z1078 21),Z2047,Z2908,Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4032,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1141 21),(R u106 Z2156 106),(R u121 Z2944 121)⟩,⟨⟨(R u79 Z346 79),Z4141,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u96 (R u92 Z1433 92) 96),(R u106 Z2367 106),(R u96 Z3299 96)⟩,⟨Z674,(R u101 (R u65 Z1703 65) 101),Z2579,Z3633⟩,⟨Z943,(R u101 Z1934 101),Z2797,(R Z3933 u12 12)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4080 u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1189,(R (R (R Z2195 u44 44) u59 59) u171 171),(R u57 Z3112 57)⟩,⟨⟨(R u1 Z421 1),Z4157,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1496,(R u79 Z2412 79),Z3321⟩,⟨(R u79 Z772 79),Z1774,Z2630,Z3742⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u37 Z1972 37),Z2832,(R Z3953 u78 78)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4098,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u96 Z1228 96),(R u106 Z2265 106),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u106 Z495 106),(R u96 Z1541 96),Z2437,Z3427⟩,⟨(R u96 Z822 96),(R (R (R Z1839 u44 44) u52 52) u164 164),Z2691,Z3854⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2019,Z2863,(R Z3994 u100 100)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4125,(R Z163 u12 12),(R Z163 u12 12)⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u101 Z2322 101),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R Z562 u91 91),(R u96 (R u92 Z1638 92) 96),Z2485,Z3519⟩,⟨Z899,(R u101 Z1896 101),Z2765,Z3913⟩,⟨(R u21 Z1085 21),Z2057,(R u57 Z2923 57),Z4013⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4020,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u85 Z1107 85),(R u57 Z2076 57),(R u57 Z2928 57)⟩,⟨⟨(R Z190 u100 100),Z4130,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u92 Z1326 92),Z2339,Z3260⟩,⟨(R u92 Z607 92),(R u96 (R u92 Z1649 92) 96),Z2511,Z3545⟩,⟨Z908,(R u37 Z1906 37),Z2770,(R (R Z3918 u12 12) u78 78)⟩⟩,⟨⟨⟨Z35,Z4040,Z35,Z35⟩,(R u85 Z1156 85),(R (R u106 Z2167 106) u122 122),(R u121 Z3036 121)⟩,⟨⟨Z401,Z4146,Z401,Z401⟩,(R u92 (R Z1444 u91 91) 92),Z2383,Z3304⟩,⟨Z685,Z1728,(R Z2592 u122 122),Z3644⟩,⟨(R u27 Z956 27),(R u101 Z1939 101),Z2804,(R Z3938 u12 12)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4087,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1203 u32 32),Z2219,(R u121 Z3132 121)⟩,⟨⟨(R u65 Z443 65),Z4162,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1517,(R u79 Z2417 79),Z3328⟩,⟨Z777,Z1791,Z2643,Z3773⟩,⟨(R u92 Z1024 92),(R u101 Z1987 101),Z2841,(R Z3959 u78 78)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4104 u100 100),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u57 Z1245 57),(R u37 Z2281 37),Z3204⟩,⟨Z512,(R u27 Z1571 27),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3471⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1874 37),Z2700,Z3899⟩,⟨(R u85 Z1065 85),Z2026,(R (R Z2882 u52 52) u184 184),Z4001⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4025,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u85 Z1111 85),(R u121 (R u106 Z2093 106) 121),(R u121 Z2937 121)⟩,⟨⟨Z332,Z4134,Z332,Z332⟩,(R u27 Z1358 27),Z2349,Z3291⟩,⟨Z624,Z1659,Z2548,Z3599⟩,⟨Z926,(R u37 Z1911 37),Z2778,(R Z3923 u12 12)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4044,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u85 Z1167 85),Z2181,Z3052⟩,⟨⟨Z405,Z4150,Z405,Z405⟩,(R u21 Z1462 21),Z2390,(R u96 Z3308 96)⟩,⟨(R Z695 u142 142),(R u106 Z1758 106),Z2610,Z3661⟩,⟨Z981,Z1958,Z2813,(R Z3943 u78 78)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4091,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u96 Z1217 96),(R u106 Z2250 106),(R u121 Z3144 121)⟩,⟨⟨Z455,Z4166,Z455,Z455⟩,(R Z1521 u32 32),(R u79 Z2424 79),Z3372⟩,⟨(R u96 (R u79 Z809 79) 96),Z1811,Z2674,Z3817⟩,⟨Z1038,(R u101 Z1997 101),Z2851,Z3983⟩⟩,⟨⟨⟨Z148,(R Z4108 u100 100),Z148,Z148⟩,(R u121 Z1271 121),(R u101 Z2304 101),(R Z3209 u122 122)⟩,⟨(R u79 Z539 79),(R u96 (R u79 Z1587 79) 96),Z2466,Z3491⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 (R Z1888 u5 5) 37),(R u37 (R u21 Z2720 21) 37),Z3905⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2031,Z2901,Z4005⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4029,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1131 21),(R u121 Z2106 121),(R u121 Z2941 121)⟩,⟨⟨(R u79 Z343 79),Z4138,(R u79 Z343 79),(R u79 Z343 79)⟩,(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),Z2358,Z3295⟩,⟨(R u79 Z660 79),(R u37 (R u1 Z1678 1) 37),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3610⟩,⟨Z932,(R Z1931 u166 166),Z2793,(R Z3930 u12 12)⟩⟩,⟨⟨⟨(R Z61 u130 130),Z4048,(R Z61 u130 130),(R Z61 u130 130)⟩,(R u85 Z1171 85),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3105⟩,⟨⟨(R u1 Z414 1),Z4154,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u85 Z1487 85),(R Z2408 u15 15),Z3317⟩,⟨(R u79 Z756 79),Z1771,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3668⟩,⟨Z992,(R u37 Z1969 37),Z2824,(R (R Z3949 u78 78) u100 100)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4095,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1224,Z2256,Z3167⟩,⟨(R (R Z481 u12 12) u42 42),Z1533,(R u79 Z2428 79),Z3417⟩,⟨(R u96 (R u79 Z813 79) 96),Z1822,Z2680,Z3823⟩,⟨(R u21 Z1052 21),Z2011,Z2858,Z3991⟩⟩,⟨⟨⟨Z157,(R Z4112 u100 100),Z157,Z157⟩,Z1294,(R u101 Z2316 101),Z3227⟩,⟨Z547,(R u79 Z1599 79),Z2482,Z3505⟩,⟨Z896,(R u101 Z1892 101),(R u101 (R u85 Z2746 85) 101),Z3910⟩,⟨(R u21 Z1080 21),Z2051,Z2909,Z4009⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4033,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1142 21),(R u106 Z2158 106),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R Z349 u69 69),Z4142,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u96 (R u92 Z1437 92) 96),Z2369,(R u96 Z3300 96)⟩,⟨Z677,(R u101 (R u65 Z1704 65) 101),Z2586,Z3635⟩,⟨(R u27 Z944 27),(R u101 Z1935 101),Z2798,(R Z3934 u12 12)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4083,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1192,Z2201,(R u57 Z3117 57)⟩,⟨⟨(R Z429 u137 137),Z4158,(R Z429 u137 137),(R Z429 u137 137)⟩,Z1500,Z2413,Z3322⟩,⟨(R u79 Z773 79),Z1775,Z2636,Z3746⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u37 Z1974 37),Z2837,(R Z3954 u78 78)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4099,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1231,Z2268,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u106 Z500 106),Z1544,Z2439,Z3446⟩,⟨(R u96 Z823 96),(R (R (R Z1842 u44 44) u52 52) u164 164),(R Z2696 u100 100),Z3866⟩,⟨(R u85 Z1060 85),Z2022,Z2869,Z3997⟩⟩,⟨⟨⟨Z172,Z4126,Z172,Z172⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2325,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u92 Z599 92),(R u96 (R u92 Z1639 92) 96),Z2486,Z3521⟩,⟨Z900,(R u101 Z1898 101),Z2766,Z3914⟩,⟨(R u21 Z1086 21),(R Z2058 u100 100),(R u57 Z2924 57),Z4014⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4021,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u85 Z1108 85),(R u57 Z2080 57),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R Z270 u5 5),Z4131,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u92 Z1328 92),Z2343,Z3261⟩,⟨(R u92 Z611 92),(R u96 (R u92 Z1650 92) 96),(R u121 Z2516 121),Z3546⟩,⟨Z922,(R u37 Z1907 37),Z2771,(R Z3920 u12 12)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4041,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1158 85),(R (R u106 Z2168 106) u122 122),(R u121 Z3037 121)⟩,⟨⟨Z402,Z4147,Z402,Z402⟩,(R u21 Z1449 21),Z2385,(R u96 Z3305 96)⟩,⟨Z686,(R Z1734 u42 42),(R Z2593 u122 122),Z3645⟩,⟨Z959,(R u101 Z1940 101),Z2806,(R Z3939 u12 12)⟩⟩,⟨⟨⟨Z87,Z4088,Z87,Z87⟩,(R Z1206 u32 32),Z2220,(R u121 Z3137 121)⟩,⟨⟨(R u65 Z446 65),Z4163,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1518,(R u79 Z2418 79),Z3351⟩,⟨Z792,Z1808,Z2644,Z3774⟩,⟨(R u92 Z1030 92),(R u101 Z1988 101),Z2842,(R Z3960 u78 78)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4105 u100 100),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u57 (R u27 Z1248 27) 57),(R u37 Z2290 37),(R Z3205 u122 122)⟩,⟨(R u27 Z528 27),(R (R Z1577 u15 15) u32 32),(R (R Z2459 u64 64) u176 176),Z3473⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1878 37),(R u37 (R u21 Z2710 21) 37),Z3900⟩,⟨(R u85 Z1066 85),Z2028,(R (R (R Z2884 u52 52) u64 64) u184 184),Z4002⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4026,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1112 85),(R u121 (R u106 Z2096 106) 121),(R u121 Z2938 121)⟩,⟨⟨(R u79 Z334 79),Z4135,(R u79 Z334 79),(R u79 Z334 79)⟩,(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R Z2351 u42 42),Z3292⟩,⟨(R (R Z644 u5 5) u15 15),(R u37 (R u1 Z1666 1) 37),Z2551,Z3601⟩,⟨Z927,(R u37 Z1912 37),Z2790,(R Z3926 u12 12)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4045,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1168 85),Z2183,(R u92 Z3097 92)⟩,⟨⟨Z406,Z4151,Z406,Z406⟩,(R Z1470 u157 157),Z2394,(R u96 Z3309 96)⟩,⟨(R Z696 u142 142),(R Z1761 u100 100),Z2613,Z3663⟩,⟨(R Z983 u91 91),(R u37 Z1959 37),Z2814,(R Z3944 u78 78)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4092,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u96 Z1219 96),(R u106 Z2252 106),Z3155⟩,⟨⟨Z459,Z4167,Z459,Z459⟩,(R Z1524 u32 32),Z2425,Z3380⟩,⟨(R u79 Z810 79),(R Z1813 u100 100),Z2675,Z3818⟩,⟨(R u21 Z1044 21),(R u101 Z1998 101),Z2852,Z3984⟩⟩,⟨⟨⟨Z151,(R Z4109 u100 100),Z151,Z151⟩,(R u121 Z1280 121),(R u101 Z2307 101),(R Z3210 u122 122)⟩,⟨Z542,(R u96 Z1588 96),Z2472,Z3495⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1889 101),(R u101 (R u85 Z2736 85) 101),(R Z3906 u100 100)⟩,⟨Z1076,Z2045,Z2906,Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4030,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1133 21),(R u106 Z2144 106),(R u121 Z2942 121)⟩,⟨⟨(R u79 Z344 79),Z4139,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u96 (R u92 Z1431 92) 96),(R u106 Z2361 106),(R u96 Z3297 96)⟩,⟨(R (R Z669 u69 69) u78 78),(R u101 (R u65 Z1692 65) 101),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3613⟩,⟨Z936,(R u101 Z1932 101),Z2794,(R Z3931 u12 12)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4049,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1180,(R (R (R Z2193 u44 44) u59 59) u171 171),(R u57 Z3106 57)⟩,⟨⟨(R u1 Z415 1),Z4155,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u85 Z1490 85),Z2409,Z3318⟩,⟨(R u79 Z765 79),Z1772,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3670⟩,⟨Z995,(R u37 Z1970 37),Z2829,(R Z3951 u78 78)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4096,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u96 Z1225 96),(R u106 Z2261 106),Z3168⟩,⟨(R (R Z483 u12 12) u42 42),(R u96 Z1537 96),Z2429,Z3424⟩,⟨(R u96 Z820 96),Z1825,Z2684,Z3824⟩,⟨(R u21 Z1053 21),Z2016,Z2859,Z3992⟩⟩,⟨⟨⟨Z160,(R Z4113 u100 100),Z160,Z160⟩,Z1305,(R u101 Z2317 101),Z3231⟩,⟨(R u79 Z551 79),(R u96 (R u92 Z1633 92) 96),Z2483,Z3506⟩,⟨Z897,(R u101 Z1894 101),Z2753,Z3911⟩,⟨(R u21 Z1081 21),Z2052,Z2910,Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4036,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1143 21),(R u106 Z2161 106),(R u121 Z3026 121)⟩,⟨⟨Z370,Z4143,Z370,Z370⟩,(R u96 (R u92 Z1438 92) 96),(R u106 Z2372 106),Z3301⟩,⟨Z678,Z1712,(R Z2588 u122 122),Z3639⟩,⟨(R u27 Z945 27),(R u101 Z1936 101),Z2799,(R Z3935 u12 12)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4084,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1195,Z2213,(R u57 Z3118 57)⟩,⟨⟨(R u65 Z434 65),Z4159,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1506,Z2414,Z3323⟩,⟨(R u79 Z774 79),Z1782,Z2639,Z3752⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R Z1983 u167 167),Z2838,(R Z3956 u78 78)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4100,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1235,(R Z2274 u100 100),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u106 Z501 106),(R Z1551 u78 78),Z2444,Z3449⟩,⟨Z830,(R (R (R Z1843 u44 44) u52 52) u164 164),(R Z2697 u100 100),Z3868⟩,⟨(R u85 Z1061 85),Z2023,Z2875,Z3998⟩⟩,⟨⟨⟨Z175,Z4127,Z175,Z175⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2329,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u92 Z601 92),(R u96 (R u92 Z1643 92) 96),Z2487,Z3522⟩,⟨Z901,(R u101 Z1901 101),Z2767,Z3915⟩,⟨(R u85 Z1103 85),(R Z2059 u100 100),(R u57 Z2925 57),Z4015⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
