import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s2733475 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 12214255651) (lf 57349) (lf 57349)) (lf 106113677861009) (lf 1630279) (lf 15906709713)) (node (node (lf 92919001325701) (lf 15435874371) (lf 92919001325701) (lf 92919001325701)) (lf 8560118009301034123400) (lf 16040845519) (lf 3326223)) (node (lf 10182836931262867980292) (lf 11879653521) (lf 139103053766813) (lf 3547567)) (node (lf 10404369013426366930962) (lf 35738356244535) (lf 61029942616135) (lf 83572547584016))) (node (node (node (lf 2483134469) (lf 13087604776) (lf 2483134469) (lf 2483134469)) (lf 99517145063557) (lf 5436399625) (lf 991333)) (node (node (lf 774704907479523460) (lf 14362280022) (lf 774704907479523460) (lf 774704907479523460)) (lf 15906250925) (lf 1008921229322190992) (lf 3375389)) (node (lf 6641530511650192507012) (lf 1499191) (lf 53332690001999) (lf 3342667)) (node (lf 51131384569883) (lf 140200686117051) (lf 8121032807) (lf 86871619387416))) (node (node (node (lf 2617319431) (lf 126455917625396) (lf 2617319431) (lf 2617319431)) (lf 88858040197222780681601030) (lf 1053962173398220994) (lf 16980590828)) (node (node (lf 1187857) (lf 15435915366) (lf 1187857) (lf 1187857)) (lf 11879702695) (lf 1540282755446259734) (lf 3424553)) (node (lf 100615582834835) (lf 101717107974297) (lf 140202699612375) (lf 3514795)) (node (lf 990879889489084556) (lf 9371810785588751483038) (lf 1958123) (lf 139648178307096))) (node (node (node (lf 22541666164743) (lf 12885450816) (lf 22541666164743) (lf 22541666164743)) (lf 26940786663433) (lf 8707854109071898083468) (lf 3187075)) (node (lf 1812127763) (lf 11215841098488869093392) (lf 14967070875) (lf 3391797)) (node (lf 1253401) (lf 12550824091) (lf 193520556802128) (lf 3424633)) (node (lf 8191210140627843072142) (lf 1597507) (lf 69826438291503) (lf 92369580261406)))) (node (node (node (node (lf 1106053) (lf 14362001443) (lf 1106053) (lf 1106053)) (lf 8265006124671624773784) (lf 6912794631) (lf 1071986469257216176)) (node (node (lf 756688309946753158) (lf 1597547) (lf 756688309946753158) (lf 756688309946753158)) (lf 1433773) (lf 6510223439) (lf 3227925)) (node (lf 10537312403) (lf 12148170899) (lf 139103322218701) (lf 3342661)) (node (lf 120407194837147) (lf 35738356211743) (lf 1612345848116068390) (lf 92368640737296))) (node (node (node (lf 9463472261) (lf 126455112319016) (lf 9463472261) (lf 9463472261)) (lf 125906229502117) (lf 1477237857080344584) (lf 827445)) (node (node (lf 1171471) (lf 126458870415456) (lf 1171471) (lf 1171471)) (lf 1062946280693858444) (lf 14698602707) (lf 3359007)) (node (lf 47830433718291) (lf 170427993604118) (lf 53332689936415) (lf 3473751)) (node (lf 10478164980977407000588) (lf 106115691307167) (lf 66527500738601) (lf 100065759117336))) (node (node (node (lf 4764917767) (lf 139650057355316) (lf 4764917767) (lf 4764917767)) (lf 127005338443943) (lf 7315529805) (lf 2089087)) (node (node (lf 10035389090457605750796) (lf 983147) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 11745419407) (lf 14430036119) (lf 3162411)) (node (lf 118208171548823) (lf 106115288703145) (lf 122609976598687) (lf 3457383)) (node (lf 10551960965571011592206) (lf 175926223028284) (lf 13429720636300764741676) (lf 100066027552796))) (node (node (node (lf 22541666164741) (lf 125357211287616) (lf 22541666164741) (lf 22541666164741)) (lf 10920940892388331913224) (lf 7449747535) (lf 3260675)) (node (lf 10403111059) (lf 11879702697) (lf 68725987057755) (lf 3424567)) (node (lf 1261021641035644936) (lf 35738222026781) (lf 15504023779) (lf 3539321)) (node (lf 106113677910173) (lf 1630403) (lf 16040911055) (lf 10603749406)))) (node (node (node (node (lf 1597575) (lf 1925155) (lf 1597575) (lf 1597575)) (lf 1351717) (lf 118211393151111) (lf 2056419)) (node (node (lf 9887797121270329483268) (lf 16913031292) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 128655344124076) (lf 12396644407632502292496) (lf 3375385)) (node (lf 10537345173) (lf 1482805) (lf 14832738461) (lf 3457353)) (node (lf 120407194820755) (lf 69823350956063) (lf 1071984270166999206) (lf 13087408144))) (node (node (node (lf 11074117765) (lf 139649252048936) (lf 11074117765) (lf 11074117765)) (lf 1026919682631049348) (lf 12175328519692063703106) (lf 16980598971)) (node (node (lf 113809185431687) (lf 138553498501216) (lf 113809185431687) (lf 113809185431687)) (lf 3288719375) (lf 1810581) (lf 3309861)) (node (lf 30238247673863) (lf 105015642742935) (lf 69825364418591) (lf 3178845)) (node (lf 121506840682651) (lf 140200551866551) (lf 15638257893) (lf 117657945423896))) (node (node (node (lf 11208351879) (lf 117659958689846) (lf 11208351879) (lf 11208351879)) (lf 100617059360903) (lf 14832771277) (lf 210015244501054)) (node (node (lf 7674566190327676371080) (lf 17046683755) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 16040452239) (lf 1761433) (lf 3309867)) (node (lf 100615985488019) (lf 864792845495992488) (lf 8265145767599913156766) (lf 3309933)) (node (lf 122606352326811) (lf 106115691389089) (lf 16980484301) (lf 117658213859356))) (node (node (node (lf 1677860873) (lf 138551351017536) (lf 1677860873) (lf 1677860873)) (lf 101716705222823) (lf 7449862223) (lf 3449251)) (node (lf 15944596496403) (lf 106114751766697) (lf 53332555702301) (lf 3277117)) (node (lf 12416393367) (lf 35738221977629) (lf 128108474179749) (lf 3391869)) (node (lf 106113677910161) (lf 6778626117) (lf 16040714415) (lf 125354929586206)))) (node (node (node (node (lf 872488965) (lf 98967321215016) (lf 872488965) (lf 872488965)) (lf 88255274414894044026257412) (lf 963883583311200390) (lf 1859763)) (node (node (lf 112710479126669) (lf 125358687682646) (lf 112710479126669) (lf 112710479126669)) (lf 3288702989) (lf 15101206733) (lf 3490073)) (node (lf 99516339626117) (lf 101167217918100) (lf 1826911) (lf 3195211)) (node (lf 981886983818403986) (lf 69823216672799) (lf 1908841) (lf 9664659472))) (node (node (node (lf 7231862348606289805445) (lf 13087703092) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 56628540153895) (lf 1695939) (lf 2072701)) (node (node (lf 96217938911367) (lf 15772450916) (lf 96217938911367) (lf 96217938911367)) (lf 4228243471) (lf 1761367) (lf 3309863)) (node (lf 47832447049751) (lf 855785096552431766) (lf 140202833862871) (lf 3375457)) (node (lf 121506840682637) (lf 140200551833759) (lf 128108541542568) (lf 10201423896))) (node (node (node (lf 13356032135) (lf 12214689846) (lf 13356032135) (lf 13356032135)) (lf 819750800968704134) (lf 13758931085) (lf 140204511576254)) (node (node (lf 7674638256168252833928) (lf 139654889193596) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 35737416622097) (lf 6376104027) (lf 3211569)) (node (lf 118208171532423) (lf 4228358203) (lf 1585320401457348688) (lf 3342703)) (node (lf 7010483411371519295630) (lf 106115624272032) (lf 130307497500845) (lf 10469965852))) (node (node (node (lf 92918464454791) (lf 15033172035) (lf 92918464454791) (lf 92918464454791)) (lf 6789194545579406164104) (lf 14027448463) (lf 3383707)) (node (lf 29138736029701) (lf 12953460909) (lf 15101305051) (lf 3440961)) (node (lf 6789122479188201341064) (lf 68723839311901) (lf 1044961022799544484) (lf 3383707)) (node (lf 106113677893785) (lf 15369609413) (lf 140203773255855) (lf 138549069316126))))) (node (node (node (node (node (lf 548869) (lf 12885426211) (lf 548869) (lf 548869)) (lf 123708011454617) (lf 5839118407) (lf 15906709681)) (node (node (lf 92919001391241) (lf 15436636262) (lf 92919001391241) (lf 92919001391241)) (lf 8560118009301034107016) (lf 14966972559) (lf 3440913)) (node (lf 99516071190675) (lf 12953460881) (lf 15101305037) (lf 3178821)) (node (lf 10404369013426501148690) (lf 35738356244511) (lf 61029808136231) (lf 85771570872336))) (node (node (node (lf 2483200005) (lf 117659019165736) (lf 2483200005) (lf 2483200005)) (lf 125906229469349) (lf 7047094281) (lf 991285)) (node (node (lf 918820095555379332) (lf 138552827412566) (lf 918820095555379332) (lf 918820095555379332)) (lf 11611185293) (lf 1761491) (lf 3391773)) (node (lf 1237015) (lf 34638307581975) (lf 69825498701911) (lf 3178833)) (node (lf 51131384569877) (lf 106115691372719) (lf 66527500754985) (lf 10200834072))) (node (node (node (lf 4764803079) (lf 12080472116) (lf 4764803079) (lf 4764803079)) (lf 88859811084653856798556166) (lf 1679437) (lf 16980590812)) (node (node (lf 44533509398537) (lf 15436021862) (lf 44533509398537) (lf 44533509398537)) (lf 12819243183) (lf 1540282755446259734) (lf 3457321)) (node (lf 118207768879251) (lf 106115288719529) (lf 122610245099679) (lf 3539297)) (node (lf 990878240020267148) (lf 9371806279240076607646) (lf 1925347) (lf 86871887822876))) (node (node (node (lf 1677795335) (lf 13087801408) (lf 1677795335) (lf 1677795335)) (lf 10920940892388331929636) (lf 1695823) (lf 3195139)) (node (lf 10134659219) (lf 11215908654132681342992) (lf 16846119067) (lf 3424565)) (node (lf 13745439023113) (lf 16845856923) (lf 15101321377) (lf 3449251)) (node (lf 8191210140077751713934) (lf 565315) (lf 13503516619794991923246) (lf 98966650126366)))) (node (node (node (node (lf 1204357) (lf 15033172003) (lf 1204357) (lf 1204357)) (lf 8265006124671490523280) (lf 56630687883271) (lf 130857723101360)) (node (node (lf 756688309946753156) (lf 983107) (lf 756688309946753156) (lf 756688309946753156)) (lf 1532077) (lf 6510223437) (lf 3277077)) (node (lf 12147925139) (lf 12550856883) (lf 123709890863261) (lf 3227975)) (node (lf 102814874558611) (lf 69823350956087) (lf 13208364209916567142438) (lf 98965710602256))) (node (node (node (lf 10000343173) (lf 11275165736) (lf 10000343173) (lf 10000343173)) (lf 125906229436549) (lf 1477237857751449608) (lf 25233924200)) (node (node (lf 9961593105863934074886) (lf 15033262176) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 1433647) (lf 14430134419) (lf 3490079)) (node (lf 17044108140551) (lf 1396149973036613654) (lf 69825498701855) (lf 3490135)) (node (lf 10478164998020038606868) (lf 140200686117039) (lf 7047258153) (lf 105563317338136))) (node (node (node (lf 10134560903) (lf 105565330604086) (lf 10134560903) (lf 10134560903)) (lf 100616656707719) (lf 6241755205) (lf 69826438225983)) (node (node (lf 10035389090457605734408) (lf 1925240) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 16040452263) (lf 122609976533143) (lf 3195179)) (node (lf 100615582834823) (lf 106115288703129) (lf 140202699579551) (lf 3539303)) (node (lf 10551960982613777399830) (lf 1441187619047702576) (lf 16980484325) (lf 105563585773596))) (node (node (node (lf 1677795333) (lf 126456722931776) (lf 1677795333) (lf 1677795333)) (lf 97318121824421) (lf 5436465167) (lf 3293443)) (node (lf 12013756563) (lf 106114751783057) (lf 53332555816989) (lf 3473719)) (node (lf 153933305790472) (lf 68723839311931) (lf 1053968771944571074) (lf 3187075)) (node (lf 123705863954589) (lf 1728707) (lf 16040911023) (lf 13087522846)))) (node (node (node (node (lf 1597587) (lf 983075) (lf 1597587) (lf 1597587)) (lf 55528357437477) (lf 127007486173319) (lf 2056403)) (node (node (lf 86321394720901) (lf 17046683715) (lf 86321394720901) (lf 86321394720901)) (lf 1417261) (lf 15101206735) (lf 3408153)) (node (lf 99516071190661) (lf 1387141674136010772) (lf 16980353181) (lf 3490121)) (node (lf 120409073901723) (lf 69823216705591) (lf 1044962122311188646) (lf 117657408552976))) (node (node (node (lf 13221601413) (lf 100067638165556) (lf 13221601413) (lf 13221601413)) (lf 1368103) (lf 1695949) (lf 17114816731)) (node (node (lf 96217938927759) (lf 139653010145376) (lf 96217938927759) (lf 96217938927759)) (lf 7449485359) (lf 1613973) (lf 3326245)) (node (lf 47830433718279) (lf 855785096552530086) (lf 105785658223678075989245982) (lf 3277149)) (node (lf 86322065875085) (lf 140200551866527) (lf 128108608659625) (lf 123155503644696))) (node (node (node (lf 13355835527) (lf 123157516910646) (lf 13355835527) (lf 13355835527)) (lf 127005875364007) (lf 15906513101) (lf 1720444884026638398)) (node (node (lf 7674638247921714299016) (lf 17047576702) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 8781505959783715618958) (lf 1843353) (lf 3326251)) (node (lf 118208171532435) (lf 833265998702641304) (lf 9371954918371161129118) (lf 3211631)) (node (lf 105014032031887) (lf 106115691323553) (lf 16980484269) (lf 123155772080156))) (node (node (node (lf 2751602697) (lf 139650862661696) (lf 2751602697) (lf 2751602697)) (lf 97318121808009) (lf 14027448519) (lf 3482023)) (node (lf 29138736029715) (lf 97318390276241) (lf 68725987057693) (lf 3350935)) (node (lf 10805780617) (lf 68723839311925) (lf 130307497435301) (lf 3416479)) (node (lf 123705863954577) (lf 5167947781) (lf 140203773452495) (lf 126454441230366)))) (node (node (node (node (lf 1409359877) (lf 100066832859176) (lf 1409359877) (lf 1409359877)) (lf 99517413531813) (lf 1035941177349128326) (lf 1728691)) (node (node (lf 112711552868493) (lf 126458199326806) (lf 112711552868493) (lf 112711552868493)) (lf 7315267629) (lf 123709085556881) (lf 3522841)) (node (lf 10537312389) (lf 828761849185206420) (lf 53332690034775) (lf 3244363)) (node (lf 981886983952621714) (lf 69823216607263) (lf 66527500755045) (lf 138548129792016))) (node (node (node (lf 1105927) (lf 117659824472116) (lf 1105927) (lf 1105927)) (lf 56627600613383) (lf 1794255) (lf 8389369917)) (node (node (lf 113810124955783) (lf 15301804132) (lf 113810124955783) (lf 113810124955783)) (lf 7449600047) (lf 188022797295686) (lf 3326247)) (node (lf 47832446984199) (lf 855784546461073558) (lf 140202833862863) (lf 3440993)) (node (lf 720662262378037388) (lf 140200551768223) (lf 893035) (lf 15771828248))) (node (node (node (lf 7305658333200028598407) (lf 12214796342) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1035923583082487942) (lf 15906611405) (lf 140203706269886)) (node (lf 1204243) (lf 35737416605737) (lf 1558297154291458074) (lf 3309873)) (node (lf 118209782210711) (lf 4094124059) (lf 1585320401457348688) (lf 3482023)) (node (lf 8191075032088930599054) (lf 106115624206496) (lf 9298226494919463764140) (lf 138548935098396))) (node (node (node (lf 92919001325703) (lf 15033983072) (lf 92919001325703) (lf 92919001325703)) (lf 8560118009301034123428) (lf 14966972615) (lf 3293453)) (node (lf 29139004465157) (lf 11879686289) (lf 139103322218715) (lf 3473729)) (node (lf 1269787) (lf 33538661785629) (lf 1062975421309026468) (lf 3441023)) (node (lf 106113677893777) (lf 13758931077) (lf 9372022478413690945710) (lf 139648580960286))))) (node (node (node (node (node (lf 548883) (lf 548899) (lf 548883) (lf 548883)) (lf 123708011454609) (lf 6912925767) (lf 130857723298000)) (node (node (lf 684626317392527492) (lf 876611) (lf 684626317392527492) (lf 684626317392527492)) (lf 385069) (lf 16040714383) (lf 3522833)) (node (lf 10268876947) (lf 12282405043) (lf 16980386013) (lf 3227973)) (node (lf 87421711769747) (lf 69823350956091) (lf 1612349146718330950) (lf 86871082516496))) (node (node (node (lf 4630683653) (lf 123156577386536) (lf 4630683653) (lf 4630683653)) (lf 125905424130181) (lf 1477237857751449668) (lf 1024101)) (node (node (lf 918828891648401540) (lf 139652339056726) (lf 918828891648401540) (lf 918828891648401540)) (lf 15906218149) (lf 1794259) (lf 3440925)) (node (lf 17044108140563) (lf 170428463505446) (lf 53332690001951) (lf 3359063)) (node (lf 51131384569869) (lf 106115691372703) (lf 7047274537) (lf 92369177608216))) (node (node (node (lf 4764852231) (lf 12080578612) (lf 4764852231) (lf 4764852231)) (lf 100617059377319) (lf 5436448837) (lf 139105000063196)) (node (node (lf 10035244958226898321416) (lf 138553901154406) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 16040468655) (lf 14967038151) (lf 3506473)) (node (lf 87421443301511) (lf 106115288719513) (lf 140202699612319) (lf 3359079)) (node (lf 990879889489035404) (lf 1581121) (lf 2056427) (lf 92369446043676))) (node (node (node (lf 2751537159) (lf 117660629778496) (lf 2751537159) (lf 2751537159)) (lf 10920940888539839889416) (lf 5436465223) (lf 3227907)) (node (lf 10403094675) (lf 106114751783081) (lf 9224371956933029675162) (lf 3506485)) (node (lf 1261021641035644936) (lf 1126004372998078618) (lf 15101206689) (lf 3473785)) (node (lf 88521357631641) (lf 581699) (lf 13503584176538449985582) (lf 100066161770526)))) (node (node (node (node (lf 1597573) (lf 15301640227) (lf 1597573) (lf 1597573)) (lf 303139) (lf 98531217821735768159698950) (lf 130857454665904)) (node (node (lf 1155085) (lf 1597560) (lf 1155085) (lf 1155085)) (lf 1925293) (lf 5436448785) (lf 3293461)) (node (lf 86321931657349) (lf 12282388627) (lf 139103322218653) (lf 3375433)) (node (lf 120407060603027) (lf 35738356146207) (lf 131407143297191) (lf 100065222246416))) (node (node (node (lf 11074084997) (lf 11275272232) (lf 11074084997) (lf 11074084997)) (lf 810742502202318980) (lf 1477237857751433224) (lf 17114833147)) (node (node (lf 9961593105864873598982) (lf 15772418144) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 3288719399) (lf 14698569875) (lf 3522847)) (node (lf 30238650343447) (lf 105015777091735) (lf 69825364451415) (lf 3539287)) (node (lf 10478164998020038606860) (lf 140200686117023) (lf 8121032745) (lf 10201096216))) (node (node (node (lf 11208302727) (lf 12214362166) (lf 11208302727) (lf 11208302727)) (lf 127005875314855) (lf 7315497029) (lf 210015244632158)) (node (node (lf 114910844559501) (lf 16912449643) (lf 114910844559501) (lf 114910844559501)) (lf 12819226767) (lf 999917328870719638) (lf 3244331)) (node (lf 118207768879239) (lf 101716973658265) (lf 140202699514015) (lf 3342697)) (node (lf 10551960982613777399822) (lf 175926223028272) (lf 15906676941) (lf 10469531676))) (node (node (node (lf 2751537157) (lf 12885778496) (lf 2751537157) (lf 2751537157)) (lf 101716168335525) (lf 6375989319) (lf 3326211)) (node (lf 7748434236364146507923) (lf 12953460911) (lf 68725718605853) (lf 3506487)) (node (lf 153933305774088) (lf 33539064504349) (lf 1876069) (lf 3219847)) (node (lf 88521357598865) (lf 1859779) (lf 17114718415) (lf 117658348077086)))) (node (node (node (node (lf 106662426886276) (lf 16912449571) (lf 106662426886276) (lf 106662426886276)) (lf 55528894308389) (lf 127008023044231) (lf 2056371)) (node (node (lf 112709673787525) (lf 17047249022) (lf 112709673787525) (lf 112709673787525)) (lf 3288703013) (lf 123709085573265) (lf 3424537)) (node (lf 10268876933) (lf 101716973625493) (lf 139103053652125) (lf 3539273)) (node (lf 837756402579759250) (lf 69823216705567) (lf 1071984270166769830) (lf 123154966773776))) (node (node (node (lf 11074183301) (lf 105565196386356) (lf 11074183301) (lf 11074183301)) (lf 56628003282983) (lf 1679555) (lf 17114816699)) (node (node (lf 113810124972175) (lf 126459138850916) (lf 113810124972175) (lf 113810124972175)) (lf 3154436111) (lf 14832672917) (lf 3211559)) (node (lf 47832447000599) (lf 855785096552530070) (lf 140202833862875) (lf 3211615)) (node (lf 121506572230797) (lf 105015642808479) (lf 15638257833) (lf 125354526933016))) (node (node (node (lf 11208417415) (lf 125356540198966) (lf 11208417415) (lf 11208417415)) (lf 127005338427527) (lf 14832738501) (lf 140204511707358)) (node (node (lf 7674638256168252850316) (lf 16912449656) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1450033) (lf 15034138776) (lf 3457327)) (node (lf 118209782145171) (lf 864792845495894168) (lf 1843297) (lf 3244399)) (node (lf 122606218076303) (lf 869299194036617376) (lf 15906480301) (lf 125354795368476))) (node (node (node (lf 2751668233) (lf 14362001475) (lf 2751668233) (lf 2751668233)) (lf 101716168319113) (lf 14966989007) (lf 3514795)) (node (lf 15944596496389) (lf 11879686313) (lf 68725718491165) (lf 3375425)) (node (lf 12416458905) (lf 35738221912093) (lf 1062977070778040516) (lf 3539325)) (node (lf 123708011454623) (lf 6778560517) (lf 140203773452463) (lf 10604077086)))) (node (node (node (node (lf 4630585349) (lf 105564391079976) (lf 4630585349) (lf 4630585349)) (lf 95119098552453) (lf 4765294601) (lf 137454121795762)) (node (node (lf 112710479093893) (lf 14362173526) (lf 112710479093893) (lf 112710479093893)) (lf 11879686309) (lf 14027432081) (lf 3293467)) (node (lf 12147990677) (lf 99517749035156) (lf 69825498701915) (lf 3260747)) (node (lf 1286173) (lf 106115691405495) (lf 7047274597) (lf 139647641436176))) (node (node (node (lf 1006706695) (lf 123157382692916) (lf 1006706695) (lf 1006706695)) (lf 56628540203047) (lf 1925327) (lf 1711436585126035516)) (node (node (lf 113811198828687) (lf 138553766936676) (lf 113811198828687) (lf 113811198828687)) (lf 7449468943) (lf 188022797295638) (lf 3375401)) (node (lf 84023517546408279781031942) (lf 106115288719541) (lf 123710025097375) (lf 3473761)) (node (lf 8117288054694580748428) (lf 7084410014100092207262) (lf 909419) (lf 10201530392))) (node (node (node (lf 1122313) (lf 138550679928886) (lf 1122313) (lf 1122313)) (lf 1035927981531652230) (lf 14832738445) (lf 1148555359906676926)) (node (lf 1543675923) (lf 35737416605713) (lf 14967087323) (lf 3326257)) (node (lf 118209782145159) (lf 12819325083) (lf 193520556818524) (lf 3252619)) (node (lf 8191210140627843104918) (lf 869299194036617376) (lf 1957999) (lf 139648446742556))) (node (node (node (lf 84122371432581) (lf 15301640259) (lf 84122371432581) (lf 84122371432581)) (lf 8560081976655523119240) (lf 16040714439) (lf 3211535)) (node (lf 10182728842672787832836) (lf 106114751733905) (lf 16980353243) (lf 3506497)) (node (lf 32437673631771) (lf 95509714816837451367415836) (lf 1062977070777794724) (lf 3506559)) (node (lf 123705863938193) (lf 15369543813) (lf 16040960177) (lf 11274616867))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 1597475) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8264866511433774596240) (lf 5839052807) (lf 130857723297968)) (node (node (lf 756688309476966532) (lf 1925187) (lf 756688309476966532) (lf 756688309476966532)) (lf 10994736881380318609442) (lf 1712209) (lf 3178773)) (node (lf 99516339626131) (lf 12550840499) (lf 15101304989) (lf 3293509)) (node (lf 102815008792731) (lf 35738356211759) (lf 1612349146718330918) (lf 9663963152))) (node (node (node (lf 4630814725) (lf 125355600674856) (lf 4630814725) (lf 4630814725)) (lf 99517413499013) (lf 1477224662940811272) (lf 1024053)) (node (node (lf 918828892453707908) (lf 125359358771296) (lf 918828892453707908) (lf 918828892453707908)) (lf 15906218125) (lf 1728659) (lf 3522845)) (node (lf 30238247673875) (lf 170428463505430) (lf 69825498701903) (lf 3424599)) (node (lf 10478020865789331144716) (lf 140200686117047) (lf 8121032805) (lf 98966247473176))) (node (node (node (lf 2617434119) (lf 138550545711156) (lf 2617434119) (lf 2617434119)) (lf 96218610196615) (lf 6241787981) (lf 16980476124)) (node (node (lf 10035389073414974177288) (lf 139653412798566) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 12819226791) (lf 14967038103) (lf 3522857)) (node (lf 100615985504407) (lf 101717107875993) (lf 140202699579599) (lf 3424615)) (node (lf 1302559) (lf 1441187619047702576) (lf 1941613) (lf 98966515908636))) (node (node (node (lf 13745036271621) (lf 123158187999296) (lf 13745036271621) (lf 13745036271621)) (lf 10920940892388331929608) (lf 6376005711) (lf 3252619)) (node (lf 14161191059) (lf 97318524493969) (lf 1810525) (lf 3359031)) (node (lf 153933305790484) (lf 35738222026805) (lf 1013431976714698912) (lf 3506553)) (node (lf 88521357631633) (lf 1614019) (lf 17114718439) (lf 105563719991326)))) (node (node (node (node (lf 1204359) (lf 15435874339) (lf 1204359) (lf 1204359)) (lf 319523) (lf 127008023109831) (lf 129757943038128)) (node (node (lf 42333143965709) (lf 16912449603) (lf 42333143965709) (lf 42333143965709)) (lf 1532079) (lf 6510223377) (lf 3277079)) (node (lf 99516339658901) (lf 12550824083) (lf 16980353229) (lf 3424585)) (node (lf 102815008776339) (lf 69823350956079) (lf 1071984270166999238) (lf 9664225296))) (node (node (node (lf 10000375941) (lf 138549740404776) (lf 10000375941) (lf 10000375941)) (lf 1026915284316102788) (lf 630851) (lf 16980599003)) (node (node (lf 87420906365063) (lf 15033368672) (lf 87420906365063) (lf 87420906365063)) (lf 4228259887) (lf 1810629) (lf 3178789)) (node (lf 47830836387863) (lf 101717107859607) (lf 69825364418639) (lf 3359067)) (node (lf 10478164998020038557708) (lf 105015911309471) (lf 13282196222757368004648) (lf 13087473688))) (node (node (node (lf 13355786375) (lf 13087719478) (lf 13355786375) (lf 13355786375)) (lf 127004935774343) (lf 14027432133) (lf 210015244632126)) (node (node (lf 6493974569610265067656) (lf 16913358972) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 16040583343) (lf 1843415) (lf 3260715)) (node (lf 118209782161559) (lf 106115288604825) (lf 9371954918371161194702) (lf 3178861)) (node (lf 10551960982613777367054) (lf 175926223011888) (lf 15906676909) (lf 13087506460))) (node (node (node (lf 22541666230281) (lf 12885884992) (lf 22541666230281) (lf 22541666230281)) (lf 92919941079177) (lf 5302181903) (lf 3350935)) (node (lf 1220629) (lf 11879702673) (lf 68725987057741) (lf 3522871)) (node (lf 10805780631) (lf 35738221977645) (lf 130307766132901) (lf 3375485)) (node (lf 106113677910169) (lf 1613893) (lf 17114718383) (lf 123155906297886)))) (node (node (node (node (lf 1089541) (lf 17046683683) (lf 1089541) (lf 1089541)) (lf 55528088969221) (lf 1035945575865442498) (lf 1859795)) (node (node (lf 95118293082253) (lf 123159664394326) (lf 95118293082253) (lf 95118293082253)) (lf 4094042157) (lf 14027448465) (lf 3473689)) (node (lf 12147957909) (lf 101167217918116) (lf 9298167940976811278492) (lf 3162443)) (node (lf 981871590655615122) (lf 69823216672815) (lf 1071983720075411622) (lf 125353990062096))) (node (node (node (lf 13221798021) (lf 12080144436) (lf 13221798021) (lf 13221798021)) (lf 30239321546759) (lf 1794253) (lf 16846119099)) (node (node (lf 113811198713999) (lf 15301697636) (lf 113811198713999) (lf 113811198713999)) (lf 7449468967) (lf 120960373522580) (lf 3227943)) (node (lf 47832446984211) (lf 828762948696850582) (lf 123710025195679) (lf 3318163)) (node (lf 121506840682645) (lf 140200551833775) (lf 15638241449) (lf 126454038577176))) (node (node (node (lf 13355901063) (lf 126456051843126) (lf 13355901063) (lf 13355901063)) (lf 127005875298439) (lf 15906480325) (lf 140204511707326)) (node (node (lf 7674638256168252850312) (lf 17046683768) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 35737416622121) (lf 1794139) (lf 3178801)) (node (lf 100615985488007) (lf 864792845361676440) (lf 53332690051153) (lf 3285391)) (node (lf 122608365592731) (lf 106115624272048) (lf 139104127590573) (lf 126454307012636))) (node (node (node (lf 84122371432583) (lf 14362894422) (lf 84122371432583) (lf 84122371432583)) (lf 128105521160329) (lf 16040730831) (lf 3547567)) (node (lf 29139004497941) (lf 106114751766673) (lf 12839492372788972978204) (lf 3408193)) (node (lf 12416393353) (lf 68723839311917) (lf 1062977070778040484) (lf 3359103)) (node (lf 88521223381137) (lf 11953940561512599404548) (lf 131407143362735) (lf 10604183582)))) (node (node (node (node (lf 1409392645) (lf 11274838056) (lf 1409392645) (lf 1409392645)) (lf 125905692598437) (lf 7047094343) (lf 1024121)) (node (node (lf 112711552966797) (lf 15772336214) (lf 112711552966797) (lf 112711552966797)) (lf 11879686285) (lf 15101206673) (lf 3326235)) (node (lf 12147925125) (lf 101167217803412) (lf 53332690034719) (lf 3293515)) (node (lf 33537051025429) (lf 106115691405471) (lf 57731273498665) (lf 85772107743256))) (node (node (node (lf 1543577607) (lf 125356405981236) (lf 1543577607) (lf 1543577607)) (lf 56628540137479) (lf 1794243) (lf 139105000063196)) (node (node (lf 927837190414786694) (lf 139653278580836) (lf 927837190414786694) (lf 927837190414786694)) (lf 91277957943850287122137102) (lf 188022327394326) (lf 3408169)) (node (lf 87421443301523) (lf 101717107974313) (lf 140202833862815) (lf 3490145)) (node (lf 990879889489084564) (lf 9371810785588751548590) (lf 1941739) (lf 138548666662936))) (node (node (node (lf 13745036271623) (lf 139650191573046) (lf 13745036271623) (lf 13745036271623)) (lf 1384489) (lf 15906480269) (lf 3162371)) (node (lf 1812111379) (lf 35737416572945) (lf 14832853147) (lf 3375413)) (node (lf 7896026205551422750854) (lf 16845889723) (lf 193520556818512) (lf 3375481)) (node (lf 8191210140627843104910) (lf 106115221553312) (lf 69826438291535) (lf 10603487262))) (node (node (node (lf 92918464454789) (lf 15302418532) (lf 92918464454789) (lf 92918464454789)) (lf 8560118005452542083208) (lf 13893165199) (lf 3293455)) (node (lf 10182836929063844724740) (lf 12953460905) (lf 14832853149) (lf 3522881)) (node (lf 50029859676187) (lf 1564735) (lf 1892455) (lf 3539327)) (node (lf 123708011454621) (lf 1026932878448541828) (lf 16040927409) (lf 12080021539))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x12ea46dc3890791 0x1d8c39d48dd880a 0x1574470c69511bf 0x2396182833491c7) (w 0x1942473c221063d 0xeac14848e98732 0x1c9426043a18742 0x23ae0b586910cf2)) (q (w 0xc62476c4590149 0x1de439248ef8696 0x19cc3a4858891e3 0x8e426086738e52) (w 0x1b9a479c4050b4a 0x23de34888f58ef2 0x23ee0b388f9864e 0x1dc247ec52b11d1))) (q (q (w 0x1a400347718ee6 0x18642c848ff80c2 0x29c05880d29203 0x23c434840b18882) (w 0x5ac482c4bd1207 0x19c43bd8650920f 0x4e419346718e4e 0x242e316863e9213)) (q (w 0x6ea486c7790eed 0x52487c185020e 0x12fa488c13f028a 0x19c425e49138272) (w 0x211c2e5883e922b 0x21c40fa87f8922f 0xd2c40e49199162 0xea4148491b869a)))) (q (q (q (w 0x1dcc351439f873e 0x247631686428d47 0x22bc3fb81f510dd 0x24862e5890a923f) (w 0x248e438887310d2 0x20b2492c76d0e31 0x1ce2493c86f069e 0x24ae3bb89298ef2)) (q (w 0x1d8c371492d8abe 0x24be1d686588dc7 0x1d6c39449318a96 0xee419a49338e92) (w 0x24de2e58574926b 0x12ec494c9290e49 0x24ee12685929273 0x1bf439fc7410e7d))) (q (q (w 0x1df249fc55f127b 0xd243d549418cea 0x190248dc91b0f4a 0xe2c32849438c5a) (w 0x251e3bc86f4928b 0x7624a4c8f50de9 0xbc4148494b83ca 0xae415a8324929b)) (q (w 0x253e17f83de856b 0x191a4a8c1171089 0x185432049538b96 0x255e08b884892ab) (w 0x1c7a4acc223062d 0xa1c21886d10e6e 0x2576125833692b7 0x42c4afc3090631))))) (q (q (q (q (w 0x258e085801492c3 0x1b4a4b2c2ff07ad 0xa42369c2870cde 0xd1c41949678c62) (w 0xd0440d49699032 0xa424b4c969069a 0x1dcc370496b853a 0x1dce44680148dc3)) (q (w 0x145628a85d10c8d 0x2472446c1850029 0x91419c496d8a26 0x25c61d8829092df) (w 0xa0a3bbc9470eed 0x1d824a3c22305fe 0x25ce37c87618ec6 0xcda4bac7790e89))) (q (q (w 0x18bc27249778c36 0x1b46368828692f3 0x17ea4bdc5051239 0xbd4307497d88fa) (w 0x1c9425e497f8ba6 0x260e39c89818cf2 0x50c3f5c7eb0029 0x1fb20a1c149029a)) (q (w 0x50e0a188771222 0x217c0a581410029 0x7e41ef4149912a 0x24464a483c8829b) (w 0x261633c86e70651 0x1ed24b1c11f12c5 0x189c3df49878c4a 0x262e1c583249313)))) (q (q (q (w 0x263616382c107a9 0xe2c488c9110649 0x1b043b186f8931f 0x153e270854e9323) (w 0x264e0f081d908f6 0x1d4a4cac6370c39 0x265e2f18431124a 0x1bb433a872b0975)) (q (w 0x19d61c58523064a 0x1dec393c7630e4d 0x266e1c883cc9333 0x1c9633c87250975) (w 0x1cec387c7630e1d 0x157c4cfc42b133b 0x268e31686549343 0x1ba63bd87630dd1))) (q (q (w 0x1e824d2c651064a 0xb0430649a78272 0x1e0603987809353 0x1c366875d0cc9) (w 0x26b63b186c09357 0x26be21287250e19 0x12ea4d8c3050635 0x140427249b38a46)) (q (w 0xe2c1e649b58312 0xc3c318861c936f 0x26ee49586509373 0x26f61c8852b0abe) (w 0x7840ed835d077d 0x19b6337866c937f 0xc62337c30901d9 0xc2c30e49c1860a)))))) (q (q (q (q (q (w 0x1cae3a0872a9387 0x41c4af49c58dda 0x271e1bf865092bf 0x26924e4c30b0521) (w 0x18bc30e49cb8716 0x14ac1cc89a4939b 0x274649e83c8939f 0x24e42ae49d38aba)) (q (w 0x11cc2ea84409273 0x27561f4860d0c0e 0x275e30682a10c09 0x176a4ecc9290ab9) (w 0x9622edc60513ae 0xa42138c2c104e2 0x11cc30649db8c6a 0x277e1f4841913bb))) (q (q (w 0x1b14389c7410e25 0x1a6a4f0c2670856 0x48c0b5469b8cee 0x2796243856093c7) (w 0x279e3338665000d 0x27a616382c107ad 0x27ae16382c107b5 0x772471c8e302d9)) (q (w 0x1bc0b549ed830e 0x2656254899493df 0x18224f8c12302cd 0x272419a49f3890e) (w 0xc1418b49c984a6 0x1b0646f86c093eb 0x1bba363c6770d8d 0x267421346778cee)))) (q (q (q (w 0x92414846ef8ac2 0x26ae4d5828691bf 0x1bba4fbc99d0ac1 0xfbc2bc46ef891e) (w 0xc3c30e49f98422 0x1b34143430f8c6a 0x27ee03a84288d9b 0x139238dc71b0861)) (q (w 0x18cc2a289fd8312 0x1c463ad871093ff 0x1b9c4c54a018d2e 0x24c0e246798cf2) (w 0x281637c83cc9407 0x281e03a80710f11 0x5b4504c8e10ac1 0x28362eb85769417))) (q (q (w 0x5aa507c12d0655 0x197c0034a1191ee 0xe64507465f8cc2 0x1b0e3ad86c28cc3) (w 0x48c2604a138d2e 0x276e2e289da942b 0x285e31985450cb9 0x5aa50cc06f0f25)) (q (w 0x23fc0038a1b8262 0x1a52332c6670cca 0x1a5637c86678ec6 0x26ca47fc3890655) (w 0x195a4ecc52313b2 0x4bc3f24a1d8c5a 0x10661f48418943f 0x1572510c06b02d9))))) (q (q (q (q (w 0xff42bc4a238e72 0x289e03a816a944b 0x1a540b54a298d22 0x3e40b64a2b879e) (w 0x8542d58264945b 0x28c60968984945f 0x352519c185037d 0x24c4464a35812e)) (q (w 0x12cc25781c5037e 0x1304494855e911b 0x2806500816a946f 0x35251cc0f302cd) (w 0xe940f04a3b85f6 0x28fe2958650947b 0x28ba520c0ef096d 0x148c4184a4380ea))) (q (q (w 0xc3430e4a459046 0x6140764a47894e 0xc34525c1091493 0xecc32e4a4d894e) (w 0x294649e8560949f 0x1de435e4a53879a 0x35a373c6e70d7b 0x6240df4a558106)) (q (w 0xd8c1b0861c94af 0x10c4492873494b3 0x18d452745338a66 0x2fe16480be8e6b) (w 0x2952492c2df079d 0xde41e74a4f8602 0x14c41c8865094ab 0x1834229860694b7)))) (q (q (q (w 0x4b45088a0e94bb 0x2986509816c94bf 0x1302531c07504cd 0xc5a532c4050a62) (w 0xa843208615053a 0x2994481816494cf 0x299605980d682cb 0x1d1c3b1877b0c99)) (q (w 0x1a644a0865094d3 0xa2414583c09283 0x29ae0aa87728783 0x29b61ef829d063d) (w 0xc5a537c53f0cb1 0x29c61458307045e 0x29ce02b8059066d 0x27d407180350ee5))) (q (q (w 0x256a53ac3050632 0x258a53bc5df0bc2 0x15a42c8496387d2 0x29ee29888e894f3) (w 0xf641ef82f9073d 0x1d263ad874894fb 0x165a35ec6bd0e89 0x48c19b47458802)) (q (w 0x45c18c4a7f8466 0xf7c17b839e9503 0x2cc1694a8387b2 0x2a1e30a8318950b) (w 0xe741d182f90521 0xcca544c3d907be 0x23c43af4a8b84a6 0x2a3e2008588951b))))))) (q (q (q (q (q (q (w 0x191a548c18706c9 0xe9c1994a938a0a 0x2a5e2e58640952b 0x164a4b5c2c312d5) (w 0xc1c4b54a99809e 0x2a6e1ef8319063e 0x195a54ec0b903c1 0xc5a54fc5970c22)) (q (w 0x186418d4aa18c32 0x2a9616286569547 0x1a22fc45f014d 0x16c42c9466d8cda) (w 0x1cc2164aa78ad2 0x2aae05981e09553 0xc6a4b8c3b712e1 0xb2c1994aad8456))) (q (q (w 0x18b41db8657155f 0x23941638336876f 0x1ddc3294ab1860a 0x18c455882908eef) (w 0x2c004815e9567 0x1bfe38086fe956b 0x71255bc97111c9 0x10142c44ab98062)) (q (w 0x296c4cc84bc9577 0xa943234abd8a62 0x2b061d388e4957f 0x1d1a561c9db0cad) (w 0x15a42c747478ec6 0x2b161d283388ec7 0x276a356c7010d59 0x2b1e32d86590bde)))) (q (q (q (w 0x24d618281471269 0x2b263fc813910b9 0x15ea565c2f907bd 0xecc32c4acd8c22) (w 0x1902567c9db0522 0xc6454d86150b7e 0x4e442b4a9b87b2 0xc240af4ad18fe6)) (q (w 0xa8c117415f860a 0xcc4764ad38062 0x2fe02880be91db 0x105a2fdc5c10bf5) (w 0xfa420d441787d2 0x15ae1f6856a8837 0x25f21ffc3e707fd 0xcf456045c18b82))) (q (q (w 0x24d61a0893492fb 0x9022e4c5bb0b91 0x83c1214241841e 0xfde1f183f68487) (w 0x1792206c3e50819 0x16f42f145e58b7a 0x86610682188bc7 0x23fa560c59d1575)) (q (w 0xa344ea4ad58272 0x27560f88a82851b 0x223253bc5bd14ed 0x44058488d87ce) (w 0x19ae33580068163 0x1a331c663000d 0x1b2414340078cd2 0x1b2636582868cd3))))) (q (q (q (q (w 0xafa143c6cf050d 0x1c5c21842bf8daa 0x1b3e38c84308d97 0x10c236ac71d0861) (w 0x1c8421847178e3e 0x136e39784da8863 0x136a354c7790d51 0x1d6c15f44db8ef2)) (q (w 0x1a663a08698857f 0x1a9a355c7410d55 0x1c0434246a78e02 0x19a63b586688d0b) (w 0x198a365c76b0d95 0x1db436446638eda 0x1b3e3b686ce8d93 0x1ada344c75d0d11))) (q (q (w 0x1d7438246b78eba 0x1c163ae870a8e03 0xa1a003c757000d 0x1d5c36a42878eae) (w 0x19ee39b867a8dab 0x1a3233fc7370cfd 0x1cdc34e468d8e6e 0x1c1e39b87068d3b)) (q (w 0x1c5a335c7370cd5 0x1bcc340470b8e6e 0x1ace37986b28d03 0x1aea34fc6f30d3d) (w 0x1bcc36e46bb8de6 0x10e621c80148dbb 0x521f5c3eb0029 0x201c00a43e787ce)))) (q (q (q (w 0x1c5e44480148de7 0x521f0c3e10029 0xfb400a43e987d2 0x10d621a801487db) (w 0x5221fc43f0029 0x21fc00a47199042 0x1c7e43180148e3b 0x52390c8910029)) (q (w 0x21dc00a472f912a 0x1d0642780148e6f 0x523abc8830029 0x21ec00a475b8f5e) (w 0x1dae41c80148ebb 0x523b6c7910029 0x4c22040158f9e 0x3600684408027))) (q (q (w 0xce2008c0110881 0x79c44644419392 0x2c600480b08ef3 0x3400880130ee5) (w 0x5043b947919196 0xe2448447af8296 0x201e33b83268f9f 0xe6453d88218efe)) (q (w 0x88c18f48398272 0x173424c8604909f 0x14d429d801090c7 0x21ee4b8833490ef) (w 0x181a43fc9730791 0xef2441c5b50bce 0x18b44d18659059e 0x2236110831a9113)))))) (q (q (q (q (q (w 0x169c45f4891860a 0x24262d387f0912b 0xfaa4e4c5a710a9 0x22f24bbc9770496) (w 0x2a0e30f8a7b8c42 0x188456bc623107d 0x2b6e2d3883e95b3 0x1fda56ec5130c8d)) (q (w 0x190a56fc327025a 0xfbc25b4ae18a26 0x2b962ee864e95c7 0xc1c573c035062d) (w 0xb0c1488a7194e2 0x2a6c1ef83d914ce 0x27de4fb842c95d3 0x259a575c5190999))) (q (q (w 0x259e32386430542 0x26ae11a823b1355 0x8ba576c62d0cb1 0xc5c18c8035054a) (w 0x2bbe32386430c2a 0x29c61838a710631 0x2bc617b82eb0521 0x161a579c12713cd)) (q (w 0x14743284af58472 0x2be630a864495ef 0x157257dc0f502d9 0xc1c5484afd8a3e) (w 0x5ac19182669523 0x83c106826295ff 0x150c25489b49603 0x54c07649b58c5e)))) (q (q (q (w 0xc24582c4ab1607 0x2bfa583c107030a 0x1a3a57fc6c70d36 0x11c09ec13d000e) (w 0x29d60ae8a748d1f 0x19b2584c1310cd9 0x1572585c06900c2 0x49c1934b0d9256)) (q (w 0x85c11b866d161f 0x2c3c585826904ce 0x56c1d28334846f 0x1fdc585c305067a) (w 0x1b0c3b24b1190b6 0x2c5628e855c9627 0x29fe1318a7f02cd 0x27d258bc54b15d9))) (q (q (w 0x15043c84b19867a 0x287457684811637 0x3bc108831c963b 0x2c863188642963f) (w 0xa1e1be82870de1 0x199c0b68b1f04d1 0xeb4576437d935a 0x1c34546f18a96)) (q (w 0x8c0808131000f 0x5b40b58269161e 0x1b1c34d867715fe 0x13ac58a468b80ea) (w 0x2c8e22c80a6962b 0x1a3a592c621117d 0x5ac13380f101ea 0x1a3e363869b02da))))) (q (q (q (q (w 0x29fa593c62110a9 0x27d418c821101de 0x21a253fc305067a 0xdc1ff4b298c42) (w 0x185422b831d1657 0x4743218647096e 0x59a596c4a30a26 0x2caa597c12701e2)) (q (w 0x8e42c44b3188ae 0x42c08f83e09667 0x2cde310887c966b 0x226259cc2370861) (w 0x1b1c11b4b3b8c42 0x116c3214b3d8cee 0x2cfe3168943163a 0x190c22d84fd0f21))) (q (q (w 0x1e425a0c62d1286 0x19aa5a1c5490a86 0x24c06c4b4581e2 0x34008872e968f) (w 0xeb41ed4b4991a6 0x2bc04b80ce9697 0x2d3e19e8334969b 0x2c2e4348b0b10a9)) (q (w 0x5aa1cac3950ca1 0x2bca5a8c0610256 0x7a43c24af38262 0x4b41934b5383f6) (w 0x5ac07a8b0896ab 0x2d0a584c16d165e 0x48c25b84cd0a1e 0x5b40b583ef01de)))) (q (q (q (w 0x2d5e2518075085a 0x19425acc6ad0395 0xcc1ff4b5b921a 0x4740e284b708b2) (w 0x2d7e31288ba96bb 0x5643b94b6191aa 0x5745354b6382a6 0xabc159864e94d7)) (q (w 0xabc159865296cb 0x174c1d08aec96cf 0x3bc0b64b699286 0xc74182835496d7) (w 0x11c1324b6d863e 0x1b1c34d806102d6 0x2dc60f48b4a96df 0xb8c5b9c6690dad))) (q (q (w 0x2b96572860a96eb 0xc92391c6cb0e45 0xcf418c4b778726 0xed45424b79860a) (w 0x2dee1dc8aec950b 0x19dc0b582610651 0x940b642618d36 0x2dfe1d383d696fb)) (q (w 0x5543904b81867a 0x1b742184b8382ba 0xabc156832a8dbb 0x2d2e0f88b4a970b) (w 0x2db2003c0070201 0x1242c44b878422 0x11b423885849713 0x2df60348b7c9717)))))))) (q (q (q (q (q (q (q (w 0x1da25c4c0471711 0x152c3fc4b8d8d36 0x179c3064b8f91b2 0x2e4e03a82649723) (w 0x13da5cac4890e35 0x1b544f3873301e2 0x18543214b978e36 0x16f43264b99863a)) (q (w 0x2e761c286509737 0xabe15782b1039d 0x5ac5c6cb8d0c55 0x2e862f3865a973f) (w 0x2e8e36187650c55 0x7325d2c4a3096d 0x1b341c183c906b6 0x4f45a8cb5113ce))) (q (q (w 0x2ea603a842a974f 0x2eae2af84690c99 0xe141e44bad8a4e 0x2d3e1828b4e975f) (w 0x157a5d8c0dd000d 0x10c42948b5108d6 0xf9a5a8c66d027a 0xe0c1e44bb3806e)) (q (w 0x123c2164bb586d6 0x115c2dc860e976f 0x5c20683ff0afe 0x1c6c0248bb10e0a) (w 0x121c244816b02da 0xfbc03a842d0852 0x47434d8713174a 0x18ac3ea87690ece)))) (q (q (q (w 0xc4427784e909e6 0x203445b82d504be 0x2ee6273862110fa 0x5b406e80f516a1) (w 0x21f440688b700ea 0x1abc24486ca96a3 0x1245b782190856 0x289c5a8800100c2)) (q (w 0x2cb43ea84eb09e2 0x1a6c35687130e7e 0x18ac3b487670dfe 0x22dc18882d705b6) (w 0x174c1174b5190fa 0x2c645bc80350c8e 0x97c42a8b5110d2 0x79c5ae4b5189ce))) (q (q (w 0x1a45844bbb8946 0x4c438d843113ce 0x1cfc5138b2f175a 0x1d7c3b3869b121a) (w 0x13ac278862b0ed2 0x247459688bf0faa 0x21f440688b716a2 0x2c7c0b64b2f89ce)) (q (w 0x2c7e34d806116de 0x22f250dc0611435 0x2cbe3108bb9165e 0x122c2148b7d07ed) (w 0x128c266840100ea 0x2ee60918a2696a3 0x37410c8b6f0cd9 0x1acc0b5816d16fa))))) (q (q (q (q (w 0x100438480750852 0xc445dc84cd16a2 0x128c34d887d101a 0x2df6011826496df) (w 0x2dba5dec5131775 0x1d9c389876905b6 0x15742b085190c56 0x2dbe31587670e7e)) (q (w 0x15744be852b117d 0x1d9c34d873f1772 0x2c2c3f8862b0ed2 0x1332585c86910aa) (w 0x8e438e88b5082a 0x8c3ea8265160e 0x5c034816d1612 0x286c43e880d0cda))) (q (q (w 0x4b43f881270246 0x2ee43848b509773 0x2d4628c84a30246 0x1cfc2ae856104c2) (w 0x1d9c34d86c70e26 0x2dbc585862b0ed2 0x4c008871c84c3 0x2cbc1304b0b801a)) (q (w 0x179c32e42618c42 0x2dbe1f78ba4965f 0x2ee610b806904d1 0x5ac0b680471761) (w 0x1c825dfcb0104ce 0x2e340b34bc1823e 0x18ac58982689787 0x5b45098268978b)))) (q (q (q (w 0x2f263898766978f 0x2e1a5e5c0ef16dd 0x2e1e0b6826901de 0x12da5e6c1e90335) (w 0x18aa5e7c4a3023a 0xcea4b9c3cf12e6 0x1b1c5c34bd182b6 0x2e1e12f81610d36)) (q (w 0x23643fc8b8f125d 0x2f56293865097a7 0x268a5ebc12d0651 0x174c4a14bd98bda) (w 0x2f7622a803897b7 0x3525efca710521 0x152424b81db036a 0x2f860ac80af0022))) (q (q (w 0x2f8e05a849701a9 0x2f9609182330675 0x18ac3b48075170d 0xbe41ed4be784c2) (w 0x2fa61d681e9158e 0x22f25f5c91d1505 0x157428c861f16d2 0x1cfc45c8beb09ce)) (q (w 0x21525b4c62b0ece 0x20341888a7f0d16 0x1a2e363869b10fa 0x1d4638587510b91) (w 0x8e45f5c7590bc5 0x2bfc1338b090c9e 0x21f4406868b00ea 0xa4415586c70d36)))))) (q (q (q (q (q (w 0x190c2e98631175a 0x29fc42a88b90c8e 0x289a345c6c70d36 0x21543b3871316a2) (w 0x1da4363869b14fe 0x1a2c27385610aba 0x2da445f861f117a 0x1cfc3af890d0ed2)) (q (w 0x18845f3862b0ece 0x5aa130c5ad04c2 0x2c54218468b91c2 0x29fe06e8bb10cda) (w 0x1b425a8c36b175d 0x16425b4c2d705b6 0x2b1a5d6c5eb04a6 0x2e061d38b8105f2))) (q (q (w 0x4c00680110e6d 0xe8c1eb489f913e 0xe941eb4baf867a 0x2cea5f6c33d17cf) (w 0x2674216426184c2 0x2d6c37a4bef8abe 0xf344c8826697e3 0x1b1c3478bbe97e7)) (q (w 0x27dc3a183f50d36 0x2512347c0750ac2 0x184432e4bbf961a 0x2fde1bc87d897eb) (w 0x19625fcc26116bd 0x2fee3168bdb12e2 0xda45fec6ff0791 0x10ac4ad8715070a)))) (q (q (q (w 0x13343ec840109e2 0x232440984a31776 0xb6c3cc84e71116 0x16ac43782df05ae) (w 0x13325ddc0751176 0x10ac2008bff8946 0x155c5dd8b870e2a 0x146403a88bb0b56)) (q (w 0x14ac3fb851d0a4e 0x267e4cf85609777 0x3d4336823b0b11 0x13f43c8840f1186) (w 0x3741f78ba50a1e 0x5ac0b6842901de 0x1be44ba86670e1e 0x1f641b483c90dea))) (q (q (w 0x10c44ad8385177a 0x1334200899f0916 0x222c46488130946 0xb5c03a88bb0b56) (w 0x300616f879905b6 0xe141c783750da1 0x29fa601c3cd079e 0x5ac0b68267008e)) (q (w 0x300c37c8667135a 0x10a45de83f50fb2 0x1c543a187990e16 0x2e1c200848f0916) (w 0x128c60084cd0d1e 0x14ac3fb815b1776 0x2fec46b85270a3a 0x232440983110a32))))) (q (q (q (q (w 0x2354437888b1196 0x1d445d85ab17f2 0x1a3e13088a110b6 0x232c5ed8971167d) (w 0x2fc41e44a7f91aa 0xe1427b83691777 0x3006365895b0e62 0xcec602c23304c9)) (q (w 0x8bc38a83c10d8e 0xfbc10880370852 0x2ef408e8bcf063a 0x122460084eb0fb2) (w 0x133420089a1088e 0x222c464881304be 0xc1445d85ab11aa 0xb5c2738a7f11ae))) (q (q (w 0x21bc16f879905b6 0xd6c14343c18946 0x1be40e583c90342 0x1a4433383910d52) (w 0x48c0ad816b0fee 0x2e920d0c8c91026 0x1d0c1f7869b16d6 0x2caa1adc55f17de)) (q (w 0x2f3c2a9831d0866 0x13ac3ec8bbd023a 0x111c2448c0109ae 0x204c2aa83c106b6) (w 0x16ac46a888b1192 0x1e6427383051176 0xb5c16d81a105be 0x21bc03a8a7f11ae)))) (q (q (q (w 0x11c5cb41a18622 0x5ac0b68bb904ce 0x300c37c8667135a 0x1b2c385873109ee) (w 0x28121e0c0750b56 0x2ef43fb837d0722 0x204c1e084eb0fb2 0x16ac46a888b1192)) (q (w 0x12243cc80751176 0x1d0c2af8447091e 0x22ec2d581a1170e 0x29fc46b830500ea) (w 0x11bc05541a190de 0x1243318ba70cfa 0x16ac4fb899f07ea 0x5b406e86ad0dfe))) (q (q (w 0x15743a1869b02d6 0x2e744ad437d80ea 0x70c0bd84da8aa7 0x1cc6289831d15a6) (w 0x204c1c88b1f0279 0x216c18285ab1116 0x1a6c0b5816d01ba 0x67c26d4b1f80ea)) (q (w 0x1bfc07a8b1f0792 0x67e03a869b02da 0x154c0cf87310fb1 0x3bc1be84890916) (w 0x5b416f82d705b6 0x1ce434d8b87121a 0x235c0d0855d0e86 0x216c182868f14fe))))))) (q (q (q (q (q (q (w 0x222c464881304be 0x2fe446a886f1142 0x98403a88bb0b56 0x182c228863e833f) (w 0x151c16187910ba2 0x17bc4d186570a82 0x232c3168bdb17be 0x1be41e441a191aa)) (q (w 0xdf658483690cce 0x136e278843112b6 0x136c347cbbd0fb1 0xb7c16b82db0f32) (w 0x21bc44588c91026 0x112c1e044db80ea 0x136c5c38715085a 0x222c46488130aae))) (q (q (w 0x1d445d85ab11aa 0x1474293886f0716 0x19921e0c52b0fee 0x19dc34d871b161e) (w 0x27dc3a183f507e2 0x136e03a85ab0ac2 0x1e644ad837d0d1d 0x204c16f82d705b6)) (q (w 0x222c464843100ea 0x23d44d6823686fb 0xdf41e686f50df2 0xf0426d848b0862) (w 0x149c28e852b0fee 0x235444588c91026 0x21bc1c588bb0b56 0xb6c16b8c00846f)))) (q (q (q (w 0x2ef433b8ade86fb 0x13ac57b87d90efe 0x204c16f879906fa 0xe2c46a888b1192) (w 0xdf612f81a111ae 0x2bdc47a89ad1671 0xf343bf86f50df2 0x111c244837d170e)) (q (w 0x232440984e706b6 0x1d445d85ab1116 0x235c11b886f0716 0x58419083550342) (w 0x24344a2437d84be 0x2efa332c7390783 0x68446b823706fa 0x5840cf832106aa))) (q (q (w 0x2fe443788a104be 0x1a540b6419f84c2 0x8de48686528343 0x19121bec7770799) (w 0x23d4193468f8c62 0x1cc61d08ac68d2b 0x1dde34b87110859 0xbe417683a11585)) (q (w 0x2f6c1d08b3e94ff 0x232c46b8b5f11aa 0x2b0e0cf82611142 0x100456fc3f50851) (w 0x49c09884cd13ce 0x2bfc3a14b1f8246 0x1d42d5856109b6 0x2ce608e8b789657))))) (q (q (q (q (w 0x23d43888b1f0651 0x10c458486910d2e 0x8cc3ec84f10e36 0x17c41ed82d303d2) (w 0xa443c882ed017a 0x184c318862f073e 0x191c32185d10ba6 0x232c464881309ce)) (q (w 0x2c2603a85ab1116 0x2bd43828a1b0819 0x192c38d869b12ea 0x136c1f887430e72) (w 0x16ac4cf89f70ac2 0x136e28e852700ea 0x2c7e31784fd0c85 0x136a35ec6bd04c9))) (q (q (w 0x2c2444588c91026 0x147429587f71622 0x235428c8ac30a4e 0x22ec450819f17f2) (w 0x143c3c844db84c2 0x18bc2dc85e9167f 0x1904323860f0c16 0x7c41ed839f0ba6)) (q (w 0x121c247879916d7 0x232c12f82d509b6 0x1fdc0cf8bf911aa 0x136e1308ac30a56) (w 0x222c46488131655 0x2cae28e85271176 0x2cf42e9877f15c9 0x7c41ed837f073e)))) (q (q (q (w 0x122c3cc84310606 0x136c5958487091e 0x14ac3fb8b111612 0x204c28c85270a3a) (w 0x228444588cb1192 0x235456188bb0b56 0x136e130819f17f2 0x9941198a75066d)) (q (w 0x8440b686970d86 0xcf45bc8b1901de 0x7a43ec4a75860a 0xe7c58483db09d6) (w 0x17443c884631686 0x174c14882ed0c5e 0x139c32186310c8e 0x25040b54ae59196))) (q (q (w 0x2b943fb8399025a 0x9924a0c0751142 0x2d5c3fb4ae58472 0x5ac215812d0802) (w 0x1d0c39d869b0e1e 0x2c2603a85ab0ab6 0xe6409688f902d5 0x2c445b587f69623)) (q (w 0x121c24787990606 0x29d442d89411612 0x2b0c5fc88d509b6 0x232c12f85ab00ea) (w 0x67c13088a11176 0x98631288d4833f 0x1e4226dca110655 0x1af42c449418c5e)))))) (q (q (q (q (q (w 0x28460f883da8d7b 0x28c43484a758606 0x2b0e2ee864c9463 0x2c260e786810155) (w 0x4b40b588f70cc1 0x2c4637488fc91ef 0x79c06846618cc2 0x10ec05a84970a2e)) (q (w 0x2cf631886409657 0x2b3a586cb0d0ca1 0x2f6c57689a3059e 0x1fe429588d896af) (w 0x2e1e2e9864096d7 0xfbc2144ba78522 0x2ef60088bb29773 0xc9a5dfc00d07fd))) (q (q (w 0x19dc3a54bdf8716 0x2fe61dd8ac697df 0x3006293851d0e15 0x300e293851d0e35) (w 0x2d22603c6770649 0x1ce2469c8d30026 0xe2452f4237846e 0x284e509816a94bf)) (q (w 0x139c2ae4b4984ce 0x302e23e865c9813 0xa42606c4f30ab9 0xe82607c2f905da) (w 0x303c1eb4c1197b6 0x305620084cc9827 0x47c00a4c178246 0x1a5437a4c19823a)))) (q (q (q (w 0x30660858c189837 0x96260ec38b0d29 0x307e2c9858f0596 0x15aa502c6671409) (w 0x1bd41e6456b8b86 0xf322e1c38b183a 0x1b041334bf197e2 0x308611c8bf28d83)) (q (w 0x1d2a573cae70631 0x24ac3264c238d36 0x17b42ed492b8aba 0x309604c81c48bb7) (w 0x309e2e8850f1215 0x30a617780b301a9 0x33a545c3b51515 0x12d418e4c2b815e))) (q (q (w 0x30be09687ec985b 0x2eda609ca711825 0x11b42af4bb780e2 0xc9a236c489084a) (w 0xffa618c12d0712 0x2e2c2af4c3388ae 0x4b41c481ce9717 0x2dce5b982e0986b)) (q (w 0x30de1c3823d0649 0x19ac579823f0651 0x161261cc6d10d9a 0x2e2c61dc46908ca) (w 0x30f63a985e49717 0x30fe06b802901a9 0x157a620c2dd079d 0x4b447f4c438a52))))) (q (q (q (q (w 0x3a6074819a91ff 0x1722622c73f0ecd 0x123c2af4c478e9e 0x312e2b984b69893) (w 0x35406b8029014d 0x29b653683a08053 0x29fa626c5cb0c7d 0x13454c4c4f8bce)) (q (w 0x31464c1855c9533 0x250a629cc450abd 0x17f650e83d70bfa 0x315656583a107b1) (w 0x8ba62bc5a11051 0x36262cc0370ae2 0x129425b4c5b812e 0x317e311881898bb))) (q (q (w 0x31862e782290aed 0x15da631c5250abd 0x1f40bc4c658ad2 0xb3c5574c67821a) (w 0x17f660885fc955f 0x96a634c4050981 0x139c5864c6b80aa 0xa8615083d698db)) (q (w 0x31be26089330b09 0xe94418852b0fc1 0x23c425f4c71874e 0x27d41ce896a98e7) (w 0x13a428d8c5098eb 0x31e6107832498ef 0x253a63dc135097d 0xc245d9494f8692)))) (q (q (q (w 0x59a63ec31f0632 0x31f425b4c7f81ee 0x320607283e098fb 0x320e291838b0ce1) (w 0x3202642c5ef0cb5 0x188c4454c81822a 0x207c4a3887c990f 0x16642d685a700ba)) (q (w 0xf8c1f28425084e 0x32263118836928f 0x18fc645c5cb166d 0x223c26f84e3191b) (w 0x31ec546862a991f 0x324624f8566951b 0x244a647cc8f1115 0x187c647491387ca))) (q (q (w 0x25b44494c8f9116 0x8ac43e4c938716 0x188c41b8621063a 0x2c0cc8361192b) (w 0x221c6428ba6992f 0x325c1f0818f0c5a 0xe2c4498c8106fe 0x324e30f888f1926)) (q (w 0x146449c84e71919 0x223c3168c93192f 0xe2c44983e50c3e 0x326605e81e09927) (w 0x1a3404880ff0351 0x20145b482df0cf6 0x10bc0028003110a 0xc1c18481988007))))))))) (q (q (q (q (q (q (q (q (w 0xc40f834d0632 0x1f341b88369106e 0xa5c48e84e70a26 0x1bfc35383c9079a) (w 0x32040b0817b0ed2 0x161a6884e8007 0x2204048c5e70ca9 0x207a07fc62d0b46)) (q (w 0x188443e80ff000a 0xc311862b106e 0x148c33840039902 0xa217c3e51366) (w 0x224c31683e5192e 0x323c4308c93085e 0x187c4474003909a 0x1cb2001c0030cf7))) (q (q (w 0x244c292813916b2 0x5ec00187e90712 0x21d2001c861109a 0xe43c800309a2) (w 0xa346cbc90851 0x14ec32d400389a6 0x223a649c5ed16b3 0x341f04c978a0a)) (q (w 0x187c64b4c9b8026 0xc7c1158b36992f 0x32761a58c8107c2 0xc6264fc22310f9) (w 0x32041a58c9d01d6 0xf942d684289903 0x16b440f4c9d87c6 0x328e2f985969943)))) (q (q (q (w 0x20da652c3e51665 0xe00186231902 0x32061118349063d 0x16b464e8bc90c55) (w 0x329e40f8c9d80ea 0x188443e8b351902 0x326629e8c989953 0x1eb2655c53f0cb5)) (q (w 0x196a654c0031952 0x1912656c5ed0a9a 0x23c463d4caf8a26 0x175c4a14cb18ebe) (w 0x32d628786429967 0x32de072811b07c1 0x2cda654cca91911 0xc6418e83550446))) (q (q (w 0x32a400180eb01ca 0x8841aa40e59912 0x3252075c319063a 0x32dc2898c8d0c2a) (w 0x3aa64ac3e10f9a 0xd8464480eb966a 0xf84647819d0332 0x32540018ca901ca)) (q (w 0x1bba001c67b01ca 0x3961f183e500e2 0x31ec1b0c90302cd 0x240e1b084be8ddf) (w 0x130a647c3891619 0xf94377436186c2 0xc44544c3826a 0x1bbe60d83c88007))))) (q (q (q (q (w 0x196260dc2df0799 0x2d5264ac36306ba 0x1aac3764ca98732 0x30c41c481cb196f) (w 0x5642664cb9825a 0x32f62e585769977 0x5aa65fc95310f9 0xe2c2174cc180e2)) (q (w 0x33161f28c7a9987 0x17743c783010c19 0x10942c28487091e 0x5aa663c3e307ca) (w 0x148c4a24cc9826a 0xe7c54e82909997 0x10442664a9d910e 0x18c42718198999b))) (q (q (w 0x33461cf83d4999f 0x153465accb50021 0x2a5a669c62d09c2 0x330c4498cd58c5a) (w 0x7bc1a58a9a99af 0x20dc08b8cd710c2 0x1884311888f10fa 0x302448e4cd78c3e)) (q (w 0xc9c44783991126 0x23c433b87390c3e 0x4e429289130e5a 0x134443a8cd70fd2) (w 0x21f2489c84d1116 0x251a66bc6211902 0x251e2478c49133a 0x27540ca835d07ad)))) (q (q (q (w 0xbfc08e89470f1e 0x327440f834919ae 0x1eb4644800f110e 0x32541d68194928f) (w 0x1e3a0cac96d15da 0x2ec0f081f101ca 0x143c0cc801106ba 0x333c32184e709be)) (q (w 0x1e3e0ac800f110e 0x2cb432385d71539 0x1e3c28981e9030e 0x224c29587e902b2) (w 0x19ec28c800f032a 0x335a0cac623106e 0x3fc261881f01de 0x1d7c44788370c56))) (q (q (w 0x23c430f86231126 0x65443a8cc50a46 0x3fe3d689470a32 0x420cac67b1115) (w 0x133420884c38a2a 0x5646678613110e 0x138c00786310336 0x1e3c2a484c28f1f)) (q (w 0x18c42718ccf0336 0x32d20cdc00f110e 0x138457081970a92 0x2c2261c00f110e) (w 0x207c03c8301092e 0x2ec0f0820b193a 0x440ac828b06ba 0x137c22d81970332)))))) (q (q (q (q (q (w 0x3c44386430c82 0x66c26187ad0aaa 0x213448980ff032a 0x66c57080031116) (w 0x2bb205dc1950006 0xc9c3f4837f19a6 0x1cb444986770f9e 0x21d409a8cc51986)) (q (w 0x3fc43081950176 0xc44389130f5a 0x190a05dc84d1116 0xc0078505199e) (w 0x2cda001c0bb10f2 0x222c001850d12a6 0x2a9a001c0bb10f2 0x220405dc415049e))) (q (q (w 0xc0ca40ff8b42 0x65e28385668007 0x183a0cdc1ff037d 0x32fc44744c385fe) (w 0x1e3e30f8621192e 0x326a489c631181d 0x172c59e49478022 0x251e4438946933b)) (q (w 0x196a54ec5690af1 0x30c2596c47508ee 0x1e3c4454b3d91ea 0x32561c5864e8f1f) (w 0x19d2496c92d0ca5 0x26406c46758472 0x16dc6534c97893a 0x183c23b86069937)))) (q (q (q (w 0x303c4a38c9b196b 0x254c4ce862f0a1e 0x188443e85cb152e 0x2184447888b110e) (w 0x15f265fc88b0c3e 0x5840754ccf87fa 0x21f2075ccbf078a 0x18ac3108599144a)) (q (w 0x20145b94cd39116 0x1f341b48b65110a 0xf241e68297195e 0x185465f884d0716) (w 0x1f345ab88928f9b 0x139c2ae80e50a32 0x32744438c8b0c7e 0x1854445878f10f2))) (q (q (w 0x1d9c37f873f0cf6 0x3ac30c8cd30ed2 0x327440f8221121a 0x30c43f440e59116) (w 0x32fc42688f501ca 0x8846458cce81cb 0x1664650888f10fa 0x1d7c315861f0c42)) (q (w 0xc72072c88b01ca 0x18ac3108ca1193e 0x1fa459e888b0ebe 0x3941f083091606) (w 0x32fc4268003166a 0x327444540038946 0x3fc663888081cb 0x207c11185770ad2))))) (q (q (q (q (w 0x21f42e58c9b01ca 0x1c4c30f8621111e 0x1e3c43c888b0ece 0x329a072c9750006) (w 0x18ac310887d01fe 0xc44580e501d7 0x3943af80ea81cb 0x21f2001c88b0006)) (q (w 0x1884449888f19aa 0x21d46628c830c3e 0x32fc445884d0006 0x222c644878f10f2) (w 0x396310888a8007 0x3ae00184d10f59 0x22043af89751949 0x16dc2d8862b103e))) (q (q (w 0x3fe445884d0b32 0x2cda3e6c25f0b71 0x181207fc88b01fe 0x109444984870bda) (w 0x1d9c47887131366 0xf8c1f2862b0ebe 0x172c445878f10f2 0x32221f1c0e510fa)) (q (w 0x22042b485770446 0xf8c2d685a1103e 0x222c072887d0b96 0x251c075887501fe) (w 0x222c33d850f09fa 0x3fe292855c81cb 0x6543168c8d1115 0x7bc1ec40e581ca)))) (q (q (q (w 0xe641a587e9032b 0x330c217886106fe 0x321c41b80e51126 0x21e400187ad109a) (w 0x3ac43a40038f1e 0x141448540038006 0x3ae126833681cb 0xd041f1c1171381)) (q (w 0xc311883707cb 0x181608b8b78885f 0x222a150c2a11285 0x40c18d442f885e) (w 0x14ec5ec467b8446 0x20161dc833a8f1f 0x21362178c9d0f59 0x218619f822313e9))) (q (q (w 0x21e619f82231361 0x176e21984930bb5 0x22064ed83b31521 0x221617d82ef0522) (w 0x221e1118307062d 0xa02172c2e51299 0x1652485c24905d2 0xe5c4ad49478bce)) (q (w 0xdc116494d8726 0x162415b8240806f 0x15a449d49b18b0a 0x1a3e34782909523) (w 0x3400880130eb5 0x42c3374b038f76 0x25c450e4b35894e 0x2cf609a8326966f))))))) (q (q (q (q (q (q (w 0xac13c4b7391ea 0xbcc13e4bd9806a 0x15ea643c07f043a 0x16cc54845d98bb2) (w 0x322629184bc9523 0x1302645c90d14b5 0x24ce2028ac11266 0x2aea646c52b0ab9)) (q (w 0x83c5c94abb841e 0x47c4464b93841a 0x25760ae895c911b 0x203264dc61f1025) (w 0x204c2db8c9d8c42 0x32861f287a2993f 0x18ac3b486c71725 0x327c3fe85991727))) (q (q (w 0x224264fc8131942 0x3272448c33f0226 0x22343794c9d90f2 0xcdc125810b1943) (w 0x9fa652c33f060a 0x205a015c2210056 0x31d44b88803157a 0x9fc14087df0436)) (q (w 0x57402581571012 0x2044198802b0de6 0x38c091833f193e 0xccc02a8ca08057) (w 0xc1465280e30056 0x4bc55e402b867e 0x204c0158c9c8de7 0xcfc182888c8057)))) (q (q (q (w 0x31d628c84bc957b 0x1ff253cc25314f1 0x204c0158c9d8b5a 0x3286291864c993f) (w 0x204c1f28b930f45 0xae64f802b0ffa 0x262a64fc1171535 0x172c63246e78dce)) (q (w 0x1684406880f0446 0x2bb2652c5990b4e 0x205c1bf8ca78a72 0x32fe107898b18f2) (w 0x330e37587490b0d 0x32fc19481351011 0x329464e4cbf841e 0x1d7c662c62b193b))) (q (q (w 0x1e8c65f8cc791ea 0x32fe015880109a6 0x2e4c3fe834912b1 0x203428286430c2a) (w 0x200c26987a30c42 0x20364098c9d197e 0x28324acc37f18f1 0x28443c34b938452)) (q (w 0x994580806f05aa 0x83c31587690d8e 0xd243fe8c9d041a 0x20041bf838b1006) (w 0x83640987a30056 0x8343c3ccc718f1 0x836409802b1002 0x83c10689cf0fbd))))) (q (q (q (q (w 0x2034405802b1002 0x1f7c1bf8b16841b 0x331c1078bd718f2 0x2004404820d102e) (w 0x83640987a30056 0x83409a8cc70651 0xac40088130f46 0x179c50e420d841e)) (q (w 0x202e2d18aba8f47 0x1d7c4ba87a3101e 0x1f7c58b8809198a 0x262c1bf8389102e) (w 0x1ff44018cc718f2 0x83c106834d0696 0x83601588011026 0x202e3af89751015))) (q (q (w 0x2aea406c4870abd 0x1ff4652875f12ea 0x1f7c58b88091016 0x204c1bf88170712) (w 0x304a3efc02b1002 0x20441eb8a9705fe 0x1f7c66247fd841a 0x204c1bf87fd1006)) (q (w 0x204c3c388170c5a 0x1e1a3efc02b1002 0x1f7c40787a306fe 0xac4008813102e) (w 0x1f7e66288128f0f 0xf5a107c20f1315 0x83440887fd1226 0x19dc107880312b2)))) (q (q (q (w 0xac40087df0ed2 0x1ba4327402b8f0e 0x184c266420d8716 0x1004575420f8cba) (w 0x1e1e58982648dd3 0x33423efc48f0ac1 0xd2444347fd83de 0xac64d88149003)) (q (w 0x200e31188128057 0x3222404c613096d 0x203e09a880b9906 0x29920cac34f0329) (w 0xe441e4481185ce 0x205622384f69027 0x203240bc5230ab9 0x174c323480d8a32))) (q (q (w 0x174424c860e9227 0xac40187fe92b3 0x10be21787ac8057 0x2e223d6c59b0b11) (w 0xc0c5a547ff8b36 0x242e2da890a9007 0x176a33dc34d0cf5 0xcf4544443d887a)) (q (w 0x273e2198b2a8bb7 0x22a508c1e717c1 0x19ea044c0890012 0x167c57a408b8612) (w 0x168c2d488b48cf7 0x2bae10d8b189577 0x2bd601580f51689 0x191c5cc86131895)))))) (q (q (q (q (q (w 0x2c0608e85130c86 0x12da589c0131779 0x2e6432386131662 0x2c5e289811d0c86) (w 0x1e02595c5ad18ad 0x184132478180ea 0x8e41944b318476 0x18bc2808642968b)) (q (w 0x2ef6243842a9697 0x10145f0c129097d 0x312e1ac83249827 0x161262bc2b30b0d) (w 0x4d40b44c79880a 0x2c2e45c8b0a9937 0x1e3c48e84fb0a12 0x142609b832889f7))) (q (q (w 0x24ca64ec2950431 0x45c4734ca58246 0x145c25b48e78696 0x10d421f83e7197f) (w 0x14ac29288a4998b 0x1fb429187fa998f 0xffc65f4cc7998e 0x1fc409c8c50997f)) (q (w 0x333e31088551132 0x320445c86211195 0x10ec65f48b9822e 0x331402d84170866) (w 0x33166638cce997f 0x10142ad89290981 0x230c3cc848f0272 0x33143fb885b1142)))) (q (q (q (w 0x331c65f864309ce 0x5cc1d082cd1216 0x27a40fc820102de 0xa443fe894f07ae) (w 0xc1c10d82ff1172 0xc7c30a861b0612 0x45c640831916f2 0x5ce26888e70696)) (q (w 0x12f23fec621114d 0x22ba45cc1390a62 0x45c64088e78ffa 0x187c458417382e6) (w 0x32fe30f88a29253 0x142e24c850b0acd 0x33161cc81390655 0xac296852f12b5))) (q (q (w 0x185e30b84b699a3 0x1572669c12f02d5 0x29da66bc55f088e 0xac4d54a778056) (w 0x197e015865e9357 0x19b2331c02b0cc5 0xac4f3466d8056 0x19ae015866a93cf)) (q (w 0x1b4a368c02b0da1 0xac36646d38056 0x19a601586688d9b 0x4f2364c02b0d91) (w 0xac2a9413d8056 0x256e015895a8aa7 0x2dd25b4c02b16d1 0xac1434b758056))))) (q (q (q (q (w 0x2e5e0158b96850f 0x2ec2003c02b000d 0xac5794bb18056 0x30e60158c3895e7) (w 0x256a015c02b1299 0x1344450494d8912 0x28fa66dc7bd19b3 0x1ae41214a3f8722)) (q (w 0x1b5439946b98cd6 0x1b42399c8150dab 0x37c0e548158cd6 0x16cc2c84cdd81ba) (w 0x27ca66fc569049a 0x123c3cd49f385aa 0x28fc5fe877e99c3 0xa743044a3f8722))) (q (q (w 0x19ac358429d854a 0x34008875c99c7 0x10c2456c8ad0026 0xe045b44ce58cda) (w 0x2c0a673c3c9079e 0x1cc450e84dd0902 0x30444a1891d08b6 0x7123ddcbdb0f76)) (q (w 0x7120e8c1c303a2 0x100c25d4ce9854e 0x10542c94ceb8a5e 0x146c38d4ced849e) (w 0xd045564cef8a42 0x25c432e4cf18226 0x25264a488da99e7 0xd9267ac11f096d)))) (q (q (q (w 0x19021b2c6110c32 0x10622dfc5bf0b8a 0x16c42c845c5809e 0x16fc30f88ce99ef) (w 0x1642c745bf9196 0x105465d48cb8b22 0x32ee11c8324919f 0x99a507c239141d)) (q (w 0x31ac19a4cf98472 0x31ac1994cfb8666 0x31fa635c305169e 0x100450a4cfd8d32) (w 0x163a50ac5970676 0xdc2ba4cff8802 0x5ec0ee40378aee 0x340e08681789a03))) (q (q (w 0x341604983fd0071 0x12f2683c3fd0af5 0x4d42e14d09826e 0x148c64184c08b87) (w 0x301e60387689907 0x1b4a685c40518e5 0x2372686c36706de 0x1d45f94d0f91e2)) (q (w 0x19dc11c898a9a23 0xddc4ad4d138ed2 0x12fa68bc36b1a2b 0x29ba68cc40b0276) (w 0x4e44794a6f8772 0x347609788ea9a37 0x34268fc07504d1 0x344c3154d218126)))))))) (q (q (q (q (q (q (q (w 0x348e36987589a27 0x194a692c0590835 0x148c09a838b1042 0x320c2c189a49a4f) (w 0x4d41c58d270a46 0x34a663986909907 0x3082695c1a1079d 0x26441344c218716)) (q (w 0x14c20d4d2d879e 0x31ae19e8c6a9a5f 0x34c629385df0c99 0xfda699c0251761) (w 0x2ea269ac66d0e12 0x14b425d4d378802 0x19a43a74d39880a 0x84c16d82688e9f))) (q (q (w 0x124639184908427 0x129c18681511495 0x8ec20587ac8e47 0x10b422585609497) (w 0x198c36c4d3b8916 0x1b66170806b00c6 0x34f60b680690cd5 0x19b269fc0750859)) (q (w 0x1d7a6a0c1290266 0x15c20c4b5b96b6 0x2d6e5ad862a9a87 0x351609a80410651) (w 0x351e12186c90d69 0x35261c783850da1 0x256a6a5c0330389 0x2046814d4d88d2)))) (q (q (q (w 0x148428d895a9a07 0x197c34380fc9a9f 0x1a1e43f862a81fb 0x22fa43fc53f16f5) (w 0x13ee45388bd09f6 0x3546218852d1739 0x196a6a9c53f1921 0x35562f3853f0772)) (q (w 0x21743fc833d1589 0x99464e8266958b 0x35665bc88549aaf 0x356e32785830655) (w 0x1eee3df87bb0f81 0x35761a283a70669 0x164a559c5bf1565 0x271c19a4d5f84ae))) (q (q (w 0xe741d182909ac3 0x2df26b1c5bf066a 0xd0442e4b7d8036 0x8c6024d658f7e) (w 0x80c1ef4c058036 0x17ac2cb4d678696 0x35ae057805a9ad3 0x35b62d885e70ec5)) (q (w 0x25c259bc5bf166d 0xda41e449718b7e 0x35c615c80ac9adf 0x2bb26b9c34b063d) (w 0x179c32b4d75874e 0x15a42f38cf69aef 0x35e60a5872099ef 0x15d26bdc6110ae9))))) (q (q (q (q (w 0x33dc4204d7d8b62 0xf626bfc83f1092 0x16fc1a5820314da 0x36062eb822c94db) (w 0x35f26c1c1a30791 0x210448b8d7d8ad2 0x16fc1d04d85907e 0xa462df82908743)) (q (w 0xe7a058c5bf0161 0x16fc220439f8b7e 0x29f62df8a7c8883 0x25aa2edc5bf0bb5) (w 0x16fc4ea496b8b7e 0x2b3e2df8ace93ab 0x21ea55bc5bf156d 0x16fc006487b8b7e))) (q (q (w 0x2ba62df8ae8801b 0x2bc24b3c5bf12cd 0x16fc0084af18b7e 0x4e2df80128023) (w 0x2fea43bc5bf10ed 0x16fc5ab4bfb8b7e 0x29fe2df8a7e96af 0x28425d3c5bf174d)) (q (w 0x16fc3984a118b7e 0x2efe2df8bbe8e63 0x303a2fec5bf0bf9 0x16fc62a4c0f8b7e) (w 0x30462df8c1098ab 0x2a22627c5bf189d 0x16fc1724a898b7e 0x22162df888485cb)))) (q (q (q (w 0x2c4a347c5bf0d1d 0x16fc6794b138b7e 0x16fe2df88de99e7 0x237e19e834b0f51) (w 0x1daa6c3c13f0e41 0x55c19c4d89801a 0x36361c386d09b17 0x1d02557caaf19e5)) (q (w 0x2a12679c00d0026 0x2a1612982ef0bd6 0x1d5a6c7c0130e41 0x364600680130022) (w 0x36226c9c401097d 0x15da6c4c0130022 0x365e10f8d958b9e 0x2592563c971158d))) (q (q (w 0x4c38c49659822 0xe741724d99801a 0x32126cdc3df07b2 0xeec1484c858776) (w 0x367e18388889b3b 0x2a726d0c0930071 0x446c74a9d8b66 0xdbc3684d8f801a)) (q (w 0xde43e24da386ce 0x369e0a8871c9b4b 0x1e0a557c62d155d 0x1e123c1c1e503da) (w 0x1e0e3c187c303ee 0xa423c2c0b3019d 0xa426d4c2e905ea 0x6fc04b8dab830e)))))) (q (q (q (q (q (w 0x7d43f24dad838a 0xed41d782909b5f 0x28742408550875f 0x2e402d4db195da) (w 0x4400a4db3848e 0x1db26dac00d0026 0x20c04087970116 0x35e442e476d80f6)) (q (w 0x36de18680ea9af3 0x16d42f382f50c0d 0x36660088d989b73 0xa42679c01119e5) (w 0xc14075439d873a 0x3ac30c893a9b77 0x36be6d788529b7b 0x190a6c5c24b1b15))) (q (q (w 0xbc41cf4dbf950e 0xe720cac19507be 0x16dc11842f18746 0x181a118c2790502) (w 0xe7641f89170b6e 0x37060a881570eb9 0xa426e1c4930acd 0x36f24f6c3af13da)) (q (w 0x172c6bd4dbd8b6a 0xa426bdcc4d0b6e 0x111c2124dc5854a 0x372660783da9b8f) (w 0x372e0ab81510ee5 0x28322e2c5c50501 0x5143b9421f843e 0x17ac2c84dcd827e)))) (q (q (q (w 0x220644082909b9f 0x59a339c67318f5 0x14f43c84dd1826a 0x375629e8dc29ba7) (w 0x1e426ebc5f10c15 0x1343b94dd98a8a 0x2d3603c8b4c9bb7 0x37762e585b70aed)) (q (w 0x221c5508a0d0521 0x221e13f82830582 0x2836040807b0e41 0x377e32785dd0b21) (w 0xa42443c223110d 0xc6418f83070436 0x2d361798b4c9bc3 0x1972502ca0502d5))) (q (q (w 0x1ddc0b545f98bf2 0x378e388842a8eef 0x1a42567cbf9159d 0x1ec1f64bf99a16) (w 0x16dc4438ddd0102 0x1e42443c2230116 0x3772685c5350a76 0x15346ec4de58ad2)) (q (w 0xa442df8dce9bb3 0x17126f3c6110c62 0xc2c480847d1b52 0x3ae12680eb1b7a) (w 0x16522e2c1451b0d 0x101c6724d878bba 0x340e0f28d0299cb 0x1c826dec2330651))))) (q (q (q (q (w 0x17220a8c15102ae 0x124c3c845c98e9e 0x37a61da833a8e9f 0xf226f5c2cd07b9) (w 0x6240de41a18342 0x361e2008d869bdb 0xa426f7c0b501ad 0x165a179c2f305ce)) (q (w 0xe046c64df18832 0x17d41dd8a1c9b1b 0x6560f781949be7 0x375462684991281) (w 0x183c3188da89283 0x16dc2e58941189a 0x26746d48cb49283 0xa426fac5b70b96))) (q (q (w 0xcec30c830b1b9e 0x2dec46b4df7875e 0x235a5bdc5190a46 0x37e628c85311aea) (w 0x2dee2928b7b0fed 0x59a6fdc48f0855 0xb0c4b34dfd825e 0x120424289be9bff)) (q (w 0x123c55449bf8bee 0x32ce65983a09553 0x18b432b848115d9 0xccc4f48cfa9c03) (w 0xf5c2e9839e93d3 0x30443d14cfb8c82 0x381605c82909c07 0x116c703c4dd0f21)))) (q (q (q (w 0x2bb47008943123a 0x15d46c085789c13 0x382e02a85929b03 0x1642706c5dd0c0d) (w 0x88c6f245f58bea 0x383e09787f69bcb 0xbc2661ccc30651 0xe7c6e44aeb95d6)) (q (w 0x4d40978dae9c23 0x384e4ce8c0e9b5f 0x17d26dcc5d31b71 0x183a2fac2910b7e) (w 0x17ac1484e158ba2 0x179c2f488d29c2f 0x386e2e982909c33 0x299270ec3b30521))) (q (q (w 0xb043034a6585de 0xcec16589a89c3f 0x2cda4d4c291075e 0xb2c70f4e218bde) (w 0x17b470386589c3f 0x174c2e88b3712e2 0x381e31689430c86 0x388e31785010c89)) (q (w 0x3672712c2331b0d 0x101433a4d9d8766 0x18c45d682909c4f 0xebc0f04e298c22) (w 0x31962d88c649c57 0x2f1a716c3af0881 0xaac4ad4bc780de 0x12f2718c4631c5f))))))) (q (q (q (q (q (q (w 0x15146c849c5938a 0x37a61298de89c67 0x1a42695c0751a55 0x4345014e3596e6) (w 0x1960328266821b 0x37c2501c0770ee5 0x2f605e80b905a2 0x33c2168c0331645)) (q (w 0xcfc6dd4b23860a 0x354e0f98d5299e3 0x2d5a4b2c34912c9 0x168c67c4b578a96) (w 0x361631c8d8499f3 0x366a0cac34f0329 0xd344434d9b8686 0x367e1828d9e910f))) (q (q (w 0x26fa557c289155d 0xb2405e49bf8be6 0x315e11e8c56817b 0x3aa6b0c6151ac1) (w 0x2461940eb8b6a 0x186c25b857318fa 0x144c18c86150c8a 0x2c5a63ec11d063e)) (q (w 0x167463c4b019602 0x2d360f38b4c962f 0x2e9a63cc0751935 0x1fc41dd8c9b8766) (w 0x18c470d4dbb8c5a 0x377270dc6430c8e 0x1c40b64e378446 0x32ee1bf8cba9c73)))) (q (q (q (w 0x374a71dc6150675 0x11f46a14dd38a6e 0x3ae66f8a9101d6 0x27b61d78aab13d9) (w 0x18b46f98c9b0f45 0x250c5388dc49557 0xede1a083b7062e 0x2a2264dc9850d21)) (q (w 0xc141db4cdf868a 0x28160378a04876f 0xeee2a683bb0bf1 0x14c409c89c51989) (w 0x125624a85668bf3 0x27160f58dd30acd 0x33163f085a90fe1 0x2aec413859b1051))) (q (q (w 0x20942d188a89577 0x16b42d388269a87 0x301c71286529b8b 0x243447885231366) (w 0xcd2712c38b0ebe 0x36e44b84e3d8c32 0xdfc3294db98f46 0x165430c85dd0676)) (q (w 0x12f420081230b26 0x148c478890d1366 0x33dc13588829c7f 0x3aa135c5cb18ca) (w 0x14343234883868e 0xadc35c4e418b96 0xc8444881489c87 0x224659082908293))))) (q (q (q (q (w 0x39162d385a11169 0x44009800d07d9 0x392630886429c8f 0x22ea725c3af0675) (w 0x393e4228e4d8c52 0x39466fe812f1209 0x394e094890502cd 0xf22524c4a71491)) (q (w 0x14144a94e559a92 0x366272cc8af1caf 0x380272dc4fd0a1e 0x23840b34e5d874e) (w 0x398625c84d49cbf 0x254c7264e638aaa 0x399e28288451ccb 0xbae1ed82eb12cd))) (q (q (w 0x259e7318e67115d 0x16b4733cb8d02d9 0x188c4194e6980ea 0x259c7348c5e9cd7) (w 0x39be31188349cdb 0x39c670d82ed07b5 0x2122739c6290e39 0x16b43154e758c46)) (q (w 0x39e631187a69cef 0x317a4b3c9671cda 0x46c0e24c5f9cee 0x2d40f04e6d8126) (w 0x35a73ec53d1cf7 0x39fe05a81e108ea 0xf7a740c6231079 0x31426ffc3d91bfe)))) (q (q (q (w 0x13f459f4e838a46 0x4bc6fb87f6967f 0x1004481824d0246 0x15a42d98a91043e) (w 0x240e4b386291176 0x2112161c2c30521 0x139c32149039206 0x18b428c8e858aba)) (q (w 0x240e481885a9d0f 0x235a744c81311ad 0x2434282891d14b6 0x378c34b4e8b8d22) (w 0x3a362988e509bc7 0x20fa747ce3f0e71 0x38a46268e918c42 0x157c273848712fe))) (q (q (w 0x21242918e8f102e 0x36e41268623107a 0x15a41128a24902f 0x259c40b89029b73) (w 0xfb41f4893a902f 0x38e424f878a9277 0x27c41268df712fe 0x12fc0918df692ff)) (q (w 0x10044bf869111e2 0x2b642b48a91043e 0x2a4225fc623049a 0x1a4441f88f11b26) (w 0x1f8c0978dfd0c42 0x259c4818623097e 0x104c00844bf902e 0xda41ba86d0902f)))))) (q (q (q (q (q (w 0xdb41bd86d092ff 0x12fc2d98ad886db 0x240c735890312ce 0x17743a284ba86f7) (w 0xdec73c44bb8ca6 0x59a1bdc37b0f7a 0xe2c25fcb730d22 0x240e09a8623106a)) (q (w 0x2124135c26b15b1 0x240e1bd89030c46 0x4d43b4869b02cd 0x17a458f8b1292cf) (w 0x37741fc82ff073a 0x188456c8d850ad2 0x188c1cec57f0c72 0x4243b549039206))) (q (q (w 0x240c4b38c5e93e3 0x424519490386f6 0x259e6e8837a8213 0x1a4447a8bdf10dd) (w 0x240c1bd813512ce 0x28ce09a898092cf 0x1414548c91d11ad 0xdfc3d188d69627)) (q (w 0x22cc63a8aec963f 0x101c225842698eb 0x1adc24582430ac2 0x146c29086cd12b6) (w 0xc4c14a83ce9b27 0x364c25e4ddd86de 0x1b3435b82431a8a 0x351609a83210006)))) (q (q (q (w 0x37746a287a311a1 0xdfc09a83290afe 0x31d459e83870702 0x1d0c59e837f026a) (w 0x23d447887110dfa 0x1a5c34c869b0dc2 0x97c6e886930d22 0xdec48189671626)) (q (w 0x2cf41bf87a298eb 0x21cc0b3869111ea 0xdec09a896718ea 0x28ce2918a3292cf) (w 0x247c31489411175 0x1a4447888b90fee 0x14142aa83c51ba2 0x374451986908c53))) (q (q (w 0x12fa314c629115e 0x247459f8e0106fe 0x4d44b3862911ae 0x240c422837b1206) (w 0x1bb434c8c78897f 0x2f7c58f4629905a 0x59c34888f5167a 0x240c1bd813510de)) (q (w 0xe6448f8dfe9283 0x15541e28629167a 0x18a6282891d11ae 0xdfc6448e0911ad) (w 0x1a4447a88f1167a 0x18a44578167026a 0x240c09a832106a6 0xdee4a0837b097e))))) (q (q (q (q (w 0x1ef225fc5b51c49 0xdec314c7a70c46 0x240e1248e1a86f7 0x25624a0c6111bbd) (w 0x12dc2f48bbf1b52 0x184c318862f0b22 0x259e2da85050c22 0x164423e80110831)) (q (w 0x12dc2df83f90b26 0x15a430986310c5e 0x188c4574b1f8b66 0x18545618a1498eb) (w 0x23c448689c70c22 0x2b0e2828b1e938f 0x190a58fc6230fb1 0x2c7c720850512ce))) (q (q (w 0x3dc07785051206 0x3242481cc7506f6 0x2efc25b496783e6 0x324263cc6130c5e) (w 0xb7c1344c9183fa 0x2be430089009a8b 0x94c2f58a8b0ace 0x216c3fb8e1b03d6)) (q (w 0x14642988b1f0c46 0x14141ab837b01ee 0x4400983e68c03 0x334a6c9c3fd07f2) (w 0x1fdc482c12f120a 0x4c1f584b69b53 0x2efe008800d177e 0x375430c81571be1)))) (q (q (q (w 0xa240f58a8b1c5a 0x1d46d485eb04a6 0x188c42d882d1c36 0x180458f85050972) (w 0x13541bd80f706ae 0x38fa300c4b91206 0x398c3004903849a 0x2a2e03a8cd28c03)) (q (w 0x3392481c5b51205 0x2c7e216842b07e2 0x101e031840711d5 0xbaa672c55509a9) (w 0x71467488ed05e2 0xbac0ff84d485d7 0x2b743218613096e 0x188c42d87d90a26))) (q (q (w 0xdec07b80ef0972 0x1a143a142eb8c02 0x254c56c46018196 0xbac4228ce98a0a) (w 0x377e731883c9b53 0x101a175c2eb1b52 0x94c4e344078266 0x18bc25289fc938f)) (q (w 0x100463d4da98a26 0x37fe09a8c889be3 0x39923a7c74f1389 0x3dc31187d90a26) (w 0x38b660e875e9c4b 0x20f42828ac31899 0x87c376872b1bfe 0x16d456c83270ad2)))))))))) (q (q (q (q (q (q (w 0x87e1c581350972 0x20d410f8e2d18bd 0xdec0778e25108a 0x352a10fc2eb026a) (w 0x12dc26a8c3303fe 0x2b744a986430c26 0x3dc31187d90a26 0x87c1bd80ef0972)) (q (w 0x352e5b9875e9587 0x1a6c6ffca271031 0x21141ce8c5f0ed2 0xbac09a821f1586) (w 0xbae2918a22843f 0xf3c1e4838516d1 0x288e5718428873b 0x2b0e10f862311ad))) (q (q (w 0x1e3c2e885351b69 0x1f4c31680e50122 0x14d45df4ae38fba 0x2443c789210ba2) (w 0x3bc561862d01ca 0xdec07b8ae30a26 0x3967318c75043e 0x15421bdc135143d)) (q (w 0x377a2a8c433086e 0x39410f884912f6 0x13f42878d8881cb 0x12f629684bc843f) (w 0x3f600d842f01f9 0x2e523c7c1e71b59 0x287e66b855f162a 0x26ca314c0e50c51)))) (q (q (q (w 0x262c32982331b0e 0x148c47a88f1121a 0x134c63a4ac38716 0x5046db4ae38c52) (w 0x121402d4b95868e 0x18a262fc4130b2e 0x2b8e571883d09a6 0x24526c3c0af01a1)) (q (w 0x1dca48ac3990272 0x31d441e4dad8c46 0x2fae3698bea98eb 0x3842220c2f10881) (w 0x190c32386310ba6 0xbc26dbc7f71b6b 0x377e1eb860f0ba6 0x39424c2c2391309))) (q (q (w 0x13f448e4e1181ee 0x32b472d891c9c4b 0x13f45854e3f875a 0x309c316891d152e) (w 0xbfc1a783d69c83 0x3996687870c9ca3 0x1694039848f0856 0x343c3484e6b880a)) (q (w 0x4e44c24e7982da 0x2cf467e86ec9d1f 0x153c0f04b3d8272 0x153e0598e7f03b2) (w 0x247427e83a11b61 0x12e42aa89430ba6 0x36c631088b499fb 0x149473fc6210fe1))))) (q (q (q (q (w 0xbfc1a483d69d27 0x39246b488909d2b 0x12bc2ba4d699226 0x172c2b485b112a6) (w 0x188464088be9d2f 0x2dcc348816701de 0x5cc74a87c106fe 0x320609c8d1b1062)) (q (w 0x26743038b931c2d 0x172c2b485b11c26 0x32044638621117e 0x2ca25c9c8490aaa) (w 0x3902640c62d152e 0x346e1d68cad0c42 0x385e1a4821b062d 0x4d438a869b13dd))) (q (q (w 0x123c03987c10856 0x29d41eb879d0696 0x30b6616857a9c83 0x20c4720839f0452) (w 0x101430886151c6e 0x172c4a98a971c26 0x21242d08621117e 0xe7c30a8e169c83)) (q (w 0xbfc1a48e9519f6 0x7bc1a58ae899f7 0x13f42878e189c2f 0x16c44a98e130c0e) (w 0x231c31088bf0b96 0x8ba70ccd1b1c82 0x32b2720ca671c26 0x19fc5b443b38766)))) (q (q (q (w 0x5f423780450156 0xb7c0e581cf0982 0x1bb41e386ab0e56 0x8e47478ad50dea) (w 0x1f3a022c3890272 0xdd4691446f91ea 0x5f415e80450bca 0x1aac33d81cb039e)) (q (w 0x2b5437586ed0e92 0x1161c481390472 0xc1c2cb82c70779 0x9c44a3417d8c32) (w 0x123c3cc80d30c06 0x2b4c1178009005a 0xaf6243831d0632 0x3bc4a88dd10f79))) (q (q (w 0x120c23d817d057a 0x11446187a30122 0x17b427388bb0ab6 0x250c48e8a9708c6) (w 0x11bc34887391682 0x1fdc29288c9105a 0x18b43248b010fb2 0x2114703885b17b6)) (q (w 0x1c43cc404590de 0x34240bf8b1e82fb 0x1ab4478870f0396 0x1d0c39c873b002e) (w 0x174c2ad85ab045e 0x118c24780731176 0x4e43cc8a970c82 0x18542738b3f0732)))))) (q (q (w 0x36fc18f885b0402 0x45c3028a9b0632 0x1494464888b0696 0x5fe4168b010fb2) (w 0x377a0e5c2390bf1 0x8a459f84970b72 0xc0c1eb82f11226 0xcf458c85db040e)) (w 0x2c042bf81cb10b6 0xe5c82d0fee 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1491011),(2,1031423831812808852),(3,19949194611137382822494212),(6,119860593524869),(8,119860593524871),(9,119860593524883),(10,702641815212294172),(20,515044718053547161499015979150),(21,2576128490155799620174094440783916),(27,71335183677961894102401192),(34,5172640904625692519671333162508340),(50,10920940892388331929607),(68,92369178460297),(69,1031423831812808851),(72,140204511650014),(88,4422080338314117699579800034803847),(93,1040457422433755271),(94,8523413693229088104591),(95,113260906021007),(114,9335092931777203462169),(116,981886983952621719),(117,8523427204028574392489),(126,1033125766064871907334),(127,1585320401323089951),(132,990879889623326867),(134,8117288054694513614981),(158,212945636025492529259076435972),(161,689133764974657566),(164,76773541869104381845233790),(166,869295894964707481),(168,9297983259302731743356),(175,7896021713497137275014),(178,314467903028214760684908609544),(185,1008912431551160473),(190,79172890468361),(191,42040750319936544003981903724691513375),(202,106114214781081),(203,1013431975908999325),(205,8302025731200729170068),(207,8412530502476195242009),(208,2398355985746165399560),(229,344402977622824941249084388358658219368535),(232,8228238736214193242252),(262,1400689310483095607),(263,77077802650529023699435670),(265,89464348029149190027550728),(268,10773348927599370608644),(271,1139532215585505332),(280,455616342612931225477283119236),(283,1589840494832894014),(288,10846928735012546469894),(289,10847144907794660253702),(304,16912416869),(309,9408979015303270047865),(312,833265998501306502),(323,307041168527758110209454997532),(326,8781695134059420057773),(328,12483674284),(334,1071984268623061157),(336,9408978994413220331693),(343,10551960975468025602070),(346,170427993677839),(351,128452426897000134244352014),(353,105015844151468),(360,108313439338637),(370,106115355779241),(373,1855552871975321687),(376,106115691372716),(377,102266461036689),(391,1148542163887808659),(429,544758600885731275451612209160),(432,3468379737509561810964),(434,124807321968794),(438,14905446626656480772125),(445,819741999438700567),(446,4685968442362645954608),(458,1720444882952609823),(462,122113314269300151913250857),(463,106115691282591),(464,140200686117036),(471,105015642783903),(473,140201625608351),(475,77078356079855239423131801),(477,1148555357825917087),(480,1860056471401144375),(496,80273342496835),(497,101167352160409),(498,12282405017),(499,108311694327940),(500,109411205955716),(501,116008275722372),(502,124804368744580),(507,1459221259950268420),(511,125358017388676),(515,51682885181447),(518,12027736550504854511622),(523,126458200178887),(524,117661570228358),(525,126457663250566),(535,548888),(536,15053020595190753755202),(538,112709740839044),(540,113809252466820),(542,9408974512256620175567),(543,120406322233476),(544,8523265057949247438998),(559,1067447680156934276),(566,12987985065750416711748),(567,1860034479222349855),(584,262472305868950137102397882384),(586,8302034753246746378385),(605,7748727289405614060789395989651518),(606,1540300897656692758),(607,933476611322830979507436396599),(609,1062977069368484009),(621,2287643984011888607240),(637,1026889992595341408),(644,1396163716931960851),(645,1013431975707672733),(650,16980222109),(665,2555846082063747991168796903096350),(679,345764107516461582118808967110381446242440),(680,1008928926440464542),(681,519972560299795235629690440237428496515116),(693,15436906723),(735,1040433780048076967),(736,1144045712428294318),(737,4685864843627626627097),(738,9297875169613139968124),(740,32947139744644019507281964),(748,8449626711987856973988),(749,106115154485408),(753,1648378493358686254),(754,1648386740299874350),(762,77077581330138582339649705),(765,1144045712428351662),(766,140204712665272),(768,13023761630398553096200),(770,106115154485401),(779,124809335308436),(788,1139537711398584407),(815,1751936540138848260),(816,4685909874125201203225),(817,1769950938648330244),(818,1589840493758914615),(819,3449113),(820,1751958533056086060),(821,1823994134176776196),(822,1842008532686258180),(823,7748447747163028619411),(824,188574767759422),(825,31435871731111196889497625),(826,314467903397401868480129982505),(827,3547447),(828,1860056469454905382),(829,13208364209366676987945),(831,3318031),(832,3350799),(834,3547409),(835,544992733879058492),(836,3252501),(837,194065480204296),(838,1697914238821498888),(839,1139540462862188716),(842,227053312335894),(844,3514649),(845,3547417),(846,3318043),(847,3350811),(849,3416349),(851,3547421),(852,3383583),(854,3547423),(857,3350821),(859,3252519),(860,252559716987521837668862312452),(861,3350823),(862,31435871654534059164729352),(864,13023869716791220813832),(865,3481897),(867,3547433),(868,1769972931565568044),(869,14352044320389790793794),(870,1783483730447679532),(871,14499618272979467206722),(872,1819512527466643500),(873,1842030525603495980),(874,12876304794493026664514),(876,1338760365869130634451910846971913),(878,11252991316006586122306),(880,3416373),(881,3449141),(883,1337638912679927846),(884,968389378672681031),(887,292768064666525718),(888,1148557007630377119),(889,572004985794191385),(895,3547457),(896,3252549),(898,3252551),(899,3318085),(901,14942340130748496445506),(903,3449161),(904,3481929),(905,3514697),(907,80273342496875),(908,756685010740740136),(909,14610298737421724516418),(910,1026900988382969956),(911,864771401797632064),(912,1134987379439861884),(913,100615985537171),(914,227055460081734),(915,3449175),(917,3514711),(919,1143994578694602878),(920,140202632290476),(921,2515281262251981717995589676318748),(922,1148548761762881695),(923,963850593599782998),(927,3514721),(928,819735405523927094),(930,1071983720075149383),(931,3449191),(932,3481959),(935,68010194902612202904330360),(936,269902968788186869195566759980),(939,1035908187637710950),(941,684627416702812184),(942,1008886589873487968),(944,3449209),(945,1071984270167023814),(949,810728206269186100),(950,6678482547141717557264),(952,3416445),(953,80273342496888),(955,3837283092686849622024),(956,887296548303675526),(960,83572547723273),(961,725163654659670032),(962,53199193144132843315757192),(963,13909313428480787251208),(967,8117351106189076889745),(968,119860593524856),(977,140204712976574),(982,13208413748962578186278),(983,824242854582845560),(989,869278299422949400),(998,128108541542441),(1007,193520556802065),(1013,711649014467035166),(1022,125359358943328),(1023,13208413748962577801223),(1024,1031430430090764457),(1025,140200685854865),(1026,9408663734191356371094),(1027,238048428613654),(1028,138003474841748),(1029,4685909891719199383574),(1030,193529013477473),(1031,4685909891719199383577),(1032,62870599741582824055120008),(1033,1441221704109490207),(1034,262463237744553761983627837444),(1035,1040451374381850759),(1040,210560637919254),(1052,69824827285535),(1062,8120721449),(1063,1031425481885687956),(1072,125906363785385),(1073,1071984270032773325),(1083,1148541615004549255),(1084,1031424932129874068),(1085,9408668240540568223894),(1087,1148557008301383839),(1088,9408654724793481027741),(1089,8523427204028507168921),(1090,9408654726441876037777),(1091,1139536611954204825),(1092,77078356052838589796892830),(1094,828761849185247365),(1096,139102986289324),(1098,1144039658134380649),(1103,981902380337037398),(1110,1008926177124515936),(1116,1540300897387995167),(1125,1071984270166999175),(1127,8523395679382683246727),(1129,1144034165945630846),(1133,1441187618913443871),(1134,188023401332823),(1135,869296445055221784),(1136,2892057),(1137,3579091739243838603272),(1138,855785096552554646),(1139,15302656096),(1140,1720444882952577055),(1141,3468379737509561810952),(1142,108313439240333),(1143,869294245831450772),(1144,3383639),(1145,3800452665381587591190),(1146,3383607),(1147,4685720713594532995080),(1148,154485544902678),(1149,279253415144636436),(1150,1720444883153903647),(1151,11437274089914821238809),(1152,1071984270166614182),(1153,124830114095224165166227543),(1154,423386195809214472),(1155,423386195406536712),(1156,1026907584580100126),(1157,1040432680737775752),(1158,3383679),(1159,6678442018044948668556),(1160,292768064666525734),(1161,16980345005),(1162,572008835561480223),(1163,1067452076055625780),(1164,9297884160865784561694),(1165,833265441161150488),(1166,17114833116),(1167,725145517147291678),(1168,140204712960220),(1169,8117432152838212714560),(1170,1441187618913329169),(1171,833250051756654632),(1172,138553498476640),(1173,572017632325910620),(1174,4685968444013859700798),(1175,1148555358832697503),(1176,1148555358362935455),(1177,3800484194429417340950),(1178,1148518522441425049),(1179,1139538264443338948),(1180,436900847076171846),(1181,70126220757662196286144644),(1182,2892097),(1183,176478126587984),(1184,115461677083684206663426110),(1185,17114833132),(1186,1720444882952658999),(1187,1148545463832068262),(1188,1400655222267109407),(1189,57429843203460139597349006),(1190,2150175605558518084890695901233196),(1191,106115020169376),(1192,84122639728692),(1193,16980418780),(1194,16980476083),(1195,1143998427991883828),(1196,1139538264174731440),(1197,262470492037476332793191841836),(1198,7932928714643804070023),(1199,101167217746067),(1200,12349513875),(1201,109413554888838),(1202,1148557006153883817),(1203,1013431976714297489),(1204,833250047327371304),(1205,105015844151461),(1206,17114833053),(1207,7010591510958125162646),(1208,140200551833772),(1209,544992733879042096),(1210,3383655),(1211,63777626210742464689619076),(1212,9335052421375286984858),(1213,17114833121),(1214,1148524020133961878),(1215,14905446628856040898589),(1216,227055460081686),(1217,194070111248406),(1218,1860043274644168726),(1219,125354527137816),(1220,138548666081304),(1221,1396185707835744294),(1222,869295894897680544),(1223,571992890830938150),(1224,2629929),(1225,5152286701149998147341654684778638),(1226,1017933926738911410),(1227,274854729019115366590001463342),(1228,3137879),(1229,1441221704109391903),(1230,16980418747),(1231,3837359667078345834504),(1232,3837359668177857462280),(1233,140204713033950),(1234,572008833883758630),(1235,5829855722268025618455),(1236,574467049234049460290119262358),(1237,2150190453584585897409895756611588),(1238,3449129),(1239,3837346153530684653636),(1240,886453928013460628651850924038),(1241,1540300898059345990),(1242,1139531116677685405),(1243,1441221704109449264),(1244,1139534964633067667),(1245,194072325898302),(1246,572010484359241759),(1247,591805161882311353947127013526),(1248,101167352160404),(1249,1126024165750956215),(1250,68010194857576206630625400),(1251,1022614341068124942048802095191),(1252,1026920778719633462),(1253,572008834085085222),(1254,1139534965237235890),(1255,623989487800123290906336002184),(1256,194068164886588),(1257,3579091739246523301948),(1258,106115221414033),(1259,130857454665901),(1260,572010485164728390),(1261,140204578291884),(1262,1071984268556165296),(1263,8781695131860396802182),(1264,31435023104310517017395208),(1265,153941761531912),(1266,193528073035868),(1267,1787965337157812228),(1268,69520355926838725985058984),(1269,106114617499808),(1270,549700692145356836058130727057),(1271,1261030437330010129),(1272,6641535013599545688116),(1273,1071986469256175665),(1274,101167352160420),(1275,3837359667078345818120),(1276,1044961022798503973),(1277,12101532525202183102489),(1278,75566055071195379098968221),(1279,9408830389920510238877),(1280,180871340670984),(1281,5645361291824506896504),(1282,19647332181198187853430801),(1283,92368640614409),(1284,154487894016080),(1285,3579082725447514095624),(1286,9297920205609078169724),(1287,93695551328666361425813529),(1288,4482952329251437458081546318782599),(1289,163279154626568),(1290,56829324605287432133439569433671221335),(1291,1148548761561579679),(1292,7895855029175781105673),(1293,1261038134985170951),(1294,140204713033918),(1295,980554901272097694702830632989),(1296,153933305774085),(1297,99140034721629317116772360),(1298,1044961022799282309),(1299,153934379556886),(1300,226502146990102),(1301,2398346971949840908296),(1302,1261037034399662085),(1303,10920927384338228887560),(1304,1265541734411264025),(1305,15237582615368918556697),(1306,62870636653085369849487502),(1307,3579091736498750930966),(1308,1261037034399776787),(1309,7674624745369370738828),(1310,67102504256071074493677710),(1311,572010483352567839),(1312,120960373522453),(1313,10920927384338228887577),(1314,9371909852130196578344),(1315,137454121574547),(1316,6567757048903082606739),(1317,108203325431501441642864647),(1318,824246153520529555),(1319,7674606730971398152334),(1320,176478126571600),(1321,3579082725450198794288),(1322,1441220604597764125),(1323,8117553768722198667412),(1324,124258908332187),(1325,1720444882482896927),(1326,130857454641328),(1327,2398324448454548594696),(1328,163279154610184),(1329,10920940892388331929625),(1330,7674633752569565028488),(1331,1139511872942645421),(1332,197370860912734),(1333,968374535333118072),(1334,9408852893623049724052),(1335,1148555359033942175),(1336,1026923531727184040),(1337,896317493198864519),(1338,106115624067217),(1339,314470321470415540720478142508),(1340,8781695141208258961583),(1341,138553766936697),(1342,106115221422239),(1343,140203706032305),(1344,101167217918105),(1345,16913301625),(1346,1040432130981879953),(1347,138001058799764),(1348,106115221610656),(1349,1261055727171264537),(1350,4464580488032411901977),(1351,1612398074985766950),(1352,139102985896056),(1353,16980476129),(1354,9408708773487305965734),(1355,16980590821),(1356,1044962122310688903),(1357,9334921797192333394068),(1358,1040457421158686884),(1359,9408911461310067622054),(1360,124806919266468),(1361,1022418282630906004),(1362,1148555356685082799),(1363,127008962560166),(1364,12101532540045590077457),(1365,140204712976543),(1366,8449437547608159715461),(1367,77078356052834191549022383),(1368,828762948898250902),(1369,76473819184913246393303190),(1370,963870386419851397),(1371,9408668240540769550486),(1372,8117310574342186369157),(1373,1035953269896061033),(1374,100617462030469),(1375,139102986281125),(1376,1612345298226176038),(1377,1022608598670229528097451417655),(1378,623980117149097099099533393950),(1379,140202632208556),(1380,9297978755151536250903),(1381,106115221528736),(1382,1130533264211607716),(1383,140202632118431),(1384,8486322015906839584791),(1386,11437373174605322436639),(1387,125356406153316),(1388,15302295673),(1389,1026919679208005684),(1390,16980476061),(1391,12101532542244747280389),(1392,16980590749),(1393,1139537711398125655),(1394,89464348038150891455676424),(1395,101167217918085),(1396,76472970675218802156044448),(1397,869299743725363369),(1398,140204712902846),(1399,9335079442970702160040),(1400,106115355779217),(1401,14647012062339038109700),(1402,14942159953224739758086),(1403,1720444883154198590),(1404,139104060407987),(1405,1261023840260128773),(1406,1585320401323122719),(1407,1072087508416986776079123554312),(1408,16980025501),(1409,981897982155882520),(1410,7932901679850289528979),(1411,968373436358566035),(1412,67962582286406772106685809587392741382),(1413,1026940575633997924),(1414,572010485298987070),(1415,1396149973036507155),(1416,1400689309610598431),(1417,139103321440376),(1418,1585336894333083677),(1419,1612349146651205719),(1420,106115154485412),(1421,9408843898520101027960),(1422,9408979006508787810424),(1424,16980345019),(1425,1031424932129742981),(1426,139653278580857),(1427,125356540370998),(1428,125357211459648),(1429,126455112474729),(1430,140201759989950),(1431,1148555359436914878),(1432,89464348038143194538647559),(1433,13208337187766832390185),(1434,99516138307731),(1435,1148557009173799084),(1436,106115154485405),(1437,125358687854678),(1438,26296424220610443178385433),(1439,139103053660280),(1440,140204712771704),(1441,1004420928095117432),(1442,1396172513025007638),(1443,62870636594536924620849285),(1444,31433842382079911780335624),(1445,16980336797),(1446,6383334645262242160775),(1447,869299193969549462),(1448,1441221708136063035),(1449,869283249304879120),(1450,1396149973036556313),(1451,140204712845471),(1452,1148548761964372158),(1453,572023680109625406),(1454,8412706204990445977757),(1455,15301845112),(1456,16913301624),(1457,968361341193584760),(1458,210015244132399),(1459,1720444882952527919),(1460,14905446628855839596585),(1461,9372080983420290474079),(1462,7084364968207005712532),(1463,120960708673605),(1464,1148524019664019613),(1465,1860034479021023257),(1466,32038895664264827462058000),(1467,1396185707433091110),(1468,106115154485396),(1469,9334876726006049923159),(1470,10920940888539839766533),(1471,1148524020201087152),(1472,1148539963723669685),(1473,9298127387684947132540),(1474,1396146124343336982),(1475,16980590765),(1476,1612345848115683335),(1477,13209454081026391023695),(1478,18858582120),(1479,9298163434072474353694),(1480,1148545463832150192),(1481,345768925541857227811526626779081554165791),(1482,1040432130579177619),(1483,168797668150216573936684183442075429158916),(1484,1139531664151838868),(1485,210015244607582),(1486,1720444882952659003),(1487,544992731194376200),(1488,140203236507838),(1489,19932323944),(1490,120960709066900),(1491,139104999653550),(1492,12101532530699875459097),(1493,14094897809208430542927),(1494,1044962122311065775),(1495,869295345544593583),(1496,19949194611138482535448580),(1497,108312969494662),(1498,1441220604597854239),(1499,12101532540045589946385),(1500,1477288986652753928),(1501,572008834085142588),(1502,1477295583722520584),(1503,8412706209390170570900),(1504,9297974246605583335548),(1505,544992731194376212),(1506,4464580466589988847624),(1507,31433842382078812268691473),(1508,3088713),(1509,120960708026389),(1510,65893578449967793822720146),(1511,990910128676315293),(1512,7932955736241568268447),(1513,76171550976138523995766814),(1514,1720444883154100286),(1515,1396146123605008409),(1516,6789194545579406041221),(1517,17114833069),(1518,66800715437450194964250757),(1519,1396185707835744278),(1520,1540278906014343187),(1521,7637744768021773295756),(1522,855784546460033047),(1523,869295895434625183),(1524,1148539963723473053),(1525,33551602663459632861003820),(1526,869295345544593567),(1527,2941239),(1528,572008834085142576),(1529,31434469665959508711882760),(1530,1148548762098712766),(1531,702630269400129597),(1532,154488296628246),(1533,140204712902839),(1534,238048629997628),(1535,122060220711062),(1536,122408425186410819356295234),(1537,119688342092277903713206338),(1538,10921224649951181709317),(1539,207262103035942),(1540,193528878342238),(1541,9408965499558397796542),(1542,1585335794821480477),(1543,12953534641),(1544,140204712665279),(1545,1540287703248216083),(1546,999917328870326343),(1547,999917328869679127),(1548,99515802632220),(1549,1441187619047546897),(1550,1860056469454905366),(1551,70126220951332925597876358),(1552,314468205850118613582657953800),(1553,2941209),(1554,8117490718327281189009),(1555,17114833101),(1556,7674633752569565028492),(1557,53198639737299335484866695),(1558,71335072983983904251068580),(1559,7895918079571503816727),(1560,1396151622303997977),(1561,130307430326404),(1562,86441664383096057816621070),(1563,1396172513696210991),(1564,421967749342159459622661945971799740268548),(1565,1612345848116158543),(1566,1765480330611507246),(1567,7674638256168252850309),(1568,1441187618913361937),(1569,1585320400517718047),(1570,3088737),(1571,1747456585514975276),(1572,193520556818449),(1573,1396149423549374502),(1574,139105000005852),(1575,140203236270257),(1576,436900847076171798),(1577,207264452165712),(1578,140200686059680),(1579,13208337187765825708079),(1580,1049447026616762533),(1581,62870636653085369849487496),(1582,120960977502356),(1583,69823804943402543954854023),(1584,1044961022799421613),(1585,1585320400987488287),(1586,129757876101284),(1587,55616491367525793297211525),(1588,1540287703718486038),(1589,69520355926838176094994600),(1590,995365343147573310),(1591,33249297426092078395867158),(1592,58337718276893112024162344),(1593,227054990180374),(1594,15033860192),(1595,563003285842878486),(1596,76473819383091972640702612),(1597,1540278906014588953),(1598,139100570427549),(1599,1261037034668236822),(1600,1148557006086283328),(1601,38387195238940657437827097),(1602,140202632143007),(1603,8560068465856640852101),(1604,1540300898059345942),(1605,1860056470931382303),(1606,1585336894333091871),(1607,38386973864503722820165663),(1608,1013431976714281105),(1609,140202833731774),(1610,1720444884026400823),(1611,7563957791726800871560),(1612,68009715161149554038136982),(1613,154485075001366),(1614,10773348927599706152964),(1615,9334921797192333394073),(1616,1720444884026662999),(1617,9408879933364501004454),(1618,5571380636553549897766),(1619,1148557008301646014),(1620,1396185707164459033),(1621,1148548761964232863),(1622,140201625632927),(1623,139105000063133),(1624,1697904892972556313),(1625,1148557008569901247),(1626,129757943029936),(1627,2547999),(1628,3468280650071825137689),(1629,1396220894757969961),(1630,1139538264443338916),(1631,138552827387990),(1632,153933305790481),(1633,4058752127205888016406),(1634,8412471989218493407262),(1635,1144031963700273247),(1636,1261055728110739464),(1637,14093884482798926438455),(1638,8191322758109539254407),(1639,564565342160809266113212563548),(1640,2576128491667288936085707345477676),(1641,1261055726500126728),(1642,17114833125),(1643,193520556818509),(1644,10268639318),(1645,8053768216),(1646,10551960982613777358867),(1647,106115154313369),(1648,1134986279256858705),(1649,1319590975911280644),(1650,14362542177),(1651,122113314174702019414515753),(1652,139103321882745),(1653,188025011888207),(1654,8560329705974398263431),(1655,119687567288493311217205314),(1656,1040432131384615062),(1657,981897982156128310),(1658,990907379897245829),(1659,140203236565158),(1660,89464975227449398050234376),(1661,1139516820744904863),(1662,9408978994411072135255),(1663,1071984270166999111),(1664,8191210140627843072027),(1665,55616823417928518548504709),(1666,69217054412140212074381445),(1667,1062975421308764293),(1669,1148541615004549240),(1670,15089914069593136472110),(1671,227056064118871),(1672,31434469665959508711882777),(1673,38387859353261304466300969),(1674,20771337592410081520240230993746149422),(1675,2535563670948496279326200072478766),(1676,1540287703248461831),(1677,1148557006153703545),(1678,3468379737509964488712),(1679,10920940892388331913241),(1680,62870046285209169761992837),(1682,126457663250599),(1683,38387453493357689371549721),(1684,154487222747158),(1685,2398346971950914674708),(1686,31434469656952309457125384),(1687,126457663250575),(1688,1720444883556900943),(1689,20856405592772658254225414),(1690,30225949706249592599789572),(1691,12101960385859286278169),(1692,1540300898462031959),(1693,12987985065750416695304),(1694,1002816059063685925770140729350),(1695,12101532530699741241369),(1696,15089828501747556081668),(1697,8486511172590022500448),(1698,89464347867006408698503176),(1699,262474118076930293647676858374),(1700,14905541226988472623148),(1701,1697904892435685401),(1702,2251609936497483573855380341899308),(1703,2150175607069896720337866884235308),(1704,67798375979968114178987276804064550971),(1705,1148541614802854033),(1706,1148544913673478303),(1707,6004316231099598000573751083728900),(1708,8412584591855373287478),(1709,945879886450987568304639893526),(1710,9408708772937214402710),(1711,8560329705973257527431),(1712,115461676867485035196833886),(1713,7121271975400583823510),(1714,9297992278594801811480),(1715,1013416031178588313),(1716,1139537714083315878),(1717,59847953106111429574983815),(1718,140203236565190),(1719,1441187619047694365),(1720,9961593115210722435078),(1721,869294244891926676),(1722,1148557008100139191),(1723,140204511649982),(1724,76167972019532010070442038),(1725,1139536614571671721),(1726,129757876101316),(1727,6641575533349660557364),(1728,626467786025566774630070681732),(1729,11806335077677747380245),(1730,9334935305786890158132),(1731,62870046294216368882516103),(1732,981897982156111924),(1733,7010591510957722427527),(1734,14905446628856175190060),(1735,1135026966690889852),(1736,1035947774888738918),(1737,125908712800453),(1738,1044961022799356068),(1739,1044961022799356073),(1740,981897982156013608),(1741,106115154387104),(1742,140200551743647),(1743,77078356052838589461323934),(1744,59243416400319521383055493),(1745,14905446628856040955950),(1746,6198808639032118452264),(1747,68915523942520203527618660),(1748,1139532766213562525),(1749,783720903834050715),(1750,80273342496821),(1751,58337386136381010359820311),(1752,126459139006566),(1753,59848285192545700758487175),(1754,1139531664957112479),(1755,9335043399328665108510),(1756,1044962122512277637),(1757,9408979013654740238366),(1758,170435509936150),(1759,1139531664353304724),(1760,8264965591174996852832),(1761,1013431976714690720),(1762,125355600846953),(1763,12101532537847171039300),(1764,106115624288416),(1765,824246153117728888),(1766,716156463525953656),(1767,1044962122311000230),(1768,1261055728110739476),(1769,1013432525396369528),(1770,1013430876330262687),(1771,1062963875161702575),(1772,1148540514217484408),(1773,752181411314696312),(1774,11807303351597028188180),(1776,828761848916811924),(1777,1265568675265036296),(1778,1139537714687156393),(1779,9335183032362355490985),(1780,8523220018653901873302),(1781,7121271971552091701391),(1782,66499000473372251483439244),(1783,62871780364728738858016904),(1784,1540340479806595097),(1785,1148557008703971487),(1786,139103590539433),(1787,70126220757663846895968406),(1788,76471679358062456069611551),(1789,12101532540045724098568),(1790,1261055726500126740),(1791,10330987421572742193174),(1792,140204712779966),(1793,140204712976577),(1794,837764099362381959),(1795,140204712583288),(1796,140204712640632),(1797,8560329705973257265287),(1798,129757942775919),(1799,711634717660880919),(1800,3468379728164115685401),(1801,139103590424753),(1802,1139538263033880752),(1803,76472970675217152016113817),(1804,5131927522638487228221737203589172),(1805,16980345006),(1806,1148522920018280607),(1807,129757942767783),(1808,1148557005482746028),(1809,139104060399773),(1810,17114833115),(1811,38387195238940657437827113),(1812,9335183032362355581100),(1813,67102135271650004401569934),(1814,1697926882869567510),(1815,433311053604868139712348897324),(1816,512560070679870683213390626860),(1817,77077507507122496574054502),(1818,1265559328208117785),(1819,1139536614974202025),(1820,153933305774097),(1821,1130507972356915350),(1822,1022421581367271574),(1823,9408978994411743731752),(1824,626455997338415892932360183940),(1825,274853518764904977228000968708),(1826,126459139006569),(1827,124809201172684),(1828,16980402396),(1829,6752310066280509202582),(1830,15301804085),(1831,15302295672),(1832,106115624149145),(1833,423386195406520339),(1834,122113314269300151913250860),(1835,16980418785),(1836,139103589826656),(1837,1139532215585407016),(1838,1148557007093506231),(1839,194065480204308),(1840,15033630807),(1841,10201342039),(1842,180876575752279),(1843,544992731194359816),(1844,66523205148692),(1845,3800466180030907883537),(1846,990879889489010821),(1847,105565196853312),(1848,1139531664957358240),(1849,1026900988382969909),(1850,139650057355385),(1851,25233924137),(1852,3800452665379574153224),(1853,67103020796430335752716433),(1854,68009715161141307633746065),(1855,125354929758238),(1856,123157382897760),(1857,572010485164728342),(1858,1585406173833338974),(1859,1585407273547325537),(1860,11807060187454525374495),(1861,84936373893804889251258399),(1862,572004983512440852),(1864,125356406153268),(1865,8412426932879643893847),(1866,106115624247465),(1867,16980435173)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2733475,get4 s2733475 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2733475 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4bc1cc8b731451 0x125c2f4860a857b 0x35a41788b3f0ba6 0xc0c12b8a7307ae) (w 0x42c08f82070ee6 0xcf45bc83050bb6 0x72c46182bd10b6 0x1554416817f0f7a)) (q (w 0xf0a0bfcb010fee 0xa420e5c2890516 0x24746428b3f0766 0xaf66138bdb1bb2) (w 0xef60f7834b193d 0xc145f68ae71c81 0x120e67d833d1632 0x32e2005c00b1865))) (q (q (w 0xe6459e455b81be 0xcd41198ca48bb7 0x7a46da45f98666 0x378c0b646ab8a26) (w 0x1f3e500842a8dd7 0x31346bd862f1b25 0xc9a514cdf51403 0x2fbc33d4a7386fe)) (q (w 0x1204305432b8656 0x2c7e29a809095a7 0x2c6419e8ae7045d 0x45c4774bed860a) (w 0x22a420287ce91df 0x182c09a85b1090e 0x2ebc2f888530c0e 0x1d461682290522)))) (q (q (q (w 0x143c45688ef0f66 0x16b430886150c5e 0x2a5c709899d12a6 0x15346424bef8b96) (w 0x182c24b87949867 0x209a3cac2d505be 0x7d46da4c9f8c42 0x4400680130fd6)) (q (w 0x2e6462c84b6994b 0x36da5ccc6430c26 0x224265cc3c5123e 0x25ec5924d099c42) (w 0x14144898d089a47 0x18e431084fa9a13 0x35a61d68cac89f7 0x35ee27e850f1159))) (q (q (w 0x19ca3aac6b70ea9 0x10143394db78472 0x104c2cb4ddf8472 0x70a2fbc5f704aa) (w 0x1a446694bcd979a 0x38d46fe4de396e6 0xd0c5bf4df58712 0x37f61c58de296ff)) (q (w 0x1a442ca88f11be1 0x4d426d816b0466 0x34762988d1c9be3 0x33f2710c5a51bbd) (w 0x38d64738d1b9a36 0x30ce6568c331c39 0x247270ece351651 0x3a1c0484e3589ce))))) (q (q (q (q (w 0x38ca720c62d0fe6 0xecc6c84e338a9a 0x247464284fd174e 0xece613862d1c66) (w 0x36ec6568e251615 0x18ac3af846f0fe2 0x2c2e61386211b8a 0x215441f83b709a9)) (q (w 0x188c70e8b0b0c42 0x80466f43b78972 0x2e9e3858b689617 0x38646638b930ff5) (w 0x1d46644b938972 0xa241778028995b 0x339c155897e9993 0x13ac38589131122))) (q (q (w 0x157466b848909ce 0x25fc6734cdf8abe 0x122c278856099cf 0x386616b83cc9b77) (w 0x3512673cce7070e 0x38761088d4580e6 0x1ed26b7c3851add 0x22e43f88e17195a)) (q (w 0x1da43af869b11e2 0x32b66e288270c56 0x18140778e690f69 0x209c65688551ab2) (w 0x25fc4b94cad907e 0x1c2c70d8b690556 0x157458a848909ce 0x1cfc5ce8cd70abe)))) (q (q (q (w 0x18ac3af8767121a 0x148c3ea8cad10d2 0x20fc45f8dc51602 0x229c45b887d104e) (w 0xede1db86230c42 0x20744188e3f19f9 0x32b668d8c8090fb 0x11bc07fc73901fd)) (q (w 0x2bd47298d3c99fb 0x35661c78e189a7b 0x16644958e131c19 0x157439d87610c56) (w 0x148c4a984e70b96 0x21f61db881d10fa 0x188c41a8d1b1091 0x2ebc11482909c1b))) (q (q (w 0x385e4ce8e131632 0x250c4398b9310be 0x383670685cb0622 0x1d9c39f8c0912a5) (w 0x16b470685230c56 0x182a43ec3b710fa 0x1d9c16a873f13ca 0x256a4f2c62b12e6)) (q (w 0x15742b0851b0916 0x1d9c1ba83690e7e 0x224c468862b13ca 0xa4415585f10b5a) (w 0x212461684630452 0x185441887dd11a6 0x2a5c4ce89430c22 0x13f428984e70b96)))))) (q (q (q (q (q (w 0x234e31189530a1e 0x2764200858f1655 0x17743b0862b0b32 0x148c2ae892b0e76) (w 0x139c4698a970c22 0x21f61db887d12a6 0x20941db8bef18e9 0x33541db48d390fa)) (q (w 0x276617782909257 0xcea4f2c5ad1049 0xdfc1c588531b82 0x98c3f78233079a) (w 0x1b1c486879514b6 0x1da43af85f10dfe 0x8ac114862b0522 0x188c41e8c2d0422))) (q (q (w 0x184430a8d7b13ca 0x22cc54b899d12a6 0x209446988671256 0x98e1db85cb10fa) (w 0xede100834507b9 0x12da1eec2391985 0x2d9c1e64795822e 0x5b400c81a690fb)) (q (w 0x66353869b01ea 0x5e227bc6d509ed 0x1a457d46d580ee 0x1a60348a2c91a7) (w 0x3322495cb9b11a1 0xb6c1e749e58166 0x148c6874a2d86ea 0x193415d85e294b7)))) (q (q (q (w 0x2e6e32f870295f7 0x31925f7c6231081 0x13ac2ae4c098422 0xbbc2a74c758a36) (w 0x35ee2aa82629993 0x139c30685eb1c35 0x37062af855d090e 0x188c5c9cd1b1725)) (q (w 0x15540b98ad89c1b 0x240c45a4e199af6 0xe6c32948b590aa 0x11bc64088729207) (w 0x1fee72087fa9903 0x37ce1d98df31c35 0x386c04181ed1021 0x32043fd8df30f3a))) (q (q (w 0x1d7c6bd848f1a1e 0x139c2af84871c32 0x18ac3b3873f0aba 0x32061a68de08ff7) (w 0x33ac12187550bc5 0x194c09d82b711ba 0x2ca41c58c1d180e 0x24344788d7b04be)) (q (w 0x1fec70c862b0ebe 0x1d5670c8b288bc7 0x52467888dd118d 0x139c48e885f1092) (w 0x35ec311855d11e2 0x18ac3b3873f0ebe 0x2d9c4bf41498bc6 0x343c31088b48ff7))))) (q (q (q (q (w 0x35ec0a4862b0ebe 0x383449141498bc6 0x139c31c846f122a 0x130c73745e38aba) (w 0x121c2db85cb110e 0x35ec3b3873f0abe 0x17ea261c62b0292 0x20c5278811016a)) (q (w 0xc0425f860903da 0x188c3f1878b1092 0x16dc2e588871242 0x139c2f184c30c56) (w 0x157c2ae8487091e 0x1d9c39f875f1af6 0x12fe0a4856d0c56 0x25a441980eb1081))) (q (q (w 0x12e446e862304be 0x221c315875f11e2 0x3ae25f81491af6 0x5260b981950fc5) (w 0x230225fc17310d1 0x3202261c5bd162e 0x20463f185e3822e 0x2b0436782b71879)) (q (w 0x20fa45ac4c3162e 0x32141d988b50bc6 0x247427385610916 0x584217862d0122) (w 0x242c041879c8767 0x2c5c6c688c705ba 0x25fc2f289730792 0x36ec367870b0ea6)))) (q (q (q (w 0x31f46f087dd0556 0x21244ab88bf069a 0x35ec74983b311a2 0x148c28c8161085e) (w 0x1bfc075851b0a42 0x1cfc3af89750ed2 0x188c3aa862b0ece 0x109400e83f685bb)) (q (w 0x3114315401d8856 0x221c66a88488767 0x148c6bd82dd0c46 0xc1455742dd81d6) (w 0x25a43f287e31022 0x24d459345e384be 0xb7431185e315b2 0x35ec07585190a4a))) (q (q (w 0x178e0758523164a 0x255c43c475599aa 0x1d5442f86231092 0x148c6bd82dd0bc6) (w 0x1ed2075ce6301d6 0x12cc3c742dd8c42 0x1d565758e948bc7 0x3aa3eec2231631)) (q (w 0x18a43db47e58b42 0x1fcc48a88c69023 0x188c0a4487990ae 0x5266bd85551172) (w 0x39d40a48e971391 0x21e46e0873911e2 0x12e417f8195198e 0x35ec40880eb0b32))))))) (q (q (q (q (q (q (w 0x52673787e51a36 0x3940cac7e517dd 0x2fba072c14902c2 0x15d20a4cd7b04d6) (w 0x522135c453089e 0x107c4d941498fca 0x1ce43bd855f0e4e 0x21042918ac3128a)) (q (w 0x166431188331092 0x1f940a480e501d6 0x52625f87b481cb 0x5241118aa11c6d) (w 0x15542d3825f1236 0x52607280eb1af6 0x1ce40b584230abd 0x3ac2918a330d22))) (q (q (w 0x2e4c439441f826a 0x370220fc311083e 0xbfc291837b1306 0x212c42f885719f6) (w 0x35ec6568149083e 0x1f9407280eb0b32 0x107e237875e8293 0x2422229c7391d09)) (q (w 0x2aac28c845308de 0x18b466a8db10122 0x221c6d844bf81d6 0x123c3b648118f6e) (w 0x1ce4119855f0502 0x1ed456189a5069a 0xe2c5f882d50c42 0x35ec2cc88950a46)))) (q (q (q (w 0x12fc4088de501d6 0x5243f280e51af6 0x1ea444389c8897f 0x3940758d7b097e) (w 0x1db666a8db0897f 0x4d43b6880b118d 0x14645b984528edb 0x18b43d1809106fe)) (q (w 0x18846f288be88a7 0x35ec3b68453101e 0x18846f2885488a7 0x52425f845310ae) (w 0x3960728d7b0fca 0x5263f88cfb10d1 0x3aa229c5a70fa9 0x220c31444bf9c8a))) (q (q (w 0x362c6d3476d9bca 0x244c70d83af12de 0x168442047a3867e 0x38f4136833a8fcb) (w 0x21840ca426d8c32 0x6560728d7b097e 0x12fe075862315b5 0x16645ca814b1275)) (q (w 0x12fc55e8cf109aa 0x65407585550972 0x6543b68d7b01ca 0x3960728d7b0972) (w 0x98c075c4d305b9 0x3bc2f88c78832b 0x36bc2b281670c1a 0x12fe17689590a0a))))) (q (q (q (q (w 0x36646798a0f1b21 0xb3c3068493194a 0x256425f83db06fe 0x141432182ed0c5e) (w 0x212c6ef886a8acb 0x1a6c70d8565103a 0x65431587690cee 0x2aec07282630a0a)) (q (w 0x1db61c586868acb 0x134c408c35515dd 0x2b641318505078a 0x3943fe45658aca) (w 0x159243cc4d310e7 0x10144fd45658b72 0x172c54982629107 0x39474045658aca))) (q (q (w 0x22e66748262912b 0x244c484cbed1651 0x98c2b288b90a0a 0x1596131850512a6) (w 0x30ec4d5866d1aa1 0x2b04261821307ea 0x2e6a261c4451496 0x234c0b583f70266)) (q (w 0x2ea422284c30faa 0x101403a8c131106 0x1da4363869b109a 0x1d7c486897511e2) (w 0x36c431587670e26 0x39464f819509f6 0x2cac45c8b010aca 0x656131850512a6)))) (q (q (q (w 0x25fa261cd410e11 0x11fc06b44fb95ea 0x22e625289fe8acb 0x21ca485c1570675) (w 0x20e445f40eb81d6 0x1d5448e814910aa 0x6543118621107e 0x52659488730a0a)) (q (w 0x32c241fc11f0eb5 0x19dc09a838b1ab6 0x24563af890d0ed2 0x2b7a48dcd2310e5) (w 0x94214492180d6 0x2b5c55e87a29247 0x245431087f110aa 0x21cc282891b0de6))) (q (q (w 0x52407581950c56 0x141451441499c8a 0x31cc191858a8f47 0x221c41e432392ea) (w 0x6540a486230f66 0x5240ca87a301ca 0x214c2028a8c8fe3 0x394311883d10c2)) (q (w 0x5243f887a30b42 0x1e8c6d88149832a 0x3940a488a9032a 0x164402c84188293) (w 0xe2c5b941958b1e 0x1fc6513881c8f47 0x190c17684bf07b5 0x2dcc1bf87f10a0a)))))) (q (q (q (q (q (w 0x1da434d875f01ca 0xc842828e1b0c56 0x21cc43c82dd026a 0x21cc28289131732) (w 0x242459340e595b2 0x141448980e5097f 0x2042072cad910e6 0x27ec64f47f1878a)) (q (w 0x165c25b840107de 0x3ac32186110c26 0x1c4c70d85eb04a6 0x1fc40a4862b0ece) (w 0x21cc282887901ca 0x374425f40e595b2 0x18ac3b4869b05ba 0x141456c891310f2))) (q (q (w 0x205c1f440eb90e6 0x392431785d10b2e 0x17ac12986430c8e 0x47c07587f11c36) (w 0x52407280ef0216 0x21cc43c8ad90a0a 0x3ae55f889081cb 0x12fe57a8a210cd5)) (q (w 0x19123eac6210fa9 0x188438e445788ae 0x204612b890a8fe3 0x224240bc5050c85) (w 0x16d440b86111b9e 0x14144898b210b7e 0x17ac7248590902f 0x205c0a448559c36)))) (q (q (q (w 0x2152072c0e510e6 0x37144898b210b7e 0x166443985050292 0x379444a40e581ca) (w 0x5260a480e504c6 0x98e03a8135173d 0x52240bc22b1a0d 0x9f2072c0e51cae)) (q (w 0xa4454c8901058a 0xc2418383e70b7e 0xb160728e4e8293 0x16fe17086690dad) (w 0x4cc030840b11d5 0x10c4275893880c3 0x215673c80f51a82 0xef42fe817f11ad))) (q (q (w 0x1121dec0e50696 0x11618880e5057a 0x235c33a83e510b5 0x1ef41de886f008a) (w 0xb144168405115e 0x2154475467581ca 0x2dec4d084890916 0x167c03a8db710b6)) (q (w 0x232445d882d0fb2 0x101407288af1116 0x19d633a82c51602 0x19d633a80e51185) (w 0x241a42ac38512b5 0x134c3de48738a46 0x26a243cc0e50cea 0x48c7328ba9090e))))) (q (q (q (q (w 0x244c590859f11d6 0x235c68e87f7060a 0x39420280751c0e 0xf343258b16910f) (w 0x1c5438686ff12ea 0x25fc6a08a2a9123 0xfc41fa870b0862 0x1e6416f88911106)) (q (w 0x1464297852d12ce 0x21bc68e87f7110e 0x216c7038bed11ae 0xaac43c80751bbe) (w 0x19d428289131c36 0x1f642dc88c91116 0x22ec2cf82c51602 0x3944618405105a))) (q (q (w 0x1d409a890687eb 0xef424187bd10b6 0x380c46b852302fe 0x84a0bfc0e5105a) (w 0x26b44d985530842 0x1be424488f1121a 0x2c542af8cd70dea 0x386c155866519be)) (q (w 0xe2c63685230b56 0x2c043ec88c91116 0x386a1dec52301ca 0x120e2f485eb167e) (w 0x84c4bf8d4913a5 0x1a6c3638d591a7a 0x139c2ae87430dfe 0x48c0998de91c36)))) (q (q (q (w 0x1d448287f710e6 0x216c18283e50f7a 0x11446b8523077a 0x2324445817f10de) (w 0x1f6441688bb0b56 0xfd416280e51602 0x1e3a022c0e5115e 0x25fc1e4417f950a)) (q (w 0x20c41c5881a858b 0xf967458a8a877b 0x94c1d7860305a5 0x39241aa8e29017a) (w 0x1fdc5498aef0c86 0x20b425c886f07ca 0x386c48984830f7a 0x3941fa84d30c52))) (q (q (w 0x216a1f2c0450a0a 0xcf465c88d71072 0x18a41f28aef1c06 0x14142aa83f509a6) (w 0x1942022c0e5008a 0xa3414843e58726 0x18cc31a8bad0b1e 0x179c62786570c22)) (q (w 0x187c466428d874e 0x167e08f8aac8907 0x210a301c4cf1139 0x120c46446658c46) (w 0x188466a88b68907 0x120e46884831192 0x19d60a788e50cc9 0x161e2de85a10b0d)))))))) (q (q (q (q (q (q (q (w 0x21ce19b83050cc9 0x161e0a785870466 0x21cc1268e771055 0x1d843a385871182) (w 0x19d41bf864f0ef6 0x19922c3c14f0b7a 0x232442c85870682 0x19d61d28a748b0f)) (q (w 0xcd23a3c5e90ec5 0x14ac1bf87f502b6 0x19242de892b0c9e 0x20ac6f288c0866b) (w 0x23023b0c5ad0b42 0x8cc2c282651812 0x1d4266833b0802 0x172c3fa882b02b6))) (q (q (w 0x1464295837f067e 0x2434495864f066a 0x1da43af86c712ea 0x22dc25187610c56) (w 0x232430f8621119a 0xc14324889d0b7a 0x180c33287b91156 0x216444e84830b0e)) (q (w 0xbec14843359192 0x163c02c82588907 0x39443245878b22 0x199660b842a8c07) (w 0x1d9c34d871302d6 0x188c41d47618ed2 0x21661a1896e8feb 0xcea1dfc2cf077d)))) (q (q (q (w 0x188c450487380b2 0x2ba2443c83b10f3 0xfd2448cd9b067a 0x366c72b88910c52) (w 0x2c644e380ea87eb 0x10144618ae30c86 0x1c466088eb0d22 0x14142b18d7511ae)) (q (w 0x1ef409782050f32 0x15541e2891f1bf2 0x2bba075c3f501ca 0xfd619e8e170a0a) (w 0x221a448c4cf1141 0xfd607583f5099e 0x224426787dd0fe9 0x22821fac3f501d6))) (q (q (w 0x3ac3eec8990c42 0x182a075c4cf07ea 0x69406543f588fa 0x22842d48898834b) (w 0x134c07545a99046 0x11cc008841a81d7 0x221e27f88b88feb 0x22562f9840f0b1d)) (q (w 0x6e0b5801b02cd 0x102e11f840b0ce5 0x19ce16d83771a59 0x2b5245cc38b0ddd) (w 0xf40208c35196e 0x35b402c8cf6807b 0x241e2da8de6920b 0x24261158aa31449))))) (q (q (q (q (w 0x1622485c4e90861 0x1ffc0b580410086 0xc340aa80ec8083 0xab419240438956) (w 0x1d5c6f287188fff 0x1dac2d085ad0e42 0x2456311862b0c3e 0x28fa48dc371147d)) (q (w 0x13cc4e9492b86e6 0xc2c60749358a4a 0x25a65fc816a9277 0x25be07b8bf902cd) (w 0x208a4b9c3491bc1 0x39441d49a5833e 0x26ae03a8b9e9353 0x371a4e3c5cb18c9))) (q (q (w 0xa5c2a9444b8896 0x11fc242820e9393 0x11cc20d420f83c2 0x27ee6008d48890b) (w 0x193a4ffc61f0ee5 0x56c4024a0f8726 0x28a60ad89ec9443 0x1942515c67717bd)) (q (w 0x25ac1ef48219042 0x3943b94a4b87b2 0x13cc60c84b6949f 0x141c25b4a8589ce) (w 0x5ac699816c9543 0x39430f87be9557 0x184422a8456955b 0x25f402a8a9488ab)))) (q (q (q (w 0x1cda22bc305067a 0x1c2a0a5c1410296 0x284c1344a958a42 0x122c2778560955f) (w 0x1d1e20787469577 0x2af605a849701a1 0x7ec06c8479019d 0x2afe2e6857488f3)) (q (w 0x29462478a511249 0x2b062908489146d 0x18c11f8c9b02d5 0xa441af833a9587) (w 0x2eb41868a47049a 0x88c73a4ad582aa 0x16b456fc83115af 0x2ba646b862b15c7))) (q (q (w 0x88c4188e6911ad 0x235c3e08e7501de 0x2bac311895695d7 0x187c46c495791ae) (w 0x2b9603a8ae495d7 0x18c03580db13cd 0x2dee60a84289653 0x2b7a5c9c4a307de)) (q (w 0x13443e08b9300ea 0x1d9c5744b9391ae 0x182414e89d8972b 0x18bc6c9848108ea) (w 0x12bc2b986450c62 0x2edc3ce8b9315d6 0x22cc46b84d10f82 0x3b214ec3ef099e)))))) (q (q (q (q (q (w 0x2b8c14e40ed8c2a 0x235c57487670e26 0x235c2e58aea853b 0x18c023816a8903) (w 0x182416785c08f3b 0x158428c8487099a 0x2ba43b3873f0aba 0x8e416a885f0676)) (q (w 0x8441328d1f0466 0x1d430c84e70946 0x35f44638ad71062 0x2e9457184810aea) (w 0x255c26788b3053a 0xa7626887c111ae 0xa74361876515d1 0x9406e8d34853b))) (q (q (w 0x39a4598842902d6 0x1334418840100ea 0x157424585190b6e 0x1b1c389873f0ac2) (w 0x2ba43b487670d36 0x15b425182111126 0x22cc46b84d10f82 0x2e942738599099e)) (q (w 0x12064ab829d0ae2 0x231a2e0c0750ec1 0xa7614e85b10902 0x1d40b586991729) (w 0x13443e0829d0246 0x307a14ec8d715be 0x284c51744819c16 0x13fc006476580ea)))) (q (q (q (w 0xa7459248938a22 0x2bd4673429d91ae 0x284e2d68d1e92af 0xa7445280e515d5) (w 0xc1c607429d91ae 0x11141fb4a2f87aa 0x2b5e2a18d92888b 0x264c2a782c11ad5)) (q (w 0x10ec28b4993815e 0x2dcc07f4adf8866 0xf061e086f481ff 0x3852571cbe30bf5) (w 0x282471c4ae9893a 0x8e44c74a09891e 0x2e4e26887a695d7 0x2fa25cac61f108d))) (q (q (w 0x24ec1eb4b998a96 0x2e7e0c48d889277 0x9c25f4c1e914f9 0x9c62c7859100b2) (w 0x35f24d4c9a91729 0x15825f6cd930b9a 0x3b42724bef9cbe 0x12bc6c985430322)) (q (w 0x2e52076c4a30966 0x87c31f4bf99b0a 0x187c4238917120e 0x16646cb87470b4e) (w 0x1f942b485ad1032 0xc3c2fa4c0995b6 0x3b60a980ec861f 0x2fe407688fd0fc5))))) (q (q (q (q (w 0x15fc2b684cf107a 0x128c18788490e8e 0x20cc315875f121a 0x33b46dc876b15aa) (w 0x30242b485b11b2e 0xdc30f8916861f 0xc3c2d885690ada 0x17d65b3895a806f)) (q (w 0x11b469d8269072a 0x1b1c48687130e7e 0x1da43af87670a56 0x3b4315883d0fc6) (w 0x84426b8075099e 0x15d463283ef1b26 0x20dc01b82930b9e 0x1d1c2b48c091086))) (q (q (w 0xde18788190b62 0x1c4c13289f90851 0x18ac3b487670d8e 0x35b4119840100ea) (w 0x15fc2b688491afe 0x2fe2076c5b10ad2 0x1b3247ec57f0ada 0x283c382829516ca)) (q (w 0x103413382651066 0x119411982570bba 0x10a469f8aa70b1e 0x1dac01d841500ea) (w 0x1c4c47e83ef07fa 0x1d7c3b386c7121a 0x12e4421862b0ed2 0xdc2d885690afe)))) (q (q (q (w 0x3024187881901da 0x160c32640379726 0x2d9c40a40ed96fa 0x9941338b7d052a) (w 0x10360ad84cc861f 0x1ac232c06313cd 0x158240ac7610e0b 0x245e27388fd8766)) (q (w 0x16643f2876315b5 0x141447e883c8ec7 0x121c23b84730ec6 0x106223bc21f09ce) (w 0x2e523b1cd6d120a 0x7c0b6447788ee 0x211200fc067018e 0x1c0400e40c788ee))) (q (q (w 0xde01b8e9088ef 0x27e629583910ca5 0x2b562a185491b11 0x157a0a9c1530ed5) (w 0x151c4d14b938a56 0x16c43a34bf98bda 0x2bee57d86508e8f 0x28a260ac0771b0d)) (q (w 0x12242ac4a2983ce 0x1fc5a345598a4e 0x30661cc8832968f 0x2b6c2d680bb1031) (w 0x279c50f40bb8fca 0xe5457b85f48fcb 0x1a1c3af8297121a 0x14ac1c88bf10c56))))))) (q (q (q (q (q (q (w 0x3d430f87328beb 0x5b40b580dd0cda 0xd0c1184adb8862 0x17403a88190496) (w 0x256c419829315b6 0x20dc5ad839b0732 0x1a6c01d80091086 0x1d7c48683950ed2)) (q (w 0x7ec73842318c56 0x2bdc3e3884706fe 0x243411884eb09d2 0x139c295862b0ebe) (w 0x12242fa88350606 0x157405d88371086 0x14ac624878b19ae 0x55419b40bb9726))) (q (q (w 0x2ecc5d24231861a 0x1dac03f8bd904f2 0x211a5ecc4e70462 0x307e27384f31c36) (w 0x27c261ac51f12b5 0x14ac58649f18236 0x54e0ac8152987b 0x27f2622c3f915b1)) (q (w 0x2bcc38d49fd89fe 0x36cc6d581da98cb 0x79c0ac80af169a 0x27c43bc8ba498e7) (w 0x245c639cc730ef3 0x1e2c39f8b930fc6 0x1004216805d176e 0x1c4c69f8819084a)))) (q (q (q (w 0x133c41e862b0ece 0x13443d388451812 0x36ec2368c64922f 0x245c3e38b151786) (w 0x1ac200840d1066 0x210c41b842d084a 0x2e4c3f187130946 0x302431587670e7e)) (q (w 0x20f442284d10f4e 0x93413e4917899e 0x64c1798c658b6a 0x21042078d8912f2) (w 0x2e9409080351362 0x211c06d8833081a 0x1adc4f3878b15e6 0x1ac20e84e709e6))) (q (q (w 0xfc601805d00e2 0x5b447e855f1032 0x6747348bc31b76 0x1a6c2518843106e) (w 0x1f8c3af89750ed2 0x18ac3b3873f1726 0x211426887a71812 0x245c1f784cf107a)) (q (w 0x1dac10e8038806b 0x29345a6809713e2 0x37b2090ca2902b6 0x11cc63942f389fe) (w 0x362405a80d1018e 0x1e2c0f3805d05e6 0x1cfc5c987e300e2 0x1e9c604862b0ece))))) (q (q (q (q (w 0x133c41e884509a2 0x31ca063c0350f8e 0x6140da876b0822 0x79c02e80b503b6) (w 0x1c43c5809302a6 0x2e920dac4d10f4e 0x31c0da8d8909fe 0x1d9c39f8b930fc6)) (q (w 0x20f44228c090c56 0x1f1c48b83ef099e 0x2e7c0ed40c7806a 0x31cc0ac80af0822) (w 0x79c06384b113e2 0x1f8c02e80710f16 0x18ac3b3873f1726 0x211426887a71812))) (q (q (w 0xd43e384cf107a 0xd43328168806b 0x1c4c3b4869b0946 0x1e9c604862b0ece) (w 0x5a201ac84509a2 0x206403a8ba9182e 0x13443d384a3006a 0x1d9c38987690d36)) (q (w 0xd64228c090c56 0x5a4049805d01a1 0x31e0f3812302a6 0x30fc0dacc290905) (w 0x61c208876b0126 0x31c0ed84cd030a 0x13443d384a3016a 0x302431587690d36)))) (q (q (q (w 0x76a20ec1e7108a 0xbca063c1e7018e 0x2cc4f88291012e 0x27f431b80c7015e) (w 0x79c20e8d890312 0x1a6c26887a70946 0x2114604862b0ed2 0xd4247878b090e)) (q (w 0x3192063c4cf107a 0x2d43b5841b0062 0xc0406c80d7015e 0x16d46438df6883b) (w 0x1dac20d8483849a 0x21f2332c0af016a 0x155c1ba897f1a92 0x34c04681a9034e))) (q (q (w 0x10740f888350cca 0x36c0708833081a 0x1ac18089e715e6 0x2064091803f00ba) (w 0x2f0c0b6871b0e16 0x31c3e38b151cd2 0x1e9c2518843106e 0x1a9c34d86ff09a2)) (q (w 0x1cfc3af890d0ed2 0x2114604862b0ece 0x1e2c244848b090e 0x133c41e8035091e) (w 0x34940fd8564818f 0x13345ec87c7049a 0x20cc4f38343143e 0x49402e806b05fa)))))) (q (q (q (q (q (w 0x2064091812d007e 0x39a45e1816d106a 0x14ac05d85f5191a 0x12243c580c70fc6) (w 0xd4243848b091e 0x1da43b3869b0e7e 0x128c42188370c56 0x20f460484d10f4e)) (q (w 0x2d1a01ac845099e 0x91460f87c703f6 0xd0c0aa8bd90ed6 0xe6419340c78602) (w 0x206441a80c71066 0x121c24485f50f16 0x323466b8c49144e 0x20dc29580bb1726))) (q (q (w 0x1da434d86771086 0x48c31587670e7e 0x5ac232871a818f 0x2d1c3e380f1162a) (w 0x20dc243848b0912 0x300a0d4c0171086 0x3c46dd855f102a 0x362220ec7670e7e)) (q (w 0x1f1c04982f308f2 0xbf40f881a9083a 0x3bc2518843106e 0x1d9c39f87690d36) (w 0x54c03f81230c56 0x302401a80c70fc6 0x1e9c42284cf107a 0xa5c1e6415389a2)))) (q (q (q (w 0xbf6716862a8353 0x33043c581531bfd 0x103441982fd106a 0x48c26480c70fc6) (w 0x1a6c26887a70946 0x133c41e862b0ed2 0x2e7a0a9c8451812 0x10760f081dd016a)) (q (w 0x28a425780970389 0xdfc58788330242 0x289c40c8677083a 0x20dc00387c700ba) (w 0x1e2c00d816b00c6 0x1a6c07781531982 0x2114604862b0ed2 0x48601a84d10f4e))) (q (q (w 0x1dac24380a91a41 0x14ac05d8b930392 0x1cfc35681210fc6 0x36c3e3805d0ece) (w 0x18c41b800701be 0x33043c5801b02d6 0x20f431587690d36 0x1e9c4228c09099e)) (q (w 0x3372090c03509a2 0x1f8c41a852b0722 0x1c09081e703f6 0x6c35688370f8e) (w 0x33043c5816b00c6 0xd431587690d36 0x211460484cf107a 0x287a090c4d10f4e))))) (q (q (q (q (w 0x36ec4f384659806 0x5ac031812101e2 0x1e9c42188370036 0x1cfc3b4869b09a2) (w 0x20f401a862b0ece 0x4864228c09099e 0x2e920c8c1911609 0x103c30f8847043e)) (q (w 0xfbc22287ad1082 0x20cc2158429081a 0x279c579879d0092 0x14ac60187e30e02) (w 0x3bc2518843106e 0x1d7c4ba87690d36 0x4840b18d3b01ba 0x1c4c39f84d10f4e))) (q (q (w 0x20f401a862b0ece 0x11e64228c09099e 0x279c0248bb91749 0x20dc2ae8a1f09ce) (w 0x133c41e8c091086 0x3bc07a8479108a 0x1e9c090816301ba 0x1d9c389873f09a2)) (q (w 0x211460480350c56 0x10ac0248aaa88f3 0x1c6a2b2c48f176e 0x1074244837f15ee) (w 0x1f8c215868903ce 0x409580490202 0x3740b18843106e 0x2aac5bd441d8f8e)))) (q (q (q (w 0x11e42b2878b083a 0x54c09081631a76 0x1a6c48687130e7e 0x18ac3b4875f0ece) (w 0x1e9c2518837006a 0x133c41e8c0909a2 0x31145d24035908a 0x1f1c288884501de)) (q (w 0x18841fb4121806a 0x18c0b580490852 0x3d4232870113ce 0x1c4c39f812101e2) (w 0x18ac3b487670d36 0x13443d38843106e 0x2114267883d1812 0x1e9a090c0350886))) (q (q (w 0x211460484d11cce 0x20dc601870502a7 0x20f426887a71086 0x107601a8443099e) (w 0x11e64228c090765 0x49439f870508c9 0x1f8c3158bc30ece 0x21146048843106e)) (q (w 0x20f40a980350886 0x48426887a7099e 0x1c1423c8a1e8acb 0x54c4218837083a) (w 0x13443d384cf107a 0x11e4232441d8242 0xd42218843106e 0x2102332c4cf107a))))))))) (q (q (q (q (q (q (q (q (w 0x10044228c091362 0x1054241876a8e03 0x25d4419840d0e02 0x2f0c3af8123024e) (w 0x36c33286b70c56 0x54c0318565083a 0x1e9c2518e691032 0x4844228c0909a2)) (q (w 0xde01b88448243 0x1e9c3f183b30175 0x133c41e8c0909a2 0x12746c340bb908a) (w 0x106c02780bb03ce 0x1f1c04c8433006e 0x35201bc0350242 0x76c0c3849d036a))) (q (q (w 0x79c04c8159015e 0x4843e385110ef2 0x31c2664035806a 0x13443d384a30fc6) (w 0x2114267883d1812 0x2eda01ac035006e 0x1d9c273871316de 0x54c077862b11fa)) (q (w 0xd43c58071091e 0x20f460484d10f4e 0x1cca01ac845099e 0xe8c57b861f183e) (w 0xde421883706fe 0x8cc3e38e3b15c1 0x37456d830f162a 0x1d47348a270256)))) (q (q (q (w 0x1a6c70d88591032 0x139c1ca87690d8e 0x210c2fa8835006e 0x323466b8489106e) (w 0x18ac3af890d1726 0x1e9c5ad8c19172a 0xd428c84c708f2 0x133c41e88451812)) (q (w 0x2640e840bb89a2 0x9dc57440c793e2 0x211c53289d506a6 0x7c418184f3183e) (w 0x31c05780d48243 0x7c409087c70132 0x2722063c4e70606 0xf3457b8653056e))) (q (q (w 0x20d41c5876d0cf2 0x210c41b8833018e 0x24343b486ff0a32 0x110c422862b0ebe) (w 0x1ccc38587fa818f 0x2bdc5f8861f0d0e 0x356315875f121a 0x1c2c1bb897f0e65)) (q (w 0x15f413685748243 0x174456c85b71b26 0x2da440c861f108e 0x1c2c2a98121079e) (w 0x15242a187690dfe 0x31243c58487018e 0x18ac3af890d173a 0x122406a838f06fe))))) (q (q (q (q (w 0x2ec3f18ad50886 0xd428c84c708f2 0x2114267883d1812 0x20d441b884309a2) (w 0x30a42f1846081ab 0x211c0f380990ba2 0x139c58a84e90f8e 0x18fc1658e3a8243)) (q (w 0x2e542e88e1b0c16 0x48406a8303006e 0x31243c584e7018e 0x11e4315875f121a) (w 0x30242688519098e 0x1f8c56a8443108a 0x122424380350176 0x20f42ae84cf107a))) (q (q (w 0xd423c8519099e 0xd428c84790abe 0x2e9201ac4cf107a 0x201c3b4403787fa) (w 0xe3468a40bb8c56 0x31e5da83cd079e 0x306a06ac4891885 0xd7416141218716)) (q (w 0x6d6262865c82a7 0x34c06b81f7014d 0x1ec407b87d083a3 0x9de55687bc84db) (w 0xb0e26984cf0f62 0x302a187c57f1169 0x11821d1c41908f6 0x279a1d9c3fb012a)))) (q (q (q (w 0x19ba20ec1250256 0xcbe1828319065e 0x94c53c82cf0675 0x120e0aa841888f3) (w 0x164c2c8833b08fa 0x129c30e835f001e 0xcba262c569060a 0x129c52c84c50216)) (q (w 0x42c18e432f8ad2 0x94c1488229098b 0x36522a9c32f060a 0x11e419b8291062a) (w 0x154c197830501c6 0x8a418e40e38ad2 0xa442418478862b 0x164423e80e3062a))) (q (q (w 0x3c19785530b26 0x42071c3050ad2 0x18742528d93157e 0x106402b833b06be) (w 0x318414883050b1a 0xcbe2f48569175a 0x95c11589ff0e41 0x15e451283e686bf)) (q (w 0x11e42e5835e88f3 0x38c197859304ae 0x11e45d985750ad2 0x15a4197859304ae) (w 0x8ac23c432f81c6 0x16442c7825707d2 0xcbe19780e30ad2 0x1dcc2d687871229)))))) (q (q (q (q (q (w 0x2a9c3ad823300ea 0x8ac38c83e909a2 0x38c23c82110446 0x39da071c569065e) (w 0xd7e03a85ad0d1a 0xcbc07184151abd 0x12a44e640e38ad2 0x38e2d880e2865f)) (q (w 0x39423cc61f105d 0x208a2a9c82d0907 0x8a42ec45658906 0xbc41148b188b1b) (w 0x176631388d48b27 0x328a2bacd930ae9 0xd5a2f1c2570826 0x17d619d8339060a))) (q (q (w 0x25aa2a9c5531045 0x42c41f46538616 0x199616f8a548cbb 0x1b5233cc0f702d9) (w 0x13a44a6468d828a 0x1ade66b855d0abe 0xaee32882bb0c99 0x13e627c85030f21)) (q (w 0x52a0efc18703bd 0x45c32e414b829e 0x4360fb810c8c9b 0x324232ec1f31cf9) (w 0x47c48446d58a1a 0x83e2a6820e8e03 0x220a3b5c11b1a09 0x16f45f547798b4a)))) (q (q (q (w 0x1e2e0f389ec8f0f 0x2b923d3c4031581 0xb7c5e347c78b4a 0x1fee16f8a048fc7) (w 0x1ffa223c4470e65 0xde449a4733872e 0x201e0988ac28fff 0x2312020c59b0081)) (q (w 0x1e8c46c459b8b42 0x20563198b1e8f47 0x164240cc3771881 0x20ce30889db0582) (w 0x59a41ac5ad105d 0x70241bcaf3172e 0x20ba0e0c39f012e 0x1114214483d81ca))) (q (q (w 0x148427b44458856 0x188c46a483f8a36 0x28340bc834d108e 0x210608881dd030a) (w 0x210e1c480751bc5 0x9ea42ccb9b0889 0xd24111880105ca 0x2a0c111884685cb)) (q (w 0x8ac54148018c46 0x44c188831f108e 0x12b409f866e90fb 0xa446c78721030e) (w 0x43c05980b5015e 0x712087c099012e 0x12b63fc81ed08a2 0x12b417984971b1d))))) (q (q (q (q (w 0x4443fc81ed01a2 0x363c1138bdc895b 0x1c840c381890522 0x19be48781bb038a) (w 0x7560e981d51081 0x1fe40f685110379 0x6f41798d8e837b 0x5e4337835103aa)) (q (w 0x2bc05a80b303da 0x6f619083c50ff2 0x1f439081850375 0x1fe405781ed037a) (w 0x6f616f8bf28377 0x75631985450cb1 0x2a0a0a0c1411af1 0x19be46a834d109e))) (q (q (w 0x1c32420c4d302e5 0x1e541f78aa91302 0xc1456488fd09ce 0xc643fc85250c36) (w 0x8043cd8ce1106a 0x134c45881ef105e 0x314c315484f8cde 0x148c62a88d89107)) (q (w 0x220e41a8ce11106 0x1f403b89610e41 0x22c442781791106 0x213e46a866f09a6) (w 0x338447e488382de 0x22c427389d5106a 0x12dc1fe8a7a916b 0x12e430d815f116a)))) (q (q (q (w 0x167c54148b58012 0x134c427866f116a 0x5060a0885c916b 0x50462a883911b1) (w 0x213c45a85c50ff2 0x23f20a0c8d51106 0x1a1416f8925034a 0x1da43cd8ce10dfe)) (q (w 0x20d4390862b00ee 0x1f6c3378961105e 0x20fa0d2c87100ba 0x33842af88fd1a76) (w 0x1cfc389888f119a 0x20fe41a862b0ece 0x20fc03b895f0e41 0x6960d2819d00ba))) (q (q (w 0x694506808b1505 0x20d420f862a8117 0x107e26988b0834b 0x2a52427c3890d0d) (w 0x23f42af84d909e2 0x136631587670e7e 0xb5c2448c7512b5 0x36ec1e6836909b2)) (q (w 0x1bfc1e48a2d19ce 0x39dc3b3873f0ed2 0x6ee0dd84ac9107 0x1b2403682db19f1) (w 0x11c42f287530cc6 0x34641918d0f0a12 0x1b1c33b84050472 0x39dc3af88f10ed2))))))) (q (q (q (q (q (q (w 0x1b61c083870716 0x179c2c385b114f5 0x184446a88c511b2 0x23641bf88c5165e) (w 0x184405e88710716 0x236403688c5165e 0x23341bf838b03c2 0x6943fc8835111e)) (q (w 0x235441788a310e2 0xb1c2398d6a80db 0xa446c7872103a2 0xd740c4818502a6) (w 0x25c08781db03c2 0x1f6c0dd80990126 0x1b460d88830f36 0xd0408b888f119a))) (q (q (w 0x20d40ba817702e2 0x359443881a50ff2 0x1bfc26888a302c2 0x107c1a58e770ed2) (w 0x1b646a834d105e 0x363c119847b1ad5 0x6fc39084ff180e 0x264a05ec1d7166a)) (q (w 0x363c39082910a9a 0x252c2708185030e 0x24c04b810f017a 0x1e6c3ed81bb0132) (w 0x223c4668c1b1106 0x5dc0b88555022e 0x6943fc883502ea 0x228c0b08d6510e2)))) (q (q (q (w 0x39dc3b486ff09a2 0xd34417841f0696 0x6ea05ec06d11aa 0x13ac4ad410f8132) (w 0x1364516855d0912 0x1cc41f415399ce 0x54c3ed810f0f36 0x15342a28d8f0886)) (q (w 0xe2c1c3838111b2 0x1cfc0368519017a 0x1da43b387f90dfe 0x20bc41a8e77034a) (w 0xd340b8817710e2 0x223c4668d650696 0x235420f811702c2 0x5e2036c4d11146))) (q (q (w 0x7942e280bd8116 0x45c0d287f910fa 0xf1403684d11146 0x2f2087c8d5083e) (w 0x235420f81171a06 0x79403684d11146 0xfec30d8794817b 0x3a40df4171911a)) (q (w 0x1e6a074c16f0b8a 0x14940fb87391892 0x22c3fc817908de 0xa3c0b880e9017a) (w 0x45c288810f1bc2 0xf1403684d11146 0x3a621b88d5083e 0x1cfc0a98a2d1a9d))))) (q (q (q (q (w 0x1d9c1c383810dfe 0x20d473b88830ed2 0x3a43ed866f105e 0x45c44788cd0886) (w 0x235420f84d11146 0x13640f68ce081d3 0x1bfc0458ce702f2 0x1fe43b4887d0b8a)) (q (w 0x20bc41a81a51cee 0x223c46687db0cde 0x1b426888a3022e 0x22e46a841f078a) (w 0x185444383bb1b1d 0x1714644888d11b2 0x11bc3fc80bd0246 0x1344451841f11e2))) (q (q (w 0x43c6f080e9078a 0x2f6036808b022e 0x2a7418d87010291 0x20042cc859b0ad2) (w 0x2f43af862b1506 0x22c0878de10512 0x22e03688d5022e 0x45c26881411145)) (q (w 0x22e045887100da 0x1b404583e310b9 0x22e37f8c1a80db 0xcda05ec1ed0d19) (w 0x2dac47440e9860a 0x1632087c8d90ff2 0x18443988d8f07f2 0x2f4c5c78d6903aa)))) (q (q (q (w 0x23120a0c8d90ff2 0x526119823919ee 0x54e0968a31144d 0x19ac57a81271785) (w 0x1a6c46986ff19ce 0xb820b7c62b0ed2 0x2bd436b8e6700ce 0x1ccc4bf86690cd6)) (q (w 0x49c37f8677136e 0x1da41b483750262 0x5bc315876d05fa 0xc8400182fd0262) (w 0x5be2898bce80cf 0x238a0b8ccc70ab9 0x148c15d41a580ea 0x74625c89a88377))) (q (q (w 0x27620ebc36b0ddd 0xe4461e42bb85f6 0x1dfc37f812085fb 0x22e04587428647) (w 0xf22191c3231995 0x146c49c435d8716 0xf8e04b8a3a8777 0x211220fcce31aad)) (q (w 0x16c414644719352 0xa444ed89c2851b 0x1366244855e895b 0x11c210cc2191661) (w 0x2fe410f4035806a 0x20ec30f8847123a 0x74442280351092 0xacc2c54035908a)))))) (q (q (q (q (q (w 0x37c0e441d1855a 0x4bc26040ab8156 0x7261c3866881bf 0x97210fc2a708bd) (w 0x11fc697425d809a 0x384c5388c0e854f 0xd2c6b3894f08bf 0xbfc22f44718406)) (q (w 0x228454b8cce88bf 0x331c3028a810c2a 0x11c444b83df03de 0xd2c22f83d71822) (w 0x162e4a98aee8a13 0xd2c2c584e70a11 0x2392238c47102e6 0x35320a5cb230296))) (q (q (w 0xe5466b855f052e 0x204c4fc8b6715ee 0x1d9c37f890d0e7e 0xe445f887690ebe) (w 0x14261a58c54872b 0xdfc1d68b550fd9 0x142628480348b8b 0x161a2f2c53b1b85)) (q (w 0x161e2f385690b62 0xb541818a1919f1 0x198e4048ae08c0b 0x183423d85970b71) (w 0x227c16784931b86 0x18bc17689eb1b92 0x392470d8b210ba2 0x1414549864312a6)))) (q (q (q (w 0x227a167c035129e 0x2f0229ac5350a76 0x165e1a4897312c2 0x200458c8a8d10b9) (w 0x10142cd806d0f7e 0xb92334c0e5118a 0x165a172c6690b66 0x2a0a127c24f0492)) (q (w 0xb94541459781ca 0x93e33480e5049e 0x20d403a84050d79 0x84403687bf105e) (w 0x95c46282331632 0x25841828ae70e42 0x54456242e5867a 0xb94746885d0ff2))) (q (q (w 0x3bc390845711b2 0xcf44b08b7915ce 0x1b43df885d060a 0xb960858bc082a3) (w 0x22c20a8c15111a9 0x19a60cf85b3899e 0x1b43df8b830b3e 0x19a2337c8a3060a)) (q (w 0x228c3378b4f0b26 0x20bc42e833d02a2 0x1efa0a8c06d0f7e 0x3bc337c06d1cd2) (w 0xc7c11486688d1b 0x12e403687bf073e 0x4b447c8a268cd3 0x1af433487f88d7b))))) (q (q (q (q (w 0xdfc03687bf0d1a 0xe7c114831e8cd3 0x228c09a80ba8d7b 0xdfc03687bf0cd2) (w 0x19a60a88835105e 0x1c84541822b063d 0x1f1a36bc2e50612 0x1b5c18c476d9746)) (q (w 0x34ec23246d785ca 0x18ac3b387130e7e 0x8e43638d568f2b 0x105422288c50e2a) (w 0x1e545c784cd0802 0x2bcc33686b10e12 0xc4433780f515ea 0x128c01d888f119a))) (q (q (w 0x22c40cf80750ada 0x49c09681230972 0x28ba400c06d0f7e 0x20043ed831903d2) (w 0x1efc346812d0ff2 0x20bc26789ab00da 0x54441a806d0f7e 0x20ba334c6d70cd2)) (q (w 0x1efc346c83504c6 0x54433488a300da 0x98e13188a28cd3 0x4b436bcb8d13dd) (w 0x7a40fd87f90f36 0x1b1c6028aa69003 0x2aa44628715082a 0x8c01287210eda)))) (q (q (q (w 0x2c1c3378bb1002e 0x4c409688a30ff2 0x1f6c4478311026a 0x1b5c458806d0f7e) (w 0x1e6c541806d0f7e 0x1b5e5bb8b748cdf 0x19bc3b6c30307b5 0x54441a87db1002)) (q (w 0x19be417806d0f7e 0x43e1d0839f021d 0x20062b485b118c1 0x43c4008b73033d) (w 0x19dc4868cbb118a 0x1efc31587690ebe 0x22c4337837f00da 0x43e41a882f02a2))) (q (q (w 0x1b43df8d4b1145 0x19be267862b06fe 0x62c0cb88770e41 0x1fe40c38dc8832f) (w 0x47428381bf1072 0x19bc26788a303fe 0x54441a87db021e 0x2bc406681969027)) (q (w 0x27bc3cd8e6d0132 0x1a6c40988d907b6 0x7140df862b0ed2 0x4d40ff811d0a0e) (w 0x1b43df84cf1146 0x20d43ed810f0cde 0x228a066c82f02a2 0x4b44d5410f899e)))))))) (q (q (q (q (q (q (w 0x20d403687bf0ff2 0x228a0cbc82f02a2 0x1b43df81510d1a 0x1a6c5798a268cdf) (w 0x39dc734876901ea 0xa9a346c0750f2a 0x48c0f084cd1742 0x23641d68b8f1356)) (q (w 0x223c46688b10d1a 0x128c0e3806d0f7e 0x20bc0cb866f099e 0x65e0668151106a) (w 0x20d403689ab0f7d 0x1a340a0466f905e 0xf14337812d1232 0x1b43df888f119a))) (q (q (w 0x65c3348a8307a2 0x20bc0a88835019a 0x20bc0a8883504c6 0x33646a806d0f7e) (w 0x1c520a0c4ff14ad 0x151c58d41518d0a 0x98e5438034832f 0x300a337c45f07bd)) (q (w 0x2c44654479595e6 0x8f462b82be9027 0x20d61cb82b50bc2 0x178411e8b65057d) (w 0xd215ac397056a 0x152420642bf8c46 0x20fe19e80349077 0x32fa422c93b13d1)))) (q (q (q (w 0x2e0401a484781d6 0x21de59c80349093 0x16c42e58e130c1d 0xcf43aa858a90fb) (w 0x12dc0058bcc867b 0x70c30984e306c6 0x228c12786688017 0x93e03687be8387)) (q (w 0x225a1b1c0e51135 0x39444c44e381ca 0x19a6138860c8b17 0xe766ac8da30739) (w 0x13323aac3770da5 0x266a441c40f0a92 0xa82446c52b127e 0x67c01a42a1874e))) (q (q (w 0x238e29581a4916b 0x23962f4840f0b29 0xf3a262c3090989 0x1dc437e863d0536) (w 0xa6e1bb86930d32 0x32520ebc38103ad 0x7c40f048e9921a 0x17ce2f98b589213)) (q (w 0x243e29583991619 0x305248ac9870f7d 0x5ec0d6491783da 0x246659a8034835b) (w 0x191208bc1170069 0x30ba49ac62f09fa 0x341f5493b826a 0x25366d2882e927f))))) (q (q (q (q (w 0x1f42175ca3305d5 0x29a4afc86506f2 0xa7e06b80d1053e 0x209a4b9c9a5112d) (w 0x2b20cfc8a7033e 0x4b40b5467d8cfa 0x264e08e803492f3 0x24fa4d2c12d144d)) (q (w 0x13ac628493f8022 0x8dc2ae451b8a36 0x1bb434c8168846f 0xe644dd8b9282d3) (w 0xe040e449a98a56 0x26ae15d8c3e8393 0x1e263c48a071bf5 0xc5a4d8ce5b0c85))) (q (q (w 0x187c41649c38452 0x2cac701882e9393 0x2736416862b0c3e 0x247438d84e715f9) (w 0x59c0b580f10e0a 0x1bc43f0812d01aa 0x1e946dd89c9105e 0x1a6c39f855309a2)) (q (w 0x207c4e687690ece 0xd22a9c8311056 0x25b423c46f1950a 0x20b441885530f8a) (w 0x19b420e8a388aa7 0x14a629484310e36 0x20bc3168e5d1361 0xd24d8c81b1392)))) (q (q (q (w 0x154c4d849cd95ce 0x133c2b245539062 0x154c412882d1363 0x2cac3a38dc48aa7) (w 0x1c6414589aa93b3 0x27a639181e71452 0xf241e681d112fd 0x1114594819883a3)) (q (w 0x5ec00c87ad051e 0x78c4bf823304b6 0x7441bf838f0bea 0x1b2c385871b0e06) (w 0x207c40e8dbb162a 0x118c21d81611056 0x1d7c4ba87690dfe 0x18ac3b3873f0e26))) (q (q (w 0x28f221dc7c51052 0x1e244f4843b03e2 0x103c208847308fe 0x1c4c0ad840d0802) (w 0x128c2a4862b0ece 0x35c61f80868877 0x18342e585b88f5b 0x14ac606882f0c16)) (q (w 0x11cc3d681f10fc2 0xa9c0b0841108fa 0x87c31f447d8606 0x121c71d882f01a6) (w 0x2e4c40d8c0d09ce 0x1f14409852b191a 0x12743fa45b98012 0x7c40f080d70a86)))))) (q (q (q (q (w 0x13c02b85b90fc2 0xc0c23e8d250836 0x10043e282a70f12 0x18ac3b3873f0e26) (w 0x2914606883c8b73 0x1d9c39f86491046 0x1c145de49e98c56 0x206c0f88b0f01ae)) (q (w 0x14ac6018c710fc2 0xdfc20d804f16b6 0x27a46dd85b908fa 0x19dc415881f0f8a) (w 0xc0c153873f0ed2 0x18ac3b387130f12 0x11f641684010aa6 0x28d4067804f0909))) (q (q (w 0x1eb2067c2a7012e 0x7622dcc2a7090a 0x2e4c3f0839f0312 0x35c243849d0fea) (w 0x33c2dc804f00ae 0x1e24181847d03f6 0x1c4c2008161054e 0x154c31587670e7e)) (q (w 0xea46e4404f905a 0x103c72d8db48313 0x2724417883d1046 0x1cfc64687e103e2) (w 0x1d9c389804f0f12 0x20b420085530c56 0xa3c0f8818883b3 0x13dc20e8c7e8313)))) (q (q (q (w 0x24846cc84d70e36 0x182c01a88270ba2 0x206c243833d10fa 0x1f844098b9301aa) (w 0xc0c70d85eb0312 0x1da434d882b103e 0x112c27387890e7e 0x154c31587670e26)) (q (w 0x208c207882f105a 0x20b4200804f107a 0x2eac4cb418983b2 0x29140ddcca10376) (w 0x1924415881f1046 0x1d9c39f875f121a 0x1d4c57d447d8c56 0x16e624485570d9e))) (q (q (w 0x1eb673681090e31 0x2e4c3f047f583f6 0x11f420a85b90fea 0x62427984e90f8a) (w 0x1e240ec84e70896 0x1c4c39f804f0afe 0x18ac3af8767121a 0x20ac40f8553105a)) (w 0x4f8802 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1491011),(2,1031423831812808852),(3,19949194611137382822494212),(5,5091471663012079701370606724481164),(6,119860593524869),(8,119860593524871),(9,119860593524883),(10,702641815212294172),(12,15975150599754777567237),(13,153933305790469),(14,99143871166988698312605766),(15,84634842762101855451463685),(20,515044718053547161499015979150),(21,2576128490155799620174094440783916),(26,1474612),(27,1031445275376517253),(30,232759023920552554471440326663),(32,108209191577182775023968263),(33,968374535534575763),(34,139103523110999),(39,60151180725702171841331225),(48,3800452665380647936007),(50,10920940892388331929607),(51,314473343895708086082403016729),(52,1261037035473543173),(54,138550613057660),(68,92369178460297),(69,1589806406750773265),(72,140204511650014),(85,389327891109150978405987316355696630562822),(88,4422080338314117699579800034803847),(93,544992733677674518),(94,6789117975588439728263),(95,113260906021007),(99,53171655395067583412431608611286155295),(102,1135013221117526140),(103,69520577224711166858862737),(106,193520556695583),(111,12617996332615759814681),(113,127008962437301),(114,16979533911),(116,828762948898177174),(117,139103321989303),(118,63476640706440619675851502282241908741),(126,1033125766064871907334),(127,29319845718411576177057817),(132,990879889623326867),(134,990878239953133701),(135,138553565610070),(139,10268876852),(144,11806488200064608313361),(158,212945636025492529259076435972),(160,986376289995956372),(161,689133764974657566),(164,77078319190838247581622311),(165,69218013764448478779613270),(166,869295894964707481),(168,2695441),(169,247720522044137497),(175,7896021713497137275014),(178,314467903028214760684908609544),(180,1400633229484130312),(183,1139528916379541661),(184,12987651859855224610908),(185,1008912431551160473),(190,79172890468361),(191,69823583474383420562505873),(200,8080642276071874658451),(202,8781695141208057888974),(203,1148540514956050552),(205,8302025731200729170068),(207,68917036674622783079759897),(208,2398355985746165399560),(210,3579091739244912386068),(212,1441187619047710765),(214,10478448742390829391884),(218,9408965508355027689662),(221,520009945263137002253722304037166133116994),(222,31434469665955660219686920),(224,544751955003740626332433989777),(225,76170222711481080994562169),(228,14352044306644888641580),(229,1144019320927789214),(232,67133275682090024393903869849162465309),(234,140202430939295),(235,562985691509088278),(239,67102393593621030745907342),(262,1400689310483095607),(263,77076954032733892203765910),(265,89464348029149190027550728),(268,402942841365862934822927186514377579749380),(271,130302598029444),(280,968375087236694163),(283,4685968444013859799102),(288,10846928735012546469894),(289,10847144907794660253702),(295,138550612819992),(302,1035927981531652233),(304,16912416869),(305,138001058529332),(309,1044961022799651021),(310,7895909108658213396501),(312,71939646596776408280121521),(315,10201260056),(323,307041168527758110209454997532),(326,1148544913941995703),(328,12483674284),(333,1265580220942393389),(334,17047003262),(335,515044717463179285298995593348),(336,9408978994412817670317),(339,15436669071),(343,10551960975468025602070),(346,128462463042712374295846959),(349,12483698833),(350,140204712386680),(351,1474681),(353,1843224),(354,122113314174702019548659741),(359,76472860089334898465882164),(360,108313439338637),(366,125354527105048),(370,1135006621899997308),(373,4685909894469454848025),(376,106115691372716),(377,8080394567646874599564),(382,572010485164548127),(391,7261414630130764430353781572075586),(394,1031423832416952468),(401,38386973832963681350393873),(405,272377942209160293484603949078),(407,1139534965237276850),(410,7181353014),(414,1139531664957300917),(429,544758600885731275451612209160),(430,1441221704109490231),(431,544974042382540825),(432,3468379737509561810964),(433,1139537163924217958),(434,124807321968794),(438,14905446626656480772125),(445,819741999438700567),(446,4685968442362645954608),(458,933445176927096136221992689695),(462,122113314269300151913193513),(463,106115691282591),(464,140200686117036),(465,9408965495159814340742),(471,105015642783903),(473,8707854109071897665669),(475,7121298996998213673105),(477,436899747497435206),(478,9371765736939972976680),(479,9372022455321329352886),(480,1445725305683058743),(494,4058752127205888040982),(496,80273342496835),(497,7674624745370176069774),(498,1720444882952609847),(499,108311694327940),(500,109411205955716),(501,116008275722372),(502,124804368744580),(506,1062963875161890992),(507,1459221259950268420),(511,125358017388676),(515,51682885181447),(517,3837386685925652897799),(518,8191322758108935544991),(523,126458200178887),(524,117661570228358),(525,126457663250566),(526,14647012049144898576388),(527,402911604426740728814884456432914455904260),(535,548888),(536,15053020595190753755202),(538,112709740839044),(540,113809252466820),(541,292677233038494966657656471422686453891097),(542,9408974512256620175567),(543,120406322233476),(544,8523265057949247438998),(546,99143871166988697640960004),(547,307041169708493862060008423452),(549,1477237858623922246),(553,1026906485068472348),(554,139103456305349),(555,1148524020133961863),(559,1139516820946329777),(562,980554901272097694701622673437),(566,12987985065750416711748),(567,1860034479222349855),(568,9335016377732310442070),(571,119997989129293641252700230),(572,138549740380200),(576,70126220951332925597876375),(577,92367097618472),(578,126457864577158),(584,262472305868950137102397882384),(586,8302034753246746378385),(598,9408857406568660320428),(605,7748727289405614060789395989651518),(606,1540300897656692758),(607,122414069709916001290829830),(609,11990775497364351410180),(610,12148048019),(620,193520556818511),(621,2287643984011888607240),(625,1139533865389334624),(635,307041169708493860410606764060),(636,123709890871416),(637,2150098845719558013830939430526982),(644,1148524018590228532),(645,1013431975707672733),(650,16980222109),(653,436899197472710678),(660,3122248623636678218380139993803310265511493636),(665,2555846082063747991168796903096350),(666,9408852910117939150934),(679,345764107516461582118808967110381446242440),(680,1008928926440464542),(684,1585336894333091919),(685,28412155085388391460806675),(690,117659019452456),(693,15436906723),(698,8707908163813708087502),(707,9408879935012090527912),(709,1139536064412590180),(710,8449626711987857039533),(713,1031430430359216309),(715,15301812311),(717,1135033558257049705),(719,1031425481885761669),(724,1026938374059794518),(729,138552894521440),(735,32038674262801896899411984),(736,933473892937211103989964546073),(737,4685864843627626627097),(738,767599901274011966332247400473),(740,32947139744644019507281964),(748,16912416821),(749,38386604753960420403027993),(753,9408879933364500881543),(754,1148541614803247264),(761,1148544913673674942),(762,58035449928501311942361238),(763,1040455772629491847),(764,470472832268456805746699124823),(765,1144045712428351662),(766,140204712665272),(768,13023761630398553096200),(769,1139528366354800704),(770,49185776757595423351162303276212625433),(779,124809335308436),(788,1139537711398584407),(806,99515802632216),(809,860288146155643045),(814,8301967182756440096913),(815,1751936540138848260),(816,4685909874125201203225),(817,1139531665158414484),(818,11806479192864413949969),(819,3449113),(820,71939646596776409823649974),(821,1823994134176776196),(822,1842008532686258180),(823,1139516820946329760),(824,188574767759422),(825,37782769078483210838769672),(826,106115154305169),(827,3547447),(828,1261037034668236808),(829,13208364209366676987945),(830,14462598659850004193286),(831,3318031),(832,3350799),(834,3547409),(835,544992733879058492),(836,3252501),(837,194065480204296),(838,21103948867122305313245451450893705241),(839,1139540462862188716),(842,227053312335894),(844,3514649),(845,3547417),(846,3318043),(847,3350811),(849,3416349),(851,3547421),(852,3383583),(853,139101174227101),(854,3547423),(857,3350821),(859,7139717697535322645810782765695020),(860,252559716987521837668862312452),(861,3350823),(862,69218124476438668184379540),(864,13023869716791220813832),(865,3481897),(867,3547433),(868,1769972931565568044),(869,14352044320389790793794),(870,1783483730447679532),(871,14499618272979467206722),(872,1819512527466643500),(873,1842030525603495980),(874,1139534415682314385),(875,51510160965147787008143367013698682896),(876,1338760365869130634451910846971913),(878,11252991316006586122306),(880,3416373),(881,3449141),(883,1337638912679927846),(884,968389378672681031),(885,3837283093786361233416),(887,292768064666525718),(888,63475837256996001871011892),(889,572004985794191385),(895,3547457),(896,1044961019980849285),(898,1787965337627672585),(899,3318085),(901,14942340130748496445506),(903,3449161),(904,3481929),(905,3514697),(907,80273342496875),(908,756685010740740136),(909,14610298737421724516418),(910,1026900988382969956),(911,864771401797632064),(912,1134987379439861884),(913,100615985537171),(914,227055460081734),(915,3449175),(917,3514711),(919,1143994578694602878),(920,140202632290476),(921,1396185707164606511),(922,1148548761762881695),(923,963850593599782998),(927,3514721),(928,819735405523927094),(930,1071983720075149383),(931,127008962699471),(932,3481959),(935,68010194902612202904330360),(936,269902968788186869195566759980),(938,123617277219031559224901678),(939,1035908187637710950),(941,684627416702812184),(942,1008886589873487968),(944,933473892937211103989964414984),(945,1148544913942167758),(946,3726481016212118773782),(949,8449347462419258081413),(950,106115624075409),(952,3416445),(953,80273342496888),(955,3837283092686849622024),(956,12101528030948404568089),(960,83572547723273),(961,725163654659670032),(962,53199193144132843315757192),(963,4095636594410358423596),(964,812139445968763995679772442649),(965,67102135271649454511538321),(967,8117351106189076889745),(968,119860593524856),(970,21103644608692608973194863281422131204),(974,153934245339143),(977,1022615248536987143355796742169),(979,53332153065494),(982,544744398073665397630155407400),(983,824242854582845560),(989,869278299422949400),(995,10920936392636995239961),(998,128108541542441),(999,3837283093786361249800),(1002,125354795540508),(1006,15302574166),(1007,193520556802065),(1009,31434469571377318393446417),(1010,58488607943028570417822764366278213636),(1013,711649014467035166),(1016,1026900988382969977),(1021,2398355975300804952081),(1022,125359358943328),(1023,37782510923156367232720925),(1024,127008962420909),(1025,140200685854865),(1026,9408663734191356371094),(1027,56628540022791),(1028,138003474841748),(1029,4685909891719199383574),(1030,193529013477473),(1031,4685909891719199383577),(1032,8523251546600273862791),(1033,572010482681241625),(1034,140203236532443),(1035,1062975421308903557),(1036,1441220604597739537),(1040,572008833883758614),(1049,77078282337941882249027756),(1050,1052357243690982083009507156015),(1051,36266631649398491095385318849015126654392035491844),(1052,69824827285535),(1053,7933045821429597528223),(1054,756672915240050728),(1055,106115288719412),(1056,106115020169369),(1057,3210026233040562544665),(1058,8486371573100430418088),(1059,8301998709604709507158),(1060,1148539963723669556),(1062,8120721449),(1063,4464580475937112907807),(1066,21103644591356310488466182758950354988),(1068,6652887871751647589935397692555268),(1072,125906363785385),(1073,1071984270032773325),(1081,7342659925882862485639),(1083,106115154288692),(1084,14362001461),(1085,9408668240540568223894),(1087,1148557008301383839),(1088,9408654724793481027741),(1089,8523364151436311257238),(1090,9408654726441876037777),(1091,140202430685341),(1092,77078356052838589796892830),(1094,4685909887870908629023),(1096,15100477526),(1097,121509860581509),(1098,9408884439714182652111),(1103,981902380337037398),(1110,1008926177124515936),(1114,8412152194057900466201),(1116,571992890830938134),(1125,1071984270166999175),(1127,8523395679382683246727),(1129,1261030437598470149),(1133,1441187618913443871),(1134,188023401332823),(1135,869296445055221784),(1136,2892057),(1137,38386973855468483736969236),(1138,1044962121573064870),(1139,15302656096),(1140,1860056472474886199),(1141,3468379737509561810952),(1142,108313439240333),(1143,106115020243097),(1144,3383639),(1145,3800452665381587591190),(1146,3383607),(1147,4685720713594532995080),(1148,154485544902678),(1149,279253415144636436),(1150,544992736026787920),(1151,11437274089914821238809),(1152,1071984270166614182),(1153,14093884489946221633567),(1154,140203236565127),(1155,1139548709937578153),(1156,67102504287595721525436558),(1157,1010196854899879905402200621122),(1158,3383679),(1159,572010485164466207),(1160,292768064666525734),(1161,16980345005),(1162,138553767165976),(1163,7674561691126296838279),(1164,84672462872628),(1165,4685909879623765975069),(1166,17114833116),(1167,725145517147291678),(1168,12101532542244747419653),(1169,12101532525199028715525),(1170,1441187618913329169),(1171,833250051756654632),(1172,138553498476640),(1173,4686035998006323879967),(1174,4685968444013859700798),(1175,1148555358832697503),(1176,1148555358362935455),(1177,3800484194429417340950),(1178,16980476123),(1179,1139538264443338948),(1180,436900847076171846),(1181,963857185367072791),(1182,2892097),(1183,981900731069595794),(1184,115461677083684206663426110),(1185,17114833132),(1186,1720444882952658999),(1187,1148545463832068262),(1188,1400655222267109407),(1189,57429843203460139597349006),(1190,9297915703653281800232),(1191,106115020169376),(1192,84122639728692),(1193,16980418780),(1194,16980476083),(1195,53171269930242354252782666467992838150),(1196,1139538264174731440),(1197,262470492037476332793191841836),(1198,7932928714643804070023),(1199,7896071240446439505981),(1200,12349513875),(1201,109413554888838),(1202,1148557006153883817),(1203,1013431976714297489),(1204,463918592052871176),(1205,105015844151461),(1206,17114833053),(1207,3800421121490753363990),(1208,140200551833772),(1209,68917036823248722171969561),(1210,3383655),(1211,63777626210742464689619076),(1212,1261038134314082312),(1213,17114833121),(1214,1148524020133961878),(1215,14905446628856040898589),(1216,227055460081686),(1217,194070111248406),(1218,1860043274644168726),(1219,125354527137816),(1220,138548666081304),(1221,1396185707835744294),(1222,869295894897680544),(1223,571992890830938150),(1224,2629929),(1225,10537312308),(1226,1017933926738911410),(1228,3137879),(1229,1441221704109391903),(1230,16980418747),(1231,3837359667078345834504),(1232,3837359668177857462280),(1233,140204713033950),(1234,1261038134985220121),(1235,5829855722268025618455),(1236,572010484359159839),(1237,7674683292164526555269),(1238,3449129),(1239,3837346153530684653636),(1240,123706333405224),(1241,1540300898059345990),(1242,1139531116677685405),(1243,1441221704109449264),(1244,1139534964633067667),(1245,194072325898302),(1246,572010484359241759),(1247,591805161882311353947127013526),(1248,101167352160404),(1249,1031425481885761709),(1250,68010194857576206630625400),(1251,139103724937380),(1253,572008834085085222),(1254,101167016222772),(1255,623989487800123290906336002184),(1256,194068164886588),(1257,3579091739246523301948),(1258,106115221414033),(1259,130857454665901),(1260,968387730613411945),(1261,140204578291884),(1262,1071984268556165296),(1263,8781695131860396802182),(1264,31435023104310517017395208),(1265,153941761531912),(1266,62871669679760696973426833),(1267,1787965337157812228),(1271,1261030437330010129),(1273,1071986469256175665),(1274,101167352160420),(1275,3837359667078345818120),(1277,2576128492272046993798201755557932),(1280,1139536614571753641),(1281,5645361291824506896504),(1283,92368640614409),(1284,436899743067701265),(1285,3579082725447514095624),(1287,1720444884026351671),(1288,4482952329251437458081546318782599),(1289,10921017453581997211673),(1290,56829324605287432133439569433671221335),(1291,1148548761561579679),(1293,1261038134985170951),(1294,140204713033918),(1295,980554901272097694702830632989),(1296,9408807852129016660127),(1297,99140034721629317116772360),(1298,1044961022799282309),(1299,153934379556886),(1300,67103315912816914783772817),(1301,1950128462002315286),(1302,1441187617906696221),(1306,62870636653085369849487502),(1307,3579091736498750930966),(1311,572010483352567839),(1312,120960373522453),(1313,10920927384338228887577),(1315,137454121574547),(1316,6567757048903082606739),(1317,869296995013271712),(1319,1139490979067232343),(1320,3579082717203525869585),(1321,3579082725450198794288),(1322,1441220604597764125),(1324,124258908332187),(1325,1860056472005386327),(1326,130857454641328),(1327,2398324448454548594696),(1328,163279154610184),(1329,10920940892388331929625),(1330,7674633752569565028488),(1331,1139511872942645421),(1332,197370860912734),(1333,968374535333118072),(1334,9408852893623049724052),(1335,1148555359033942175),(1337,170437120548886),(1338,106115624067217),(1339,314470321470415540720478142508),(1342,106115221422239),(1343,140203706032305),(1344,101167217918105),(1345,16913301625),(1348,106115221610656),(1349,1261055727171264537),(1350,4464580488032411901977),(1351,1612398074985766950),(1352,139102985896056),(1353,16980476129),(1355,16980590821),(1356,1044962122310688903),(1357,9334921797192333394068),(1359,9408911461310067622054),(1360,1013425378033901716),(1361,1022418282630906004),(1362,1148555356685082799),(1363,127008962560166),(1364,12101532540045590077457),(1367,31433842382078812268707848),(1368,828762948898250902),(1369,76473819184913246393303190),(1370,963870386419851397),(1371,9408668240540769550486),(1372,8117310574342186369157),(1373,193522435891277),(1374,7637672709877039988872),(1379,140202632208556),(1381,106115221528736),(1382,1130533264211607716),(1383,140202632118431),(1384,8486322015906839584791),(1385,1062972121566273712),(1387,8449613206687204286623),(1390,16980476061),(1391,1135030266232430748),(1392,16980590749),(1393,5152323844186031364923433679986828),(1397,4685936901222000156713),(1398,140204712902846),(1401,14647012062339038109700),(1402,14942159953224739758086),(1403,1720444883154198590),(1404,139104060407987),(1405,14094960859603549274190),(1406,1585320401323122719),(1407,1072087508416986776079123554312),(1408,16980025501),(1409,981897982155882520),(1411,968373436358566035),(1412,67962582286406772106685809587392741382),(1413,106115154256017),(1414,572010485298987070),(1415,1396149973036507155),(1417,139103321440376),(1418,1585336894333083677),(1419,1612349146651205719),(1420,106115154485412),(1422,9408979006508787810424),(1426,139653278580857),(1427,125356540370998),(1428,1788009870600118281),(1429,126455112474729),(1430,140201759989950),(1432,89464348038143194538647559),(1433,13208337187766832390185),(1435,1148557009173799084),(1437,125358687854678),(1438,26296424220610443178385433),(1439,139103053660280),(1440,140204712771704),(1441,1004420928095117432),(1442,1396172513025007638),(1444,31433842382079911780335624),(1445,16980336797),(1447,869299193969549462),(1448,1441221708136063035),(1449,869283249304879120),(1451,140204712845471),(1454,8412706204990445977757),(1455,15301845112),(1456,16913301624),(1457,968361341193584760),(1458,210015244132399),(1460,14905446628855839596585),(1462,7084364968207005712532),(1463,120960708673605),(1464,1148524019664019613),(1468,106115154485396),(1470,10920940888539839766533),(1471,1148524020133920937),(1473,9298127387684947132540),(1474,1396146124343336982),(1475,16980590765),(1476,1612345848115683335),(1477,13209454081026391023695),(1479,9298163434072474353694),(1480,1148545463832150192),(1483,168797668150216573936684183442075429158916),(1484,1148536115432775837),(1488,140203236507838),(1489,19932323944),(1490,120960709066900),(1491,2150158270771006118245676664365097),(1495,869295345544593583),(1496,19949194611138482535448580),(1497,108312969494662),(1498,1441220604597854239),(1499,12101532540045589946385),(1500,1477288986652753928),(1501,572008834085142588),(1503,8412706209390170570900),(1505,544992731194376212),(1506,4464580466589988847624),(1508,3088713),(1509,120960708026389),(1511,990910128676315293),(1512,7932955736241568268447),(1513,76171550976138523995766814),(1514,1720444883154100286),(1515,1396146123605008409),(1517,17114833069),(1519,1396185707835744278),(1520,1540278906014343187),(1521,7637744768021773295756),(1522,855784546460033047),(1523,869295895434625183),(1524,106115221414045),(1526,1040457422635385037),(1527,3579082725447514112020),(1530,1148548762098712766),(1531,702630269400129597),(1532,140204712845519),(1533,140204712902839),(1534,238048629997628),(1535,122060220711062),(1536,122408425186410819356295234),(1537,119688342092277903713206338),(1539,207262103035942),(1542,1585335794821480477),(1543,12953534641),(1544,140204712665279),(1545,1540287703248216083),(1550,1860056469454905366),(1552,314468205850118613582657953800),(1553,2941209),(1554,8117490718327281189009),(1555,17114833101),(1557,53198639737299335484866695),(1558,71335072983983904251068580),(1560,1396151622303997977),(1561,140201625485471),(1562,17614238573113873849913672600012554271),(1563,1396172513696210991),(1564,421967749342159459622661945971799740268548),(1565,1612345848116158543),(1567,7674638256168252850309),(1571,1747456585514975276),(1572,193520556818449),(1573,1396149423549374502),(1574,139105000005852),(1575,140203236270257),(1580,1049447026616762533),(1581,62870636653085369849487496),(1582,120960977502356),(1583,69823804943402543954854023),(1585,1585320400987488287),(1587,55616491367525793297211525),(1588,1540287703718486038),(1589,69520355926838176094994600),(1590,995365343147573310),(1591,33249297426092078395867158),(1595,563003285842878486),(1597,1540278906014588953),(1598,139100570427549),(1601,38387195238940657437827097),(1602,140202632143007),(1605,1860056470931382303),(1606,1585336894333091871),(1607,38386973864503722820165663),(1608,1013431976714281105),(1609,140202833731774),(1610,1720444884026400823),(1611,7563957791726800871560),(1612,68009715161149554038136982),(1613,154485075001366),(1614,10773348927599706152964),(1615,125355600846888),(1619,1148557008301646014),(1621,1148548761964232863),(1623,139105000063133),(1625,1148557008569901247),(1626,129757943029936),(1630,1139538264443338916),(1631,138552827387990),(1632,153933305790481),(1633,4058752127205888016406),(1634,8412471989218493407262),(1635,1144031963700273247),(1636,42207532655818064186526380050776989832),(1637,14093884482798926438455),(1638,8191322758109539254407),(1640,2576128491667288936085707345477676),(1641,1261055726500126728),(1642,17114833125),(1643,193520556818509),(1644,10268639318),(1645,8053768216),(1650,14362542177),(1651,122113314174702019078856733),(1654,8560329705974398263431),(1655,119687567288493311217205314),(1656,1040432131384615062),(1658,990907379897245829),(1659,140203236565158),(1660,89464975227449398050234376),(1661,1139516820744904863),(1662,3579082729298489434143),(1663,1071984270166999111),(1664,8191210140627843072027),(1668,140204712927415),(1669,1148541615004549240),(1670,15089914069593136472110),(1671,227056064118871),(1672,31434469665959508711882777),(1673,38387859353261304466300969),(1674,20771337592410081520240230993746149422),(1675,2535563670948496279326200072478766),(1678,4685864846374794895368),(1682,126457663250599),(1683,38387453493357689371549721),(1684,154487222747158),(1685,2398346971950914674708),(1688,1720444883556900943),(1691,12101960385859286278169),(1692,1540300898462031959),(1693,12987985065750416695304),(1695,12101532530699741241369),(1697,8486511172590022500448),(1698,10920940901734180749329),(1699,262474118076930293647676858374),(1700,14905541226988472623148),(1705,1148541614802854033),(1706,1148544913673478303),(1707,6004316231099598000573751083728900),(1708,1441221704109383721),(1710,9408708772937214402710),(1712,115461676867485035196833886),(1713,7121271975400583823510),(1716,140201625657503),(1717,59847953106111429574983815),(1718,140203236565190),(1719,1441221704109482013),(1720,9961593115210722435078),(1721,869294244891926676),(1723,140204511649982),(1726,129757876101316),(1728,626467786025566774630070681732),(1729,11806335077677747380245),(1734,14905446628856175190060),(1735,1135026966690889852),(1737,125908712800453),(1740,981897982156013608),(1742,140200551743647),(1743,77078356052838589461323934),(1744,59243416400319521383055493),(1745,14905446628856040955950),(1748,1139532766213562525),(1750,80273342496821),(1757,193520556679197),(1758,170435509936150),(1759,1139531664353304724),(1762,125355600846953),(1764,106115624288416),(1765,824246153117728888),(1766,716156463525953656),(1767,1044962122311000230),(1768,1261055728110739476),(1769,1013432525396369528),(1770,1013430876330262687),(1771,1062963875161702575),(1772,1148540514217484408),(1773,752181411314696312),(1774,11807303351597028188180),(1781,7121271971552091701391),(1783,62871780364728738858016904),(1784,589329584920166268654061821960),(1786,3210026233039891406868),(1790,38386604798997516188327944),(1792,140204712779966),(1793,140204712976577),(1794,837764099362381959),(1795,140204712583288),(1796,140204712640632),(1799,711634717660880919),(1800,3468379728164115685401),(1801,139103590424753),(1805,16980345006),(1806,10921215642753537744913),(1807,129757942767783),(1808,463918594066292761),(1809,139104060399773),(1811,38387195238940657437827113),(1813,67102135271650004401569934),(1815,433311053604868139712348897324),(1816,512560070679870683213390626860),(1818,17114832989),(1819,1139536614974202025),(1820,153933305774097),(1821,1130507972356915350),(1825,274853518764904977228000968708),(1826,126459139006569),(1827,124809201172684),(1829,6752310066280509202582),(1830,15301804085),(1832,106115624149145),(1833,423386195406520339),(1834,122113314269300151913250860),(1835,16980418785),(1836,139103589826656),(1837,1139532215585407016),(1840,15033630807),(1841,10201342039),(1843,544992731194359816),(1844,66523205148692),(1845,3800466180030907883537),(1849,1026900988382969909),(1851,25233924137),(1853,67103020796430335752716433),(1855,125354929758238),(1857,572010485164728342),(1860,11807060187454525374495),(1866,106115624247465)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2733475 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2aa0c4c52b0729 0x1c1420e8167055e 0x20ba055c06b00c6 0x135c2748d99184e) (w 0x2f3c294803483b3 0x10ac49083ef00c6 0x1a6c2ab801d084a 0x1c4c22584e70ed2)) (q (w 0x9420e401d8ece 0x2ac214816d02d6 0x31c3408703003a 0x13dc21886cb0e36) (w 0x1da4356869b0dfe 0x6743b387130896 0x3540c4883103b2 0x30439f882b103e))) (q (q (w 0x18ac3b387130f12 0x76200804f103a 0x743f081e70f59 0x1c4c20084e70f12) (w 0x103c416862b0ece 0x258c15f401d882a 0x1d4c57d88308157 0x11b42ab86cf123a)) (q (w 0x2ac5d283ef084a 0x24342bf882b103e 0x112c273873f0ebe 0x18ac3b387130802) (w 0x20bc2758415105a 0x135400e87c509e6 0x40200ec1610aaa 0x1c14214816d004a)))) (q (q (q (w 0x4065f08cef0d12 0xdc1fd82f3177d 0x224c0498cf503b3 0x105458384a30e32) (w 0x4740808823081e 0x1da434d882b103e 0x122c2ae875f11e2 0x67439f801d0ac2)) (q (w 0x1d9c389878903ce 0xd4200882d0c56 0x24c0ec8ba48203 0x4020ecc1e71126) (w 0x10a2080c82d0c46 0x300c1f78bb31652 0x2d5c72d8831174a 0x20ac40f894d16da))) (q (q (w 0x122c2ae87130802 0x15840808415081e 0x18ac3b3873f003a 0x584027881d105a) (w 0x2d5c07183bc8203 0x187c310882f104e 0xd405581010d0e 0x20b43f084150c46)) (q (w 0x20b42b2804f103a 0x179c4d184788157 0x14640558c8d1062 0x1d9c39f801d0aba) (w 0x20c200ec82d0c56 0x207c415818912da 0x2ae027881d0c56 0x1574273891d08f1))))) (q (q (q (q (w 0x62441887670e7e 0x20ac027881d0c56 0x36ec3674101903e 0x2ac12087c50d6a) (w 0x1614417879d056e 0x147c30f8c310b12 0x20ac40f80d50202 0x19dc00e88290802)) (q (w 0x1d7c4ba87690d36 0x207431587670e7e 0x192c0e840ab809e 0x4066dd870b0a66) (w 0x1e3c1aa82890f15 0x144c08e8c7d0992 0x20f441181010f8a 0x188c2c28b8b006a))) (q (q (w 0x1bfc200882b103e 0x1cfc3af89750ed2 0x1f8440e862b0ece 0x20c428e8519105e) (w 0x74414816116ae 0x18ac3b387130f12 0x2ac3f08401009e 0x40641e8823105e)) (q (w 0x48c2fa843b1a49 0x2f0c418837f077a 0x1c2c5cb891d03a2 0x584415881f09d6) (w 0x1bfc00e88290802 0x1f843af89750ed2 0x20f4411882f0156 0x12242ae84e719ae)))) (q (q (q (w 0x1d9c39f81010abe 0x1ac027881d0c56 0x11ec0ef411d80c6 0x2641e68d9906fe) (w 0x35c06882d50576 0x4743e281e7136a 0x1bfc00e82a700ba 0x100438987890ed2)) (q (w 0x208c41780ab0fc2 0x4042af8487107a 0x207431587670e7e 0x2f2c0b6401d809e) (w 0x1574273801d0852 0x100441e88230202 0x1cfc38987690d36 0x7630f862b0ece))) (q (q (w 0xeea027c54b159d 0x148426c40ab89d2 0x40639f87de81a3 0xd208ec5491b31) (w 0x174454941df8612 0xabe1dc81d48483 0x2a3215fc0e51199 0xd2179c4050b42)) (q (w 0x3dc6ee43098696 0x28d40e981c08697 0xd20e0c39f05ee 0x86c01a41d3844e) (w 0x89e18b80348437 0xd217bc31b0069 0xc7401a43178632 0xc6e18f80348633)))))) (q (q (q (q (q (w 0xd208cc1190069 0x40c01a4107820e 0x42e08580348207 0xd2089c1130069) (w 0xd2401a411f823e 0xc7e1a68034863b 0xd2110c2210069 0xd0401a433f867e)) (q (w 0xc1618280348683 0xd2183c3070069 0x8a401a42238446 0x8ae11580348453) (w 0xd4a1a4c31106ad 0xc441a8434d8622 0x8b6188822c86a3 0xd21a9c9f50069))) (q (q (w 0x299c01a435792fa 0xeee55b8034872b 0xd21decab10069 0x2c1c01a44299546) (w 0x57e0af80348897 0xd2236cb4f0069 0x2c6401a447996f2 0x13265d7803488fb)) (q (w 0xd228fcb6d0069 0x1401a452996ba 0x154e4428034800b 0xd20b9c1730069) (w 0x258c01a45579602 0x162663580348acb 0xd22dccab30069 0x270401a45f594da)))) (q (q (q (w 0x1a0646f80348c97 0xd2344cd9f0069 0x220401a46b599e2 0x1b3e43080348d97) (w 0xd23a9c94f0069 0x36fc01a47899536 0x1fd64b280348f5b 0x3602413cc7d0069)) (q (w 0x38dc01a483d8622 0x21f6477803490c3 0xd2440cc2d0069 0x33ec01a48859d2a) (w 0x205e40b80349127 0x18a2380c7010069 0x35cc01a43118622 0x237e54080348c53))) (q (q (w 0xd2477c9610069 0x38c01a445788ae 0x164e2c9803481c7 0xd22c6c58d0069) (w 0x193401a4315862a 0x167e2cf80348c9b 0xd2074c0e90069 0x5bc01a406d80da)) (q (w 0x52e0a5803482df 0xd2127c24f0069 0x11c401a466f8cde 0x2106420803488e3) (w 0xd20e1c1c30069 0x131401a46bd8d7a 0xb961728034898b 0xd222fc45f0069))))) (q (q (q (q (w 0x33401a433d867a 0x20064008034819b 0xd2490c9730069 0x270c01a419f833e) (w 0x253624e80d8806b 0x19e22c3c5871135 0x188c442467980e2 0x24ec66088f906fe)) (q (w 0x214410281f50f26 0x211e17f83df108e 0xc72420c6231081 0x21043d888470c46) (w 0xb3c65f48419046 0x253e66a88a4908f 0x18720b4c1690651 0xc62194c635060e))) (q (q (w 0x25d45994961860e 0x1d561b5875492c7 0x259626e84510f21 0x1ef24b9c0f11ca5) (w 0x7ac285497d85ba 0x142610085088a17 0x265e31985410ca9 0x24ce09c85251265)) (q (w 0x22c24d1c5a10c55 0x133c301410f821e 0x133c42849c181d6 0x188c23649c19382) (w 0x219c3f7885302b6 0x270608789c1112e 0x70a066c6230199 0x33425c83430c46)))) (q (q (q (w 0x2704072885d10e2 0xdfc1c7839b072e 0xe5e07188b4819b 0x336a1cdc2ff16fd) (w 0xbb41eb49c18c3e 0x8a418383a10522 0xc2408b831b062e 0x11c62388cbe9387)) (q (w 0x27024e4ccd910ca 0x28b442a49c182c2 0x16a242ac3c91ab2 0x161e41185a30b0e) (w 0x21e431089c31131 0x77c52445a99142 0x22844138cbe9387 0x21441bf814a93d3))) (q (q (w 0x16b4450884f0d0e 0xb7c0398bc48297 0x1cdc05e87930b5a 0xc6c47782110456) (w 0x1fb445089c9022e 0x213c0028822909f 0x45c002484f822e 0x22840a589c8800b)) (q (w 0x52e0028823109e 0x39dc44b8189129d 0x27a44af88a309a6 0x213c00288230296) (w 0x21d444e89c9078a 0x394442240059142 0x16a4432414b868a 0x188c3fa8cbe8b53))))))) (q (q (q (q (q (q (w 0x8c57947f590ca 0x289c73484890e36 0x228c44d84e90f8e 0x2274490891d0b62) (w 0x1b1c34d882310ea 0x157431184e70aaa 0x196c28c855f19ae 0x18ac3b487670e7e)) (q (w 0x17142cc87b110a2 0x214431587690cee 0x8e30685990f62 0x14d42e685d11505) (w 0x8c44b860b0cb6 0x18ac3b486770b8a 0x18342cc87b110a2 0x1d9c39f880c8047))) (q (q (w 0x126429a45c59cee 0x14d632d85c5112e 0xeac49d85870175 0x214429a837f075a) (w 0x181205dc8230f62 0x313c2c3889b1746 0xbb6411885105da 0x1ec417680bb0045)) (q (w 0x234c037841e8047 0x2dc440187d10f26 0x1b1c4ba867b0c46 0x24ec09881270d36) (w 0x18ac66187690ebe 0x17bc44d85870472 0xbb401185dd0bce 0x21d442887f51046)))) (q (q (q (w 0x8e2d487b110ca 0xe9c2f386230b11 0x1bc50e8cbe80df 0x2cdc65f406f874e) (w 0x219403782890bde 0x2194011839b0046 0x7d453e40239142 0xc0c10283de80df)) (q (w 0xe6447c89ef0f26 0x214403787ed1276 0x117c65f40bb9046 0xfe405142ed87ae) (w 0x47c30c857b0552 0x1af401a85cf0452 0x29f417683d3073e 0x204c3f68be913aa))) (q (q (w 0x214405d88971242 0x301c31540a39142 0x200444d85a30472 0x248440987ed073e) (w 0xdfc41188a5112e 0xbb642388a08177 0x21e442883d10176 0x23e44f740bb9142)) (q (w 0x1fb449d87930732 0x214417681f5040a 0xe6e2d6868c85db 0x21d444e81e90fa2) (w 0x32fa1d5c8130fda 0x24841d583db1c26 0x28c05d82ed112e 0x214441188791142))))) (q (q (q (q (w 0x172c2ba40a3914a 0x138a05dc5171c8e 0x24ec42842ed8a0a 0x13f405d437b86f6) (w 0x129449f40bb8a26 0x138c49443ab894e 0xf4e02b887287a3 0x107e2e782290af9)) (q (w 0x269a12ac2551b9d 0x1bcc3fb445f9276 0x14d66598aec8a2f 0x161e316892f0fed) (w 0x1b840d380210625 0x261434840218d46 0x27645f68d98834f 0x351a2c4cb2b1b8a))) (q (q (w 0x24c5f145a99872 0x150c08e45c58aa6 0x17be2888c24823b 0x18163158bc9176d) (w 0x162624185891045 0x20bc33dc6230aad 0x375c148468d8c3e 0x162447e8229090e)) (q (w 0x18bc27388811cb6 0x26744a986110c2a 0x20942e58e13152e 0x188c30f882f1362) (w 0x2fe472d46bd993e 0x20bc2418823123a 0x146450f46f38c3e 0x1f840b5840d0e0a)))) (q (q (q (w 0x62440d869b0e7e 0x19c00e87690ece 0x1f4640f882b0c56 0x37142c485cb1269) (w 0x288a2c4c61f105e 0x1f440b1813d0092 0x1c4c07780f501e2 0x206c21d8e5b0ece)) (q (w 0x128c34687c500ce 0x6243f084831046 0x1af440e85890c56 0x209441586f31062) (w 0x187c417881f1362 0x18c414982908fa3 0x20a40e886451a92 0x1c646b5825704a2))) (q (q (w 0x122421083b30e16 0x157c24e85d101b6 0x18c28c811d027a 0x2f0c02e806b140e) (w 0x5b46dd840d02b6 0x10ec58a8e5b0fa2 0x1a6c4ba873f0fc2 0x1d9c0c4881b0dfe)) (q (w 0x19c00e87690ebe 0x1bcc41885890c56 0x207c41586bd103a 0x20bc24188230946) (w 0x1f144d888250c3e 0x13443d2401d8d1a 0x762418823003a 0x20b208ec9530089)))))) (q (q (q (q (q (w 0x6a4343401d803a 0x1962d680648353 0x175c1148acd0c81 0x39459d41d1873e) (w 0x9b407287d88527 0xe64589426d81ee 0x9b447d8623123e 0x15540ff81f506f6)) (q (w 0x133c19084d3078a 0x14ec596856684db 0x176c59e88d706fe 0x10ec6ea87f68877) (w 0x133c28288a10fb2 0x14f424a426d84da 0x9b6311826c8877 0x235c41c86ab0fed))) (q (q (w 0x9b44b686231142 0x31a4450426d899e 0x39426787b08907 0x9b6269826d0f7a) (w 0x4721a7c34f0039 0x393208ec8a10a0a 0x9b4282811d1402 0x1e2208ec623099e)) (q (w 0x4741018309022e 0x254c02282ce84db 0x4740fa8753099e 0x28c3d841f58a0a) (w 0x210445040a3808a 0x5f40b288c2859f 0x39422f87bd0fee 0x89c077829d059e)))) (q (q (q (w 0xc7448382050f5a 0x254c051825f0ea6 0x9b419084cf1226 0x1414321861512f6) (w 0xa42051c1f5023a 0xa62198029016e 0x134c3d880e50f79 0x2d9403184fa816f)) (q (w 0x37440b583c9136e 0x19dc34c86f50efe 0xc8400186ed11ea 0xe2c193838b026a) (w 0x232443788d70fb2 0x1f742ab80e5026a 0x2de05b80a312f6 0x2de05b86231c9a))) (q (q (w 0x11208ec5d10c15 0x33b400e40458106 0x23ea0b2c5990b56 0xe720fac12d0732) (w 0x762136c0690cd6 0x124423b411b8236 0x25fc72a41d98e36 0x14ac6368646859f)) (q (w 0x1f041bf80eb0f66 0x175c1d287a1074e 0x1ef21ccc97d05e2 0xe6448a439d8c3e) (w 0xe944c48592874b 0x1b3c00e43998732 0x1adc06a8c34874b 0x6f603981bc88bf))))) (q (q (q (q (w 0x11de09381310cbd 0x9b2024c0490279 0x1bfc34d86c71662 0x1d453087c6892b) (w 0x1ac57984648acf 0x1cfc0b681671b76 0x254c59d45898d32 0x39ea2ebc8a10a0a)) (q (w 0x11c445045db83da 0xa0c00e447189a2 0x1a3630c83168507 0x7235ec211044d) (w 0x77c17b42238446 0x11b2081c1030de7 0x316c36547198b26 0x29f2365ca650aa6))) (q (q (w 0x1e26184875383de 0xe841488aa507ad 0x230c11c832a8f4b 0x1282195c5dd0bce) (w 0x1954305855108ea 0xdfc45d801d0656 0xf5c11482a50436 0x142460781390f4a)) (q (w 0x12e43c487f710b6 0x17d4184826308e2 0x21f418283070c52 0x17f430f806c8657) (w 0x215a195c32b0612 0x130626084051042 0x1c9c26088dd15a1 0x12e466386510ef6)))) (q (q (q (w 0x1fbc41c88528983 0x13042d88dce8a13 0xf0c117898d0a12 0x303c1ea837f0396) (w 0x21f4325829d060e 0xc24195868d02e6 0x11c4314802d0f12 0x8bc2d884808787)) (q (w 0xf541bf81cb0982 0x2ad42848c0f00ae 0xa7423c830702be 0xf0c0bc817310fa) (w 0x1a3423884b90f12 0x15e19586290612 0x1fdc3ec84f3121d 0x142430f815f90b6))) (q (q (w 0x15c0f781f9053a 0x18a418284710656 0x1fdc09c8e8282e7 0x139c072885b115e) (w 0x5cc036829d0c86 0x18a41848263060a 0x11c4195805703de 0x21f202bc30911be)) (q (w 0x15c1018a4b060e 0x7202bc3090c52 0x45c02b407b80f6 0x5ce11c89e080af) (w 0x720fcc5cf0c15 0x313c4ee420384fe 0x16c46b685e70ec6 0x2254308809084ff)))))))) (q (q (q (q (q (q (q (w 0x36f42c843098a8e 0x309c456432b826a 0xf562b283188787 0xeee0a783410775) (w 0x1b4a238c5d11159 0xf241e7838505b6 0x227a16dcd591a1a 0x273222dc4dd08b6)) (q (w 0x93a240c33f060a 0x41c0df44c18c3e 0x38c3f94107830a 0x137600e85a3198a) (w 0xb5430485f10d1d 0x316469f8a13090e 0x144c0b783ef1b26 0x74711851f0422))) (q (q (w 0x1da436385cb01de 0x1fb431587670e26 0x14263fb816101ca 0x3c45138b890279) (w 0x25d428487c311a6 0x1fcc3b4875f0d36 0x22d41cb83150c56 0xc8407784cf0fde)) (q (w 0x1fb43f483c5060a 0x1fdc26e801d01ca 0x1fe43fb801d1cd2 0x15ac4dc829089bb) (w 0x1ad41a986cf0436 0x1fac0aa84ab077a 0x137419f895d0902 0x1fe43fb80e50fda)))) (q (q (q (w 0x39c4bb43bd860a 0x1ad42dc856b0c3a 0x1b3c1828317139a 0x39e19f83530436) (w 0x1b3c07381550fe1 0xc1419f895d139a 0x120643087f081cf 0x39e07386cf0525)) (q (w 0x2fec4a18e0108b5 0x2cea149c971123a 0xbf4176445b8b96 0x229422d864709ce) (w 0xbb45ed829285db 0x22d4238429381ca 0x33544a18ca70a82 0x2f6c5fc897115da))) (q (q (w 0xa7428f42ed8972 0x67a22dce6901de 0x67e14984b90c42 0x8440b58be504c9) (w 0x1da428f869b0d8e 0x1d47348e7701de 0x5841e283051a86 0x116a238c0e3003a)) (q (w 0x2cac315884d0312 0x38c00e8161078a 0x12e419a801d05da 0x67c23883210526) (w 0x2142073c3bd01ce 0x16dc49b419f81ca 0x3ac05187408527 0x116e289866285db))))) (q (q (q (q (w 0x1c843b98cd50fe1 0xe6c41f874088e3 0x7445a8e1307ae 0x1d741f08717110a) (w 0x72255c72105da 0x74644981d1116a 0x1d0423c84b10679 0x12ac0e887eb1026)) (q (w 0x1d741f380150c46 0x394238872f05da 0x1e44390867b0e42 0x74621a843f0872) (w 0x7445818dad00ad 0x74621a843f0872 0x1c842688a4f0e6d 0xcf6527872085db))) (q (q (w 0xfa61f583e90999 0xfb473484810039 0x1c84176875b0ee6 0xca45ab8888887f) (w 0x1c14601872f17f6 0x14641f4812302d6 0x122c34d873f0aba 0x18ac47e87690ece)) (q (w 0x1dcc1f083ed0e2e 0x3c40e884cf0eba 0x5bc00a82ed0eb6 0x12dc273833d0e6e) (w 0xfac390843f01de 0x2ec38e401587ce 0x12dc00a85990b4e 0x10d421c843f01de)))) (q (q (q (w 0xcf439b84cf0ee6 0x561f3872107d6 0x3cc3b484950e5d 0x39a473b875719aa) (w 0x746be82110b32 0xa4c2e5857b107a 0xf9c1f083ed0e2e 0x74438f87731ce6)) (q (w 0x1c84176875b002a 0x2ee02b87ba802b 0x319a0e8c47512c9 0x10cc5f6429383ee) (w 0xcf60f9843a85db 0x1d421f0c5bb0b91 0x3ec01043e78b76 0x2e00581c48043))) (q (q (w 0x7207dc2f50039 0x86c00e421d843a 0xbd617f801c8437 0x7217fc5b70039) (w 0xd0c00e43e98b6a 0xc7618e801c8687 0x72180c3010039 0xb9c00e42e985d2)) (q (w 0x9ce139801c85cf 0x72041c0830039 0x1fc00e40818102 0x1e603c801c80ff) (w 0x72110c2210039 0xcfc00e4347868e 0x916122801c867f 0x72123c2470039)))))) (q (q (q (q (q (w 0x93400e42498492 0x896112801c849b 0x72137c26f0039 0x92c00e427584ea) (w 0xc7e18f801c8497 0x7213dc27b0039 0xa0400e427984f2 0x7613e801c8503)) (q (w 0x96a12cc25f04b1 0x97c117425b84be 0x8b612f822c845f 0xd52044c25f0111) (w 0x97c043427d84be 0xd2612f8348810f 0xd421a6c25f0699 0x13a457e425f84be))) (q (q (w 0xd562a58bfe86a3 0x15e200ac61f0029 0x543b943ed8446 0x52e1d3814a802b) (w 0x237a21ac2c704b1 0xfb221cc3050682 0x2d942df43ed85fe 0x10fe2538aa08877)) (q (w 0x52238c31d0385 0x8c601682750462 0x253213ac63709c9 0xc741eb44758602) (w 0x12062958c8e88f3 0x125607d82e90521 0x37e450840501bd 0x12ae2e683f90af9)))) (q (q (q (w 0x88a26ec2f50c1d 0x16b42cc84ab0c46 0x147e21b82ec8a13 0x38e43cc83010c1d) (w 0xdcc18986e50d32 0x3bc24c87bd10de 0x18fc46a84dd0aa3 0x88c2ba86110c2e)) (q (w 0x126425585cd0422 0x142428f88c30b4a 0xfe421b84330b32 0x183a26ec4d30a06) (w 0x12642e682f505fe 0x8b443b80a08a13 0xd946e4451f8062 0xbc05081ff0366))) (q (q (w 0xbc428f857b0c2e 0x19e46118584805f 0x182c3ec847d0bba 0xbc17c809f0546) (w 0x13743cc849908c2 0x1424710885b080a 0x228446184d30f7a 0x173428183f9099e)) (q (w 0xbc4102876c805f 0xbc24d84610136 0x1424710885b0b9a 0x140c1fc84cf1142) (w 0xbe46184d30f7a 0x10ac2768c3b03b1 0x25d43888379035e 0x1a4434b88d50d46))))) (q (q (q (q (w 0x3bc0b682410d26 0x222c46485550886 0x76204fc075080a 0x237421584ed08ce) (w 0x1a8c4788711035e 0x5b434986910d2e 0x8cc72540a1880a 0x5ac13287f70246)) (q (w 0x1c5434d86c71516 0x3c43368709088a 0xec1bc80a101ea 0x18fc25383eb11aa) (w 0xc1404f8809096e 0x15542218211045a 0x222c46484dd0ada 0x1d4017886f080a))) (q (q (w 0x134c3de8e2110b6 0xfe426788a11186 0xde4050409f8a06 0x185c31f80ef11aa) (w 0x1f6404f857b159a 0x118404680990136 0x15b42aa84430766 0x230c44588c909ba)) (q (w 0x140c1fc84cf1142 0x1ef403a802f10de 0x27e24d80c109a6 0x9a411d802710b1) (w 0x1c9c4d68c1314c6 0x1c3c3bc8075080a 0x27e2e6809e804f 0xec557812f0159)))) (q (q (q (w 0x10fc18c87730422 0xc144c9809d0cfe 0x20641b987d90da2 0xae412088d50cca) (w 0x232449283cd06b2 0x383c475409d85be 0x2b628c853f0143 0x314065846b0139)) (q (w 0x12642e68461011a 0xb7c01386f90d06 0x388442d809f0f32 0x222c26e856d00ea) (w 0x228446184d30f7a 0x21bc28183f9099e 0x154446a409d805e 0x185c10882230c7e))) (q (q (w 0xbfc2ba857d0c22 0x134c21b84330b9a 0x274017850307f2 0xc6a017c43705da) (w 0x62c00a409d9326 0x27e12982570522 0x12ea060c0e50f7d 0xce419b837f0c32)) (q (w 0x23c412689810246 0x87413c40c5921a 0x51409f80148317 0x44c110831a827f) (w 0xcdc32982808227 0x91414841458672 0x21ec4b8830b0672 0x3ee07d8282835f))))))) (q (q (q (q (q (q (w 0x6140c38e050ee5 0x19a20c2c1dd03c2 0x6ce2b485b1092e 0x81645784b907a1) (w 0x90612683e90501 0x1d12122c5ff0cad 0x30aa12bc37f17ea 0x514101426980f2)) (q (w 0xe3c2f0864e828b 0x1d1c49a85748573 0xbe62e585690b62 0x1332185c47307e9) (w 0xc2c24b835995a6 0xbd41a7814c86cb 0x138c5fc83c2829b 0x17741ee8852871f))) (q (q (w 0xe3c2a08997158e 0xe3a1d9cbdb09c6 0xecc45485e7132e 0x25c4073438f89c6) (w 0x2f6c1c7812d10a6 0x22c42718b570fde 0xcbc4ce856a81cf 0x150404886891112)) (q (w 0x1ecc1dd8c27115a 0x219c5ab8bdb01ce 0x22c42718bf90c5a 0x86c1d040e78c46) (w 0xa4410d8282865f 0x78a1c7c247009a 0x18d45ff819900a6 0xeb45cc81d502b2)))) (q (q (q (w 0x3c3fc8bd3171e 0xece31180ba80a7 0xeee6c985111749 0x2f4c11486150631) (w 0x1fe21e1c1c7009e 0x2a0c17283c302a6 0xecc46282390c46 0x2124263846c82a7)) (q (w 0x54c42e83a70c46 0x11442278a4082a7 0x175434c860b02da 0x1d413289db0d8a) (w 0x8543df823304a6 0x16b41ab8d5d1c76 0x185414688bd189e 0x8562f383a70cae))) (q (q (w 0x2a7c1cb82330ec9 0x48c0a784cb0f7e 0x22f42a38d8f042a 0x12e41d3828d1742) (w 0x53e2f389970946 0x23d4541814917ad 0x2e820a4c9a50d22 0x8563fc8b8f075a)) (q (w 0x217410a81490765 0xc6a0a4c153029e 0x53e18e8479065e 0x190a019c0330015) (w 0xc6c11386150962 0xc2c1ac4153863a 0xfa41248dce842b 0x440098014851b))))) (q (q (q (q (w 0x244c563400d801a 0xbfc111857c8023 0xcbe6c985cd0027 0x20ca1acc5b110c5) (w 0xece2f38b9113ae 0xf0e4628e2110b9 0x182a1e8c4930019 0xf6a1eec4990baa)) (q (w 0x35dc31a8c0f0ac6 0x2046d643db9742 0xc36186808180f6 0xbda1fac21b06a5) (w 0x574074442b8442 0xfd2074c33f0496 0x81444b415d867e 0x10de686843087eb))) (q (q (w 0x3221fc0cf1b39 0x107c027444f992e 0xc7c002441f85fe 0x324c0ea800c88a3) (w 0x119e05a800c88c3 0x342a085010021 0x3ea008cbf90a2a 0x150400640fb8436)) (q (w 0x265c184800c88d7 0x265c00643098bce 0x89a236cbf9184e 0x9241404473860e) (w 0xc22140c3e905d2 0x179c1f4830994ba 0x144c3c7447d85ea 0x19611d80648937)))) (q (q (q (w 0xa4211dc2c904b5 0x2ae418c43298652 0xc1c4ca41198232 0x117e55d845e8977) (w 0x11dc0b186af1aad 0x14411d447796fa 0x8ee1d383b680a3 0xede5fc8c2708d5)) (q (w 0x10d667b89050869 0x11ae43480570f69 0x113e2e2807d089d 0x179c40a83590019) (w 0x131e0ac8ccc86b3 0x2ffa265c8370e35 0x1086200842113c6 0x3226ec0710db1))) (q (q (w 0x2fe448e84e389fa 0x140626084ed984e 0x3400a809904d1 0x188c28042698236) (w 0x140e1fe841e8a03 0x15744bf80190995 0x1394299870b02f6 0x221c3ed84af1b76)) (q (w 0x12e432484d70c66 0x1fe434d88cd0946 0x131c26280148033 0xff42558019001a) (w 0x2e2c11182ff083e 0x1fe45418c37100e 0x19dc4ba873f1862 0x18ac3b4875f0ece)))))) (q (q (q (q (q (w 0x128c2cd88c510ba 0x140427686230006 0x349402a84cc8033 0x88c17f801c82f7) (w 0x133402a804b0997 0x1084491404b8822 0x5ac73387611762 0x1c4c3b4869b0946)) (q (w 0x79c13440558ece 0x6630f801884d3 0x64208c4ed1251 0x130631184c08033) (w 0x11d2112c2250ed5 0x3c0cc40998132 0x64438400f83c6 0x9e200cc61f09da))) (q (q (w 0x195403c85ed02f6 0x81c08f8615002a 0x23bc0a7809d044e 0x1cc418e821b1596) (w 0x1344251801905ea 0xeb41eb414f8c46 0x53c00c82f5063a 0x92419440198c46)) (q (w 0x2a0c67b85691002 0x13b425180190c46 0xcfc172864a8033 0x1594266414f81d2) (w 0x10aa0ccc4a30c96 0x6640aa8015023e 0x188c182833f01d2 0x103200cc4cf0032)))) (q (q (q (w 0x255c02a40cf819e 0x1bfc2d68e691436 0x1d473b87690d36 0x2334438885d0032) (w 0xc31184ed049e 0x19464e8b3080ab 0x1c0c384865f0d66 0x3741af802507ee)) (q (w 0x1a6c363816b0842 0x39a42e087690916 0xe5c73b856d118a 0x93c44788b500ea) (w 0x128c25c85ad09da 0x15631180550032 0x1a6c4d280530291 0x22d429a8e770ed2))) (q (q (w 0x6432480bb0972 0x2172029c62300aa 0x22d429a80531092 0x192425c80550176) (w 0xca200cc6230032 0x364c00685690b1a 0x78410782a70166 0x46a029c4a3099a)) (q (w 0x14a02ac1e70b8a 0x233c0ac84cd087e 0x154c0f38055002a 0x14e443844b0946) (w 0x133c208861f0031 0x15608a80148033 0x62032cd931749 0xcbc54140bb876e))))) (q (q (q (q (w 0x151c2a0800d0176 0x325a05dc6230032 0x19445a411583ee 0x157431180ef09ce) (w 0x18ac3b3873f1cd2 0x151c28c84b90a02 0x2ec2d680190a82 0xd5c30f80e68237)) (q (w 0x5ac091812d10a6 0x1a6c03a854b0fde 0x16b4280862b0ed2 0x6429c811b0176) (w 0x3840c040198c46 0x35a05dc1cf039a 0x39e0f38c9708ce 0x3208dc34f0ea5))) (q (q (w 0x325c0738149892e 0x325419a40e78602 0x152471541558b7a 0x56c24b80b507c6) (w 0xb6c218415983ce 0x256a0c0c51d0916 0x39a0ccca771206 0x1e6402e80e783ce)) (q (w 0x2ea0e6ce3902da 0xdf43bf82b10d5a 0x2ee14285e10332 0x149c24485df1259) (w 0x1d0c3a58b8a841f 0x17c4135800c84f3 0x9ae30786070c22 0x1c8c180815904d1)))) (q (q (q (w 0x5f4247835a84d3 0xacc3c342858f32 0x1ce44868d308563 0xca624485270abe) (w 0xcbe1ae85890df9 0xd3e1b883c106b9 0xd6e3a382ed0f21 0x1dcc52180371175)) (q (w 0x3cc09e803b0f3a 0x1a4513816d01de 0x222c25c89ad0cce 0x152456b406980ea) (w 0xdf671a88d486bb 0xe5e37f869b04d9 0x12a42a180cf1451 0x142c00640cf83ce))) (q (q (w 0x2621dbc1eb0bca 0x133c45740998106 0x31342e5826a8783 0xb9e173878484d7) (w 0xfde72684e712a5 0x1fda208c30b0999 0x18bc13544219352 0x386c17a8c4d05fe)) (q (w 0xfde1fb85d884d7 0x10ae3828af302d5 0x3ae05180eb10b5 0x123c21fca750f31) (w 0x7d43fb8bef08cf 0x6aa23ac7d901ee 0x1e641b681f11a02 0x1a9c15a8679097e))))))))) (q (q (q (q (q (q (q (q (w 0x23243a1873d0d36 0xad640380f71116 0x1fdc15a84670ac1 0x16243be86ed03ea) (w 0xad607b888b1192 0x152459f826b1c99 0x48c09382b486db 0x2cfa15ac7d908ea)) (q (w 0x386c2e981230822 0xdfc1d4839f11f6 0xbd41fb836d056a 0x1f6407b81f50fee) (w 0x32d459f42b58946 0xbd413582ff0b96 0x2cfc5a1841084d7 0x386c2e981230a1e))) (q (q (w 0xdfc1d4839f11f6 0x2fe45a0436d8946 0x176415a841191ae 0x119e1a18be6856b) (w 0x2cfa23ac34307ad 0xbc448985d306ca 0xd9625182f508ea 0xf5c17883310315)) (q (w 0xbd41b28a6b00fe 0xbd423382070686 0x216c2ec83431512 0x1ef445788c3056a) (w 0xb4c05984a08317 0x17ac4728a5d0c1a 0x5a2124c3e90492 0x239426682330246)))) (q (q (q (w 0x2cfc0be8b43081e 0x92470d8a750a1e 0x216c1f484a306da 0x1f6407b82f508ce) (w 0x8c20b4c18b0f7a 0x2a2413d820700f2 0xbd41a1824d0482 0x7d442d423187d2)) (q (w 0x3dc0b487f70462 0x11f446b87bd0fb2 0x1aac0b4c5d90316 0x235c1bf8b1c8317) (w 0x7d609681f511f6 0x2c1ff809311d9 0x2b74135845b1226 0x1454077851315c2))) (q (q (w 0x62c0fa87f68017 0x1ef40b4800b0a2a 0x5412583368017 0xaa4021821d14d6) (w 0x6dc0dc81b112aa 0xf5c17889130ba6 0x2c42d83431512 0x32005c16905ea)) (q (w 0x282a021c51109fe 0x5a63cc817d091e 0x1762005c00b0bb1 0x6c646b818b89da) (w 0xdc444588c9065e 0x1ef43ec80f710de 0x15746dd89fa836f 0x1bf43a1834b0792))))) (q (q (q (q (w 0x1a4c34c869b0dc2 0xe1421d41b986e2 0x1bdc1a583c9079e 0x1a94351890d0dc6) (w 0x4f407081ab0d42 0x59c0b6803f00d6 0x28241b8891b0372 0x13b446a403f81ee)) (q (w 0x12e401f81b081c3 0x21bc44588c907ee 0x1ef400587d9036e 0x122c21b403f915e) (w 0x26dc2b08559055a 0x1d0c4c58af70792 0x1a6c47a890d0dfa 0x6ae1c586910d32))) (q (q (w 0x300c39f848b0ac1 0xf244e98af30dfa 0x1e3a0d8c38b0dde 0x1e6428e848b1c5e) (w 0x1f7c2ae85610ab2 0x16a20dbc88b1192 0x2f7c4c58b650262 0x1bfc33b890d136e)) (q (w 0xd9c0db87430e72 0x3e407981b106de 0x144c4da81cd01de 0x1fdc0d5862711aa) (w 0x222c46483f70902 0x7d64b685d8839b 0x21bc0e6821d91ae 0x26d413441cd915e)))) (q (q (q (w 0xacc09284dc8463 0x1a6c1e6816702da 0xdbc11b87430dfe 0x28fc1c8852b191a) (w 0x1fdc11885d8824b 0x222c1fb8169024a 0x33040248426824b 0x1d0c39d869b0e1e)) (q (w 0x1e640be87df091e 0x222c25c81c70462 0x10740b5404990b6 0x266c15984dd0d9a) (w 0x8dc3a186ff0d36 0x14ac646836f06ce 0x122118ca3f0722 0x1fdc2ec851316de))) (q (q (w 0x3bc07c80f30462 0x222c46483f7024a 0x73442d88af10de 0x235c00885d88093) (w 0xfc0e6885b0092 0xd32005c7bd0016 0x21bc0f88a7d0cea 0x235c64681b90fee)) (q (w 0x5b434d818b0e86 0x23241fb816900ea 0x3dc457800b1116 0x235a008c7d90f7a) (w 0x1aac4b687f711c6 0x22bc00580110bb2 0xfe43783f70f7a 0x25b4244818111ad)))))) (q (q (q (q (q (w 0x1bf43a188d50ac2 0x5b434c869b0c4e 0x23241fb8075034a 0x22bc3de803f1116) (w 0xffa01fc0110016 0x191c5d28ae10066 0x176428a851312a6 0x3232019c86f01de)) (q (w 0x1cfc0db40498d16 0x9b41b783670dfa 0x23240d581b11436 0x15640c041259116) (w 0x1be439d855d0ac2 0x49442d872300d2 0xfdc4b6851311ae 0x1a60e3888b1192))) (q (q (w 0x1762092c3bb0019 0x4ac1cb406980d2 0x87464680490e86 0xfdc03a80690fee) (w 0x3cc019888b1192 0x4401f80ef01f2 0x2e00588af0f7a 0x103430d80510675)) (q (w 0x133c0054011854e 0x782005c4b919b2 0x8041ef40338022 0x2cfc489403f85ea) (w 0x2f4149877280a3 0x3e60238d4680d3 0x5a662785e70611 0x99a019c15b0065)))) (q (q (q (w 0x1f9a0c0c23516ca 0x974141418b9026 0xbec3c541ab84f6 0x982067c543019e) (w 0x3ac26a41b781d6 0x6e62ec886f0016 0x73621984931389 0x7c666088e11891)) (q (w 0x87602e80e702f9 0x82118c00b09a9 0xe1434e866b0306 0xd2c46b8d490a5a) (w 0x216c37086fd10fe 0x4cc09486930d32 0x25bc33c81a1026a 0x2324445837101ee))) (q (q (w 0x71c45083111186 0x14644b3879902fa 0x1ef4118800b0a0a 0x142c3a740218372) (w 0x141401087d91b52 0x216a010c5190462 0x14c45484183816e 0x8c428280210fee)) (q (w 0x8600588a111aa 0x374a11ac7250d21 0x259c53285fb023a 0x7cc24f833d0602) (w 0x19e40b6879900ba 0x4d442d887f046a 0x1ef43ec80f712de 0x230c20282310a0a))))) (q (q (q (q (w 0x2c45088d50622 0x36a43c8411d8042 0x29a446b42419ba6 0x177445d8c27162e) (w 0x256424c860b05fe 0x73417482410ba2 0x8c4282811d1c36 0x228446a83111186)) (q (w 0x3a2208ec0210016 0x19ac1558d0b1b46 0x1b540fe8301192e 0x1ac0798e1b0dfe) (w 0x1f64396805d02fa 0x37c20388eb06c2 0x4743fb812f1c22 0x1ef40dc88c91116))) (q (q (w 0x230c20282310a0a 0x2c45088d50622 0x8d40b6406b8042 0x2c45087d901ee) (w 0x17e445d40df8f7a 0x9042e88af9005e 0x28428281cd076a 0x388442d80df1c36)) (q (w 0x8403580750692 0xc4428288c3080a 0x6e41e288a111aa 0x189c11887bd0016) (w 0x141c44383b68043 0x2861da8c9880d7 0x37e1dc850b08c1 0x3ce0f783ad07b1)))) (q (q (q (w 0x228428c85250b0d 0x3cc3fb40f78016 0x476291852511ae 0x20c08687af02f1) (w 0x73605a829e8373 0x20c1008deb01ad 0x157c70d8799090e 0x3a0c39c84e71892)) (q (w 0x249c08e82f51302 0x2c01088a110de 0x1d24245830e83fb 0x101428d8729146e) (w 0x228444584830f4e 0x235c70188c30403 0x47445d87d903fa 0x84493826b029a))) (q (q (w 0x53600588a110de 0x181c2f584af1c35 0x384c2e58d7d0b62 0x23cc0fec8c31c9a) (w 0x3122118c00b1142 0x216c58587991306 0x228429180210462 0x3dc24142318016)) (q (w 0x216c5a286ed0e56 0x235c70188c30296 0x2c46a814d0462 0x3de313886f0042) (w 0x6ba0a5c3030475 0x1fdc09c885b0542 0x3ce46a812301e6 0x230a0a6c08102f1))))))) (q (q (q (q (q (q (w 0x312439c80c51a1e 0xfc09c879910b6 0x3cc46b811b0fee 0x249c07b886f023a) (w 0x189c00588a10042 0x3162a7878e807f 0x235439c8d0f03f9 0x37ba079c00b1142)) (q (w 0x29d41cf8051092e 0x31243cc81770606 0x7bc46b852301e6 0x2c46a88a10042) (w 0x2cfc6428e1a80a3 0x1446138d691bb2 0xd1442d81390fee 0x235407b802110de))) (q (q (w 0x146313800b1142 0x4e43fb87530041 0x2682079c00b1142 0x110208dc4050b4a) (w 0x358408d88c3170e 0x123c6248739121a 0x2354585879900e6 0x189c46b852310de)) (q (w 0x2c45081230042 0xfc02880f310b6 0x230a08dc86f01ee 0x35dc3cc85191cd6) (w 0xe9c0a586150cb2 0x3cc42d811b1aba 0x21bc010800b1142 0x14401f80f70246)))) (q (q (q (w 0x1461cf8184807f 0x3122079c523069d 0x3f421340f793a2 0x343c36f870d0626) (w 0x16bc4d740fd880a 0x272c12186bb0e9a 0x3f446185950802 0x15b417f801d0422)) (q (w 0x129425b83ef07fe 0xefc1638093090e 0xaac1738a6501ce 0x26404180c5051e) (w 0x3dc3cc83010f1e 0xe2c190852302c2 0x202c09d81370246 0x79446a81110a26))) (q (q (w 0x20e43fb80f30fb2 0xf1400588a10aaa 0x7601088d7007e 0xf344c582d91a8d) (w 0x1ce437f86771a1e 0x39c3cc8c490e86 0xd9c08481410102 0xe2c291801d06de)) (q (w 0x444289880b0276 0x3cc3ec81e511aa 0x228441c87f71192 0x8446b803f0016) (w 0xa2411689c6803b 0x144c3c78293008a 0x2060f2811102f2 0x2043cc808b1891))))) (q (q (q (q (w 0x74713825f1186 0x48c3fb80f30fb2 0xf14010880b1072 0xe2c19088a10a46) (w 0x2c46a88d7007e 0xc340a2401d8c4e 0xd1c1f4824d066e 0x15608280548103)) (q (w 0x20c06b8179015e 0xb543cc848703da 0x1ce41e58c490abe 0x235c2918d0f0dea) (w 0x20c02a81788117 0x1ce4624879903da 0xdfc19c824b1a1e 0x51c04088c30116))) (q (q (w 0xfc1b8891b0fee 0x2c45088d70a46 0x8400e885b068e 0x794391814c80ab) (w 0x2060888347028e 0x31243cc81f70371 0x322c46a87390a26 0x44404087f71256)) (q (w 0x228446b8523007e 0x7442d83470016 0x15602a87d90042 0x235c0058a5b1141) (w 0x2c5406884308103 0x1bd439c82db1b76 0x312449e89248107 0x36ec58a81ba8117)))) (q (q (q (w 0x266041890d0a46 0x148c57d84031365 0x23c448682db0eb2 0x20404c87430dfe) (w 0x15444588c90106 0x2c45088d7007e 0x20e03e8a028103 0x71204cc9cf0085)) (q (w 0x3322062c0210222 0x26406240e7876a 0x61c4a540998aaa 0x1dcc1d78291015e) (w 0x126c04c8093012e 0x444391808301ce 0x1fdc3cc8783028e 0x148c0108a3f0116))) (q (q (w 0x228400e885b11ae 0xfc02a85550016 0x1802045c0810fb2 0x1cc2478c4905be) (w 0x5fc0e28799011a 0xb7c446408d83ca 0x317c1f54093891e 0x12dc30b84a70756)) (q (w 0x27c4e3804507fe 0x7143d78097045a 0x7dc2f7810d037e 0x2343fb80930f32) (w 0x7442d88d70a46 0x44428988a100aa 0xfc045837311aa 0x8404087d90016)))))) (q (q (q (q (q (w 0xaec1da854e808b 0x6fc0c3849b0106 0x144c0a381e50212 0x266457b40838222) (w 0x5c463184471a72 0xe44645820f0e72 0x39ac3cc80830fee 0xdcc46a80451186)) (q (w 0x15404087d90116 0x155401088c91116 0x228446b8523007e 0x7600e885b0016) (w 0x1762022c09b01b1 0x24e202ac01d057a 0x139c4e9408189e6 0x2354704837f123a))) (q (q (w 0x1543fb85250c4e 0x228401f801d06e2 0x7d43ec400b8016 0x82005c01d0016) (w 0x2e00588af09a6 0x762d2840502e5 0x267a010c53f01bd 0x1be201fc4ef0916)) (q (w 0xa240d54027804e 0x20e24e800c80ab 0x173c04b8ae30c0d 0x25a2045c28905f6) (w 0x275c4b8408d825e 0x217204bcc930bda 0x162204cc7f91072 0x1d8204dc3210006)))) (q (q (q (w 0x231204fcc490a32 0x28c43640c586c6 0xcd446888cd192a 0x130c22240a38b7a) (w 0x39e1d68caa81bf 0x27a06fc16301bd 0x8c452409f891e 0x3ce176800c8047)) (q (w 0x3de46c80191145 0xd7c1198401154d 0x35f410883ef04ca 0x1d42d685cb138e) (w 0x3f673b87690d8e 0x1d9c39f8071013d 0x225c00c88b2813f 0xd4455d8198820b))) (q (q (w 0xf42084cd310a56 0x104222410d8932 0x1c1c33587050812 0x1a6c2d086d10d9a) (w 0x1c4c3af89750ed2 0x32020c9a30ece 0x39445841119baa 0x4760cf885c8237)) (q (w 0x1c2a09bc60310e1 0x36ec58a8c0109b2 0x51652c82748277 0x13bc212844d0c79) (w 0x143c27141478916 0x17cc04b84348297 0x25e3b185b10926 0x53645f80191131))))) (q (q (q (q (w 0x39ea0b1c3af17a1 0xafc19a41718a92 0xd74263801482e7 0xde2518d93006e) (w 0x22aa0bfc2bf1139 0x33432740a38146 0x2bc00a40cd8bc2 0x666277890a830b)) (q (w 0x1aa005c6230015 0x175c451406b8a7e 0xecc048419f87ea 0x6be1ac84930a76) (w 0x6e60a085ef0019 0xbfc18f84291979 0x21520ddc00b0446 0x344a0f7c13b12fe))) (q (q (w 0xb1c2ed41f58b5a 0x25142ba82910a32 0x191431786311282 0x35f440b8143095e) (w 0x3142d885691002 0x4843f6879303ea 0x584217838b0312 0x172c0cf811d02fe)) (q (w 0x1d7c48687690dfe 0x180c00283410c56 0x39422885ad00ae 0x253c00584d100da) (w 0x2c268806d01ca 0x50e26983f4800b 0x5fe00581170375 0x41c2f588cb1765)))) (q (q (q (w 0x2c289868f03ca 0x1e1c37f8d58820f 0x118c1ba83690e86 0x52c4e982370aba) (w 0xda4718419f89ce 0xa4427884eb06ea 0x18c45868bbb0f22 0x1f640cf86450c5e)) (q (w 0x271c6be83f9020e 0x1fdc2d885691002 0x148c0b0842f1186 0x232441c838b0b96) (w 0x41e005817f1c4e 0x41c0bfc43910b5 0x335446b41078016 0x21bc0a188a1020e))) (q (q (w 0x15c03684d1000a 0x160c5dc40058016 0x262c1f684dd141e 0x2c3c30c8b65050e) (w 0x1c4c18c89b70352 0x1d9c37f8677121a 0x19c34387690ebe 0x233444785a11346)) (q (w 0x3dc1c580050f7e 0x12ea036c00b0446 0x364c14881078016 0x20043a3828d07da) (w 0x1f6a0a1c00b0ad2 0x2314033806d1326 0x143df81430b36 0x2c07b88a3119a)))))))) (q (q (q (q (q (q (w 0x6e42fb88c480db 0x1f1c00a829103ce 0x8a411583070f36 0xc5c34681210422) (w 0x112c37f86c70636 0x39dc07787db0ed2 0x1b4734827d0736 0x223c19088130ff2)) (q (w 0x143df83c5119a 0x1b600580f71146 0x38c0ac80cf0249 0x862067c00b02b6) (w 0x28b409d813d0d62 0x37406787db11a6 0x1cfc1de879b02d6 0x3bc37f869b0d8e))) (q (q (w 0x1da43b38189013e 0x53c31580751cd2 0x2174071859b118a 0x2334447856d00da) (w 0x128c07b80050f7e 0x14731800b1146 0x166c2d6814280db 0x43e036810e8243)) (q (w 0x1cac2ee8cff18f5 0x15a419386ed041a 0x12e417f82f3018a 0x1efc08781350716) (w 0xbcc0624125800a 0x1b445882ff035e 0x143df810f0972 0x1d7a092c12511b2)))) (q (q (q (w 0xf0c73b80970f46 0x43c25c806d1162 0x49419080050f7e 0x1b41d2811c80db) (w 0x496005810f0972 0x10140b5802501bd 0x1a6c03a87791cd2 0x18ac3b387130ed2)) (q (w 0x38c062859b024a 0x43c25c806d023a 0x223c00287bf0ada 0x1bcc00a406d8016) (w 0x9ec141804d05ca 0x88c17f82f50e02 0x1b4438800b063a 0x233404f86d6818b))) (q (q (w 0x60411c86770946 0x1f1c14a875f121a 0x1da4363807519f2 0x6e206fc5b31cee) (w 0x1f6c3cd8b531326 0x204c1cd809f0ff2 0x39dc25188cd111e 0x23143a385b30016)) (q (w 0x21c43df812101be 0x1407b88a300da 0x167c5c140c5818a 0x21741828719107e) (w 0x1b443888a3018a 0x29d43cd40c58016 0x1a6c04c839f1982 0x200413f876911b2))))) (q (q (q (q (w 0x4d423883c31cee 0x12e40e1883f10ba 0x1efc062806d10e2 0xc62036c00b000a) (w 0x18640058645096a 0xbfc65e80130c22 0x4e00582230b96 0x1e4265409980da)) (q (w 0x31600582e9048e 0xb0416880d30415 0x54043825b0896 0xcc00883d3090a) (w 0x128c1fe835d081a 0xc140b183af02b6 0x2a3c41d40df8016 0x8cc06f8ba50296))) (q (q (w 0xc14251831502c6 0x16b4315875f12ea 0x29d43c040f78016 0x8441148265073e) (w 0x184464688810f42 0x254c54b895509ce 0x1edc11c81f50f56 0x643e085cb05f2)) (q (w 0x1d9c39f87690d8e 0x43e00585ad0c56 0xe64709868107ad 0xb3a090c00b0f52) (w 0x264c3cf813b145a 0x6246ac87a101ee 0x1ee421781210f56 0x1bfc2aa80190f82)))) (q (q (q (w 0x18ac3b3873f0ed2 0x1ea407187b70b5a 0x264036800b021e 0x133c3d9410f800a) (w 0x1f5a087c005021e 0x8443e388c10736 0x2a5c4aa86111102 0x1b1c426855712a6)) (q (w 0x172c2d6862b0ed2 0x11dc51341218016 0x1b1c34d884d1cd2 0x2c2d6862b0ed2) (w 0x15b409088c70472 0x1407b83bc8243 0xf1403680fd0aaa 0x2640878e6901de))) (q (q (w 0x352434341258016 0x213409d8a2d12fe 0x1bfc6ac87670e7e 0x53e2d6862b0ed2) (w 0x2c13e88270f91 0x1f5c06f816e82b3 0xc141de8125062a 0x39a4077814f02b2)) (q (w 0x18ac42683c50312 0x4840b985550b5a 0x26400c810f01fa 0x496005800500da) (w 0x2c0ce80ed000d 0x1f2c46987e481db 0x2e941f7835f01da 0x139c07780dd0256)))))) (q (q (q (q (w 0x14ac6468e69144e 0x1da4363869b109a 0x1d9c39f875f121a 0x3da076c5ad0c56) (w 0x3b43f38e6901de 0x4842aa884b10d6 0x1e32076c01901fa 0x17c4264860b092e)) (q (w 0x27c44082290522 0x255432386110296 0x128c709899d152e 0x3b204fc00b0b96) (w 0x48404f8173024a 0x18ac002801901fa 0x1b404c85ad021e 0x39a40778318813f))) (q (q (w 0x27c14e885f060a 0x6403680fd0242 0x27e0058099021e 0x255432386111101) (w 0x1b1c3e38211152e 0x172c2d6862b0ed2 0x27cc50940ed8016 0x17c410885711a7e)) (q (w 0x1a3c18c83ef1b26 0x16b4289816f1c46 0x3de00583150b96 0x234c5168d6f0081) (w 0x3bc06e80f70fa6 0x213403a8e6902d6 0x1da4363869b0dfe 0x16b431587670e26)))) (q (q (q (w 0x3f445480191166 0x1060058305099e 0x384c41f859307ad 0x3b4429804110ce) (w 0x3f445988a9019a 0x243404f80a3099e 0x16b4087862b0ebe 0x1b407280190132)) (q (w 0x1426a80418016 0x395c44b40998aaa 0x1b407280410132 0x1b600581528083) (w 0x336a04cc04111a9 0x26204fc4b90082 0x13ec4c740138026 0xb5c18d82110ace))) (q (q (w 0x136c09885a51842 0x2c03a838b0472 0x159c57c86bc8147 0x2c05180ef0962) (w 0xc8413e88270fb2 0x21bc44588c9000a 0x335446b85cb013e 0x10404c82f91186)) (w 0x51c00b0026 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1491011),(2,15369183356),(3,19949194611137382822494212),(5,53),(6,14631420108),(7,4503234731298638596564564281770119),(8,4665503919204100297630403827720233),(9,15368945704),(10,9798992004),(12,17114521721),(13,153933305790469),(14,31133049948863736691630088),(15,84634842762101855451463685),(16,1148541612319826077),(17,117656200593472),(19,6510911005433887160925144526168089),(20,515045625116864774940935815313),(21,2576128490155799620174094440783916),(23,125909182554232),(25,569519521387219274613153587241),(26,1031425481684394036),(27,567043036956531768878223753362),(30,232759023920552554471440326663),(31,4612154446120116338696),(32,15368945785),(33,14832746653),(34,62871706577759590912499848),(36,38386973855462985776152584),(37,4645221509601186605065140856848424),(39,140202162356383),(40,4503172828855548908593704898429048),(41,631418639230039607787442544692),(42,574473698252265859756670091304),(43,12953264180),(48,3800452665380647936007),(50,8449599697538193670292),(51,314473343895708086082403016729),(52,3732357079460383908115780153254008),(53,140202833338525),(54,139101174267944),(55,123708011643039),(60,79723788034088),(61,84121834545192),(63,79723788017704),(64,4612122919274128392221),(65,119860794867857),(67,684622468900487209),(68,83572548509737),(69,5152306513027436719967798677446801),(70,463918592455548936),(72,140204511650014),(73,4685909879622960668689),(75,9408879935014976536617),(76,16913309820),(77,1062190941012775663368541511700),(78,101166076895284),(79,125908510801944),(80,68009715129624356646543510),(81,1031442525053747255),(85,563003285842878534),(86,631417430340685599752828690440),(88,4422080338314117699579800034803847),(91,1139536065151549495),(93,1728750012462785400515650242660890895220494952491670298652),(94,6789117975588439728263),(95,113260906021007),(96,684615321202122776),(98,1031420531667165224),(99,53171655395067583412431608611286155295),(103,69218936097135368879636625),(104,193520556761167),(106,193520556695583),(111,313097831262434854584714388794809993330729),(112,140202161963128),(113,127008962437172),(114,16979533911),(115,1148548761964257439),(116,968374534258720808),(117,139103321989240),(121,127008962724046),(124,262474118076930293647676858391),(125,8560118007649551155240),(127,29319845718411576177057817),(128,235851754471441),(129,828752501658509364),(130,1008875593884500054),(131,124259512541371),(132,520009945263184045184362342528728785322015),(133,10000425012),(134,15101280465),(136,8302025744947778683039),(137,828746453001601064),(138,7563957790077264994440),(139,10268876852),(140,8117369121137342062644),(141,1008874494372872279),(142,963870384137904182),(143,10000310324),(155,963875881696043072),(157,122416726315824528765763613),(158,212945636025492529259076435972),(159,87421443301508),(160,986376289995956372),(161,127008962699304),(162,8338928241394971197627),(163,940933566386251854635776655420),(164,119860794851473),(165,16980353230),(166,1026889992394014806),(168,2695441),(170,1720444883825246273),(174,100616924201000),(175,55011954666224288915193953),(177,7932924208294994952351),(178,8523413693776159121509),(180,1148545463832207553),(183,1139528916379344948),(184,64987400612104734696980625),(189,69521425950599287017889927),(190,79172890468361),(191,84120693030964),(192,945875655210623438293335089160),(193,9335079445721494503544),(194,716152614832693380),(197,58034269084639975889625113),(200,8080642276071874658451),(202,8781695141208057888974),(203,1148540514956050552),(204,123315045764145496264917058),(205,8302025731200729170068),(208,2398355985746165399560),(210,3579091739244912386068),(211,1265568123831263254),(213,574473698252265859756737200168),(214,10478448742390829391884),(216,21103644608691701909890769986515050500),(217,71939609694270616245813393),(218,9408965508355027689662),(219,123708011118693),(220,7600779221730426257553),(222,3837215535394978054161),(224,544756488549490769625015885969),(228,14352044306644888641580),(229,1144019320927789214),(230,4219253766396932070222623862227076),(232,122610379268216),(233,95118829854772),(234,140202430939295),(235,562985691509088278),(236,446468079780833630004434696546447553740816),(239,12013690932),(247,32156604313392685734581185947533210619309036216349),(248,436900842579345425),(252,1071982619355644077),(256,4340747652342932459188940750168086),(257,8560118003803140194344),(258,15033172055),(262,1400689310483095607),(263,572013784035090494),(265,89464348029149190027550728),(266,71334556403085101264928918),(269,95118829191208),(270,65892323940743844538294281),(271,130302598029444),(272,90718635196456),(273,125905154768936),(274,8449315930624192716840),(275,101167016476724),(276,125905692565556),(277,125905155432500),(279,1026915284114505769),(283,4685968444013859799102),(290,1148555359570870449),(291,96218475716648),(293,100616522227752),(294,127005875298344),(295,138546787024920),(298,1044962122311000199),(299,77077802691065266488008767),(300,819750800901324841),(301,1035923583015108649),(304,16912416869),(305,138001058529332),(311,91820295004200),(312,71939646596776408280121521),(313,97317853143080),(315,10201260056),(316,1945612220541706319),(317,8560118009300832780328),(318,864792845495762985),(319,1148544913942167745),(320,1040432680737505320),(321,8560118009300698333224),(322,544758602361574389638505414681),(323,307041168527758110209454997532),(328,12483674284),(333,1265580220942393389),(339,15436669071),(343,140202430881951),(344,4095636594410358448172),(348,1720444883556638767),(349,12483698833),(350,140204712386680),(353,1843224),(354,122113314174702019548659741),(366,125354527105048),(373,4685909894469454848025),(378,12953460776),(379,828760198978109492),(380,139103724937431),(382,572010485164548127),(383,15638241320),(384,11879456808),(386,12282388532),(387,12550823988),(389,129756265242800),(394,1031422182813761588),(395,101167016345652),(396,97867541938228),(397,101166076821556),(398,106115287646248),(399,101715093651496),(401,38386973832963681350393873),(404,69825901371471),(405,767594764003532546839159431193),(407,21103644608683843855147266000799604756),(415,101717106917416),(424,1585335794821455903),(425,101167352021044),(426,1148536115768320150),(427,1148524020133707828),(429,1040457422635458680),(445,963870386418819095),(446,140196055023709),(455,574460400068223072287630721064),(458,1139511872674177076),(462,10201571352),(463,106115691282591),(464,140200686117036),(465,9408965495159814340742),(466,125906362728488),(469,14161658060),(471,105015642783903),(480,14429388896),(489,896320791733747847),(490,896314193388552244),(493,1148544913673560254),(494,1071980420131061933),(496,4021840609816753848364),(497,7674624745370176069774),(498,1720444882952609847),(499,32946918338680239438708780),(500,15638257704),(506,15034138720),(511,125358017388676),(515,51682885181447),(517,3837386685925652897799),(520,139102650351736),(523,126458200178887),(524,117661570228358),(525,126457663250566),(527,77077470577600051557072936),(528,5829743150422102245431),(533,119996218070701036592578564),(535,548888),(536,15053020595190753755202),(538,9408879935012694573097),(540,12282175540),(542,9408974512256620175567),(543,869299192358436880),(549,968361341596360756),(551,42373564366741046240971477182202290228),(553,1026906485068472348),(554,139103456305349),(555,1148524020133584948),(559,7139717697535322519705594347487263),(560,1148541613729366175),(562,980554901272097694701622673437),(565,1026875694917255192),(566,140204713033943),(567,1860034479222349855),(569,102816686571572),(571,402911604426740729721984663035303086448661),(572,869299193498730536),(576,4685909894467978453023),(577,12618536782715201241110),(578,126457864577158),(584,262472305868950137102397882384),(586,12483698728),(597,127558718431396),(598,9408857406568660320428),(606,1540300897656692758),(607,122414069709916001290829830),(608,16912424984),(610,11007057972),(611,8191322758109539328135),(612,869295345209040948),(613,8449401510561984184360),(621,2287643984011888607240),(622,163422896224259110650868023305),(635,307041169708493860410606764060),(636,123709890871416),(637,2150098845719558013830939430526982),(641,77077470577579708847128616),(650,16980222109),(651,5829743150421431033881),(660,8412706204989036666932),(681,9408636702147627589684),(683,16979828788),(685,28412155085388391460806675),(690,109411407282228),(691,3800276999706077503508),(693,15436906723),(709,1139536064412590180),(710,8449626711987856973876),(715,15301812311),(719,1031425481684066356),(737,4685864843627626627097),(753,9408879933364500881543),(759,923325895078477969),(765,1144045712428351662),(770,4464580493529835577361),(779,124809335308436),(805,101167351889972),(806,81922609283096),(814,8301967182756440096913),(816,4685909874125201203225),(818,11806479192864413949969),(819,3449113),(821,1823994134176776196),(822,1842008532686258180),(823,1139516820946157620),(824,188574767759422),(825,37782769078483210838769672),(827,3547447),(830,14462598659850004193286),(831,3318031),(834,3547409),(839,1139540462862188716),(842,227053312335894),(844,3514649),(845,3547417),(847,3350811),(851,3547421),(852,3383583),(854,3547423),(859,7139717697535322645810782765695020),(860,252559716987521837668862312452),(864,13023869716791220813832),(865,3481897),(868,1769972931565568044),(869,631412290081838163164841181236),(870,1783483730447679532),(878,11252991316006586122306),(883,1337638912679927846),(884,968389378672681031),(885,3837283093786361233416),(887,292768064666525718),(888,63475837256996001871011892),(895,3547457),(896,1044961019980455988),(903,3449161),(904,3481929),(905,3514697),(913,100615985537171),(920,140202632290476),(921,1396185707164606511),(922,1148548761762881695),(927,3514721),(931,127008962699471),(938,15089999660526313381934),(945,1148544913942167758),(952,3416445),(953,80273342496888),(955,3837283092686849622024),(956,12101528030948404568089),(968,119860593524856),(970,21103644608692608973194863281422131204),(995,10920936392636995239961),(998,128108541542441),(999,3837283093786361249800),(1002,125354795540508),(1006,15302574166),(1007,193520556802065),(1009,31434469571377318393446417),(1021,2398355975300804952081),(1022,125359358943328),(1023,37782510923156367232720925),(1024,127008962355252),(1026,9408663734191356371094),(1027,56628540022791),(1028,138003474841748),(1031,4685909891719199383577),(1032,8523251546600273862791),(1033,572010482681241625),(1034,140203236532443),(1035,1062975421308510260),(1036,1441220604597739537),(1040,572008833883758614),(1043,139100570230836),(1050,1052357243690982083009507156015),(1052,69824827285535),(1053,7933045821429597528223),(1055,106115288719412),(1057,3210026233040562544665),(1083,106115154288692),(1088,71335072983983904049627188),(1089,8523364151436311257238),(1091,140202430685341),(1096,15100477526),(1114,8412152194057900466201),(1116,571992890830938134),(1125,1071984270166999175),(1127,8523395679382683246727),(1129,1261030437598470149),(1133,1441187618913443871),(1135,101167016386612),(1139,15302656096),(1140,1860056472474886199),(1141,3468379737509561810952),(1143,12349235252),(1144,3383639),(1146,3383607),(1147,4685720713594532995080),(1148,154485544902678),(1151,11437274089914821238809),(1152,1071984270166614182),(1154,140203236565127),(1156,67102504287595721525436558),(1158,3383679),(1160,292768064666525734),(1163,7674561691126296838279),(1164,84672462872628),(1166,17114833116),(1176,1148555358362935455),(1177,31133566534276586880155679),(1186,1720444882952658999),(1187,1148545463832068262),(1188,1400655222267109407),(1192,84122639728692),(1193,16980418780),(1194,16980476083),(1196,1139538264174731440),(1197,262470492037476332793191841836),(1200,102815344263220),(1201,15237479035874883067945),(1204,463918592052871176),(1205,105015844151461),(1208,140200551833772),(1209,423386195674996755),(1210,3383655),(1212,1261038134314082312),(1214,15302066200),(1215,14905446628856040898589),(1216,227055460081686),(1219,125354527137816),(1224,2629929),(1225,10537312308),(1230,16980418747),(1231,3837359667078345834504),(1233,25233924199),(1237,7674683292164526555269),(1242,1139531116677685405),(1243,1441221704109449264),(1245,194072325898302),(1246,572010484359241759),(1247,591805161882311353947127013526),(1248,10268680278),(1249,5866771763054439981108),(1254,101167016222772),(1257,3579091739246523301948),(1261,140204578291884),(1263,8781695131860396802182),(1266,62871669679760696973426833),(1267,1787965337157812228),(1275,3837359667078345818120),(1287,1720444884026351671),(1288,4482952329251437458081546318782599),(1290,56829324605287432133439569433671221335),(1291,1148548761561579679),(1296,9408807852129016660127),(1298,1044961022799282309),(1299,153934379556886),(1301,1950128462002315286),(1302,1441187617906696221),(1311,572010483352567839),(1315,137454121574547),(1320,3579082717203525869585),(1321,3579082725450198794288),(1322,1441220604597764125),(1327,2398324448454548594696),(1330,7674633752569565028488),(1333,968374535333118072),(1335,1148555359033942175),(1337,170437120548886),(1343,140203706032305),(1345,16913301625),(1349,1261055727171264537),(1356,1044962122310688903),(1364,12101532540045590077457),(1373,193522435891277),(1374,7637672709877039988872),(1379,140202632208556),(1382,1130533264211607716),(1391,1135030266232430748),(1397,4685936901222000156713),(1401,14647012062339038109700),(1402,14942159953224739758086),(1403,1720444883154198590),(1407,1072087508416986776079123554312),(1412,67962582286406772106685809587392741382),(1415,1396149973036507155),(1418,1585336894333083677),(1426,139653278580857),(1427,125356540370998),(1437,125358687854678),(1441,1004420928095117432),(1444,31433842382079911780335624),(1445,16980336797),(1448,1441221708136063035),(1455,15301845112),(1456,16913301624),(1457,968361341193584760),(1458,210015244132399),(1460,14905446628855839596585),(1474,1396146124343336982),(1484,1148536115432775837),(1490,120960709066900),(1491,2150158270771006118245676664365097),(1496,19949194611138482535448580),(1497,108312969494662),(1498,1441220604597854239),(1499,12101532540045589946385),(1514,1720444883154100286),(1517,17114833069),(1519,1396185707835744278),(1522,855784546460033047),(1531,702630269400129597),(1534,238048629997628),(1537,119688342092277903713206338),(1542,1585335794821480477),(1544,140204712665279),(1550,1860056469454905366),(1561,140201625485471),(1565,1612345848116158543),(1567,7674638256168252850309),(1571,1747456585514975276),(1572,193520556818449),(1573,1396149423549374502),(1582,120960977502356),(1591,33249297426092078395867158),(1595,563003285842878486),(1601,38387195238940657437827097),(1608,1013431976714281105),(1609,140202833731774),(1610,1720444884026400823),(1613,154485075001366),(1621,1148548761964232863),(1623,139105000063133),(1632,153933305790481),(1637,14093884482798926438455),(1640,2576128491667288936085707345477676),(1641,1261055726500126728),(1642,17114833125),(1643,193520556818509),(1645,8053768216),(1650,14362542177),(1651,122113314174702019078856733),(1662,3579082729298489434143),(1668,140204712927415),(1669,1148541615004549240),(1671,227056064118871),(1672,31434469665959508711882777),(1674,20771337592410081520240230993746149422),(1675,2535563670948496279326200072478766),(1678,4685864846374794895368),(1683,38387453493357689371549721),(1684,154487222747158),(1685,2398346971950914674708),(1691,12101960385859286278169),(1692,1540300898462031959),(1693,12987985065750416695304),(1695,12101532530699741241369),(1698,10920940901734180749329),(1700,14905541226988472623148),(1705,1148541614802854033),(1706,1148544913673478303),(1713,7121271975400583823510),(1716,140201625657503),(1718,140203236565190),(1720,9961593115210722435078),(1723,140204511649982),(1729,11806335077677747380245),(1734,14905446628856175190060),(1737,125908712800453),(1742,140200551743647),(1744,59243416400319521383055493),(1757,193520556679197),(1765,824246153117728888),(1766,716156463525953656),(1767,1044962122311000230),(1769,1013432525396369528),(1773,752181411314696312),(1784,589329584920166268654061821960),(1786,3210026233039891406868),(1790,38386604798997516188327944),(1795,140204712583288),(1801,139103590424753),(1805,16980345006),(1806,10921215642753537744913),(1807,129757942767783),(1808,463918594066292761),(1809,139104060399773),(1811,38387195238940657437827113),(1820,153933305774097),(1825,274853518764904977228000968708),(1826,126459139006569),(1836,139103589826656),(1840,15033630807),(1851,25233924137),(1855,125354929758238),(1857,572010485164728342)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2733475 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0xa1424382bb0c11 0x17c43fb852b137a 0x18c43c880df0d1e 0xc5418c83f90ae2) (w 0x264c0b78caf1c46 0x21bc2aa80050a26 0x335446b85cb013e 0x26417c88c30b4a)) (q (w 0x28c42d83050026 0xa2066c00b0082 0x26f43c882bb090e 0x2e94317863107f2) (w 0x335446b85cb0c8a 0x178409584fa8053 0x8dc4e98049034a 0x24c3cc802909ce))) (q (q (w 0x1fdc104852b0722 0x1d444588c9000a 0x27c43785550026 0xbe44618cd511ae) (w 0xc1418a80cd0fb2 0x26402080a310b6 0xbbc06940298016 0x1214043825b0416)) (q (w 0x20ec26380330022 0x143c0a58b43014e 0x37c0b183af096e 0xc541158a6b0052) (w 0x4c25180050632 0xc1404c82f90aaa 0x33402080a310b6 0x36ec0f740118016)))) (q (q (q (w 0x1d0c13c8181162a 0x1a6c48686c30dfa 0x169434886970d32 0x5b407780108053) (w 0x230c06687d90052 0x26466a82f911ae 0x4c03a888b1192 0xf04020809f10de)) (q (w 0x2d8c3fb40118082 0x8e40e888f7099a 0x13242f8885b0c16 0x205c44082290522) (w 0x230c0a586110616 0x235c4ce864112aa 0x335417c8e1312a6 0x2c03a84a30b96))) (q (q (w 0x4c00880050f7a 0x216a008c0410132 0x146724013874a 0x10446a8e590022) (w 0x4630f886e800b 0x88c08b831f0635 0x141ce80338016 0x12602b839c8083)) (q (w 0x12049c37915d5 0x270400240998c3e 0x28e00589c2813f 0x7b40dc89bf0365) (w 0x2c08b80a300d2 0x303446187d90642 0x1e64091873f1c4e 0xc8c410877d0fee))))) (q (q (q (q (w 0x148c1c58ccb0c3e 0x1400880051072 0x4426982048023 0x141ce8041013e) (w 0x1060ef81908023 0x1a629e853701e5 0x2c00280490021 0x1b2c08a81488023)) (q (w 0x4fc051801500ee 0x79408b8553089e 0xf32024c00b110e 0x335c5da80d1174e) (w 0x149463b86f50e72 0xc8400183f508de 0x27e1c481390972 0x232402b886f09a6))) (q (q (w 0x72051c00b000a 0x76247807305be 0x258a053c2391221 0x256a066c4050b4a) (w 0x1dbc3868a2d028e 0xe1c1c080cd0dea 0x2040558521014e 0x1e6402487d906f2)) (q (w 0xc2d28405003a 0x21bc46b88c90642 0x2892040c00b00ae 0x98a053c00b0456) (w 0x29c6e681e102ea 0x16c423d847f0746 0x35b448284350ec6 0x1404088c30ad2)))) (q (q (q (w 0x1fdc46b81170642 0x2c25c83f50146 0xcc04c8cdb09a6 0x46002839d0022) (w 0x541fe807f1b41 0x79c0458291018a 0x88c4c9844b12c2 0x19b2019c00b05fe)) (q (w 0xbda03fc43101ea 0x272045c1df0216 0x2ff204ec00b063a 0x2edc4fb87150c76) (w 0x123c71c8bb1004a 0x1fdc019879902fa 0x19241908003025a 0x201c3ec838b000a))) (q (q (w 0x4404c81431186 0x4243fb40a38016 0xddc019873f0efe 0x1bbc0be86ed0cee) (w 0x28c0b581d717be 0x230c46483210006 0x4400286490286 0x28e04c87d90716)) (q (w 0x2bdc1e48abb1a2d 0x1bf43a18835018b 0x1a6c47a8975121a 0x28c34886970d32) (w 0xe2c46483210006 0x140a188c30652 0x1b2433e40a38132 0x2d4440c801f05b2)))))) (q (q (q (q (q (w 0x33637f8685136e 0x1dfc21385811929 0x2ec401280cd0e2a 0x1e640be848f1c72) (w 0x4b409887f70066 0x192446483210006 0x140a188c30652 0x28c04c87d90022)) (q (w 0xcc21040cd8016 0x264008817d0846 0x5aa019c6490286 0x28c0198011019a) (w 0x312019c0990fb2 0x243437e87430572 0xca434886990d36 0xcbc07a81b08147))) (q (q (w 0x28c01984f306f2 0x232419080030716 0x140a188c30022 0x212019c099115e) (w 0xb245b18b431212 0x57c14783a9071e 0x6ac13d87010506 0x21bc18e809d05ea)) (q (w 0x58419080050066 0x12ac04c8011115e 0x2c0a1822305fe 0x221c25780368067) (w 0x4b43fb844b083e 0xde00589930022 0x36c3b9804b02f5 0x5f400382250996)))) (q (q (q (w 0x59c00d805d00c6 0x44190800302d6 0x258424a81430946 0x88c04c87d91326) (w 0x8f468a40858016 0x23fc46d835101aa 0x27655d83210006 0x221c3b9804b0f21)) (q (w 0x2743fb844b0a06 0x1a6c47a86fd0e86 0x75c04286910d32 0x264c4b08495006e) (w 0x230c25188c90fb2 0xbfc25581970286 0x4400280990446 0xa640d640378016))) (q (q (w 0x29541bf8d8d03c6 0x13cc37f86a70792 0x186418c404b86f2 0x1dd431e85c70aee) (w 0xa9c20f84b30096 0x4c426687f7097e 0xc0918127025a 0x50c25188c90642)) (q (w 0x88c17f84ab032e 0xdc1bc84f30022 0x12e00580050132 0x1dca042c94911fd) (w 0x2d8c2668059098a 0x8cc04287f70a06 0x12ac0cb84a30022 0xde404c822305fe))))) (q (q (q (q (w 0x132a02cc00b000a 0x2c02e817d0602 0x174025816a80bb 0x4404c803700b2) (w 0xe041c383e08097 0x1d0c31e83c91576 0x1a6c14d87710dfa 0xde402586930d32)) (q (w 0x142b6803709e6 0xbd402a8730806f 0x65c01b886f063a 0x12ac0a1803311ae) (w 0x22bc111832105fe 0x2284267800b0132 0x58473040338132 0x12e0088033006f))) (q (q (w 0x9ea02ac00b0115 0xbd438082831bb6 0x88c18e805505fe 0x50410e40598016) (w 0x1a540f5869102d6 0x4d441c838b0fee 0x330202ec00b1326 0x1fdc3cc838911f2)) (q (w 0x235c685806b1922 0x17609a850700ba 0xe2446b84610fed 0x1bba035c37f0716) (w 0x1409a805d17ee 0x12ac03580110066 0x26402582ff0446 0x16443740338016)))) (q (q (q (w 0x52019c0990066 0x41c0c6829104aa 0x264c0218065037e 0x15a42d880a71002) (w 0x11da025c00b0e8e 0x28c26d816d0dce 0xc8400182390b4a 0x166005838b00ea)) (q (w 0x387c3b9857300a9 0xa442f58dcf1196 0x10c380810718ba 0x1d1c40085b106b6) (w 0x15b402c88c30ad2 0x22bc4c988c9000a 0xf1413e8099099e 0x440b080330642))) (q (q (w 0x34dc26640598016 0x344457f81230e2a 0x1e6424782df1692 0x297c3fb854b00a6) (w 0xcc03a82390b4a 0x4426788af0946 0x2c04c805911ae 0x10d431981b480a7)) (q (w 0x1761ad8d6d0bce 0x16446b80531186 0x14e04c80330642 0x6e450881c102e1) (w 0x1e6424383030bde 0x1c4c00a8aa9085a 0x2ec43628017004a 0x1d4190800308ee))))))) (q (q (q (q (q (q (w 0x169411c84cf115e 0x7a44c981410896 0x2c09881230fb2 0xac28e86b6804b) (w 0x2aec19282950726 0x1b0c3a1818104ce 0x1a5c34d88f5121a 0xca42b3816d0d22)) (q (w 0x8e403a83210006 0x1fdc46480250b4a 0x133c45782390cc2 0x30fc5b18050804b) (w 0x2d0c05a849707c6 0x1e6418185ef0372 0x7a401281a71982 0x22bc4c986610fee))) (q (q (w 0x2c11c87d9099e 0x4b40d3816a804b 0x9446b8b990fee 0x7c2012c7d900ea) (w 0x1e6446b812d0a56 0x7a40fd81690fee 0x94461804b0b62 0x142b6805310de)) (q (w 0x1f6426788af0066 0x339a012c0990022 0xc37a8691097e 0x258c09881270642) (w 0x169409183550802 0x18f455d8c468057 0xa6c3b887430392 0x5ac26d86930d36)))) (q (q (q (w 0x297c46b87f70056 0x1d446483790126 0x3032015c23909e6 0x1b1439f8abb1806) (w 0x5b4469847715e6 0x8e403a83210006 0xb8a025c00b0b4a 0x4ec14a848f0db6)) (q (w 0x6043e382670ac2 0x1a6c48686c30e86 0xc8400186910d2e 0x1462d2823900ea) (w 0x1d4028804b02d5 0x18442c6404b89e6 0x13c0ea800d1b26 0x2c1d68d691262))) (q (q (w 0x4b464d8978809f 0x12c46b804f0fee 0x142b6802b10de 0x4401280751192) (w 0xae01980990472 0x13342b280410029 0x29c2a18b63119e 0x15a425185b106b6)) (q (w 0x674190815f0016 0xac4618025000a 0x235a012c0991142 0xac461802500ba) (w 0x26445080330642 0x9604c88a10782 0x21c02684130b29 0x12e40b08ce48057))))) (q (q (q (q (w 0x12e00880250083 0x37c434885dd11d1 0x1361c5813502d6 0xac2c88a6504b1) (w 0x6e2015c1951196 0x1e6424f802b0bd2 0xe2c3fb87fb03d6 0x1d40b083211bfa)) (q (w 0x16c40538993026a 0x12e404b88d70ad2 0x3884461804b115e 0x2640198011004a) (w 0x17a4006402b8016 0x127c648860d09c2 0x66c0e280a50606 0x29c015886f03fe))) (q (q (w 0x230c2b488010b62 0xcc00880251c42 0x12c457802f0a0e 0xae00589930132) (w 0x1e42025c4f305d5 0xa4427c83ab028a 0x23d419585eb0bd2 0x1a440085690d22)) (q (w 0x12c45788390fee 0x230c01587d90b62 0x4401280331c42 0x13e0058099000a) (w 0x4d40278cc1087d 0x200441c87f7073e 0x230c2d8804d10de 0xcc03a80251c42)))) (q (q (q (w 0xbc00580990022 0xac3ec804b115e 0x2640028011004a 0x159413183a28057) (w 0x24146b6843504fa 0xc8401588d704fe 0x388446184b902c2 0x2640198011004a)) (q (w 0x23d453940118016 0xae0058438804b 0x105c0dc808900b5 0xa4405082510172) (w 0x141c4c981bf030e 0xce005815703d6 0x2c04c801102fd 0x4a025c0990f7a))) (q (q (w 0x4e00580990022 0x216c026c3050631 0x2c4c980110132 0x1a7c05d8754809f) (w 0x13bc274819906d6 0x14ac1c882fd147e 0x139c08086c480a3 0x37c3cc8ba51a8a)) (q (w 0x84402887f7019e 0x1f644c98315009e 0x584182888b1192 0xca41e280130b4a) (w 0x22bc00280e31186 0x12c008885b099e 0x17ea028c00b0132 0x173c17d81f9042a)))))) (q (q (q (q (q (w 0xc14071825b02c6 0x15bc30540538016 0x58c18c82cb0c1a 0x121c029828905de) (w 0x48c01d8409133e 0x1e6407780f1027a 0x5b44698a270fee 0x13cc0148a3f14a2)) (q (w 0x2324324805106f2 0x169403a83051116 0x128c07188c30026 0x228426788af0096) (w 0x1404c801110b6 0x2e9c06340298016 0x34ec1a880d5176a 0x1b0c389873f0df6))) (q (q (w 0xcec11982650d8a 0x13c108822b14d6 0x169403a888b1192 0x12c07188c30026) (w 0x25c400284cf115e 0x216c4c98305062a 0xee00580110132 0xf4c378848f133d)) (q (w 0xd5406f87990802 0xec3fb815b019e 0xc144c9831512e2 0x4c2d2807502c2) (w 0x12c25180e31186 0x216c26788af078a 0x2c00280990022 0xe0c3a1845e8077)))) (q (q (q (w 0x68434d829b071a 0x13e279837902da 0x1f6402780ef0099 0x216c26788af0076) (w 0x12c00980750022 0x1404c88c91116 0x3541f3404d8016 0x1cfc31e8d3b06a2)) (q (w 0x1afc36287710e26 0x29ac19d823304ca 0x8a4115867312e2 0x222c2b6804d0422) (w 0x4c2d28075060a 0xde402580e31186 0x1401d87d909e6 0x4442d84cf115e))) (q (q (w 0x2e92026c00b0132 0x96c56f828901be 0xd541e9841b0aca 0x18e40ad83b91442) (w 0x58418280e3000a 0x26442d84cf0096 0x1fda027c00b0022 0x235c01d804f009a)) (q (w 0xf1445080130052 0x167c53540298132 0x21bc41f80351ac6 0x216c18288a10052) (w 0xa600580110132 0xd601480410095 0xc1401981190ee5 0x2c0f587230a0e))))) (q (q (q (q (w 0x38c1828993062a 0xa425c801302c2 0x22bc008885b0096 0xce0058099006a) (w 0x199201dc1930f21 0x9e2d282df004e 0x7cc0ee865d0075 0x112431e403b9ba6)) (q (w 0x14b4248877109ea 0x23ac3e786930a5e 0xec148404182d6 0xbc4f28315075e) (w 0x4404c885b060a 0xbe00581f3093e 0x30ec0ec83f30ef1 0x25d4388866b1a72))) (q (q (w 0x1a5c1c28b6911e2 0x68469586eb0d22 0x4cc01780ef02da 0x1e6402081230252) (w 0xcc3ec8379004e 0x142b68d1d0fee 0x169403a888b1192 0xa4202804b0026)) (q (w 0x4442d80e31186 0x2c04c8035115e 0x4bc6948a8a804f 0xfe4230402f880a) (w 0x1fdc53783b9159a 0x2b1c11485cf005e 0x1d401388d7015a 0xa4202804b0026)))) (q (q (q (w 0x4442d80e31186 0x2c04c8035115e 0x25cc03f81a4804f 0xca4055803f00c2) (w 0x169403a84f30a46 0x34743fb402f880a 0x22bc005883f00de 0x222c4648005005e)) (q (w 0x1014025801300ea 0x1f6407188c30052 0x216c013886f10ee 0x1600580110132) (w 0xd5c6e5808d0fed 0x20fc2cf800511ae 0x1d4014802710de 0x38c46183050026))) (q (q (w 0x12c04c801110b6 0x11cc14840058016 0xa0c1018395048e 0x52008c00b00f6) (w 0x2c08180110226 0x1cfc09d8ce68023 0x1b043ef40138dfe 0x74a013c07305be)) (q (w 0x2c11340298016 0xce00582f6805f 0x20fa01ac00b062d 0x2c18c403b8016) (w 0x106005831a807f 0x42a025c00b1325 0x2c08f404d8016 0x14600581de809f)))))))) (q (q (q (q (q (q (q (w 0xc1a029c00b0609 0x2c4a840598016 0x186005835280bb 0x98a032c00b0895) (w 0x2c29440698016 0x1fe005828680d7 0x2ec2003c00b000d 0x2c45a40858016)) (q (w 0x23600589cc8117 0x155a049c00b1231 0x2c32540978016 0x27600588de8133) (w 0x115a050c00b11dd 0x2c32640a38016 0x29e005816e814b 0x19ba055c00b049d))) (q (q (w 0x2c41340b98016 0x31600581168177 0xc7a02bc00b00ad 0x2c18e40c78016) (w 0x33e00583d4819b 0xcfa068c00b0441 0x2c10d40d58016 0x376005847881b7)) (q (w 0x3ea06fc00b02b9 0x2c07440e38016 0x3b6005846a81d3 0x2282005c00b0231) (w 0x14400a40ef9c42 0x81408288ae80a3 0x34c24b808281e3 0x21a4310886e8107)))) (q (q (q (w 0x14268897c81a7 0x2d7a079c0050fba 0x2c9a07bc0050c3e 0x3ee73f80051026) (w 0x18c00340fd800a 0x6c0b381a30ab6 0x1a4446d848112f2 0x4b42958c1d0dea)) (q (w 0xc07e885b0fee 0x18c0c5884a80c7 0x18e00288e701e6 0x1e5a07ec0051505) (w 0x40631080050c0a 0x16544678bb3019d 0x4042cc8e451202 0x283c11985190bba))) (q (q (w 0xa5c03f8c4b07ca 0x26dc1e48b6502aa 0x1d7c37f8677121a 0xfbc1c584a30ed2) (w 0x2a6402d40cf800a 0x540548455082a 0x220c00b801f001a 0x48c09882330d72)) (q (w 0x1a145158b0f064a 0x16641c586770d36 0xfa00fc2d90c56 0x163c46786191766) (w 0x325420085190bba 0x1d0c3bf84271892 0x123c1f784a30e2a 0x1bfc00f89b68203))))) (q (q (q (q (w 0x268c24780710202 0x18ac3cb85991c8a 0x1ac0f380cf0c42 0x19428989b5014e) (w 0x128c045819d0096 0x1f5200fc0050c72 0x1d7c486815500ce 0xc9a033c0050c56)) (q (w 0xe2c399832501f2 0x1dfc5ea82b080e3 0xda40388677041a 0xe2c4db83c9052e) (w 0x1c60028621116e 0x325407a80471c85 0x26c5878325064e 0x1bd437e88f5121a))) (q (q (w 0x15fc31088b700e2 0x7c0338e4508a6 0x14045838b01fa 0x7e0028003164e) (w 0x212023c00516bd 0x110c0b683ff002e 0x1c5427b81310d36 0x147429389f70eee)) (q (w 0x1e64142848f176e 0x1ac10e83ef03ce 0x67428989b5014e 0x1446a88c90946) (w 0x5ac0008af280cf 0x25fc26e86cd097e 0x19dc34d8b0f16ca 0xf241b489b7052e)))) (q (q (q (w 0x2d944bf40018716 0x43a180718276 0x2161c583c9136e 0x25fc2ae87951709) (w 0x4ec6dd80f51b06 0x19dc067c73f0136 0x1f64042877f0efa 0x26dc02388c900ce)) (q (w 0x592033c38b0792 0x5c006801508aa 0x48c09886b91106 0x19dc5158b0f1896) (w 0x1e6416c807f0202 0x29c035821d03ce 0x12c0328513136a 0x235446484a3033a))) (q (q (w 0x16744618599052e 0x5e002838b1176 0x19dc00080cf0ef9 0x61c583c9136e) (w 0x43a1877f00e1 0xf2403380170fb2 0x11c1c588c9136e 0x3d421584648003)) (q (w 0x5e39f809b1b76 0x123c62486e9084d 0x79c0b587990246 0x29c035821d07de) (w 0x5c3ec8513136a 0x1c3c333873f161e 0x1bd437c86fd11ea 0xe2c02388d50002)))))) (q (q (q (q (q (w 0x128c00f885b1192 0x18c079808b0006 0x600287dd000a 0x34a00bc51300d5) (w 0x5a000c0050002 0x44734017800a 0xac16e4001800a 0x23400a401f800a)) (q (w 0x35407480478142 0x14c00f80638116 0x13c00a4065800a 0x3a404c804d809a) (w 0xca038c0d500cf 0x1ef2019c04f01a2 0x14c032802b00c6 0x11a000c0050002))) (q (q (w 0x37c1d783390496 0x1f72031c0d500a6 0x1447380050002 0x32402f8d708003) (w 0x30c0b5405f8196 0x1bd4348855f079a 0x1961c58c1d1376 0xe7a03fc2f501b9)) (q (w 0x1b6036807f01b6 0x54020c0d10081 0x19a042c0a1014a 0x18840764067819a) (w 0x26600283c5011b 0x26e002806701f5 0x10600a804f0081 0x26404d806d01f9)))) (q (q (q (w 0x284020404f8002 0x1402787fc8083 0xf14045808c809f 0x1ff4002804f0002) (w 0x13e0028b3b000a 0x13c04cc00516c1 0x2c2050c0970137 0x52c28784fd092e)) (q (w 0x18bc10f8082814b 0x386c3218647059a 0x72c0048079014a 0xbd406680670082) (w 0x2e4103806d00fe 0x33402b864900da 0x284000809b1142 0x22bc3de808b009e))) (q (q (w 0x140008057009e 0x10631280aa8003 0x1445d80e50981 0x19e0638276809f) (w 0x8fc21886ad1611 0x123c3968c6f056e 0x10142ce8933041e 0x13ac27889bd0906)) (q (w 0xc8400185230972 0x21bc1c587d91192 0x3a0c00087f70272 0x2ec02787f70272) (w 0x1b600080e500ce 0x31243cc80bd0109 0x3940368d0f0e72 0x40338523018a))))) (q (q (q (q (w 0x405580e50f7a 0x1b6000804f0c4a 0x21a44378625026d 0x425c806d1906) (w 0x16404e406d800a 0xfa414080e30522 0x16403d808480b3 0x19c03680e51186)) (q (w 0x2ac07287bd0002 0x402786250002 0x12e44078136809f 0x12f423486dc80cf) (w 0x19c42af82e119ae 0x19414b82b31376 0x170c693838b1172 0xc29188c910de))) (q (q (w 0x19a032c1350642 0x402780650c3e 0x19607280aa809f 0x1ef4033c02b10b5) (w 0x3dc027800100ca 0x1960028596809f 0x13e0008037009d 0xfc00585d3045d)) (q (w 0x5c309861b195e 0x5e0f280050a26 0x25143bf80130ef9 0x20e43fb80170fb2) (w 0x39402e88c90a46 0x21bc3de80670002 0x13c21780ab01ca 0xdc00040138002)))) (q (q (q (w 0x1ef2009c0f70026 0x47442d40178182 0x4c02b8e60809f 0x162c45e40138002) (w 0x22ba02ec0051176 0x189400980010236 0x60028013114e 0x1444c8013899e)) (q (w 0x19c25c805c80cf 0x19e00288bb0c3e 0x1894033406d8c42 0x14345a5811080f3) (w 0x1b400988a08107 0x1ef426980008027 0x1454041408580da 0x1406a81828107))) (q (q (w 0x27603c88d48137 0x400984b90136 0x372c031409b80da 0x1a4425f82c480c7) (w 0x26044b984070dea 0x1fdc298812f0722 0x216c029803300c6 0x25c15587d9016e)) (q (w 0x3ac282886f1c36 0x232425c800111aa 0x26c03c80051116 0x18e009808500da) (w 0x8ba03cc1eb0105 0x714005803f0546 0x1ba005c0050096 0x1405b406f8076))))))) (q (q (q (q (q (q (w 0x216c25c8001013a 0x2a041c01300da 0x21ba005c06b0c36 0x19c00081b70a2e) (w 0x1ae042806d0026 0x14c0de8be50ff5 0x20443e6409b876a 0x299461f8959010e)) (q (w 0x7cc17780b313ca 0xed403c8053093e 0x85c3f14087800a 0x1b346a489e715ea) (w 0x2644516409d870a 0x101c04e40a18426 0x19c2d5801312e6 0x34fc0a8805e813b))) (q (q (w 0x334424683f1011e 0x352433f809d0a5e 0xb7c04d83850142 0xaac3ec80870f32) (w 0x4c2828e1b00f2 0x71c0b0888b1192 0x4035806f10de 0x1d403385ab0106)) (q (w 0x984031808500da 0x1ef2000c06d00ce 0x172009c86f00ae 0x31c3de40578c42) (w 0x22ec2cb814c80bb 0x228202fc001000a 0x1884031c0010822 0x1494100406780be)))) (q (q (q (w 0x4e405d80f10fb2 0x13c06387f709a6 0x19c25c801701ca 0x5e00080ab00be) (w 0x235a027c62100bd 0x3cc0728001057a 0x247200bc0ab002e 0x19e5ed8c330296)) (q (w 0x13c46b80e11141 0x1bd46c1406b8002 0xe2407f846f1bea 0x156c00d800680db) (w 0x1b42378df50d22 0x1fda003c1350a4a 0x102c457800700ce 0x1ac25c80b70b3a))) (q (q (w 0x13c46b885b11aa 0x1402f8003002e 0x5e02f86250002 0x6e00a8069148d) (w 0x15e00b807100ad 0x15a00dc04d0035 0x36c03040578c3e 0x92c02fc33312e2)) (q (w 0x35402980330036 0x5c02b88d70037 0x14000857f0ad6 0x140008b24802f) (w 0x179c2368b608067 0x13c46188d71142 0x15e0028001002e 0xe2467e87ff06f9))))) (q (q (q (q (w 0x251a034c00111ae 0x1ec137827313be 0x179c1f480590022 0x230c46b88bb04c2) (w 0x17402b84b9002e 0x14000804f0f7a 0x1a4401e89788023 0x1e292800708de)) (q (w 0x5842aa8e6100ad 0x2dc13040118022 0x4445780570972 0x1402788bb10b6) (w 0x15ac00d88c68023 0xba00dc0050002 0xccc019897101b6 0x14c00b801b049a))) (q (q (w 0x17a00dc01101aa 0x6c46b88c3049a 0x5c008805301aa 0x2c9446b40118002) (w 0x8a00bc0050002 0x4400b80190b2e 0x1fa00dc001000a 0x6c43780991822)) (q (w 0x22a008c0170022 0x14045401b8b2e 0x3424541402f8022 0x1dc02a80148067) (w 0xd201ec17700fa 0x5dc03e807700a2 0x185c1228270806b 0x2bc22c80d71012)))) (q (q (q (w 0x12742f380c5122e 0xaec22c80d880a3 0x129c049818f096e 0x4fc0bc8051002a) (w 0x24a028c49d018a 0x36400a82bb031e 0x1274028845d122e 0x4fc2f38a17001a)) (q (w 0xbec24e8044802b 0x24c0c281da808b 0x342a28c5d09be 0x546ce804507fe) (w 0x56002813f018a 0x5421984970399 0xe201ec03d002b 0x24201cc3fb012a))) (q (q (w 0x11600685450c66 0x153405a87351355 0x1f401c8045092e 0xe62f380c5007a) (w 0x5606280350029 0x9644ed82450b29 0x11424e8a6501b2 0x367400485e70832)) (q (w 0xc40148abd0022 0x2601c8015005a 0x216c3fb809f19b5 0x4404b80ab1192) (w 0x1a40318040802b 0x22ec42d87f70fb2 0x4002801501e2 0x44002800a802b)))))) (q (q (q (q (q (w 0x95a014c0430017 0x9c4cf8a530466 0x4416f848f00e6 0x9c273800a804f) (w 0x230c2f380290a9a 0x216c45085ab003a 0x13443cc80f11176 0x14008804903ca)) (q (w 0x22005c7bd0002 0x2944461879903da 0x228427983790102 0x1344078885b0fb2) (w 0x400880670156 0x19c055800b130e 0x1400b804f002a 0x7c01587bc8013))) (q (q (w 0xdec51340098012 0x4473b87690d36 0x2c03380fc8017 0x1c3fb400b8032) (w 0x44045800310b6 0x5c00588af000a 0x19c04c40038012 0x2400b800b0006)) (q (w 0x41454587ee8007 0x4473b87690d36 0x14004801b0002 0x19c54140078022) (w 0x1e0028017000e 0x1c0028e0716c1 0x232001c0170006 0xe0018013000a)))) (q (q (q (w 0x1e0b0801909a9 0x1c4578037005d 0x11a001c0170006 0xb0c00140078146) (w 0x179c012865a8013 0x4442187f68017 0x32ac01286908027 0x4d446185e702d6)) (q (w 0x4403a8e210026 0x24027889110b6 0xf72009c003002e 0xcc00b401585aa) (w 0x6600280030026 0x201405f800f04b5 0xa2c01083b9055e 0x2b1c3fb8d530512))) (q (q (w 0x2b4091812f09f2 0x1f342028969087a 0x342402980751186 0x12b2007c0050022) (w 0x8cc1298b49002a 0x14643088613142a 0x324c32d8d77001a 0x4440a85e700a6)) (q (w 0xfc70e8798802b 0x16ac02585071922 0x6e00280111176 0xa942f1804d007d) (w 0xb541ee860b001a 0x6c3ec8379078e 0x235402980910c22 0x205408685e71a12))))) (q (q (q (w 0xcb402d804c801b 0x224030803f0466 0xb5415d896b1692 0x73c1ee84010152) (w 0x3428c8d0b015a 0x541bf83b112e2 0x1aa447886c30dfa 0x334c34886970d32)) (q (w 0x179c6aa87f7025e 0x16ac26788a1001e 0x1d40b080191176 0x14c00180170012) (w 0x3600280110026 0x4442d80ef1185 0x342c0058690801f 0x182c1d085d519a6))) (q (q (w 0x43409a83db0fee 0x216c43780e714fe 0x19400785e7102a 0x4403a84cf0046) (w 0x2400180170002 0x140194001801a 0x21bc01d8006800b 0x400b8053000a)) (w 0x3001a 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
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
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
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
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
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
  intro h16 h28 h36 h44 h56 h58 h59 h64 h81 h94 h106 h108 h120 h123 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2733475 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3985,(R u1 Z3 1),(R u1 Z3 1)⟩,Z820,Z1765,(R u120 Z2897 120)⟩,⟨⟨Z181,Z4089,Z181,Z181⟩,Z1040,(R u101 Z1998 101),Z3390⟩,⟨(R Z484 u42 42),(R u120 Z1227 120),Z2365,Z3620⟩,⟨(R Z643 u5 5),Z1554,Z2600,Z3895⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4021,(R u1 Z41 1),(R u1 Z41 1)⟩,Z923,(R u36 Z1825 36),(R u58 (R u57 Z2948 57) 58)⟩,⟨⟨(R Z294 u69 69),(R Z4130 u124 124),(R Z294 u69 69),(R Z294 u69 69)⟩,(R u85 Z1106 85),(R Z2059 u100 100),Z3451⟩,⟨Z506,Z1341,Z2387,Z3670⟩,⟨Z681,Z1583,(R u36 Z2655 36),Z3919⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4043,(R u1 Z91 1),(R u1 Z91 1)⟩,Z957,(R u101 (R Z1904 u69 69) 101),(R (R (R Z3206 u94 94) u122 122) u128 128)⟩,⟨⟨Z353,Z4148,Z353,Z353⟩,(R u85 Z1156 85),(R (R Z2195 u44 44) u59 59),Z3510⟩,⟨Z541,Z1423,Z2420,Z3763⟩,⟨(R Z721 u94 94),Z1603,(R u101 (R u85 Z2742 85) 101),Z3939⟩⟩,⟨⟨⟨Z149,Z4065,Z149,Z149⟩,Z995,Z1957,Z3318⟩,⟨(R u1 Z417 1),(R Z1205 u56 56),(R u101 Z2317 101),Z3564⟩,⟨Z565,(R u85 Z1490 85),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3860⟩,⟨Z775,Z1659,Z2824,Z3963⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3997,(R u65 Z19 65),(R u65 Z19 65)⟩,Z826,(R u36 Z1775 36),(R u120 Z2908 120)⟩,⟨⟨(R Z192 u100 100),Z4093,(R Z192 u100 100),(R Z192 u100 100)⟩,(R u85 Z1060 85),(R u36 Z2016 36),Z3415⟩,⟨(R u106 Z492 106),(R u121 Z1271 121),Z2369,Z3641⟩,⟨Z648,Z1559,(R (R Z2618 u49 49) u59 59),Z3900⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4027,(R u65 Z62 65),(R u65 Z62 65)⟩,Z927,(R (R u36 Z1842 36) u44 44),(R u58 (R u57 Z2955 57) 58)⟩,⟨⟨Z300,Z4134,Z300,Z300⟩,(R Z1128 u94 94),(R u121 Z2102 121),Z3460⟩,⟨Z516,(R (R (R Z1365 u25 25) u28 28) u59 59),Z2391,Z3721⟩,⟨(R Z693 u16 16),Z1587,Z2662,Z3924⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4049,(R u1 Z103 1),(R u1 Z103 1)⟩,Z969,(R u37 Z1908 37),Z3211⟩,⟨⟨(R Z377 u16 16),(R Z4156 u124 124),(R Z377 u16 16),(R Z377 u16 16)⟩,(R u85 Z1167 85),(R u108 Z2205 108),Z3517⟩,⟨Z545,Z1431,Z2426,Z3789⟩,⟨(R Z746 u16 16),(R (R (R Z1629 u16 16) u28 28) u64 64),(R Z2776 u56 56),Z3945⟩⟩,⟨⟨⟨Z155,Z4071,Z155,Z155⟩,(R Z1015 u28 28),(R u37 Z1961 37),Z3323⟩,⟨(R u65 Z443 65),(R u120 Z1215 120),Z2332,Z3575⟩,⟨(R (R Z589 u28 28) u44 44),Z1503,(R u121 Z2516 121),Z3864⟩,⟨Z806,(R u101 (R u65 Z1698 65) 101),(R u120 Z2838 120),Z3967⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4006,(R u65 Z27 65),(R u65 Z27 65)⟩,Z883,Z1809,(R u121 Z2939 121)⟩,⟨⟨(R Z270 u5 5),Z4100,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R Z2035 u56 56),Z3432⟩,⟨(R u106 Z498 106),Z1288,(R u106 Z2373 106),Z3656⟩,⟨Z657,Z1563,(R Z2642 u123 123),Z3905⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4033,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z934 u81 81),(R u37 (R Z1888 u5 5) 37),(R u121 Z3138 121)⟩,⟨⟨Z333,Z4139,Z333,Z333⟩,(R u21 Z1132 21),(R u108 (R u106 Z2156 106) 108),Z3495⟩,⟨Z520,Z1384,Z2401,Z3742⟩,⟨Z701,Z1592,(R u120 Z2674 120),Z3930⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4055,(R u65 Z126 65),(R u65 Z126 65)⟩,Z979,(R u101 Z1933 101),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z401,Z4160,Z401,Z401⟩,(R u85 Z1171 85),(R u108 (R u106 Z2253 106) 108),Z3524⟩,⟨Z550,(R Z1442 u124 124),Z2430,Z3816⟩,⟨Z754,Z1638,(R u120 Z2793 120),Z3951⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4077,(R u36 Z159 36),(R u36 Z159 36)⟩,Z1020,(R u37 Z1972 37),Z3333⟩,⟨Z460,Z1219,Z2344,Z3602⟩,⟨(R u108 Z601 108),Z1512,Z2583,Z3874⟩,⟨Z811,(R u36 Z1724 36),(R u120 Z2842 120),Z3973⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4017,(R u1 Z36 1),(R u1 Z36 1)⟩,Z908,(R Z1813 u100 100),(R u121 Z2943 121)⟩,⟨⟨Z288,Z4125,Z288,Z288⟩,(R u21 Z1079 21),(R u120 Z2051 120),Z3437⟩,⟨Z502,(R (R Z1337 u94 94) u122 122),Z2382,Z3663⟩,⟨(R Z669 u69 69),Z1572,Z2647,(R Z3915 u124 124)⟩⟩,⟨⟨⟨Z87,Z4037,Z87,Z87⟩,Z945,(R u101 Z1894 101),Z3158⟩,⟨⟨Z343,Z4143,Z343,Z343⟩,(R u21 Z1143 21),Z2170,Z3505⟩,⟨Z531,(R Z1392 u123 123),Z2414,Z3758⟩,⟨Z712,Z1598,(R (R Z2697 u100 100) u124 124),Z3934⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4059,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z983 u81 81),(R u101 Z1938 101),(R (R Z3260 u123 123) u128 128)⟩,⟨⟨Z405,Z4167,Z405,Z405⟩,Z1190,(R u37 Z2278 37),Z3546⟩,⟨Z556,(R u21 Z1449 21),(R (R Z2456 u44 44) u64 64),Z3825⟩,⟨Z771,(R (R Z1655 u94 94) u128 128),Z2798,(R Z3958 u124 124)⟩⟩,⟨⟨⟨Z173,Z4085,Z173,Z173⟩,Z1036,(R u101 Z1988 101),Z3341⟩,⟨Z473,(R u120 Z1223 120),(R u106 Z2356 106),Z3616⟩,⟨Z612,Z1516,(R Z2591 u122 122),Z3881⟩,⟨Z815,(R u106 Z1755 106),Z2852,Z3979⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3987,(R u1 Z7 1),(R u1 Z7 1)⟩,Z822,(R u36 Z1770 36),(R u120 Z2898 120)⟩,⟨⟨Z184,Z4090,Z184,Z184⟩,Z1041,(R u101 Z1999 101),Z3394⟩,⟨Z488,(R u120 Z1228 120),(R u106 Z2366 106),Z3632⟩,⟨(R Z644 u5 5),Z1556,Z2613,Z3896⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4024,(R u1 Z43 1),(R u1 Z43 1)⟩,Z924,(R u36 Z1837 36),(R u58 (R u57 Z2950 57) 58)⟩,⟨⟨(R Z295 u69 69),Z4131,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u85 Z1108 85),(R u121 (R u106 Z2093 106) 121),Z3452⟩,⟨Z512,Z1358,Z2388,Z3689⟩,⟨Z690,Z1584,Z2656,Z3920⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4044,(R u1 Z92 1),(R u1 Z92 1)⟩,Z959,Z1905,(R (R (R Z3207 u94 94) u122 122) u128 128)⟩,⟨⟨Z372,(R Z4151 u124 124),Z372,Z372⟩,(R u85 Z1157 85),(R (R Z2196 u41 41) u59 59),Z3512⟩,⟨Z542,Z1425,Z2421,Z3764⟩,⟨(R Z722 u94 94),Z1605,(R u101 (R u85 Z2745 85) 101),Z3940⟩⟩,⟨⟨⟨(R u36 Z150 36),Z4066,(R u36 Z150 36),(R u36 Z150 36)⟩,(R Z1011 u28 28),Z1958,Z3319⟩,⟨(R u65 Z434 65),(R Z1206 u56 56),(R u101 Z2322 101),Z3566⟩,⟨Z567,(R u85 Z1493 85),(R u108 Z2468 108),Z3861⟩,⟨Z776,(R u37 (R u1 Z1666 1) 37),(R Z2829 u56 56),Z3964⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3999,(R u65 Z21 65),(R u65 Z21 65)⟩,Z829,Z1785,(R (R u120 Z2909 120) u128 128)⟩,⟨⟨(R Z193 u100 100),(R Z4097 u124 124),(R Z193 u100 100),(R Z193 u100 100)⟩,(R u85 Z1062 85),(R u36 Z2022 36),Z3417⟩,⟨(R u106 Z495 106),(R u121 Z1274 121),Z2370,Z3645⟩,⟨Z650,Z1560,(R Z2619 u59 59),Z3901⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4028,(R u65 Z63 65),(R u65 Z63 65)⟩,Z929,(R (R u36 Z1843 36) u44 44),(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64)⟩,⟨⟨(R Z323 u5 5),Z4135,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1129,(R u121 Z2106 121),Z3465⟩,⟨Z517,(R (R Z1366 u28 28) u59 59),Z2392,Z3722⟩,⟨(R Z694 u16 16),Z1588,(R u36 Z2663 36),Z3925⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4050,(R u65 Z116 65),(R u65 Z116 65)⟩,Z970,(R u37 Z1910 37),Z3231⟩,⟨⟨(R Z379 u16 16),(R Z4157 u124 124),(R Z379 u16 16),(R Z379 u16 16)⟩,(R u85 Z1168 85),Z2214,Z3519⟩,⟨Z546,Z1432,Z2427,Z3792⟩,⟨(R Z747 u16 16),(R (R Z1630 u16 16) u64 64),(R u120 Z2790 120),Z3946⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4072,(R u36 Z156 36),(R u36 Z156 36)⟩,Z1016,(R u37 Z1962 37),Z3325⟩,⟨(R u65 Z449 65),Z1216,Z2333,Z3577⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z1504,(R Z2537 u81 81),Z3866⟩,⟨Z807,(R u101 (R u65 Z1703 65) 101),(R u120 Z2839 120),Z3968⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4011 u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,Z896,Z1810,(R u121 Z2940 121)⟩,⟨⟨Z284,Z4101,Z284,Z284⟩,Z1076,(R u120 Z2045 120),Z3433⟩,⟨Z499,(R (R Z1309 u25 25) u28 28),(R u106 Z2374 106),Z3658⟩,⟨Z660,Z1566,(R Z2644 u123 123),Z3908⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4034,(R u65 Z68 65),(R u65 Z68 65)⟩,Z936,(R u101 Z1889 101),(R u121 Z3143 121)⟩,⟨⟨Z334,Z4140,Z334,Z334⟩,(R u21 Z1133 21),(R u108 (R u106 Z2158 106) 108),Z3496⟩,⟨Z521,(R Z1389 u123 123),Z2408,Z3746⟩,⟨Z702,Z1595,Z2677,Z3931⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4056,(R u65 Z127 65),(R u65 Z127 65)⟩,Z980,(R u101 Z1934 101),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z402,Z4161,Z402,Z402⟩,Z1180,(R u108 (R u106 Z2262 106) 108),Z3525⟩,⟨Z551,(R Z1444 u124 124),Z2432,Z3820⟩,⟨Z764,Z1640,(R u120 Z2794 120),Z3952⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4078,(R u36 Z160 36),(R u36 Z160 36)⟩,Z1027,(R u101 Z1985 101),Z3335⟩,⟨Z462,Z1220,Z2345,Z3613⟩,⟨(R u108 Z609 108),Z1513,Z2586,Z3875⟩,⟨Z812,(R u36 Z1725 36),Z2849,Z3974⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4018,(R u1 Z37 1),(R u1 Z37 1)⟩,Z920,(R Z1814 u100 100),(R u121 Z2944 121)⟩,⟨⟨Z289,Z4126,Z289,Z289⟩,(R u21 Z1080 21),Z2052,Z3439⟩,⟨(R u106 Z503 106),(R Z1338 u122 122),Z2383,Z3665⟩,⟨(R Z670 u69 69),Z1573,Z2649,Z3916⟩⟩,⟨⟨⟨Z88,Z4040,Z88,Z88⟩,Z946,(R u101 Z1895 101),(R u58 Z3177 58)⟩,⟨⟨Z344,(R Z4145 u124 124),Z344,Z344⟩,(R u21 Z1144 21),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3506⟩,⟨Z532,(R Z1393 u123 123),Z2416,Z3760⟩,⟨(R Z718 u94 94),Z1599,(R u37 (R u21 Z2710 21) 37),Z3935⟩⟩,⟨⟨⟨Z139,(R Z4062 u124 124),Z139,Z139⟩,(R Z985 u81 81),(R u101 Z1939 101),(R (R Z3262 u123 123) u128 128)⟩,⟨Z406,Z1193,(R (R Z2299 u41 41) u61 61),Z3550⟩,⟨Z557,(R u21 Z1455 21),(R (R Z2457 u16 16) u44 44),Z3830⟩,⟨Z772,(R (R Z1656 u94 94) u128 128),Z2804,Z3959⟩⟩,⟨⟨⟨Z175,Z4086,Z175,Z175⟩,Z1037,(R u101 Z1995 101),Z3378⟩,⟨Z476,(R u120 Z1224 120),Z2358,Z3617⟩,⟨Z618,Z1517,(R Z2592 u122 122),Z3883⟩,⟨Z817,(R u106 Z1756 106),Z2858,Z3980⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3989,(R u1 Z16 1),(R u1 Z16 1)⟩,Z823,(R u36 Z1773 36),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨(R Z189 u100 100),Z4091,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u21 Z1044 21),(R u101 Z2000 101),Z3399⟩,⟨(R u106 Z489 106),(R u121 Z1265 121),(R u106 Z2367 106),Z3635⟩,⟨Z645,Z1557,(R (R Z2615 u49 49) u59 59),Z3897⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4025,(R u1 Z44 1),(R u1 Z44 1)⟩,Z925,(R (R u36 Z1839 36) u44 44),(R u58 (R u57 Z2951 57) 58)⟩,⟨⟨(R Z296 u69 69),Z4132,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1109 85),(R u121 (R u106 Z2096 106) 121),Z3454⟩,⟨Z513,(R (R (R Z1363 u25 25) u28 28) u59 59),Z2389,Z3716⟩,⟨Z691,Z1585,(R u36 Z2657 36),Z3922⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4047 u124 124),(R u1 Z101 1),(R u1 Z101 1)⟩,Z967,(R u37 Z1906 37),(R (R Z3209 u94 94) u122 122)⟩,⟨⟨(R Z374 u16 16),Z4152,(R Z374 u16 16),(R Z374 u16 16)⟩,(R u85 Z1159 85),(R u108 Z2201 108),Z3514⟩,⟨Z543,Z1426,Z2424,Z3784⟩,⟨(R Z723 u94 94),Z1606,(R u101 (R u85 Z2746 85) 101),Z3943⟩⟩,⟨⟨⟨(R u36 Z151 36),Z4069,(R u36 Z151 36),(R u36 Z151 36)⟩,(R Z1013 u28 28),(R u37 Z1959 37),Z3321⟩,⟨(R u65 Z437 65),Z1213,Z2325,Z3569⟩,⟨(R (R Z587 u16 16) u44 44),(R Z1496 u94 94),(R u108 Z2479 108),Z3862⟩,⟨Z804,(R u37 (R u1 Z1672 1) 37),(R Z2830 u56 56),Z3965⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4001,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 (R u1 Z836 1) 21),Z1791,(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z247,(R Z4098 u124 124),Z247,Z247⟩,(R u85 Z1064 85),(R u36 Z2024 36),Z3418⟩,⟨Z496,(R u121 Z1277 121),Z2371,Z3652⟩,⟨Z651,Z1561,Z2639,Z3902⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4031 u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z930 u81 81),(R (R u36 Z1844 36) u44 44),(R u121 Z3132 121)⟩,⟨⟨(R Z326 u5 5),Z4136,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u21 Z1130 21),(R u121 Z2109 121),Z3467⟩,⟨Z518,Z1373,Z2394,Z3724⟩,⟨(R Z695 u16 16),Z1589,(R u36 Z2667 36),Z3926⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4051,(R u65 Z117 65),(R u65 Z117 65)⟩,Z971,(R u37 Z1911 37),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z395,Z4158,Z395,Z395⟩,(R u85 Z1169 85),(R Z2222 u123 123),Z3521⟩,⟨Z547,Z1434,Z2428,Z3800⟩,⟨(R Z748 u16 16),(R (R (R Z1631 u16 16) u28 28) u64 64),(R u120 Z2791 120),Z3947⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4073,(R u36 Z157 36),(R u36 Z157 36)⟩,Z1017,(R u37 Z1969 37),Z3327⟩,⟨Z455,(R u120 Z1217 120),Z2339,Z3578⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z1506,Z2541,Z3868⟩,⟨Z808,(R u101 (R u65 Z1704 65) 101),(R u120 Z2840 120),Z3971⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4013,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z898,Z1811,(R u121 Z2941 121)⟩,⟨⟨Z286,Z4102,Z286,Z286⟩,(R u21 Z1077 21),Z2046,Z3434⟩,⟨(R u106 Z500 106),Z1328,Z2375,Z3660⟩,⟨(R Z665 u69 69),Z1569,(R Z2645 u123 123),Z3909⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4035,(R u65 Z69 65),(R u65 Z69 65)⟩,Z943,(R u101 Z1890 101),(R u121 Z3144 121)⟩,⟨⟨Z335,Z4141,Z335,Z335⟩,(R u21 Z1141 21),(R u106 Z2161 106),Z3500⟩,⟨Z522,(R Z1390 u123 123),Z2411,Z3752⟩,⟨Z706,Z1596,(R u120 Z2680 120),Z3932⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4057,(R u65 Z128 65),(R u65 Z128 65)⟩,Z981,(R u101 Z1936 101),(R (R Z3258 u123 123) u128 128)⟩,⟨⟨Z403,(R Z4165 u124 124),Z403,Z403⟩,Z1182,(R (R u108 (R Z2274 u100 100) 108) u124 124),Z3540⟩,⟨Z554,(R Z1445 u124 124),Z2435,Z3821⟩,⟨Z765,(R Z1653 u94 94),(R u120 Z2795 120),Z3953⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4083,(R u36 Z161 36),(R u36 Z161 36)⟩,Z1029,(R u101 Z1986 101),Z3337⟩,⟨Z470,(R u120 Z1221 120),Z2349,Z3614⟩,⟨(R u108 Z610 108),Z1514,(R Z2588 u122 122),Z3879⟩,⟨Z813,(R u36 Z1728 36),Z2850,Z3975⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4019,(R u1 Z39 1),(R u1 Z39 1)⟩,Z921,(R u36 Z1822 36),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z291,Z4127,Z291,Z291⟩,(R u85 Z1103 85),(R u120 Z2053 120),Z3447⟩,⟨(R u106 Z504 106),(R (R Z1339 u94 94) u122 122),Z2385,Z3666⟩,⟨Z671,Z1580,(R u36 Z2650 36),Z3917⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4041,(R u1 Z89 1),(R u1 Z89 1)⟩,Z954,(R u101 Z1896 101),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z346,Z4146,Z346,Z346⟩,(R u21 Z1145 21),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3508⟩,⟨Z538,Z1421,Z2417,Z3761⟩,⟨Z719,Z1600,(R u37 (R u21 Z2716 21) 37),(R Z3937 u124 124)⟩⟩,⟨⟨⟨Z141,Z4063,Z141,Z141⟩,(R Z988 u81 81),(R u101 Z1940 101),(R Z3263 u123 123)⟩,⟨(R u1 Z408 1),Z1196,(R u101 Z2304 101),Z3551⟩,⟨Z558,(R u85 Z1487 85),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3854⟩,⟨Z773,(R Z1657 u128 128),Z2806,Z3960⟩⟩,⟨⟨⟨Z178,Z4087,Z178,Z178⟩,Z1038,(R u101 Z1996 101),Z3384⟩,⟨(R Z481 u42 42),Z1225,(R u106 Z2361 106),Z3618⟩,⟨Z621,Z1525,(R Z2593 u122 122),Z3885⟩,⟨Z818,(R u106 Z1758 106),(R u120 Z2889 120),Z3981⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3990,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z825,(R u36 Z1774 36),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨(R Z191 u100 100),Z4092,(R Z191 u100 100),(R Z191 u100 100)⟩,(R u21 (R Z1059 u5 5) 21),Z2011,Z3412⟩,⟨Z491,(R u121 Z1268 121),(R u106 Z2368 106),Z3639⟩,⟨Z647,Z1558,(R (R Z2616 u49 49) u59 59),Z3898⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4026,(R u1 Z45 1),(R u1 Z45 1)⟩,Z926,(R (R u36 Z1840 36) u44 44),(R u58 (R u57 Z2953 57) 58)⟩,⟨⟨(R Z298 u69 69),Z4133,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1112 85),(R u121 (R u106 Z2100 106) 121),Z3458⟩,⟨Z515,(R (R (R Z1364 u25 25) u28 28) u59 59),Z2390,Z3719⟩,⟨(R Z692 u16 16),Z1586,(R u36 Z2661 36),Z3923⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4048,(R u1 Z102 1),(R u1 Z102 1)⟩,Z968,(R u37 Z1907 37),(R (R (R Z3210 u94 94) u122 122) u128 128)⟩,⟨⟨(R Z375 u16 16),Z4153,(R Z375 u16 16),(R Z375 u16 16)⟩,(R u85 Z1166 85),(R u108 Z2203 108),Z3515⟩,⟨Z544,Z1428,Z2425,Z3787⟩,⟨Z724,(R (R Z1627 u16 16) u28 28),Z2753,Z3944⟩⟩,⟨⟨⟨Z152,Z4070,Z152,Z152⟩,(R Z1014 u28 28),(R u37 Z1960 37),Z3322⟩,⟨(R u65 Z441 65),Z1214,Z2329,Z3572⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z1501,(R Z2485 u128 128),Z3863⟩,⟨Z805,(R u101 (R u65 Z1692 65) 101),(R u120 Z2837 120),Z3966⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4003,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 (R u1 Z842 1) 21),Z1808,(R (R u120 Z2911 120) u128 128)⟩,⟨⟨Z262,Z4099,Z262,Z262⟩,(R u85 Z1066 85),(R u36 Z2029 36),Z3427⟩,⟨Z497,(R u121 Z1280 121),(R u106 Z2372 106),Z3654⟩,⟨Z656,Z1562,(R Z2641 u123 123),Z3904⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4032,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z932 u81 81),(R u37 Z1874 37),(R u121 Z3137 121)⟩,⟨⟨Z331,(R Z4138 u124 124),Z331,Z331⟩,(R u21 Z1131 21),(R u108 (R u106 Z2154 106) 108),Z3488⟩,⟨Z519,Z1375,Z2399,Z3733⟩,⟨(R Z697 u16 16),Z1591,(R Z2669 u56 56),Z3927⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4052,(R u65 Z118 65),(R u65 Z118 65)⟩,Z972,(R u101 Z1932 101),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z400,Z4159,Z400,Z400⟩,(R u85 Z1170 85),(R u108 (R u106 Z2250 106) 108),Z3522⟩,⟨Z548,Z1437,Z2429,Z3810⟩,⟨(R Z749 u16 16),(R (R (R Z1632 u16 16) u28 28) u64 64),(R u120 Z2792 120),Z3948⟩⟩,⟨⟨⟨Z158,(R Z4076 u124 124),Z158,Z158⟩,Z1018,(R u37 Z1971 37),Z3328⟩,⟨Z459,(R u120 Z1218 120),Z2343,Z3579⟩,⟨(R u108 Z598 108),Z1511,Z2580,Z3873⟩,⟨Z809,Z1712,(R u120 Z2841 120),Z3972⟩⟩⟩,⟨⟨⟨⟨Z35,Z4015,Z35,Z35⟩,Z899,(R Z1812 u100 100),(R u121 Z2942 121)⟩,⟨⟨Z287,Z4124,Z287,Z287⟩,(R u21 Z1078 21),(R u120 Z2047 120),Z3436⟩,⟨(R u106 Z501 106),(R (R Z1336 u94 94) u122 122),Z2379,Z3661⟩,⟨(R Z666 u69 69),Z1571,(R Z2646 u123 123),Z3910⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4036,(R u65 Z71 65),(R u65 Z71 65)⟩,Z944,(R u101 Z1891 101),(R u121 Z3150 121)⟩,⟨⟨Z336,Z4142,Z336,Z336⟩,(R u21 Z1142 21),(R (R u106 Z2168 106) u122 122),Z3501⟩,⟨Z528,(R Z1391 u123 123),Z2412,Z3756⟩,⟨Z710,Z1597,(R u120 Z2686 120),Z3933⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4058,(R u65 Z129 65),(R u65 Z129 65)⟩,Z982,(R u101 Z1937 101),(R (R Z3259 u123 123) u128 128)⟩,⟨⟨Z404,(R Z4166 u124 124),Z404,Z404⟩,Z1187,Z2276,Z3545⟩,⟨Z555,(R Z1446 u124 124),Z2437,Z3823⟩,⟨Z766,(R (R Z1654 u94 94) u128 128),Z2797,Z3954⟩⟩,⟨⟨⟨Z172,Z4084,Z172,Z172⟩,Z1035,(R u101 Z1987 101),Z3339⟩,⟨Z471,Z1222,(R Z2354 u42 42),Z3615⟩,⟨(R u108 Z611 108),Z1515,(R Z2589 u122 122),Z3880⟩,⟨Z814,(R Z1737 u42 42),Z2851,(R Z3978 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4020,(R u1 Z40 1),(R u1 Z40 1)⟩,Z922,(R u36 Z1824 36),(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨Z293,Z4128,Z293,Z293⟩,(R u85 Z1105 85),(R u120 Z2057 120),Z3449⟩,⟨(R u106 Z505 106),(R (R Z1340 u94 94) u122 122),Z2386,Z3668⟩,⟨Z677,Z1582,Z2651,Z3918⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4042,(R u1 Z90 1),(R u1 Z90 1)⟩,Z956,(R u101 Z1898 101),(R (R Z3205 u122 122) u128 128)⟩,⟨⟨(R Z349 u69 69),Z4147,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1154,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3509⟩,⟨Z539,Z1422,Z2418,Z3762⟩,⟨(R Z720 u94 94),Z1601,(R u101 (R u85 Z2736 85) 101),Z3938⟩⟩,⟨⟨⟨Z146,Z4064,Z146,Z146⟩,Z989,(R u101 Z1941 101),Z3317⟩,⟨(R u1 Z411 1),Z1199,(R u101 Z2311 101),Z3563⟩,⟨Z564,(R u85 Z1488 85),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3858⟩,⟨Z774,(R (R Z1658 u94 94) u128 128),Z2823,Z3961⟩⟩,⟨⟨⟨Z179,Z4088,Z179,Z179⟩,Z1039,(R u101 Z1997 101),Z3388⟩,⟨(R Z483 u42 42),(R u120 Z1226 120),(R u106 Z2362 106),Z3619⟩,⟨Z622,Z1553,Z2594,Z3886⟩,⟨Z819,(R Z1761 u100 100),(R u120 Z2892 120),Z3983⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
