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
private def s2731390 : Store4 := (node (node (node (node (node (lf 57349) (lf 12282388627) (lf 1071984270166769830) (lf 105563719991326)) (node (lf 10403094675) (lf 106115691405471) (lf 1908921) (lf 139650862661696)) (node (lf 7010483411371519295630) (lf 1477237857751449608) (lf 3522857) (lf 7010483411371519295630)) (node (lf 97318121824421) (lf 1540282755446259734) (lf 3309935) (lf 97318121824421))) (node (node (lf 13221601413) (lf 1396149973036613654) (lf 909419) (lf 15435874339)) (node (lf 12147925125) (lf 9371810785588751548590) (lf 69826438225983) (lf 15435874390)) (node (lf 55528357437477) (lf 6241755205) (lf 3350935) (lf 55528357437477)) (node (lf 1417261) (lf 14832853149) (lf 98965710602256) (lf 1417261))) (node (node (lf 1122313) (lf 864792845495992488) (lf 69826438291503) (lf 100067638165556)) (node (lf 13745439023113) (lf 565315) (lf 3293443) (lf 15772467302)) (node (lf 1026919682631049348) (lf 14027448519) (lf 3539273) (lf 1026919682631049348)) (node (lf 7449600047) (lf 69825364418639) (lf 12080021528) (lf 7449600047))) (node (node (lf 918828892453707908) (lf 68723839311901) (lf 15906709713) (lf 12214599734)) (node (lf 1286173) (lf 5839052807) (lf 3490073) (lf 1286173)) (node (lf 100617059360903) (lf 114912791199888) (lf 3408225) (lf 100617059360903)) (node (lf 106114751783057) (lf 1062977070778040516) (lf 98966515908636) (lf 106114751783057)))) (node (node (node (lf 1597573) (lf 1387141674136010772) (lf 7047274537) (lf 10603986974)) (node (lf 1220629) (lf 140200686117047) (lf 16980598971) (lf 1597536)) (node (lf 8191210140077751713934) (lf 1679555) (lf 3309867) (lf 8191210140077751713934)) (node (lf 101716168335497) (lf 14967070875) (lf 3449251) (lf 101716168335497))) (node (node (lf 1006706695) (lf 855785096552530070) (lf 2056427) (lf 100066832859176)) (node (lf 47830433718291) (lf 1581121) (lf 1720444884026638398) (lf 17046683734)) (node (lf 88255274414894044026257412) (lf 14832738501) (lf 3473729) (lf 88255274414894044026257412)) (node (lf 7315365933) (lf 139103053652125) (lf 13087408144) (lf 7315365933))) (node (node (lf 1677795333) (lf 16845889723) (lf 16040911055) (lf 12080300084)) (node (lf 153933305790472) (lf 1728707) (lf 3482023) (lf 16913358972)) (node (lf 30239321546759) (lf 14966972615) (lf 3260747) (lf 30239321546759)) (node (lf 16040452263) (lf 139652943790286) (lf 1597464) (lf 16040452263))) (node (node (lf 96217938927759) (lf 35738356244535) (lf 130857454665904) (lf 15772074038)) (node (lf 121506840682651) (lf 127007486173319) (lf 3359007) (lf 121506840682651)) (node (lf 1035927981531660455) (lf 1810643) (lf 3539297) (lf 1035927981531660455)) (node (lf 106114751766673) (lf 1892455) (lf 13087506460) (lf 106114751766673)))) (node (node (node (lf 1409359877) (lf 99517749035156) (lf 1908967) (lf 138549069316126)) (node (lf 29139004497941) (lf 105015911309471) (lf 2072701) (lf 15436636262)) (node (lf 106113677893777) (lf 1925327) (lf 3391797) (lf 106113677893777)) (node (lf 8560118009301034107016) (lf 1810525) (lf 3416479) (lf 8560118009301034107016))) (node (node (lf 4765048839) (lf 106115288719541) (lf 15906676909) (lf 11274993704)) (node (lf 30238247673863) (lf 175926223028272) (lf 140203706269886) (lf 1925216)) (node (lf 125906229469349) (lf 8707854109071898083468) (lf 3178821) (lf 125906229469349)) (node (lf 15906218149) (lf 69825498701915) (lf 126453501706256) (lf 15906218149))) (node (node (lf 2751668233) (lf 35738222026805) (lf 16040714415) (lf 12080472116)) (node (lf 102815008792731) (lf 6778560517) (lf 3211535) (lf 102815008792731)) (node (lf 56628540137479) (lf 8781650092566125265038) (lf 3424599) (lf 56628540137479)) (node (lf 1450033) (lf 193520556818512) (lf 15435874328) (lf 1450033))) (node (node (lf 6493974569610265067656) (lf 35738356211743) (lf 2056371) (lf 13087801408)) (node (lf 990878240020267148) (lf 126457193447558) (lf 3211559) (lf 990878240020267148)) (node (lf 1384489) (lf 1810581) (lf 3424615) (lf 1384489)) (node (lf 12953460905) (lf 1612345848116068390) (lf 126454307012636) (lf 12953460905)))) (node (node (node (lf 9463472261) (lf 170428463505446) (lf 15638241449) (lf 12214255651)) (node (lf 12147925139) (lf 140200551833775) (lf 16980590812) (lf 17046683715)) (node (lf 319523) (lf 1679437) (lf 3473719) (lf 319523)) (node (lf 1925293) (lf 53332555702301) (lf 3506559) (lf 1925293))) (node (node (lf 11208417415) (lf 106115288703145) (lf 139104127590605) (lf 11275165736)) (node (lf 47832447049751) (lf 106115624272032) (lf 3195139) (lf 15772450916)) (node (lf 810742502202318980) (lf 6375989319) (lf 3408201) (lf 810742502202318980)) (node (lf 3288719375) (lf 69825498701903) (lf 10469212184) (lf 3288719375))) (node (node (lf 86321394720901) (lf 35738221977629) (lf 9372022478413690945710) (lf 105565330604086)) (node (lf 102815008776339) (lf 1026932878448541828) (lf 3375385) (lf 102815008776339)) (node (lf 100617059377319) (lf 53331750395921) (lf 3178845) (lf 100617059377319)) (node (lf 35737416605713) (lf 13134568226422339960868) (lf 17046683672) (lf 35737416605713))) (node (node (lf 7674638256168252850312) (lf 69823350956063) (lf 137454121795762) (lf 126456722931776)) (node (lf 10551960982613777367054) (lf 7047094281) (lf 3375401) (lf 10551960982613777367054)) (node (lf 10920940892388331929636) (lf 188022797295686) (lf 3309933) (lf 10920940892388331929636)) (node (lf 12282405043) (lf 131407143297191) (lf 139648446742556) (lf 12282405043))))) (node (node (node (node (lf 9518817198302440767492) (lf 837769598330101906) (lf 1908841) (lf 10603749406)) (node (lf 12013756563) (lf 140200686117051) (lf 1900728) (lf 704579)) (node (lf 8191210140627843104918) (lf 1477237857751433224) (lf 3195179) (lf 8191210140627843104918)) (node (lf 101716168335525) (lf 1794139) (lf 3342703) (lf 101716168335525))) (node (node (lf 11074183301) (lf 105015777091751) (lf 1941739) (lf 16912449571)) (node (lf 1237015) (lf 9371810785588751548574) (lf 210015244632158) (lf 876630)) (node (lf 29139809902597) (lf 7315628109) (lf 3375425) (lf 29139809902597)) (node (lf 3288703013) (lf 16980353229) (lf 100065222246416) (lf 3288703013))) (node (node (lf 22541666164743) (lf 1531963) (lf 13503516619794991923246) (lf 105565196386356)) (node (lf 1261021641035644936) (lf 581699) (lf 3326211) (lf 138553901154406)) (node (lf 1368103) (lf 14966989007) (lf 3162443) (lf 1368103)) (node (lf 11879702695) (lf 69825364418591) (lf 12214255640) (lf 11879702695))) (node (node (lf 9961593105863934074886) (lf 68723570810909) (lf 130857723298000) (lf 125356540198966)) (node (lf 51131384569877) (lf 56630687948871) (lf 3522841) (lf 51131384569877)) (node (lf 127005875364007) (lf 1794259) (lf 3440993) (lf 127005875364007)) (node (lf 12953460911) (lf 1062977070778040484) (lf 100066027552796) (lf 12953460911)))) (node (node (node (lf 1597575) (lf 101167217918116) (lf 7047258153) (lf 125354929586206)) (node (lf 15944596496403) (lf 106115691307167) (lf 17114816731) (lf 15301640259)) (node (lf 88521357631633) (lf 1794253) (lf 3326251) (lf 88521357631633)) (node (lf 101716705222821) (lf 14698569883) (lf 3187075) (lf 101716705222821))) (node (node (lf 2617319431) (lf 828762948696850582) (lf 13429788191944845393964) (lf 105564391079976)) (node (lf 17044108140551) (lf 35738356260913) (lf 140204511707358) (lf 15301640288)) (node (lf 99517413531813) (lf 15906480325) (lf 3506497) (lf 99517413531813)) (node (lf 11879686309) (lf 1135028616763637916) (lf 9664380944) (lf 11879686309))) (node (node (lf 22541666230281) (lf 12550824091) (lf 16040911023) (lf 12080382004)) (node (lf 153933305774088) (lf 1859779) (lf 3514795) (lf 17046683755)) (node (lf 56628540153895) (lf 16040714439) (lf 3293515) (lf 56628540153895)) (node (lf 12819226767) (lf 122610177917086) (lf 704536) (lf 12819226767))) (node (node (lf 113810124972175) (lf 35738356244511) (lf 129757943038128) (lf 138550679928886)) (node (lf 720662262378037388) (lf 126457663250626) (lf 3490079) (lf 720662262378037388)) (node (lf 1035923583082487942) (lf 1728709) (lf 3391845) (lf 1035923583082487942)) (node (lf 12953460909) (lf 61029808136231) (lf 10469687324) (lf 12953460909)))) (node (node (node (lf 2483200005) (lf 101167217803412) (lf 15638257833) (lf 139648580960286)) (node (lf 29138736029701) (lf 140200551866551) (lf 1711436585126035516) (lf 1925187)) (node (lf 88521290514576) (lf 1794243) (lf 3522869) (lf 88521290514576)) (node (lf 10994736881380318609442) (lf 68725987057755) (lf 3359103) (lf 10994736881380318609442))) (node (node (lf 10134560903) (lf 12416639157) (lf 16980484301) (lf 11275075624)) (node (lf 47830433718279) (lf 175926223011888) (lf 1148555359906676926) (lf 16912449632)) (node (lf 125905424130181) (lf 1695823) (lf 3342661) (lf 125905424130181)) (node (lf 1433647) (lf 53332690001999) (lf 15771762704) (lf 1433647))) (node (node (lf 92918464454791) (lf 35738222026781) (lf 140203773452495) (lf 15772057652)) (node (lf 120407194837147) (lf 11953940561512599404548) (lf 3293455) (lf 120407194837147)) (node (lf 88858040197222780681601030) (lf 1712209) (lf 3473751) (lf 88858040197222780681601030)) (node (lf 35737416622121) (lf 193520556802128) (lf 876568) (lf 35737416622121))) (node (node (lf 7674566190327676371080) (lf 69823350956087) (lf 1859795) (lf 12885606464)) (node (lf 990879889489035404) (lf 7047094343) (lf 3227943) (lf 990879889489035404)) (node (lf 26940786663461) (lf 1613973) (lf 3457383) (lf 26940786663461)) (node (lf 11879653521) (lf 1612349146650951718) (lf 10469859356) (lf 11879653521)))) (node (node (node (lf 10000343173) (lf 170428463505430) (lf 15638241449) (lf 704547)) (node (lf 99516339626117) (lf 140200551833759) (lf 139105000063196) (lf 17047249022)) (node (lf 1351717) (lf 5436448837) (lf 3506487) (lf 1351717)) (node (lf 1532079) (lf 68725987057693) (lf 3539327) (lf 1532079))) (node (node (lf 13355901063) (lf 12953526453) (lf 139104127590573) (lf 15771959336)) (node (lf 100615985488019) (lf 106115624206496) (lf 3227907) (lf 138553766936676)) (node (lf 1026919682631073957) (lf 7449731143) (lf 3424585) (lf 1026919682631073957)) (node (lf 7449485359) (lf 69825498701855) (lf 10603446296) (lf 7449485359))) (node (node (lf 95118293082253) (lf 68723839311925) (lf 16040960233) (lf 12214362166)) (node (lf 981871590655615122) (lf 1630279) (lf 3408153) (lf 981871590655615122)) (node (lf 127005338443943) (lf 6510223377) (lf 3277149) (lf 127005338443943)) (node (lf 35737416572945) (lf 125909316706469) (lf 86871887822876) (lf 35737416572945))) (node (node (lf 7674638256168252833928) (lf 34638307647519) (lf 1024101) (lf 12885778496)) (node (lf 105014166282395) (lf 1477237857751449668) (lf 3424553) (lf 105014166282395)) (node (lf 10920940888539839889416) (lf 188022797295638) (lf 3211631) (lf 10920940888539839889416)) (node (lf 12550840499) (lf 1071984270166999238) (lf 92369580261406) (lf 12550840499))))) (node (node (node (node (lf 1106053) (lf 1482805) (lf 7047274597) (lf 13087522846)) (node (lf 14161240211) (lf 106115691372719) (lf 17114833147) (lf 1597526)) (node (lf 8191210140627843104910) (lf 12175328519692063703106) (lf 3244331) (lf 8191210140627843104910)) (node (lf 101716705222823) (lf 14967087323) (lf 3482023) (lf 101716705222823))) (node (node (lf 13221798021) (lf 101717107859607) (lf 1958123) (lf 17046683683)) (node (lf 17044108140563) (lf 9371810785588751483038) (lf 210015244632126) (lf 1925206)) (node (lf 55528894308389) (lf 14027432133) (lf 3408193) (lf 55528894308389)) (node (lf 4094042157) (lf 14832738461) (lf 105562780467216) (lf 4094042157))) (node (node (lf 1677795335) (lf 12819325107) (lf 13503584176538449985582) (lf 12080144436)) (node (lf 153933305790484) (lf 1614019) (lf 3350935) (lf 139653412798566)) (node (lf 30239724216359) (lf 16040730831) (lf 3195211) (lf 30239724216359)) (node (lf 12819243183) (lf 140202699612319) (lf 12885426200) (lf 12819243183))) (node (node (lf 87420906365063) (lf 95509714816837451367415836) (lf 130857723297968) (lf 126456051843126)) (node (lf 10478164998020038606868) (lf 56630687883271) (lf 3375389) (lf 10478164998020038606868)) (node (lf 127005875298439) (lf 1728659) (lf 3490145) (lf 127005875298439)) (node (lf 11879702673) (lf 1044961022799544484) (lf 105563585773596) (lf 11879702673)))) (node (node (node (lf 1597587) (lf 101167217918100) (lf 15638257893) (lf 126454441230366)) (node (lf 29138736029715) (lf 140200686117039) (lf 17114816699) (lf 15302418532)) (node (lf 106113677910173) (lf 1925325) (lf 3309873) (lf 106113677910173)) (node (lf 8560081976655523119240) (lf 16846119067) (lf 3219847) (lf 8560081976655523119240))) (node (node (lf 2617368583) (lf 855785096552431766) (lf 16980484325) (lf 11274838056)) (node (lf 30238650343447) (lf 1441187619047702576) (lf 140204511707326) (lf 15435874400)) (node (lf 125905692598437) (lf 13758931085) (lf 3522881) (lf 125905692598437)) (node (lf 15906250925) (lf 1826911) (lf 9664462864) (lf 15906250925))) (node (node (lf 1677860873) (lf 16845856923) (lf 17114718415) (lf 125356405981236)) (node (lf 1269787) (lf 1613893) (lf 3547567) (lf 17047576702)) (node (lf 56627600613383) (lf 13893165199) (lf 3342667) (lf 56627600613383)) (node (lf 16040583343) (lf 53332690051153) (lf 786456) (lf 16040583343))) (node (node (lf 113810124955783) (lf 69823350956091) (lf 2056419) (lf 139650191573046)) (node (lf 990879889489084564) (lf 113263053914246) (lf 3522847) (lf 990879889489084564)) (node (lf 1035927981128999046) (lf 1728661) (lf 3539301) (lf 1035927981128999046)) (node (lf 11879686289) (lf 1612349146718330950) (lf 10469769244) (lf 11879686289)))) (node (node (node (lf 4630683653) (lf 1499191) (lf 15638257833) (lf 11274616867)) (node (lf 10182836931262867980292) (lf 140200551866527) (lf 139105000063196) (lf 16912449603)) (node (lf 105563922088092) (lf 1925339) (lf 3359031) (lf 105563922088092)) (node (lf 1433773) (lf 53332555816989) (lf 3383707) (lf 1433773))) (node (node (lf 13355786375) (lf 12953526455) (lf 16980484269) (lf 125355600674856)) (node (lf 47832447000599) (lf 106115691389105) (lf 3162371) (lf 17046683744)) (node (lf 125906229502117) (lf 5436465223) (lf 3227975) (lf 125906229502117)) (node (lf 3288719399) (lf 69825498701911) (lf 138548129792016) (lf 3288719399))) (node (node (lf 92918464454789) (lf 68723839311931) (lf 140203773452463) (lf 138550545711156)) (node (lf 102814874558611) (lf 15369609413) (lf 3326223) (lf 102814874558611)) (node (lf 88859811084653856798556166) (lf 6510223439) (lf 3490135) (lf 88859811084653856798556166)) (node (lf 35737416622097) (lf 15504023779) (lf 1925144) (lf 35737416622097))) (node (node (lf 7674638247921714299016) (lf 35738356146207) (lf 1859763) (lf 12885688384)) (node (lf 10551960965571011592206) (lf 5436399625) (lf 3309863) (lf 10551960965571011592206)) (node (lf 26940786647049) (lf 120960373522580) (lf 3506535) (lf 26940786647049)) (node (lf 12953460881) (lf 128108608413863) (lf 15771861020) (lf 12953460881)))) (node (node (node (lf 11074084997) (lf 170427993604118) (lf 1908905) (lf 786467)) (node (lf 10537312389) (lf 140200551768223) (lf 16980476124) (lf 786518)) (node (lf 29140078370853) (lf 6241787981) (lf 3522871) (lf 29140078370853)) (node (lf 1925295) (lf 12839492372788972978204) (lf 9663873040) (lf 1925295))) (node (node (lf 13356032135) (lf 12416622761) (lf 1957999) (lf 138549740404776)) (node (lf 100615985488007) (lf 106115221553312) (lf 3252619) (lf 139653278580836)) (node (lf 1026915284316102788) (lf 7449862223) (lf 3457353) (lf 1026915284316102788)) (node (lf 4228243495) (lf 69825364451415) (lf 286744) (lf 4228243495))) (node (node (lf 112710479126669) (lf 35738221912093) (lf 16040960177) (lf 13087719478)) (node (lf 981886983818403986) (lf 5839118407) (lf 3424537) (lf 981886983818403986)) (node (lf 100616656707719) (lf 14027448465) (lf 3318163) (lf 100616656707719)) (node (lf 11215841098488869093392) (lf 128108474179749) (lf 10469269532) (lf 11215841098488869093392))) (node (node (lf 1543675923) (lf 69823216672799) (lf 1024053) (lf 15772155968)) (node (lf 122606218076311) (lf 1477224662940811272) (lf 3457321) (lf 122606218076311)) (node (lf 10920940892388331929608) (lf 188022327394326) (lf 3244399) (lf 10920940892388331929608)) (node (lf 12148170899) (lf 1071984270166999206) (lf 98966650126366) (lf 12148170899))))) (node (node (node (node (lf 1204357) (lf 33538661720085) (lf 57731273498665) (lf 10603905054)) (node (lf 7748434236364146507923) (lf 106115691372703) (lf 16980599003) (lf 786499)) (node (lf 8191210140627843072142) (lf 1695949) (lf 3260715) (lf 8191210140627843072142)) (node (lf 128104984289447) (lf 14832853147) (lf 3252619) (lf 128104984289447))) (node (node (lf 1105927) (lf 855785096552530086) (lf 1925347) (lf 98967321215016)) (node (lf 30238247673875) (lf 9371810785588483047582) (lf 210015244501054) (lf 16912449622)) (node (lf 55528088969221) (lf 15906513101) (lf 3440961) (lf 55528088969221)) (node (lf 7315267629) (lf 16980353181) (lf 9664225296) (lf 7315267629))) (node (node (lf 22541666164741) (lf 12819325083) (lf 17114718439) (lf 13087703092)) (node (lf 1261021641035644936) (lf 1630403) (lf 3449251) (lf 16912449643)) (node (lf 56628003282983) (lf 14027448463) (lf 3244363) (lf 56628003282983)) (node (lf 12819226791) (lf 140202699514015) (lf 548888) (lf 12819226791))) (node (node (lf 96216999387271) (lf 1564735) (lf 130857723101360) (lf 12214689846)) (node (lf 10478164998020038557708) (lf 98531217821735768159698950) (lf 3391773) (lf 10478164998020038557708)) (node (lf 819750800968704134) (lf 14698569875) (lf 3514795) (lf 819750800968704134)) (node (lf 11879686313) (lf 1062977070777794724) (lf 10469531676) (lf 11879686313)))) (node (node (node (lf 106662426886276) (lf 828761849185206420) (lf 15638257893) (lf 15771877406)) (node (lf 15944596496389) (lf 140200686117023) (lf 16846119099) (lf 15435874371)) (node (lf 106113677910161) (lf 1695939) (lf 3375413) (lf 106113677910161)) (node (lf 8560118009301034123400) (lf 9224371956933029675162) (lf 3391869) (lf 8560118009301034123400))) (node (node (lf 2617434119) (lf 855784546461073558) (lf 15906676941) (lf 13087604776)) (node (lf 47830836387863) (lf 175926223028284) (lf 140204511576254) (lf 876640)) (node (lf 99517145063557) (lf 15906611405) (lf 3547567) (lf 99517145063557)) (node (lf 11611185293) (lf 53332690034775) (lf 125353990062096) (lf 11611185293))) (node (node (lf 2751602697) (lf 1126004372998078618) (lf 17114718383) (lf 126455917625396)) (node (lf 87421711769747) (lf 6778626117) (lf 3383707) (lf 139654889193596)) (node (lf 56628540203047) (lf 16040845519) (lf 3359063) (lf 56628540203047)) (node (lf 8781505959783715618958) (lf 193520556818524) (lf 15301640216) (lf 8781505959783715618958))) (node (node (lf 44533509398537) (lf 35738356211759) (lf 2056403) (lf 12885450816)) (node (lf 990879889489084556) (lf 1035941177349128326) (lf 3178789) (lf 990879889489084556)) (node (lf 1035927981531652230) (lf 1810629) (lf 3359079) (lf 1035927981531652230)) (node (lf 106114751733905) (lf 1612349146718330918) (lf 125354795368476) (lf 106114751733905)))) (node (node (node (lf 4630814725) (lf 34638307581975) (lf 1908965) (lf 12080021539)) (node (lf 10537312403) (lf 105015642808479) (lf 16980590828) (lf 16913031292)) (node (lf 303139) (lf 1053962173398220994) (lf 3424567) (lf 303139)) (node (lf 1532077) (lf 68725987057741) (lf 3441023) (lf 1532077))) (node (node (lf 13355835527) (lf 12416639145) (lf 15906480301) (lf 126455112319016)) (node (lf 47832446984211) (lf 106115624272048) (lf 3187075) (lf 126459138850916)) (node (lf 125906229436549) (lf 7449747535) (lf 3375433) (lf 125906229436549)) (node (lf 4228259887) (lf 53332690001951) (lf 139647641436176) (lf 4228259887))) (node (node (lf 92368171745412) (lf 35738221977645) (lf 131407143362735) (lf 139650057355316)) (node (lf 120407060603027) (lf 15369543813) (lf 3277077) (lf 120407060603027)) (node (lf 88859811120685952352403462) (lf 6510223437) (lf 3539287) (lf 88859811120685952352403462)) (node (lf 35737416605737) (lf 1876069) (lf 16912449560) (lf 35737416605737))) (node (node (lf 7674638256168252850316) (lf 69823350956079) (lf 1728691) (lf 125357211287616)) (node (lf 10551960982613777399830) (lf 7047012361) (lf 3326247) (lf 10551960982613777399830)) (node (lf 10920688686960707141640) (lf 52232641372183) (lf 3539303) (lf 10920688686960707141640)) (node (lf 7084346957107568115856) (lf 127008828350631) (lf 138548935098396) (lf 7084346957107568115856)))) (node (node (node (lf 11074117765) (lf 1396149973036613654) (lf 893035) (lf 15301640227)) (node (lf 12147990677) (lf 7084410014100092207262) (lf 2089087) (lf 15301640278)) (node (lf 24741763391493) (lf 5436448781) (lf 3277117) (lf 24741763391493)) (node (lf 128655344124076) (lf 16980353243) (lf 92368640737296) (lf 128655344124076))) (node (node (lf 7305658333200028598407) (lf 12953526441) (lf 69826438291535) (lf 139649252048936)) (node (lf 86871553228934) (lf 1597507) (lf 3260675) (lf 15435915366)) (node (lf 1026919682362613892) (lf 7449731087) (lf 3490121) (lf 1026919682362613892)) (node (lf 7449468967) (lf 52232909938719) (lf 11274616856) (lf 7449468967))) (node (node (lf 112711552966797) (lf 68723839311917) (lf 16040927409) (lf 12214517814)) (node (lf 981886983952621714) (lf 6912925767) (lf 3473689) (lf 981886983952621714)) (node (lf 127005875314855) (lf 14027432081) (lf 3375457) (lf 127005875314855)) (node (lf 11879702697) (lf 130307497435301) (lf 92369446043676) (lf 11879702697))) (node (node (lf 1812111379) (lf 106115691405495) (lf 827445) (lf 138551351017536)) (node (lf 122606218076303) (lf 1477237857080344584) (lf 3506473) (lf 122606218076303)) (node (lf 10920940892388331913224) (lf 1540282755446259734) (lf 3285391) (lf 10920940892388331913224)) (node (lf 12550856883) (lf 1044962122311188646) (lf 100066161770526) (lf 12550856883))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf2a368c2df06f1 0x16242b146d386c6 0xf3c36bc4dd0dab 0x1b6e0fc82288db3) (w 0x26e04d812f0425 0x3aa36ec27d094d 0xa340cf40eb835e 0x16442b542838506)) (q (w 0x133c2a7837e8ad7 0xedc36fc0c909b2 0x1b8e1db837e8dc3 0x14dc372c5950a9d) (w 0x13242b983f08dcf 0x52c1bf84c98aa6 0x1452374c2df0812 0x1bb626c86eb8b2a))) (q (q (w 0x163a377c0c50436 0xca4078458f8b22 0x11c00146f1865a 0x11d41fe46f38086) (w 0x1bde37284d88deb 0x1bee06486f986f6 0x15442638597094d 0x1bf605c821a898f)) (q (w 0x164a37fc4850929 0x131c1bd47018b2a 0x1b8e05786e28e07 0xa06140828b033d) (w 0x1584273c59109cd 0x1c1624284988ac3 0x1512383c42d0dfd 0x134618284d10b1a)))) (q (q (q (w 0x164c384c5950abd 0x15cc2c285528e17 0x1c3e14d82288e1b 0x153a388c42d07c1) (w 0x1c4e1bc87098e12 0x159238ac15f07fd 0x1c5e29585658ace 0x1c66340870f0cb1)) (q (w 0x1c6e2df823f0b89 0x1c3a38ec485092d 0x9cc253471f83f2 0x1c8e2ca85228e43) (w 0x864392c6eb0a45 0x10b424e47278562 0x1cae09881908e53 0xc14284855d0a95))) (q (q (w 0x7f4106472d8326 0x264007472f8132 0x64c262850a8e63 0x1cce38b82b08a17) (w 0x6ac0cf473587a2 0x1ce62c885108e6f 0xea61d484330939 0x83239dc3a70e09)) (q (w 0x564116473d813e 0xa4e149819e8e7f 0x120a2c9c7230b25 0x6b40cf4741847a) (w 0x1d162ca856e8e87 0xdea284c5090325 0x157c3a3c4cf0a9e 0x1816302800e8e93))))) (q (q (q (q (w 0x872392c725055d 0x1cc23a5c4cf0a2a 0x74415947318142 0x1d3e23d85ce8e9b) (w 0x1d462e082330b85 0x1c9a3a9c47d0bad 0x9cc10c472784e6 0x1d5e39282188eab)) (q (w 0x1624293475984e6 0xe241e4475b89f6 0xe0426685568713 0x123c23c475d8a3a) (w 0x1d8623e85c08ebf 0xde23b1c47f0b9d 0x86428d84cb0aaa 0x1542265c273076a))) (q (q (w 0x96415945518b12 0x1d96083810b0b72 0x1d942dd82790561 0x1d9e2a783788ecb) (w 0x1d942918769899e 0x118c0e881ad03ee 0x1d961da82a908d2 0x158c29dc5890a75)) (q (w 0xf443b6c3010ed7 0x58c11187648edf 0x1d442e18225046e 0x1d823b2c1430996) (w 0x71c2eb8167047a 0x12ac25884850446 0x12aa3b0c7650bb2 0x162428b4765890a)))) (q (q (q (w 0x145e25382190b2e 0x59c3b8c1c308d1 0x1c6c2e28171046a 0xed43b3471b8ec2) (w 0x1d9e2c484fa8ec3 0x120a3b9c1f9041d 0xd341a083490e36 0xb6c16385cb05da)) (q (w 0x1c6e1fc83f5007a 0x6423bac3b506f1 0x1c2c253405580aa 0x130e26284c28323) (w 0x11e2262c1f90419 0x159c2aa477783fe 0x67a3bcc51b0aab 0x1c5c157477b83fe))) (q (q (w 0x1c4c1e7477d879e 0x11a40d684628e27 0x1e0638483ce8eff 0x8f43c1c47d0c91) (w 0x12c40e3822302ce 0xb1c24182ed0692 0x16c03a4785807a 0x13413085a10bc2)) (q (w 0x136429180c9055e 0x2d410f8515099e 0x190a3c3c47d0c82 0x6140c4878708fa) (w 0xa3c0cf8167047a 0x123413381c70446 0xd041a484ab0962 0xb1c1768311069a)))))) (q (q (q (q (q (w 0x120c3c2803d0286 0x1e1e08580788f0b 0x1e161fa83f90f09 0x12b41a4848b0795) (w 0xd2436947898962 0x92412284ab08f2 0x88c0b3823f053e 0x1e142418789038e)) (q (w 0xfdc1fc83f5007a 0x12340cf42458e36 0x59c1198782853f 0xd043b88469030a) (w 0xfe401e82c705da 0x1de410e448d87ea 0x1dc605a837f0da7 0x1e0e176834108d1))) (q (q (w 0xb1c11a81670386 0xb1c3c14785807a 0xf40b381c30f07 0x1b8605786e08f13) (w 0x3941bc86e509c9 0x1794048839b04c6 0x180408480cd01a2 0xd243bf819f0dc2)) (q (w 0x144176834d0682 0xb1c33e862b0c86 0x42c2f344e585b6 0x1dfc0cf478b8b4e) (w 0x1d34234478d81a2 0xe6c3c685e104b6 0x1da4291855f079e 0xc441a083490212)))) (q (q (q (w 0x1d3616d82c705da 0x189c2fe80510dc1 0xd343a6476988fa 0x8cc27282ed0ed2) (w 0x1e240b18223044a 0xf416d82c7076a 0xfd41fc848d0f0a 0x8cc23e865689cb)) (q (w 0x1d3623481c302ce 0x1d3229fc5670a7d 0xb1c27282ed0682 0x13961fa83f9007a) (w 0x1d36265847d0c81 0xed43a687710cb1 0x16dc3c385f88e9b 0x324062804d0122))) (q (q (w 0x145430984cf09b2 0x8741db834d0682 0x195c05a877105da 0x6140c4874d0cda) (w 0x13940af823d047e 0x50c16d82c7091a 0x13342714189807a 0x1c6a271c0cb091b)) (q (w 0xfd424182450312 0x12f425d80028313 0x71c0e182b6848b 0x1d361b0846289cb) (w 0xbfa36cc6d90195 0x34408147698816 0x1e1602580c88207 0x160a3b4c0510ed1))))) (q (q (q (q (w 0x7e410547878a16 0x13ee36a84fa8f13 0x1472280c4cd0a01 0x7f4007451d899a) (w 0x133626685128dab 0xf4a289c2330ee5 0x14140c947738ed6 0x1e3602882fe8a0b)) (q (w 0x1b522a3c5470609 0x1b56109820d025e 0x67c0b384890eed 0x11a43bf81c3030a) (w 0xe3e069838e830b 0x136a3bbc48b078a 0x1ea288c5110b22 0x8c10645918216))) (q (q (w 0x14f62c2853c8f1f 0x8cc3c4479189be 0x144026859e8f27 0x1e5e36b83d28f2b) (w 0x12ec37947998196 0x8cc36d479b897a 0x1e7e21d83e28f3b 0x3223d0c0ad043d)) (q (w 0x12d400147a38dda 0x161427e44b5896e 0xdf227ec4df096f 0x1e9605a86d38da6) (w 0x32214fc429053d 0x1bcc00187a78162 0x137225dc4bd0976 0x137629384bd8b12)))) (q (q (q (w 0x1dd2379c271043d 0x12b23d4c3b50f02 0x99c10f47ab890a 0x1ebe05785fe8f5b) (w 0x1e0a3d8c2c705d9 0x70c1fa83f9007a 0xda61b484988387 0x704221826d0f0d)) (q (w 0x32a3c1c4a3094e 0x11bc1b447878092 0xbb41888341030a 0x153a0c2c03d058e) (w 0x6121b4c2b30e46 0xfe41fa848307ee 0xfde07183ce830b 0x157c391c4cf0ec1))) (q (q (w 0x42c079476187a2 0x155a3dac05b0f67 0x1ede3ba809109c6 0x19da3dcc47f0cc5) (w 0x8f436a47bb88fe 0x1b56163803d0e62 0xdf23dec55f079d 0x144064454f8a9e)) (q (w 0x133c3e0c4d90f7f 0x8cc26244cf8a9e 0x1b540e181670a9f 0x70e01e82c70e62) (w 0x5ea36ac0930195 0x19aa398c1250816 0x33c07647c388fa 0x1f1e23e867e8f8b))))))) (q (q (q (q (q (q (w 0x1f261bf870907a1 0x1aea3c8c7910191 0xeec25347cb88fe 0x18c41da863e8f9b) (w 0x25c06780868f9f 0x50c3d2866a810f 0x1edc2fb47d18d4e 0x7dc30881070216)) (q (w 0x1b3c234877f0dc2 0x89431e84b100a2 0x8dc0b182350446 0x120c32a86a70fa2) (w 0xd241a0834d0312 0x1c6c1fc83f505b6 0x15a20c2c1c3030a 0x6143d8418989c6))) (q (q (w 0x11ec3264185807a 0x89638b83d28387 0x1454271c59509f1 0x1c6e06980ec8a2b) (w 0x1dfe126824b08f1 0xdf23dbc1db0565 0x1ec2110c2210ef2 0x71c25887798692)) (q (w 0x192a3e8c03d02ce 0x12143e9c6b308fa 0x1f543bc84aa8fab 0x6143e88741007a) (w 0xbb23bcc3f507f2 0x1de411184b10692 0x120c1fc803d058e 0xbb60c286b507ea)))) (q (q (q (w 0x1b3a1fac2330905 0x98415943f988fa 0xf0c13c84a68ef3 0x11a419384648fa3) (w 0x2b43d187a08fab 0x13f627e80ca8f43 0xdfa3ebc05102f9 0x82a3ecc2df0786)) (q (w 0x6b424b84710356 0x1f6e37b80c2835b 0x1f7626c80890185 0x165a3efc06900f1) (w 0x104424147e18b12 0x6540cb82a48fc7 0x103c1ea83fe854b 0x1c00280be8fcb))) (q (q (w 0x7e43c78792817f 0x2bc38c86008f1f 0x4f410547198146 0x8aa3f3c19703f6) (w 0x1cb23f4c03b007a 0x1b723f5c43f0882 0x1f842b846dd8786 0x1fb62a983788fc3)) (q (w 0xae415e81eb0501 0x15ce2c285728fdf 0x8aa271c4e30add 0xa022b7c1430146) (w 0x161615c82bd03d2 0x8323f8c069039d 0x7ac0cf47f388e2 0xae415e827f050a))))) (q (q (q (q (w 0x50c16d83fe8feb 0x1fe613f819e8fef 0x89a3fdc0d1049d 0x7410947fd8512) (w 0x10b424b401b8036 0x7ec0e287368fff 0x1cde15e820d0426 0x82a400c46d0959)) (q (w 0x130c001480388ea 0x201603481068987 0x83a149c2990525 0x7241134807826e) (w 0x121414c84ad1013 0x1b6c0e3822a8533 0x164c254480b83f2 0x14b6297852c901b))) (q (q (w 0x1b6a407c2df07e1 0xa7c25646db8512 0x204e01c82269023 0xfea2b8c5890ae1) (w 0x14bc276458987aa 0x12bc227829e89db 0x9842f8452f8962 0x99c25748158d86)) (q (w 0x67c14a84ae902f 0x108c24b4819853e 0xae4106873708e2 0x7c0d7813c8e6f) (w 0x116621284589037 0xbba175c2c705d5 0xb1416c42ef858e 0xb1e16382f085b3)))) (q (q (q (w 0x10aa178c2310db5 0x4640a9441f883e 0x55e08c815682a7 0xb4a0aac11902a9) (w 0xb0c17342d38582 0x10ae210844485cf 0x4a2221c4210885 0x8cc3c74129822e)) (q (w 0x1b6e202880e888b 0x1bca3c7c0af0fb1 0x2d438c46f38172 0x161608785848e33) (w 0xa3ecc4210fd5 0x12e400144c18982 0xe25f80028973 0x64a25fc5030325))) (q (q (w 0x150c18241938a0e 0x141e2a283048a07 0xc122a1c5490609 0x153418245458a96) (w 0x13a62ca84e8860b 0x13aa270c56709c1 0x162c28144eb8ace 0x12e62c684b88a07)) (q (w 0x141a25fc58d097d 0x161c27945078b1a 0x14d62c3853489e7 0x64a001c57f0005) (w 0x15fc2a141938afe 0x134e2ae84d28a87 0x1512260c55d0981 0x148426a45458aba)))))) (q (q (q (q (q (w 0x13de29084f689ab 0x3a187c30f001d 0xb1400742c98592 0xafe15f800e858b) (w 0x3a165c2cb001d 0xc4c00743098612 0x1486317800e8627 0x3a2a4c68d001d)) (q (w 0x1a5c007454b8ce2 0x157634d800e8a9b 0x3a2b3c685001d 0x1a44007457f8cba) (w 0x162e2e4800e8b0f 0x3a2c6c689001d 0x16a400745958c8e 0x3e2f4800e8b53))) (q (q (w 0xc5a006c00d062d 0x2c18b40098012 0xc5e13886fc8017 0x166c2e4c51d0435) (w 0x2e413e86dd0bd3 0x191e13e86fc8c5f 0x83e09881fd041d 0x178232ec2df0c9d)) (q (w 0x1272338c25b04c2 0x7a43fc4685874e 0x78615e82b903c2 0x82a0f4c3a70931) (w 0x1f9c0fd86898046 0x6b40e2819f0d1b 0x6b639b82bd0572 0x12ba348c7730605)))) (q (q (q (w 0x6c409e4697890a 0x11c4105820d0046 0x832105c49d0932 0x912346c1fb0d1a) (w 0x52c1f7469b814e 0x1cde1d884a68dbb 0x1fea3b9c08f0195 0x85c0be47e783f6)) (q (w 0x45c0bc47eb8192 0x12343f541798232 0x43c2d747eb8a02 0x10c26147f98c16) (w 0x1c2c1e747fb808e 0x207e053821a903b 0x5f409381490986 0x1fee40f87fb02fe))) (q (q (w 0x17fa410c3b1079d 0x184a411c66d051e 0x208e41182870512 0x1262412c2310f11) (w 0x64c28f48278912 0xc26b419384ca 0x4c04a80b10007 0x32c064817f103e)) (q (w 0x1404246851d0fd6 0x135e1ca882084cb 0x31228fc02505b1 0x1412410c0a70116) (w 0x9a413787eb0f36 0x14b4159825d0562 0x1234410850102f2 0x147e195851e8f37))))) (q (q (q (q (w 0xafa3f5c14b07e1 0x1fea410c0990142 0x12623fdc51d0a02 0x22c2604829865e) (w 0x2c006854a9057 0x2c2ae454b8012 0x1a6a416c6cd0012 0x2b410d469b8162)) (q (w 0x20c627680f6905f 0xb62419c701094d 0x3cc1ba832d0042 0x6ec2524835813e) (w 0x110c25141bb836e 0x7e4118820c906f 0x1fc614b87f09073 0x1da241dc29b0d2d))) (q (q (w 0xada41ec2c30582 0x2106118883f8512 0xfb2001c0030129 0x32a04ac339067a) (w 0x130a19cc00300a2 0x49c06580c900fa 0x1440bd417582ea 0x210e1aa8546867b)) (q (w 0x9142ad808b0739 0x1262422c5470a86 0x128a423c21108e2 0x9b425348498842) (w 0x6dc0dc80f89097 0x213614d86108373 0x128a427c0510601 0x21461dc83d1066e)))) (q (q (q (w 0xc02429c26d055d 0x1f4001485586aa 0x216601282c490af 0x9ae12a826b055d) (w 0x5ea3d3c0430f4d 0x2c2a4485b8026 0x5fa42ec009001a 0x215a42fc127008e)) (q (w 0x5f406480cb005e 0x43406f417982f2 0x1234280817890c3 0x152e33e854a90c7) (w 0x1c72432c44d0ec9 0xd7403b4867886a 0x7ac15d486980d6 0x21ae147810d0a5e))) (q (q (w 0x214a436c6d70191 0x75c284485384aa 0x58c1fe486f83a6 0x7ac29748718896) (w 0x159a420c2891082 0x1a9400680090016 0xf443b5830290e7 0x20ce41985228ed7)) (q (w 0x21d6158875b02f9 0x1234280879b02f1 0xf4c348856905a2 0x9bc43a417980a2) (w 0x14b4157479b828a 0x1db63b683d290ef 0x9b413b825d0a11 0xaba43cc2b10566)))))))) (q (q (q (q (q (q (q (w 0xbc422487b9066 0x324065885f02fa 0x21e429384bd0ece 0x140c2a28559073a) (w 0x1cb2017c0510816 0x207c25d45039096 0xb3c28e848d0a8e 0xf4c348856905a2)) (q (w 0x1c8225dc0510816 0x212e2af85598e02 0x12a242fc4dd0195 0x203415848798e02) (w 0x21f6375821a901b 0x204243fc2830a5d 0x20460f581e30506 0x20e2440c2d105fd))) (q (q (w 0x1e9c1734883813e 0x12343a286dd0a6a 0x15a42af84a10a8e 0x1a441e984bb059e) (w 0xee4028840b0eda 0x138c0bd44a18762 0x1b760a5817a8977 0xaea3d1c7a3043d)) (q (w 0x128a442c1f5021e 0x7240cf4887887a 0x11b424483ff07f6 0x222624e8499086a) (w 0x129a445c489092d 0x73440c481d903a 0x223643386970eca 0x4f2447c6ed103d)))) (q (q (q (w 0x1e261198789088a 0x67c448c435092d 0x1e7415287889127 0x225600482d8854b) (w 0xff244bc2730435 0x104422384ab08da 0x12ac23683fa9133 0x104444c8447030a)) (q (w 0x86428e85769133 0x12ac21e83ef1137 0xee41d88544913b 0x1e9c0ba817a913f) (w 0x5d624685010ff6 0x151a3cdc1d30f35 0x145c3fdc3b90762 0x1e8c16882cf0d36))) (q (q (w 0x147410c48a184e6 0x102c1ab83030a82 0x1d62451c8a104e6 0x15b41ec841f0352) (w 0x15e434d8175024e 0x228c44f87fb060a 0x1e8c20583b90762 0x9cc28b88a104e6)) (q (w 0x91444780c882eb 0xfdc19c41a98d36 0x1594157881f0196 0x1664296851d091a) (w 0xd543b743398b36 0x1cdc25485470676 0xb3c0d487fb0672 0x6a6139840b05a2))))) (q (q (q (q (w 0x1da429b87010949 0x160429a844305ce 0xee4139889f0ff6 0x15ac0b983d885cf) (w 0xc8c2a0853904ca 0xd5c25083030732 0x52c205879b05ce 0x5ce0ba81490352)) (q (w 0x159439684d70325 0x12a40cf85990486 0x11a421a843d0896 0xac40d281d108d6) (w 0x344164193855e 0x21e42af41a58d9a 0x99613887a08487 0xf3a173c717079d))) (q (q (w 0xd641e943238722 0xd661cd83ce8673 0xf660f581e3033d 0xada1fbc8670505) (w 0x44415e441f87b2 0x14d636b83d08943 0x11ec30845398196 0x15b643e85228ad7)) (q (w 0x15222bcc47b0d6d 0x9cc43e458188f6 0xfec0e481668d37 0x148c15841c987fe) (w 0xac234dc2730d36 0x1a2410646d79066 0x1c5e414871c8d13 0x128a3acc48d0aed)))) (q (q (q (w 0x1b3a385c3cf0e16 0x1fee35e87a188f6 0xd5c1c184d100c5 0xc041e5835b06aa) (w 0x100407c82db0692 0x1a8444c8447075a 0x5140a484e90a7a 0x136426f81430296)) (q (w 0x2b413880c90f46 0x14435186830c0e 0x67c14a84ac828b 0xe0e0f681e5053e) (w 0xb442b4839b10c5 0x1443b583d102f2 0xa740fb41798816 0x5e435388670f56))) (q (q (w 0x7441c185ab06b6 0xf1c1e288730faa 0x81444c8447075a 0x1a8c34186a502e2) (w 0x102c1fa865f028a 0x205c44e41798ce6 0x1a7c23d86a683ef 0x7de24281f685a3)) (q (w 0x134621983a30dfd 0x7dc1e383c510e6 0x5e4350814b05a2 0x19cc1fa865f028a) (w 0x12b20a2c69f0816 0x12b20bcc44f053a 0x224c14a871d08b6 0x52c132860702f2)))))) (q (q (q (q (q (w 0x121443387890cbe 0x5c420886a105a2 0x19cc0a280510d4a 0x7de23d869e828b) (w 0x140c1e781d7005d 0x14ac38085650e6e 0xd541ab81930a46 0x1a840d4876b06a6)) (q (w 0x5cc0ba814b0292 0x1a8c341861b0d4a 0x102c028879b0d4e 0xfd432f82730d3e) (w 0x514354820503ee 0xdc4105402f8ce6 0x7dc35381498a9e 0x5ce0b8865f0466))) (q (q (w 0x5cc0a5847b02e9 0x186c01784110d42 0x1a7c02886a30d06 0xbe33981450d52) (w 0x1e2424b81b10f25 0x15c42934145890a 0x5d61c1846882e7 0x64e40d84770421)) (q (w 0x20e20d4c68d083d 0x14540bd42d186e2 0x52c109811b0432 0x1044350805106e2) (w 0xb4432f84830806 0x1a9c10581a904ce 0x8ec352817103ee 0x9c410d402f805e)))) (q (q (q (w 0xcac16c41a9815a 0x25604a83d083ef 0xb46056827101f1 0xe0e137814f0431) (w 0x25419b833507d9 0xcde2bd842a812b 0x107e03c801900ed 0xff20ecc1d90565)) (q (w 0x127c1fd82ed85da 0x15c61ad83d089d3 0x1823b5c3df06e9 0x6603b80790032) (w 0x186151819b054d 0x204203bc42d0929 0x1d241e742a3888e 0xadc22e871c854f))) (q (q (w 0x4d41f1445d8f56 0x6141fe44958862 0xedc1e8474987f6 0x20a620b84828f37) (w 0x20b620783d507c1 0x1482404c1cd1011 0x1482419c0bb017a 0x1f92431c0a10132)) (q (w 0x204c3ce416582ca 0xfdc22e481383f2 0x223e01c816a90f3 0x1d2244ec3911039) (w 0x120a450c40f07aa 0x2cc26148a3881e 0x2296182837b0152 0x229e1bf870d07d9))))) (q (q (q (q (w 0x72c09e801b00e9 0x1d6372837c8037 0xa9a454c7e10949 0xdf2455c393075e) (w 0xf5423c48ad816a 0x63c0f785a6915f 0x21620f7c041009a 0x2166109820d03fa)) (q (w 0x83e003820f05b1 0xc5c2f380d30c05 0x24406248b18122 0xe1c1c684989167) (w 0x216642c8374916b 0x8f406480510c59 0xb5c23d868a916f 0x144316820f057e))) (q (q (w 0x123445b88210192 0x2d416188ad0aae 0x11f4322882106ea 0xe2c18588b50d2a) (w 0x131a107c683070e 0x18b21c3c3b504e6 0x104420e868f0fd6 0x22d62b982c30806)) (q (w 0x83e32d820f0b8d 0xa9a45cc44f0961 0x7f406e48bb876e 0x111c25548bd83f6) (w 0x1dd41da84c6917f 0x155a461c2c31183 0x20c616183811062 0x23160068009057d)))) (q (q (q (w 0x1faa463c1b10271 0x7f415f47eb8586 0x4de109820d026e 0x7f622683c70961) (w 0x1c72464c3a70935 0xe8c24c48cb8876 0x20404e82be919b 0x1c5c1e38008919f)) (q (w 0x36c0cb819b1032 0x1cec242869301ba 0x230c34140db857e 0x1a1c06d869904e6) (w 0x1c5e242817881b7 0x19bc10780db0cb5 0x230e11d868881b7 0x233c079802106e9))) (q (q (w 0x11bc24480df021a 0x83c1d382bf0932 0x1bdc06248d181b6 0x1a0c05a88ad11a7) (w 0x171c16188d58122 0x37412588c30c8a 0xafc06d88d10bce 0x1b8a06dc20f0cb6)) (q (w 0x1914341809111a6 0x2b4161820d0497 0x230c11d824a9187 0xb0c34385c7015a) (w 0x36406a86030bce 0x1d0a06ac0830102 0x1a4c15c82bd038a 0x3a446a85e681b3))))))) (q (q (q (q (q (q (w 0xb0c10680d90c8a 0x234c1be40d98b8e 0x3a605a80910586 0x1a0c07483a70bcd) (w 0x171c06c823b0c8a 0x20424c849701aa 0x1ea434c40838106 0xe4419786870e3a)) (q (w 0xcac1ba40d58586 0x12ba06ac0d50936 0x9c434c8603078e 0x171a06cc26704e6) (w 0x3a62ab85c9016a 0xb0c07488ad0b8d 0x21406a800d01b2 0x19bc34186930102))) (q (q (w 0x230434140818106 0x1a6416182730d0e 0x21646983808107 0x171c32280b50122) (w 0x154a06ac2c30476 0x3542418775116a 0x83206cc2c3076a 0x36434340e98476)) (q (w 0x179c34184850d32 0x20e24280830cde 0xe042ab851d0df9 0x1a0c05c83c301b3) (w 0x20c067860304fa 0xb0c04084850d32 0x206107865b01b6 0x7bc0e882b30cdd)))) (q (q (q (w 0x22dc028862d031e 0x50c0648041116a 0x2d4246852d0aa6 0x1a0c16188ad0aae) (w 0x1b4c34a847d0c8a 0x20e34182c3016a 0x98433788bd01d1 0x11f432288210106)) (q (w 0x1912041c5e70d2a 0x20c2e340db88fa 0x191411d81368107 0x4de23d868b08fa) (w 0x18b406d88b70135 0x155c24680c900a2 0x171c34180b5115a 0x20c34a82c3057e))) (q (q (w 0x26e32d820f0102 0x20c413881370cdd 0x1a0c2e380b5076e 0x26c06786030d0e) (w 0x33432d8083119e 0x2060408695041e 0xaba041c4090fd5 0x91c257409b8ada)) (q (w 0x2e406c40cf849a 0x8f406d40d984e2 0x4de05a838081b7 0x22b2107c27d105d) (w 0x146a125c5750aaa 0x9c407b82b989d6 0xf8a15ec0ad0352 0x1443b742bf885a))))) (q (q (q (q (w 0xb0c45a87ec8703 0xe9c394868a8adb 0x19bc06a85e708fe 0x11f410d869504e6) (w 0x147424688b70c8a 0x2d42b685570906 0x1a1c2e383b50eea 0x13a206ac6830586)) (q (w 0x22d422384ad08da 0x154c28e821b04ce 0x171c05a88ad0aae 0x1a0c16180d50d32) (w 0x134064456d8cb6 0x1d0e16188ac8b93 0x15d42aa87eb8b8e 0x7cc23445758106))) (q (q (w 0xd6c21e85a70fdb 0xb0c17d83ed06a6 0x2d406442fb8582 0x155c24682f90b8e) (w 0x14f42b988b505f6 0x63a410c7eb0aa6 0xfcc34a814301b6 0x11a4235843d085a)) (q (w 0x1342e340db8586 0x1e921f9c1f30b4e 0xb0c11f81ef0286 0x191445b872a83df) (w 0x7bc33780c51162 0x169c1af835d0016 0x36c2e380b5009a 0x208417e804107e6)))) (q (q (q (w 0x22d417d84050d16 0x1474246853d0ae6 0x18b43f585570aa6 0xb0434982c30aea) (w 0x1a3c32d86830102 0x1c82040c6870ada 0x12143ff40db876a 0xbee00588c483df)) (q (w 0xbea1f9c42d1115 0x1d7432342fb8d26 0x2d444b456d8172 0x8fc2e3866f0aeb) (w 0x1a4e13984a48c8f 0x120a265c14b0995 0x196c3a18553116a 0x17403d472b8b8e))) (q (q (w 0xf1417d807b86be 0x634075852f078e 0x179c2d3878b03e6 0x2443018041009a) (w 0x3140d480c90112 0x8fc323866f0d32 0x86c0a182670e56 0xb0c3a086450f4a)) (q (w 0x123428e80b50102 0x1d0c2a988b50aae 0x1a62040c65b0b8e 0x1a2c450844701aa) (w 0x18b4041883d0d1e 0x154c29e85730102 0x1a1c2e3865b0e86 0x20e11d84828103)))))) (q (q (q (q (q (w 0x1a0a06ac4471141 0xd1423240818102 0xedc1e740eb88d6 0xf9446383e085f7) (w 0x179e14d822e8b4f 0x1f9a323c37307c9 0x67c14fc29f052a 0x100232dc1ed03ca)) (q (w 0x9409c466f888e 0x2c006858a8e57 0x1eaa3a1c5d50012 0x2d410d475d8526) (w 0xdea3d2c6eb0f17 0x11f430b47e7876a 0x208623d861e8fd7 0x1f462aa85990fa1))) (q (q (w 0xb7c36d870d06fd 0x20be04484c48e1b 0x13fc27088318196 0x107430a805102f6) (w 0x8cc08b81190806 0x1882445c2330906 0x22c608c84150e1a 0x2082445c88b0b79)) (q (w 0x1b82410c621081e 0x203a45ac05105be 0x2086410880f8232 0x45e08b81190679) (w 0x128a19ec3ad06f5 0x12c06548b7876a 0x230628a8754917b 0x1eb2461c0b50439)))) (q (q (q (w 0x18942bb86970a3a 0x18841d683b50db6 0x46424184151162 0x187c20d84828f5b) (w 0x222c30c80b50f5a 0x16f430d861d047a 0x1e7e09a879e8f5b 0x87428d84e10f7d)) (q (w 0x4642de861b016a 0x1eb430a888b0c32 0x22c622387aa8f5b 0x120a462c35307a1) (w 0x15cc41048c7883a 0x16f228cc4030a32 0x186408c821d016a 0x188c28c861b1116))) (q (q (w 0x230a28cc61b0f5a 0x1d0430a45738232 0x146c27080c900a2 0x14642de80b50ae6) (w 0x146644586190c36 0xd2c3d847ad8fd6 0x1882410c3fd0fd7 0x356204861f01aa)) (q (w 0x13a2445c74b09f1 0x7fc11348c3888e 0x1f9c3828624919f 0x31404885dd074e) (w 0x2d428d84e10aaa 0x188c28c86170ae6 0x7a42ee45738f5a 0x185c27080cb0122))))) (q (q (q (q (w 0x188c24280510a32 0x1cc406a45dd8f5a 0x4642ee84ff022e 0x35602885190c2e) (w 0x1ca4216836f1059 0x102430f86210bbb 0x185c08c81170e62 0x46630a80510a32)) (q (w 0x1ca430fc47f0c3d 0x13fc2b283cf0722 0x35431283b50232 0x15cc30c82370c2a) (w 0x146430b84830b7a 0x35630e87ad0c46 0x1dd208cc46f06e9 0xe1c3f3457385b6))) (q (q (w 0x35230ec0b50c33 0x103c30f4623883a 0x13e43a2880f0c42 0x185c3118615022e) (w 0x16f406a84030a32 0x45e13c82ae81ab 0x23121cec31d0739 0x10444614519875a)) (q (w 0x35606a861a8b7b 0x1194235834508b1 0x185621a849c88b3 0x171a30bc2331025) (w 0xcb4077461b907a 0x4ac41240ef8652 0x354047882a865b 0x211c237876a8c3f)))) (q (q (q (w 0x27c1d38499093a 0x11bc28f83748c43 0x27c24c8847093a 0x8dc241451f874e) (w 0x10d40f6846a8c47 0x1a0444686008c4b 0x19f41d683b5076e 0xcae195849c8ed7)) (q (w 0x2d432c82330291 0xb7c33a876b0dbe 0x104433c84170ce6 0x171420e862b00a2) (w 0xe8c1cf854a8293 0x50c20084491112 0xb6c26c86eb043a 0x1ba436f80c90cf2))) (q (q (w 0x19d43b5867d00a2 0xfd432c8673016a 0x1d042e2862b0292 0x1bdc45641498292) (w 0xb7c054837c8def 0x1eb620e86228ed7 0x31a407c2df07d9 0x1ae442e40c7816a)) (q (w 0x20ae054837a9027 0x157a41ec2df06f9 0x4a2423c3d300ea 0x28c38641298346) (w 0x223616c837490bb 0x230e1dd83b70d51 0x230c30383b50c25 0x2316384837e9187))))))))) (q (q (q (q (q (q (q (q (w 0x16a2468c43d039d 0x16cc0058009001a 0x16ce1de84a28b53 0xefe05783bf06f5) (w 0xf3a469c47306e9 0x1e0a46ac3d1063a 0x3543ec478381aa 0x12d606a84b48fb3)) (q (w 0x130a25cc0d50971 0x35412244c381aa 0x130606a84c0848b 0x142a284c0d50a11) (w 0x354282450b81aa 0x12fe06a84be8a0b 0x1cb2281c0d50a05 0x354437472d81aa))) (q (q (w 0x211606a884490df 0x215a001c0d50005 0x354452485781aa 0x22961c283ca81ab) (w 0x1cb246bc35308d5 0x9e43e648d986aa 0x236e46a83048f9b 0x237626084f502a9)) (q (w 0xe761ce85430ab5 0x1f603e807f01ed 0xb8422182450af9 0x3de36887750676) (w 0x1f3419dc8770b35 0x2c2c6427984f2 0x150e358800d0012 0x21ba2adc4c30609)))) (q (q (q (w 0x163615782b304d2 0x1eac1c2834f0e85 0x1c74382832f10fe 0xcbe43385d507ee) (w 0xaea1c2c39f0e85 0xca419547cd8222 0xecc1d785468653 0x8a40ac877a8657)) (q (w 0x1f8a0acc237045a 0x7c431d477b856a 0x108c214849690ef 0x237e01a87b090ff) (w 0x11e2470c40d07f9 0xf41fd436d86da 0x238e213842507fa 0x52c10c851502f9))) (q (q (w 0x7d43a642198c76 0x108c188830d084a 0x2b40a587a28a2b 0xa3c144860f0cd2) (w 0x21ca472c04b04ce 0x5fc27c86e50f1e 0x1e243078653024a 0x1b3410c8669050e)) (q (w 0xc44186819911ca 0x12c1eb8267062a 0x7d40f885a90c76 0xc4418a874303a2) (w 0x8663bd86c1061a 0x1b0410c840710ed 0x105c3a642198ef6 0x109410c86b903ea))))) (q (q (q (q (w 0x8662118311061a 0x145635c84170a29 0x89a307c4ad0d99 0x11fc329474d82d6) (w 0x1e2628a823b0ef7 0x21de113888f0451 0xc34188831510e5 0x185c0fc874c911f)) (q (w 0x21fe43f86c88e9b 0x2d4025888b02f9 0x16a42ea814b080e 0x7443a6866903ea) (w 0xc54188830d033a 0x145431d83e90432 0x1384459404b911e 0x1454025877a8433))) (q (q (w 0x21fa025c1f10f12 0xc34207881308f6 0x12c36083150622 0xfec47187b0861b) (w 0x109c1888425061a 0x1d2a025c04b0d82 0x23242fa430d816a 0x1cac1f045158d92)) (q (w 0x109c211819907c6 0x2de05b837a8333 0x109c21287490d61 0x17d63e8837e8b53) (w 0xdfa34dc0b50d35 0x16a21c3c3b5070e 0x96428a45a98822 0x1456211842904b6)))) (q (q (q (w 0x1cb203ac2df00e9 0x108c38e474d84de 0x17543c586688f13 0x148c37586230d4a) (w 0x194c133825b055a 0x10942148741095a 0x1b24025867d03a2 0x95c28542ad8f12)) (q (w 0x14541b446c984a2 0x7e4051865306fe 0x19f40e88227045a 0x1b9436843698096) (w 0x99c15885230f13 0x1a6c334823706d2 0x1a942ea83b505be 0x12c33e81d10d62))) (q (q (w 0xab436685a90d82 0x66423f86b88fa3 0x21d20ccc2330ca6 0x52c13985d500a2) (w 0x74420481990cd2 0x18ec2d486c10cfa 0x99c36b41998096 0xed416f866906d2)) (q (w 0x1b040e8888f0d36 0x1f442ea81990b52 0xda6358804b0cfa 0x95434dc25f0e59) (w 0x1f4622085048daf 0x1b041d686d10d49 0x1cd243ac6e50b52 0x118c13383ad06a6)))))) (q (q (q (q (q (w 0x1b3435884ad0956 0x108c212842906d2 0xda6025867d03a2 0x74415888750a45) (w 0x12ac133804b0cfa 0x1cd62128429095a 0x1dea43ac0af0dbd 0xda420b86b90466)) (q (w 0x8ac0fc877a90ff 0x1b3416f84cb0cd2 0x19f42d486c10e6a 0x1efc2ea477b8096) (w 0x28c1bf8557091a 0x1b3416f83b50ef6 0x1ae42d486c10e6a 0x18ec1b486b1082e))) (q (q (w 0x1ac4265866910fe 0x16a4360867d05be 0x12c31d87350d9a 0xda61b4841d111e) (w 0x108c0c3818107c5 0x144a39ac369084e 0x10a40b781f906da 0x6042d48427033a)) (q (w 0xab4366416f86d2 0x12c33e81d10e4e 0x5bc0ae86690286 0x1b6a0b7c369030e) (w 0x74428a82b302e6 0xda40a185a90d82 0x5bc329804b0cfa 0x12e35287350d72)))) (q (q (q (w 0x120c11181990c1d 0x12c0b484250852 0x5be2d48369033a 0x15dc28087d70ba9) (w 0x105c35c86a50db6 0x1b040e8816f0806 0xda4025863b0286 0x1c943c5404b8b52)) (q (w 0x1094025846482df 0x17a425441738846 0x6061da80b504e6 0x145a0c3c4c109e9) (w 0x6041da838707d6 0x1b420c0c0b504e6 0xed445b85970aa2 0x18ec20e81728333))) (q (q (w 0x52c44d86da833b 0x99c1e5829b0cd2 0x109421484ad0956 0x1ae40ce83150622) (w 0x104436086a5082e 0x213c2ea422382e6 0x5cc20185630a76 0x1b341da83d1033a)) (q (w 0x109423383530446 0x1a9416f804b0846 0x1ac40b984110d82 0x5ce17382b28097) (w 0x1c820cec85f0565 0x88e13980b50bd2 0xacc156c75b02fd 0xde01b82ee85cf))))) (q (q (q (q (w 0x128a09bc3b5026d 0xde2188c3b9087e 0x21ba18ac2df077a 0x75c0bf43698982) (w 0x2ec04341218242 0xf4a043c3650402 0x8061ab83030642 0x130a181c26d0949)) (q (w 0x8721b2c0a90166 0x14221b6c0b50056 0xce2211c27704da 0xb941be4339872e) (w 0x1d921bec3650986 0x6d40ab4425888e 0x5f20dac17b02fe 0x822094c17b0252))) (q (q (w 0xa140cf417b84b2 0x109e025822904fe 0x822214c01110b5 0x1622289c11d04ae) (w 0x1d7228ac40d088e 0x12c14945638096 0xf5422388e08527 0x175623683e08b53)) (q (w 0xaba2f4c43b0271 0x12c141460f81c6 0x67e025819e8507 0x1fba140c04b0501) (w 0x12c2c2463b8096 0x194e02588188b0b 0x6b2004c04b0011 0x12c0f041ad8096)))) (q (q (q (w 0x2e025800a83c3 0x2222006c04b0019 0x12c40846698096 0x1a9602588928cfb) (w 0x21e2358c04b1129 0x12c1ec46b98096 0x5d6025817487b3 0xa8a1fbc04b07ed)) (q (w 0x12c3fa42a38096 0x196e025865a8d83 0x1652025c04b02b1 0x9bc28441598012) (w 0x24006857e8d9b 0x1c86006854c8da3 0x24006800b0b0d 0x3400581588e4b))) (q (q (w 0x4b421883e282b3 0x10c41f347278832 0x1482096c419025a 0x194a39ac009001a) (w 0xa7445c475b82f2 0x1dee14e819e8ebb 0x1c86004800b0e41 0x94612882570a11)) (q (w 0xf9a3f7c2610bbd 0x67a3fac419085a 0x67a408c1df03ce 0x3b402d80d181a2) (w 0xa440cf481981e6 0xd3c1e54291852e 0x152a427c6970f56 0x3a2a5c3c5078e))))))) (q (q (q (q (q (q (w 0x3e004800d0016 0x216e1e283c70a85 0x28c38c88230451 0x2c39a4719815e) (w 0x1b4600586d08e6b 0x55213fc27f033d 0x20e433041bd837a 0x9fe142827e90f3)) (q (w 0x67a142c2970e7d 0x1752081c2910206 0x1dc20c85d5885a 0xaee1ec82ba90ff) (w 0x208620a882107fd 0x67c0f388df031d 0x1bd438a81cd0696 0x7fc23a822d082a))) (q (q (w 0x105424141e78456 0x1bd622583fc8697 0x22b214fc29f033d 0x2d406244c98992) (w 0x222e21d819e9113 0x84c0fd812b033d 0x14f4180488f841a 0x1d603a84d89127)) (q (w 0x79a44ac43d0801 0x57c41041e782be 0x12e148804a9043 0x8721f7c8a907dd) (w 0x2f42a6489b8286 0x217c15748a98176 0x188e20d862290bf 0xb8e17282e30ab5)))) (q (q (q (w 0x1e22adc2db1129 0x9a4366489580d6 0x115414e87aa8d9b 0xfcc40880ea853b) (w 0x67a075c419085a 0x8bc23a81ff0dea 0x8dc0f344558522 0x1096212866c83cf)) (q (w 0x1b4245cc0af0189 0x1d22464c3c5078e 0x13ec0bf48df910e 0x67c22b874289f7) (w 0x117e22f867c88af 0x1214256834f0d2d 0x1fae3f581c88cfb 0x238616d81430fc9))) (q (q (w 0x21da087c10f03c1 0x19020f0c22709ca 0xa0a272c23b046a 0x10d414048e3886a) (w 0x190a472c497056e 0xfdc45848e78292 0xf842f483e491d3 0x22c447184648bd3)) (q (w 0x9fa151c2a3088e 0xa0415d432d865a 0x144628882088577 0x11aa471c3f307b1) (w 0x76c15648eb8866 0x1d24225819e855b 0x23b621a846d0912 0x69622384490349))))) (q (q (q (q (w 0x1274477c435033d 0x1264236848910e2 0x23ce14a819e91e3 0x158a3efc1e50fbd) (w 0x1d2222dc43508b6 0xa543bd48f5834a 0x23de16f84ca8ef7 0x5ea46fc46d11bd)) (q (w 0x1224445417b899a 0x20ee42d883a899b 0x14e2021c0430191 0xf14392485b80a2) (w 0x1264266849c8e4b 0x676028819c899b 0x23b2445c7a509b1 0xb0c17148ed8822))) (q (q (w 0x1c6610a871885c7 0x19a23c1c8490f05 0x140fb44138826 0xdd41ef885911f3) (w 0x834238849b08ee 0x11de04f8213074e 0x203a24dc6210a3d 0x127c38c451f880a)) (q (w 0x1c6605788ba8c43 0x16fa063c051018d 0x216645882670f4a 0x21dc0a288cb0525) (w 0xa660fc82330532 0x1a9245dc8c90eb5 0x122447748cb852a 0x32a477c499093a)))) (q (q (q (w 0x1f8c32748fb809a 0x23fe238822e91fb 0x40e14888050205 0x121414e88cb1161) (w 0x1d2e3a584d8853b 0x18120bbc86f02ed 0x24006800b0ca6 0x113e3b2844d089e)) (q (w 0xa64302c40f07e9 0x103c22984e8900b 0x1e9429144e987aa 0xa4a480c2b11197) (w 0x240e24288b11122 0x12a2482c4750451 0x11d421e822f04ce 0xb6c05183ff0802))) (q (q (w 0x1b94380877506f6 0x2f42ae422f876a 0xa7614e85fe920f 0xb2a484c827033d) (w 0x242e005800d0012 0x1be2478c3a711e1 0x195a486c8b9015e 0x1932487c6bd08fe)) (q (w 0x1d82488c6270816 0xbde1da82f705f2 0x15a43ba82f307a1 0x32c26c848d0dca) (w 0x1e0a179c3b505ee 0x13640eb82f78e02 0x9640658355033a 0x18d42f7805110b6)))))) (q (q (q (q (q (w 0x4843c1476188fe 0x136426f8701096e 0x14442d80cb06aa 0x23c43b086270c9a) (w 0x243c17983b507d2 0x11fc35542f39206 0x1044179864b0ec3 0xbcc3b185c085e7)) (q (w 0x1e0e12087e285e7 0x312179c2a905e6 0x11fc35e46f98df2 0x243e05486f891e3) (w 0xaba489c47f0c69 0x177417949158846 0xe7c1d1873485e7 0x246611a8482922f))) (q (q (w 0x1eec24182350f71 0x190448c86429237 0xbce17984111236 0x120c33082350ce9) (w 0xbce2ee82f29233 0x2432269c4d309e9 0x11fc2a4491b876e 0x247616187748a93)) (q (w 0x247e02c809d01e5 0x1e2490c06b020d 0x248e03581070686 0x1054410803b0e29) (w 0x20863d682f28e2b 0x19a41b787f50f71 0xd2c0c281830c82 0x23344644183882a)))) (q (q (q (w 0x6163368485084a 0x11ac466c8ed0931 0x168c1a9839103e6 0x10542b883d1079e) (w 0x46c0bd85e291db 0x12640f9818d074e 0x32c46f85a30082 0x157c246870111f6)) (q (w 0xed420a88ed0ad2 0x2bc2ff8183030a 0x12620bdc6590c82 0x12141d683cf0722) (w 0x15a43f3866d084a 0x31426c848d0dca 0xbcc410866102f6 0x60e44984de82f7))) (q (q (w 0x5ec0c2c23f0695 0xe8c007417b85e6 0x6361d3800f873e 0x1096129825d0a11) (w 0x170a284c6e50fcd 0x5ee179817b0f5a 0x1f12179c4d90189 0x2d43a34097812e)) (q (w 0x225c3f386748e8f 0x222426c86eb0dca 0x1a5a3e2c17b016a 0x208635a833d867a) (w 0xf4c170832105f9 0x1cb4279835702aa 0xbf61d783b30a0a 0x95c10481a30565))))) (q (q (q (q (w 0xdb417e837a8347 0x20428284f302aa 0x1b2a0aac0b5042a 0xfa40d181551162) (w 0x9a413380b5043a 0x2d4410878b04de 0x14ac2b4878b04ce 0x1ce437586e50a7a)) (q (w 0x136426f84e1091a 0x1f140b8888909b6 0x99c458415582f6 0x1364375878b04af) (w 0x1f140aa8681018a 0x22b20aac17b016a 0xed43a340318062 0x14742cd84a685fb))) (q (q (w 0x73c06881048643 0x1362068c3450686 0x552082c88905fa 0x9c40b74155830a) (w 0x13ce05a86ee86db 0x136417e865704ae 0x2d40aa864b018a 0x8543c1415582f6)) (q (w 0x1e2a12bc15502f6 0x23a431f43218642 0x1aaa082c633020a 0x177435e47478bba) (w 0x99c3a387e7067a 0x1bac372847f0f16 0x2d408280c709b2 0x41612b817b02aa)))) (q (q (q (w 0x195a12bc50909b1 0x1e9413382fd1162 0x189c06384d90c96 0x4160bd8155020a) (w 0x173a0aac5730fc9 0x5ee2e0847f0bba 0x56c4774105820a 0x121c3588374867b)) (q (w 0x34162450988de 0x15ce16b82d50016 0x8ba0b1c16311dd 0x11fc2f746b182be) (w 0xb0e16183788e8f 0xb8602282e10dbd 0x16cc39b827701ed 0x3de1da835501aa))) (q (q (w 0x10a1bcc31b05fd 0x2cc17040438166 0x1e0e1aa88448b67 0xe9c2438363071d) (w 0x1f1616d88ac871f 0x1e923f2c0b50fcd 0x1ac42f647e784ce 0xed43de46b18bc6)) (q (w 0xe441d385ed0d62 0xb6400287b08d63 0x10b423488d30682 0xb660ef86f50866) (w 0x23bc24e84130896 0x24404486b1067a 0x1d8219ec415020a 0x3dc1e846b18bba)))))))) (q (q (q (q (q (q (q (w 0x212429f85650402 0x47448a40f7876a 0x14ac27f81b5040e 0x13041da884901ee) (w 0x24c04684b909e2 0x1441bd840b0166 0x7a42f285df0bde 0x1b94380891d11be)) (q (w 0x4761da809107d2 0x15ec0d98599106d 0xdfc25c88ef0aaa 0xbd417083550c5a) (w 0xed4046809300a2 0xf3c1e880c90722 0x1152103c3b507d2 0x17ec0b1c1630c4a))) (q (q (w 0x102c0da44558b3e 0x58c2d741b5824a 0x61c0da41638c16 0x15c422a81630c36) (w 0x2bc05980c107d2 0x81c1c883530146 0x14dc2af83cf07a2 0x177408e84d909f2)) (q (w 0xed43f184110482 0x41404680930d62 0x233424e411d867a 0x24642f18163874e) (w 0xaa43f18411046a 0x4760828091023a 0xb620dac0510df5 0x104424e841302b6)))) (q (q (q (w 0x56e1d388ef0896 0x19a423483410a11 0x17741d481e30932 0x23bc225815b0482) (w 0x10443f185ed074e 0x17740b1874682b7 0x414048808902b6 0x192a08ec11d042a)) (q (w 0x21ba0adc11d02c6 0x1f5c103c2af04da 0x3dc0a1852b09fe 0x1443728701045e) (w 0x81e10382b2845f 0x1cca117c22f0a46 0x94c1e7842310de 0x187c11780e304ba))) (q (q (w 0x14448886fb0166 0x1eb432186270bba 0x1914328864109ca 0xfa447e8411076a) (w 0x56c2f0808f0116 0x38e08e81050c96 0xf3c46a84d70f05 0xbf4170855f07a2)) (q (w 0x178404780e3016a 0x1914328849102b6 0x474082864b076a 0x47605a87ae81c7) (w 0x56e07185dd11e1 0x1d92117c5350191 0xcf622982d9878e 0xcf424c873b001d))))) (q (q (q (q (w 0x6e219ec4850122 0x5bc28d825109d6 0x99c2f286fd1202 0x130420888b10546) (w 0x176c2f183b705c2 0x47404085f30bda 0x1214481833d03d2 0x234049809102b6)) (q (w 0xe8c0ac415b820a 0x12641e283c705c3 0xb8219ec485117e 0xcf432b42e1873e) (w 0x157c30782fa867b 0x190c3d285e10a46 0xa8c133864102c6 0x17f420888b11206))) (q (q (w 0x56c32b864b067a 0x2062071c10501c6 0x135c42141058216 0x1dd2151c8d507a2) (w 0x1d5425481430ab6 0xed437586e50e02 0x38c0bd433d84e6 0x9f405c870281c7)) (q (w 0x122421a82ba84fb 0x84215dc499093a 0x24448643a9827a 0x1d0c1cf87048827) (w 0x115604885e288a7 0x2d4234c0910df1 0xc043c485368953 0xb7c204804f06b6)))) (q (q (q (w 0x13e63c4855e89d7 0x32c284c78909b1 0x9f61da827c8a6b 0x14fe41188850b6d) (w 0x2e43c582190a35 0x4041c481068433 0xada1c4c0691246 0xc5a11cc1f10472)) (q (w 0x1e943e043178dd6 0xa0c1e5852e8ab7 0x1c743828435073e 0x186e00381f68507) (w 0xa4c22782190afd 0x24005874304ce 0x3c42783cb001a 0x126421a83a7073e))) (q (q (w 0x86626884850e3a 0xf2e32c82590bc5 0x16fa15ec07f0579 0x16ea227c5df0952) (w 0x1742334c5db0952 0x2e437485f10952 0x178a227c44f0cd2 0x113c2ff85c30826)) (q (w 0x2e405a85ba8827 0x19a638486e2889f 0x11fc40984170bd1 0x2400582c50596) (w 0xe7c26881fd001a 0x113416c45e98e0a 0xa5414d820285b3 0x1b4425487428407)))))) (q (q (q (q (q (w 0xe9c00785e90f5a 0x11e41018697075a 0x2400582cb0592 0xe7c16c800d090a) (w 0x182a007c4d10e0a 0x80e23f86bd04fa 0x1f8c372878f0c6d 0x2bc459823509b2)) (q (w 0x17ec2ef86290b7e 0x50c42e427d8c7e 0x182a23cc2270452 0x9f43b1847f116a) (w 0x8d43f1427d8406 0x12a623f86630d6e 0x78213ec20304fa 0x18a40f0c27f046a))) (q (q (w 0x1ac60f085c28bd3 0x1994368c8b50bfd 0x17a435881e10deb 0x127424c843508e2) (w 0x80c13e83a702c6 0x8d42ee841282c7 0x58c3948829074e 0x11fc35b41639186)) (q (w 0x24412b80c483c3 0x2d423f86bd0bde 0x43415d42038ec6 0x80e101827d874e) (w 0xb7c15dc1830195 0x18dc201804d06b6 0x43c3f184830b3e 0x18a42df8091046a)))) (q (q (q (w 0xb7c0c144138bbe 0x144201835b117a 0x8d408784830b5e 0x11fc2f786630122) (w 0x12a410184130ec6 0x1ffa0c1c27d0406 0x105c1b783e108da 0x104e3948203885a)) (q (w 0x58e209818302c5 0x60e30988b50bb1 0x104e36d84e30e61 0x244254c5110195) (w 0x1e4418044e384b2 0x21fc24385728a23 0x1da075c0eb00ee 0x11241b78573090e))) (q (q (w 0x17a621688a1105a 0x31a358c89b07fd 0x1b4a063c0b504ae 0xe1212bc2df0296) (w 0x13442dd870505b2 0xdc400283a8870b 0x59e0e3890902ce 0x59c337834908a5)) (q (w 0x16f445885e908ea 0x1ba42e888990822 0x219c26882150172 0x71e1c283b70b7e) (w 0x71c2e188050289 0x8ec35c41c78bb2 0x1eac133821a870b 0x229c2ab843d0a3a))))) (q (q (q (q (w 0x101416f80b506fe 0x1d6c2fd43a98c6a 0xea2229c3ad076e 0x121412b84530ffe) (w 0xea60e380b510ce 0x1ec437f88f906e9 0x19bc0448349122e 0x11cc26c8167018a)) (q (w 0x16f4458885908ea 0x219c31b88990822 0x1832229c0b5042a 0x1a5c458867d0e4a) (w 0x32426c83170fce 0x524268845300a2 0xea41c2c385016a 0x1b421d4c1ef038e))) (q (q (w 0xfa414c86291176 0x19ba14cc867090a 0x1b8423a82db02ce 0x10442de88b1053a) (w 0x514314866500a2 0x219c0f783a90532 0x44a0b3c1c709a2 0x1a9421a84610036)) (q (w 0x11c440d849711ca 0xdc415b80e90426 0x1a34105808307b2 0x6e11d849b035a) (w 0x44e0a4823b1052 0x156a0a4c3c70eb9 0xa6613981ad816a 0x1d141bf856f0db5)))) (q (q (q (w 0x7f214ec2df0dca 0xe8c2a143a9851e 0xf0c2b64453873e 0xb1e163835088c3) (w 0x13221a8c14b0991 0xfb2239c14b05be 0x2184078424b8496 0x156e0a586ac8a87)) (q (w 0x22e22b6c12509c5 0x1f122b7c2711116 0x50c26c84010dca 0x19be05a87a30192) (w 0x63a1e1c3c310e9 0x1024239418f83e6 0x7f40a488f28d1b 0xe9c2b183ca8293))) (q (q (w 0x121438e8499086a 0x10d61e387248797 0x109200cc4330031 0x1854484858d0366) (w 0xd541c883950a8a 0x10ce1e883cf11aa 0xf4a2b1c4250b19 0xac2352c3570732)) (q (w 0x1b4e13786d183a6 0x1a942a285638ac6 0x17e421983b3075e 0x157c17d46e98d96) (w 0x1b4237fc3170dfb 0x99c0c846d184ee 0x7940cf4191879e 0x20d40c980f28e07))))))) (q (q (q (q (q (q (w 0x1c2602383648327 0x1b52392c0470ee5 0x1c0442846d5808e 0x9740eb82b28e63) (w 0x128c0e084428e67 0x14c625a85308887 0x9121c4c1e50711 0x147c35f47438056)) (q (w 0x6fc19b47478842 0x1d1c28f86db0a0e 0x147e0e8846a866f 0xdde16d83770d61) (w 0x22ca358c0b51079 0x2342614747816a 0xb7c38947558126 0x8e619682388eb7))) (q (q (w 0x562196c0bb120d 0xc941f04773873e 0x18643624325864e 0x1e0e16f878c864f) (w 0x1dda3c6c61f0849 0x124440477786c6 0x1eae3f0880e8f23 0x1e1a358c6e50d61)) (q (w 0x13c427a84b90c3e 0x187c3c384c08973 0x1e1e0b187ba89eb 0x78420484730ec5) (w 0x1a3431344739226 0x11ce239864f0b82 0x18a411a86b902c5 0x23220b1c6330c56)))) (q (q (q (w 0x19f4141845d046a 0xcbc45a8823095e 0xa0e2688485093e 0x171400788b50c01) (w 0x58e23981630506 0xa0e144823508b9 0x1992197c6750cc2 0xcbc0b186790506)) (q (w 0x58e3b0878708e6 0x195c1ad83b50edd 0xa1c087845d0b42 0x14445a84e50bfa) (w 0x190c32e86410812 0x193c2e0864b0c4e 0x1df2087c47302c6 0x1d941c883ad0796))) (q (q (w 0x19f4226870504ce 0x43c154800f0432 0x1cec2f6400f88e6 0x18cc2e680510ada) (w 0x3e087800f0d56 0x1e24169853705fd 0xb7c09183650a66 0x12620b1c0510812)) (q (w 0x107c02b816111fe 0xa5c03481e50fbe 0x8661d3810b11de 0x16bc0b184e30bde) (w 0xd4c1ab835b0146 0x182c1da876f0dbe 0x1ee423f868b0d7a 0x10243b18051116a))))) (q (q (q (q (w 0x1d8448981e105be 0x3e239810f001e 0x134438282d90ee5 0xc141ca8712821f) (w 0x14d4047c08f06ca 0x168410c85e102c7 0xd541ab835b0146 0xed43b786df06a6)) (q (w 0x1914328810f0cae 0x22d42fe8051080e 0x197432085c10c4e 0x3c327864d0c96) (w 0xcc02b400f88e6 0x71408a80bf00f2 0x1674148880b0396 0xd4c1ad861511de))) (q (q (w 0x157c1e783d10722 0x170c0fc8479053a 0x71c1da84cb0ea2 0x44c00d85cd0b9e) (w 0x126c16f82050b7e 0x59c31f4033801e 0x43e05a8386817f 0xa742af83230415)) (q (w 0x43c314823303f2 0x18cc31a80bf076a 0x1b6a087c11305be 0x28c0a180c90eb2) (w 0x23bc148880b044e 0x8320e2c1f90c2a 0x7e40e2c1c506e2 0x19b40c182330433)))) (q (q (q (w 0x10241a8805102ce 0x58c2f1422785be 0x1b7c1a880810cce 0xed43b7835706aa) (w 0x58e02882df0812 0x58c11982190549 0x127c1da86df0146 0x3c24d82df044e)) (q (w 0x714304416380a2 0x7e40a286b50786 0x6c0b186610466 0xb7c204835100a2) (w 0x6e0078033021e 0x202c262837111dd 0x1af41da86df0146 0x1aac3318233028a))) (q (q (w 0x102402883510036 0xb7c0078033021e 0x2d41c283268037 0xd5428140338ba2) (w 0x48436884d7021f 0x1c0425b852b0ad2 0x137c270848d06ae 0x20bc065853909b2)) (q (w 0x8cc0a286c5076a 0x1a3c08980330cca 0x1ab435b840b0d7e 0x1744028849b0be2) (w 0x3e00d800f0c6e 0x1cb200dc49f02cd 0xed437d403384da 0x13c27d83d0828b)))))) (q (q (q (q (q (w 0x140c17a8120809f 0x1b9438087670eea 0x2354291852706aa 0x212c21984d707a2) (w 0xed420588ef0366 0x59e139889d02c7 0x13e0ed835b009d 0x1dbc2af82dd05ed)) (q (w 0x7161da840b07a2 0xaba10cc2f70abd 0x43a113c6d1084a 0x1a941e884d703a6) (w 0x1d9c2b2817f0242 0x148c293852b0e02 0x108c113410f8816 0xd5c10c84d70a8a))) (q (q (w 0x1ccc1da81c506aa 0x1c0409380f6838b 0x148c295810f0dca 0x71402883b50816) (w 0x16e40b3875081ef 0xed410285cf0ba6 0x49e0288144821f 0x3dc2f1410f821e)) (q (w 0x2a405a86630cce 0x157a07bc08100a2 0x58c1c883cf067a 0x173c2e985b90ea2) (w 0x1f8c1f4810f01ee 0x38c1fa8081040a 0x18a207bc3b50822 0x126c07b85bf0c3a)))) (q (q (q (w 0x3c20880e307ea 0x112c22988ee81ef 0x144139866f0892 0x3dc31985cd0cc2) (w 0x3c20880e307ea 0x144133866e81ef 0x173433084471162 0x38c1fa86330d6a)) (q (w 0x15a4374410f8822 0x324270848d0a56 0x2fc3368051016a 0x3dc087801b038e) (w 0x38c24d83f50102 0x38a00dc00f0822 0x3e007801b0226 0x1c7200dc0a1100d))) (q (q (w 0x162205fc3f508b6 0x11f431e40f78892 0x11243f487b0821f 0xa82089c3fd07fe) (w 0x14240614145839a 0x59e23f869e82c7 0x716352805110d9 0x3120e3c3a10eed)) (q (w 0x1322008c0c90022 0xb9a0e6c15105ca 0x1bca10cc1d704be 0xa401582d10572) (w 0x4406480030053 0xc5c2b784d9057a 0xf42015c0b5076e 0x13642af80c900de))))) (q (q (q (q (w 0x322037c0b50f4a 0x207c10f80110e86 0xce42b4851d091a 0x142c03783b3060a) (w 0x97c12a81d50a0a 0x2d445582af0562 0x103c1fd406f9196 0xf42d441d587aa)) (q (w 0x96413c403d8a2a 0xa0e20783e4844f 0x17d213cc25b04f1 0x1d4064429d876e) (w 0x312152c0a30543 0x18c203ac09100ea 0x105c2d342b9805e 0xb9e1a082ee85a3))) (q (q (w 0xac2177c2dd06fd 0x95412f886f0d9a 0x324270852b0b1a 0x1a043368051016a) (w 0x1d0404183f50c7e 0xbc401c87fc85eb 0x1aa2178c1f90462 0x1aa405a82f30d62)) (q (w 0xebc3a2833685e7 0x1b7c1aa835709b2 0x10141f485110192 0x10740c742f785be) (w 0xbdc020804d0b6e 0x1a6405a84c90286 0x1ad432b823d0bb2 0x1aa416f86bd080a)))) (q (q (w 0xbde196804a831f 0x1340a984d300c5 0x1f40c34323808a 0xb4061879102a6) (w 0xcfc191848d0a7a 0x99c0df84ed01f2 0x1c3445385570aa6 0x230c05786e308f2)) (w 0x19b40fc82f70c26 0x1a6420282df031e 0x195c11e81710bb2 0xb635486b50d7a))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,19949194611137382822494212),(4,119860593524869),(5,119860593524871),(6,119860593524883),(7,139103523110999),(8,153933305790469),(12,5132036476173130536090726915252366),(13,1031425481885761669),(20,232759023920552554471440326663),(21,1967609153070722035388248335024153),(22,628942455075132355781048721460),(23,8412530502476195242009),(24,12617964789824101752839),(25,21103644591356310488466182758950354988),(27,126457663250575),(30,140203236565127),(33,1261055727171215367),(37,824253301151490198),(39,31435650401704760047861777),(42,70124486732194071404748933),(48,1144019871287656606),(55,20771337609743961784390301034488209425),(58,3800421121490753363990),(59,139105000005852),(61,7563957791726800871560),(64,1491011),(65,15570837685),(66,3468379737509561810964),(67,100615985537171),(71,1182071540700682063875114361678087732961927189),(74,13209454081026391023695),(75,990879889623326867),(77,292768064666525718),(91,1540282755446136851),(95,140204712583349),(99,38386973832958182852599828),(103,140202632241307),(104,34730280319139297086324911542025560206),(106,56826646987983072070380302455355416580),(108,3468379737512246435871),(109,14093884482798926438455),(113,139103724535895),(116,106115020243092),(117,139103590645929),(119,923346236244992154),(123,1044962122512588998),(129,549700692145356836058130727057),(130,8117351106189076889745),(135,138549739823144),(137,70126220951325229083672742),(139,1441221704109490207),(140,138003474841748),(142,819741999438700567),(144,89464348029149190027550728),(147,4685909891717588525078),(148,6004316231099598000573751083728900),(150,125907236135081),(155,103367843486942513972305945),(162,9372022455321329352886),(164,140201625485471),(170,103371681004228430906794071),(171,10847144912193109417990),(172,981897982156111924),(173,9335092931772841107481),(177,31133308234789471597527048),(178,1040457421293019271),(179,15301525557),(183,3210026236890128506905),(185,3579091739246523285552),(186,9408911461860494270609),(187,8194826372417464354146006098804744),(188,140204511191199),(189,139103724535832),(192,38387195238940657437827097),(193,76772619284166429219938345),(194,15503728809),(196,194065480187912),(198,139103053660188),(200,860257354326458460),(201,68916889100670197430460564),(204,572017632728588375),(206,2398346971950914674708),(207,12483674284),(209,11807303351597028188180),(210,1076487319165960318),(212,1396151622303997977),(214,391847256133017625),(218,423386196480303126),(220,10551960975468025602070),(221,210015244132399),(222,10847144917140509089798),(225,125356406186036),(226,3579015150012895272982),(227,140202430685341),(228,70126220951332925597876358),(230,3837386685925652897799),(234,130857387729094),(236,1441187618913361937),(240,126459138850869),(243,127005875314838),(244,16980590749),(247,17114833125),(251,130307430326404),(254,140201625632927),(256,12987985065750416695304),(257,16980418781),(259,122113314269300151913250857),(261,9335079442970702160040),(263,1396185707164459033),(268,37782769078483210838769672),(272,3210048754887929675798),(273,4685896380920317272089),(274,176478126571600),(275,4685909879623765975069),(279,3579091732646768853000),(284,106115154485417),(289,1589840494832894014),(290,1787965337157812228),(293,33249297426088228964196377),(296,14905446628856040955950),(299,463918594066292758),(306,2398324448454548594696),(309,1441220604597854239),(316,4686035998006323879967),(318,139101174227101),(319,106115691372716),(320,106115691282591),(321,1040457423172173988),(322,6789226074075533926550),(328,105015642783903),(329,140200551833772),(332,4685864843627626569753),(334,38386973832966430800470038),(335,9408654724793481027741),(336,463918592052871176),(337,980554901272097694702830632989),(338,680100174420451336),(339,436900847076171798),(342,97020134239597841040416776),(348,8412530541509596594201),(349,3837283093786361233416),(350,28412155085388391460806675),(351,1139538264443338916),(353,188022797295683),(354,108311694327940),(355,71939572769257822666997894),(356,116008275722372),(357,124804368744580),(360,8449626707038980866180),(361,1459221259950268420),(364,140204712779935),(368,1139532215585505332),(369,262474421489161483201370275844),(371,126457864577158),(373,15436726471),(374,8781695141208057766014),(375,1540282755446333462),(376,1148524020133961863),(377,9371513499626040926228),(378,8194722423539607650979792904970265),(381,1585320401323089951),(382,15237582615368918556697),(385,1720444884026400827),(386,15053020595190753755202),(388,112709740839044),(390,1860034478551121945),(391,113809252466820),(392,1720444883556900943),(393,120406322233476),(394,1540300898462031959),(395,1860034479222349855),(400,4685896380920115945497),(402,1044961022799651021),(404,16980222149),(405,119687567288493311217205314),(413,210560839303228),(421,15503655081),(424,31435871731111196889522201),(428,1585335794821480477),(434,15089828501747556081668),(436,2150098845719447346883892655210500),(438,3210026235790281138201),(443,767592950577887046731829927991),(444,12101532531250101272584),(446,1012738319093439244299231444996),(448,31435650401713008331268121),(449,1396172513696210991),(452,628930970390485963694517919880),(455,1139532766213562525),(462,2515281262251981717995589676318748),(468,140201625657503),(479,1540281106178498585),(492,12953534641),(503,4685968447862754230310),(505,16980418747),(506,15570755765),(507,140204712665279),(508,139654889193525),(521,31133566489221897969254408),(527,7674638256168252850309),(529,14905541226988472623148),(530,14905446628856040898589),(531,7121271975400583823510),(532,10920940888539839766533),(533,1648386740299874350),(538,9408875428115404546150),(545,115465919361872275654164543),(546,12282404997),(551,86867257516055),(554,6715317434062517510165),(555,72241841099633028437999640),(556,9372008966515296960686),(559,140203370487985),(560,572004986129932319),(564,3468379728163981434902),(571,139100570427549),(572,470472832268456805746699124823),(582,3547417),(586,1044961022799421613),(589,16980025501),(592,869295894964707473),(596,2213847999418284015624),(602,1751936540138848260),(603,3481897),(604,89168609670513698986409990),(605,13245230641827243393032),(606,3449113),(607,1769972931565568044),(608,1823994134176776196),(609,1842008532686258180),(610,101167352160404),(611,188574767759422),(612,31435871731111196889497625),(614,139103590645934),(615,391851653239873558),(616,17114833101),(618,3350799),(619,1585336894333083677),(622,2629913),(624,3514649),(625,2398315440155648008200),(626,106115287662644),(627,3416349),(628,140203236565199),(629,3800466180030907883537),(630,3547423),(633,391847256132886548),(634,122414069709916001290829830),(635,3350823),(636,194070715285591),(638,163279154610184),(640,3547433),(642,1783483730447679532),(643,14499618272979467206722),(644,154488296685655),(645,1842030525603495980),(648,3837283093786361249800),(649,11363487112520941248532),(650,140203236565190),(651,572008833883758630),(652,193529013477473),(654,3547447),(655,129757943038001),(656,756685010740740136),(662,3547457),(663,140202632265900),(664,1463706163987136516),(669,3449161),(670,3481929),(671,76773910704883018089349136),(673,4462669912998029629435390536597644),(674,14942340130748496445506),(675,14610298737421724516418),(676,1026900988382969909),(677,9408843892471847182400),(678,1134987379439861884),(679,12282405012),(680,3449175),(682,3514711),(684,1860056471401144375),(685,1035880694544670759),(686,1143994578694602878),(688,2892061),(689,122113314174702019078856733),(690,3514721),(691,80273342496854),(693,138549069127710),(695,3210026233039891406868),(696,193520556818449),(697,125908712800453),(698,11437553330685716389913),(700,126459139039334),(703,819735405523927094),(704,1026900988382969981),(706,106115221414033),(707,1035908187637710950),(709,80273342496792),(710,122113314174702019414515753),(711,3416445),(712,62870636590033324993511560),(713,3137857),(714,810728206269186100),(729,51682885181447),(734,17114652898),(740,153933305790481),(746,1139548710005153988),(750,16980435173),(755,9408663734191356371094),(756,139103724937313),(770,127008962437301),(775,11806335077677747380245),(778,16980345005),(779,104465887043719),(780,4685909891719199383574),(781,130307430326419),(782,4685909891719199383577),(783,14942159953224739758086),(784,631405037375556232685008658455),(785,15369429161),(786,1139538263033618577),(791,69824827285535),(797,106115221422239),(803,1044961022799282325),(809,1148539962448511135),(813,9408654726441876037777),(814,1035926876180766772),(820,13023838213036252061721),(823,589329584920166268654061821960),(824,810733703222796349),(830,140204712779966),(834,16980476061),(836,101167217918085),(838,463918594066292761),(840,3837359667078345818120),(841,1720444884026400823),(843,140204712902846),(845,20771337592410081520240230993746149422),(850,193520556679197),(860,140204712665272),(864,106115221610656),(868,15089914069593136472110),(870,14905446628856175190060),(872,1441221704109383721),(873,1441187618577834025),(874,1261037035473543173),(875,2535563670948496279326200072478766),(876,3579091739243838603272),(877,1612345298226176038),(878,89464348038150891455676424),(879,3468379737509561810952),(880,3579060201952221798408),(881,12618009843414641926169),(882,3383639),(883,2810185),(884,3925366758579169176219699372213463449850011689),(885,3383607),(886,2547993),(887,279253415144636436),(888,923346236043640980),(890,569507430025675416369499545625),(891,1265559328744988697),(892,423386195406536724),(894,1855536378965319711),(895,3579082729298489434143),(896,3383679),(897,102266461061265),(898,17114833116),(899,140204712960220),(900,123615875086324775648419849),(901,572017632325910620),(902,3800484194429417340950),(903,9408668240540568117398),(904,1139538264443338948),(905,436900847076171846),(906,1040455771018829975),(907,140204712517791),(908,436899747228540953),(909,8117553768722198667412),(911,9408668240540769443990),(912,1135026966690889852),(913,1860056471602651206),(914,1261030437598470149),(915,125909249401001),(916,16980418780),(917,887308094182588581),(918,262470492037476332793191841836),(919,12349513875),(920,1860180168674123855),(921,1441187617906696221),(922,981897982156013608),(923,1720444883154198590),(924,3416373),(925,17114833053),(926,101167217918109),(927,7010591510958125162646),(928,15570739369),(930,3383655),(931,10330568524685056909337),(932,1071984270166999137),(933,154485075001366),(934,17614096554156082120668585983862038572),(935,15301845016),(936,101708449873944),(937,16911867928),(938,15089733919008555704326),(939,292768064666525734),(941,463924094242095191),(942,140202632143007),(943,1017933926403367090),(944,15301607477),(945,15301255192),(946,140204713033950),(947,3449129),(948,12101519014403300991001),(949,1540287703248216083),(950,3837359667078345834504),(951,3837359668177857462280),(952,3468379737511575207961),(956,1441220604597764125),(957,140200551743647),(958,3579091739246523301948),(959,124258908332187),(960,188572754493532),(961,99135754595085518851350553),(962,1261030437330010129),(964,227056064118871),(965,1396163717401862169),(966,2150098845719558013830939430526982),(967,12618144960200696913945),(968,12101532542244747419653),(969,12282405028),(970,92368640614409),(971,154487894016080),(972,3579082725447514095624),(973,1585320400987488287),(974,104465887043734),(975,9335097462319832539309),(976,139654889193573),(977,2287643984011888607240),(978,1860034479021023257),(979,1261038134985170951),(980,572010485164728390),(981,1724939137402593367),(982,1499305),(984,13826056326),(985,8117283551094550700172),(986,8117346602589449519249),(987,1441187618913329169),(988,125356539822133),(989,125357210992693),(991,153934379556886),(992,226502146990102),(993,138550679355445),(995,138551350526005),(996,3579091736498750930966),(997,138553766936629),(998,869299193499590801),(999,1144006670839177256),(1000,119688342114800850189107244),(1001,16912908384),(1002,130857454641328),(1003,10920940892388331929625),(1004,314470321470415540720478142508),(1005,1544748417559986184),(1006,1855564961770815496),(1007,7674633752569565028488),(1009,1892536),(1010,12618144956902162227225),(1013,72241878051680065372356742),(1014,1071984268623028369),(1015,6198808639032118452264),(1016,71937838568131166416920721),(1017,138001058799764),(1018,1139536612960837796),(1019,1044962122310148135),(1020,8412584580857035210768),(1021,139654890029182),(1023,16980590821),(1024,140203706310846),(1025,124806919266468),(1028,1076461478293684399),(1029,828762948898250902),(1030,4685968442362645954608),(1031,1612349146718330967),(1032,12483698857),(1034,9298194926832661831741),(1035,140204511576127),(1037,125355601207437),(1038,572010485298987070),(1041,869299739899117598),(1042,106115154485412),(1043,16980345019),(1044,1876152),(1045,1540282755445891091),(1046,129757876101316),(1048,10331005444226245926920),(1049,6752265023136403062824),(1052,106115154485396),(1053,9408979000460064317536),(1054,188023401275414),(1055,1148524020201087152),(1056,1148539963723669685),(1058,168797668150216573936684183442075429158916),(1059,3579082729299496189974),(1060,210015244607582),(1062,9408974489713611079710),(1065,1441221708136063035),(1066,12101532540046328512520),(1067,19949194611138482535448580),(1069,3579091732647842619412),(1071,2398355985746165399560),(1072,65893578449967793822720146),(1073,815243901531111464),(1074,140204712902863),(1075,17114833069),(1076,7637744768021773295756),(1077,1148539963723473053),(1080,1044962122311065775),(1081,119860593524822),(1083,69520245219352135872135336),(1084,869294243817717814),(1085,572008834085142588),(1086,227053312335894),(1089,106115154485405),(1090,106115624067217),(1091,210022760964190),(1092,1261055728110739476),(1094,8412706204991989383300),(1095,828761848916811924),(1096,16980590765),(1098,62871780364728738858016904),(1100,140203236507745),(1102,995365343147573310),(1103,122408425186410819356295234),(1104,130857387728993),(1105,15504023736),(1106,122610379243678),(1107,33249297426092078395867158),(1108,9297983259302731743356),(1109,563003285842878486),(1110,1540278906014588953),(1111,1126026915805282482),(1114,3800466176179530096665),(1115,1720444884026662999),(1116,1261055726500126740),(1120,1337638912679927846),(1121,139648580722783),(1122,1589822351347335190),(1123,1507497),(1124,9408843892471176093750),(1127,855786745887121574),(1128,7010555477762455486575),(1129,124809335308436),(1130,193520556818509),(1131,129757942775889),(1132,2150175605558518084890695901233196),(1133,1010265461440143036158426333250),(1134,252559716987521837668862312452),(1136,127008961519655),(1137,139103590424753),(1139,139101106339892),(1141,1139538263033880752),(1143,16980345006),(1144,139653278580789),(1146,70126220951343922190205025),(1147,38387195238940657437827113),(1149,153933305774097),(1151,1130507972356915350),(1152,3210026236889792905241),(1154,1022421581367271574),(1157,124809201172684),(1159,423386195406520339),(1163,1139532215585407016),(1165,436896994691325972),(1166,1540300898059345987),(1167,990879889489010821),(1168,67103020796430335752716433)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2731390,get4 s2731390 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2731390 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b1403ec23d0695 0x4c4097812b005a 0x3c3fd402d8cae 0x230c057816281f3) (w 0x3e2095c6a90c26 0x185c0958291026a 0x83439780890aba 0x19b40fc8233088a)) (q (w 0x1ad420482df06a2 0x3e631f80510d52 0x71445583b30a89 0x1b3c13083590b1a) (w 0x123429585690dd2 0x19b405a80c909c2 0x1b2c11d82330d02 0x120c07080510d32))) (q (q (w 0x18fc35486b50822 0x4ae2ec80f90d8a 0x4be1d982dd0dbd 0x54e1ab839707a5) (w 0x22ac2b4812f0a8a 0x1b3c06482f5091a 0x8cc336849b016a 0x1aa435a86990d96)) (q (w 0x4ac2fc84110906 0x3e4362863f00a2 0x14411740f98bb2 0x6ac0d884588257) (w 0x1a343364163832a 0x195c01680f8830f 0x941ee813e805b 0x17e41d383f881f3)))) (q (q (q (w 0xfe20dfc4e3031f 0x8be36281c581c6 0xada17ac25b0951 0x1b3a17bc2351046) (w 0xbdc34082f5099a 0x1b1434688b50cda 0x6540d581b1105a 0xdc41b9813f0272)) (q (w 0x81408d80890046 0x176402886a90d6a 0x105c0b142f58c7e 0x6c60d8882d05ef) (w 0x184c37082db02c9 0x69406b80d30aba 0xbdc3a484830482 0x3e41ed82d501e2))) (q (q (w 0x4e40d781b106de 0xbd435486b5040a 0x46c34084e30bf2 0x35e31f85d900a2) (w 0x1ca0b2c2ad0f6d 0x16dc085806b06ba 0x1b14204818302ca 0xf84217800911ea)) (q (w 0x1441ba88d306c6 0x6fc20b82d70bb2 0x138c2fc86b504b6 0x1ca2039c5d900a2) (w 0x1cc36781b1874e 0x1aa406b801d003e 0x1a0427185f905ea 0x18fc2ec80510236))))) (q (q (q (q (w 0xd8c08580de803b 0x6fc1ba80f301e2 0x9412d81650b6e 0x102c3678197000e) (w 0x206c007813b027e 0x138c2fc801d0d7a 0x1aa4102811b0d02 0xbd431f85d900a2)) (q (w 0x184c346853e803b 0xf4c17d86c506b6 0x82413186cf01c6 0x136c24687390ad2) (w 0x14410280910196 0x8d4414401f8bb2 0x35e0d288a080e7 0x46c1c8801f031d))) (q (q (w 0x7431f86a90d6a 0x1a34039866c81bf 0xdd41b180d70d8a 0x35e35485d90c7e) (w 0xb6c07b836108d5 0x184c0c186e10d8a 0x6bc0798111021a 0x1cac07c83df0356)) (q (w 0x14435486b501ae 0xf8206bc63f0bb2 0x234c07cc417085e 0x35e06b82d50223) (w 0x218200fc39b003d 0x3c407983750716 0x4fc0cb8007004a 0x17e406b881b0276)))) (q (q (q (w 0x81408d86cf003e 0xbd435486b50c7e 0x3a003c0df003a 0x37c003801d8e52) (w 0x8943db40078d52 0x106c478401f86b6 0x1b140e286a881af 0x37e2ec820505e6)) (q (w 0x4ee336862311e1 0x4fe1d983550f91 0x10f4232842d07f1 0x5443a580c882cb) (w 0x1bdc0644151808a 0x3ac3674183816a 0xcac4238391072e 0x92c0c182f90f92))) (q (q (w 0x1b2c23f86bd02ca 0x2d40a8824505be 0x9bc11041658d32 0x8ba0c1c0b5029e) (w 0x1ad40c586a902ca 0x23404980d70906 0x1764102813b01be 0x2372003c02d000e)) (q (w 0xc34008882b04f6 0x7fc0cf402d8f4a 0x14436e40d7884e 0x4ee30f856281bf) (w 0xa0a0b2c31b05a5 0xbb40ea418f87aa 0xed4385419787aa 0xc343fb837e834b)))))) (q (q (q (q (q (w 0x193a0d5c0b50dca 0x19a42fe41af81c6 0x21941d683c7079e 0x1974382839105c2) (w 0x192432585c101c6 0x1e9437e41bf8caa 0x7562ac8522838b 0x8fc2e081810c85)) (q (w 0x231c414800e8443 0x23c0c442258caa 0xe0436f83cf06ae 0x17042f0833300a2) (w 0x1ca41c883a705c2 0x1944322840905be 0x189c0df8657076a 0x19540d78655001e))) (q (q (w 0x1904110864e8313 0x8940c4823701c6 0x19240df86570caa 0x6be1af88ea8313) (w 0x6fe1ad879711f5 0x70c0c4c1890c95 0x89627284828443 0x99c117c8010e91)) (q (w 0x1a3432784470cde 0x1394240862700a2 0x17043258649047e 0x1a3441f86408497) (w 0x231c22f864f0c4e 0x170412584830fc6 0x105c0e1424b8c92 0x107411f84828387)))) (q (q (q (w 0x1a340e1822484c7 0x189c0c487e30c9e 0x70e32485c104c6 0x139405a82fd0f81) (w 0x195c32485c10386 0x70e13186270496 0xc82112c10d0c75 0x70c325424b876a)) (q (w 0x12402282448387 0x145401e87b084c7 0x17f414d8640807b 0x1f3213dc0af016a) (w 0x110c253428383ea 0x97c212839c855b 0x9d434d42d38a8a 0x9ae13582b10566))) (q (q (w 0x17aa13ac2630a8d 0x1cf2170c5cb0122 0x8f420e874908ea 0x294055824485db) (w 0x2ae1b3875e814b 0x2092179c1350421 0xf8217ac27f026a 0x76c3bc42f78ae6)) (q (w 0xc1c18583c885f3 0x1c940218244860f 0x65e20781968643 0xf3c1e8839311b1) (w 0x6f410e432391aa 0x70425141bd8436 0x103407b41c1894e 0x86e204878281ef))))) (q (q (q (q (w 0x4fa081c10b0205 0x102406f413f85ba 0xc7618e839c81bf 0x64a068c34701a1) (w 0x2c40a84193813e 0xa4e14988ce82a3 0xab20ecc25f03b1 0xab62c18305077a)) (q (w 0xc9e02f84370661 0x3da196c47d0d85 0xf5407c800b05d2 0x9cc19d869281ef) (w 0xcbe23d866285d3 0x1cfc198c727033d 0x7fc1984333920a 0x7fc199433188ea))) (q (q (w 0x59417f43338452 0x1f2c32a41658602 0xcde298816485ff 0x1cc2089c15f0225) (w 0x57e26c848d0ad2 0x72219cc46d0929 0x111c11741c98f62 0x122c1e284ae845f)) (q (w 0xcf646183ce8677 0x32a19fc0510db1 0x7021a0c0c50e12 0xde418041c1876a) (w 0x15ec2be850704c6 0xb7442a43018856 0xd460a583ee868f 0x21da1b0c2550135)))) (q (q (q (w 0x7b438143679012 0x2a4190832a86f3 0x32c3df8857011e 0x192c32286510086) (w 0x164c0e0408f80a2 0x159439841c18da2 0x862195c5230a56 0x231417d411f823e)) (q (w 0x9cc1574219876e 0xf6274803c85f7 0x214c009815702ed 0x13dc30e83410382) (w 0x1c540f340018002 0x35413180010c4e 0xd5418285450a8e 0x15442b2882b07a2))) (q (q (w 0xe5c296848d0a02 0x166c2cb85990726 0x1d2421e88b70e16 0x18741da86410822) (w 0x194432485bd0cae 0x192c2e081890c8a 0x4e1f481c30c86 0x55e1aa82dd0edd)) (q (w 0x4e00983d50441 0x19020bbc3af0e25 0x189c1cd87ad0056 0x191405788b50432) (w 0x70c321864b0312 0x188c26786268383 0x62c46b87c883cf 0x10bc29783e7075a))))))) (q (q (q (q (q (q (w 0xcec2b98159025a 0x105c414864b03fa 0x19c40e385728317 0x148c23282af089a) (w 0x21f44088431025a 0x62c13382950ef6 0x6240f386410482 0x17f420b81c30c86)) (q (w 0x62e2e088290382 0x10f40a184bb101d 0x11d408d84ad0bce 0x14420483e708da) (w 0x564313842f01f2 0x7f419d86230ae6 0x28c05a827b0c82 0x105c0e085fd0316))) (q (q (w 0x5410d41598b82 0x136429b808f0196 0xd5c1aa878900a2 0x189c02884090ede) (w 0x5632583b50b82 0xe6c2ca80870bc1 0x8ac16b881d02ba 0xccc198812d04ce)) (q (w 0x62432582850096 0x7cc02a404b846e 0x16541ad81330b42 0x28c05e80bb0f92) (w 0x105c32583b50096 0x2bc14e404b846e 0x190400a804b0bfa 0x19740ac86570302)))) (q (q (q (w 0x70c321864b0b82 0x192411080130c9e 0x5647f84b28027 0x3d2025c35507a1) (w 0x5202ac06300fe 0xfb41f8843d0286 0xdfc00882e2802b 0xde1a6803680c7)) (q (w 0x82a03fc48f049d 0x4640f4408f8e52 0x2f623e80128177 0x4a07ac27306a1) (w 0x103424a412d88fe 0x191c109413387aa 0x11f435d41599006 0x6261d0871a82bb))) (q (q (w 0x11620c5c47b0ced 0xad4140828b0862 0x65e22381968383 0x4a0e1c8410025) (w 0x8e404741e79106 0x186c2a1408f8462 0x11bc1c6824d06ea 0x19c0e7420b81e2)) (q (w 0x1f0c009406782c2 0x84e2f4866082c3 0x1d0405e416182c2 0x86620782130cd6) (w 0x10f42de81a50cd9 0x103c1ea86610e92 0x418241a58cbe 0x32c1aa80030a8a))))) (q (q (q (q (w 0x7ec074865907a2 0x12540e4819f004e 0x159441584490896 0x14b424685010aa2) (w 0xed42cd85970b32 0x14401e866d116e 0x178c04f85c30cbe 0x6941cd8393072e)) (q (w 0x19ac333808107d2 0x19843a4843d0426 0x864314840f07aa 0x142a000c161040a) (w 0xab428983030da2 0xd5c39c87010a56 0x136c26c84e102be 0xed402880cb10b6))) (q (q (w 0x1b441288206804f 0x159446a82ac81d3 0x148c295832b0e02 0x23426084c301d2) (w 0xed42d980270126 0xfa436386950d4e 0x1d242de86cf087a 0x1814009840f07aa)) (q (w 0xcc408940278c7a 0x21c42eb8027046e 0x32013c3d5081e 0x2f401340ab8156) (w 0x9e00085e90c0a 0x18142f480bd0cfd 0x9e0008073004e 0x401386050fa5)))) (q (q (q (w 0x44c071869c8227 0x600080270c0a 0xdfa013c47d0d65 0x419741138f02) (w 0x696415832082c3 0x18f20e4c25f0a15 0x4a103c63508f6 0x11f43534213805e)) (q (w 0x88623d86aa8433 0x8c62de84471001 0x38a11cc44b05d9 0x120c000800f047a) (w 0x197c0b0866b0822 0x4071816682c3 0x58420883f50026 0x93400082fe849b))) (q (q (w 0x11f40b0841107ea 0x10440b083f50026 0x58620880828003 0x93607180bd0d9d) (w 0x1aa431f84150e82 0x93612686a8849f 0x15cc35e83770ed1 0x137c29e86eb059a)) (q (w 0x14406484d90356 0x22ba0d5c449016a 0x4cc0cf81fb091e 0x140d5830b111a) (w 0x8543a487eb0896 0x1aa400085d902e2 0x842002c36b0822 0x16003800508ea)))))) (q (q (q (q (q (w 0x9320d5c3af06f5 0x1ad41b9824f000a 0xbe017812c800b 0x12096c00f0f41) (w 0x8ec05e400586de 0x1af40b8812c8423 0x1d0407187a0825b 0x1af4096863f082a)) (q (w 0x1aa40038005031e 0x7cc3ea854a800b 0x352096c4471132 0x105409640d585de) (w 0x11425c81bc825b 0x120c7c0c90116 0xb2096c5a5025a 0x15a42af848d0dca))) (q (q (w 0xb605a82150102 0x10541a984470fd9 0xedc2d9802d07a2 0xfa42d2812d0c02) (w 0xb600281710002 0x15a41e883ad1131 0xb42e4835b091a 0xb60028001016a)) (q (w 0x5bc096c267045d 0x4002802d082a 0x40968900849b 0x3cc07d80f0825b) (w 0x2262078c3a500be 0x1dec0788721078e 0xc7207dc1c7045e 0x3643cd83bf066a)))) (q (q (q (w 0x3ec30886ff076e 0x1e2c28d85550aca 0x204126812d0556 0x1b1c0448415042a) (w 0x14016847d0bee 0x8140ad80910002 0x13c401881bc81f7 0x5c41f486c7097e)) (q (w 0x874372820502b6 0x1bac3c5826904de 0x405a80c509b2 0x1ce429581a308fa) (w 0x3ec06284db09c2 0xb60168001016a 0x14ac24981a70565 0x97c26d84e10b1e))) (q (q (w 0x76426e85c88063 0x4b6134836081f7 0x614016807d0025 0x1f60988158805b) (w 0x8f4009817b0ea5 0x1d3c2eb41318696 0x38e04180e282b3 0x38c2eb80830179)) (q (w 0x175a071c5c5081e 0x38c2e7800f08f6 0x552071c5cb0262 0x165c2a885170286) (w 0x1413980db076a 0x11ec2e783d50b7a 0x38c2e680010b96 0x36c3ff85d681b7))))) (q (q (q (q (w 0x121c244845682ab 0x1e7c2e688a102aa 0x410a88a30482 0x175c07182a90262) (w 0x38e1ea840f01b6 0x38c21c83291059 0x38e2e780db0bae 0x172a0aac3a70bd5)) (q (w 0x36c09885d7001e 0xba206dc0e307ae 0x2416440e384c2 0x5ee3f7863c8263) (w 0x4fc455874d00dd 0x18ac31e859f025a 0x2d410a80810c72 0x11242b980f680df))) (q (q (w 0x17ac071867281ef 0x5ee0bd862a81c7 0x68e33982610bd5 0x3220d3c2b90d39) (w 0x238445640ad815a 0x165c28e8551043e 0x2d413986930b36 0x120dec00101b6)) (q (w 0x413382730462 0x1044223866e83b3 0x1a7431981d900a2 0x87e06d80010cea) (w 0x76402884110cdd 0x36c33a869d0c66 0x6f411042318002 0x87c0028231087a)))) (q (q (q (w 0x8820dec69d0cea 0x4c208823d00fa 0x1774007407d837a 0x1f435987e3047a) (w 0x4c0b0869d0026 0x5860b0801280fb 0x18ac30e822f0009 0x58403e84d90f7e)) (q (w 0x6f600080db016a 0x87e11782fd0009 0x43f18481037a 0x223a0dec07d01b6) (w 0x1f404f823d0472 0x6f60de82218026 0xd8c0fd877f00fd 0x1fac22580f7033e))) (q (q (w 0xae41ea81331142 0x4c06d8001042a 0x1fe0de841100fa 0x231a07bc1610ce5) (w 0x1fc099c013047a 0x6f63a0801280ff 0x2da118c09f0025 0x1e2c001851b0aaa)) (q (w 0x16cc26c8049018a 0x20405a87a50cde 0x38400981a7042a 0x36c110807f04ce) (w 0x127c0cb84110002 0x1f444c83ad088e 0x38637880f8816f 0x2ae055800b0261)))))))) (q (q (q (q (q (q (q (w 0x22408587950195 0x2ac07c80e101de 0x36c1ea88af06c6 0x2dc000821500c2) (w 0x4c0fd81610442 0x69c03f82470492 0x514349859b091a 0x36c009843d0892)) (q (w 0x1fc1108001042a 0x2dc00280f702c2 0x18445081a680c3 0x1f411080db0026) (w 0x99c05b80050496 0x1f406d800100fe 0x36c3d2800080c3 0x1fc133821e80ff))) (q (q (w 0x1f43df84d90822 0x2ae00080db016a 0x58431581d900fd 0x324045826280ff) (w 0x151c03f84d91112 0x36c05a82150102 0x1842ef86390002 0xebc1ca82a680ff)) (q (w 0x12340c78888816f 0x1fc35285690a3a 0x2ac2ef813f016e 0x85404083e9016a) (w 0x1f406d80610002 0x1407186a680ff 0x228421e803d0bd2 0x36c000807f0572)))) (q (q (q (w 0x1840b0807d0026 0x90c1e7403d8266 0x8140ad816680c3 0x1a7203ec0db007a) (w 0x8140ad807d0bd2 0x151a03ec0db007a 0xf203fc245059e 0x1f435380ab88fa)) (q (w 0x99c0d6863c81c3 0x424f822f005a 0x104406d86b301c2 0x1bb4107402d80fa) (w 0x1c82071c6110f7e 0xc6420081890892 0x4dc0a180d505b6 0x204372830d0356))) (q (q (w 0xed436380b5042a 0x21a439040d5821a 0x62414080f100b6 0x1e142da81f5110a) (w 0x38c08680d509b2 0x22404980910bee 0x19fc0c2863d018e 0x104401680050c32)) (q (w 0x2d403e803d0d66 0x2ac00080db01c2 0x1611e80128003 0x11e2016c379083d) (w 0x12c425683ad08e2 0x2f201ec289046a 0x18dc01e836703f2 0x1ae431e80010512))))) (q (q (q (q (w 0xeb4435403d846a 0x1f6371837f0bf6 0x167c3c582670505 0x155c28e848d0b92) (w 0x431b82df00fa 0x1f63198631016a 0x8ec20b86b9040d 0x1a5c08740ab8106)) (q (w 0x21437783ad04ce 0x177c05580130122 0x431b82df00fa 0x18d203ec631016a) (w 0x1f43148073007a 0x4a01ec5bf0c62 0x2d4089407d8476 0x18a42df87cf05be))) (q (q (w 0x431b80730c62 0xe6c23d8635007a 0x18c2055c5df0c66 0x2f61eb863d001e) (w 0x11ac2328345122d 0x105c394842d11c6 0x2f631e80bd0c6a 0x18bc2fd82110449)) (q (w 0x18d403986290c62 0x2f4055803d0c7e 0x2ae01c816c807b 0xf605e847b0079) (w 0x2f604488890b7d 0x2482063c6890025 0x107c02b40d5878e 0xde01b82e700f2)))) (q (q (q (w 0x15e48f80970a41 0x29406281b900a9 0x116024804504c6 0xec03c8519020d) (w 0xaca01ac065006a 0xee19181dd04aa 0xd60858035006d 0x18fc297834905d5)) (q (w 0x74401a85fb022e 0xb4c15782b304ce 0xf4315803b0342 0x167c1cd85df0002) (w 0xd542a2850d06b6 0xe4c31c83970c5a 0x5ec12d8230806b 0x1c7a01bc62b0922))) (q (q (w 0x18a405187cf0466 0x222406283590bf6 0x14ac25e85651172 0xd6201dc6310a4e) (w 0xc439685690766 0x9a405e80b7091a 0x6dc30b8629016a 0xec15782b304ce)) (q (w 0x218c2df85df0736 0x18b40448037013e 0x18c401e862b0c72 0x196c2c840318026) (w 0x18fc2fd86df0082 0x18b405a81810056 0x18ac00980010c6e 0x18a2024c5df007a)))))) (q (q (q (q (q (w 0x17402480558a9e 0xd4c16f85710b3e 0x18dc1ac83d10bbe 0xc6401880130002) (w 0x2d402a40498c62 0x1b94415806280bb 0x1242b4855f091a 0xc402e88ab0c72)) (q (w 0x431b80130632 0x205c15740498c62 0xf4315817b0fe6 0xa84085879480c7) (w 0x18c1d288290326 0x17ec000863700ba 0x1241d687cf076e 0x4c31e83190062))) (q (q (w 0x1ecc03740638c62 0x1d7414f81a100be 0xe9401e86310632 0xedc2fd87cf075a) (w 0x18c11986290092 0x4c31e83190062 0x684297405f8c62 0x5ec15782670d9a)) (q (w 0x18c119862900be 0xeb43e783b30a8a 0x18b402e88ab0092 0x18c401e862b0c72) (w 0x18f418c80310026 0x1dac13a40498b7e 0x17445580c9027e 0x149c37284bd0b7e)))) (q (q (q (w 0x4c01880490a46 0xc6431e86390c5a 0x12600086370c62 0x12a02fc39302ed) (w 0x11f402440638766 0x246c31840498c7a 0x99c19d40658112 0x18ac009803b055e)) (q (w 0x71c2ef803d006e 0x11f404480650bf6 0x42406780dc812f 0x1b401d82af04ce) (w 0x27c43180990bbe 0x1cd41e3847d0026 0x18ac03285fb012e 0xee01e8089006e))) (q (q (w 0x39c1e9831f0061 0x22401b839b08fa 0x15a426d84e7007a 0x4c04f85df091a) (w 0xe5c0c8403788fa 0x11f400980310f3a 0xec314863f0f9e 0xdc06280a3016a)) (q (w 0x18f42df80890c62 0xcec39a40318092 0x1d6c31b403783fa 0x18c41c8803b8002) (w 0x99c01b4065875a 0xac3c5863f0bf6 0x18b411986290302 0xf431580010c6e))))) (q (q (q (q (w 0x3fc01f40378026 0x3b402b803501fa 0x1f7c31481690706 0x431b810b098a) (w 0x177c1d6803d0c56 0x9aa01ac3530736 0xdc01a85fb008a 0x147424684ed0abe)) (q (w 0x155c37284d50a5a 0x151c1ad80410f2a 0x1f2436f837f060a 0xb7c09f839b072e) (w 0x16fc02e88ab0076 0x18ac31c862d0026 0xeb40008637007a 0x12431e806508fa))) (q (q (w 0x15201ac6310062 0x16fc38c839b0056 0xf4315862d0026 0x152015c5fb08fa) (w 0x18ac31f87cf0446 0xde2df8631007a 0xd4c085865b1129 0x1b7c3e480410f2a)) (q (w 0x20cc055403f85be 0x1e402c805b01a2 0x99c0e880d500e2 0x155c29682af0566) (w 0x18b402082630ed6 0xf431580010c6e 0xd740ba404580d6 0x1142888403089a)))) (q (q (q (w 0x116000863705be 0x167c07d806f00a9 0xc401e862b0c7a 0x42c02240558c62) (w 0x1cd401f83cd00aa 0x4fc2a38037038e 0x11f400985bf00ba 0x431b86390c5a)) (q (w 0xc4318802b0092 0xe6c2ef83970726 0x1ed402a403f8c7a 0x4fc39681b3053e) (w 0x4c2df805d006e 0xfc12d825f04aa 0xf431586390c5a 0xe4401886310056))) (q (q (w 0xe6c2ef83970726 0x1f3c01d40378c7a 0xac39a8631038e 0xce43bd403b8c62) (w 0x105c22681fd0956 0x11ec15386350f9e 0x4c02e803f8c62 0x12401d85bf021e)) (q (w 0xc431880350056 0x26a01dc0370c7a 0x153c257862904ce 0x11601e862b0916) (w 0x1cd402287cf054d 0x18c4015805d007e 0x5ec23e80130b7e 0xc401a80370076))))))) (q (q (q (q (q (q (w 0xae01e863d0092 0x95a018c29b0675 0x83400940358172 0xee1198012806f) (w 0x4a01fc0a10025 0x4d4009404583f2 0x15610282408093 0x50202bc2050271)) (q (w 0x1e4c0094059840a 0x1761fa801280b7 0x4a032c80b0025 0x1cf4009406d9072) (w 0x1c630b801280df 0x1caa04bc49b0025 0x20c0094099840a 0x27e26280128107))) (q (q (w 0x4a050c8790025 0x11dc00940a5853e 0x2de41880128157 0xb4205ec0bf0025) (w 0x1cbc00940bf840a 0x3461788012819f 0x4a06ac2f50025 0xbcc00940db892a)) (q (w 0x6e00d801281bb 0x4a047c08f0025 0x17543ff4013834e 0x80c34f40e1882e) (w 0x1a7c394807d08fe 0x1f410c807d08fe 0x39e12a81c881c7 0x149c37284bd0349)))) (q (q (q (w 0x1ccc21140ed8a46 0x15142a380ed055e 0x3b61cc8395076a 0x10c122861f121d) (w 0x1c9413684230a0a 0x57c15787330da2 0x10e1da80ed0656 0x1c32045c08b121d)) (q (w 0x26a05cc0b9076e 0x55435340ed84b2 0xada077c25b04b2 0x1ccc01940f183c6) (w 0x231a019c2af0da2 0x11fc00940f781c6 0x38c414869f01ee 0x19ca009c6730b96))) (q (q (w 0x10b417b40e381de 0xf9a077c3ab1216 0x392024c4310092 0x245a072c3cf0ac2) (w 0xac3b28705089a 0x1ac08440f78c66 0x28c066859f04ce 0x17ec07281bf0efa)) (q (w 0x96437c8391122e 0x17439482270122 0x3c0c08629082e 0x18c400086370b7e) (w 0x18fc01e862b0056 0xf631980f70f9e 0x177c1d3801d0c61 0x76319802b007a))))) (q (q (q (q (w 0x245c1a1834f08c5 0x7420b842d0e52 0x18ca00ec631001e 0x21200ec01d0056) (w 0x85c41e402b816a 0x1b5426080e8807b 0xeec44e849c810b 0xa242ec82670b9a)) (q (w 0x9fc21d82870b76 0x172c3d6800e819b 0x3960ac80cd819a 0x334072875301a9) (w 0x29c05884b4819b 0xf8c2368496814f 0x35621684170163 0x105c017c02f0d3d))) (q (q (w 0x262072c5cb0d3a 0x7bc06a80e102c6 0x5c407281670002 0x24c02384a88133) (w 0x84c21680b0808f 0x39404c869d0b96 0x14427e80de8163 0xe9c09d85ea81ab)) (q (w 0x12dc27085290f4e 0x46c06f80d509fe 0x174394865f0162 0x1a8c07280990426) (w 0x172c00086a10d06 0x4cc00e40998d3a 0x46206ac0990163 0x58c02c8023004a)))) (q (q (q (w 0x38c39484990e0a 0x7420e82a90002 0x352011c0d50132 0x7402cc0eb02ce) (w 0xbec35440df8132 0x14940d4860705b2 0x82428787390dd6 0xe8c1cf82e110e6)) (q (w 0x35401180df074e 0x743d6865f0236 0x1fd2011c5cb0132 0x74011816706de) (w 0x7420e81bd0132 0x26400e80590132 0x1cc35540238026 0x9b40eb850a80b3))) (q (q (w 0x1b4436482af0566 0x3561d684788133 0x1eb4414800f0c0d 0x1c4206fc6110076) (w 0xe9c05d40e38832 0x1ca420b80ee8177 0xc4c04b8133001e 0x3962a68309061e)) (q (w 0x1522007c0bf001d 0xb2c072800f01c6 0x3e2b3854d058a 0x55a05fc28d01e1) (w 0x82c07940e38766 0x3ae20e801c81cb 0x72077c1f10039 0x8fc00e40f1846e)))))) (q (q (q (q (q (w 0x3de0f9801c81e7 0x7207dc1df0039 0x1400e405380a6 0x760b8816a800b) (w 0x15a07ec1710279 0x5c402a405782e2 0x3fe210830080ab 0x120a083c47d001d)) (q (w 0x2c2084c0eb01e6 0x161c2c5868d020e 0x20a42c040b18002 0x15fc083803b001e) (w 0x1afa007c5670162 0x10fc1f640b18002 0x43600085d0820f 0x43e21782d507cd))) (q (q (w 0x5fc0a68017066d 0x15443b3876b0fae 0x14ec10d805105be 0x561f58014802f) (w 0x1292089c0eb0905 0x44a08bc2770882 0xe400e411981e2 0xf640f5829301ae)) (q (w 0xa2415b80bf01de 0x7dc01080e4803b 0x1a141d380bb085a 0x22404885f903d2) (w 0x2c006800e8043 0x9402b40098012 0x1b0c346866a8017 0x9619d8008801b)))) (q (q (q (w 0x41201cc06b0011 0x13bc094406b874e 0x29e21480a70182 0x2205dc84d0cd5) (w 0xe403c40bf873e 0x2201cc10b00f6 0x3dc03d803906ba 0xd5c04c83048073)) (q (w 0x42c01c40798762 0x15a42bb80948073 0x1144192800880f7 0x256235846508da) (w 0xf442af87010621 0xbea060c3550772 0x8a206bc25903aa 0x396148819f03fe))) (q (q (w 0x216296848d0109 0x11b415f800b07c1 0x2e20b842d00ee 0x121c03b842d0129) (w 0xe941d08008812b 0x51c0dd817c81df 0x32c26e8078820b 0x1e641aa8051067e)) (q (w 0x13e4151407980a2 0xed428480cb04c6 0x46e03a80a90122 0xc741828755067d) (w 0x2142ab412986ae 0x1dbc0548129062a 0xb7c1da85b30dbe 0x216028840901c6))))) (q (q (q (q (w 0x236a098c26d06d1 0x1b942b487550356 0x1364246815f05ca 0x1dba099c0c90dbe) (w 0x35a09ac2df0812 0x18c1824139876a 0x157c04c86a509ae 0xa5c1c440638a46)) (q (w 0x4ee1cd87128133 0x408680b50cc9 0x199c08d8664827b 0x35e1da808101ae) (w 0x16120a0c6f70e8d 0x8c10c414581e6 0x11e0918046828f 0x6aa011c0230d4d))) (q (q (w 0xd5c3b641238dca 0x1a343624155872e 0x5e00b852682af 0x7f400485730221) (w 0x120a088c0310536 0x13409940f181e2 0x19d433d85a5076a 0x3c40408109028e)) (q (w 0x4ce0a380b501d6 0x16641338887039d 0x155426380690286 0xed409b806b0ee2) (w 0x51433a867f0bca 0x1ae07b814705be 0x176c30080f30941 0x118409980f700d6)))) (q (q (q (w 0x244044814705be 0x19641da82df0056 0x408486750cf2 0xae07580f1028e) (w 0x1c141d381410bc9 0x19e432c868105be 0x3ac07881090cfe 0x11f40158001028e)) (q (w 0x11441ae82c68057 0xe4004806900a6 0x3dc0d7838f11de 0x16b41d686b3074e) (w 0xdfc23e85ed0c12 0xb7c03a878f0b92 0x1ab427080b501d6 0x146c2aa87e50002))) (q (q (w 0x14e01581470aea 0x9c434b84350c19 0x1cec2f8406b84ce 0x1b14268806b01da) (w 0x51c05a80010d86 0xf601e821c80d7 0x13cc26c86eb0dca 0x51c05a806b018a)) (q (w 0x11b415f40c58056 0x17e41d388f100ee 0x1d407586cf000e 0x92076c147016a) (w 0x5bc2ed826705b2 0x51c2f9825106da 0x60c0a884c103d2 0x51c05a807505be))))))))) (q (q (q (q (q (q (q (w 0x9626884850056 0x10402680390b69 0x1b9401e887c8073 0xe406484d90dd6) (w 0x36201cc0b5038e 0x17dc01c8611076e 0x23407680250d66 0xb7c04080c50126)) (q (w 0x2d4029806b00ea 0x23ba012c02b028e 0x92015c717074e 0x25403b402588fa) (w 0x3ec23f86630073 0x46c2f183a711de 0x4332808101d6 0xf60a386610cce))) (q (q (w 0x1d94382844d017d 0x7a42f1404d89a2 0xeb4464811d08d2 0x19b424284d1009a) (w 0x51c012866b007a 0x9607580f108fa 0xed4012813d0369 0x1854005403d828e)) (q (w 0xcfc23f83910cc6 0x14e0a380250d1a 0x1964029827d08a9 0xf445a868d0bfe) (w 0xed40128001001a 0x3201ec47d028e 0x4356405388fa 0x1d6346866080d7)))) (q (q (q (w 0x1de012814700d6 0x11f4042403d807a 0x35c30e86650cce 0xf4356808d8102) (w 0x1d40008147004a 0x9401e8001011a 0x2294382403d828e 0x1344026867d086a)) (q (w 0x1b14029800107ee 0xf401280010cf2 0x13440064053828e 0x15cc07c408d8002) (w 0x11f404640938012 0xea4411833b0012 0x1a3433688b50bfe 0x19640a38025007a))) (q (q (w 0x940a380530d1a 0x20a40f0403d80ee 0xf415480550002 0x20a43dc4053804a) (w 0x1540a380530d1a 0xf6012803d0552 0x401e807303c1 0x4a2029c0010cf2)) (q (w 0x1efc09584d90246 0x1562d98469027e 0x24412c804300f1 0xb4033800e80ef) (w 0x34c004834308a2 0x1a40818101060e 0x13c2d8810b03ca 0x21c35b81250816))))) (q (q (q (q (w 0x66c306800b0522 0x23bc05180af032a 0xf424883a700aa 0x1dc2f883b5093e) (w 0x9434786bf00a6 0x41968001028e 0x9fa016c0010d5a 0x8ac11684711122)) (q (w 0x28c3fc84130286 0x1cc36086df09d6 0xb7c028803d046a 0x13e0a38025116a) (w 0x16941c886250015 0xe04275833f06a6 0x105c0d885e50122 0x51c16f80250812))) (q (q (w 0xed402787bb009e 0x15aa005c02d028e 0x1b7c051822d050e 0x50c16f88b5076a) (w 0x1cc0ae80510826 0x51c012803d046a 0x2e016800b0f8e 0x19d401e80730ec1)) (q (w 0x1dc042400b8016 0x2474373821a809f 0x1eac42440558582 0x11f402740678842) (w 0x10241da805500ce 0x3a418d8544809f 0x138429e852b0436 0x14428880c909be)))) (q (q (q (w 0xf041de82df0812 0x11c098885e80ab 0x1440488259033a 0x1aac0d885ec80cf) (w 0x2a4059806780ce 0xb4005804f00aa 0x19a02ac147004a 0x1542d986df0152)) (q (w 0x2c027805105be 0x11fc0a38025005a 0xb4005804f004e 0x1a1c3578147004a) (w 0x51c012800b009e 0xdf4299400b805a 0x1b9429e876b02ca 0x11c06584d909be))) (q (q (w 0x1024028809108fe 0xac2f2402d85be 0xae34086010cfe 0x11e35e86b90d75) (w 0x13e03980e10cfd 0x13c33b8235008d 0x137c29e821b059a 0xf40a3847f0196)) (q (w 0x11e01280510016 0x8d400e80210d9d 0x402380910056 0x14c45a803d0016) (w 0x8b200ec147004a 0x85411a8823054a 0x7623e801c8043 0xa82015c0590ce9)))))) (q (q (q (q (q (w 0xf40108047815e 0x14420981430016 0xac33a8147004a 0x7601e801d00d6) (w 0xc400484d10659 0x1b1401e829b03fa 0xcb2010c0010016 0xedc23485f10362)) (q (w 0x1adc010860d015e 0x8623f8001028e 0xfe2015c2590059 0x1af401585f90362) (w 0x84012801d0016 0xac00e402d828e 0x760a380250042 0x17dc38382d90319))) (q (q (w 0xd4c193402b8bb6 0x22404e82bb00ae 0x3bc0048111021e 0x2ec01881fd0ae6) (w 0x105c01581b10c22 0x94028803d042a 0x1aec39d85ee8057 0x11f445a801d0056)) (q (w 0x94010840905be 0x7623f802d028e 0xfc405183ad0029 0x1d143df82c307da) (w 0x150429b848d0dca 0x1a64301821b0536 0xb7c45a801d0582 0x940a380210812)))) (q (q (q (w 0x1ac00ac00b007a 0x1b7c0578608803b 0x1344026883b075a 0xb7c0128051004e) (w 0x5435a8147003a 0x434005c03d0016 0x167427c8570802b 0x17642e283b5028a)) (q (w 0x5600585cb002a 0x23bc07d80390ec5 0x2c07585b9074e 0x3c42e181390ea6) (w 0x172c00a80eb0bb2 0x3c42e140158016 0x17642dd82df08c2 0x3ac00585cb021a))) (q (q (w 0x16ec13c85d6803b 0x5600a801c8043 0x441481c11109 0x173c275859d082e) (w 0xed408685c508fe 0x7600585cb0bb2 0x17142e180730ec5 0x172c08680350016)) (q (w 0x2c00e85bb0016 0x1e24031401d802a 0x174c2e381b10b72 0x172c00085d1076a) (w 0x1c8c03140258016 0x172c16f85d30b8e 0x9e00580010ba2 0x1c34453814311a1))))) (q (q (q (q (w 0x50c3f8402b85be 0x34c004841308a2 0x26408083070082 0x1a401580a30206) (w 0x23bc0ca829703ca 0x9c2dc83a70216 0x170c20480250b9e 0x1744275859d11ee)) (q (w 0x2c2e583b50002 0x2c00e80150ea6 0x8401287628013 0x7400a80090016) (w 0x2400585d88013 0x2c0f787528013 0x1734004800b0ec6 0x12c2a240098016))) (q (q (w 0x2e35284d7113e 0x16ea00ac3a3017d 0x1094019401d876e 0x6c454400b8016) (w 0x6e00480450e1e 0x41426b86a50015 0x12dc295856900f6 0x137c270848d0e02)) (q (w 0x20a2005c40909b2 0x122010c009000a 0x19404f80e506e6 0x22d436f86110146) (w 0x8420b82df00a2 0x604335803b076a 0x1acc00086c30046 0x96004867f0bae)))) (q (q (q (w 0x22d401d801b0c21 0x1acc2eb8023001a 0x2401080010d86 0x4039800c8037) (w 0x8400d86cf004a 0x171200dc0230bae 0x17343a8807d11ee 0x8400085d11052)) (q (w 0x1762012c0230012 0x9600d802503de 0x168c1a9837908d5 0x14434684eb026a) (w 0x9c14c8664804f 0x1d43564027876a 0x1f447383f3004e 0x10b420b882900ba))) (q (q (w 0x9401080090002 0x1b12013c01b0046 0x840f7805d030e 0x9c0048001082e) (w 0x6e011801b004a 0x36a012c14b0ead 0x54c36b402788ea 0x15a408b8737055e)) (q (w 0x138424687010a56 0x29a015c0c109b2 0xac3d180cb1182 0x854040814b0812) (w 0xae004827300a2 0x10240ed801705f1 0x2411880dc802f 0xe6c16f87a8805b))))))) (q (q (q (q (q (q (w 0xac21080f48063 0x9c016402b8812 0x24a013c009082e 0x2940a4817908da) (w 0x9e00481c7004e 0xb3423583530d21 0x24218804903da 0x10bc28f8172805b)) (q (w 0xcec43983ad06be 0xb43bd81490a5e 0x68c1cd801f0b56 0xaa420b80270bd6) (w 0x435084090036 0xac13286a90c0e 0x1a74010814b00a2 0x6c1eb865f0d42))) (q (q (w 0x7e00985cb0002 0xae2e888f70b99 0xaa019c68d0d59 0xae010801f0002) (w 0x9cc015824b0065 0xae010801f0002 0x7f419d85730091 0x941d682670a5e)) (q (w 0x9c2dc82610276 0xac2ec82df082e 0x95c227801b0b9a 0x7c00080210ba2) (w 0x8434680258012 0x158c2f84033803e 0x18340a980270a8a 0x123418b852b0ad2)))) (q (q (q (w 0x32445584d909c2 0x2c43568051025e 0x20400d81570066 0x2d401580210002) (w 0x170c012c01f004a 0x21ec08f84228057 0x1514182836501ce 0x17c0aa86df0882)) (q (w 0x1441da81990182 0x1984019c40905be 0x433286670102 0x1d740168652806b) (w 0x4ec00b83ad0b46 0x17fc01385e30736 0xd43368661116a 0x105c02882df0812))) (q (q (w 0x7c040801b07ae 0x401286650042 0x20c2e240178056 0x6e0048017082e) (w 0x8434680830cf1 0x6c00b8001082e 0x20a200dc009003e 0x5c00d865900fa)) (q (w 0xec41440178012 0x184200bc009002e 0xda00dc5b50b0a 0x2403e401f8012) (w 0x96004803e8043 0x16a013c0090089 0x243a8402b8012 0xd6004805c805b))))) (q (q (q (q (w 0x70a01bc00900d9 0x2400140398012 0xf6004806e8007 0x31a01fc00900e1) (w 0x2404b40418012 0x12600488e6808b 0x282025c009013d 0x24041404d8012)) (q (w 0x14e00480b6809f 0x33a02ac0090179 0x2406840578012 0x16e004808e80b3) (w 0x2aa02ec00903cd 0x2401d40638012 0x1600480048077 0x1822004c00901bd))) (q (q (w 0x104007406584ca 0x5c0c5400f80ae 0x1a7c23d80228083 0x140894023802e) (w 0x17bc16f813a800b 0x15e23d80170d6e 0x75c12e804302e5 0x94c3e84067876a)) (q (w 0x2032030c77d00c2 0x94c3ec850503a6 0xed41cc8043072a 0x10e03383b500c2) (w 0x72c08a801908cd 0x23bc14883791012 0xe441a98615104e 0x1e242af83cf07a2)))) (q (q (q (w 0x170c2ce802708f2 0x23dc2758045005a 0xed42eb85cf0ba2 0x5c00080050046) (w 0xb614c80228033 0xec028850900a5 0x41da86c30cd6 0xc84211804280c3)) (q (w 0x22c033800b09ea 0x19942f180510b66 0x2e1da80810cce 0xaa021c03b0095) (w 0x941b8861501fa 0x4022800b0086 0x640168061002e 0x19fa005c0050046))) (q (q (w 0x1d3c005c00b0092 0xcc3324019802e 0x9630e80810cce 0xec01e83b500ad) (w 0x8c00c8025004e 0x1040058001000a 0xdc401b400b8016 0x52c05c401980b6)) (q (w 0x161402785bb01d6 0x1e242af85710b3a 0x173c0868021076a 0x33423c4025802e) (w 0x173c01285c3004e 0x5c01083b5021a 0x2d40938108804b 0xb6011800b004a)))))) (q (q (q (q (q (w 0x5c35d80190cc5 0x1c340a688448067 0xcf4061879109ae 0x136429b855f023a) (w 0xd5c2d187890b0a 0x178c071813509d6 0x199c332806305be 0xed424f80810cd6)) (q (w 0x1f72020c40b00a2 0x6c3c48037015e 0x1441da86c309d6 0x8400080410032) (w 0x2243ed40198066 0x9400c81088037 0x6601680230016 0x198c02e80310bdd))) (q (q (w 0x423d80170d6e 0x8c005802d0032 0x53c3c688888017 0x132404d81cd09b2) (w 0x2d416f840510fa 0x1a1c2e686ab04e6 0x17b400086ad0d5e 0x2c3598023008a)) (q (w 0x53403f4019802e 0x1b6c083821b0f22 0x1d1429e876b062a 0x14c26c84df0dca) (w 0x464205805105be 0x1aac00c86610076 0x1ab435786870b9a 0x5c00580230002)))) (q (q (q (w 0x1341b8805a8033 0x19d4084868d0cc2 0x1ab435985cd0032 0x11ec00580230002) (w 0x2e00b800b0d56 0xec013803f001d 0x52400a87048033 0x148c307401590ce)) (q (w 0x9c40e283170ade 0xaf400880028047 0x8c18b856f09b2 0x2b2001c0b5076e) (w 0xc18b84d90052 0x2c2ec4003876e 0x1400b802e8023 0xec013803c8047))) (q (q (w 0xa63698004804b 0x44017800102ad 0x14005866d0d6a 0x2c003802b002e) (w 0x52c05c85ca800f 0x170c2dd80010ba2 0x5c00285cf0b9a 0x4400a81588023)) (q (w 0x72008c017000e 0x16e400c813b0536 0x175c2e5802505be 0x173400080550ba2) (w 0x183200ec0070022 0x1401780030d1a 0xa843324003802e 0xbc08e80010006))))) (q (q (q (q (w 0x1400b808100a2 0x194000855a8007 0x1402880030cc2 0x804014872c8007) (w 0x14f429585690242 0x1384246840b096e 0x22ac05886b709be 0x1a343df812f025a)) (q (w 0x140178051016a 0x4006832f002e 0x1ab4346869c8053 0x72015c6610002) (w 0xa401740038006 0xac00280170102 0x740038003002a 0x3fc1f64003800a))) (q (q (w 0x1dac301800900be 0x20540e988b505be 0x1d14372885f0562 0xd1c270852b09b2) (w 0xbc06584df0a7a 0x1400b800b00a2 0x100c133801f0112 0xec01280350032)) (q (w 0x1a72004c0270002 0x182400086ad008e 0x1402a80510012 0x2e14d80188013) (w 0x1c00e80030012 0x1434685788007 0x400286f5002e 0x12401086b88013)))) (q (q (q (w 0x140008009001a 0x196434686788013 0x117c15b400d800a 0x340278021051e) (w 0x2601180090002 0x4356868d0025 0x1c00880090cc2 0xe2004c0050006)) (q (w 0x1b8a006c28901aa 0x19e416f801f0036 0x402880270c02 0x3a000c0050076) (w 0xec310800100b2 0x340354001804e 0x2c00086ab0cea 0x9c00e80130076))) (w 0x5c00380030012 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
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
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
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
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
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
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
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
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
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
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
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
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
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
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u107 := (R u124 (R u108 (R u106 Z2252 106) 108) 124)
  have u112 := (R u124 (R u108 (R u106 Z2261 106) 108) 124)
  have u76 := (R u124 (R u108 (R u106 Z2265 106) 108) 124)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2731390 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u121 Z1277 121),(R Z2645 u123 123),Z3966⟩,⟨(R u65 Z437 65),Z1582,(R u124 (R u108 Z3098 108) 124),Z4078⟩,⟨Z771,(R (R u36 Z1843 36) u44 44),Z3515,Z771⟩,⟨Z1016,(R (R Z2196 u41 41) u59 59),Z3824,Z1016⟩⟩,⟨⟨(R u65 Z68 65),(R (R Z1367 u25 25) u59 59),(R u37 (R u21 Z2716 21) 37),Z4003⟩,⟨(R u106 Z505 106),Z1601,Z3231,(R Z4126 u107 107)⟩,⟨Z896,(R u37 Z1910 37),Z3613,Z896⟩,⟨Z1076,(R u106 Z2362 106),Z3901,Z1076⟩⟩,⟨⟨Z141,(R Z1441 u76 76),Z2824,Z4034⟩,⟨Z567,(R u37 (R u1 Z1666 1) 37),Z3325,Z4149⟩,⟨(R Z934 u81 81),(R u101 Z1985 101),Z3660,(R Z934 u81 81)⟩,⟨(R u21 Z1144 21),Z2399,(R Z3923 u76 76),(R u21 Z1144 21)⟩⟩,⟨⟨(R Z298 u69 69),Z1516,(R u120 Z2897 120),(R Z4056 u112 112)⟩,⟨Z671,(R u36 Z1774 36),Z3437,Z671⟩,⟨Z979,(R (R Z2059 u100 100) u112 112),Z3759,Z979⟩,⟨Z1216,(R Z2588 u122 122),Z3944,Z1216⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z1309 u25 25) u28 28),(R u36 Z2657 36),(R Z3972 u112 112)⟩,⟨Z459,Z1586,(R u121 Z3138 121),(R Z4086 u112 112)⟩,⟨Z776,(R u101 Z1890 101),Z3524,Z776⟩,⟨Z1023,(R u101 Z2317 101),Z3861,Z1023⟩⟩,⟨⟨(R u1 Z89 1),(R Z1390 u123 123),(R u101 (R u85 Z2746 85) 101),Z4018⟩,⟨Z516,Z1606,(R (R Z3236 u59 59) u64 64),(R Z4132 u107 107)⟩,⟨Z908,(R u101 Z1936 101),Z3617,Z908⟩,⟨(R u21 Z1085 21),Z2375,Z3905,(R u21 Z1085 21)⟩⟩,⟨⟨(R u36 Z156 36),(R u85 Z1488 85),(R u120 Z2838 120),(R Z4040 u107 107)⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R u101 (R u65 Z1703 65) 101),Z3335,Z4159⟩,⟨Z944,(R u101 Z1995 101),Z3666,Z944⟩,⟨(R u85 Z1168 85),(R (R Z2429 u107 107) u112 112),(R Z3927 u76 76),(R u85 Z1168 85)⟩⟩,⟨⟨Z334,Z1554,(R (R u120 Z2910 120) u128 128),Z4060⟩,⟨Z701,Z1810,Z3460,Z701⟩,⟨(R Z984 u81 81),(R u108 (R u106 Z2144 106) 108),Z3764,(R Z984 u81 81)⟩,⟨Z1222,Z2594,Z3948,Z1222⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z1339 u94 94) u122 122),(R u124 (R u120 Z2678 120) 124),Z3979⟩,⟨Z471,Z1591,Z3158,Z4090⟩,⟨Z817,(R u101 Z1896 101),Z3564,Z817⟩,⟨Z1041,Z2329,Z3875,Z1041⟩⟩,⟨⟨(R u1 Z104 1),Z1421,(R u120 Z2792 120),(R Z4024 u107 107)⟩,⟨Z520,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R Z3262 u123 123) u128 128),(R Z4136 u112 112)⟩,⟨Z924,Z1957,Z3632,Z924⟩,⟨(R u85 Z1109 85),Z2385,Z3911,(R u85 Z1109 85)⟩⟩,⟨⟨(R u36 Z161 36),Z1501,(R u120 Z2842 120),Z4044⟩,⟨Z647,(R u36 Z1728 36),Z3384,Z647⟩,⟨Z956,Z2009,Z3719,Z956⟩,⟨Z1182,(R (R (R Z2460 u16 16) u44 44) u64 64),(R Z3933 u76 76),Z1182⟩⟩,⟨⟨Z400,Z1559,(R u121 Z2941 121),Z4066⟩,⟨(R Z722 u94 94),(R (R Z1815 u100 100) u107 107),Z3500,(R Z722 u94 94)⟩,⟨Z989,(R u108 (R u106 Z2156 106) 108),Z3787,Z989⟩,⟨(R u120 Z1226 120),(R (R Z2618 u49 49) u59 59),Z3954,(R u120 Z1226 120)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z1363 u25 25) u28 28) u59 59),(R u120 Z2686 120),Z3985⟩,⟨(R u106 Z495 106),Z1597,(R (R (R Z3207 u94 94) u122 122) u128 128),Z4101⟩,⟨(R u21 (R u1 Z842 1) 21),Z1905,Z3577,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u85 Z1064 85),Z2344,Z3885,(R u85 Z1064 85)⟩⟩,⟨⟨(R u65 Z128 65),Z1431,Z2796,Z4028⟩,⟨Z531,(R (R Z1655 u94 94) u128 128),Z3319,Z4143⟩,⟨(R Z930 u81 81),(R u37 Z1969 37),Z3653,(R Z930 u81 81)⟩,⟨(R u21 Z1132 21),Z2390,(R Z3918 u76 76),(R u21 Z1132 21)⟩⟩,⟨⟨Z284,Z1512,Z2858,Z4050⟩,⟨Z656,(R Z1761 u100 100),Z3432,Z656⟩,⟨Z967,Z2026,Z3742,Z967⟩,⟨Z1196,(R Z2564 u49 49),(R Z3939 u76 76),Z1196⟩⟩,⟨⟨Z404,Z1563,(R (R (R u121 Z2945 121) u122 122) u123 123),Z4072⟩,⟨(R Z749 u16 16),(R u36 Z1837 36),Z3508,(R Z749 u16 16)⟩,⟨(R Z1011 u28 28),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3816,(R Z1011 u28 28)⟩,⟨(R u121 Z1265 121),Z2639,Z3960,(R u121 Z1265 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z1282 u81 81),Z2647,Z3967⟩,⟨(R u65 Z449 65),Z1583,(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128),(R Z4083 u107 107)⟩,⟨Z773,(R (R u36 Z1844 36) u44 44),Z3519,Z773⟩,⟨Z1017,Z2276,Z3825,Z1017⟩⟩,⟨⟨(R u65 Z69 65),Z1372,(R u101 (R u85 Z2736 85) 101),Z4013⟩,⟨Z512,Z1602,(R (R (R Z3232 u59 59) u61 61) u64 64),(R Z4127 u107 107)⟩,⟨Z897,(R u37 Z1913 37),Z3614,Z897⟩,⟨(R u21 Z1077 21),(R u106 Z2372 106),Z3902,(R u21 Z1077 21)⟩⟩,⟨⟨Z149,Z1447,(R Z2829 u56 56),Z4035⟩,⟨(R (R Z587 u16 16) u44 44),(R u37 (R u1 Z1672 1) 37),Z3327,Z4152⟩,⟨Z936,(R u101 Z1986 101),Z3661,Z936⟩,⟨(R u85 Z1156 85),Z2401,(R Z3924 u76 76),(R u85 Z1156 85)⟩⟩,⟨⟨(R Z323 u5 5),Z1519,(R (R u120 Z2906 120) u128 128),Z4057⟩,⟨Z690,Z1782,Z3439,Z690⟩,⟨Z980,(R u121 (R u106 Z2096 106) 121),Z3760,Z980⟩,⟨(R u120 Z1217 120),(R Z2589 u122 122),Z3945,(R u120 Z1217 120)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z1336 u94 94) u122 122),(R u36 Z2663 36),Z3973⟩,⟨Z460,Z1587,(R u121 Z3143 121),Z4087⟩,⟨Z805,(R u101 Z1891 101),Z3525,Z805⟩,⟨Z1026,(R u101 Z2320 101),Z3866,Z1026⟩⟩,⟨⟨(R u1 Z91 1),(R Z1391 u123 123),(R Z2777 u56 56),Z4019⟩,⟨Z517,Z1608,(R (R Z3258 u123 123) u128 128),(R Z4133 u112 112)⟩,⟨Z920,(R u101 Z1937 101),Z3618,Z920⟩,⟨(R u85 Z1103 85),(R Z2379 u112 112),(R Z3908 u107 107),(R u85 Z1103 85)⟩⟩,⟨⟨Z158,(R u85 Z1490 85),(R u120 Z2839 120),(R Z4041 u112 112)⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R u101 (R u65 Z1704 65) 101),Z3337,Z4160⟩,⟨Z945,(R u101 Z1996 101),Z3668,Z945⟩,⟨(R u85 Z1169 85),(R (R Z2430 u107 107) u112 112),(R (R Z3930 u76 76) u107 107),(R u85 Z1169 85)⟩⟩,⟨⟨Z335,Z1556,(R (R u120 Z2911 120) u128 128),Z4063⟩,⟨(R Z718 u94 94),(R (R Z1812 u100 100) u107 107),Z3465,(R Z718 u94 94)⟩,⟨(R Z985 u81 81),(R u108 (R u106 Z2145 106) 108),Z3776,(R Z985 u81 81)⟩,⟨(R u120 Z1223 120),Z2613,(R Z3951 u107 107),(R u120 Z1223 120)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z1340 u94 94) u122 122),(R u120 Z2680 120),Z3980⟩,⟨Z473,Z1592,(R (R Z3182 u61 61) u64 64),Z4092⟩,⟨(R (R Z825 u76 76) u112 112),(R u101 Z1898 101),Z3570,(R (R Z825 u76 76) u112 112)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2332,Z3880,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R u65 Z116 65),(R u124 Z1424 124),(R u120 Z2793 120),(R Z4025 u112 112)⟩,⟨Z521,(R (R (R Z1632 u16 16) u28 28) u64 64),(R Z3263 u123 123),(R Z4139 u112 112)⟩,⟨Z925,Z1958,Z3641,Z925⟩,⟨Z1129,Z2387,Z3913,Z1129⟩⟩,⟨⟨Z173,Z1503,Z2849,Z4045⟩,⟨Z648,(R Z1737 u42 42),Z3388,Z648⟩,⟨Z957,Z2011,Z3721,Z957⟩,⟨Z1187,(R (R (R Z2461 u16 16) u44 44) u64 64),(R Z3934 u76 76),Z1187⟩⟩,⟨⟨Z401,Z1560,(R u121 Z2942 121),(R Z4069 u107 107)⟩,⟨(R Z723 u94 94),(R u36 Z1824 36),Z3501,(R Z723 u94 94)⟩,⟨Z990,(R u108 (R u106 Z2158 106) 108),Z3789,Z990⟩,⟨(R u120 Z1227 120),(R (R Z2620 u49 49) u59 59),Z3955,(R u120 Z1227 120)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z1364 u25 25) u28 28) u59 59),(R u124 Z2688 124),(R Z3997 u107 107)⟩,⟨Z502,Z1598,(R (R Z3209 u94 94) u122 122),Z4102⟩,⟨Z883,(R u37 Z1906 37),Z3578,Z883⟩,⟨(R u85 Z1066 85),Z2345,Z3886,(R u85 Z1066 85)⟩⟩,⟨⟨(R u65 Z129 65),(R u124 Z1433 124),Z2797,Z4029⟩,⟨Z550,(R (R Z1656 u94 94) u128 128),Z3321,Z4146⟩,⟨(R Z931 u81 81),(R u37 Z1970 37),Z3654,(R Z931 u81 81)⟩,⟨(R u21 Z1133 21),Z2392,(R Z3919 u76 76),(R u21 Z1133 21)⟩⟩,⟨⟨Z287,Z1513,(R u120 Z2886 120),Z4051⟩,⟨(R Z666 u69 69),Z1765,Z3433,(R Z666 u69 69)⟩,⟨Z969,(R u36 Z2029 36),Z3746,Z969⟩,⟨Z1199,Z2577,Z3940,Z1199⟩⟩,⟨⟨Z405,Z1570,(R u58 (R u57 Z2951 57) 58),Z4073⟩,⟨Z753,(R (R u36 Z1839 36) u44 44),Z3510,Z753⟩,⟨(R Z1013 u28 28),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3820,(R Z1013 u28 28)⟩,⟨(R u121 Z1268 121),(R Z2641 u123 123),Z3963,(R u121 Z1268 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1288,(R u36 Z2650 36),Z3968⟩,⟨(R u65 Z450 65),Z1584,(R u121 Z3132 121),(R Z4084 u107 107)⟩,⟨Z774,(R u37 (R Z1888 u5 5) 37),Z3521,Z774⟩,⟨Z1020,(R u101 Z2304 101),Z3830,Z1020⟩⟩,⟨⟨(R u65 Z71 65),Z1375,(R u101 (R u85 Z2742 85) 101),Z4015⟩,⟨Z513,Z1603,(R (R (R Z3233 u59 59) u61 61) u64 64),(R Z4128 u107 107)⟩,⟨Z898,(R u101 Z1932 101),Z3615,Z898⟩,⟨(R u21 Z1078 21),(R u106 Z2373 106),Z3903,(R u21 Z1078 21)⟩⟩,⟨⟨(R u36 Z150 36),(R u85 Z1484 85),(R Z2830 u56 56),Z4036⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),(R u101 (R u65 Z1692 65) 101),Z3328,Z4153⟩,⟨Z941,(R u101 Z1987 101),Z3663,Z941⟩,⟨(R u85 Z1157 85),Z2424,(R Z3925 u76 76),(R u85 Z1157 85)⟩⟩,⟨⟨Z331,Z1525,(R (R u120 Z2907 120) u128 128),Z4058⟩,⟨(R Z694 u16 16),Z1785,Z3451,(R Z694 u16 16)⟩,⟨Z982,(R u121 (R u106 Z2100 106) 121),Z3762,Z982⟩,⟨(R u120 Z1218 120),(R Z2591 u122 122),Z3946,(R u120 Z1218 120)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1337 u94 94) u122 122),(R u120 Z2674 120),Z3974⟩,⟨Z462,Z1588,(R u121 Z3144 121),Z4088⟩,⟨Z806,(R u101 Z1892 101),Z3550,Z806⟩,⟨Z1038,(R u101 Z2322 101),Z3868,Z1038⟩⟩,⟨⟨(R u1 Z100 1),(R Z1392 u123 123),(R u120 Z2790 120),Z4020⟩,⟨Z518,(R (R Z1628 u28 28) u64 64),(R (R Z3259 u123 123) u128 128),(R Z4134 u112 112)⟩,⟨Z922,(R u101 Z1938 101),Z3619,Z922⟩,⟨(R u85 Z1106 85),Z2382,(R Z3909 u112 112),(R u85 Z1106 85)⟩⟩,⟨⟨(R u36 Z159 36),(R u85 Z1493 85),(R u120 Z2840 120),Z4042⟩,⟨Z618,Z1712,Z3339,Z4161⟩,⟨Z946,(R u101 Z1997 101),Z3670,Z946⟩,⟨(R u85 Z1170 85),Z2437,(R (R Z3931 u76 76) u112 112),(R u85 Z1170 85)⟩⟩,⟨⟨Z344,Z1557,(R u121 Z2939 121),Z4064⟩,⟨(R Z720 u94 94),(R (R Z1813 u100 100) u107 107),Z3467,(R Z720 u94 94)⟩,⟨(R Z986 u81 81),(R u108 (R u106 Z2147 106) 108),Z3783,(R Z986 u81 81)⟩,⟨(R u120 Z1224 120),(R (R Z2615 u49 49) u59 59),(R Z3952 u112 112),(R u120 Z1224 120)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1341,(R u124 Z2682 124),Z3981⟩,⟨(R Z484 u42 42),Z1595,(R (R Z3205 u122 122) u128 128),Z4099⟩,⟨(R (R Z826 u76 76) u112 112),(R u101 Z1901 101),Z3572,(R (R Z826 u76 76) u112 112)⟩,⟨(R u85 Z1060 85),Z2333,Z3881,(R u85 Z1060 85)⟩⟩,⟨⟨(R u65 Z118 65),(R u124 Z1427 124),(R u120 Z2794 120),Z4026⟩,⟨Z522,Z1637,Z3317,(R Z4140 u112 112)⟩,⟨Z927,(R u37 Z1959 37),Z3645,Z927⟩,⟨(R u21 Z1130 21),Z2388,Z3916,(R u21 Z1130 21)⟩⟩,⟨⟨Z179,Z1504,Z2850,Z4048⟩,⟨Z650,(R u106 Z1755 106),Z3390,Z650⟩,⟨Z959,(R u36 Z2016 36),Z3722,Z959⟩,⟨Z1190,(R u121 Z2516 121),(R Z3935 u76 76),Z1190⟩⟩,⟨⟨Z402,Z1561,(R u121 Z2943 121),(R Z4070 u112 112)⟩,⟨(R Z746 u16 16),(R u36 Z1825 36),Z3505,(R Z746 u16 16)⟩,⟨Z1001,(R (R u106 Z2168 106) u122 122),Z3791,Z1001⟩,⟨(R u120 Z1228 120),Z2630,Z3956,(R u120 Z1228 120)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z1365 u25 25) u28 28) u59 59),(R u124 (R u120 Z2691 120) 124),(R Z3999 u112 112)⟩,⟨(R u106 Z503 106),Z1599,(R (R (R Z3210 u94 94) u122 122) u128 128),(R (R Z4124 u107 107) u112 112)⟩,⟨Z894,(R u37 Z1907 37),Z3579,Z894⟩,⟨(R u85 Z1068 85),(R Z2354 u42 42),(R Z3895 u76 76),(R u85 Z1068 85)⟩⟩,⟨⟨(R u65 Z130 65),(R u124 Z1435 124),Z2806,Z4032⟩,⟨Z555,(R (R Z1658 u94 94) u128 128),Z3322,Z4147⟩,⟨(R Z932 u81 81),(R u37 Z1972 37),Z3656,(R Z932 u81 81)⟩,⟨(R u21 Z1140 21),Z2394,(R Z3920 u76 76),(R u21 Z1140 21)⟩⟩,⟨⟨Z288,Z1514,(R u120 Z2889 120),Z4052⟩,⟨(R Z669 u69 69),(R u36 Z1770 36),Z3434,(R Z669 u69 69)⟩,⟨Z970,(R u120 Z2047 120),Z3756,Z970⟩,⟨(R Z1205 u56 56),Z2583,Z3941,(R Z1205 u56 56)⟩⟩,⟨⟨(R u1 Z408 1),Z1572,(R u58 (R u57 Z2953 57) 58),Z4074⟩,⟨Z763,(R (R u36 Z1840 36) u44 44),Z3512,Z763⟩,⟨(R Z1014 u28 28),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3821,(R Z1014 u28 28)⟩,⟨(R u121 Z1271 121),(R Z2642 u123 123),Z3964,(R u121 Z1271 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1305,Z2651,(R Z3971 u107 107)⟩,⟨Z455,Z1585,(R u121 Z3137 121),(R Z4085 u112 112)⟩,⟨Z775,(R u101 Z1889 101),Z3522,Z775⟩,⟨Z1022,(R u101 Z2311 101),Z3854,Z1022⟩⟩,⟨⟨Z88,(R Z1389 u123 123),(R u101 (R u85 Z2745 85) 101),Z4017⟩,⟨Z515,Z1604,(R (R (R Z3234 u59 59) u61 61) u64 64),(R Z4131 u107 107)⟩,⟨Z899,(R u101 Z1934 101),Z3616,Z899⟩,⟨(R u21 Z1080 21),(R u106 Z2374 106),Z3904,(R u21 Z1080 21)⟩⟩,⟨⟨Z155,(R u85 Z1487 85),(R u120 Z2837 120),Z4037⟩,⟨(R (R Z589 u28 28) u44 44),(R u101 (R u65 Z1698 65) 101),Z3333,Z4158⟩,⟨Z943,(R u101 Z1988 101),Z3665,Z943⟩,⟨(R u85 Z1166 85),Z2428,(R Z3926 u76 76),(R u85 Z1166 85)⟩⟩,⟨⟨Z332,Z1553,(R (R u120 Z2909 120) u128 128),Z4059⟩,⟨(R Z697 u16 16),Z1791,Z3452,(R Z697 u16 16)⟩,⟨(R Z983 u81 81),(R u121 Z2109 121),Z3763,(R Z983 u81 81)⟩,⟨(R u120 Z1221 120),(R Z2593 u122 122),Z3947,(R u120 Z1221 120)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R Z1338 u122 122),(R u124 Z2675 124),Z3976⟩,⟨Z470,Z1589,(R u121 Z3150 121),Z4089⟩,⟨Z811,(R u101 Z1894 101),Z3563,Z811⟩,⟨Z1040,Z2325,Z3874,Z1040⟩⟩,⟨⟨(R u1 Z102 1),(R Z1393 u123 123),(R u120 Z2791 120),Z4021⟩,⟨Z519,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R Z3260 u123 123) u128 128),(R Z4135 u112 112)⟩,⟨Z923,(R u101 Z1939 101),Z3620,Z923⟩,⟨(R u85 Z1108 85),Z2383,Z3910,(R u85 Z1108 85)⟩⟩,⟨⟨(R u36 Z160 36),(R Z1496 u94 94),(R u120 Z2841 120),Z4043⟩,⟨Z645,(R u36 Z1724 36),Z3341,Z4167⟩,⟨Z954,(R u101 Z1998 101),Z3716,Z954⟩,⟨Z1180,(R (R (R Z2458 u16 16) u44 44) u64 64),(R Z3932 u76 76),Z1180⟩⟩,⟨⟨Z372,Z1558,(R u121 Z2940 121),Z4065⟩,⟨(R Z721 u94 94),(R Z1814 u100 100),Z3488,(R Z721 u94 94)⟩,⟨(R Z988 u81 81),(R u108 (R u106 Z2154 106) 108),Z3784,(R Z988 u81 81)⟩,⟨Z1225,(R (R Z2616 u49 49) u59 59),Z3953,Z1225⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1358,(R u124 (R u120 Z2684 120) 124),Z3983⟩,⟨(R u106 Z492 106),Z1596,(R (R (R Z3206 u94 94) u122 122) u128 128),Z4100⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 (R Z1904 u69 69) 101),Z3575,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u85 Z1062 85),Z2343,Z3883,(R u85 Z1062 85)⟩⟩,⟨⟨(R u65 Z127 65),(R u124 Z1429 124),(R u120 Z2795 120),Z4027⟩,⟨Z528,(R (R Z1654 u94 94) u128 128),Z3318,Z4141⟩,⟨Z929,(R u37 Z1961 37),Z3652,Z929⟩,⟨(R u21 Z1131 21),Z2389,Z3917,(R u21 Z1131 21)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z1511,Z2851,Z4049⟩,⟨Z651,(R u106 Z1758 106),Z3417,Z651⟩,⟨Z962,(R u36 Z2022 36),Z3724,Z962⟩,⟨Z1193,Z2541,(R Z3938 u76 76),Z1193⟩⟩,⟨⟨Z403,Z1562,(R u121 Z2944 121),Z4071⟩,⟨(R Z747 u16 16),(R u36 Z1828 36),Z3506,(R Z747 u16 16)⟩,⟨(R Z1010 u28 28),Z2188,Z3792,(R Z1010 u28 28)⟩,⟨Z1229,Z2636,Z3959,Z1229⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z1366 u28 28) u59 59),(R u37 (R u21 Z2710 21) 37),Z4001⟩,⟨(R u106 Z504 106),Z1600,Z3211,(R Z4125 u107 107)⟩,⟨Z895,(R u37 Z1909 37),Z3602,Z895⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u106 Z2361 106),Z3900,(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩⟩,⟨⟨Z139,(R u124 Z1438 124),Z2823,Z4033⟩,⟨(R (R Z560 u76 76) u107 107),Z1659,Z3323,Z4148⟩,⟨(R Z933 u81 81),(R u37 Z1974 37),Z3658,(R Z933 u81 81)⟩,⟨(R u21 Z1142 21),Z2395,(R Z3922 u76 76),(R u21 Z1142 21)⟩⟩,⟨⟨Z293,Z1515,(R u120 Z2892 120),(R Z4055 u107 107)⟩,⟨(R Z670 u69 69),(R u36 Z1773 36),Z3436,(R Z670 u69 69)⟩,⟨Z971,(R u120 Z2053 120),Z3758,Z971⟩,⟨(R u120 Z1215 120),Z2586,Z3943,(R u120 Z1215 120)⟩⟩,⟨⟨(R u1 Z411 1),Z1580,(R u58 (R u57 Z2955 57) 58),Z4077⟩,⟨Z765,(R (R u36 Z1842 36) u44 44),Z3514,Z765⟩,⟨(R Z1015 u28 28),(R (R Z2195 u44 44) u59 59),Z3823,(R Z1015 u28 28)⟩,⟨(R u121 Z1274 121),(R Z2644 u123 123),Z3965,(R u121 Z1274 121)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
