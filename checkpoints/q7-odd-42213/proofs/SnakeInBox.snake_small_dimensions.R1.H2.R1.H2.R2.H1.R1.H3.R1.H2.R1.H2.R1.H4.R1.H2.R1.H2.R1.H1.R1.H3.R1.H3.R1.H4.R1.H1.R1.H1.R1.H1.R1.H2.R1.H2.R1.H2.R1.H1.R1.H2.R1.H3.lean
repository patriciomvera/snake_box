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
private def s2733475 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13087719478) (lf 57349) (lf 57349)) (lf 30239321546759) (lf 12175328519692063703106) (lf 16846119099)) (node (node (lf 92919001391241) (lf 16912449643) (lf 92919001391241) (lf 92919001391241)) (lf 7449485359) (lf 1761367) (lf 3506473)) (node (lf 12147990677) (lf 101717107974313) (lf 140202833862863) (lf 3211631)) (node (lf 1279072873654468620) (lf 140200686117039) (lf 909419) (lf 13087506460))) (node (node (node (lf 4630683653) (lf 15772155968) (lf 4630683653) (lf 4630683653)) (lf 819750800968704134) (lf 14832771277) (lf 140203706269886)) (node (lf 9961593105863934074886) (lf 35737416622097) (lf 6376104027) (lf 3506487)) (node (lf 84023517546408279781031942) (lf 1532083) (lf 193520556818524) (lf 3391869)) (node (lf 122606218076311) (lf 175926223028272) (lf 9298226494919463764140) (lf 123155906297886))) (node (node (node (lf 4764852231) (lf 16912449603) (lf 4764852231) (lf 4764852231)) (lf 128105521160329) (lf 14966989007) (lf 3211535)) (node (lf 6493974569610265067656) (lf 11879686289) (lf 139103322218715) (lf 3424585)) (node (lf 118209782145159) (lf 16980123821) (lf 1062977070777794724) (lf 9664225296)) (node (lf 88521223381137) (lf 5167947781) (lf 16040960233) (lf 983075))) (node (node (node (lf 1677795335) (lf 15033368672) (lf 1677795335) (lf 1677795335)) (lf 3288703013) (lf 123709085573265) (lf 3375389)) (node (lf 29139004497941) (lf 12148056213) (lf 53332690034775) (lf 3277149)) (node (lf 1269787) (lf 69823350956087) (lf 66527500755045) (lf 10201096216)) (node (lf 55528088969221) (lf 118211393151111) (lf 1859763) (lf 139649252048936)))) (node (node (node (node (lf 1597573) (lf 126456051843126) (lf 1597573) (lf 1597573)) (lf 88858040197222780681601030) (lf 1695939) (lf 16980599021)) (node (node (lf 1155085) (lf 16912449656) (lf 1155085) (lf 1155085)) (lf 11879702695) (lf 188022327394326) (lf 3244331)) (node (lf 17044108140563) (lf 101717107875993) (lf 122610245099679) (lf 3482023)) (node (lf 10537361549) (lf 140200551866527) (lf 2056427) (lf 126454307012636))) (node (node (node (lf 11074084997) (lf 14362001475) (lf 11074084997) (lf 11074084997)) (lf 26940786663433) (lf 13758931085) (lf 3195139)) (node (lf 113809185431687) (lf 11215841098488869093392) (lf 16846119067) (lf 3408193)) (node (lf 87421443301511) (lf 12550824091) (lf 1013431976714698912) (lf 3383707)) (node (lf 8191210140627843104918) (lf 12953526449) (lf 13503516619794991923246) (lf 10604183582))) (node (node (node (lf 10134560903) (lf 123159664394326) (lf 10134560903) (lf 10134560903)) (lf 8560118005452542083208) (lf 16040714439) (lf 3522833)) (node (lf 7674638256168252850312) (lf 12953460881) (lf 15101305037) (lf 3162443)) (node (lf 13745439023113) (lf 16980025501) (lf 61029808136231) (lf 125353990062096)) (node (lf 106113677861009) (lf 13758931077) (lf 15906709681) (lf 100066832859176))) (node (node (node (lf 1677795333) (lf 15301697636) (lf 1677795333) (lf 1677795333)) (lf 1450157) (lf 14027432081) (lf 3490079)) (node (lf 99516071190675) (lf 170428463505446) (lf 69825498701911) (lf 3375457)) (node (lf 102815008792731) (lf 69823216705591) (lf 66527500754985) (lf 125354526933016)) (node (lf 125905692598437) (lf 963883583311200390) (lf 991333) (lf 13087703092)))) (node (node (node (node (lf 106662426886276) (lf 139650191573046) (lf 106662426886276) (lf 106662426886276)) (lf 127005338443943) (lf 1053962173398220994) (lf 69826438225983)) (node (lf 95118293082253) (lf 11745419407) (lf 14430036119) (lf 3309873)) (node (lf 30238650343447) (lf 106115288604825) (lf 140202699579551) (lf 3424633)) (node (lf 8117288054694580748428) (lf 140200551768223) (lf 15906676941) (lf 10603487262))) (node (node (node (lf 13221601413) (lf 15301640259) (lf 13221601413) (lf 13221601413)) (lf 10920940888539839889416) (lf 1695823) (lf 3293443)) (node (lf 96217938911367) (lf 11879702697) (lf 53332555816989) (lf 3522881)) (node (lf 118207768879239) (lf 16980123835) (lf 125909316706469) (lf 83572547584016)) (node (lf 88521357631641) (lf 565315) (lf 16040911023) (lf 12080021539))) (node (node (node (lf 13355835527) (lf 15772336214) (lf 13355835527) (lf 13355835527)) (lf 1433773) (lf 8781650092566125265038) (lf 3375385)) (node (lf 1812111379) (lf 12550856883) (lf 123709890863261) (lf 3293515)) (node (lf 153933305774088) (lf 1135012671697289372) (lf 13208364209916567142438) (lf 139647641436176)) (node (lf 8264866511433774596240) (lf 5839118407) (lf 1071986469257216176) (lf 117659019165736))) (node (node (node (lf 2751602697) (lf 139653278580836) (lf 2751602697) (lf 2751602697)) (lf 15906218149) (lf 1794259) (lf 3326245)) (node (lf 12147925139) (lf 105015777091735) (lf 69825498701855) (lf 3514795)) (node (lf 120407194820755) (lf 69823216607263) (lf 7047258153) (lf 10201530392)) (node (lf 99517413499013) (lf 7047094343) (lf 827445) (lf 126455917625396)))) (node (node (node (node (lf 4630585349) (lf 123158187999296) (lf 4630585349) (lf 4630585349)) (lf 100617059360903) (lf 7315529805) (lf 1720444884026638398)) (node (lf 774704907479523460) (lf 16040452239) (lf 1761433) (lf 3522869)) (node (lf 47832447000599) (lf 864792845495894168) (lf 1843297) (lf 3539321)) (node (lf 10551960982613777399830) (lf 175926223028272) (lf 15906480301) (lf 105563719991326))) (node (node (node (lf 1105927) (lf 1925187) (lf 1105927) (lf 1105927)) (lf 101716168335525) (lf 6375989319) (lf 3482023)) (node (lf 10035389073414974177288) (lf 106114751766697) (lf 68725987057693) (lf 3293509)) (node (lf 118209782145171) (lf 12953493677) (lf 1062977070778040516) (lf 92368640737296)) (node (lf 106113677910169) (lf 1728707) (lf 140203773452495) (lf 14362001443))) (node (node (node (lf 7305658333200028598407) (lf 125359358771296) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1925295) (lf 5436448785) (lf 3490073)) (node (lf 1220629) (lf 169328347742228) (lf 16980353181) (lf 3424599)) (node (lf 10805780617) (lf 35738356244511) (lf 1044962122311188646) (lf 92369177608216)) (node (lf 319523) (lf 6912794631) (lf 2056419) (lf 11275165736))) (node (node (node (lf 92919001325703) (lf 138553901154406) (lf 92919001325703) (lf 92919001325703)) (lf 1433647) (lf 1728709) (lf 3375401)) (node (lf 99516071190661) (lf 828762948696850582) (lf 105785658223678075989245982) (lf 3457383)) (node (lf 981886983818403986) (lf 106115691372719) (lf 15638257833) (lf 92369446043676)) (node (lf 1026915284316102788) (lf 1477224662940811272) (lf 16980599003) (lf 138550545711156))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 117659958689846) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 56628540153895) (lf 1695949) (lf 9372081034554964132026)) (node (node (lf 684626317392527492) (lf 16913358972) (lf 684626317392527492) (lf 684626317392527492)) (lf 7449468967) (lf 52232641372183) (lf 3522857)) (node (lf 12147925125) (lf 101717107974297) (lf 123710025097375) (lf 3244399)) (node (lf 1279072873654419468) (lf 140200686117023) (lf 1941739) (lf 117658213859356))) (node (node (node (lf 4630814725) (lf 12885884992) (lf 4630814725) (lf 4630814725)) (lf 1035923583082487942) (lf 15906513101) (lf 1148555359906676926)) (node (lf 9961593105864873598982) (lf 35737416605737) (lf 16846135515) (lf 3522871)) (node (lf 87421443301523) (lf 1532059) (lf 193520556818512) (lf 3416479)) (node (lf 122606218043535) (lf 21475369008) (lf 1957999) (lf 125354929586206))) (node (node (node (lf 2617434119) (lf 16913031292) (lf 2617434119) (lf 2617434119)) (lf 6789194545579406164104) (lf 16040730831) (lf 3293455)) (node (lf 7674566190327676371080) (lf 106114751733905) (lf 16980353243) (lf 3457353)) (node (lf 7895918115861830975622) (lf 16980123805) (lf 1892455) (lf 13087408144)) (node (lf 106113677893777) (lf 6778560517) (lf 16040960209) (lf 16912449571))) (node (node (node (lf 2751537159) (lf 138553498501216) (lf 2751537159) (lf 2751537159)) (lf 3288702989) (lf 14027448465) (lf 3391773)) (node (lf 29138736029701) (lf 828761849185206420) (lf 69825498701915) (lf 3293533)) (node (lf 32437673631771) (lf 35738356146207) (lf 7047274597) (lf 13087473688)) (node (lf 88255274414894044026257412) (lf 127007486173319) (lf 1728691) (lf 100067638165556)))) (node (node (node (node (lf 1204359) (lf 12214689846) (lf 1204359) (lf 1204359)) (lf 88859811084653856798556166) (lf 1794255) (lf 16980484317)) (node (node (lf 42333143965709) (lf 17046683768) (lf 42333143965709) (lf 42333143965709)) (lf 12819243183) (lf 1540282755446259734) (lf 3309867)) (node (lf 30238247673875) (lf 106115288703145) (lf 140202699612319) (lf 3309941)) (node (lf 14832378013) (lf 105015642808479) (lf 1941613) (lf 10469965852))) (node (node (node (lf 13221568645) (lf 14362894422) (lf 13221568645) (lf 13221568645)) (lf 57727112241161) (lf 14832738445) (lf 3227907)) (node (lf 96217938927759) (lf 11215908654132681342992) (lf 9224371956933029675162) (lf 3440961)) (node (lf 100615985504407) (lf 16845856923) (lf 15504023779) (lf 3441023)) (node (lf 8191210140627843104910) (lf 12953460897) (lf 13503584176538449985582) (lf 138549069316126))) (node (node (node (lf 11208302727) (lf 125358687682646) (lf 11208302727) (lf 11208302727)) (lf 8560118009301034123400) (lf 13893165199) (lf 3227925)) (node (lf 7674638256168252833928) (lf 12282405043) (lf 16980386013) (lf 3195211)) (node (lf 153933305790484) (lf 16979959965) (lf 1612349146718330950) (lf 15771762704)) (node (lf 123708011454617) (lf 15369543813) (lf 15906513073) (lf 105564391079976))) (node (node (node (lf 2751537157) (lf 15772450916) (lf 2751537157) (lf 2751537157)) (lf 11879686285) (lf 15101206673) (lf 3522847)) (node (lf 10268876947) (lf 170428463505430) (lf 53332690001951) (lf 3408225)) (node (lf 120407194837147) (lf 69823216705567) (lf 7047274537) (lf 126454038577176)) (node (lf 99517145063557) (lf 1035941177349128326) (lf 991285) (lf 117659824472116)))) (node (node (node (node (lf 1089541) (lf 12885450816) (lf 1089541) (lf 1089541)) (lf 100616656707719) (lf 1679437) (lf 210015244632158)) (node (lf 112710479126669) (lf 16040452263) (lf 122609976533143) (lf 3391797)) (node (lf 47830836387863) (lf 864792845495992488) (lf 140202699514015) (lf 3449251)) (node (lf 1302559) (lf 7084410014100092207262) (lf 15906676909) (lf 92369580261406))) (node (node (node (lf 11074183301) (lf 15302418532) (lf 11074183301) (lf 11074183301)) (lf 10920940892388331929608) (lf 5436465223) (lf 3326211)) (node (lf 113811198828687) (lf 106114751783057) (lf 68725718605853) (lf 3547567)) (node (lf 118209782161559) (lf 12550840477) (lf 130307766132901) (lf 85771570872336)) (node (lf 88521357631633) (lf 581699) (lf 17114718415) (lf 12214255651))) (node (node (node (lf 11208417415) (lf 14362280022) (lf 11208417415) (lf 11208417415)) (lf 1532077) (lf 1712209) (lf 3408153)) (node (lf 1812127763) (lf 12282388627) (lf 139103322218653) (lf 3342667)) (node (lf 10805780631) (lf 1135009372759752860) (lf 131407143297191) (lf 85772107743256)) (node (lf 8265006124671624773784) (lf 6912860231) (lf 130857723101360) (lf 123156577386536))) (node (node (node (lf 2751668233) (lf 15435915366) (lf 2751668233) (lf 2751668233)) (lf 1417357) (lf 1728659) (lf 3211559)) (node (lf 86321931657349) (lf 105015642742935) (lf 69825364451415) (lf 3539297)) (node (lf 120409073901723) (lf 106115691405495) (lf 8121032745) (lf 138548666662936)) (node (lf 125906229502117) (lf 5436399625) (lf 1675407239156629556) (lf 12080472116)))) (node (node (node (node (lf 1409392645) (lf 125357211287616) (lf 1409392645) (lf 1409392645)) (lf 127005875364007) (lf 6241755205) (lf 140204511707358)) (node (lf 918828892453732493) (lf 8781505959783715618958) (lf 1843353) (lf 3359031)) (node (lf 47832446984211) (lf 864792845361676440) (lf 53332690051153) (lf 3187075)) (node (lf 10551960982613777367054) (lf 175926223028272) (lf 139104127590605) (lf 10603749406))) (node (node (node (lf 1543577607) (lf 1597547) (lf 1543577607) (lf 1543577607)) (lf 92919941079177) (lf 5302181903) (lf 3514795)) (node (lf 10035389090457605750796) (lf 97318390276241) (lf 68725718491165) (lf 3342661)) (node (lf 100615985488007) (lf 12953493661) (lf 1062977070778040484) (lf 98965710602256)) (node (lf 106113677910161) (lf 1859779) (lf 140203773452463) (lf 15301640227))) (node (node (node (lf 1122313) (lf 126458870415456) (lf 1122313) (lf 1122313)) (lf 1925307) (lf 6510223377) (lf 3522841)) (node (lf 15944596496403) (lf 12148170917) (lf 139103053652125) (lf 3473751)) (node (lf 12416458905) (lf 69823350956091) (lf 1071984270166769830) (lf 98966247473176)) (node (lf 1351717) (lf 56630687883271) (lf 2056403) (lf 15771959336))) (node (node (node (lf 84122371432581) (lf 139653412798566) (lf 84122371432581) (lf 84122371432581)) (lf 3288719399) (lf 1810629) (lf 3408169)) (node (lf 10268876933) (lf 855785096552431766) (lf 140202833862875) (lf 3539303)) (node (lf 1286173) (lf 106115691372703) (lf 15638241449) (lf 98966515908636)) (node (lf 1026919682631049348) (lf 1477237857080344584) (lf 16980598971) (lf 139650057355316))))) (node (node (node (node (node (lf 1106053) (lf 123157516910646) (lf 1106053) (lf 1106053)) (lf 56627600613383) (lf 1679555) (lf 2072701)) (node (node (lf 756683911430455428) (lf 17046683755) (lf 756683911430455428) (lf 756683911430455428)) (lf 4228243471) (lf 188022797295686) (lf 3162411)) (node (lf 6641530511650192507012) (lf 106115288719529) (lf 140202833862815) (lf 3285391)) (node (lf 88521223397525) (lf 105015911309471) (lf 1958123) (lf 123155772080156))) (node (node (node (lf 9463472261) (lf 138551351017536) (lf 9463472261) (lf 9463472261)) (lf 1035927981531652230) (lf 14027432077) (lf 3162371)) (node (lf 87420906365063) (lf 35737416605713) (lf 14832853147) (lf 3350935)) (node (lf 100615582834835) (lf 2056379) (lf 193520556802128) (lf 3539325)) (node (lf 7010483411371519295630) (lf 12953575585) (lf 69826438291535) (lf 126454441230366))) (node (node (node (lf 4764917767) (lf 17046683715) (lf 4764917767) (lf 4764917767)) (lf 8560118009301034123428) (lf 14027448463) (lf 3326223)) (node (lf 7674638247921714299016) (lf 12953460905) (lf 14832853149) (lf 3490121)) (node (lf 7896026205551422750854) (lf 12148121757) (lf 61029942616135) (lf 117657408552976)) (node (lf 123705863938193) (lf 11953940561512599404548) (lf 16040927409) (lf 17046683683))) (node (node (node (lf 13745036271621) (lf 139653010145376) (lf 13745036271621) (lf 13745036271621)) (lf 7315267629) (lf 15101206733) (lf 3440925)) (node (lf 29139004465157) (lf 1499191) (lf 53332690034719) (lf 3211615)) (node (lf 10404369013426501148690) (lf 69823350956079) (lf 57731273498665) (lf 117657945423896)) (node (lf 99517413531813) (lf 127008023044231) (lf 137454121795762) (lf 105565196386356)))) (node (node (node (node (lf 1597575) (lf 12214796342) (lf 1597575) (lf 1597575)) (lf 100617059377319) (lf 1925327) (lf 139105000063196)) (node (node (lf 86321394720901) (lf 139654889193596) (lf 86321394720901) (lf 86321394720901)) (lf 16040468655) (lf 14967038151) (lf 3326251)) (node (lf 47830433718291) (lf 106115288703129) (lf 140202699579599) (lf 3252619)) (node (lf 10537312397) (lf 140200551833775) (lf 13429720636300764741676) (lf 138548935098396))) (node (node (node (lf 10000375941) (lf 15033172035) (lf 10000375941) (lf 10000375941)) (lf 57727649128457) (lf 15906480269) (lf 3252619)) (node (lf 113810124972175) (lf 106114751783081) (lf 1810525) (lf 3473729)) (node (lf 118208171548823) (lf 12953542837) (lf 1053968771944571074) (lf 3506559)) (node (lf 8191210140627843072142) (lf 869299194036617376) (lf 17114718439) (lf 139648580960286))) (node (node (node (lf 13355786375) (lf 126458199326806) (lf 13355786375) (lf 13355786375)) (lf 8560118009301034107016) (lf 16040845519) (lf 3277077)) (node (lf 1204243) (lf 12550840499) (lf 15101304989) (lf 3244363)) (node (lf 1261021641035644936) (lf 864793395117523100) (lf 1612349146718330918) (lf 9664659472)) (node (lf 123708011454609) (lf 1026932878448541828) (lf 130857723298000) (lf 11274838056))) (node (node (node (lf 22541666230281) (lf 15301804132) (lf 22541666230281) (lf 22541666230281)) (lf 15906250925) (lf 1008921229322190992) (lf 3178789)) (node (lf 99516339626131) (lf 170427993604118) (lf 69825498701903) (lf 3440993)) (node (lf 120409073885339) (lf 69823216672815) (lf 8121032805) (lf 10201423896)) (node (lf 125906229469349) (lf 1035945575395639430) (lf 1024101) (lf 123157382692916)))) (node (node (node (node (lf 872488965) (lf 13087801408) (lf 872488965) (lf 872488965)) (lf 127005875314855) (lf 5436448837) (lf 210015244632126)) (node (lf 112711552868493) (lf 12819226767) (lf 999917328870719638) (lf 3424565)) (node (lf 30238247673863) (lf 864792845495992472) (lf 9371954918371161194702) (lf 3473785)) (node (lf 52228882882575) (lf 9371810785588751483038) (lf 16980484301) (lf 98966650126366))) (node (node (node (lf 13221798021) (lf 15435874371) (lf 13221798021) (lf 13221798021)) (lf 10920940892388331913224) (lf 6376005711) (lf 3350935)) (node (lf 927837190414786694) (lf 12953460911) (lf 68725987057741) (lf 3178821)) (node (lf 100615985488019) (lf 16980074677) (lf 128108474179749) (lf 86871082516496)) (node (lf 123705863954589) (lf 1614019) (lf 17114718383) (lf 12885426211))) (node (node (node (lf 13355901063) (lf 138552827412566) (lf 13355901063) (lf 13355901063)) (lf 1925293) (lf 6510223439) (lf 3424537)) (node (lf 10134659219) (lf 12550824083) (lf 16980353229) (lf 3178833)) (node (lf 10268893321) (lf 1564735) (lf 1071984270166999238) (lf 86871619387416)) (node (lf 8265006124671490523280) (lf 6912925767) (lf 130857454665904) (lf 125355600674856))) (node (node (node (lf 84122371432583) (lf 15772467302) (lf 84122371432583) (lf 84122371432583)) (lf 1941677) (lf 14698602707) (lf 3227943)) (node (lf 99516339658901) (lf 855785096552530086) (lf 69825364418639) (lf 3359079)) (node (lf 837756402579759250) (lf 106115691405471) (lf 15638257893) (lf 139648178307096)) (node (lf 125906229436549) (lf 7047094281) (lf 25233924200) (lf 15772057652)))) (node (node (node (node (lf 2483134469) (lf 126456722931776) (lf 2483134469) (lf 2483134469)) (lf 127005338427527) (lf 7315497029) (lf 140204511707326)) (node (lf 918828892453707908) (lf 1450033) (lf 15034138776) (lf 3424567)) (node (lf 47832447049751) (lf 1531963) (lf 1585320401457348688) (lf 3219847)) (node (lf 88521357582479) (lf 21475369022) (lf 139104127590573) (lf 13087522846))) (node (node (node (lf 2617319431) (lf 983107) (lf 2617319431) (lf 2617319431)) (lf 101716705222823) (lf 7449862223) (lf 3547567)) (node (lf 10035389090457605750792) (lf 11879686313) (lf 12839492372788972978204) (lf 3227975)) (node (lf 118208171532423) (lf 16980123829) (lf 1044961022799544484) (lf 100065222246416)) (node (lf 123705863954577) (lf 1613893) (lf 140203773255855) (lf 15435874339))) (node (node (node (lf 13745036271623) (lf 15033262176) (lf 13745036271623) (lf 13745036271623)) (lf 128655344124076) (lf 12396644407632502292496) (lf 3293467)) (node (lf 29138736029715) (lf 12416622757) (lf 9298167940976811278492) (lf 3490135)) (node (lf 12416393353) (lf 35738356211759) (lf 1071983720075411622) (lf 100065759117336)) (node (lf 55528357437477) (lf 98531217821735768159698950) (lf 2056371) (lf 11275272232))) (node (node (node (lf 92918464454789) (lf 983147) (lf 92918464454789) (lf 92918464454789)) (lf 4228259887) (lf 1613973) (lf 3424553)) (node (lf 12147957909) (lf 855784546461073558) (lf 123710025195679) (lf 3178861)) (node (lf 1279038238836817932) (lf 140200686117047) (lf 128108541542568) (lf 100066027552796)) (node (lf 1368103) (lf 1477237857751449608) (lf 17114816731) (lf 105565330604086))))) (node (node (node (node (node (lf 1204357) (lf 125356540198966) (lf 1204357) (lf 1204357)) (lf 56628540137479) (lf 1794253) (lf 208915598770268)) (node (node (lf 756688309476966532) (lf 17047576702) (lf 756688309476966532) (lf 756688309476966532)) (lf 7449600047) (lf 188022797295638) (lf 3195179)) (node (lf 1237015) (lf 106115288719513) (lf 140202699612375) (lf 3342703)) (node (lf 10805813403) (lf 140200551866551) (lf 1925347) (lf 125354795368476))) (node (node (node (lf 10000343173) (lf 139650862661696) (lf 10000343173) (lf 10000343173)) (lf 1384489) (lf 15906480325) (lf 3187075)) (node (lf 96216999387271) (lf 35737416572945) (lf 14967070875) (lf 3375425)) (node (lf 118207768879251) (lf 16845889723) (lf 15101321377) (lf 3359103)) (node (lf 8191075032088930599054) (lf 106115691389089) (lf 69826438291503) (lf 10604077086))) (node (node (node (lf 9597689991) (lf 17047249022) (lf 9597689991) (lf 9597689991)) (lf 8560081976655523119240) (lf 14966972615) (lf 3457297)) (node (lf 7674638256168252850316) (lf 11879653521) (lf 139103053766813) (lf 3539273)) (node (lf 1253401) (lf 16980025517) (lf 57731273252903) (lf 123154966773776)) (node (lf 123708011454621) (lf 15369609413) (lf 15906709713) (lf 98967321215016))) (node (node (node (lf 22541666164741) (lf 126459138850916) (lf 22541666164741) (lf 22541666164741)) (lf 11879686309) (lf 123709085556881) (lf 3522845)) (node (lf 10182836931262867980292) (lf 34638307581975) (lf 53332690001999) (lf 3318163)) (node (lf 87421711769747) (lf 69823350956063) (lf 8121032807) (lf 123155503644696)) (node (lf 95119098552453) (lf 1035945575865442498) (lf 1024121) (lf 12080144436)))) (node (node (node (node (lf 1597587) (lf 138550679928886) (lf 1597587) (lf 1597587)) (lf 96218610196615) (lf 1794243) (lf 2089087)) (node (lf 112709673787525) (lf 12819226791) (lf 14967038103) (lf 3178801)) (node (lf 17044108140551) (lf 101716973658265) (lf 122609976598687) (lf 3375481)) (node (lf 14832345229) (lf 140200551833759) (lf 16980484325) (lf 139648446742556))) (node (node (node (lf 11074117765) (lf 15033983072) (lf 11074117765) (lf 11074117765)) (lf 10920940892388331929636) (lf 8707854109071898083468) (lf 3260675)) (node (lf 113811198713999) (lf 97318524493969) (lf 68725987057755) (lf 3506497)) (node (lf 100615582834823) (lf 12953542813) (lf 1876069) (lf 3539327)) (node (lf 8191210140077751713934) (lf 1597507) (lf 16040911055) (lf 11274616867))) (node (node (node (lf 11208351879) (lf 14362173526) (lf 11208351879) (lf 11208351879)) (lf 10994736881380318609442) (lf 16040714383) (lf 3277079)) (node (lf 1543675923) (lf 12148170899) (lf 139103322218701) (lf 3260747)) (node (lf 153933305790472) (lf 1135012671697354924) (lf 1612345848116068390) (lf 138548129792016)) (node (lf 7084274890716363292816) (lf 1630279) (lf 130857723297968) (lf 13087604776))) (node (node (node (lf 1677860873) (lf 138553766936676) (lf 1677860873) (lf 1677860873)) (lf 1417381) (lf 1761491) (lf 3309861)) (node (lf 10537312403) (lf 1396149973036613654) (lf 53332689936415) (lf 3490145)) (node (lf 102815008776339) (lf 69823216672799) (lf 66527500738601) (lf 15771828248)) (node (lf 125905424130181) (lf 4765294601) (lf 1024053) (lf 125356405981236)))) (node (node (node (node (lf 1409359877) (lf 117660629778496) (lf 1409359877) (lf 1409359877)) (lf 127004935774343) (lf 6241787981) (lf 210015244501054)) (node (lf 112710479093893) (lf 16040583343) (lf 1843415) (lf 3506485)) (node (lf 47830433718279) (lf 833265998702641304) (lf 8265145767599913156766) (lf 3506553)) (node (lf 10551960965571011592206) (lf 1581121) (lf 16980484269) (lf 100066161770526))) (node (node (node (lf 7231862348606289805445) (lf 15436636262) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 97318121824421) (lf 7449747535) (lf 3449251)) (node (lf 1187857) (lf 11879702673) (lf 53332555702301) (lf 3227973)) (node (lf 118208171532435) (lf 16980074653) (lf 130307497435301) (lf 9663963152)) (node (lf 88521357598865) (lf 1630403) (lf 16040714415) (lf 1597475))) (node (node (node (lf 13356032135) (lf 139652339056726) (lf 13356032135) (lf 13356032135)) (lf 1532079) (lf 6510223437) (lf 3473689)) (node (lf 7748434236364146507923) (lf 1482805) (lf 14832738461) (lf 3359063)) (node (lf 12416393367) (lf 35738356244535) (lf 1071984270166999206) (lf 10200834072)) (node (lf 303139) (lf 5839052807) (lf 129757943038128) (lf 126455112319016))) (node (node (node (lf 92918464454791) (lf 15436021862) (lf 92918464454791) (lf 92918464454791)) (lf 15906218125) (lf 14430134419) (lf 3309863)) (node (lf 10537345173) (lf 855785096552530070) (lf 69825364418591) (lf 3424615)) (node (lf 981886983952629915) (lf 140200686117051) (lf 128108608659625) (lf 86871887822876)) (node (lf 810742502202318980) (lf 1477237857751449668) (lf 17114833147) (lf 12080578612)))) (node (node (node (node (lf 2483200005) (lf 12885778496) (lf 2483200005) (lf 2483200005)) (lf 127005875298439) (lf 14027432133) (lf 140204511576254)) (node (lf 1171471) (lf 35737416622121) (lf 1794139) (lf 3473719)) (node (lf 47832446984199) (lf 1564859) (lf 1585320401457348688) (lf 3375485)) (node (lf 122606352326807) (lf 175926223028272) (lf 130307497500845) (lf 117658348077086))) (node (node (node (lf 4764803079) (lf 1597560) (lf 4764803079) (lf 4764803079)) (lf 97318121808009) (lf 14027448519) (lf 3383707)) (node (lf 10035389090457605734408) (lf 12953460909) (lf 15101305051) (lf 3375433)) (node (lf 118209782210711) (lf 12953428125) (lf 1062975421309026468) (lf 105562780467216)) (node (lf 123708011454623) (lf 6778626117) (lf 9372022478413690945710) (lf 1925155))) (node (node (node (lf 22541666164743) (lf 15772418144) (lf 22541666164743) (lf 22541666164743)) (lf 1417261) (lf 15101206735) (lf 3326235)) (node (lf 15944596496389) (lf 12416622741) (lf 1826911) (lf 3539287)) (node (lf 6789122479188201341064) (lf 35738356211743) (lf 1908841) (lf 105563317338136)) (node (lf 55528894308389) (lf 127008023109831) (lf 1859795) (lf 138549740404776))) (node (node (node (lf 92919001325701) (lf 1925240) (lf 92919001325701) (lf 92919001325701)) (lf 3288719375) (lf 120960373522580) (lf 3457321)) (node (lf 10537312389) (lf 106115288719541) (lf 140202833862871) (lf 3309933)) (node (lf 1279072873654468628) (lf 106115691307167) (lf 893035) (lf 105563585773596)) (node (lf 56628003282983) (lf 1477237857751433224) (lf 17114816699) (lf 12214362166))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1212447c35f0739 0x1c4c376489187aa 0x225629088938caa 0x185a44bc2cb05ed) (w 0xe0412e489986de 0x1b5c245437786ee 0x226e0a786510c7e 0x1b5a44ec4eb0915)) (q (w 0x1be42a7489f8e52 0x122c31cc6db0c72 0x22861ea856b0406 0x1944451c7290d35) (w 0x52c453c2eb114b 0x22ae27888989153 0xa390c7230e41 0x155a456c05f00ce))) (q (q (w 0x2a406248af8bc2 0x1942054c411013a 0x22ce24388b1913e 0x1cac30b48b5829e) (w 0xbaa31bc6d90c6e 0x17dc30648b7823a 0x22ee39487269173 0x22f609181290021)) (q (w 0x5e245fc637090d 0x2272460c2d305a2 0x163c3f7489d8226 0x6fc3d548c38ff2) (w 0x972462c863104a 0x198a1bac37506fe 0x6fc41146638e46 0x22e2463c8610f52)))) (q (q (q (w 0x232e40d88c98b1e 0x1f52466c825104e 0x233e3f087df1192 0x1f72468c71d0d95) (w 0x1ba2469c8230622 0x1c9e39388d58e52 0x1c4c34a48d78a46 0x23661c1861e8d2b)) (q (w 0x1c2436d48db8a22 0xe3c17b48dd8df2 0x23862c7853891bf 0x235624288d50dad) (w 0x1bba471c2150ab1 0x239635786ef8de2 0x972473c39f0a46 0x23a60f281ed10d6))) (q (q (w 0x1a9a475c3610c2d 0x6c40d248ed9146 0xae615c825c91df 0x1fda478c1b1034d) (w 0x3f43fd48f381fa 0x1a2c37386d091eb 0x97247bc24f0802 0xbe247cc5850b6a)) (q (w 0x3c400848fb8426 0x6e41c183ac91fb 0x93c31a868c91ff 0x1f1c18487e28d1b) (w 0xc3c18187c89203 0x99c12e49019202 0x240e391869284cf 0xbea41fc83f0021))))) (q (q (q (q (w 0xe1c12e4905841a 0x1c463898710870f 0x1ca437a49078d56 0x1ca62c785cc8deb) (w 0x93a484c5f90955 0x11242df468b8d16 0x24360f682469217 0x243e2cb82bd0bad)) (q (w 0x244631f86d7090d 0x1e7400849138dd2 0x4b409881270f3b 0x20ac45e879e824f) (w 0x4940084127824e 0x4c64238811025e 0xbb245ec8ed0739 0x23f234dc63f0d36))) (q (q (w 0xa741d148fd8206 0x245e2f68768922b 0xe7248cc36105d1 0x22f4174491b8d4e) (w 0x1aaa48fc361123b 0x1452490c67d0e26 0x18042f244a7894e 0x100446887009247)) (q (w 0x1b7424249258b52 0x13a417486a10c76 0x1c4c36c463b86c2 0x1212493c72b0db3) (w 0x1b0231fc63f0dae 0x1b5e37686c18e26 0x24ae291892987fa 0x1a72496c5f70c35)))) (q (q (q (w 0xba434ec72b0e26 0xa242ea492f8c2e 0x1cc603887309263 0xc344870d0c55) (w 0x24d61a3825c9267 0x24d233ec7130cf9 0xb2c1714935866a 0x24e62748484926f)) (q (w 0x24ee0b584c70955 0x97249ec3610741 0x185a19bc3370696 0x13c4291893f8e4e) (w 0x18ca4a1c3671283 0xb3c06b46338c6a 0xe14137825c8c6b 0x2516165889705c6))) (q (q (w 0x18044a3c2d10bc9 0x1b7637886dc9293 0xd5430b494b8d42 0x253e168825c929b) (w 0x14844a8c8e50739 0x235646a852092a7 0x173c21f85990821 0x17324aac3b70baa)) (q (w 0x1684136c5d504da 0x8f411049578b9a 0x17fc12e423d8512 0x252e4a582ec92b3) (w 0xfa44adc43f0ba9 0x24542ea495d876e 0x1b1637886c492bf 0x258611983fd0d02)))))) (q (q (q (q (q (w 0x53a32dc63d0cb5 0x114c2924963820e 0x18b4315800292cb 0x225644a815092cf) (w 0x6a24b4c57107f5 0x1b40a7496b82d2 0x248e23a892292db 0x52a4b4c07312d1)) (q (w 0x253c17b496f820e 0x18f4341494f8436 0x1a8e31e86a28d07 0x1a624b8c21104b9) (w 0x24cc127463d8c7a 0x24ce36b85248d33 0x25ce0ed83bd0a79 0xb562ff82d50bc9))) (q (q (w 0xfea344c689049d 0x1b34200497580e6 0x25de196825c8d9b 0x25e61a2833304b9) (w 0x142c4bdc16b0955 0x1c8c329497d8bfa 0x1c2436146938d26 0xe82391c6570d87)) (q (w 0x1bc39c497f8d56 0x224c292498180e6 0x14ea4c2c1511307 0x444177459d8b3a) (w 0x2296452814e930f 0x189631386250005 0x195c313c7090cfd 0x252e4a584888cff)))) (q (q (q (w 0x25624c4c1070915 0x142c31149598b12 0x4540a7498b8bfa 0x18ac4568003131b) (w 0x1c4c32a462b8c5a 0xbba32ac6ab0c5b 0x17dc30e48ad86be 0x26460898796931f)) (q (w 0x5421f4c3b707d1 0x17c43d1499380d2 0x265e02d814e932b 0x14f24ccc6e90a41) (w 0x1cc0a7499b8796 0x53a4cfc651133b 0x1cc4d0c3a30caa 0x269607181509347))) (q (q (w 0x269e0ef85710461 0x31a4d4c1110d35 0x1c8c0a749ab8122 0x26b606e814a8e47) (w 0x6b24d7c2c1018d 0x13c430b49b186f6 0x26d606c847e9367 0x1f824dbc073134d)) (q (w 0x17924dcc7d109d2 0x35a4ddc47305a6 0x26fe07789bd82ce 0x14924e0c3890c45) (w 0x20406449c391ca 0x271e1af82e8938b 0xca619583290bc9 0x13e420088d10dc9))))) (q (q (q (q (w 0xd3e191834e8657 0x2d227cc5ff1381 0xa9c1d140b58522 0x234619c89768dcb) (w 0x185a4bbc2c71389 0x173a4e0c4f706ce 0x261a4e2c5d50846 0x8ca4c3c111114a)) (q (w 0xacc46849c980e6 0x2ac06449cb875a 0x1c4c3958612939b 0x140a149cf8dee) (w 0x16ec12e4143800e 0x274e09c883e93a3 0x275619e888311a1 0xcbe197833f04b9))) (q (q (w 0xbe219fc5050c3d 0x23f24ebc05500ae 0x14ac2ab48fd876e 0x226627b889893b3) (w 0xb8a4edc2b50759 0x1c2437c49dd81fa 0x277e1e7855c8df3 0x27860fe810705f1)) (q (w 0xdd44f1c2890759 0xa6a4f2c33911a2 0xdd415989e78156 0x279619c88d113ca) (w 0x1c3a4f4c21b05e9 0xf3c2a749eb913e 0x27be4f5848693db 0x99a4f8c37d05e9)))) (q (q (q (w 0x1342ac42678516 0x15742ec861c93e7 0x27de2f082e293eb 0xa4fcc42d0139) (w 0x15d42ac46338c66 0x1c41ff49fb8a56 0x27fe15a88d093fb 0x278e1bc89e305e9)) (q (w 0x28061d6837911a1 0xe52501c0ab0359 0xe341c34395863e 0x281612b8350870f) (w 0xbd2503c1f505c5 0xe3430e8a098526 0xa3c17c4a0b8bee 0xe54506c2cb112e))) (q (q (w 0x9bc1714395912e 0x1ac635986b0941f 0x153a508c387112d 0x249c2434a1387aa) (w 0x285627b89279382 0xe5650689450729 0x225a4a2c2a70e99 0x282c49a4a1786fa)) (q (w 0x256430e4a0b8596 0x6fc1ba83ac9433 0x1bde38986f69437 0x1c4e1a0833104b9) (w 0xd4e128825706a5 0xbea50ec52b0aa9 0x1acc3354a1f86f6 0x187c2da89588cd7))))))) (q (q (q (q (q (q (w 0x4ac46f4a218c42 0x47440748df8596 0x27fc5004a238f56 0x28062ec853e93ff) (w 0xe2430f4a258c1a 0x512513c95904ba 0x2d20a2c2cb059e 0x162430140b5809e)) (q (w 0x16fe2c285be8c07 0xfaa1f3c3b707cd 0xeec29643eb876e 0xf361da83cc8a5b) (w 0x16821f6c3b707d9 0x161448545a18b06 0x285e17f8a169217 0x163246fc30311bd))) (q (q (w 0x764104458d8afe 0x82e0ec820a8413 0xf721e2c3b10789 0x16042d543dd8766) (w 0x16a62c085a88b57 0x284a0f1c1d703c5 0x4744564a298ac6 0x95612a89549457)) (q (w 0x2a24aac1bb13c9 0x18c400140a9801a 0x18a631480028c63 0x93a001c62f0005) (w 0x1a1c127462f8d0a 0x1a163648400849f 0x1002343c6cb0801 0x1b4420046c98d9e)))) (q (q (q (w 0x100636984008d97 0x191a2f9c70b0be5 0x1bc432c46478e12 0x19a637886688cb3) (w 0x1922333c6b30ccd 0x1c6c31746498d66 0x1a1638d86848c5f 0x93a314c71d0c51)) (q (w 0x1c74343424f8e3a 0x192e386864a8d0f 0x1ada33ac70d0ce9 0x1c3435e46b38e1a) (w 0xe38280028d6f 0x190a35ec7050d91 0x1b9c32e46438dce 0x1ae637386b88cbb))) (q (q (w 0x18c2364c6e70dc5 0x1b9c36546318dce 0x191635286448d97 0x197a338c6a50ce1) (w 0x1024008465f8d4a 0xee61dc80108813 0x421dac3b50021 0x20ec00846a58f6e)) (q (w 0xebe1d780108d9f 0x421dbc3b70021 0x101400843bb8776 0x103e2078010880b) (w 0x42368c7cf0021 0x205400846d39066 0x1b9e42180108dc7 0x42378c8470021))))) (q (q (q (q (w 0x200400847059056 0x1c2e41b80108e13 0x42386c7630021 0x1fa4008471b905e) (w 0x1d0e3a180108e3b 0x1042008c7810021 0x24208400f801e 0x3600684108013)) (q (w 0x2a2208c94f05f5 0xa40fc40a9800a 0x20fa3b1c2e3141e 0x21fc004800d001e) (w 0x4bc09283b48f03 0x4bc092883e8f6f 0x1fa61af88b68f9f 0x1cbc400c6a305d5))) (q (q (w 0x4741b78899102b 0x17ec15e834c9057 0x15ec2c7860d0bae 0xb342c98350905f) (w 0x7b44fb82e30a76 0x11942e648338af6 0x283c1a848378b22 0xbda41dc5dd0bfe)) (q (w 0x241c1ce4843870e 0x22661ea87f0908f 0x22de2bc85ad0b9d 0x24b430f82970725) (w 0x7ac17143938bee 0x21c24f2c2cb129f 0x15b43d14a2d8ada 0x28c62b68806945f)))) (q (q (q (w 0x179c519c5e910dd 0x28de2f587ee946b 0x15b43f74a398bd2 0x28f61bc83ac9477) (w 0x185251fc3bd08fd 0x29062ec855d0b46 0x290e14582950181 0x1a62499c93307fd)) (q (w 0x187a34cc1ff040a 0x42c4b34a458bee 0x29262718616948f 0x1482525c0df02a1) (w 0xb9c1194a4d89ca 0x75c1174a4f829e 0x11d449d422f83b2 0x35a49dc5f90a12))) (q (q (w 0x294e23b8a51826e 0x3b60768167059e 0x293e341865b149d 0x48609080030c9d) (w 0x454319464f8086 0x19c02f863294ab 0x2966393852094af 0x18cc52dc10b05d5)) (q (w 0x8d411981e10402 0xbda100ca5b14ae 0xb2c17f813f06f6 0x2976313871494af) (w 0x291252fc4e30a41 0x141c3c04a618a22 0x29961c18a4494c7 0x297a001c0030c99)))))) (q (q (q (q (q (w 0x10a404e464d8962 0x299e2f4887094bf 0x8cc06d80df0c9d 0x1a0c32d8151029e) (w 0x29a62f488068c9f 0x52a535c5e91035 0xe8a536c10b01b6 0x80c2a74a6f8d62)) (q (w 0x3c408183ae94e3 0x29d62f4883094e7 0x212a100c2010801 0x14243c04a778bd2) (w 0x36c3184a798a1e 0x3400786e294f7 0x2340654a7d8012 0x2400686f094ff))) (q (q (w 0xbfc17b4a81910e 0x206c52b88069507 0xdae1b5861694af 0x2a1602f810f029d) (w 0xbaa523c115148d 0x37c52a4a878222 0x29560a88a6d029e 0x21b2536c8bb0c2d)) (q (w 0x2a2e4448a898bda 0x2a3609b813d107d 0x18524e9c14113a5 0x1862547c27d0502) (w 0x542548c27d0502 0x10c1184a9381b2 0x1a0c32d805f029e 0x1b5634286d4952b)))) (q (q (q (w 0x29124f3c38b13cd 0x8a41764a97871e 0x8a632d86a3029e 0x1a2a54cc02102a1) (w 0xce45104a9b86ae 0x4e43734a9d86fa 0xc0734a9f8282 0x2a86022854e8007)) (q (w 0x2a8e21c843d0a95 0x1e3254cc0671531 0x2a82552c33d0676 0x196c38c4aa18086) (w 0x223428887aa954f 0x2aae2d685d49553 0x1b32556c0730461 0x36c25e4aaf88aa))) (q (q (w 0x1b3435e89670dc2 0x2ace2c086129563 0x66a55ac35b0c2d 0x17d213ec27d04fe) (w 0x2a9e0a7827f954e 0x17d255bc5ad0c41 0x8c455cc6270e2a 0x2af6237847e9577)) (q (w 0x1a2455fc3590739 0x2a160908a8512ce 0x184a560c07307f9 0xe72561c523086e) (w 0xb2c5414ac586b6 0x2b1e06780029507 0xffa564c0350769 0x15f42eb4acb88b6))))) (q (q (q (q (w 0xf741e68543084e 0x11456386b70026 0x11540a781510d9a 0x1cc1ff83fb08a6) (w 0x196c3628abd077a 0x1e1c38c87170202 0x12d425784b90bea 0x21a414e822705ae)) (q (w 0x12b42f488310f76 0x33c06f8a84959b 0x1eec434807302a2 0x11543424a859062) (w 0x2a540f183fd0cda 0x2a14000805f008a 0x1e1c25884b7133a 0x1ac432d86c50692))) (q (q (w 0xa8c2fa87190e2e 0x20c443482d7053e 0x2b3e19e881a950b 0x2a6c1ce4a85950a) (w 0x1cc0a880df0c62 0x42c08a83490f0e 0x1c64358865b133a 0x21a414f82a30bea)) (q (w 0x2a1456788310f76 0x263602f898c950b 0x17a45668a8510dd 0xfec54c83c4950b) (w 0x12541e7807308ae 0x41c4ce4a9b88de 0x78c54a8632959b 0x53c0a88a99019e)))) (q (q (q (w 0x1aec03983fb0ce2 0x2b3424a8a9b079e 0x196c41887bb05ae 0x7c1184a9588de) (w 0x1c641518a949533 0x137c2fa87170d8a 0x1c5c37785210a4a 0x13c44384a958bea)) (q (w 0x1bbc5668521142e 0x17d438c87170cb6 0x206c4038a570f46 0x219c1f2849494af) (w 0x8c407682030da6 0x54452a801f0f0e 0x1eec319801300ce 0x42c083898d1062))) (q (q (w 0x2a6a00fc1110f46 0x11bc083801f0d76 0x1484292822909be 0x196c34186c50dde) (w 0x295c2fa87190e2e 0x34369401f952a 0x7a114c009001e 0x188a00fc5e9150a)) (q (w 0xef455e4a578b5a 0x7840338234950b 0x5440218ac6952b 0x8be1178233029e) (w 0x52a54dc1030dcd 0x19fc11a4ad184fe 0x1b1438b4ad382a2 0x2b5e06c8a8495ab)))))))) (q (q (q (q (q (q (q (w 0x2b66237810108fd 0xe8c483c9070be9 0x2b7609f82fc95b7 0x236253ec82114f9) (w 0x236644687ab1552 0x24b256fc11105d9 0x118c0634ae18b66 0xf7c2284ae3815a)) (q (w 0x143c05684630b5e 0x41c0fe82fc95cb 0x206c00f8ada95cf 0xcf4437401f8bd2) (w 0x1632575c5e715d3 0x16a2576c6cb0dfe 0x2bac00f4aef8e0e 0x53a00fc5730bd2))) (q (q (w 0x19342004aeb9126 0x2bc60678ac70c66 0x1a2a579c5b51269 0x155a57ac29f0546) (w 0x1c1257bc5b10436 0x21440078009001a 0x7e00f8a7690a3 0x1b5e29186d707fd)) (q (w 0x8ca57cca6d0d4d 0x8ba57dc3a11242 0xf0c32d86830c9e 0x1cc29289330de6) (w 0x193e52c88ea845f 0x2a2257ec5d90c45 0xe1c30f4aff803e 0xe72580c5f7068e)))) (q (q (q (w 0x1b1c1ad8b038d62 0xf3c25b83fd11ee 0x11bc1a484950f16 0xa8c41e887d0f82) (w 0x21b42b88823053e 0x11bc24a4b0580e6 0x1b1c1fe83cf160f 0x15c428d8b0514de)) (q (w 0x208c26f807310da 0x1492582c4e309da 0x8142a749299252 0xf7c43b80df0c66) (w 0x2af426a84c30f02 0xfec06c80cf077a 0x18b4360814f02a2 0xe7435386ab0dea))) (q (q (w 0x23dc1ad83490f16 0xf3c49484570802 0x21f43e0846f092a 0x1cc4368571107a) (w 0x2bc2584c2a3053e 0x53c0a882330086 0xe8c355862d0cfa 0x1b1c37983fb0786)) (q (w 0x8bc53783cf08ae 0x2c142378b09092a 0x138c27887a9027e 0x137c580888b09da) (w 0x21fc43e87c105ae 0x2bfc4448823107a 0x2034039886d0ae2 0x263a117c01f10a6))))) (q (q (q (q (w 0x21fc1a3838715e6 0x2be41ce4af19112 0x1e2a579c8f706b6 0x2c262588b058692) (w 0x2c2e20b845515e6 0x2af2586c6ab0739 0x1bcc1de865b1526 0x2c2c36bc5230dae)) (q (w 0x222441e887d0f82 0xa8c256886d0ae2 0x1cc578888b053e 0x10c5584a939046) (w 0x53c0a88a950466 0xe8c355862d0cfa 0x1f0458480730ae2 0x21b4444883d10fa))) (q (q (w 0x1bcc291841708aa 0x2a4e4118a9314de 0x21da54acab511ed 0x11449a821b0a9e) (w 0xd9c17e812103fa 0x20f443f87c106aa 0x41c40682cb0ae2 0x196c0a78151019e)) (q (w 0x1ac406f839d00e6 0x1cc32d81510dea 0x148437986e9160a 0x8bc578888b1526) (w 0x22244118853101a 0x8be00f886d15fe 0x16542e984210c19 0x141c286828b0f02)))) (q (q (q (w 0x24d42da892d0c3a 0x2a4e444887f0bee 0x2954578c62d1619 0x2c1425b840114ab) (w 0x208c41e887d0f82 0x208c1b0888900e6 0x18aa585c4e309da 0x1a8c32d86cd14b6)) (q (w 0x24cc37983c3077e 0x18ae03985710a4a 0x1cc3e08a551609 0x115c41e887d0802) (w 0x13b42718b0b0c56 0x222441e887d0f82 0x18ae411836110da 0x2c24151829f15e5))) (q (q (w 0x222441e887d0f82 0x802499ca931116 0x1aac52488a30cfa 0x29bc1d0872f0d4e) (w 0x1b5c20b84551266 0x20f443e87c1095a 0xd84039886d0ae2 0x2a4c445862b1046)) (q (w 0x24ce45d88ea8403 0x8043274a558dd2 0x8bc549888b0c56 0x7c57f882310a6) (w 0x8be32a81508403 0x131e26d84c70f01 0x288226dc8a305d5 0x1b0c1ff462b86ee)))))) (q (q (q (q (q (w 0xddc50c464f8cae 0x222250cc2bf056a 0x80400f8a89067a 0x8061e183fa803f) (w 0x8c2549c4d50f01 0x17b44444af38406 0x229645282ee95ff 0x1942582c5f90f01)) (q (w 0x191405049a99352 0x1a744554b098336 0x13740d980c29617 0x2c3620580ad08c6) (w 0x289a52cca590c2d 0xd1c522892d052e 0x2c462d8855a961f 0x2b22589c3bd07f5))) (q (q (w 0x241e64b15801a 0x2c661b082ea962f 0x1b2a58dc3911441 0x1b3258ec4ed09c6) (w 0xba258fc4ed09c6 0x2c0c3974b218d46 0x221c0078a809647 0x261e1af8986910f)) (q (w 0x53a540c8e50a41 0x2c96119867f8cfe 0x188a593c4ad0a41 0xa5c4684b298892) (w 0x25560dd89551396 0x972595c4b90a41 0xb8a15fc2bf056a 0xf3c24a4b2d8bba)))) (q (q (q (w 0x148a598c107165f 0x42599c1511126 0x1a9a59ac1010206 0x3c459a4b3789b6) (w 0x136e1b084da966b 0x15642aa82930441 0x25fe316897e9673 0xe82296c5870a59)) (q (w 0x128c3014af995f2 0x180e2d989568947 0x255e2ca84d51171 0x2cee15b80ab018d) (w 0x2cf62da83910c39 0x258a59fc38b13d1 0x80c48f4b418cb6 0x2d1605280c09687))) (q (q (w 0x2b2a5a3c1110f3d 0x10e42914acb80de 0xbaa21cc45507ee 0xf325a4c11106be) (w 0xf3c1fc4b4b884e 0x2a8e5518522969b 0x18c4523820705d9 0x152a5a7c68b0d12)) (q (w 0x2a8c21bc4370866 0x2d461e783f69547 0x31a5a9c7010b55 0xe8a5aac0c9004a) (w 0x13bc2914b57854a 0x2d6e10682f496b3 0x1c5a456c1111159 0x1bf42c64b5d8dde))))) (q (q (q (q (w 0x2d8622d852296bf 0x31c06480250139 0x2d8e08382fa804b 0x28f25b2c58f0c19) (w 0x2d9e1988713057e 0x28625b4c43f07d1 0x12c4f94b6b8b5a 0x2db62c885d693e7)) (q (w 0x14825b7c3d51255 0x2d742914b719226 0x263c2da871296e7 0x2dde05581a496eb) (w 0x7e25bcc5670fad 0x14f25bdc0350a6a 0x283c0fc4b7d93ee 0x11fa5c0c2e316ff))) (q (q (w 0x17ac3e34b8388e2 0x164c0f9853a970b 0x2e26295853a970f 0x2e2e079807b02bd) (w 0x1b42504c2971411 0x174a5c6c1350276 0xf542454b8f88a6 0x2e4e0fe82fa9723)) (q (w 0x2e5624588dd0a95 0xdec3f084f10f25 0x227c2444b9786fa 0x67c0d081909733) (w 0x12bc2708b70833f 0x2e6e0ec82e88343 0x1d025cec1190911 0x11ac1fc8b9f80de)))) (q (q (q (w 0x2e861d883b308a6 0x17925cfcb9f029d 0x3840a54ba38a56 0x13a41b08636974b) (w 0x2ea62da8620974f 0x20f25d5c4eb16e1 0x17ac3f34bad8bd6 0x2ec62c78a74975f)) (q (w 0x12942548bb38c1a 0x27ac2fa44a99082 0x14a25dacb9d13d7 0x12a441e4bb788d6) (w 0x24d2254c83d0bce 0x2eca5dcc8391752 0x2eee41c800f09aa 0x186a5dec0b30359))) (q (q (w 0xd240bc4bbf8b5a 0x13a431b4bc18646 0x210231bc3b31272 0x2b541fd4bc38bce) (w 0x2f1e2808620978b 0x132c4204bc98b66 0x3c00483ae9797 0x2f2e2f38bca979b)) (q (w 0xfea5e7c33d1785 0x2f461d883b30ae6 0x29c25e9c5730f99 0x2f3c3f34bd58766) (w 0x2b542fa4bcf8bd6 0x2b56039857317a2 0xf2c23f4bd18f9a 0x2ef62818bbc97af))))))) (q (q (q (q (q (q (w 0x188259cc3df1671 0x144c3104bd98a0a 0x227c5ce4bdb8b66 0xc8c0bb4bdd8e1e) (w 0x2f861ce881297bf 0x17dc5dd85131771 0x2ee61aa8361108a 0x14ec29585671069)) (q (w 0x157c5e981ed0b1e 0x2f8435587110bea 0x2f7c2f488311772 0x204c3ff84a90692) (w 0x2ee65d78bc3179e 0x1f9a5ddc3cb14e9 0x2f0c5dc85eb1782 0x17dc59e44a98952))) (q (q (w 0x1224458814a9773 0x2f061af8a589163 0x2f7e0db808102bd 0xe72254c4a91079) (w 0xa9c1d04b37966e 0x2f8e36183fa97c3 0x1252543c36f150d 0x163c29d4be5827a)) (q (w 0x2fa6037814e97cf 0x18da5cfc1bd173d 0xecc5ce463786c2 0x1d0416385d497d7) (w 0x152c229845b0b46 0x1d061d883b307ee 0x92a5f6c4e911d5 0x12525f7c0790622)))) (q (q (q (w 0xcf44094bf187c2 0x2f3e5e7881297e7 0x1fa25facbc31079 0x27ea5fbc88f11da) (w 0x20d45fcc3e5042e 0x14142944bfb8ace 0x1e6c1b08b9f108a 0x4645e58b4905d6)) (q (w 0x2e7436f865b0d46 0x1b6c3618ba10766 0xecc24b8829173a 0xb142eb4b9f8ffe) (w 0x2e7e5cf8bce9797 0x2e7e5cf849b0ec1 0x2f3641c800d1799 0x14f25fec28b0ba5))) (q (q (w 0x17f42554bff8a56 0x110c3104c0189f6 0x11c460044438882 0x30164518b489807) (w 0x18525cfcb9f1079 0x235c30c4c0786c2 0x18ee101863a91af 0x302623480930195)) (q (w 0x2eba605c57b17a1 0x2f3c41e4c0d867a 0x303e1e58540979f 0x20c2608c5e71079) (w 0x17d42f4855f181e 0xe7435587111762 0x24d45dc884506c2 0x7ac41c8c111082))))) (q (q (q (q (w 0x1ffc5e78ad50f9a 0x2d243cd4bb9907a 0x2f3c3ff88a31772 0x7ac5d88c0e9773) (w 0x157c5e988411062 0x1c3c2fa85e70bd2 0x223a5d8c83d1772 0x1e6c60287ff0d4e)) (q (w 0x2ec41d782cf14a2 0x2f3c3ff84a914e6 0x2b5441e44a988de 0x2fec3a0883494a3) (w 0x1f340f6853b0a56 0x20c42c78c0b14a2 0x1b142f385e91082 0x2e7c416883d0e2e))) (q (q (w 0x2f42528c6f50952 0x17d42f4883117f6 0x12a441e8a5114e7 0x29443878a7294a3) (w 0x2432254c83d0952 0x8ac49a87cd0562 0x302c0a785f500b6 0x20c432d870f03fa)) (q (w 0x1b7c44f894b1082 0x2fac08c85e70bd2 0x20e41d984a91052 0x20f45d7883d0ffe) (w 0x12a62f4883c8457 0x8ae11584990ec1 0x2f52486c5b70b9d 0x1f3441a870f0dea)))) (q (q (q (w 0x157c2bd85750bea 0x15f2528c83d0ffe 0x294453a4a73844e 0x16cc2e64a51907a) (w 0x24e41fb884508a6 0x1c3c38b889f0d8a 0x20b41d883b30bea 0x20c42c7883d173e)) (q (w 0x7b45d743b18952 0x1f3441a852b0a76 0x163c1d885730ace 0x294441e84a91062) (w 0x130c5e6822b1052 0xec641e8bc309aa 0x174a528c4eb0a41 0x2ecc41e4bb18886))) (q (q (w 0xec61d88bf50bee 0xec4422863717e5 0x2fd43ff8bad0fce 0x20a21d8cb9f105a) (w 0x1e6a115c3b10456 0x13a4275884511be 0x163c42043b18456 0x15d429585e70a72)) (q (w 0xec45d74637907a 0x159c1d989eb090a 0x126c24c882d1052 0xec641e8637106a) (w 0xec61d884a91061 0xbe2254c4cb1171 0x28441ca4637842a 0xb2c18180fd141e)))))) (q (q (q (q (q (w 0x8ac41c85eb0fce 0x303440947ff872e 0x20f460888410ffe 0x1ffc5dd87b68fff) (w 0xec641e83b10456 0x1ede0f680e905c5 0xbf23ffc50115c1 0x302c3944813871e)) (q (w 0x2114274882d1742 0x168c0fe879b1026 0x152c2a781070226 0x1bd43628489090a) (w 0x17d43878717113e 0x17a442088310ace 0xec43b083b30bce 0x17ac3f382cb1052))) (q (q (w 0x8545e849eb8456 0x2b8611583b10ec2 0x2e7e1d88ad50ec1 0x1f341808b3f1269) (w 0x20e42f38841173e 0x20d42f587e70596 0x24d25d0c22b13d6 0x211429585570b76)) (q (w 0x2704420883115c2 0x17d42af85e70bd2 0x227c36e870f0e5a 0x2e843cd81130912) (w 0x17ac3f389eb106a 0x1d8441c83b31052 0x18044dd43b38762 0xf1c564825d179a)))) (q (q (q (w 0x20e429d853903d2 0x25245e648298456 0x20a42c9859104ba 0x155c1ef83e50b62) (w 0x11bc41c852b13f6 0x29d411582150af2 0xec43b08ad50f9a 0x20c460587409053)) (q (w 0x1c5c37a86c50bd2 0x20d42b385f50e1e 0x20b456a87cd1052 0xecc1d88761092e) (w 0xc040f689368767 0x2ebc1d98bf28e83 0x117c30143b39786 0xadc4bc46038806))) (q (q (w 0xae615682b89053 0xcdc2d882b10b9d 0x844158824a905b 0x25262d6855a9073) (w 0x9bc4f5c03503ed 0xd243bf4a758a72 0x153c141820895ab 0x14ac4714ae18a96)) (q (w 0x11cc07886349743 0x2ebe1c3898e975b 0x228c5d9c11905d5 0x2eee18f825c9773) (w 0x90a5e1c60d04ea 0x91a5e6c033004e 0x79e03e81e70576 0x2e822cfc59f0a7d))))) (q (q (q (q (w 0x13a42434ba18aee 0x28a446e848a979f 0x3e450348dd87aa 0xb2c09781250d4a) (w 0x2f4e278852097a3 0x2ab2509c1d91425 0x253a556c1d703b2 0x50447d494f8206)) (q (w 0x2f562f387c091f7 0x15ec5f5c5e90f75 0x4ac1ca4bf38f82 0x1ac41ce83670f22) (w 0x3f43da85f50e32 0x1f043df860f067a 0xc0c5ea87c30abe 0x1efc5054bf58eae))) (q (q (w 0x1d5c1818bf50f8a 0x2ab23dfcbd50f86 0x2ab62fa87190d06 0x1efc5f987af0abe) (w 0x3e44f247bf8f82 0x1d045f54bf38602 0x2fee4a786a497eb 0xb2c17c821301e2)) (q (w 0x9c1244c058602 0xb841244c0b83d6 0xbcc60586a50092 0x1a9606a83010f7e) (w 0x1a9417a805317f5 0xc041658c0501aa 0x1efe0898a148d4b 0x1a963e086a517e9)))) (q (q (q (w 0x285618082cb129d 0x121a5e8cbd117d5 0x86c4ec4beb89be 0x2fd62b987ae93b3) (w 0x1ed25fdc7c10d4a 0x1cda602c1c9073a 0x3f40af8c0500e2 0x16c358889706aa)) (q (w 0x17d438c86830462 0x2fec0eb81d90f82 0x2f4418186a50f5e 0x184a0ebc7c10606) (w 0x2ab43ab41d989d2 0x1a943d787c103ae 0x1b40a841d797f6 0x7b42c78b888d4b))) (q (q (w 0x15b42b387bb0f7a 0x1be42a647378abe 0x178c171469f8d3e 0x17d439b8bf48eaf) (w 0x2ab6451870f0f77 0x1ecc1b0833d0f69 0x2ab45cd4bd183ae 0x75c3d98bd1155b)) (q (w 0x16b44c74b9b8f82 0x1bd42b48a1297a3 0x114c2914bf58e1e 0x1c3c37a8a1297f7) (w 0x1ee45fa87af0e6e 0x1f141af879114c2 0x75c3d987c106aa 0x1f0419e87b50f76))))))))) (q (q (q (q (q (q (q (q (w 0x75c3d987c1155a 0x2f441aa8aac8e6f 0x1f043e287370f7a 0x75e5cd81d70f66) (w 0x185239bc4df0c41 0x125234ec3610d3a 0x2f7a3c8c6230bb6 0x297411847af861e)) (q (w 0x1ed622d85248f67 0x12523dcc2111621 0xddc4ed47bb820e 0x1f0a3dec33911a2) (w 0x1f020ebc1d717aa 0x176c23f47c18bd6 0x1f165d38bce8f87 0xabc4e649db8232))) (q (q (w 0x29761b3839c9427 0x1482530c4170979 0x11942eb4aad89d2 0x1f043d84b118b2a) (w 0xec43b041d783ae 0x1d8618089e48763 0x2a823d8c5610a9d 0x15e441c47c18ac2)) (q (w 0x1ede18787b69073 0x20ea3dcc5790f71 0x1034301483b8bee 0x279617f89fe8c07) (w 0x20b24ffc4031619 0xb3c3db482d8af2 0x15a42b788668f6f 0x75c06f8a7a961b)))) (q (q (q (w 0x2c560078b1494f7 0x1cc25bcc57316f1 0x17c118473180e6 0x114c1fe4b9b840a) (w 0xf54086848897ab 0x2fd61ea854a97bf 0x532602c63f0e1d 0x21ac1144c0b8232)) (q (w 0x30362fb85e48453 0x303e26084cf0451 0x16d413a8bc31441 0x165411484fb125a) (w 0x21ac3ff8c0f0c1a 0x237c3d54c0f8bee 0x1fe43b9880f111a 0x304e1ea84889823))) (q (q (w 0xbb260ac4750929 0x9840f1411b8236 0x3f45bf89dc982f 0x306608388dc96ff) (w 0x21b260dca351111 0xcf460d85ed146a 0x30762f3887e9837 0x27dc60d857b1335)) (q (w 0x307e18680fd03d6 0x103c1da84dd08fd 0xf3423f4c21880a 0x13c427588569847) (w 0x1e7c27487ac984b 0x30744ea4c25984a 0x90c15682b9184f 0xb8c2f18c2100a6))))) (q (q (q (q (w 0x55460d87b703da 0xcf460f830d01fa 0x23420aac33b065a 0x90c10788d1984e) (w 0x308403c815f0756 0x1edc0f682e30bc6 0xcf460f830d01fa 0x1620aac1550676)) (q (w 0xf9e14c85b707ce 0x188a0aac1551835 0x17a443f4c1b8b76 0x2162610c86b183f) (w 0x13dc2434c278bd2 0x309c4304c29823a 0x30b62f388629857 0x2742617c5e710a9))) (q (q (w 0x14a24e8c55d0b0a 0x2eea268c46509a2 0x23c40c8829504e6 0x13d447b48f18352) (w 0x11fa5ddc1d709e6 0x44c0a74c318bbe 0x148c20b85209867 0x1a660eb8698986b)) (q (w 0x18a2312c1d70c49 0x75c319462983ae 0x259e0eb89668c67 0x1a2a318c1d70c61) (w 0x75c346468b83ae 0x1a260eb86888d1b 0x93a317c1d70c5d 0x75c090424f83ae)))) (q (q (q (w 0x2a560eb8a948243 0x2bd247bc1d711ed 0x75c5584af583ae 0xe0eb80029563) (w 0x291a563c1d7158d 0x75c5a74a4783ae 0xa7422985d683af 0x30de22a88f6969f)) (q (w 0x1dc461cc49910a5 0x26ce1b389b29877 0x30f631886770415 0x298435ec6bd0dc1) (w 0x33c06881988dc3 0x8542bb855694c3 0x116c3a74c3f8a56 0xd9c59189b29883))) (q (q (w 0x24006871a9367 0x1002621c85f001e 0xd5c57a4c458c66 0x912623c39d0746) (w 0x1832624c24b0052 0x25c42ad4c4b8bba 0x313e1818a0c989b 0x314627a83d10909)) (q (w 0x314e12882570699 0x315610b83e50ab1 0x281a140c2810b51 0x188a62bc0f90606) (w 0x9dc04d4c59870e 0x316e476888e8137 0x11fa62ec35f05d6 0x7f44ef4c5f8206)))))) (q (q (q (q (q (w 0x318e02683e898c3 0x1552632c5750aad 0x1614633c55700ae 0xf945f24c698b0e) (w 0x31ae2f587f497cb 0x17ac441833d0fe9 0x8ca636c87f0bce 0x19645d24c6f8406)) (q (w 0x31ce07082d898e3 0x157417e83cf1311 0x31d62f482289313 0x183263bc3cf0aa9) (w 0x14e22c4c5830b12 0x6a24f5c53b13d6 0x3cc0af4c7982c2 0x2341e5803681e7))) (q (q (w 0x31f61e5853e98f7 0x8cc03984990edd 0x15cc2fa87190d06 0x1dbc20683e88edf) (w 0x7f443f87db053a 0x16142c3855718d2 0x161c2c28554881b 0x13a45d3848a8edf)) (q (w 0x1036206876e974f 0x1dbe165830313b9 0x31a6165830316fd 0x103620685751841) (w 0x308620685771841 0x96443588e90a75 0x9662c3858304b6 0x1fd212dcb210e31)))) (q (q (q (w 0x10342f585e904b2 0x2e62206cc2110fe 0x227c448458787aa 0x23a60398afa8feb) (w 0x1c6435182031231 0xd5408382fc9643 0xf6c08f84889843 0x31b448a882098ff)) (q (w 0x24562fa87190d62 0x226a19fc38f067d 0x1cc11a4c818226 0x321604680c29907) (w 0x17d25b1c35516c5 0x159c48a4c879642 0x1c1a206c40d10ea 0x15c1f548758d1a))) (q (q (w 0x1036206887e922b 0x186245ec8bd1765 0x13a408c8361102a 0x2e9c2a4892e9913) (w 0x4641b08c8909d2 0x32260ed82d8974f 0xe8a645c4e90a39 0x2e643284a819502)) (q (w 0x323e11783a2991b 0x32461d189210469 0x2082649c05107d5 0xcc0fb482198da) (w 0x32561aa8a4898db 0x325e27685a50c25 0xf1264cc021158d 0x2b0264dc6330d76))))) (q (q (q (q (w 0x13cc2424c9d879e 0x18bc37e4c9f87aa 0x77415182348dfb 0x117636a845c83bb) (w 0x11cc1698135137d 0x8141ed87b08dab 0xffc20d8524937f 0x2b6c43f4ca188ae)) (q (w 0x1f6c235874b054e 0x174c41085cf0abe 0x1d2e20685830b0a 0x1bbc29284ad0b11) (w 0x1d2c42f85f50e2e 0x173c2e9855f08a6 0x21fc20685830b0a 0x31aa206cc1d1106))) (q (q (w 0x21fc435857b04b2 0xffa12cc40d183e 0x45c319440d80e6 0x29b43874583821a) (w 0x162602a83e88b0b 0x17d23a5c9ef0be9 0xf417645858b0a 0xd541ce47db8232)) (q (w 0xd941ad868a9043 0x3ce03f80f290bf 0x21ae27384e111ed 0x17d239bc3550e6d) (w 0x141454b4847908e 0x21bc607887090ff 0x13cc55a488390b2 0x14145db49ef8802)))) (q (q (q (w 0x14141c7862094db 0xcf456a4c0f8b5a 0x1eac17f8a1e95ab 0x305c1194a1f901e) (w 0x15241774c1d8462 0xc0c17c42ef8c2a 0x1d6c19e8772983f 0xc1c1be82f698d7)) (q (w 0x223450b880e9947 0x329e10f8558994b 0x9724a6c94d05ed 0x96417b837306f2) (w 0x2a6600b8a989953 0x32ae3b98303101d 0x16260fc2cb183d 0x16b450e4059814a))) (q (q (w 0x9645d74cad8aea 0xe1e12c8386975f 0x32be1ac83630d11 0x28a658c60b0a7d) (w 0x232c4124285850a 0x163c6448a249197 0x32ce1be8a449913 0x32d63fe8a970f31)) (q (w 0x319265bc5ad0c39 0x187a632c52b0b5a 0x18c1fd4cb986fa 0x4bc3734cbb87ae) (w 0x283c5088125197b 0x223465582cb140e 0x1fe43b9886f101e 0x176429c4cbf84b2))))))) (q (q (q (q (q (q (w 0x330e2dd892c9983 0x1fc2662c5750a71 0x331e3f787fb18ca 0x230c662c52b1989) (w 0xdda664c7ef0fe2 0x96412e437784b2 0x2a612c80a884bb 0x10421bac25906e9)) (q (w 0x96419b441184b2 0x25e612c8978866f 0x2792197c259065d 0x96413349e584b2) (w 0x286e12c8a1a84cf 0x24d2389c2590e25 0x964513493584b2 0xe5612c8394944f))) (q (q (w 0x2842505c2591415 0x9644e54a1184b2 0x210e12c88429397 0x32004c2590011) (w 0x964007400d84b2 0x2c0612c8b00801f 0x2862587c259161d 0x9643154a1984b2)) (q (w 0x2c5e12c8b168c57 0x25525bac25916e9 0x96415f495584b2 0x1ef612c87bc857f) (w 0x2d9a5b5c25916d5 0x9645e14b6784b2 0xae612c82b89787 0x20a2416c2591059)))) (q (q (q (w 0x964478482984b2 0x2c5612c8b1491e3 0x313262cc25918b1 0x9644b84c4d84b2) (w 0x1f9453287fa84b3 0x48c37349718f2a 0x2e4e5c982309997 0xbea666c0090e39)) (q (w 0xd743454ccf8276 0x28265048c5899a3 0x1c26004800f0e11 0x1c2a669c00f0dcd) (w 0x3356004800f001a 0x2df266bc3cf0911 0x33325bec1ed0af6 0x14ea666c00f001a))) (q (q (w 0x288266cc1e90b26 0x3c3684a21870e 0xae41d64cdb8012 0x1c4c15c8a3c99bb) (w 0xe445d44a3d8662 0x33861c8825c99bf 0x2ffa671c08d006d 0x346694bff8aee)) (q (w 0x4d43694cd38012 0x339e2da893499cb 0x306a504c5f71411 0x6dc3994c1b8722) (w 0x70439a47338362 0x2d6a399c7330eee 0x2ac0604735870e 0xac415e825c96b7))))) (q (q (q (q (w 0xe2c1c2825c99d3 0x329665287f8870b 0x29144c7844d0a2d 0x142c2898a7c99d7) (w 0x3c006801099db 0x1edc3a14cef8012 0x1e4040807f0e92 0x1d2665e880e8e87)) (q (w 0x173a65ec2d30c6d 0x33c62bc85ad057a 0x1c2266dc00d19b5 0xdcc12e4709801a) (w 0x33ce165863686e7 0x33d631b85e111c5 0xdca667c213199d 0x1e4121437386f2))) (q (q (w 0x15ec0fd4cf7841e 0x173a67cc2430496 0x33ee3f788c30af6 0x33f609a813b0e35) (w 0x85e10b85770491 0x14a267fc5c30ab5 0x25ac12e4d0188be 0x15e467a496b870a)) (q (w 0x15ec2c78cc099eb 0x7ec1224cc196ca 0x105c1fb4d039892 0x4ec09a883e9a0b) (w 0x34261c68bc29a0f 0xe52685c7cf1421 0x34361658a0f1952 0x1672687cc630495)))) (q (q (q (w 0x4a441f459d83d2 0x16c42ab4d118246 0x18e631c8b9c9a27 0x1e0268ac1190295) (w 0x140c6804d178a06 0x346e2db85d29a33 0x347649a860b0562 0x20fa68fc50b0f01)) (q (w 0x15ec29d4d218096 0xa2449a453b8b1e 0x1b9a691c249049a 0xe4a692c07f00f2) (w 0x349e19a833d161e 0x7ea691c1ed1a45 0xd0c3f24d29800a 0x25fc0a74d2b8ef6))) (q (q (w 0x34b62de862292ff 0xff2327c64f029d 0x2c6c5134d2f8d86 0x161e2c38650944f) (w 0xeea58dc45316a1 0x348c29d807f00f2 0x2d460f687b70af6 0x348e27d85010f01)) (q (w 0x347a698c52b0a75 0x9646894d1f8a26 0x34ce2ec85fb04ba 0x22bc2248ce91a1d) (w 0x85431b8cf505a2 0x332e0948cca8c6f 0x311267ac5a30ab5 0x6c40794c4587ae)))))) (q (q (q (q (q (w 0x343e144822481e7 0x1b9a69ac1fd05d9 0x163209ac1350276 0xf545f146fd8dfa) (w 0x34de22f878097c7 0xbf2657c967195d 0xa541d64d398716 0x8be117839c9a77)) (q (w 0x33d269ec16b0321 0xabc12e4cf5879e 0x114c1fb42af8576 0x34fe1f4855c8577) (w 0x263a668c35719a1 0x33726a0c5bb0722 0x6e41a0833106ea 0x2d942328b0499bb))) (q (q (w 0x176429d4b059a32 0x17ec6744d4396ca 0x163c5828b650bae 0x344c12e4b058af6) (w 0xe1417e85e105a2 0x117c2328b149a8b 0x350c4178cc10bf2 0x2a5c445482f96ca)) (q (w 0x222a54bc4df09d2 0x2c5626f84f71966 0x2a5e2758a970f51 0xcda659c45b07f9) (w 0x44c0a547b98f72 0x27f622d89fc9a87 0x29126a3c34106ed 0x35262fb861d089a)))) (q (q (q (w 0x9726a5c26f03ed 0x16ec3894d4d8162 0x168c2e74d4f931e 0x354e2dd898e9aa3) (w 0x1f1a2ddc5bb0aad 0x34c26aac7ef0ade 0x2fbc1f44d3183da 0x31342c7843f0ed2)) (q (w 0x1c4c2d885d50b9e 0xcc41a08259058a 0x355e08987a897df 0x6b40d284fd1181) (w 0xd041bb8d529183 0x1a7c1764d538e26 0xc141068d028d3f 0x1a4e34982d89a07))) (q (q (w 0x16ea678c59719e1 0x175a2ddc25d04b2 0xe2412e4d598b2a 0x273615b89cc9ab7) (w 0x344c6aec2890b9d 0xbf414989309abf 0x2eba498c25d070a 0xcdc1a58d618b6a)) (q (w 0x35962db85cc9ac7 0x33d26aec2931ab9 0xe246704d6783fa 0x33861ea863a8713) (w 0x17642fd8af704b9 0x35ae1c281ac9ad3 0x10425c4c5751711 0x1b45694d6d870a))))) (q (q (q (q (w 0x2cce0398b3295a7 0x34e266ac50b19a9 0x1cc6474d6f8436 0x35c6137853e991f) (w 0x20fa031c0630465 0xa6469f4d7380ea 0x297a058c0b30162 0x10b404d40318062)) (q (w 0xa662838c148137 0x33ca216c2cb18ad 0x6f45364a5f8602 0x30562888b0e94db) (w 0x332262bc56918dd 0xc4466e4c6f8c0a 0x28f61828a3c9993 0x28225a8c30f16a1))) (q (q (w 0xa440584a0984a2 0x23c60d888f08163 0x25321f3c5b107cd 0x15e431b494d8bba) (w 0x2fd62b18bf48c6f 0x2eaa1f3c29307cd 0x330c5e14bab8226 0x1cc6054cc3948a)) (q (w 0x1e8c1c889349817 0x14ee0f6853a99bb 0xbf2679c06f02a1 0x13f468b4d758bba) (w 0x35de66f83369a2f 0x2e8431b84490b11 0x280c4b54589987e 0x339c5d74637870a)))) (q (q (q (w 0x1414587496b868e 0x339e6a08934987f 0x19426bcc3031415 0xc1c5b34d7b8d36) (w 0x1b6036897e9afb 0x25fe28983911a59 0x34b65e8828f18c9 0xb2c2168a0f1a15)) (q (w 0x11842944d0b8606 0x6d468b852888c3 0x1e4c2b787a29aff 0x1f542b087d69b03) (w 0x15b43ea4b0d961a 0x15a443d4d838ae6 0x359c30c4d858fc2 0x227c274893904b6))) (q (q (w 0x359e1b0870f1176 0x2e226c3c5e105ed 0xe1a53ac52b14ea 0x12aa678cbd119e2) (w 0xd5430c4d8982e6 0x156c2f085a305fa 0x121c1e781070ab2 0x13a444f88bb1272)) (q (w 0x319411b88b69b17 0x162211bc58f1712 0x163c41648b78612 0x30f61418c3c9b1b) (w 0x4c61728bf30261 0x2fce2b6856710cd 0x16c441c8c631899 0x241dd4c4d84ae)))))))) (q (q (q (q (q (q (q (w 0xbf26c7c00d001e 0x30840a54d91870a 0x17c44364c21873a 0x22ca6cac7f71b27) (w 0x52a6cbcd430226 0x26f26ccc10d1166 0x163c53a49bd88e6 0x135466d4a758aea)) (q (w 0x13ac4b84d9b8986 0x52a4b8c4df09d2 0x16c42ea48939126 0x367e240849c9b3b) (w 0x29d46c94da18a32 0x5426d2c7f71b47 0x1cc2b9827f84fe 0x36a62f587e29b4f))) (q (q (w 0x2e126d5c2751171 0x1f926d6cda51b4e 0x2ac3894daf8bd6 0x17c43694db1835a) (w 0x36d62f587fa9b67 0x1d6a6dbc5730be9 0x36946d68db98bd6 0x36b66db8b849b4b)) (q (w 0x36ee28180ad0359 0x2b40d684410191 0x36fe2f587ec9b7b 0x35bc2f080b11181) (w 0x1e541bd83430e26 0x230624081070226 0x914624827103f5 0x9c62748b7083f7)))) (q (q (q (w 0x1ea2549c4c31525 0x85408381131a8a 0x2e842ce83cf1162 0x17c4436852b0aee) (w 0xa2c12e48b19b4a 0x203445887f696e3 0x312652e888a9163 0x1c4a697cd2f0cad)) (q (w 0xb142c483411a06 0x362c3744d03860a 0x370e2f487ee9b83 0x114c4878d6916ca) (w 0x37045568523095a 0x17ac3f687fb09d2 0x266a556ccf1042a 0x22c2678c52b03de))) (q (q (w 0x238a556cda5155a 0x1cea471c3bb076e 0x35144878cf308d6 0x3512487c96f042a) (w 0x194444f8489020e 0x2e842ce83cf121e 0x17ac10a8a390a56 0x227c66b8ba08913)) (q (w 0x350c2f486510fde 0x17ac24487950226 0x12265568da51162 0x28e2487c1890181) (w 0x22c46d284890aee 0x17dc2828cc28913 0x22c42448da8955b 0x168c4ef84848913))))) (q (q (q (q (w 0x12246dc44858c32 0x52a244c4890ee2 0x1f941b08bb90ca2 0x2ab2458c1190bd6) (w 0x8dc51c49df8996 0x22c42f587fb046f 0x196c0a548b18912 0x1c4a5d0c1190e32)) (q (w 0xb1467d8cc38b62 0x17ac66bc6050bd2 0x3bc38e48b19162 0x22c45d08dac99f7) (w 0x345424448b18912 0x228c58c88229743 0x122408c8ba10ca2 0x4644884ba19162))) (q (q (w 0x1ea4556888a9b4b 0x350e6a18aad8996 0x194445187e91559 0x222a556c8231a86) (w 0x29126a1c35517a2 0xfe25f5c86517d6 0x82c29283d70836 0x1a2447b867508ae)) (q (w 0xe8a6e0c4e109ce 0x121a6e2c2d904c2 0x19d410587db1b82 0x464172822b0d12) (w 0x1f6c5e888848fb7 0x46417685431b8a 0x2ecc1ae835706aa 0x2ecc1aa811917d6)))) (q (q (q (w 0x227c36186af0de6 0x196432d89031146 0x345432986510cae 0x22c45d08aad044e) (w 0xd545e847db8912 0x52c32888a31766 0x4645d087db104e 0x13a46d247db8912)) (q (w 0x17c4582886c955b 0x227c61487a9118e 0x14641cb8d150ca2 0x2ab43284b058996) (w 0x2c1658288611a2a 0x1f6c5828d531115 0x22c43fb84891162 0x1a8432c8c0a8fb7))) (q (q (w 0x2c646a14b058fba 0x52c32888a31766 0x22c424481191046 0x2e8619882be9633) (w 0xdbc4638beb875a 0xe5c5828bb306aa 0x2c166a9888b0a32 0xd545e78d4f1115)) (q (w 0x1944451889f1766 0x2c14430814b0232 0x22c408c82e5062e 0x122658c84890fb6) (w 0x1dc23edc5791acd 0x1224458c75b0bd6 0x84419b877c8913 0x318c2ad4b05842a)))))) (q (q (q (q (q (w 0x34042e585c3048e 0x2c422e1c5790a52 0x11fc2d78b1719d2 0x176c2fd85f90aae) (w 0x172e2bc84cb0bb2 0x34042e18d2907d1 0x170e2bc852919fe 0x155c224800d07d1)) (q (w 0x11fc12c83c70ab2 0x14ac2ed85fb0bf2 0x4ec5b44b198aee 0xac42d88d450baa) (w 0x15e43dc83370696 0x17ac43047b9842a 0x2c662658b1896d3 0x1c22605c5eb0f15))) (q (q (w 0x34642e184fd0f72 0x18342ca834b036a 0x12044ca84cb0b96 0x17ac3df88228697) (w 0x2c146058d8d0696 0x2da424480e101b2 0x170e0de8bb68697 0x22ba2e5c1c5176d)) (q (w 0x2cfc2948c4b0b8e 0xcdc0da821b0b62 0x302c2f5880d0f52 0x122407084df09ee) (w 0xed2384c4cb0636 0xf2c1e3800d001e 0x44c4598c32932b 0x11fa582c7a91167)))) (q (q (q (w 0x2458b800f0772 0x4ec69f4b17801a 0x2cfc6b68d190bc2 0x16c410d8251036a) (w 0xcdc0398b05176f 0x12042f5880d0fba 0xc6c3848c0b0996 0xd2c24e848901c2)) (q (w 0x8546c5434b8902 0x7ee15881fa8e13 0x30ca1a5cda10695 0x15e43844b0580e6) (w 0xff41df8c448e13 0xf5c44d4c0b87fe 0x146424e43d780c2 0x17ac1a1878a988b))) (q (q (w 0xd2c67fc48901c2 0x132c4178a388697 0x100420a83fa905f 0x302c0a785830906) (w 0x1fcc27984f500e6 0x165c30644838fce 0x121c0838d6d129a 0x227c45d86c50906)) (q (w 0x1c5c6aa87ef0cb6 0x36b453a87190e1e 0x37c417831b0f8e 0x1f8c244877b01b6) (w 0x1fdc3f287bf0f2a 0x2eda241c34b0996 0x120c19b87b90636 0x1e543f184810996))))) (q (q (q (q (w 0x120e1a587e50f7e 0x120c3dccda10fd9 0x45c1eb44838696 0x6fc460814e87af) (w 0x20be03984f70f2a 0x44c46081bf0f29 0x20be3e3882f090e 0x230624085791a05)) (q (w 0x227c38c865b105d 0x20be4608dad0e1e 0x121c08b84551561 0x148461a85230c9a) (w 0x1f9c3f9860501be 0x1dea243c39712e2 0x1fb4243894d8686 0x1c5c44f86ef105e))) (q (q (w 0x120c4608dad0e1e 0x12241a587f70fc6 0x17e4238897a8697 0xf3c5ce448389b2) (w 0x20b410881fa890f 0x7ee2bc8d8d066e 0x35fa416c119179d 0x7ec6d1482f9a6e)) (q (w 0x7ee07085eb0f16 0x2d92460c4db0e1d 0x20b43f684cb1632 0x14ac2ce86a10dba) (w 0x12042bc8a3905d6 0x36b2416c3610232 0x1fdc3f2882d1182 0x122406c831503f6)))) (q (q (q (w 0x7ee1a5811905ca 0x26743e3431599fe 0x36b438c865b105b 0x7ec18a87f719ae) (w 0x26620fdc34b0232 0xd6c57a431589d2 0x25c61d1839d0697 0x222a4ccca3f07f5)) (q (w 0x33ba51fc1fb0bd6 0x2efc3ff859509f6 0x1e3c3c285f70952 0x165427d8b169633) (w 0x2ede5df87ff1192 0x36451f85f70952 0x12240708b1909b2 0x28fe6d08b6903f6))) (q (q (w 0x145a4c8c1191321 0x1ee258cc403080e 0x28fc0fd87fb13be 0x277e26a8ccc8f73) (w 0x2cf45e1850b0a26 0x2cf62fb8bd1177e 0x36425484cb176d 0x7ec3fd85f70912)) (q (w 0x12b45d54489947e 0x2ebc45e87e29757 0x16b46a98dab0fca 0x28fc3fd8bd106aa) (w 0x12243f68bab03f6 0x7ee51f87b90f2a 0x2aba244c4c313bd 0x1ee661a85230c9a))))))) (q (q (q (q (q (q (w 0x24e2458c1fb1161 0x246430c81fd19ea 0x13a4451889f1176 0x126c5b4491986c2) (w 0x49465e49df9162 0x126c4584a3f8612 0x30a4efc9df0fda 0x47445f4aaf814a)) (q (w 0x17ac41f48bf86de 0x2da65b487ec9757 0x1042577c68d15dd 0xa3c389441186e6) (w 0x80c34d4bb7875a 0x302e0708d968d37 0x12b43058b8f0a3d 0x182c5d885168a3f))) (q (q (w 0x1afa28bc6210986 0x116c1fe8b8f8fea 0x32f61ea856b00e2 0x335e0a887f50ca1) (w 0x174a34dc11d0d35 0x1a82677c75108c6 0x2ece08e8bb318e2 0x36f40d284a70359)) (q (w 0xc8460644a78156 0x23246d5852d069a 0x28e2190c4c308e2 0x9742da85171192) (w 0xd041988377057e 0x31c62408519067a 0x1e8a67ac5e910cd 0xcf43fd4cff8bd2)))) (q (q (q (w 0xac445087ca9a07 0x1e6408e84810a2e 0x227c5c845178b6a 0x145c145851f0dd2) (w 0x146430285e91196 0x16d43cc811d09d6 0x29aa28bc7e5126a 0x24d428b881d1a5a)) (q (w 0x142c66f45178fca 0xd041988ccd04ba 0x255c1c18bdb067a 0x2843218af49197) (w 0x122c0b1843b0082 0x1b7415381990336 0x1a9c35083990cd2 0x474101869b1456))) (q (q (w 0x228c3f4404186be 0x5740188a4282c7 0x666238847f02b6 0x66e220815b0049) (w 0xd240cd81990f01 0x17dc5df834712ae 0x3f45e882950516 0x27dc2e385568333)) (q (w 0x2d2c0158035018a 0xae07e847f0062 0x155c01785c70189 0x177c5bf89dd0ec6) (w 0x3f40cc802b0bc6 0x34b42da83470692 0x2f4414a828f0516 0x26743b8402b9172))))) (q (q (q (q (w 0x147c153874d0056 0x21dc5e8828b0732 0x24d413c85b50082 0xd243c584eb10fa) (w 0x1944353835f023a 0x208c3ee81630dd2 0x1fdc3d4896b101a 0x106037874c8057)) (q (w 0x2a20cccbb9133d 0x347c58740a9809a 0xddc5ba419b92ae 0xc84675443b8682) (w 0x9a42e9432197a2 0xcdc190451f8b2e 0x147a190c98f0b6a 0x41423f451f8882))) (q (q (w 0x3c004800d0772 0x2eca2cbc59b132a 0x7f460c45df86de 0x542334c2f505ee) (w 0x1a4c0a8469b9a5e 0xff245cc0e10d27 0x17e44ca47238e46 0x252a4cfcb651982)) (q (w 0xbaa4a5c3d50406 0x3646444a2b86aa 0x11342e94b7588fe 0x2dfe22f8d01089b) (w 0x306629f8c6d08fd 0xcc438982bf1a35 0xc861c383208663 0x16cc5d7851f1259)))) (q (q (q (w 0x2ebe27d8bbe8a3f 0x31b626588c91b69 0x1d1a660c51319bd 0xa7415385d308c6) (w 0x337e2f487d48e8f 0x1ffc58b84fb1a4d 0x31d2675c9570996 0x30fc3ff81751806)) (q (w 0x3c44ab84cb0692 0xb94533833519d6 0x18142f488828fff 0xd8408c81989107) (w 0x35d45a086c68333 0xb8c1ea831907f6 0xa2c2ba8b7b10f6 0x16dc2e985cd0512))) (q (q (w 0x11fc1de899508be 0x2d062ed849b0eea 0x195c43d83bd17c5 0xb840a88b89144a) (w 0x15cc0398b4101b2 0x18144678775126a 0x312c464852f068e 0x126c19e85f90b1e)) (q (w 0x28a25a0c4cb16ca 0x227c37a848b13c2 0xe0c5ed49e187aa 0x130c26a8c4296f7) (w 0x33a4486825c97c7 0x163c2ec85fb0b3a 0xe045e3459d8af6 0x1c0788c228703)))))) (q (q (q (q (q (w 0x31d42388c0102ea 0x95c1a48957187e 0x1e53384cb126a 0xfb20bac6750e05) (w 0x73c14a84510152 0x140461f86211a02 0x16dc22f840b0806 0x15e45338347126a)) (q (w 0x24d415885b70baa 0xd2424d845f0902 0x267a054c4cb1472 0x80c31c41cf8b3a) (w 0x80c1ea863887db 0xe062de83808b3b 0x4122dec33d1b69 0x194461940d581aa))) (q (q (w 0x77c45c46399772 0x18e61b086388e07 0x19442ad889f090d 0x464452814f03fa) (w 0x22e627b8c80890f 0x31c2486c56b0b39 0x17ac61588cb9196 0x2f6c6608d5a9803)) (q (w 0x30066008a6a9807 0x28bc5e88355108d 0x144c66a4c238f4a 0x31c64ab87f1161e) (w 0x8a463ac50b161d 0x1e8c66e8bdb0453 0x360c2fa870f02c6 0x32064ab85e90fde)))) (q (q (q (w 0x201c3f78d790939 0x17ac6008c810bd2 0x7246be4c018902 0x33563658af49903) (w 0x337612882b70049 0x115425886cb188d 0x33ae2918521186a 0x340622b84b70a49)) (q (w 0x2ba268ac29f0741 0x2b6a574c7ef0c0a 0x193422a86cb15ea 0x1bbc55a8c350a46) (w 0x17d438787171176 0x13a43c38ae91036 0x1fbc4388d830692 0x216443488310faa))) (q (q (w 0x20c660085eb0bd2 0xcf428b8ced161d 0x232a574c95705ae 0x330449a4c018bd6) (w 0x33b463a8cda99db 0x1f843e3879312ae 0xc8619087e298eb 0x2942114cced0451)) (q (w 0x3452676c1630dd2 0xcf45c24d1586ca 0x23242de4d1b8f96 0x16f62978605119a) (w 0x17ac3f288cb0ff5 0x29f428f87fc9a4f 0x29f616b88cb15d2 0x349c53e833d104d))))) (q (q (q (q (w 0x16f62de84c309aa 0xef42e988990575 0xd0453a8c19057e 0x176c2ec858f067a) (w 0x1cfa15dcb650bf6 0x114c2e982b708b6 0xaec3f289350a46 0x163c30985a30bd6)) (q (w 0x1c3c45d85bd09d2 0x17d438b86ef0d8a 0x31c13980248577 0xcf41988ccc804b) (w 0x1bbc59382ba8bf7 0x16f427485f50e2e 0xaee4188d1b0ae6 0x16f651282e108fd))) (q (q (w 0x2b6c14e82a719dd 0x16f44ca85b70ae6 0x181446787fb126a 0x176c464858f0a5e) (w 0x174a39fcb650bf2 0x1c5c14e86ef17f6 0x2de244cc5f515b6 0x16dc44c855f1abe)) (q (w 0x1f1c49a85bd132a 0x17e42ed85d90b1e 0x17ac39f84e916ca 0x184c2d18898919f) (w 0x28962fa870f1176 0x163c53a87f10ad2 0x233c2f5873f09d2 0x28962748a24919f)))) (q (q (q (w 0x2de449a85af1abd 0x16f44ca8a250abe 0x17e42f5873f119e 0x163c5b285d90bb6) (w 0x1f240b186e88e7f 0x31d46cd851f14a2 0x2ec2467c4ad0fc2 0x2b6c423829d06aa)) (q (w 0x29d42d987f10ad2 0x28962c787fb199a 0x157c42387371131 0xeec49a85390b6a) (w 0x221c0068009001e 0x24d239bc58f132a 0x25942e948878b6e 0x2b6c38b829d0dde))) (q (q (w 0x156c6c248998bea 0xa2c144843f0886 0x157c2e785cd126a 0x289439b88871132) (w 0x135426184ad0b1e 0xa2e39f85eb119e 0x17d42af8d510c25 0x1bb414e88bb0e22)) (q (w 0x13a42908a810dd2 0xaec39f828b095a 0x2da2145c8310b1e 0x173614582bb867a) (w 0xe8a39bc2b704b9 0x17d438c86b10e8e 0x265439fc5b70ae6 0x17ac3f689350b7a)))))))))) (q (q (q (q (q (q (w 0x163c5b285db0bf2 0x173440c87d31062 0x1cfc49a47478516 0x163c3a38be31b7e) (w 0x173440c87d31062 0x2b54695428b8516 0x3c1dd8cb08b9b 0x130c0068009132a)) (q (w 0xc1c1d6473f89aa 0x87c17a47478392 0x1a7e101869e9063 0x11fa443c573108d) (w 0xd54520489981fa 0xc0c0958d0c919f 0x540be496581fa 0x199c32d80df02a2))) (q (q (w 0x1af635e84bc802b 0x292a512c07502bd 0x19c4d24a4180ce 0x2696559888480cf) (w 0xe8a525c0ab19b9 0x13a43fa4a518546 0x184c14385a894eb 0x2ace31286b494fb)) (q (w 0x2e2256ac5eb0fe1 0xadc2534b2783b6 0x12c425b8ab096d3 0x2f8e28c828a9763) (w 0x17ac465c8cb1a05 0x14640aa8a3897f7 0x1c244334c7597c6 0x145c4134709900e)))) (q (q (q (w 0x1eb228bc19302c6 0x2cf2433c7991846 0x2cf66388d41126a 0x24d404081b71425) (w 0x219c59e87fb0ea2 0x116c3fa85eb0a2e 0x114c63a870f17c6 0x17d438b86ef0a46)) (q (w 0x82c0ba85a88a2f 0x47c141889118a2 0xd8426d825b0c32 0x227c5f1822714d6) (w 0x31d42fa870f1176 0x31d4535411f8a2e 0x96e448887a82eb 0xd545e888911011))) (q (q (w 0x36ac1908a0b073a 0x96a190c9010902 0x20443fd813114be 0x12b428c82270642) (w 0x23d409887ae84b7 0x4c640887510ff6 0x96c09887f51679 0x148c290845b113e)) (q (w 0x1ac45f181750bd6 0x1c5c377870f0e32 0x4c608f8c750bea 0x1c3c3fa85e90e11) (w 0x47c5f181310bea 0x22fc5fd88cc823f 0x1484256860502c6 0x2d445e58dae8263))))) (q (q (q (q (w 0x148c229857b0b1e 0x47c5f187170dde 0x2b42df425b8bea 0x6dc04089771426) (w 0x1fec16387db0ba2 0x23242f587950e76 0x17d42bd858f16a2 0x116c256813104b6)) (q (w 0x2f8c291852108a6 0x17d438b86ef0e1e 0x1fc2098c11f0a5e 0x89c48087e30b12) (w 0x227c24088910bd6 0x2f8c5a885f50e1e 0x1e5208fc131023e 0x206a098c1551992))) (q (q (w 0x4c43f2425b82aa 0x2fd4439413196a2 0x24d43ca43218b02 0x2fd411487ee8a2f) (w 0x168c2da851718e2 0x2efc1ce83550c42 0x2d4a114c9570bee 0x2fd451486870506)) (q (w 0x2043a845898642 0x334443d82a51072 0x16ac56d839d17ea 0x340434386cb0e02) (w 0xd2449a878f04f2 0x22143fd8871061e 0x51c1d88be30452 0x138427384e909be)))) (q (q (q (w 0x1c64358811f09d6 0x1c5c377870f0dea 0x5d62f581750bea 0x12b42928b4f15b5) (w 0xf12114c58f1192 0x661fe83f70032 0x8a42d4cb5d0be9 0x2d4409887fb0453)) (q (w 0x5d42f585190af6 0x47c27584e917c6 0x145c1658a088263 0x89c48087970f2a) (w 0x28e446f8a6882eb 0x13ac09885eb02ea 0x299c5f1811f09be 0x5d228bc11f09d2))) (q (q (w 0x13ac26f8be30bd6 0x32d20bac131023e 0x5d4664857b0452 0x47c27584df17c6) (w 0x1d020bac5170262 0x20442f587fb11ea 0x2f8c098851702ea 0x47e6d0811f09d2)) (q (w 0x24d2098c5e90ed1 0xb2c18083470e6a 0x8a619e87fc82eb 0x1daa28bc567023d) (w 0x22fc43d47099162 0x2fba39ac8090f4a 0x309439a855f0ada 0x1c2408f84811992)))))) (q (q (w 0x36bc28b8c0117c6 0x1cd628b8ad48e13 0x1c26384814703f6 0x8de5f1823715a9) (w 0x108e211841f0a71 0x24e211bc517046d 0x1cac29186d907e2 0x13a448c88eb0dd2)) (w 0x17ac3f187fb0fe2 0x8dc384811f0abe 0x2378a2e 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,19949194611137382822494212),(3,76472970819346084859461753),(4,119860593524869),(6,119860593524871),(7,119860593524883),(8,702641815212294172),(10,1950074583315062789),(12,99143871166988698312605766),(15,8412530502476195242009),(18,62871669684264296399380622),(21,5172640904625692519671333162508340),(24,108313439338637),(32,79172890468361),(44,59847953106111429574983815),(49,10920940892388331929607),(51,1261037035473543173),(54,19647332181198187853430801),(77,130302598054029),(84,5132014198391501920817461051990103),(88,8523413693229088104591),(90,113260906021007),(106,6641530511650326749316),(118,968373436358566035),(121,55616823417928518548504709),(141,1396163716931960851),(143,1139477233158332503),(144,212945636025492529259076435972),(147,689133764974657566),(152,125354527105048),(154,9297983259302731743356),(161,963857191877664901),(162,7896021713497137275014),(170,1008912431551160473),(177,1860034479222349855),(186,1148557005482795177),(204,4685864843627626569753),(205,1148557005348397176),(207,67405731727066671241920652),(208,563003285842878486),(231,1139548709803753641),(235,421967749342159459622661945971799740268548),(236,1720444884026662999),(238,89464348029149190027550728),(241,10773348927599370608644),(243,8560068465856640852101),(253,9335092931777203462169),(256,12101532542244747280389),(260,10846928735012546469894),(261,10847144907794660253702),(267,69823915520285844989608071),(276,1139510773430091830),(277,1491011),(279,292768062317428744),(283,9334872255393382015063),(286,833265998501306502),(295,1769972931565568044),(298,8781695134059420057773),(300,1040433780048076967),(301,68917036674623336392458304),(302,12483674284),(307,105015844151461),(310,130857454665901),(312,572010485164728342),(318,10551960975468025602070),(319,544992731194359816),(320,1648378493358686257),(322,9961593115210722435078),(325,1139533862302326871),(332,1148538315932745878),(343,102266461036689),(348,106115355779241),(349,139103254880352),(351,12953534641),(362,1148542163887808659),(375,945879886450987568304639893526),(394,1855552871975321687),(400,1612415117617307735),(404,124258908332187),(405,2555846082063747991168796903096350),(407,12953436317),(408,1139540462057152705),(411,16979968157),(415,1148555359033942175),(421,122106193731489567728869417),(423,1135012671294636187),(425,138550546129052),(437,1720444882952609823),(441,106115691372716),(442,106115691282591),(443,140200686117036),(448,1148541613930717359),(450,105015642783903),(451,140200551833772),(452,140200551743647),(457,77078356052838589796892830),(458,76773873924016205959708820),(471,80273342496835),(472,548888),(473,991299),(474,108311694327940),(475,109411205955716),(476,116008275722372),(477,124804368744580),(482,1459221259950268420),(486,125358017388676),(491,51682885181447),(494,12027736550504854511622),(499,8818507533770757832839),(500,117661570228358),(501,126457663250566),(502,31435871731111196889522201),(512,15053020595190753755202),(514,112709740839044),(516,113809252466820),(518,12101532530699741241369),(519,120406322233476),(520,8523265057949247438998),(529,1044961022799651021),(534,1031424932129742981),(539,1612345848116158543),(540,12987985065750416711748),(541,17114833089),(545,140201759989950),(550,1062972121566273712),(558,262472305868950137102397882384),(560,8302034753246746378385),(577,1139532766213562525),(578,7748727289405614060789395989651518),(579,589329584920166268654061821960),(580,1139532215585505332),(593,1144052860663341242),(595,345764107516461582118808967110381446242440),(596,140204713017569),(611,1139532215585316984),(616,1013431975707672733),(621,1860056469454905366),(636,1148548761762881695),(651,1139477233091223639),(655,140204712779959),(662,15436906723),(669,1139536614974202025),(705,15089828501747556081668),(706,572023680109625406),(707,154488296628246),(708,59487618077575848663061454480952885314),(710,1639370194458083372),(715,5132036482521614609736889760186520),(718,3837386685925653028889),(719,8449626711987856973988),(720,1135037413527748780),(724,23690420328),(725,1648386740299874350),(733,77077581330138582339649705),(734,76473265985273361249894581),(735,1144045712428351662),(737,1013431976714297489),(741,1013431976714281105),(742,139092516306972),(751,38386604753960420403027993),(761,1819522427232485428),(765,76473265935727167876374580),(769,9408974512256620175567),(786,1751936540138848260),(787,3481897),(788,1769950938648330244),(789,140202632290476),(790,3449113),(791,1751958533056086060),(792,1823994134176776196),(793,1842008532686258180),(794,7748447747163028619411),(795,549700692145356836058130727057),(796,38386604798997516188327944),(797,314467903397401868480129982505),(798,3547445),(799,227055460081734),(801,3318031),(802,3350799),(803,3481873),(804,3547409),(805,3252501),(806,1585336894333083677),(807,3837283092686849622024),(810,2629913),(812,3514649),(813,3547417),(814,3318043),(815,3350811),(817,3416349),(819,3547421),(820,470472832268456805746699124823),(821,3547423),(824,3350821),(826,3252519),(830,3449129),(831,163279154626568),(833,3547433),(834,14352044320389790793794),(835,14499618272979467206722),(836,1783483730447679532),(837,1819512527466643500),(838,1842030525603495980),(841,238710573137821704),(842,3449141),(844,2150190453584585897409895756611588),(845,3837283093786361233416),(846,1400689310483095607),(847,4058752127205888040982),(849,3547447),(850,1261030437329993745),(856,3547457),(857,3252549),(859,3252551),(860,3318085),(862,307041169708493860410606764060),(864,3449161),(865,3481929),(866,3514697),(868,3318109),(869,14942340130748496445506),(870,14610298737421724516418),(871,80273342496875),(872,756685010740740136),(873,1026900988382969956),(874,100615985537171),(875,544758600885731275451612209160),(876,3449175),(878,3514711),(880,2515281262251981717995589676318748),(881,864771401797632064),(882,175926222856209),(883,1134987379439861884),(887,3514721),(888,1143994578694602878),(890,3383655),(891,3449191),(892,3481959),(894,32947139744644019507281964),(897,3726481016211514793992),(898,963850593599782998),(901,1035908187637710950),(902,684627416702812184),(904,3449209),(905,16980123822),(909,1008886589873487968),(910,810728206269186100),(912,3416445),(913,3837283093786361249800),(915,3137889),(916,1139541563179573456),(920,83572547723273),(921,725163654659670032),(922,9335088428175495798871),(923,102266461061265),(927,1139536614638862500),(928,1031424932129874068),(929,6678482547141717557264),(931,7121298996998213673105),(932,76167972019532010070442038),(933,544992735825420310),(939,950360688592978068),(944,824258248953725061),(945,68915560935102388437680265),(951,100617461989529),(960,119860593524856),(968,77077802650529023699435670),(974,711649014467035166),(984,13208413748962578186278),(985,13909313428480787251208),(986,193520556802065),(987,1031423831812808851),(988,980554901272097694702830632989),(989,999917328870719511),(990,1148524020201070752),(991,572004985794191385),(992,13208413748962577801223),(993,138003474841748),(994,4685909891719199383574),(999,824242854582845560),(1012,1396163717603188767),(1018,227056064118871),(1023,76472970819332337273086007),(1024,238048428613654),(1033,9408663734191356371094),(1034,210560637919254),(1040,21476401217),(1044,99517681868945),(1045,69824827285535),(1046,10330987421572742193174),(1047,68010194902612202904330360),(1048,8523251547150365376647),(1049,623990997887383082222459519124),(1051,1071984270032773325),(1053,77078282130749907755303060),(1055,80273342496888),(1057,9408668240540568223894),(1059,66527433334846),(1064,981902380337037398),(1071,14905541226988472623148),(1077,2150175607069896720337866884235308),(1082,1652879341253935148),(1087,1148557008301383839),(1089,1139536058507010144),(1091,66524816064553),(1095,175926222970911),(1096,188023401332823),(1097,194065480204308),(1098,3579091739243838603272),(1099,855785096552554646),(1100,990907379897245849),(1101,3468379737509561810952),(1102,12618009843414641926169),(1103,3383639),(1104,3800452665381587591190),(1105,3383607),(1106,2287643984011888607240),(1107,154485544902678),(1108,279253415144636436),(1109,1720444883153903647),(1110,11437274089914821238809),(1111,1071984270166614182),(1112,1139537711398584407),(1113,423386195809214472),(1114,423386195406536712),(1115,8523427204028507168921),(1116,4685864846374794895368),(1117,3383679),(1118,391848905870336025),(1120,1697926882869567510),(1121,1067452076055625780),(1122,9297884160865784561694),(1123,725145517147291678),(1124,140204712960220),(1125,76471679101357827199524916),(1127,115461677079162466772238463),(1128,12953493678),(1129,833250051756654632),(1130,436900847076171846),(1131,4685968444013859700798),(1132,76171550976138523995766814),(1133,1148555358362935455),(1134,3800484194429417340950),(1135,1148518522441425049),(1136,1139538264443338948),(1137,70126220757662196286144644),(1138,2892097),(1139,3579091732649453535280),(1140,31434469665959508711882777),(1141,1720444882952658999),(1142,2629943),(1143,57429843203460139597349006),(1144,549711874229559411913618800788),(1145,84122639728692),(1146,1143998427991883828),(1147,262470492037476332793191841836),(1148,140203773083820),(1149,7932928714643804070023),(1150,109413554888838),(1151,9408708773486836048025),(1153,3416373),(1154,7010591510958125162646),(1155,21542936680),(1156,9335052421375286984858),(1157,1144045712428294318),(1158,463918594066292761),(1159,53198639728297634123858056),(1160,227055460081686),(1161,194070111248406),(1162,126457663250599),(1163,125354527137816),(1164,1022608598670229528097451417655),(1165,27649384510),(1166,35738289102886),(1167,69823350890534),(1168,2629929),(1169,1017933926738911410),(1170,274854729019115366590001463342),(1171,4685896380920317075478),(1172,3837359667078345834504),(1173,3837359668177857462280),(1174,140204713033950),(1175,572008833883758630),(1176,574467049234049460290119262358),(1177,1860056471401144375),(1178,16980025518),(1179,828762948898160788),(1180,1540300898059345990),(1181,1139531116677685405),(1182,1441221704109449264),(1183,194072325898302),(1184,572010484359217183),(1185,572010484359241759),(1186,648584321401495593),(1187,1126024165750956215),(1188,1148545463832068262),(1189,463918594066292758),(1190,1139516820676837404),(1191,828761849185247365),(1192,23689961534),(1193,436900847075991614),(1194,869295895300268177),(1195,17114833101),(1196,140204578291884),(1197,1071984268556165296),(1198,8781695131860396802182),(1199,1441282738213224513),(1200,31435023104310517017395208),(1201,153941761531912),(1202,1144014922814054553),(1203,1787965337157812228),(1204,12101519014403300991001),(1205,140204712583349),(1206,1261030437330010129),(1207,153941761531924),(1208,14906410433264178700329),(1209,1044961022798503973),(1210,12101532525202183102489),(1212,12148129949),(1213,75566055071195379098968221),(1214,9408830389920510238877),(1215,1148555357825917087),(1216,92368640614409),(1217,154487894016080),(1218,3579082725447514095624),(1219,2398324448454548594696),(1220,56829324605287432133439569433671221335),(1221,1148548761561579679),(1222,1261038134985170951),(1223,140204713033918),(1224,819741999438700567),(1225,153933305774085),(1226,125908712800453),(1227,153940822007830),(1228,99140034721629317116772360),(1229,1044961022799282309),(1230,153934379556886),(1231,1139536614571753641),(1232,292760365736050696),(1233,292760366809817110),(1234,210023767433310),(1235,10920927384338228887560),(1236,1265541734411264025),(1237,62870636653085369849487502),(1238,1261037034399776787),(1239,7674624745369370738828),(1240,67102504256071074493677710),(1241,69825498456095),(1242,120960373522453),(1243,10920927384338228887577),(1244,9371909852130196578344),(1245,137454121574547),(1246,6567757048903082606739),(1247,108203325431501441642864647),(1248,1720444882482896927),(1249,176478126571600),(1250,130857454641328),(1251,1396151622304055327),(1252,10920940892388331929625),(1253,7121298997548305088657),(1254,7674633752569565028488),(1255,197370860912734),(1256,77077544414117043620905126),(1257,968374535333118072),(1258,106115020210300),(1259,896317493198864519),(1260,8781695141208258961583),(1261,4685909891719199383577),(1262,828761849185206425),(1263,1139537711398125655),(1264,1022594089789736408351708528727),(1265,7121271975400583848096),(1266,106115154485408),(1267,71937838568131166416920721),(1268,8523251547150365376687),(1269,71335183677961894102401192),(1270,1612398074985766950),(1271,67798375979968114178987276804064550971),(1272,9408708773487305965734),(1273,1044962122310688903),(1274,9408911461310067622054),(1275,1022418282630906004),(1276,1067447680156934276),(1277,127008962560166),(1278,12101532540045590077457),(1279,623989487800123290906336002184),(1280,1130533264211607716),(1281,67102393539577835217404049),(1282,1135012670959091868),(1283,8449437547608159715461),(1285,1148557005549920437),(1286,828762948898250902),(1287,828761849185280148),(1288,9408668240540769550486),(1290,100617462030469),(1291,1148524020133961878),(1292,140203706032305),(1293,8301904129064263057567),(1294,1071984270167023814),(1295,623980117149097099099533393950),(1296,140202632208556),(1297,9297978755151536250903),(1298,55616491349509745386070151),(1299,140202632118431),(1300,1612345298226176038),(1301,170437120548886),(1302,1144039658134380649),(1303,1026907584580100126),(1304,1026920778719633462),(1305,138553766936697),(1306,16913301625),(1307,125356406153316),(1308,15302295673),(1309,1026919679208005684),(1310,1139516820879122592),(1311,1040432130579177619),(1312,1261030437598470149),(1313,7047444454062500708488),(1314,140204712902846),(1315,14647012062339038109700),(1316,1720444883154198590),(1317,62871669679760696973426833),(1318,1585320401323122719),(1319,1072087508416986776079123554312),(1320,175926222889001),(1321,7932901679850289528979),(1322,1589840493758914615),(1323,1148555359436914878),(1324,572010485298987070),(1325,1396149973036507155),(1326,175930383802399),(1327,1040432131384615062),(1328,10551960982613777358867),(1329,9408843898520101027960),(1330,1148557008100139167),(1331,139653278580857),(1332,125356540370998),(1333,125357211459648),(1334,1148541614802854033),(1335,29058670640),(1336,13208337187766832390185),(1337,128108541542441),(1338,1860056472005386327),(1339,125358687854678),(1340,1004420928095117432),(1341,14942159953224739758086),(1342,115465919361872275654164543),(1343,62870636594536924620849285),(1344,436900847075991600),(1345,869299193969549462),(1346,120960708673605),(1347,1396185707164459033),(1348,15301845112),(1349,16913301624),(1350,968361341193584760),(1351,210015244132399),(1352,1720444882952527919),(1353,139103053660280),(1354,519972560299795235629690440237428496515116),(1355,9334876726006049923159),(1356,10920940888539839766533),(1357,9297974246605583335548),(1358,1148539963723669685),(1359,9298127387684947132540),(1360,1612345848115683335),(1361,13209454081026391023695),(1362,106115019800604),(1363,544992731194376200),(1364,9298163434072474353694),(1365,1148545463832150192),(1366,15237582615368918556697),(1367,62870046294216368882516103),(1368,168797668150216573936684183442075429158916),(1369,1463706163987136516),(1370,1720444882952659003),(1371,140203236507838),(1372,19932323944),(1373,4464580462741496823816),(1374,120960709066900),(1375,175926223003679),(1376,12101532530699875459097),(1377,14094897809208430542927),(1378,175930383802427),(1379,19949194611138482535448580),(1380,108312969494662),(1381,12101532540045589946385),(1382,153941761663001),(1383,1139536062197825600),(1384,544992731194376212),(1385,31433842382078812268691473),(1387,120960708026389),(1388,990910128676315293),(1389,66527433334832),(1390,7932955736241568268447),(1391,1396146123605008409),(1392,886453928013460628651850924038),(1393,7637744768021773295756),(1394,1040449725315408017),(1395,855784546460033047),(1396,631425891271900909063775977527),(1397,194065480204296),(1398,269902968788186869195566759980),(1399,33551602663459632861003820),(1400,18858123326),(1401,89464348038150891455676424),(1402,14905446628855839596585),(1403,1044962122311065775),(1404,572008834085142576),(1405,31434469665959508711882760),(1406,1148548762098712766),(1407,16912416869),(1408,1148557008100057269),(1409,29058670654),(1410,1261055727171264537),(1411,122060220711062),(1412,67962582286406772106685809587392741382),(1413,1400689309610598431),(1414,1035953269896061033),(1415,1148557008100040863),(1416,1139538264174731440),(1417,1477288986652753928),(1418,76471679358062456069611551),(1419,8412706209390170570900),(1420,1008928926440464542),(1421,1477295590098141252),(1422,122408425186410819356295234),(1423,119688342092277903713206338),(1424,13909417045358889328681),(1425,25703227454),(1426,31433842382079911780335624),(1427,129757876101157),(1428,9408965499558397796542),(1429,1585335794821480477),(1430,1130504673687797908),(1431,999917328870326343),(1432,999917328869679127),(1433,3579091732647842619412),(1434,99515802632220),(1435,35738289102870),(1436,574474002033395901436303573126),(1437,7674633752569565028492),(1439,8523224525002509770911),(1440,626466879183425433688494514263),(1441,572013781887410217),(1442,53198639737299335484866695),(1443,7895918079571503816727),(1444,1396151622303997977),(1445,130307430326404),(1446,1477290084553752584),(1447,129757941997617),(1448,1139536611954204825),(1450,7674638256168252850309),(1451,175926222888977),(1452,1585320400517718047),(1453,53199193144132843315757192),(1455,1747456585514975276),(1456,193520556818449),(1457,828762947890700311),(1458,139105000005852),(1459,1139516820946346144),(1460,42207532655818064186526380050776989832),(1461,140203236270257),(1462,1044961021591658672),(1463,31435871776160389450563592),(1464,105015844151468),(1465,207264452165712),(1466,93096623194273018526859317),(1467,57430433512784046031290513),(1468,126455112474729),(1469,140201625657503),(1470,8449491592453157101716),(1471,8707876633667238756512),(1472,68915560935102388437680260),(1473,120960977502356),(1474,98967321780264),(1475,1044961022799421613),(1476,129757876101284),(1477,55616491367525793297211525),(1478,6752265023136403062824),(1479,180876575752279),(1480,1540287703718486038),(1481,6004063715513162776193889242218504),(1482,33249297426092078395867158),(1483,58337718276893112024162344),(1484,227054990180374),(1485,89464348038143194538647559),(1486,1540278906014588953),(1487,8120721449),(1488,16980123825),(1489,1126026915805282482),(1490,1261037034668236822),(1491,38387195238940657437827097),(1492,140202632265903),(1493,80273342496821),(1494,99516138307731),(1495,1148555359436939483),(1496,168797668231353639991157475904853425307652),(1497,26296424220610443178385433),(1498,4464580488032411901977),(1499,9334921797191997907104),(1500,1860034479021023257),(1501,2576128491667288936085707345477676),(1502,68009715161149554038136982),(1503,140204511650014),(1504,38386973864503722820165663),(1505,1139548159443722414),(1506,1697914238821498888),(1507,1148548761964372158),(1508,140202833731774),(1510,6789194545579406041221),(1511,1540300898059345942),(1512,140204712976574),(1513,1585336894333091871),(1514,1477295583722520584),(1515,1031445275040972933),(1516,1148548761964232863),(1517,140201625632927),(1518,1697904892972556313),(1519,1540287703248216083),(1520,1441187619047546897),(1521,1139503072822435927),(1522,8523395679382683246727),(1523,1139538264443338916),(1524,153933305790481),(1525,1139516821349007520),(1526,14093884482798926438455),(1528,8191322758109539254407),(1529,126459139006569),(1530,1612349146651205719),(1531,47833118335007),(1532,1040457422433755271),(1534,1071986467646464175),(1535,1040457421158686884),(1537,140201625485471),(1538,207264250781766),(1539,1720444884026400823),(1540,7563957791726800871560),(1541,3468379728164115685401),(1542,1148557008368713906),(1543,1148544913673478303),(1544,76166975773704256911294488),(1545,188023401275414),(1546,1148557007630278815),(1547,10773348927599706152964),(1548,4787215711312213245700121644335272),(1549,9408965504507206557855),(1550,6004316231099598000573751083728900),(1551,824258248752439446),(1552,792366256702326462952864161812),(1554,1144031963700273247),(1555,125359358943328),(1556,1540300897387995167),(1557,15302656096),(1558,138553498476640),(1559,138552827387990),(1560,124809335308436),(1561,1261055726500126728),(1562,193520556818509),(1563,2150175605558518084890695901233196),(1564,10268639318),(1565,8053768216),(1566,274853518764904977228000968708),(1567,1148557008301367455),(1568,1134986279256858705),(1569,1008926177124515936),(1570,14362542177),(1571,14906410421716555063337),(1572,1441291526788882463),(1573,139104060407987),(1574,574474001590633498625774551209),(1575,824258249356419222),(1576,188025011888207),(1577,105565197295772),(1578,8560329705974398263431),(1579,89464975227449398050234376),(1580,9408965508355497320620),(1581,170978420645919),(1582,35737819144214),(1583,990907379897245829),(1584,1071983720074371111),(1585,117661570228361),(1586,140203236565158),(1587,1071984270166999175),(1588,8412539555860442194052),(1589,869278299288141848),(1590,9335083949318839713913),(1591,9334935305786890158132),(1593,1387137824704405529),(1595,1071984270166999111),(1596,8191210140627843072027),(1597,69217054412140212074381445),(1598,1062975421308764293),(1599,1540287703248461831),(1600,1139516820878991505),(1601,10920940892388331913241),(1602,62870046285209169761992837),(1603,38387859353261304466300969),(1604,93096623194273017586163732),(1605,12987079838376689066064),(1606,154487222747158),(1607,292760366809817108),(1608,3837215527698396643336),(1609,126457663250575),(1610,1720480069539602523),(1611,1720444883556900943),(1612,20856405592772658254225414),(1613,30225949706249592599789572),(1614,12101960385859286278169),(1615,1540300898462031959),(1616,12987985065750416695304),(1617,9408708772937214402710),(1618,76169447754543311553478708),(1619,8560329705973257527431),(1620,7121271975400583823510),(1621,9297992278594801811480),(1622,140203236565190),(1623,2150098845719631791801134055735300),(1625,12101532540045724098568),(1627,140204511649982),(1628,1148555358832697527),(1629,12101532534548031938567),(1630,3800466180030907883537),(1631,623966514704295407736429379608),(1632,140201625510047),(1633,139104261824705),(1634,129757876101316),(1635,6641575533349660557364),(1637,9297875169613139968124),(1638,981897982156111924),(1639,7010591510957722427527),(1640,14905446628856175190060),(1641,1135026966690889852),(1642,2150158270771006118245676664365097),(1643,3800452665379574153224),(1644,1044961022799356073),(1645,981897982156013608),(1646,62871669679760696772010126),(1647,125355600846888),(1648,38387195238940657437827113),(1649,59243416400319521383055493),(1650,68915523942520203527618660),(1651,1148557008704020639),(1652,12483698857),(1653,58492522448082075190214605979469029405),(1654,3579082729298489434143),(1656,1044962122512277637),(1657,153933305774097),(1658,126459139006566),(1659,55617081744409742328144007),(1660,455616342612931225477283119236),(1661,6641535013599545688116),(1662,8264965591174996852832),(1663,125354929758238),(1664,193520556679197),(1666,12101532537847171039300),(1667,824246153117728888),(1668,9408979025751315046583),(1669,77077470433476616742142072),(1670,9371774752393350267028),(1671,1035927981732978822),(1672,716156463525953656),(1673,1044962122311000230),(1674,1441221704109383721),(1675,1013432525396369528),(1676,1013430876330262687),(1677,1139503072822165544),(1678,9335047911177784303785),(1679,1148540514217484408),(1680,752181411314696312),(1681,1148541615004549240),(1682,9297920205609078169724),(1686,1148557008704413871),(1688,1139537714687156393),(1689,9335183032362355490985),(1690,170435509936150),(1692,6752310067929776644246),(1693,7121271971552091701391),(1694,66499000473372251483439244),(1698,70126220757663846895968406),(1699,140204712665279),(1700,140204712779966),(1701,98967322140804),(1702,837764099362381959),(1707,711634717660880919),(1708,1139538263033880752),(1710,129757942767783),(1712,1148557005482746028),(1713,140204712583325),(1714,1062977069368598703),(1716,9335183032362355581100),(1717,67102135271650004401569934),(1719,8523220018653901873302),(1720,1062975421309026477),(1721,5645361291824506896504),(1722,1130507972356915350),(1723,1148557008099860637),(1725,154485075001366),(1727,68010194857576206630625400),(1728,8412471989218493407262),(1729,125355600846953),(1731,1022421581367271574),(1732,75566055071195379099197599),(1735,124809201172684),(1736,6752310066280509202582),(1737,15301804085),(1738,15302295672),(1740,423386195406520339),(1741,1139532215585407016),(1742,1044962121103048879),(1743,15033630807),(1744,10201342039),(1747,66523205148692),(1748,100067638714422),(1749,140204712886445),(1751,105565196853312),(1752,626464762382690015370842128529),(1753,1026900988382969909),(1754,139650057355385),(1755,25233924137),(1756,98966248038424),(1757,68009715161141307633746065),(1761,125356406153268),(1762,11807303351597028188180)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2733475,get4 s2733475 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2733475 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1da21f8cae90451 0xcf43af425b84b6 0x24b212dc25b16a2 0x1cfc68e85b30882) (w 0x96a384c1ed1192 0x47c5f185190ada 0xfd4291425b846e 0x2ab432886e9029e)) (q (w 0x1cfe08c811f09d2 0xb5c39f88cb104d 0x8dc1f8825b0452 0x96e0b1870e8453) (w 0x339c48d8163145d 0x1c2467a8bd106aa 0x33d21f8c11f17c6 0x1d0a39fc76b16a2))) (q (q (w 0x7f4291824b08b6 0x2464497830f0dd2 0x2be414e85e90ed2 0x157c51684e906c2) (w 0x1cfc698811f17c6 0x145c11b8be307e2 0x2d4451843f18452 0x47c5f183f10eba)) (q (w 0x1c2467a43f1846e 0x1f1443d473f97c6 0x22f239fc1190e7e 0x21c23a1cbd106aa) (w 0x1d0c4ed85e91a62 0x201a39fcbe30e7e 0x1cfc40485e91a62 0x2f8c28b822907e2)))) (q (q (q (w 0x15b43c34229846e 0xfc65f9811e846f 0x367228bc5671039 0x22c239fc9350562) (w 0x33923a1cd31116e 0x24d41c28905199e 0x21ea3a8c301068e 0x159c3f847978ace)) (q (w 0x1f162b3876a8f5f 0x147c007800d0775 0x1f6e46489570986 0x17846c3823905f9) (w 0x33a410682449073 0xc040f68335126a 0x157c5f183f10e6a 0x28ea1f8c229023e))) (q (q (w 0x238a39ac11f0bd6 0x12742af8a3f025e 0x120439a8a1514be 0x8a41f8811f0a32) (w 0x12041f8874317c6 0x4c208fc22917c6 0xfc614582298936 0x1f2c3fe859d1039)) (q (w 0x2c341f88a39067a 0x1d0e1b088468e6b 0x2c3408f888314d2 0x47c61347358e6a) (w 0xa2a45bc49b10cf 0x1e9245fcdb90936 0x34644ca48cb8b3a 0xd040df8c19119b))))) (q (q (q (q (w 0x22fc68d88cb1b5e 0x17d4387889f1852 0x176c5bc85f90bb2 0x31b4265858f0c1a) (w 0x22fe6d4828b0e6a 0x1ff440e859d0ebd 0x22fc19e849b0f96 0x25d245fc28b16f2)) (q (w 0x1d0c6d448cb877a 0xa2c39a8b7918da 0xf544ba48e3917e 0x1f24404875d1203) (w 0x17d438b86c50e86 0x2d0424d85bd077a 0x176c5bc88bf11c6 0x163c14584cb0c1a))) (q (q (w 0x29ec1a547358e6a 0x1ac40a888470746 0xd2e2fa87190cb6 0x265422f85eb0bf5) (w 0x163c1a08c19078e 0x2d942fc85db0bb2 0x2c4c5ba45fb8996 0x17ec3f283d500e6)) (q (w 0x2e1451c8b650bb6 0x1c5c31e86c51b72 0x132c24d85f50e32 0x29aa45fcb790516) (w 0x232a471c8bf067a 0x1d7c2de88cb87aa 0x2d9468d833d0bb6 0x1c5c36288e30b1e)))) (q (q (q (w 0x132c45f849b0bea 0x28e245fcb790516 0xa2c45f881d0bf6 0x17ee45f881d067a) (w 0x346403781bd0e71 0x2dd41de899507f6 0x1d643e3879307aa 0x2d942fc85db0fae)) (q (w 0x6f439848bf8996 0x238e6b88c188e63 0x34641a581b50f11 0x21cc3d280731976) (w 0xef44ca88cb106a 0x270445f8db911c6 0x31b42ec85db0bf2 0x1b1451c858f16ca))) (q (q (w 0x1c3c38b863d1176 0x132c24d85f50e32 0x22fe2fd8b790516 0x10dc34c863313dd) (w 0x28a419081dd0786 0x2aca190c415137e 0x29040a783c5022e 0x2b0420a83210f0e)) (q (w 0xf540398bdf1202 0x1c64341865b173e 0x1c3c45d86f5113e 0x33d42fa87170d8a) (w 0x47c66f83f11106 0x2de445f83490bf6 0x16dc14485d28643 0x2e3449a83851aea)))))) (q (q (q (q (q (w 0xfea1f8c3470f26 0x1d541ea8d190e62 0x32ec1a546998ed6 0x20d4439878900e6) (w 0x117c1f886991196 0x27041de83cb132a 0x2d042ed85f90b7a 0x1b14190858f16ca)) (q (w 0x17d438787171176 0x17ec45f83490936 0xa2c265873516f2 0xc862c186ba8517) (w 0x25f21f8c44b0191 0x4ec17e45fb88e2 0x8a611488668277 0x17ac2f48acf0fdd))) (q (q (w 0x28e405480068d33 0x2a6081870c800f 0x4641b082ef17b9 0x1c3c45d87190d46) (w 0x33f4482893485df 0x24d2398c301142a 0x1a398c7310716 0xa2c34c8867072e)) (q (w 0x8060348200800f 0x1d4239ac02107f5 0x1e8c4038a37142a 0x1c3df82ef0bd2) (w 0x1a64114828b0bea 0x73c5b2400797e6 0x15423a8c4cb039f 0xb9e37a8b9905ce)))) (q (q (q (w 0x17ac3b38b510fd9 0x1d4408f828b000e 0x20622a8c0070516 0x2ed215dc11f0576) (w 0x1fb40ba880507aa 0x20123c3c11f0bd6 0x1efc17787a10e62 0x17ac3f6878710ca)) (q (w 0x159c08f82bb0bea 0xa2c00385510ea2 0xa2c3a88cf5000f 0x1e08f800710b6) (w 0x15542ab805707d1 0xaee1b08bb88517 0x4c2177c7ff10cd 0x1c3c17783611772))) (q (q (w 0x1a6451c88b70bea 0x154608f888285df 0x1cc1a58117029d 0x1d743e4880b0efa) (w 0xd2e2fa87190cb6 0x1d540d1819d0a51 0xd541b382fd0536 0x6762e385c9108e)) (q (w 0x141f4845f12bd 0x156c3068c311696 0x132c2408d6915ee 0x1ce22e3c21b0b62) (w 0x35bc4f3810717d2 0xbf2398c21b0f26 0x196c4238355159a 0x172439885f50e32))))) (q (q (q (q (w 0x17d438c865b0c1a 0x17263df821b0b62 0xf3c1de897519bd 0x17642ed855d08fe) (w 0x86c11485c70b92 0x1c6435889350b62 0xd1c2fa87170d8a 0x15441a582cb000e)) (q (w 0x22dc1a4869905de 0x157651c88670996 0xb2c2ad82df13ad 0x171e49a85b1043e) (w 0x20c44eb88cf0c19 0x1c3c45d82df033a 0x16c410f82cb0bea 0x67638685c7126a))) (q (q (w 0x86c16580d91841 0x15441a5819d126a 0x3c4081869905de 0x132c00383490aba) (w 0x1c6432d86b11472 0x67643388b70bea 0xbbe53d89930c61 0x1b4a0cec3b30339)) (q (w 0x87c09d434b8bd2 0xece12b89348277 0x313463182dd048d 0x33a42d8845f0ab6) (w 0x9642bc89350e7e 0x12042a8c3470766 0x67451c8867000e 0x1c08f89de833b)))) (q (q (q (w 0x51c2a881fa823f 0x1c2408d830452 0x2a9a0cec19d10ce 0x344a0fdc0730232) (w 0x14ac2ba858f1aba 0x47c0ce8007126a 0x47e0fa8c7c800f 0x27cc457828d048d)) (q (w 0xb341da825904ba 0x1c6ca419d859e 0xaa4317868e8453 0x17c1ed889a84b3) (w 0x12c446a405f822e 0x335c06f85830802 0xaa624d8770851b 0xb5c003819b0055))) (q (q (w 0x27841aa891a8057 0x203418182cb0cd2 0xac44584e90c76 0x21b43b8833d1046) (w 0x8a43ee83d510c2 0xa3444d43db800e 0x2a5c495845508ae 0x159403983ed101a)) (q (w 0x21f443687dd0f16 0xf540038861107a 0xa361ed82290692 0xa36146800710ed) (w 0x22d21edc35b11ed 0xaa414643ed89d2 0x114c4984551800e 0x226c0838b8f1582))))))) (q (q (q (q (q (q (w 0xb2c1a383b30aca 0x25ac44588b90f52 0xece00383d500e6 0x1bd41d0861117e9) (w 0x157636386bf0d62 0xf0c20085831341 0xa9c2ae8901077e 0x13d427985c30e9a)) (q (w 0x22e43d483b309be 0x25ac19e888b1046 0x1544039859d101a 0x21f441e828d0996) (w 0x21b42b282290afa 0x1c43b83d50fba 0x2a541f981dc851b 0x227c45d867d1272))) (q (q (w 0x30d435386ab08aa 0x2954675864d0a46 0x13a42b8893504f2 0xd243c5887d107a) (w 0x41c49343b3800e 0xc0c4b28d0d0f52 0x24d21e1c88b01fa 0x1ea41f681071ade)) (q (w 0xf0c3b880731166 0x13a41d9880d0596 0xcf4411802b1116 0x8a400387dd10da) (w 0xae0038861051a 0x8a622d8a430e99 0xece3f083610f91 0x2974406896b1115)))) (q (q (q (w 0x2c1432c86af111e 0xe8c2e189448787 0x196445a86af09be 0xb2c6b78107029e) (w 0x66440643ed80e6 0x132c49a87dd07da 0x66c44587711046 0x1ea424d88b1000e)) (q (w 0x1dc43ee88230786 0x1c146849b1162 0x126c458833d0056 0x185a015c02b051a) (w 0x95412e419986d2 0x17f42ff8af70aaa 0x16b45b5861d0bb2 0x179c440419b86fa))) (q (q (w 0xf0e0818a0684ab 0x1fca1f6c497109d 0x95443e45518bd6 0x1434283800884ab) (w 0x30344ab8b010fb6 0x1fcc434846f0596 0x202c43e85eb0bd2 0x956427888504aa)) (q (w 0x157609988970aa1 0x15362c085670a99 0x159617c82cb0aa1 0x1536099854d03fa) (w 0x159410a8db70fb1 0x1c4437b854d10e6 0x15741aa86150e56 0x15422a6c1330b02))))) (q (q (q (q (w 0x21f4405854d0606 0x15761bd8db08a9b 0xbda2b2c5af1439 0x13c41aa87a7027e) (w 0x183c2c089a50c2a 0x1f6469888728b07 0x21ca2cec5730ace 0x7f42a58231164e)) (q (w 0x1cc24a82fd079e 0x163c3d387d9027e 0x137c27883550602 0x22ec4d286150b06) (w 0x1c6438786830dea 0x21a4237859d0bea 0x21f42f385e91102 0xb2c307884f0b02))) (q (q (w 0xfb42a8876d10ba 0x202c42782550a9a 0xb0412e425590fa 0x155402b822087db) (w 0xcb415f454d8aae 0x205a2a8c3391436 0x2cc41fe4583800e 0x196c362814f0b8f)) (q (w 0x24122e4c7190e2e 0x15c17e463b860a 0x1a662f588528d1f 0x1faa27dc4fb1971) (w 0x125c37bc33d0d32 0x1dc460587f68e23 0xcf43c587a909ee 0x222c38881cb037e)))) (q (q (q (w 0x17e427d8711000e 0x22c45b2828c8397 0x17e4260833d028e 0x1f7227dc2270e22) (w 0xaa40e584fb147a 0x72e1a18711000e 0xa3619e88b10519 0x132c5b242a9947a)) (q (w 0x2dfc4ca42a98552 0x18244f18c190752 0x28f40e583410e26 0x132c19e85dd0bb2) (w 0x28f414682a90bb6 0x21dc19e89de8397 0x1d34037889b07aa 0x2c543b88113039a))) (q (q (w 0x1c28c8397118e 0x214a0e5c7110396 0x174a146c84b0bd2 0x15bc42542a98892) (w 0x72a1d4c7d110a6 0x341f541cb8936 0x13142fd44fb887e 0x50409c83b48adf)) (q (w 0x53c00b814a8bf7 0x18261518c90802f 0xdd2388c361166d 0xb241d687318682) (w 0x32b402b8c648e7f 0x1e8e2bc8d328f0f 0x1e9e0fa89f71335 0x10023edc32306a1)))))) (q (q (q (q (q (w 0xfc2a747ff895e 0xf63e0814f007a 0x11dc169813901ad 0x9ee13d82e8807f) (w 0x1b9c3858d310da1 0x179c38e85670ae6 0x57a23bc5eb0bea 0x161c0a74085810a)) (q (w 0x52a3e0c1070e17 0x33322c3c0e10b0e 0x1faa403c50d0a0e 0x1cc553480b800e) (w 0x20d62c78b889063 0xfda427c41b1a09 0x1e42433c43707a6 0x113e0d6844b089e))) (q (q (w 0x14723c8c43f07d5 0x2c7442f487389de 0x22be2f3883e9107 0x204a459c3690c29) (w 0x4fc31b48b5827e 0x205640a8616916f 0x11fa45fc007107d 0x232e25684b9166a)) (q (w 0x233e0a78c9902a1 0x241618082130485 0x246600385e70ee5 0xbfc50b805313e1) (w 0x4bc38249278596 0x1fc382492f824a 0x139c365493180f2 0x115c25a8524928b)))) (q (q (q (w 0x15961ef856492bf 0x30a4bac2d71a95 0x3024bbc0ad08c6 0x11160e180cb088a) (w 0x1b924bec5910a71 0x53a4c9c45b1386 0x268603082071af6 0x269609b813d0de1)) (q (w 0x85412e832705f9 0x4e457b82d31376 0x270e0f68db4937f 0x277e2b989d78fc2) (w 0x222a4f0c88b0bea 0x3640f687e11b4e 0x278e44587751b6a 0x222c4f185eb11e9))) (q (q (w 0x278e2f3888c91eb 0x259a4f7c07315e5 0x27ce0308069019a 0xef4503cb2f07f5) (w 0x1cc4eb4a0988de 0x222c24c87751412 0x284e38b89e09413 0xd0c3fd8c730f1d)) (q (w 0x2d3c2914a1b867a 0x76c50d882715b6 0x1c6438b863d0dde 0x222c24c877513c2) (w 0x137c29b849710ca 0x28264458a0913c6 0x282206bc5dd01ad 0x278438b86c513be))))) (q (q (q (q (w 0x163c4f14a099116 0x10c0a74a1b9116 0xa5c4854a1d80c2 0x137c22984950ba2) (w 0x1c5c37785210a4a 0xa7440882fd13c2 0x8c464181fd0406 0x1784256846f03b6)) (q (w 0x21ec4e187e100e6 0x277c50d8539198a 0x125c4328a09157a 0x12643ba888b11ea) (w 0x189c38a89e09217 0x33c64d47159216 0x2e6c1fd814f0042 0x1f841e780731b4e))) (q (q (w 0x115c26f857b092a 0x1b1437785250a42 0x1c6438b865b0d06 0x11bc0ed884513c2) (w 0x222c24c87750a5e 0x12b42af849710ca 0x23d438a8535157a 0x242e03985c891eb)) (q (w 0x1c542ba88f510f5 0x53c32c8a128e2b 0x1dd438a810700e6 0x1c5644589d70932) (w 0x19fe039867f134d 0x23d626b84c50011 0x1c56445871514cd 0x2bd24d3ca7b188d)))) (q (q (q (w 0x1c4f149c394f6 0x1c56445871510ae 0xf120c8c34f0321 0x14244ca434f882a) (w 0x100c20584dc882b 0x24ce49986a693af 0x35624efcae30b7d 0x260c67949e188d2)) (q (w 0x14082498388b6 0x282624c875a93c7 0x3332509c5e70ff1 0x15c11e4a1b82d6) (w 0xa6211ec5550aae 0x202c5094299879e 0x26542c88cc49017 0x224e4498524945b))) (q (q (w 0x14240b880d70955 0x11bc23e847b132a 0x11f66378a1281af 0x230c3d184890c19) (w 0x15942b685e70ff2 0x15cc3e3855f19b2 0x1e8e51d87af0a56 0x35a16ac2d50b75)) (q (w 0x22ac3ca40d7826e 0x125c3f6847d01ae 0x1fec2b285430a5e 0x1c3c45d846f05aa) (w 0x1c744df87e30bea 0x15d466c8c5519e2 0x230a16ac7a30a56 0x14ac29789eb0bce)))))))) (q (q (q (q (q (q (q (w 0x23da2ddc2d50aea 0x328411a836b1522 0x22ec36286ef0872 0x1c3c38b84f10d06) (w 0x17d43f687950e32 0x127c039849701ae 0x2e241de899503b6 0x16ec12f85930a72)) (q (w 0x14ac3d187f30fce 0xb543e385750aca 0x8c44b983fa81af 0x1c6438b86830d8a) (w 0x7f41e780730bea 0x14bc3fd8cc7195a 0x16ee2ba852b0a86 0x11f62a1852f08f9))) (q (q (w 0x1adc1308a8f0d11 0x8cc11887e31166 0x7f410f85a307ba 0x10344fd85550866) (w 0xe41f2807307f6 0x11f41de83cb0e3a 0x1c5c34188bb0d8a 0x1fcc2fa87190e1e)) (q (w 0x15d429585430902 0xb543e385bb01ae 0x184a06bca090f46 0x125216aca990a92) (w 0x1844b343dd827e 0x172423ec0690867 0x16ee2d485248a93 0x1ade656878707d1)))) (q (q (q (w 0x19405c801b02a1 0x19635980188037 0x333205cc0d71b85 0x1c7206bc5090a1e) (w 0x2ac01248ab826e 0x148a459c2b30376 0x143449648c389e2 0x15d42b249738b66)) (q (w 0x26fe53e86168acb 0x22da4f5c075155d 0x115428e48b78366 0x1f453f4a0989da) (w 0x28c61b787e2945f 0x196436288cf1595 0x28de03780390fce 0x28ec2b98bf90f8d))) (q (q (w 0x259c3dc47af8f5e 0x28f61b388469477 0x18cc06f85e70dc1 0x10040a8814f019e) (w 0x84c1828cf8947f 0x28fc02d80730f8e 0xdbc47b87e304be 0x1fcc3f3858506e2)) (q (w 0x1c6432d8039000a 0x17d438788bb06d6 0x1dec1a187f886d7 0x13c41b584b1095e) (w 0x115451e87e50592 0x1cec61a85210f5e 0xdae46184f116c2 0x1ebe169813905f1))))) (q (q (q (q (w 0x2f341218ac91579 0x12b43d7871d00fa 0x12e438987f88f5f 0x297e27288f694ab) (w 0x22aa535c0ff19f5 0xf1c51c48ab827a 0x25ee262897a94fb 0x1b324f1c00b13c5)) (q (w 0xdfc0d64a7f948e 0x1d0c3f2832f0156 0xf743f187f70f46 0x1d6c4b781b308de) (w 0x17d438c865b0932 0x1e544b7c7f70f46 0x2b2c39d86ef1186 0x1c5c36283f7079e))) (q (q (w 0x1e8c24b87ed0bea 0x2a4624c875b0fee 0x2b44680843914fd 0x1f8c548877b0c9a) (w 0xfdc03483cf07ba 0x11bc3f987e707fe 0x1bbc46187950d8a 0x1d6c3d185f50e2e)) (q (w 0x125c3f687f70932 0x15e410a824694ff 0x33344848173055e 0xcc57087f107be) (w 0x1f8c1ee8abd020a 0x1cec52387f9019a 0x12b425c867512ce 0x16c037806907de)))) (q (q (q (w 0x148c3e3803b163e 0x2b4468081510b76 0x1fcc3f3817b1b4e 0x1bd438c865b08de) (w 0x1bbc46187950e1e 0x1d6c3d185f50e2e 0x125c3f687f70932 0x34f2082ca7f077a)) (q (w 0x10fc4b742af898a 0xabc66680ad0186 0x1bc39d81b300b6 0x1c5c37788c30f2a) (w 0x12643ad87a30bea 0x1dec24b87ed0fee 0xf844b743ef820a 0x2b40d381670e3a))) (q (q (w 0x1cec04688ab0366 0x242624c875b00de 0x242466684c51579 0x1bbc461879507de) (w 0x1fdc3d185f50e2e 0x29fc1de84970fda 0x69a1f7c1050ef6 0x4f405283e11436)) (q (w 0x6cc1f78a6b12de 0x230c3ca806f0e76 0x1e8c2fa87170dde 0x1fb43fb84990eb6) (w 0x416082877b092e 0x11bc08285c70299 0x1c5c36287190cb6 0x12643ad87a30bea)))))) (q (q (q (q (q (w 0x16c06141058fee 0x41c455814d011a 0x2cec1f6414d8366 0xf8438e808d16aa) (w 0x69c24a816702d2 0x1d6c23780ad029a 0x17d438c865b0932 0xfb60d987f70f46)) (q (w 0x5360d9814d034d 0x29ac12e8091055d 0x18040a680a50156 0xfb4666816b12f6) (w 0x12643ad846f0366 0x1e8c2fa87190cb6 0x116c39d84530fee 0x53624b87ed020a))) (q (q (w 0x8542bc81e71a89 0x2b438e83eb03cf 0x2240be43ed814a 0x1f8c1ee83ed018a) (w 0x259c52380cd01a6 0xec02d8069058e 0x54436687c7020e 0x1dec3268da715a2)) (q (w 0x11bc3f987e7029a 0x199c32d84990eb6 0x17d438b86ef0e32 0x115c22987f70f46) (w 0x41422d873b08aa 0xfc20a6c4970fda 0x1dec10a89150386 0xc143dc84950f5e)))) (q (q (q (w 0x1a416187e312ce 0x44401d810900b6 0x5443f287c7020e 0x28f45e98da715a2) (w 0x5343ca84f106d6 0x414229845b0e76 0x1c6438b865b0dde 0x11bc3f987e70bea)) (q (w 0x1fb43d184990eb6 0x28ba082c7f7092e 0x83452a877b0386 0xc1409c87af0e3a) (w 0xdbc175414d858e 0x1f1c3f2814d0fc6 0x26742298a3d0e76 0xdac4618bd316c2))) (q (q (w 0x1c6432d86a309e2 0x41c2fa87170dde 0x53c21986cc829b 0x28bc3bd80db0c9a) (w 0x1f9c229845708aa 0x2c7a1f6c0130fe6 0x36c68085230a92 0x33321f7c7170dde)) (q (w 0x1dec04682af088a 0xb0c0dd83ed07de 0x36423787f30fce 0x1c5c37787190cb6) (w 0x22ac03e81070bea 0x1e8c082814d0f2a 0x1d6c3fb84970fda 0x23042fa42c38932))))) (q (q (q (q (w 0x1cec161882c87db 0x1f8c1f687e517d2 0x12440a6879507ba 0x12643ad846f020e) (w 0x1fb42fa87190cb6 0xb0e3fb87a3092e 0x6b40d480ad1435 0xdec42387e487db)) (q (w 0xfb41aa8a5b0fc6 0x1f9c001877b0d46 0x1cec00b814f00c2 0x1c6432d82c317d2) (w 0x1d6c3fb87a30bea 0x32121f7c1050932 0x65c38e8453013e 0x1e54278836b1186))) (q (q (w 0x1c5c377866b07de 0x344066877b00b6 0x53c03087e70006 0x196c5f4873b002e) (w 0x125c3f685f50e32 0x12643ad87f70f46 0xd9c53043ef820a 0x70c3ca87e509e2)) (q (w 0x1dec00183ef0366 0x18400b866b0fce 0x196c5f4873b029e 0x1fb408285f50e32) (w 0x1d6c3fb87a3092e 0x2c7c3dc43ef8932 0x36c680896707e3 0x5c0a7806107de)))) (q (q (q (w 0x12643ad87f30fce 0x1c5c37787190cb6 0x125c3f681050bea 0x294a1f7c7f70f46) (w 0x122455e443382e2 0x1fc41ef85e70ff2 0xf741de834f0f62 0x1143f183fd07f6)) (q (w 0x1acc4b38a47143a 0x1f9c2788b1f0f2a 0x196c06c846f0fe6 0x33c38786f50e32) (w 0x1d6c1f781491942 0x1c5c36286ef0932 0x125c3f681050bea 0x2af2222c7f70f46))) (q (q (w 0x12b44b380451626 0x1fcc3f385210f72 0x1fdc24b87ed0f46 0x33c06c80df088a) (w 0x12643ad83ef0292 0x17d438b86c50dde 0x11163fb87a3020a 0x2b2c1fe8045119d)) (q (w 0x2924366449188b6 0x6cc1f6845506aa 0x39c3ca83fd0c96 0x1f9c000810f008a) (w 0x1dec06781490fe6 0x44678a068003 0x328422284910e76 0x1bbc16183ef0292))))))) (q (q (q (q (q (q (w 0x1c5c32d88bb0d8a 0x4142fa87190e1e 0x12643ad846f0fce 0x1fdc24b87ed0f46) (w 0x36453e8abc8003 0x43bd84d70fee 0xfec2f483c481cf 0x259c030814f008a)) (q (w 0x36c06f83f10d66 0x196c36286ef01ce 0x1f9c2fa87190e2e 0x1e8c24c875b0fe6) (w 0x104c3fb84970fda 0x9fc3ad40e78002 0x4163fb87a30932 0x1fcc3f38b1f08fa))) (q (q (w 0x125c3f684990eb6 0x16a2161c0010826 0xfc21f6c7f70f46 0x1c5c08486ef08fa) (w 0x1f9c3ca85f515a2 0x104c3fb87a30fe6 0x125c3f681050002 0xfbe07384990eb6)) (q (w 0xb0c23e83ed0f71 0x1fb408287f30fce 0x39c24c875b092e 0x1f9c1f683f08587) (w 0x1fb400084130fe6 0x2b843f84445892e 0x12461e787f70f46 0x12441f281e70e39)))) (q (q (q (w 0x42c37a87e307ba 0x17d4568870f020e 0xb0c06684450cea 0x1f1c082806107de) (w 0x12643ad846f1b4e 0x79e07387f70f46 0xdaa05cc0b90fed 0x12643ad87950b52)) (q (w 0x1fdc24b87ed0f46 0x6cc2348aae8587 0x2e41f5804d0586 0x79c3bd80930806) (w 0x39c4b740018002 0x39e00081e70ef6 0x11bc3ca814d0929 0x1fb43d184990eb6))) (q (q (w 0x39c00087f7092e 0x1b145428aca8003 0x17d42dd8717095a 0x1bc22d810501b2) (w 0x12643ad80010e76 0x1fdc24b87ed0f46 0x179c52a86e08003 0x1f9c1aa83791492)) (q (w 0x19344a640e78fe6 0x1cc4ce810f147e 0x196c389863b0f8e 0x28f43f280e70e32) (w 0x30d422a87e70fe6 0x1c3c45d88c317a6 0x16145188a130bea 0x137c24783ed0eb6))))) (q (q (q (q (w 0x1fb43fb87a30002 0xcba082c499092e 0x5360dd80931676 0x1cfc18b824113c1) (w 0x12e452a87f9139a 0x1dea0f3c1bb0592 0x1f920a6c1e7029a 0x1fdc3f1814d0e86)) (q (w 0x150441c8538829b 0x165451c857b132a 0x2bd43e385e70ff2 0x1c6435886cb0746) (w 0x114c0a6850f0a12 0x22ec55a8b610e76 0x211c1aa85f50e1e 0x1e5406b841308aa))) (q (q (w 0x137c24783ed020a 0x125c3f687a30002 0x1f9c3f984990fee 0x2cec19b41e78fca) (w 0x1fe40d980930483 0xb0e32684af0ef6 0x174c30682931ae9 0x39c50985950e26)) (q (w 0x53416181e70592 0x22ec5b0873b095a 0x123c1f685f50e1e 0x1fdc3d1849909be) (w 0x4143ca80d70826 0x1fb422a84530002 0x125c3f68521092e 0x35e00083ed09be)))) (q (q (q (w 0x148a073c2b3065d 0x426f83ed01ae 0x28e2000c4970fda 0x29146a485070b2e) (w 0x17dc306834106ee 0x1fec24c84b90ff2 0x1dec25687f70002 0x4161e58abc81af)) (q (w 0x1fb406b83431425 0x1c6206bc7f7092e 0x5363d185f51002 0x1fbc4ca8591085d) (w 0x114c39d80930bda 0x1c5c377852316c2 0x1dec3fb87a30bea 0x141c28684df0972))) (q (q (w 0x1fec40384ff0fda 0x1fe20f3c4ad0002 0x1fec40381e712ae 0xa5c49641e78002) (w 0xa4e2fb861f1786 0x1fe400089570ff5 0x24c02880c48587 0x1cec163849508d2)) (q (w 0x33cc3e3810700b6 0x29ac6d38ad104fe 0x196c25c877b01b2 0x125c3f685f50e32) (w 0xb0c24c875b08de 0xdae0f387f70f46 0x25a406282c70f8d 0xfb61e7804d00a2)))))) (q (q (q (q (q (w 0x1f8c0a6c35f0299 0x41c09e81410f2a 0x11bc1f6849507df 0x2b2c39d80d70fca) (w 0x1fdc3d184990eb6 0x2cc41fd43ed83ce 0x334222c47d029e 0x1fbc36683ed0e3a)) (q (w 0xf24214841f0872 0xdac55e83bd078e 0x1c5c32d86c50dde 0x1fb425785f50e32) (w 0x11bc3f987e7092e 0x104c24c875b0f46 0xb0c25681e70fee 0xdae22a8b588587))) (q (q (w 0x1b321f6c5e90fed 0xef40668439088a 0x29ac0828abd0e3a 0x196c23787f30fce) (w 0x1c5c37786c50e32 0x1e8c24c875b0bea 0x111625681e70fee 0x35c3fb83ef0fc9)) (q (w 0x61454283f687df 0x124606280c108a6 0x12422a4c8f918b1 0x532248c0910582) (w 0x12442a487e30222 0x17f4255879502da 0x1340288ccd0ade 0xfbc24a83cf07c2)))) (q (q (q (w 0x1fbc2228a370e76 0x1b1425a84af07da 0x11bc3f685f50e2e 0xb0c06b87a30fca) (w 0x12643ad87f702f6 0x12b40f382930ff2 0x35e24b80010ff6 0x1fb425c82930ff1)) (q (w 0x12b40f380010ff6 0x35e24b80d70ef6 0x188a0a6c36117c1 0x9a45b8416d891a) (w 0xb0e12181e7863e 0xfb63b280e10f05 0x1d941f7c9190ee1 0x1622222c49b092e))) (q (q (w 0x14bc63444918a86 0xd9c1af8cbf101e 0x152607e82d7028e 0x17a43f489c1197d) (w 0x162635388a31176 0x165e1f484471651 0x16a61e4808f085d 0x171e084810f195d)) (q (w 0x196c1d1814f0546 0x36dc42387190d62 0x43c4b346238ae6 0xa5c17e464b8212) (w 0xfa214bc21b13b2 0xc942f246758272 0xc96165852b08e6 0x14ac10d8b8704b9))))) (q (q (q (q (w 0x19d414b46b3864a 0x155c2248b8704ba 0x2c19286b30ab2 0x3214bc2cb0a56) (w 0x1794238899512fa 0xfa402a82fd064e 0x2e1c12e82cb0aa6 0xc962d7852b15ee)) (q (w 0x87c0fa88af0dcd 0x14f44cd83b4864f 0x154c2c783268aa7 0xa5c1928559043e) (w 0x154c56485390a56 0x14ac1928559043e 0x7d42a94325852e 0x155c2aa821f076e))) (q (q (w 0x87e19282970a56 0x20fc2b987b308ed 0x27ec38681fd00e6 0x7d436883b70932) (w 0xa5c2a981db03da 0x36da14bc52b043e 0xc960398573178a 0x87c14b83e5194d)) (q (w 0x1f7a10fc5750a56 0xc9e00382978bce 0x7cc2cf44778fa2 0x283c42183948aa7) (w 0x17bc44443958596 0x14e64ca85388aab 0xbf417d82cb0635 0x99e16882668ab3)))) (q (q (q (w 0x2592054c0f10151 0x3840a8459f91be 0x100c20385148ceb 0x1c760948a248d67) (w 0x148429184af186d 0x9ec43a473b986a 0x184a13dc3610502 0x1e02140c617050e)) (q (w 0x6aa143c4bf0992 0x4cc49741ab82d2 0x185e1bc863a897f 0x36ea054c0fd0151) (w 0x134c2e5463b837a 0x172e08187a689a7 0x113a39fc37911a1 0x3fc63d444f8a26))) (q (q (w 0x1dee2b589008eb7 0x18da3cac58115dd 0x15ac4f746378366 0x1e9e1538ad28f47) (w 0x1b82036c2a700d9 0x4544d04417882e 0x188e03986228dc3 0x21e201ec5610079)) (q (w 0x159c40445618ace 0xaee15d888c8f5f 0x155a3d9c5fd175d 0x1f1e2ec89590512) (w 0x1f7a3f1c5670f11 0x94450247e58ae6 0x291c558814a8fcf 0x1fce00387de8fdf))))))))) (q (q (q (q (q (q (q (q (w 0xd3e1fe834f07f5 0x200627084e70d79 0xd3a403c5eb0ff1 0xae4122482d9566) (w 0x20e618581ed065a 0x17ac51a81ed0ff1 0x1fe40fa8a3490eb 0x9a413980c09157)) (q (w 0x165c52b89d10346 0x252c0fe835510f2 0x177416682ed05d6 0x21545e7888d13ba) (w 0x6dc0af8107025a 0x22ac4fb86e50e9e 0x1c6435186b10fbe 0xb5c002870f113e))) (q (q (w 0x1b943a740f981f2 0x1ac43ef80f900f6 0x314413d40f98e32 0x334c28488551642) (w 0x1c64351888108c6 0x22ec0cc82a3113e 0x18644e684df0e1e 0xe4426f839b111a)) (q (w 0x24c47788f106aa 0x1c643588189031e 0x2ac0db870f1176 0x1641e78c04825b) (w 0x137c55486e710aa 0x6940d6893d02ce 0x304521829d0512 0x1ac44bc80ab025a)))) (q (q (q (w 0x6dc07a8ccb0e32 0xb7401b40f58f56 0x334a07ac41f01ea 0x79c477412d88c6) (w 0xc4c07a812d02d6 0xb941cb87df02be 0x1eac0db80c30182 0x201a07ac0f70bea)) (q (w 0x4b63d580ab12f2 0x187a0c7c2a715f5 0x1d220d1c5fd0a16 0x20cc51a4269824a) (w 0x55213dc889061e 0x1f6a13dc27b0936 0x11cc1678635141e 0x27f448886be8627))) (q (q (w 0x16ec2568899077a 0x13ac2f182cb1446 0x14414d43918f56 0x1462ba821d0ab6) (w 0xe945b7887907ce 0xe445c089d50756 0x5643f284810dce 0x7243a780711882)) (q (w 0x6e43d584eb0fbe 0x14fa1c8c49b10c6 0x7d429580370136 0x7240ac8a330796) (w 0x14d429b85d68137 0x101c252846d1706 0xc8c0bb83ab0816 0xb3c31a82e31702))))) (q (q (q (q (w 0x21e404d839108e6 0x1eac03884eb16de 0x7240dc874f1882 0x1f9424d88630fbe) (w 0x2dcc2fa409b84f6 0x87c165876282b3 0x13a43de888c82ef 0x5663f28c4102b2)) (q (w 0x33741c8c42b018d 0xff41de84531132 0xa443fa86bf07f6 0x13a443c82fb07aa) (w 0x203c65281770e7e 0x11cc02d87e505ae 0x1ec37389d50566 0x26c0af815900ea))) (q (q (w 0x5de13d849b10c6 0xdd405586b30359 0x223441587ab1166 0x275424084530f7a) (w 0xef42568898874b 0x1b1437783ff0a3a 0x280a1d5c5f50e2e 0x137c27587ab06ea)) (q (w 0x27540bb83a50756 0x1b9c23982cf141e 0x16c0ac807b00ea 0x218c3f2809b02be) (w 0x26e444827b0936 0x31042dd415982a6 0x218c25689550fca 0x11fc1e58a3282ef)))) (q (q (q (w 0x12042f1814502ee 0xf0c51a4145800a 0x26c13d814502ef 0x9a440741458936) (w 0x1ef4415888c84d3 0x51466587ab04d2 0x26e44481590136 0x1c643a786b10dc9)) (q (w 0x1f9437385f500ea 0x209413d83130fbe 0x16ec6508800828b 0x21044408c410a46) (w 0x17d438b86ef0d8a 0x152442341598fca 0x11cc31a81670f56 0x1f940ac80750dce))) (q (q (w 0x5140bd882500b6 0x34943db8a34828b 0x96c2fa4145828a 0x126c431425b8fca) (w 0xc4e1af884684d3 0x148c25084b71289 0x17d438b86ef0b76 0x1f9409680f4874b)) (q (w 0x1ac1518c5681eb 0x16ac3808629049e 0xb9c3fa811b087a 0x1a8c1ea820318fe) (w 0x1c3c44f87190d06 0xd5c1ae83611b6e 0x15342ba8a3280d7 0x222443c888d0b5a)))))) (q (q (q (q (q (w 0xd5443c8a570bb2 0x2c44128361111a 0x1ac43c8a570bb2 0xd541b081ad111a) (w 0x1eac3f288411102 0x1f7c42a882504b6 0x55c18188871112 0x51c655882502b6)) (q (w 0xc3c3ef830d0932 0x221c412406b9112 0x222418787df061a 0x3d604980f48163) (w 0x148422a84b111ed 0x46e62383a514a2 0x3d43a7807102b1 0x334c209811b0f1a))) (q (q (w 0xd5c44685130a16 0x137c058836106ba 0x1eac35886ef00d6 0x36dc12d87190e2e) (w 0x57441287df0fca 0x32ac186830f02ae 0x9a40a388411102 0x1ae24c88551112)) (q (w 0x332c058c14502bd 0x36dc3d580f90362 0x215407e87df04b6 0x9a41cb806b0932) (w 0x3cc05840f59112 0x2154444826901fa 0x2c60d8806b0932 0x253c1e485e31131)))) (q (q (q (w 0x332c5fb87aa81e7 0x1ba45b0874e825b 0x57c0b184eb0382 0x4b405881450f56) (w 0x3f426b80f501e6 0xe5c035849910aa 0x21aa079c88904d2 0x1ac4377811b14a2)) (q (w 0x1c6438b835d06ae 0x1f7c3f28db7110e 0x104c079878d04f6 0x215407e88411102) (w 0x3ce44482690932 0x57c1d281b71881 0x332c3588145188e 0x36dc3d5871901f2))) (q (q (w 0x9ec3ef87e504b6 0x3f442088810f1a 0xe5c035849910aa 0x334a07cc88904d2) (w 0x22342ee856f12fe 0x41c6658bcf129e 0x227c0b187ab0162 0xe5c24c885504d2)) (q (w 0x3e407a897901e6 0x172c0ce40b180d6 0x15842958bff05c6 0x17d451a88750abe) (w 0x25e412880b10e1e 0x222407e80f901ea 0xcec04d40b180d6 0x215407e80b1104a))))) (q (q (q (q (w 0x2972058c06b0932 0x51c2cf87ab0b12 0x126442a80fd05ae 0x222441280b1101e) (w 0x17a465f40f3911a 0x51c19d80f30c1e 0x3f4058888905ae 0x1c3c275891081eb)) (q (w 0x210c2fa8c11020e 0x9ec07987e50c1e 0xb2c50780f50136 0x215403580b1101e) (w 0x3f413484991112 0x1c72035c2d7028e 0xb2c17c409b836e 0x1b9c02489048163))) (q (q (w 0xf1c2a940f38c2e 0x68c2ec862b19a6 0x1eac46c8aa916f6 0x319443c40f5911a) (w 0x267207cc1fd0406 0x2b6208dc1111352 0x87c426412d89b2 0x5162b483a90fd6)) (q (w 0xa020abc0731129 0x1204405415989d2 0x96e1608736833b 0x2fb439786b10299) (w 0x9a61b0839c829b 0x26ba13dc4e111a9 0x2e440542818122 0x202c3fb40b98fee)))) (q (q (q (w 0x66e2ba819a85cf 0xe9612e8959128d 0x2e6a1d4c4550a45 0x417341e383c6) (w 0x148406b880a8003 0x159c2fa87170dde 0x25cc24440d78fee 0x1fac2f387f90526)) (q (w 0x35c26f80010ff6 0x2e43f887ed0fee 0xa4a05cc7f7033a 0x65a06bca130996) (w 0x35a050c0a101a2 0x2e400087fb09fe 0x63fb880b0fee 0x18ba05cc1130915))) (q (q (w 0x9dc4fc40d186ba 0x65e025822481af 0x2720cec44b1925 0xacc52180c9084a) (w 0x12fc44b427784a2 0x1ac452e42e7885a 0xc343de43ab8e32 0xe061c0871287cf)) (q (w 0x117c31081e70ba5 0x133c42885010b66 0x17dc5b2858f0982 0xf9e1f3800087ff) (w 0x16b429585750a99 0x10f64688000884b 0x3ca244c33d0001 0x1d0450a89d501e2))))))) (q (q (q (q (q (q (w 0x203a079c32d0572 0x28d443a80f3176a 0xf542b0806b0ee6 0x20e2079c00710f2) (w 0x234215cc0f30aee 0x1c51a448b8422 0x122c15c8a348943 0x287a079c0f3000e)) (q (w 0x4d640787ab026a 0xf0c09a84f70e95 0xbec4468107146a 0x203c16582ff13e2) (w 0x1dcc03987de826b 0x7f455d42b980d6 0x1f943ef81db0572 0x122e0788a9a8573))) (q (q (w 0x86424582b905c5 0xde409a82ff0596 0x222440787e511a2 0xae624b8862826b) (w 0x2a7c1e184bf803e 0x2154165806b0ee6 0x130439f8a828983 0x1f7c40782ff026a)) (q (w 0x1ac6d38772826b 0x133e1bf88d08983 0x138608888a71339 0x1dcc27084cf0f55) (w 0x4d43ef835500d6 0x12fc2ba85ca89c3 0x464101885510f2 0x1ac3b982eb05d2)))) (q (q (q (w 0xda408581d6897f 0x315c44682ed04c2 0x187403982030f46 0x9e42ba85c110f2) (w 0x28d42e5811f13aa 0x1c643518683097e 0xb3c37380130bea 0x210444085dd0bc2)) (q (w 0x5dc009c06b0ee6 0x75e55c87a282ef 0x2e8c25180f91575 0x1cc17181db065a) (w 0x75c43c806b0ee6 0x5dc3738b8108e6 0xb8c0ed806b0ee6 0x4d43f284e10026))) (q (q (w 0x26520bbc48b0fbe 0x21543d581711672 0x41c08c8111175a 0x14c40eb8879154e) (w 0x1b9c239847f0a6a 0x1ac3b982e50786 0x138400982e303b6 0x122c3ef81350fca)) (q (w 0x1dcc0398a3502ee 0xfc2009c7df00d6 0x1c5c36286ef1942 0x1a0c60e41778bea) (w 0xd3c43c86c70406 0x2aa424a83cf07ca 0x18cc33786bb02ee 0x130406f8a7b148e))))) (q (q (q (q (w 0xe4420888105ae 0x7c039852f08de 0x444083848110c6 0x2a9403587730216) (w 0x1dcc3ef84971062 0x4c09a87e500d6 0x1f940fd87de8027 0x2154035877303af)) (q (w 0x2152009c1350026 0x15d45c341fb83f6 0x125c42a42ed8a56 0x1eac088883086d3) (w 0x4d43f2806b0ee6 0x75c42a44a38fbe 0x75e0358773026a 0x37c32d8a471339))) (q (q (w 0x5dc6db8da70e32 0x2adc0ce417780e6 0x20c408381ad092a 0x5dc44683831552) (w 0x1dcc420888110c6 0x125c237819300d6 0x1f943ef84a303ae 0x1dca0ebcaa5026a)) (q (w 0x1f7c3f2806b1062 0x23140bb80f48947 0x22041cb84a30222 0xe9c03587731082) (w 0x2a940eb8013146a 0x7ec3ef81350fca 0x1dcc3ef81350fca 0x2d6a07ac88900d6)))) (q (q (q (w 0xcba073c32f01ce 0x4d60d9818916ee 0x1b1a0c4c37f065d 0x143453141d78c92) (w 0xcbe41d800083f7 0x21d3cb0b150d 0x143c1ee44a38bd6 0xbfe17f8000897f)) (q (w 0xbea260c9e50001 0x2270c04b0092 0xcec000451d953a 0x163c5d085d68677) (w 0x29c14d45318aea 0x139420040a78432 0x215407980128a6b 0x3ce03587728027))) (q (q (w 0x21222a4c0071099 0x1c425454d800e 0x27f453786c68aef 0x167e1bc89e88b13) (w 0x156a00fc01f0001 0xe8a2d5c5af07be 0x1c84357860704ca 0x301a132c6530cb2)) (q (w 0x6ec0d645c19176 0x16e62dc8bc68c2f 0x1866278836f14b1 0x602314c1b713d5) (w 0x2eb4000418182c2 0x3f607e80008c5f 0x17e423882db1745 0x1ace08c8b4685b7)))))) (q (q (q (q (q (w 0xc5239bc0090771 0x9ac04e4315955a 0x28a135c0c90186 0x4440a740a38c82) (w 0x1d263dd88a48c83 0x2672080c1010001 0x3439b474b8222 0x1d8e35888208e6f)) (q (w 0x13c41b7893f1185 0x4dc09e86e28fcb 0x3461ab80d08dc7 0x32ca3f5c25b16a9) (w 0x362239cc7391302 0x336a3f6c4750a12 0x118c19847f18a0e 0x1fe62f387dc8fef))) (q (q (w 0x1fee07f83c91579 0x26b2400c8cb0001 0x100436686330c96 0x10ec3ef480789de) (w 0x11da405c7e10ff2 0x4dc3684821892e 0x2de42b28d82826f 0x1b4412987ea9063)) (q (w 0x20e636a81b3116e 0x95c1a789f302f1 0x88c0b080150f62 0xd542ac81af03fa) (w 0x1a1436686b5073a 0x1f343e58d010c9a 0x10c420581470fb2 0x1c3c37a87190d62)))) (q (q (q (w 0x17d438b86ef0d8a 0x26c2205c7790fae 0x1ce441c840b0376 0xf7c1f0843f0896) (w 0x1b1409f83dd079e 0x11bc28785f50e2e 0x3245aa80868817 0x17542c7857c8f63)) (q (w 0x13c459587df0ba6 0x10fc3d881bb0f26 0x6740a383e10892 0x35c306457d8592) (w 0x114c6ba87df018a 0x230c3e48b2b095a 0x1de41d384f117a6 0x11a427d40d7800a))) (q (q (w 0x6ec0d680c90a12 0x13402a80d70f26 0xb242be891507d6 0xf3c3bc819d0e72) (w 0x17d438b86ef0d8a 0x26e459587f281af 0x1c5c377860f0fa2 0x11f45ea48398bea)) (q (w 0x1f240dd8a5b0192 0x13c458f8b970f26 0xd541f5804d0b0a 0x20e468080d70afa) (w 0x1a8c3ec87cd0ef2 0xb240ce86ef0e32 0x17d438b86c50e72 0x35e3ee83cf1016))))) (q (q (q (q (w 0x26ac060804d0f21 0x1ec2060c19d0122 0x6922bec19d0f22 0x230c3c9837502d6) (w 0x324229846909f6 0x3042be804d00aa 0x1ce416480d70386 0x1b141e78147033a)) (q (w 0x202c2fa87170dde 0x86c18b40d78fba 0x2ac5f5829b067a 0x1c4c1bf85b102d7) (w 0x6ec3fc87df0592 0x1bbc0a38bd30f26 0x1c5c36280d70e72 0x1f741e7880b0bea))) (q (q (w 0x6ec1bf816a834b 0x2e920b5c5b10592 0x127c36686bd0c96 0x1f542ca820119b6) (w 0xcf429885d30002 0x1e4c461836b08a6 0xb2438985b102d6 0x196c0a387d90f9a)) (q (w 0x213c39c86ef0e32 0x202c2fa87170d8a 0x1f441ef87df0fba 0x1f741e780d70fe6) (w 0x2b0c492416b834a 0x26e40acc1d902b2 0x183c3ec87cd0fa2 0x1c5c377870f1176)))) (q (q (q (w 0x1c044df41d98bea 0xcf622a851b0d0e 0x62404681370269 0x1e4a073c1c301ce) (w 0xff402d80e71186 0x1de40ec83e5067a 0x213c0b584b9095e 0x35c2a18739034a)) (q (w 0x1c5c45d86c50dde 0x202c3ee85f50e1e 0x35e1e787d90f9a 0x192c0a5827d0141) (w 0x286034806108fa 0x12bc66d89570fbd 0x201c00040e7893e 0x8041de806115b2))) (q (q (w 0x146c00c83f707fa 0x213c25687190cb6 0x192a00cc7170d8a 0xfec0a8814f0042) (w 0x191435a80190142 0x100434286cd0746 0x1c64335865b0d62 0x39c38b86c5109e)) (q (w 0x1f341b583ab0fc2 0x1ce405b86ef0fb2 0x1f2c2fa87170d8a 0xa5a00cc3cf01ae) (w 0x114c3d880ab066e 0xa743c981b30a46 0xef456c84a28143 0x2b6c050851b07ee)))))))) (q (q (q (q (q (q (w 0x1ce437781470032 0x1c5c36283cf095a 0x1f7406b87cb0bea 0x128a00cc3e507be) (w 0x26fc3f040a191fa 0x146c34382930e02 0xef424683f70872 0x1f643e680a1157a)) (q (w 0x1bbc38788bb0a86 0x1b141e7884f095a 0xf943ee85f50e2e 0x1de425c87df0962) (w 0x51c28c849d0032 0xf241578b168033 0x23d40468abd020a 0x87c1d940a18366))) (q (q (w 0x17a43ef87d5182a 0x17ac00088470bce 0x35c3e587dd0f26 0xa5a073c7dd08ee) (w 0x2f4c3f085ad125a 0x6429084df01ce 0x1f742fa87170dde 0x1f8426c82928033)) (q (w 0x35c3e585f50756 0xa4c4ab87f081cf 0x12b414b813592e6 0xf3c44e87d10a42) (w 0x1c5c377870f113e 0x1f2c2fa83ab0fc2 0x3404343413781ae 0x39c10487790ce6)))) (q (q (q (w 0x152c3ef8a1d0506 0x13942f38b490a9e 0x1f341b5813709be 0x643eb83cf0fb2) (w 0x1bd438c865b0d46 0x17d438b86ef0e1e 0xe72073c0d70f96 0x4de680832b0c22)) (q (w 0x1fcc09b83490ef1 0x17ac2a58aa30002 0x1ac41e787d90f9a 0x1bbc38786f50e32) (w 0x1f7c3e585f50e2e 0x460a87e109c6 0x35c00c87d70bd6 0x1f443ef80e70f26))) (q (q (w 0x102c48a41378fe6 0xd541d981070ab2 0x4d41ce8ad10fc2 0x1f643e684b11562) (w 0x1c643588019028e 0x1f443ef80e70f26 0x14842568c350fe6 0x1bbc09b852308aa)) (q (w 0x35c3e585f50e2e 0x6aa0b5c06100d2 0xe8466d8355088e 0x30c14e825b0126) (w 0x1de40d9893b0192 0x640ce805b02d6 0x1b1439c87190d62 0x1f7c0738793079e))))) (q (q (q (q (w 0x148c22987f30fa2 0x17d438b86ef026e 0x54200cc0d70f96 0x12b400c83fb15ae) (w 0x1fcc3e881370a42 0x1b1438c865b079e 0x179c2fa87170dde 0x16d45fe861c8033)) (q (w 0x35e2888a268187 0xea2073c4af04f5 0x6140d6413789ce 0x143c66d416b835e) (w 0x6261678000830b 0x68a0d2c7f51235 0x1c44041ab871e 0xf542b38bb48387))) (q (q (w 0x806186800083b3 0x2104c0e11b89 0x7c4000427b868a 0x7960f2800083e3) (w 0x213ec2e30001 0xce40004297865a 0x3a60748000859f 0x2078c0f10001)) (q (w 0x40c00042df85be 0xb8e18580008207 0x2185c30f0001 0xc0400041eb83d6) (w 0xc0e18180008603 0xd32165c2cb0001 0xb34000430d85ae 0xc3e1998000859b)))) (q (q (q (w 0x2196c3350001 0x7cc00041ed83da 0x7d60fa800083e7 0xc5a18dc2d70635) (w 0xb5c0fb431785ae 0xb7616e800083ef 0x2170c2e10001 0xd1c00043338692)) (q (w 0xce64bc8000866b 0x219eca170001 0x24d40004345941e 0xd265058000868f) (w 0x21a6ca110001 0x272c00043b3941a 0x10e64fb800087cb 0x21a9c2d706a5))) (q (q (w 0x1d8400040ed81da 0x1236419800088ef 0x2251ca830001 0x305400044e59602) (w 0x156655280008a63 0x22bec7bd0001 0x18d4000458593ba 0x18d63a080008c23)) (q (w 0x2322c9370001 0x20a4000464b8f6e 0x5560aa80008ce7 0x2343c8fd0001) (w 0x313c000470198be 0x10b621680008e73 0x23a0c2d718a5 0x34340004761983e)))))) (q (q (q (q (w 0x1ede58780008f63 0x23decb7d0001 0x342c00047d5987e 0x14ee29d80008faf) (w 0x23f8c96b0001 0xb5c471417582ea 0x16f62de80008fe7 0x2384c7090001)) (q (w 0x172c000411f823e 0x15462a880008b97 0x22c22cec59d0001 0xb5c06a47f985ae) (w 0x64616b819081ab 0x2403c9270001 0x1cfc000421f843e 0xe561ca80008e7f))) (q (q (w 0x22a9c5530001 0x2a4000480b970e 0xb5e16b89e28153 0x21e1c3c30001) (w 0x1ac00040b18162 0x20a6596800080d7 0x2096c12d0001 0xb9c00047578eae)) (q (w 0x1dbe3b7800085cf 0x2079c0f30001 0x133c00040138026 0x122e2458000899f) (w 0x207ac0f50001 0xb6c00042ed85da 0x8cc63083fc8003 0x19d6037867485b7)))) (q (q (w 0x1792419c489185d 0x10f22f2c5ff059a 0x1bd453848399166 0x6e457180849077) (w 0x2741a88781056a 0xc8c0b3817104ba 0x11e441f8d110c22 0x331402881f5078e)) (q (w 0x162c43b85a31712 0x22ec30388910c26 0x1bac3748721113e 0xad444584e91916) (w 0x6e4167843d0afa 0x18141008155099e 0x30ec28c85ed10da 0x1463b885ef11e6)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,9335092958719735275572),(1,19949194611137382822494212),(3,16979533911),(4,119860593524869),(6,119860593524871),(7,119860593524883),(8,702641815212294172),(9,76170222711481077169332276),(10,1950074583315062789),(11,153933305790469),(12,60150258176829303877337113),(13,84634842762101855451463685),(15,8412152194057900466201),(18,62871669684264296399380622),(21,139103523110999),(24,108313439338637),(30,108209191577182775023968263),(31,968374535534575763),(32,79172890468361),(40,477892914577712971335917502488),(44,59847953106111429574983815),(47,3800452665380647936007),(49,10920940892388331929607),(50,119997989129293641252700230),(51,1261037035473543173),(53,138548733771828),(54,2398355975300804952081),(77,6789117975588439728263),(80,64987363579003348823711877),(81,14462598659850004193286),(83,71938096854073946101915783),(84,81922609283096),(88,828762947891413044),(90,113260906021007),(92,12617996332615759814681),(96,69520577224711166858862737),(97,1148555359772344495),(104,14352044306644888641580),(106,5756068781163868618805),(107,140202162356383),(115,563003285842878534),(116,84122639949876),(118,968361341596360756),(120,10000425012),(121,138546787024920),(122,1135013220244750388),(124,77078319190838247581622311),(126,10268876852),(128,10537312308),(129,10000310324),(130,1031445275376517253),(141,247720522044137497),(143,1062975421308510260),(144,212945636025492529259076435972),(147,689133764974657566),(150,1139528916379344948),(152,125354527105048),(154,9408979009258304897064),(155,193520556761167),(157,8523251546600273862791),(161,963857191877664901),(162,529893651369041128993021394985),(166,38386973832963681350393873),(170,1008912430745722932),(171,3579091739244912386068),(172,520009945263137002253722304037166133116994),(177,1860034479222349855),(181,67102393467518591308046478),(182,9408965508355027689662),(186,1148557005482696756),(187,21103948867122305313245451450893705241),(192,1279107512498626572),(194,67405658192317795200655400),(196,12013690932),(199,31434469665955660219686920),(200,5111711971772292256281481385705525),(203,1035927981531652233),(204,1720444882952609847),(205,1148544913941995703),(206,15436669071),(207,67405731727066671241920652),(208,563003285842878486),(209,140202430939295),(210,463922444504670270),(213,140202430881951),(225,68177841971287),(229,139103321989303),(231,139103590645929),(235,2695441),(236,544992185599582233),(238,89464348029149190027550728),(241,402942841365862934822927186514377579749380),(242,95119098552372),(243,1564849),(245,92919806599220),(246,125905424130100),(248,95118829854772),(249,125905692565556),(250,125905155432500),(251,774711505958502453),(253,1148540514956050552),(256,106115288473652),(260,96725429056282854917644313),(261,10847144907794660253702),(267,69823915520285844989608071),(271,127008962437172),(276,472945991415212087347591782481),(277,1491011),(279,292768062317428744),(283,1026906485068472348),(286,71939646596776408280121521),(288,76472232656823320564605068),(295,1769972931565568044),(298,7181353014),(300,32038674262801896899411984),(301,12483698833),(302,12483674284),(306,1265580220942393389),(307,860288146155643045),(308,175930383802423),(309,515044717463179285298995593348),(310,130857454665901),(312,572010485164728342),(315,3914977999496187675971710406951044),(317,11611119668),(318,828760198978109492),(319,544992731194359816),(320,7674624745370176069774),(322,9961593115210722435078),(323,123709890871416),(325,8781695141208057888974),(326,15302574166),(329,140204712902876),(331,12953542708),(332,1148538315932352583),(340,1062963875161890992),(343,8080394567646874599564),(348,138552894521440),(349,1022615248536987143355796742169),(351,12953534641),(353,7047484991408358850696),(357,12282388532),(358,12550823988),(359,12953428020),(362,63476640706440619675851502282241908741),(363,702645114753835061),(365,54504352009753514187822073206347735048),(366,12416491572),(367,12416360500),(368,11074183220),(369,106115288604724),(371,69218013764448476900016180),(374,127008962355252),(375,122414069709916001290829830),(383,106115288719412),(384,101717107875892),(385,101717107744820),(389,101716168220724),(390,864793394580521013),(391,12550643764),(393,544992733879001119),(394,4685909894469454848025),(395,833265997897203765),(397,864792844556238901),(400,11990775497364351410180),(402,544974042382540825),(403,92367097618472),(404,124258908332187),(405,2555846082063747991168796903096350),(406,16980074548),(407,77078282130749906077515828),(408,1139540462057152705),(409,16979828788),(410,16979959860),(411,16979968157),(412,11678228532),(413,12953296948),(414,1148524020133707828),(415,1148555359033942175),(418,828760199582089268),(419,16979968052),(420,1148557005549920308),(421,1026900988382969977),(422,9408668240540165390388),(423,99143871166988697640960004),(425,138550210428981),(436,138553565610070),(437,193520556695583),(441,106115691372716),(442,106115691282591),(443,140200686117036),(448,1148557008301580481),(450,105015642783903),(451,140200551833772),(452,140200551743647),(456,66800826302577616448790670),(457,77078356052838589796892830),(458,7084378487251285475380),(466,9408857406568660320428),(467,572010482681241625),(468,193520556818511),(469,207266465194015),(471,80273342496835),(472,548888),(473,828762948495392820),(474,108311694327940),(475,109411205955716),(476,116008275722372),(477,124804368744580),(481,1031425481684066356),(482,1459221259950268420),(486,125358017388676),(491,51682885181447),(493,21103644591356310488466182758950354988),(494,8191322758108935544991),(498,7121298997546895679540),(499,1148524018590228532),(500,117661570228358),(501,126457663250566),(502,7895909108658213396501),(503,10201260056),(504,980554901272097694701622673437),(511,9408979014206778687574),(512,15053020595190753755202),(514,112709740839044),(516,113809252466820),(517,292677233038494966657656471422686453891097),(518,12101532530699741241369),(519,120406322233476),(520,8523265057949247438998),(522,8449613206687204286623),(523,307041169708493862060008423452),(529,1044961022799651021),(530,9408879935012090527912),(534,1031424930250530868),(537,8080642276071874658451),(539,1612345848116158543),(540,1022418281489924148),(541,17114833089),(542,12953436212),(545,140201759989950),(546,1843224),(550,1062972121566273712),(551,77076954032733892203765910),(558,262472305868950137102397882384),(560,8302034753246746378385),(571,824251650474549300),(574,1787965337627672585),(577,1139532766213562525),(578,7748727289405614060789395989651518),(579,589329584920166268654061821960),(580,16980123700),(581,1134989028707237940),(582,623990997887383075624517271604),(584,7261414630130764430353781572075586),(592,15301812311),(593,869299193969295412),(595,345764107516461582118808967110381446242440),(596,140204713017569),(607,7933045821429597528223),(608,106115154313268),(611,1139532215585316984),(616,1013431975707672733),(617,1139534415682314385),(621,1860056469454905366),(624,855785096552194183),(626,1148557008100057140),(636,1148548761762881695),(637,1035947775090065607),(651,1035933475532513344),(654,1148539963723669556),(655,140204712779959),(662,15436906723),(664,1148557007630098484),(666,1010191112170186327141122588703),(668,8707908163813708087502),(669,1139536614974103604),(676,1139537163924217958),(678,1139533865389334624),(680,1013416031379775540),(681,8449626711987856973876),(682,16912416821),(684,106111194005532),(686,626464762382658490173450535057),(688,1135033558257049705),(690,127008962699471),(695,140202430685341),(699,1139536064412590180),(705,1139528366354800704),(706,828760198978150452),(707,3800421121490753363990),(708,31435650284611170206031889),(710,1639370194458083372),(715,9408965495159814340742),(718,9335083892139335950388),(719,8523265057949247488175),(720,1135037413527748780),(724,8707854109071897665669),(725,1044962121573064870),(732,1148544913673674942),(733,544992736026787920),(734,76473265985273361249894452),(735,1144045712428351662),(736,1860056472474886199),(737,1013431976714297489),(739,2150098845719631791801134525636612),(740,933473892937211103989964414984),(741,1044961019980455988),(742,139092516306972),(751,38386604753960420403027993),(754,1148542163887808564),(761,1819522427232485428),(765,968382234062151812),(769,9408974512256620175567),(772,3837215526049129201672),(776,7748326147773932134452),(779,67102504287595721525436558),(780,572010485164466207),(785,299613528476544788446226620420),(786,1751936540138848260),(787,3481897),(788,7674561691126296838279),(789,140202632290476),(790,3449113),(791,84672462872628),(792,1823994134176776196),(793,1842008532686258180),(794,1031424931324395572),(795,67102135271649454511538321),(796,38386604798997516188327944),(797,8301967182756440096913),(798,3547445),(799,227055460081734),(800,1261038134314082312),(801,3318031),(802,828762947757178932),(803,3481873),(804,3547409),(805,1031417233669251124),(806,1585336894333083677),(807,3837283092686849622024),(810,2629913),(812,3514649),(813,3547417),(814,3318043),(815,3350811),(817,3416349),(819,3547421),(820,470472832268456805746699124823),(821,3547423),(824,3350821),(825,97317316337716),(826,1261037034668236817),(830,3449129),(831,3726481016212118773782),(833,3547433),(834,14352044320389790793794),(835,109411407282228),(836,1783483730447679532),(837,1819512527466643500),(838,1842030525603495980),(839,7342659925882862485639),(841,238710573137821704),(842,3449141),(844,14362001461),(845,3837283093786361233416),(846,1400689310483095607),(847,4058752127205888040982),(849,3547447),(850,1261030437329993745),(856,3547457),(857,963857185367072791),(859,1148544913942167758),(860,3318085),(862,307041169708493860410606764060),(864,3449161),(865,3481929),(866,3514697),(868,3318109),(869,14942340130748496445506),(870,14610298737421724516418),(871,80273342496875),(872,756685010740740136),(873,1026900988382969956),(874,100615985537171),(875,544758600885731275451612209160),(876,3449175),(878,3514711),(880,56628540022791),(881,7932964730244871258176),(882,175926222856209),(883,1134987379439861884),(887,3514721),(888,1143994578694602878),(890,3383655),(891,139102583791702),(892,3481959),(894,32947139744644019507281964),(896,990907379896852532),(897,3726481016211514793992),(898,963850593599782998),(900,1148557008569704500),(901,463918592052871176),(902,684627416702812184),(904,69823350890518),(905,16980123822),(906,17047003262),(909,1008886589873487968),(910,55616491376532992417734791),(912,3416445),(913,3837283093786361249800),(915,3137889),(916,1139541563179573456),(920,139101174489247),(921,725163654659670032),(922,12101532525199028715525),(923,981900731069595794),(924,824254949345116212),(925,7139717697535322645810782765695020),(927,106115691372596),(928,105564861595701),(929,572023680109387831),(931,7121298996998213673105),(932,4503227309703474267309133080502280),(933,1261038134985220121),(936,139103590686889),(939,950360687451996212),(941,8449347462419258081413),(944,824250001542791220),(945,29059702849),(951,100616321048628),(957,12101528030948404568089),(960,119860593524856),(963,140203236565127),(968,126457864577158),(970,4095636594410358423596),(971,1144040757646008425),(974,711649014467035166),(977,10920936392636995239961),(979,31434469571377318393446417),(983,1035927977974374454),(984,9371774752391269875764),(985,140203236532443),(986,193520556802065),(987,1148557008099860532),(988,980554901272097694702830632989),(989,999917328870719511),(990,8449491592452351623220),(991,572004985794191385),(992,680100174420451336),(993,138003474841748),(994,1035911485299957784),(995,77078282337941882249027756),(999,824242854582845560),(1002,1148557008301187124),(1003,77077470433461223243579444),(1005,1135012670757634203),(1009,1035913684323213340),(1010,572010484359159839),(1011,138551351435420),(1012,1396163717603188767),(1013,7674683292164526555269),(1014,9224362949183750496415),(1015,36266631649398491095385318849015126654392035491844),(1016,140204712583220),(1017,584376917884791655969253031989),(1018,227056064118871),(1019,1139540461989929105),(1020,1139537709519003701),(1021,990910129280098437),(1023,1010196854899879905402200621122),(1024,63475837256996001871011892),(1027,1148524020133584948),(1029,1044961022799355956),(1033,9408663734191356371094),(1034,572008833883758614),(1040,123706333405224),(1044,1130504672546816052),(1045,69824827285535),(1046,6652887871751647589935397692555268),(1047,68010194902612202904330360),(1048,968387730613411945),(1049,963876431250243636),(1050,139103724937380),(1051,1071984270032773325),(1052,62871669760824940308865076),(1053,15237479035874883067945),(1055,80273342496888),(1057,9408668240540568223894),(1059,66527433334846),(1064,981902380337037398),(1071,14905541226988472623148),(1075,13209345994635333984324),(1081,12986944727638283509791),(1087,1148557008301383839),(1089,2576128492272046993798201755557932),(1091,66524816064553),(1095,175926222970911),(1096,188023401332823),(1097,3579082725447514112020),(1101,3468379737509561810952),(1103,3383639),(1104,3800452665381587591190),(1105,3383607),(1106,2287643984011888607240),(1108,279253415144636436),(1110,11437274089914821238809),(1113,62871669760833736603304081),(1114,9408807852129016660127),(1115,67103315912816914783772817),(1116,4685864846374794895368),(1117,3383679),(1118,391848905870336025),(1119,1139490979067232343),(1123,725145517147291678),(1124,140204712960220),(1126,69219305198682467560849567),(1129,833250051756654632),(1130,436900847076171846),(1131,4685968444013859700798),(1133,1148555358362935455),(1134,3800484194429417340950),(1136,1139538264443338948),(1138,2892097),(1139,3579091732649453535280),(1140,31434469665959508711882777),(1141,1720444882952658999),(1142,2629943),(1143,57429843203460139597349006),(1145,84122639728692),(1147,262470492037476332793191841836),(1149,7932928714643804070023),(1151,9408708773486836048025),(1153,3416373),(1155,21542936680),(1157,933473892937211103989964546073),(1158,463918594066292761),(1159,53198639728297634123858056),(1160,227055460081686),(1161,194070111248406),(1162,126457663250599),(1163,125354527137816),(1166,35738289102886),(1167,69823350890534),(1168,2629929),(1169,1017933926738911410),(1172,3837359667078345834504),(1173,3837359668177857462280),(1176,7895967656007152246870),(1177,1445725305683058743),(1180,1540300898059345990),(1181,1139531116677685405),(1182,1441221704109449264),(1184,572010484359217183),(1185,572010484359241759),(1187,1126024165750956215),(1188,1148545463832068262),(1192,23689961534),(1193,436900847075991614),(1195,17114833101),(1196,140204578291884),(1197,1071984268556165296),(1198,8781695131860396802182),(1199,193522435891277),(1200,31435023104310517017395208),(1201,153941761531912),(1203,1787965337157812228),(1206,1261030437330010129),(1208,14906410433264178700329),(1209,140204712845519),(1210,92370050777141),(1211,7637672709877039988872),(1216,92368640614409),(1217,436899743067701265),(1218,3579082725447514095624),(1219,2398324448454548594696),(1220,56829324605287432133439569433671221335),(1221,1148548761561579679),(1222,1261038134985170951),(1223,140204713033918),(1224,819741999438700567),(1225,436899745752227857),(1226,125908712800453),(1227,153940822007830),(1228,99140034721629317116772360),(1229,1044961022799282309),(1230,153934379556886),(1231,1139536614571753641),(1233,292760366809817110),(1234,9371914350785645805694),(1235,53171269930242354252782666467992838150),(1241,69825498456095),(1242,120960373522453),(1243,10920927384338228887577),(1245,137454121574547),(1246,6567757048903082606739),(1247,14094960859603549274190),(1248,1720444882482896927),(1249,17613609744133712665672854680073576454),(1250,130857454641328),(1251,1396151622304055327),(1252,10920940892388331929625),(1254,7674633752569565028488),(1255,197370860912734),(1257,968374535333118072),(1259,1135030266232430748),(1261,4685909891719199383577),(1263,5152323844186031364923433679986828),(1267,71937838568131166416920721),(1268,8523251547150365376687),(1270,1612398074985766950),(1274,9408911461310067622054),(1277,127008962560166),(1279,623989487800123290906336002184),(1280,1130533264211607716),(1284,1585336894333091919),(1292,140203706032305),(1294,153934245339143),(1296,140202632208556),(1300,1612345298226176038),(1301,170437120548886),(1302,1040457422635385037),(1306,16913301625),(1309,58488607943028570417822764366278213636),(1310,572023680109387807),(1312,1261030437598470149),(1314,140204712902846),(1315,14647012062339038109700),(1316,1720444883154198590),(1317,62871669679760696973426833),(1318,1585320401323122719),(1319,1072087508416986776079123554312),(1320,175926222889001),(1325,1396149973036507155),(1326,175930383802399),(1327,17614238573113873849913672600012554271),(1330,1148557008100139167),(1331,139653278580857),(1332,125356540370998),(1334,1148541614802854033),(1336,13208337187766832390185),(1337,128108541542441),(1338,1860056472005386327),(1339,125358687854678),(1340,1004420928095117432),(1341,14942159953224739758086),(1344,436900847075991600),(1346,120960708673605),(1348,15301845112),(1349,16913301624),(1350,968361341193584760),(1351,210015244132399),(1353,139103053660280),(1356,10920940888539839766533),(1359,9298127387684947132540),(1360,1612345848115683335),(1361,13209454081026391023695),(1364,9298163434072474353694),(1365,1148545463832150192),(1366,15237582615368918556697),(1371,140203236507838),(1374,120960709066900),(1375,175926223003679),(1378,175930383802427),(1379,19949194611138482535448580),(1381,12101532540045589946385),(1384,544992731194376212),(1389,66527433334832),(1390,7932955736241568268447),(1391,1396146123605008409),(1393,7637744768021773295756),(1394,1040449725315408017),(1395,855784546460033047),(1397,194065480204296),(1398,269902968788186869195566759980),(1400,18858123326),(1402,14905446628855839596585),(1406,1148548762098712766),(1407,16912416869),(1409,29058670654),(1410,1261055727171264537),(1411,122060220711062),(1412,67962582286406772106685809587392741382),(1416,1139538264174731440),(1420,1008928926440464542),(1421,1477295590098141252),(1422,122408425186410819356295234),(1423,119688342092277903713206338),(1425,25703227454),(1426,31433842382079911780335624),(1429,1585335794821480477),(1433,3579091732647842619412),(1435,35738289102870),(1439,8523224525002509770911),(1441,572013781887410217),(1442,53198639737299335484866695),(1444,1396151622303997977),(1446,1477290084553752584),(1450,7674638256168252850309),(1451,175926222888977),(1455,1747456585514975276),(1456,193520556818449),(1457,828762947890700311),(1458,139105000005852),(1459,1139516820946346144),(1460,42207532655818064186526380050776989832),(1461,140203236270257),(1462,1044961021591658672),(1468,126455112474729),(1469,140201625657503),(1473,120960977502356),(1476,129757876101284),(1477,55616491367525793297211525),(1480,1540287703718486038),(1481,6004063715513162776193889242218504),(1482,33249297426092078395867158),(1485,89464348038143194538647559),(1486,1540278906014588953),(1487,8120721449),(1488,16980123825),(1491,38387195238940657437827097),(1492,140202632265903),(1493,80273342496821),(1496,168797668231353639991157475904853425307652),(1497,26296424220610443178385433),(1499,9334921797191997907104),(1501,2576128491667288936085707345477676),(1502,68009715161149554038136982),(1503,140204511650014),(1504,38386973864503722820165663),(1508,140202833731774),(1512,140204712976574),(1513,1585336894333091871),(1515,1031445275040972933),(1516,1148548761964232863),(1517,140201625632927),(1519,1540287703248216083),(1522,8523395679382683246727),(1523,1139538264443338916),(1524,153933305790481),(1525,1139516821349007520),(1526,14093884482798926438455),(1528,8191322758109539254407),(1529,126459139006569),(1530,1612349146651205719),(1531,47833118335007),(1537,140201625485471),(1539,1720444884026400823),(1540,7563957791726800871560),(1541,3468379728164115685401),(1543,1148544913673478303),(1545,188023401275414),(1547,10773348927599706152964),(1549,9408965504507206557855),(1550,6004316231099598000573751083728900),(1554,1144031963700273247),(1557,15302656096),(1558,138553498476640),(1559,138552827387990),(1560,124809335308436),(1561,1261055726500126728),(1562,193520556818509),(1564,10268639318),(1565,8053768216),(1566,274853518764904977228000968708),(1569,1008926177124515936),(1570,14362542177),(1571,14906410421716555063337),(1572,1441291526788882463),(1573,139104060407987),(1581,170978420645919),(1582,35737819144214),(1586,140203236565158),(1587,1071984270166999175),(1589,869278299288141848),(1595,1071984270166999111),(1596,8191210140627843072027),(1600,1139516820878991505),(1603,38387859353261304466300969),(1604,93096623194273017586163732),(1606,154487222747158),(1607,292760366809817108),(1610,1720480069539602523),(1611,1720444883556900943),(1614,12101960385859286278169),(1615,1540300898462031959),(1616,12987985065750416695304),(1617,9408708772937214402710),(1620,7121271975400583823510),(1622,140203236565190),(1627,140204511649982),(1630,3800466180030907883537),(1632,140201625510047),(1633,139104261824705),(1634,129757876101316),(1640,14905446628856175190060),(1641,1135026966690889852),(1642,2150158270771006118245676664365097),(1645,981897982156013608),(1648,38387195238940657437827113),(1649,59243416400319521383055493),(1652,12483698857),(1654,3579082729298489434143),(1657,153933305774097),(1659,55617081744409742328144007),(1663,125354929758238),(1664,193520556679197),(1667,824246153117728888),(1668,9408979025751315046583),(1671,1035927981732978822),(1672,716156463525953656),(1673,1044962122311000230),(1674,1441221704109383721),(1675,1013432525396369528),(1676,1013430876330262687),(1679,1148540514217484408),(1680,752181411314696312),(1681,1148541615004549240),(1686,1148557008704413871),(1690,170435509936150),(1692,6752310067929776644246),(1693,7121271971552091701391),(1698,70126220757663846895968406),(1699,140204712665279),(1700,140204712779966),(1702,837764099362381959),(1707,711634717660880919),(1710,129757942767783),(1712,1148557005482746028),(1713,140204712583325),(1714,1062977069368598703),(1717,67102135271650004401569934),(1721,5645361291824506896504),(1722,1130507972356915350),(1723,1148557008099860637),(1725,154485075001366),(1727,68010194857576206630625400),(1728,8412471989218493407262),(1729,125355600846953),(1735,124809201172684),(1736,6752310066280509202582),(1737,15301804085),(1740,423386195406520339),(1741,1139532215585407016),(1743,15033630807),(1744,10201342039),(1747,66523205148692),(1749,140204712886445),(1752,626464762382690015370842128529),(1753,1026900988382969909),(1755,25233924137),(1762,11807303351597028188180)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2733475 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20342128bed1115 0x1d844064085843e 0x304c53881fd020e 0x21dc1ea856b0a9e) (w 0x21b42f787dd010a 0xc2c24640858bda 0x227c37a88bb010a 0x208c3f385250dd2)) (q (w 0x18143c584b900a2 0x23cc61d85ed10da 0x2032028c5ef0ee2 0xd1c15887a913ce) (w 0x7f42d189c111d6 0x28a45fa84910056 0x116c2f9874d0a5e 0x148c68084b10d96))) (q (q (w 0x2cac03588d5026e 0x1be41ea883d10fa 0x1cb444f86e90db6 0x10b43e740858dba) (w 0xdcc2f682fb10da 0xb2c24483451112 0x29c42a7880d03fa 0x208c0aa87dd0ad6)) (q (w 0x1be41ea8861010a 0x36c6cc40858db6 0x5560988770813b 0xf9a15ac1b509a1) (w 0x141c30d43e78392 0x13ac46e44258bfa 0x159c2fa4479823a 0xda61b48862891b)))) (q (q (q (w 0x12460e584970b05 0x124624884971005 0x201409f85eb0945 0x124442488190f42) (w 0x17ac07a449186d2 0xc142f5801281eb 0x203c41280f50902 0xdc41b68491000e)) (q (w 0x7a07ac35506ca 0x179c61d4365843e 0x51c244885506db 0x30e4419881686e3) (w 0xdb60a3836c8923 0x271a267c73117d5 0xf6a268c88f11da 0xf6e1ce8d1514a2))) (q (q (w 0x1e7a2a7c3cb0e01 0x21441018cc109a2 0x34b426187d1109a 0xd1c46489570e12) (w 0x17a42f3884b10aa 0x6244de44d190a6 0x200c1aa82e68afb 0x15cc4298313108e)) (q (w 0x13442db851485cf 0x2ac401829b035a 0x7f41aa825d05f6 0xe741918171053a) (w 0x11cc30882350462 0x1c740af870500b6 0x1a0c3728745036e 0x15cc6db87190d62))))) (q (q (q (q (w 0x9bc0fa81270936 0x214c24880fd03b6 0x2b6c42941278f3e 0x26c3a282a702e3) (w 0x214c2b9879f0e0a 0x1c043058c2e84df 0x62413783cb023e 0x49c21c875704fa)) (q (w 0x47e24880fd10a6 0xd1a093c3cb0f79 0x5c442a829d19ee 0x85c42685670bce) (w 0x192c49881270e0a 0x214c08f87d103da 0x211a08fc49101fa 0x85c42681718ace))) (q (q (w 0x49c498835f0e0a 0x18d40f6864b1006 0x47c429849101fa 0x214c1738490824f) (w 0x47e09387d1023e 0x214c40b85eb1065 0x85e4198852824f 0x85a0bbc57302ed)) (q (w 0x163c29c42178d32 0x200a137c4dd1b1e 0x9ba14dc9910d66 0x1cda137c4d90986) (w 0x30b2173c47308e2 0x15434743238a9a 0x164c0f9854080ab 0x12463df87a888e3)))) (q (q (q (w 0x2912268cd65068d 0x2ac1c844dd9a8e 0x6ec21e88390566 0x5f400e82d88567) (w 0x342200ec6631206 0x28b466d417d8bee 0xe465bc8d831062 0x1456339808d15c5)) (q (w 0x1f420c2c5090309 0xcca1c8c3270722 0x162e2f387df0bd6 0x17ac2f384890fbd) (w 0x4d44b98d9a8be7 0x179c3ef83270fa2 0x11f426f87b8826b 0x1bbc3c9814f07ba))) (q (q (w 0x1c5c1d587c90cb6 0x17d43a180190e32 0x20d2308c7cd0fb2 0x360c5bc83910002) (w 0xe462f585e70fbe 0x52409080451331 0x36406f80db0c22 0x102c6cd87170d8a)) (q (w 0x162c3bc87430f92 0x1e4c19387d108de 0x1f2c1c885f50756 0x1f4c09a87e10be6) (w 0x179c3ef87cd1042 0x16410c83468b17 0x165406685a90da2 0x1840c2812108d2)))))) (q (q (q (q (q (w 0x2b4402d80691302 0x162c0a883dd027e 0x196c3c9840b1b36 0x6438c83ab0f92) (w 0x1f841c885f50e86 0x17cc3e585eb026a 0xc9c3e8846f0f9a 0x20843e985e70fbe)) (q (w 0x6424c87588033 0x663ee83270fa2 0x1e2a02cc57300c5 0x18e07083ed000e) (w 0x231c1b783811115 0xa6c03188a90bd6 0xe5c28c81c7037e 0x18e24b82e50936))) (q (q (w 0xd5428084430a51 0x4d62ef8bb31116 0x1e2c09a8d190f51 0x18c24b84cb10a6) (w 0x4d6281846080c7 0x18e1a185eb00c5 0x1d920c2cb9110a5 0x18c3b88007092e)) (q (w 0xc4400c40638936 0x17e44ca87f2837f 0x163c5b285d90bb6 0x18c10b84cb0056) (w 0x71c4cf8d92838f 0x17ac24b80630996 0x1f5444540638912 0xe7444783610f52)))) (q (q (q (w 0x1f543f487a8838f 0x136c44542179146 0x71c3538119042e 0x1c41180070ee2) (w 0x71e24d828d00c6 0x71e0e385eb1b26 0xa4a10bc5950ba5 0x132c254859b1a46)) (q (w 0xae040802a8623 0xc9e088836f1151 0xdbe033863112e1 0xbd2050c0ff0141) (w 0x117403242c38586 0x86469c40658d9a 0xde438942198282 0xe062f3877086f3))) (q (q (w 0xe4639d836b14bd 0x18920c7c071031d 0x4821f6c10b022a 0x291c1f84045808a) (w 0x5440a58d0100d2 0x1b92205c6590dde 0x1e7c0de8745120e 0x232442b8573147a)) (q (w 0x23240e344618996 0x221c00c44a98996 0x215c1b08a77039e 0x205c26588030952) (w 0x23343e141cf8dee 0x369c51e80d90f3e 0x643b285f90ae6 0x132c3a8849b16ca))))) (q (q (q (q (w 0x215c42986f7102e 0x118400c43ff87fe 0x214c37b88170ea2 0x12641b843ff87fe) (w 0x936126801886e3 0x62230c8290c39 0x62413e41ed83da 0x128a074c0e90953)) (q (w 0x273419c44db8e7e 0x6e41f2874c8a53 0x1421bac3750402 0x222419d814708b6) (w 0x14616783750912 0x1aa1bac1b9099d 0x12e430c43e58bce 0x162e40687a90f16))) (q (q (w 0x1754221c44308d9 0xddc1f385b5138a 0xafc24d82cf087a 0x2c64221446d852e) (w 0x168429984608887 0x2ea458c84430ba6 0x10f41bb83e70b6a 0x122416783710902)) (q (w 0x80447f846d0936 0xf9214bc297057e 0x14443043e58912 0x122403585e700a3) (w 0x162c44543e78936 0x1ac19d83e510c2 0xf9c14b849b0912 0x30940428938852f)))) (q (q (q (w 0x21b43eb871500a2 0x122403584810bda 0xf5419d878b0ede 0x80421e859f10ee) (w 0xdc41f282970596 0x14624d83e510c2 0x14203cc0790031 0x80c4b0405181fa)) (q (w 0x8062c985d2810b 0x256a124c2490031 0x32b42d686b716d6 0x34d42ab42978aea) (w 0x255c62143718232 0x4cc181834c87cb 0xd6c151868c869b 0xa8e68a839d0746))) (q (q (w 0x51600c814510a5 0x9c1a3820d0585 0x7ac18082cb08ee 0xb0e2f380f2804f) (w 0xd140ed83851725 0x1ec21f3c2cb0c8a 0x87c3d2443d8606 0x110e00c85691b02)) (q (w 0x36c4ce8aa10241 0x1bd419987771482 0x1e9438c870f0cb6 0x125c3d083650bea) (w 0x1c3cf879b05ca 0x369c3d484430032 0x110e3d587a90032 0x1e7409c83b3068d))))))) (q (q (q (q (q (q (w 0x110c18088fb004e 0x1eac3d480070f3e 0x14ec1a544438596 0x23ec01383bb0697) (w 0xecc09c82cb0602 0xeca013c301068e 0x157c42344618602 0x11b44cb824a88db)) (q (w 0xd9c52e86ab0c5a 0x1184083800710ae 0xd1c0ba8ce9041a 0x9e0138301065a) (w 0x1c0a28a3d10ad 0x51619a83471ac2 0x5d66d380df0c45 0x2114172848104aa))) (q (q (w 0x6451e83330f1e 0x620a2c027028a 0x9e01381450ae6 0xcd40138d61068d) (w 0x1c40140278886 0x11862bd88e0828b 0x1e042f584890dcd 0x103e2028409081e)) (q (w 0x1b9c24c88bf0e09 0x11de45f86e688db 0xede1dc83b70929 0xeec6d3834b0031) (w 0x1b9c236870d107e 0x179429883928697 0x11f458f86f109ca 0x137c1db8107029e)))) (q (q (q (w 0x115c32d86ef0a42 0x17d42dd87190e2e 0x20fc1d783bb0d9e 0x36c20784970e36) (w 0x4b4008846d0e1a 0x11fc25684770e0a 0xee4373834b01b2 0x9bc3694011876a)) (q (w 0x11fc008855f0ada 0x1014204834b01b2 0x11dc3828497107e 0x461da86e70772) (w 0x11842c789750a7d 0x446d983b50776 0x14463540118dce 0xd2e30087ec84df))) (q (q (w 0x28b21d7c1c11715 0x6f409a43b58806 0xede2bf86fc826b 0x9da1ddc57f15d9) (w 0xcec1594277852a 0x76072801c8567 0x1342072c33b1071 0xa9c2c444058c16)) (q (w 0xaf615e80188813 0x620f2c1e50031 0xb1400c42ad855a 0x103e2bd8018858b) (w 0x62230c5790031 0xb8c00c4305860a 0xb1e163801885c7 0x62158c2b10031))))) (q (q (q (q (w 0x20400c423f847e 0x1fe03f80188103 0x6203ec07d0031 0x7ac00c407780ee) (w 0xc26184801883d7 0x62180c3010031 0x83c00c420d841a 0x8461088018841f)) (q (w 0x6210ac2150031 0x7bc00c41e983d2 0x8e611c801883df 0x6211dc23b0031) (w 0xc2c00c42138426 0x91612280188617 0x62121c2430031 0x91c00c424b8496))) (q (q (w 0x88611382208033 0x7e2111c2270445 0x89c0fb41f9844e 0x91e113831883ef) (w 0xc6a043c227010d 0x89c18b4319844e 0xc5e2578a4c844f 0x4218dc511160d)) (q (w 0x7b429e40118bce 0x46008883e88db 0x11b2147c28f0441 0x2a3c12c446d881e) (w 0x11de171801284b3 0x12be15e81e90031 0x12aa268c5931711 0x103c2e844e58c02)))) (q (q (q (w 0x14ee2788bc08a67 0x9722b4c5a50a95 0x2e22b6c2bd0562 0x1fea05cc85307aa) (w 0x1502263c403098e 0x7b22bcc591078e 0x15cc2af85790bd6 0x15fe20383b48af7)) (q (w 0x33cc3a682c70bad 0x1dc416c86970cb2 0x30c416cc0d908ca 0x16440ed81ed0a72) (w 0x15fc43b856b0af2 0x101c201855f0af6 0x15ee24d84c9078e 0x1644162840f0bad))) (q (q (w 0xcec04c457f88ca 0x2622c4c02f03ee 0x14fc618802d031a 0x119421782730b12) (w 0x164426483c70afe 0xbf41a98222805b 0x30c426080d505ae 0x72c24d853f0bc2)) (q (w 0x7dc2604099839a 0x24c04a83730132 0x73423385a9085e 0x24344068591005a) (w 0xf1c24b88530afe 0x21dc24d87710992 0x12cc21a8064805b 0x1b0c0c1889107fa)))))) (q (q (q (q (q (w 0x194432b8663113e 0x2661ea81510ca6 0x1ea408381fd1b21 0x1a0c582814f0462) (w 0x1aec1a786c70cb6 0x26406f80db0c66 0x11cc1dc88890072 0xb843e1847f0c1a)) (q (w 0x104c0ed81f70596 0x21f42bd852f0a32 0x203403983d5107a 0x21dc24d8771121a) (w 0x13241e3849710a6 0x36404c888881ab 0x14fc5008c310c1a 0x24c04a878b01aa))) (q (q (w 0x104c2d4842f0112 0x21f42bd852f0a32 0x125c4298877107a 0x1dc403984c9078e) (w 0x22623380b70936 0x8d410280231059 0x1b6433e8bdf1392 0x1b043bd807307aa)) (q (w 0x2262c880888047 0x141404ccd571135 0x1aac37240b789be 0x1d3406ac2a70046) (w 0x20f42bd852f0112 0x214c43b849b0ee2 0xb60168823092e 0x30c40ed82d903d9)))) (q (q (q (w 0x164420785390a82 0xf1c24d84070806 0x101c1da802d0992 0x32c02380c6805b) (w 0xd542f08484808f 0x244408382fb05f2 0x22645d889f042a 0x31e09781250021)) (q (w 0x48e09481230021 0x922092c1eb0edd 0x92a094c24d1a1e 0x4be17d82f904ce) (w 0xb4417d820d04b9 0x20fa0c1c843070e 0x6b40b381691a9a 0x7b432241678352))) (q (q (w 0x21842408322831b 0x7de2e2861c839b 0x2d1211ac0f10021 0x4bc124426780ee) (w 0xb462b3885a825f 0x15d42b280010a71 0x62c788350a56 0x1252154c43f0551)) (q (w 0x25cc1f242d9889a 0x1a7c40242e18a9a 0x141c2128a210b46 0xc8e19a854d05c2) (w 0x216c2d6842505c1 0x2012170c54d0646 0x1e841708111004e 0x9e431854d0a62))))) (q (q (q (q (w 0x18341a384210185 0x2912061c5f70b2a 0x310c2838393063e 0x9c3b3834d0186) (w 0x25cc40c8531066a 0x9e2f588630a9a 0x932170c3eb160d 0x83c025825d03ca)) (q (w 0x9be2f5826e863f 0xc8e4ca84d71579 0x1eaa1a6c2cf01ad 0x80c2f5834d0236) (w 0x128a08dc26f10f2 0xdf42f5851d091e 0x26d208dc11b101e 0x174c0a88421083e))) (q (q (w 0x256434085990cb2 0x7f410d80730462 0x328c6ba81df0ee6 0x21bc5b58573067a) (w 0xdf430e85dd0336 0x7f433f41df8b5a 0x124c3b989f506ca 0x334c0ef81070266)) (q (w 0x66c55b886f0a1a 0x1094237848106fa 0x3e456f419b8b5a 0x1d2c32888a3146a) (w 0x2aa41c18ab681f3 0x3e413741df8f56 0x46c0cd880f03be 0x46e220849481f3)))) (q (q (q (w 0x344a0cdc2a905b1 0x420efc4610422 0x26004800d001e 0x3620781ed0a81) (w 0x20da007c9950b22 0x9b43e3426f8aea 0x203a16cc5ad1556 0x9121a6c879121a)) (q (w 0x117c0044353863e 0xb1455589c506e7 0xe4e2d687b308c2 0xee623285990ba5) (w 0x149c1d6822705bd 0x126c2e9842708fe 0x2415f84c908ca 0x32dc2dc85db0bfe))) (q (q (w 0xe4c2d687b3156e 0xb7e0f484d0857f 0xb4c03c807f1755 0xe4e0f5827c85a7) (w 0xc0410981410161 0xeb60e688488163 0x221f2c0c10711 0x11c406b43fd9812)) (q (w 0x1fc0084407881e 0xc3c1588353049a 0xc2c074840f0672 0x1154439441f83da) (w 0x109e185811e8843 0x10be5e481a30011 0x90a21ac0ad0011 0x22179c2f303ce)))))))) (q (q (q (q (q (q (q (w 0x30e4b980c3084a 0x118415882110495 0x16610280588497 0x972102c2910445) (w 0xb3449144258bca 0xe464af83908883 0xfb40a4866d1839 0x67c60d43ed9532)) (q (w 0x13e0278204833f 0xa3a102c37d0e8d 0x1da2147cc650f0e 0x16d41a3444d80a2) (w 0x113440d44678186 0x145403d83fc889b 0x1ecc137800887fb 0x4f45f8426f8b5a))) (q (q (w 0x12163f786cc88e3 0xf3c1f98963160d 0x5ae0b582d687e7 0xa4c249c4c30011) (w 0xb0c251c95712e6 0x4404982668967 0x12ca133c0a10012 0xf2c20344b38bd6)) (q (w 0x148400a84848983 0x3404255832b02c2 0x17f42b7878d08f6 0x11bc240860f093e) (w 0x5863d5865b1102 0x442c980ed06a1 0x11c423184f90a66 0xb1c0b080090b66)))) (q (q (q (w 0x15e41de8acb0e9e 0x7b420784070796 0x1eac51a86e11546 0x1bd436286ef1692) (w 0x1c6438787170d46 0x158443c880f0bea 0x128c2f5822b08de 0x14c24a41618966)) (q (w 0x103c00c432b922a 0x14c024801983da 0x1cd2029c3e1092a 0x9fc2e48ac707e6) (w 0x1c6432d846f029e 0x99a13fc7170d8a 0x179c0b042678366 0xf862518c2c82c3))) (q (q (w 0x17ac161416182c2 0x7be0f7875a8587 0x2e0d7800b02f1 0x179c25181611049) (w 0x584167862a82c3 0x84421241618bd6 0x28d4632852b05da 0x128c23781610bd6)) (q (w 0x9f40f58a9e82c3 0xc04165848b072a 0x1a1c24a41798162 0xe4a242c46f072a) (w 0x121409c80110206 0x147416583010162 0x58624b81610bd6 0x9fa060c0c107b9))))) (q (q (q (q (w 0x15cc6d3898d134e 0x36dc38c865b0d62 0x2094407816100e6 0x17ac25180f31102) (w 0x305c5cd427f8456 0x1aec312867100b2 0xc9401083c50d6a 0x1a0c0a783f3019e)) (q (w 0x242c38c84570cb6 0x36dc29788791b4e 0x210400f807306ca 0x12042b984a301e6) (w 0x17ac13f816108de 0x183c26e80f880b3 0x109202cc05902c2 0x2654004852b0aa6))) (q (q (w 0x6b4227819d0156 0x28207cc46f092a 0x3e2050c1b30a2a 0x2f9409e849507ca) (w 0x19cc0d980a10022 0x2862b780ed08de 0x125c1f085e700b1 0x3e607d801080b3)) (q (w 0x2207dc9951579 0x164286850712ae 0x4f40078a34827b 0x16428685070012) (w 0x704604400f8bd6 0x244ab82c2827b 0x58602c850d0a0e 0x36425680fb003d)))) (q (q (q (w 0x1bbc6d385210bd6 0x12040b085f50e2e 0x164283850d09be 0x9a0e0c00f0ae6) (w 0x444402833d0bce 0x14443d0814f020e 0x17d438c865b00e6 0x704007857302c2)) (q (w 0x3e2f5805909fe 0x322013c40f16d9 0x1660d98c09086a 0x220b0c1bf06e9) (w 0x302402c81bf88c6 0x301c12a41c1858e 0x834389427f8b02 0xa042878d6a86cb))) (q (q (w 0x6cc09f8463015a 0x138c22b83da8503 0x1ac431e8dc486eb 0x16c0d981c08727) (w 0x70667981510e9a 0x13b422a85a511ad 0x1bcc37d8aa2878b 0x16dc211800887c3)) (q (w 0xf962eb85cf0bb2 0xfce149895703f5 0xd84211cb231491 0x1043dd864e884b) (w 0x14cc23184fb086b 0x24ec53c87810b6e 0xcdc15889b30f52 0x106c2f8886d0b1e)))))) (q (q (q (q (q (w 0x109435e84170826 0x5ec3028877078a 0x1dc4237883d10fa 0xfcc44583610932) (w 0x25442914417895a 0xd8435e84ed08aa 0x2b941ef8434889f 0x10d649d8a790f02)) (q (w 0x10d4242c9b30f51 0x113c209841b08ae 0x5ec3028417084a 0x222c237883d10fa) (w 0x12643b884ad07e6 0xf4e1e98568882f 0x217c09f825f1a89 0x21f44d9839d0f52))) (q (q (w 0x21dc23084ab842a 0x1ba435886f507a6 0x115436485230de6 0x21f435e84bd09da) (w 0xa0413343d3907a 0x1b5a133c6d5058e 0x12ce3a6804108b6 0x138c25982670909)) (q (w 0x1dc41f9888b093e 0x4146c944c38932 0x1e04238883f01fe 0x11bc49d86d514f2) (w 0x104c1f9888b090a 0x105c40684c307a6 0xfcc445817b0c0a 0x22ec64b43d3895a)))) (q (q (q (w 0x115427685230dd2 0x105c2558876882f 0x1b2429186f30d62 0x12f440684ed08aa) (w 0x20f443e844f0d7a 0x1aac36083f88957 0xd8448f839d0a8e 0x16dc2e884630082)) (q (w 0x21b419b858f0562 0x12643b888770ac6 0x1e042af83f31116 0x7f43a444bd9276) (w 0x2b941ef85ab0082 0x24ec53c8781097a 0x11bc1b089410f52 0x12643b883f31116))) (q (q (w 0x10fc2e843df8abe 0x29e43c084950b6e 0x250c3d4893b027e 0x21b419b858f0562) (w 0xfcc445846f0ac6 0x24ec242443f8abe 0x21dc10a85ab0f02 0x115c1ef880d087e)) (q (w 0x157c44584130836 0xf7e25683f307a6 0x116c29c8403087d 0x99c56e874d0bc2) (w 0x108c1aa83670f52 0x21b419b858f041a 0x157c1f9888b0ac6 0x26cc4454423893e))))) (q (q (q (q (w 0x35141288336887f 0x131c4e9843f0f52 0x21dc10a85ab0f02 0x127c212880d0846) (w 0xf4c2af83df0956 0x181425683f31116 0x102c35743d382f6 0x1d042df43df84d2)) (q (w 0x108e1cb8d930a66 0xb1c21183b51b25 0x143c259859508d2 0x1ea426f8a790a12) (w 0x222c2408c3b1366 0x7546b5442387e6 0x14ca15ec2c7057a 0x11246c984258b1e))) (q (q (w 0x20341ee83eb0f22 0xc32224c9b30f52 0x103c07d84af0696 0x11c4109804d1b26) (w 0x67415e844905ae 0x20341ee813f0a32 0x20f41cb80e107be 0x26cc3d4846f10fa)) (q (w 0xaf63c583f31116 0x8546a282df1b25 0x4fc15e846105af 0x3841ef880d0846) (w 0x21f42408c3b0932 0x222c4d987a9107a 0x317216fc78b07e6 0x8e417b430d8222)))) (q (q (q (w 0x7a42f0838515ba 0x17c443685790a72 0x29e4284850f0b2a 0xaf20f4c13f0abe) (w 0x203409f81e905ae 0x30ec24c80e107be 0x157c41e887d0902 0xfcc44589b30f52)) (q (w 0xf4c25682df0f16 0x8e6499826883d3 0x1e020f4c1e90aa9 0x21b215ec565076a) (w 0x287441f89b7020a 0x36406e81210072 0x18b4033899d02a2 0x1cc41e84810cfa))) (q (q (w 0xb5e287841480cf 0x17bc44483f3087d 0x19c37642df895a 0x203422a86d50a46) (w 0x20f443e844f0d7a 0x22241f9888b0f16 0x1ea425681e90bde 0x24c234824085ef)) (q (w 0x15c425980938366 0x90649d82bd10da 0xd2e2b882bd10d9 0xb7c3d4824114f1) (w 0x222426f88770f16 0xf4e25681e90bde 0x17bc44484ad07e5 0x2b941208008882b))))))) (q (q (q (q (q (q (w 0x90649d834b0966 0x1af4209841b0869 0x904271851b09da 0x24ec1a582931116) (w 0x21dc1e982df0f52 0x20f443e81e9095a 0x1e2c2f7888908de 0x1ac432d836e8483)) (q (w 0x1ea40498a7885bf 0xfcc44584b31366 0x17bc44484ad09be 0x9040f4856b0f16) (w 0x114402680868127 0x2cc23185b700b2 0xcdc07d8105056e 0x22ec64a404d9276))) (q (q (w 0x4432880a502d6 0x3fc0778151151a 0x364a02cc14701b2 0x115c17b404d809a) (w 0x13406c80591666 0x22240a384ad0966 0x1ea42b580730f16 0x24c20a888b1366)) (q (w 0x1660f485ef0482 0x364204804d0e99 0x1034363865b02a2 0x146c27686bd0836) (w 0x26cc3d4805909c6 0x15ac04984151116 0x21f40f484ad00e6 0x51c2f78889107a)))) (q (q (q (w 0x21b2026c2410f16 0x1a4c38181db106a 0xf6a02cc0e100e6 0xfcc357888b07c2) (w 0x15ac0a886590cb6 0x21dc41e887d00e6 0x12dc25880e100b2 0x22240f484ad009a)) (q (w 0x120461d404d8bde 0x1b92026c04d00b3 0x22da049c6a50caa 0x6cc23a85090182) (w 0x30624b88608167 0x163c1f2404d809a 0xd0c41140ef96ca 0x46c19840fb809a))) (q (q (w 0xf2c4ca85fb0552 0x2e845b28c890bf2 0x240c23784ad0b1e 0x208c03981510ca6) (w 0x1e2c0708d93009a 0x125207dc77101f6 0x265416b8a8d0552 0x2d9464485f90796)) (q (w 0x240c237858f1742 0xc9c0a887a90ca6 0x1e2c6c980e100e6 0x12b407d880d0686) (w 0x3ee3b8804d1046 0x3ba07fc7e50f51 0xb145b2840f0bf2 0x208c25680ef8e26))))) (q (q (q (q (w 0x13607d8d93009a 0x12b402683f31115 0x291c0a7404d8aaa 0x72c40640fb88fa) (w 0x1b0c16d411b80c6 0x51c02c416b8c4e 0x9c436404d809a 0x1d342f887131166)) (q (w 0xb14449845308b6 0x1e2c07083270f52 0x6ec63c817e804f 0x196c33386750e9a) (w 0x36c202cc0e10de6 0x149422d874d0376 0x38419387a900b2 0x2a4c0778d9280b3))) (q (q (w 0x41c02c40ef8a1e 0x3bc398878b004e 0x38419387a9009a 0x10ec44540278f16) (w 0x9e2aa802700b3 0xdec077c36505f5 0x3ba0e5c305027e 0x1fda077c379060a)) (q (w 0xd455e8a930c16 0x1c4c10682430066 0x274c03e8305058a 0x2d9c0e581d101de) (w 0x9c4068555060a 0x9e1a1877110c2 0x3be26b84c50011 0x1d34020845b1309)))) (q (q (q (w 0x9e01385548397 0x15520e8cae30f01 0x222c0f4c5110946 0x21f418683df0f52) (w 0x1e2c0708823107a 0x2a4c1f942418ee2 0x340444142db92e6 0x1bcc104839d0a42)) (q (w 0x196432d89030d5e 0xd6c12c42f78ca6 0x1aa4104839d0746 0x199433188bb0d2a) (w 0x484069817f0cc2 0x52c0a8803b00d2 0x3844c189b305ee 0x148426f84a281a7))) (q (q (w 0x196c2f786f31112 0x7a43d4417f809a 0x3404210853483d3 0x171c1ce42598a42) (w 0x96437986b10726 0x1a40f481090c66 0x5fc0a581510076 0x13424080d31116)) (q (w 0x208c070883d10fa 0x1dc4013878b0482 0xd84578403b90c2 0x1bbc22b852480d3) (w 0x254c52386af163e 0x34e1b08b37073a 0x222449d81c101c6 0x14ec3d480690bde)))))) (q (q (q (q (q (w 0x1a641e887d009a 0x1554084c4d907e5 0x208c03481c19116 0x24ec133406990c2) (w 0x26cc3d4855503d3 0xfe2120c04d0396 0x196c3608be9008a 0x1ed422d86f30dda)) (q (w 0x64c0f4874d0082 0x2a14406883d0902 0x26cc3d4855509b2 0x90406c80e301ba) (w 0x20344308823009a 0x358c2aa41e980d2 0x20340f4888b0483 0x1dc4013803b00d2))) (q (q (w 0x89c09f855c804f 0x1ea441181bb099e 0x222c4448bd305ee 0x196c0bf85ef0de6) (w 0x1cc0ab815109be 0x20f443e804d0396 0x1dc40708861004e 0xd0c2aa403b8f16)) (q (w 0x5fe411803b00d3 0x42422a83751115 0x1abc37988890a4a 0x54432c865b0bde) (w 0x21f4026807302ae 0x21843b8817f107a 0x208a0bfc03b004e 0x2bac5e9406980d2)))) (q (q (q (w 0x20f443e80d28377 0x149450483748397 0x19c35586ed0a42 0x222c0e5880d0daa) (w 0x21f4026810909b2 0x22033c193107a 0x19c2aa41098646 0x1bcc08782de80cf)) (q (w 0x1ea40e08bd30376 0x21f4026807300ce 0x38c06e8069107a 0x21843b8803b02fe) (w 0x13c17e4027804e 0xee0ce83dd0bc6 0x120461c8497004d 0x13601d81ac804f))) (q (q (w 0x90c389803304ed 0x2045db8beb02be 0x20fa019c2c50392 0x132027c09b075e) (w 0x2a3c119404d827e 0x65c126406783fe 0xb0431b4069848a 0x2bfa04dc5090166)) (q (w 0x46c24e40b38236 0x1554411802701bb 0x100c22f8d7e81c7 0x65e68f8d7682ff) (w 0x720ddc0270939 0xd6c32e863102ca 0x824445885f09e6 0x203448186af10fe))))) (q (q (q (q (w 0x45c08686530cb2 0x161c33a822f0232 0x21dc43e883d01c2 0x1040c988530ff2) (w 0x132c26f85c30e9a 0x38c3b881bb004e 0x120c15a882e803b 0x6ec265801d0f16)) (q (w 0x71c406401d89be 0x1e2c4648d630383 0x44c27b85871116 0x132c3b8801d0f52) (w 0x22243fc88770376 0x194200ec02710a6 0x85c68b41cb8c7e 0xb1c2e189cd0b7e))) (q (q (w 0x16c0de846b026a 0x72c33a81510e9a 0x161c08c880d10fe 0x132c3b8878b01c2) (w 0x1fe443b83d50376 0x7401388531112 0x345c2418780826b 0x2fd44e7888a83d3)) (q (w 0x103c2d1886d12ae 0x165458884650ba6 0xcdc0bf82b103d2 0x21dc0dd84cb026a) (w 0x9c42988890ff2 0x348c6244135803a 0x134c0e282c71812 0x1b7c02d80410d62)))) (q (q (q (w 0x302c05c889b0f16 0x38c09a87a90226 0x21dc1ea81bb0ee2 0x9c42988890ff2) (w 0x72c0a840b9803a 0x9c429878b01c2 0x19a443640e18ee2 0x7a42ca8c4b005a)) (q (w 0x264265817f0716 0x243440680e1066e 0x7405c80730632 0x22243fc887707aa) (w 0x9c071839710a6 0x762f781bb0ee2 0x2661c782b5085d 0x2e6372865512d9))) (q (q (w 0x38647f82ad0e25 0x13a4275888b0f52 0x4d6056826a81c7 0x2040e48d3b0191) (w 0x148c389874d08a6 0xb1448886e916c2 0x214c41188d301c6 0x173a0bfc027003a)) (q (w 0x2e842c785751986 0x22840ddc8771b26 0x2d820e2c02710a6 0x2034640874d1226) (w 0x214c274801d038a 0x22240bf8059004e 0x81202cc5ef1046 0xd040c1417f8592))))))))) (q (q (q (q (q (q (q (q (w 0x3843d4811d101a 0x21da070c889020e 0x2d8437480890fea 0xcc08e874d101a) (w 0x222c0b083430f52 0x208c44480e301c2 0x744698059020e 0xce2f7802710a6)) (q (w 0x222437487f50375 0x1c4a044c02710a6 0x57439882c9094e 0x13a40448b610e9a) (w 0x214c00e81b91116 0x22601388890a32 0x2244ab8d1f14c9 0x203408e87a9020e))) (q (q (w 0x16400e8823060e 0x17bc01388531112 0x6e426785548113 0x214c08e87a9003a) (w 0x15ac49540e1804e 0xd0420840e387aa 0x1c422d80e310ee 0x208c4448c810e9a)) (q (w 0x742f7888b09d2 0x20340138853020e 0x164019808901c2 0x32f443b40e39046) (w 0x187c65b874d09be 0x328c1be817f0bba 0x214c070880d01c6 0x41c411801d004e)))) (q (q (q (w 0xce044803300b2 0x214c02cc4e90471 0x2264458033004e 0x4ba070c4e90349) (w 0x118410a82f905a6 0x3ac07c40e38612 0x3240af80a501d7 0x1d3422981b70102)) (q (w 0xe7c5b08523053a 0x13a43fa86a70dd2 0x3ac0af40f99116 0x2d843a681b70102) (w 0xbec10987f50dd2 0x38c43b80f906aa 0xcc4d987a90256 0x9c429888b09d2))) (q (q (w 0x74044880d0612 0x9c53a88528103 0x4dc20040e39116 0x1ba41518d010c9a) (w 0x239437240eb8d4e 0x19340ac40f996c2 0x3ac45d84e91a02 0x26fc1e88938825f)) (q (w 0x22ec151870709d2 0x4bc37986b1113e 0x20f443e80eb01c6 0x214c44580330102) (w 0x1ec6b940e3804e 0x4be4ff80ee81d7 0x6441608c0903a1 0x3de00e80f7055e))))) (q (q (q (q (w 0x3da0acc38b16d1 0xcc1cb8519025e 0x2940b488ee81ef 0x24441f838504ba) (w 0x56419b80f7011a 0x1ccc09586d501d6 0x26cc07c87a90e9a 0x203444584e9003a)) (q (w 0x146401388530112 0x38c3c580330102 0x2f6c3b186f28103 0xa4c2568a930f6a) (w 0x23604a80ca8113 0x2a4c4a9835517b5 0x255c68f8293095a 0xb0401240958aaa))) (q (q (w 0x6dc6018463015a 0x224149874d1526 0x7426f855512ae 0x254019817b0102) (w 0x2352044c0330102 0x251c12e40958972 0x16d44648dab0a5a 0x35244c78a9305ce)) (q (w 0x38e4ab85f717a2 0xd540be84ad12a5 0x20342f7888901c6 0x2243d484eb17ee) (w 0x9c42980330102 0x3de5fb87a88113 0x15544298957032e 0x9c04080890f16)))) (q (q (q (w 0x2f2013c033101a 0x1ab40d68647013e 0xa9c07c86e509be 0x202019c07108b6) (w 0x9c044878b0482 0x5f428f8a92804f 0x126c00e408181c6 0x21200ec02710c2)) (q (w 0x262013c56b07aa 0x115c49440858a0a 0x8c3554089896a 0x26612880688047) (w 0x27e5b285d917cd 0x173a05ec4690011 0xb042c9809113be 0x44c385409184a2))) (q (q (w 0x16cc136838681c7 0x20ac407412b9792 0x8ac205412f8f56 0x137c2e4415985ca) (w 0x152443c416196c2 0x301c031881e82d3 0x160412a88851102 0x5f610682f480c7)) (q (w 0x2f620bfc321069d 0x5240bf41838706 0x58622d81608293 0x5fe401800f1021) (w 0x1160a7804507f5 0x21520c8c3b50011 0x27ea0cbc88d001e 0x8c419281fd079e)))))) (q (q (q (q (q (w 0x20d466281db077a 0x1a0c03985730b1e 0x1eb20d2cdb70e32 0x205a0dcc79f001e) (w 0x5820ddc827001e 0x1be38b86ef00de 0x586424800f10c9 0xd3a0e2c46506e5)) (q (w 0x18c423e83d9007a 0x159c34586890d72 0x1c3c37a87190cb6 0xf624687170d8a) (w 0x203a0e4c00710c5 0x160c4124145828a 0x2c741d486ca8397 0x13920e8cd010c9a))) (q (q (w 0x107430341e98652 0x7fe22b84b507ee 0xa3a102c4d50925 0x15d422f85b90256) (w 0x3c425412b8d6e 0xe1456e420990e2 0x70e0e18254842f 0x41416b84710021)) (q (w 0x2172113c46f132a 0x3d430a406380c6 0x29400840f58b4e 0x1e3c00787828473) (w 0x90e25a87fe8483 0x2efa00ec5eb0039 0x9bc22f850105b2 0x21c45c4887a84ab)))) (q (q (q (w 0xc2c21c8be684b3 0x99e00e81ed081e 0x321a099c1330879 0xb7441a426b8ae6) (w 0xc0c0a2826b02d2 0x109c0288583023e 0x7424c806b000e 0x814660879e84db)) (q (w 0x215c4648313068e 0x15cc028858304da 0x47c1818145084e 0x7424c806b000e) (w 0x9b600e8332823f 0x99a137c49b0759 0xf9a133c01d01fa 0x1fd40af867900b6))) (q (q (w 0x3841b387a9036e 0x15ac21687cf0606 0x87c43b8cbd0e9a 0x2034070c01d09d2) (w 0x7413380fd00b2 0x33b466087a884cf 0x20341a384ad040a 0x3f444587d71192)) (q (w 0x9bc429801d04ce 0x1ac24c811f1046 0x5c2035c01d00a2 0x110208fc19706c2) (w 0x265412e8171803a 0xbb42b281df08da 0x21e20efc01d0a56 0x221c42a81df023e))))) (q (q (q (q (w 0x42208fc19706c2 0x4fc10f82810136 0x19bc0f1409b803a 0x290452881d10242) (w 0x53c067809b0f1a 0x1a0c37784430e9e 0x1bc06c86b10cb6 0x369c38c87170756)) (q (w 0x21e40bc85f500e6 0x47c407821f0ac2 0xe5c44088410a5e 0x11bc0cb806b0ee6) (w 0x1ac6d0801d10aa 0x2e7208fc3690213 0x1a7436e85a318ee 0x5a429582eb0d42))) (q (q (w 0xd84240840f03b2 0x1ac3b9811f0232 0x9540ec816882f3 0x12040848863081e) (w 0x22340358773023e 0xaec387417982f2 0x218c1a68db70256 0x1dcc08f84810212)) (q (w 0x4260bc82e500d6 0xe74568821316c5 0xc040c680d90916 0x15842fa87190d62) (w 0x12040848145043e 0x740358773023e 0x53c010814882f3 0x1cc3bd8da707aa)))) (q (q (q (w 0x1c5c36287190cb6 0x5a42b081790bea 0x12040848145043e 0x1ac3b9852f023e) (w 0x42084c01d1082 0x934025848b0952 0x103c16285cb048a 0x209400e82e303da)) (q (w 0x5dc2ac411f8212 0xae400e88811082 0x215408488250ee6 0x47e08f806b032e) (w 0x136c17f83c3153d 0x215408f880f0596 0x47e00e8109104a 0x1d3c23582b30b85))) (q (q (w 0x244443184df17d2 0x223432d812f155a 0x36dc14b87190e1e 0x203c08c8477069a) (w 0x2094240801305fe 0x1ac3b9811f0212 0x12243af4013803a 0x1c6435882690213)) (q (w 0x1dd40ef87c50bea 0x740038765001e 0x63208fc06b0026 0x1d7418080b10152) (w 0x1c0358765023e 0x82a054c01d0026 0x7441748677143a 0x1674451862d0dde))))))) (q (q (q (q (q (q (w 0x1abc3f182d10ace 0xe7442386a70d56 0x74172822b06c2 0x1ad423e834e823f) (w 0x125434286cd079e 0x193468080df01b6 0x56416b86e310ce 0x1e6437a86c50dde)) (q (w 0x17d41d3870f0e2e 0x207c28b881d1032 0x11bc297811f0b9a 0x77c24b82e50456) (w 0x9e413683cb077a 0x163c0068489068e 0x168c212411f803a 0xf3c1fb854b08a6))) (q (q (w 0x269437a86c5092a 0x6e4387871705ae 0x9643cb8313091a 0xac4244811f0376) (w 0x341de83cb068e 0x1c297858f03be 0x74007846f03da 0xeca08fc0a90026)) (q (w 0x4be00e83010bf6 0xac410780770031 0x540224077803a 0x1b3432f847d02ca) (w 0xd6c680864d0802 0x1c6432d83ab108e 0x1ff438b86ef0d8a 0x219c03b8011019a)))) (q (q (q (w 0x1c5c39e86f50d8a 0x1ebc246806f0e1e 0x20240bf877d100a 0x12241a3812f0456) (w 0x341de83cb04da 0x1c24b858f03be 0x8d2006c01d08de 0xc04058818d0786)) (q (w 0x3200ac01d0596 0x2a4009811f0386 0x1ac0e7849c801b 0xb940098007001a) (w 0x211c5b18ad0808b 0xd1c06c820d0ace 0xc040c681690b06 0x1140a2821f0912))) (q (q (w 0x7400980a9001a 0x600e8000801b 0xa2401880c503a9 0x44043822301da) (w 0x13401d80550f22 0x11bc1e582d707ba 0xb2c10b8385027e 0x27b425f4031803a)) (q (w 0x7f40188abd040a 0xb2c2378335042e 0x15cc2fa870f0dea 0x9ac084403b803a) (w 0x3c3ba80010ed6 0x742444045803a 0x1d4c0e88970809b 0xeac3aa803b0202))))) (q (q (q (q (w 0x1db41d8804d0ebe 0x1ac428c800f0eea 0x17d438b86ef0e32 0x1d7410f876b0ae6) (w 0x34009801d008a 0x125c3b3404580d6 0x1e22022c06b008a 0x5dc19983ed0406)) (q (w 0x1c13f8da7133a 0x1c64341865b173e 0x15cc2fa870f1176 0x5dc3bf406f803a) (w 0x122400e881f0666 0x745cf852f00de 0x369c1f6899c80df 0x1c64341865b173e))) (q (q (w 0x80c00e85730bea 0x1be297806f10f6 0x1464035803b0885 0x3641cb8013034a) (w 0x7400680451b4e 0x294442f88468153 0x1c5c3778b9f03a2 0x15cc2fa87190d62)) (q (w 0x74199877c8213 0x1e24018812c823f 0x47c22180a9066a 0x17d41cb83ab0212) (w 0x1bc0e185190ae6 0x340078045034a 0x42600e806b0026 0x740bd82d50005)))) (q (q (q (w 0x1dfc5208a3a823f 0x2af41de8325023e 0x12b406c80cf021e 0x13c45e98da7133a) (w 0x1c64341865b173e 0x1c5c377870f1176 0xea08fc5730bea 0x47c3cc8da701b2)) (q (w 0x1bc28c87fd103a 0x70c084800f034a 0x3c0d2806f009a 0x4c006804500d6) (w 0xccc0ba82408077 0x204443d81bb0152 0x1bc0e1804d0076 0x3c0098007034a))) (q (q (w 0x740068045173e 0x1be24488188077 0x29045288ac50079 0x53c067826d0f0a) (w 0x1ac45cf80731b4e 0x15cc2fa87190cb6 0x69442d800f10ca 0x216c07a806f092e)) (q (w 0x18c24b81a510ca 0x17d438788bb0076 0x3c0068573008a 0x3600e8013000e) (w 0xee28c806b093a 0x3401d83ff1091 0x2224006c013000e 0x12040068c3a8027)))))) (q (q (q (q (q (w 0x340407d86cc8077 0x22ec31686ef1492 0x1aac35780db01be 0x1e2c1ce83df0d4e) (w 0x77c43b83c504da 0x8ac43e882306c2 0x2034233888b002a 0x4c01d801d002a)) (q (w 0x304009804d001a 0x24841f64015801a 0x1e2c1ef803d84d2 0x80c1b088a50666) (w 0x1cc41e887d0a5e 0x119c445803b1046 0x4c00088770ad6 0x11600e8015001a))) (q (q (w 0x18e00e83330025 0xf843268d0107b5 0x196432d86af0de6 0xf145d8406f8ad6) (w 0x13c41b3810f12a6 0x81415484be8153 0xc410b847f0512 0xcd41a380a90f52)) (q (w 0x29040a8899d01b2 0xb2c031878b00de 0x222c43b8045101a 0x1ac2c784670002) (w 0x20f443e801308de 0x208c28c801500e6 0x30400e800d0076 0x6009804d001a)))) (q (q (q (w 0x3c41588353107d 0x103c1e18347065a 0x20341658301031a 0x4e00e81ed174e) (w 0x7b4009883510ed 0x103c04f4013803a 0x2184265801d03da 0x214c03587710026)) (q (w 0x4e00688890002 0x56000806b1889 0x222c00a831110c1 0x3441188890026) (w 0x21dc01183a28027 0x174c2af8575053a 0x265422f85b70e52 0xd1c2ed85f90b7a))) (q (q (w 0x20f4297858f16ca 0x4429806b0ee2 0x218426580131046 0x740068889002a) (w 0x34035888901ba 0x109c3b240018002 0x12641c0400d803a 0xd42006c001001a)) (q (w 0x74207841f1016 0x562f388228027 0x8e006800100b2 0x8c1d6849b0701) (w 0x3600684810002 0x34011c0510701 0x2006c01d0002 0xdb4000403b8bce))))) (q (q (q (q (w 0x16600e857c808b 0x27341de8b1b0ab5 0xce429e85b1043a 0x13c29581b705ba) (w 0x15d407e805901d6 0x7d43ad4063803a 0x114c5a6406b803a 0x273411683bd0ab6)) (q (w 0xe6c29e85b1043a 0x15d403182dd0672 0x13c29581b706c2 0x164075806b0022) (w 0x21dc3c5801d01fa 0x1b043778ce11656 0x1ea43a681070d62 0x2054397872b0e5a))) (q (q (w 0xd845f685e7029a 0x54000882b09d2 0x126c0e640158002 0xe040068045002a) (w 0x624219400d8002 0x140c27e8190802b 0x4011800c808b 0xb34009400d803a)) (q (w 0x7b418585850872 0x14407e80010c0a 0x4f40df4013803a 0x16400880750a52) (w 0x3f433983fd0246 0x8e00e856f0362 0x2afc09b8cd50741 0x68435386e9186a)))) (q (q (q (w 0x8ac1d6816309d6 0xd7c08e848105ca 0x21f402888230936 0x9a027c01d0002) (w 0x9e22d8071054e 0x20ea031c2031239 0x23da035c3d50ad6 0x1c7c35f8a5103fe)) (q (w 0xd741ab806b0d4e 0x25407384e700c6 0x9c3a680230f16 0xb94115856b07aa) (w 0x144411888b10fa 0x7d44cd4063803a 0x56c197406b803a 0x344441f81ad00b2))) (q (q (w 0x111c225859700d6 0x1e1c14786b70aea 0x18c43b852b195a 0x14407e82e50002) (w 0xeb402787a91116 0x30ec24d801d0902 0xe0400680130076 0x1f4671400d8002)) (q (w 0x97403b80110796 0x3b418781b30122 0x7420781ed0202 0x100406f86328027) (w 0x624078827c809f 0x1de00e833a80b3 0x845658b030d8d 0x4c3a68cf3158e)))))))) (q (q (q (q (q (w 0xb9411581110f52 0x1b843c583610c1e 0x3401d81df10ee 0x2bc41b08b37003a) (w 0x93c051407d86c2 0x2b145ab801b0542 0x2463588649127a 0x1cbc1fc8545180d)) (q (w 0x2b1c01080910d8e 0x1d34020845b19e6 0x44408a87a90026 0x183c43e82e50456) (w 0x340ef8877082e 0x7403e803b0f16 0xfd400980fe8043 0x77c01d800d0082))) (q (q (w 0x840a740138c1e 0x1e2c03e8013001a 0x37c06940138076 0x2bc400984b907be) (w 0x21f4172822b06c2 0xec4308001001a 0x29e430b80828027 0xdfc18f8291151a)) (q (w 0x172c126858b04ae 0x1dc1628069048a 0x4009882305c6 0x34430814705ca) (w 0x7b420785790076 0x89a009c01d03be 0x3b4203856f08f6 0x40400681110f52)))) (q (q (q (w 0x14c1954021803a 0x7bc00c80cd107e 0x16c03080410006 0x8ac0a7814b002e) (w 0x77c237800d05ca 0xec3c5830f0ada 0x14c3c04003803a 0x3b4260856f107e)) (q (w 0x1964357888f0f52 0xc3c2b680210006 0x15e40fd846f0f16 0x7401d81ed081e) (w 0x6bc13181808007 0xe741d1835519a2 0x5e25c86b10cce 0x97c1c487db035d))) (q (q (w 0x1c944af86070b1a 0x67437f80170de6 0x45424a87a905de 0x14bc083810b0222) (w 0x21f4172822b0c0a 0x15e40fd81df08de 0x341cb81ed081e 0xec00184b902f6)) (q (w 0x22b200bc01d0002 0x1f9c112402198b6 0x1304546849500ae 0x18140fe80210f52) (w 0x77c237800d05ca 0x7b4207857903f6 0x40bd83970076 0xb1c00c4021803a))))) (q (q (q (q (w 0x6600e805b0082 0x8400c8017029d 0x5e006803b0006 0x257c1ab835d076d) (w 0x1abc3798607073a 0x196432d82650e42 0xc25c80170ca6 0x18aa001c0010a5e)) (q (w 0x208c17182c50132 0x4c44581fb0006 0xb94207857903be 0x7401d886103da) (w 0xe01d8853092e 0xc009c1471b3d 0x7402c4017801a 0x93469082448033))) (q (q (w 0x6420782c50b96 0x8600e81ed05c6 0xd7c445842f0f51 0xa020c35506c2) (w 0x15e4020800d117a 0xec00b840f03da 0x844114003803a 0x542001c03b0006)) (q (w 0x15ac57888a5007a 0x1cc172822b0406 0x6200bc01d06c2 0x319c6ae883f0a6e) (w 0x2e0c12e85b11a26 0xaf407785cb02e2 0x14ac2b282ed0aea 0x404297801710ee)))) (q (q (q (w 0xb941cb82470076 0x7400681470006 0x1b1c64e8494802f 0x2c944748a4f020e) (w 0x2843a6845b054e 0x15ac4c387a90a22 0x11bc00180730406 0x222c006849710c2)) (q (w 0x8600e803b002e 0x16b414785fd02d9 0x21dc01ec2bd195a 0xb9400b888b0042) (w 0x208a00bc03b0006 0xec3c5801700ee 0x19441778c46802f 0x42c172822b0d4e))) (q (q (w 0xc6c1e7883b022a 0x2d7a010c56b020e 0x1bcc068860712be 0x194c32d82650e42) (w 0x1ea4010814f114a 0x21f45a189871116 0x8610184b900e6 0x1bbc4af8b1f1655)) (w 0x29041f68a470d02 0x1cc172822b02a2 0x10600e856b0406 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1876092),(1,15368380456),(3,16979533911),(4,14631420108),(5,4503234731298638596564564281770119),(6,15368380440),(7,17114521721),(8,9798992004),(9,15033098265),(10,8080642265625775988788),(11,125908510236700),(12,12349374611),(13,84634842762101855451463685),(14,53),(15,8412152194057900466201),(16,292663607173585416202033975067181037363225),(17,1148505326691229841),(18,62871669684264296399380622),(19,31133418915275906302156817),(21,9335079406134445023319),(22,125909182554232),(24,313097831262434854584714388794809993330729),(25,470465577827969298343074799633),(29,1876089),(30,77077544427637188082991145),(31,968374535534575763),(32,3122277212008020701157612360853042854285746199),(34,1040457423105286303),(35,7674638256168252833927),(38,2072769),(39,17614096554156082120506435504072441862),(40,12953264180),(42,896320791733747847),(47,3800452665380647936007),(49,26421509936893234938999317472871899177),(50,446468079780833630004434696546447553740816),(51,945875655210623438293335089160),(53,127558718603397),(54,2398355975300804952081),(55,5699671567436432561671311387336733),(60,84121834545192),(63,84121834528808),(64,140204712583288),(66,1148541612319826077),(67,684622468900487209),(68,4612154446120116338696),(70,62871706577759590912499848),(73,292756517445337105),(77,69218936097135368879636625),(78,423386195674996755),(83,71938096854073946101915783),(88,968374534258720808),(89,123708011118693),(90,113260906021007),(91,631417430340685599752828690440),(92,292756517445353489),(94,119860794867857),(96,14429388896),(97,1148557009174061108),(99,100615582834820),(106,2109625644654222033535010468995089),(107,140202162356383),(112,38052863439155072080224644855769866281),(113,463918592455548936),(114,7674764375100700631092),(115,563003285842878534),(116,828752501658509364),(119,14832746653),(120,10000425012),(121,138546787024920),(123,711634717661208631),(124,436900845263855633),(125,119996218070701036592578564),(126,10268876852),(128,10537312308),(129,10000310324),(130,1031445275376517253),(141,139103321989240),(144,212945636025492529259076435972),(145,87421443301508),(146,824242853374230568),(147,14362001472),(148,574473698252265853157117050920),(149,9408879935014976536617),(152,125354527105048),(153,9371914363979919687732),(154,4219253766396932070222623862227076),(157,8523251546600273862791),(161,963857191877664901),(170,15302066200),(171,3579091739244912386068),(172,1062190941012775663368541511700),(176,1008875593884500054),(179,4503165401215313196312055503683704),(181,8620613410834464250672930269503496),(190,7010591510958326538280),(193,1148548761964257439),(194,12618536782715201241110),(196,12013690932),(198,8449437548705657290792),(199,3837215535394978054161),(204,1720444882952609847),(205,71334556403085101264928918),(206,15436669071),(207,42374213540039901893415912928154124428),(209,140202430939295),(213,140202430881951),(224,9335079445721494503544),(226,15101280465),(227,1139536065151549495),(228,1008874494372872279),(229,963875881696043072),(230,15033172055),(232,122416726315824528765763613),(235,2695441),(238,89464348029149190027550728),(242,95118829191208),(243,1564849),(244,8338928241394971197627),(245,90718635196456),(246,125905154768936),(248,95118829854772),(249,125905692565556),(250,125905155432500),(251,1148555359570870449),(252,1026915284114505769),(256,1071982619355644077),(258,16980353230),(260,1026889992394014806),(262,100617059360808),(263,96218475716648),(264,127005338427432),(265,100616522227752),(266,127005875298344),(267,7932924208294994952351),(268,7932924208295196221575),(271,127008962437172),(272,819750800901324841),(273,1035923583015108649),(276,472945991415212087347591782481),(277,1491011),(279,292768062317428744),(283,1026906485068472348),(284,716152614832693380),(285,91820295004200),(286,71939646596776408280121521),(287,97317853143080),(289,123315045764145496264917058),(290,8560118009300832780328),(291,864792845495762985),(292,8560118003803140194344),(293,1040432680737505320),(301,12483698833),(302,12483674284),(306,1265580220942393389),(308,175930383802423),(310,2072733),(311,14362550368),(312,572010485164728342),(317,11611119668),(318,828760198978109492),(322,9961593115210722435078),(323,123709890871416),(325,8781695141208057888974),(326,15302574166),(327,9408879935012694573097),(331,1148544913942167745),(332,1148538315932352583),(333,963870386418819095),(350,1040457422635458680),(351,9408879932813805600950),(353,16912424984),(357,12282388532),(359,12953428020),(365,140204712845432),(368,8486502191234995634310),(371,14161658060),(374,127008962355252),(377,57732997112666570104045608),(383,106115288719412),(384,101717106917416),(385,101717107744820),(389,101715093651496),(391,12550643764),(394,4685909894469454848025),(395,1585335794821455903),(397,1148536115768320150),(407,77078282130749906077515828),(410,16979959860),(412,11678228532),(413,12953296948),(414,1148524020133707828),(415,1148555359033942175),(418,828760199582089268),(419,16979968052),(420,1148557005549920308),(437,193520556695583),(440,767594764003532546839159431193),(443,140200686117036),(450,105015642783903),(451,140200551833772),(452,140200551743647),(456,7139717697535322519705594347487263),(458,7084378487251285475380),(466,9408857406568660320428),(472,548888),(476,1071980420131061933),(477,32946918338680239438708780),(481,1031425481684066356),(482,572013784035090494),(486,125358017388676),(491,51682885181447),(500,117661570228358),(501,126457663250566),(503,10201260056),(504,980554901272097694701622673437),(512,15053020595190753755202),(514,9335097457920578281524),(518,12101532530699741241369),(519,15638241320),(523,69825901371471),(535,1148541613729366175),(539,1612345848116158543),(546,1843224),(550,1026875694917255192),(558,262472305868950137102397882384),(560,15638257704),(572,31133566534276586880155679),(579,589329584920166268654061821960),(584,5829743150421431033881),(592,15301812311),(624,855785096552194183),(636,1148548761762881695),(654,1148539963723669556),(662,15436906723),(679,1031445275040849972),(680,1013416031379775540),(681,8449626711987856973876),(695,140202430685341),(699,1139536064412590180),(709,55011954666224288915193953),(715,9408965495159814340742),(735,1144045712428351662),(736,1860056472474886199),(769,9408974512256620175567),(772,3837215526049129201672),(787,3481897),(788,7674561691126296838279),(790,3449113),(791,84672462872628),(792,1823994134176776196),(793,1842008532686258180),(796,38386604798997516188327944),(797,8301967182756440096913),(800,1261038134314082312),(801,3318031),(803,3481873),(812,3514649),(813,3547417),(820,470472832268456805746699124823),(821,3547423),(835,109411407282228),(836,1783483730447679532),(845,3837283093786361233416),(856,3547457),(865,3481929),(866,3514697),(882,175926222856209),(887,3514721),(890,3383655),(901,463918592052871176),(904,69823350890518),(912,3416445),(913,3837283093786361249800),(915,3137889),(924,824254949345116212),(929,572023680109387831),(951,100616321048628),(957,12101528030948404568089),(960,119860593524856),(963,140203236565127),(968,126457864577158),(970,4095636594410358423596),(977,10920936392636995239961),(979,31434469571377318393446417),(985,140203236532443),(987,1148557008099860532),(992,680100174420451336),(993,138003474841748),(999,824242854582845560),(1003,77077470433461223243579444),(1011,138551351435420),(1013,7674683292164526555269),(1016,140204712583220),(1018,227056064118871),(1024,63475837256996001871011892),(1027,1148524020133584948),(1033,9408663734191356371094),(1045,69824827285535),(1055,80273342496888),(1071,14905541226988472623148),(1101,3468379737509561810952),(1103,3383639),(1105,3383607),(1114,9408807852129016660127),(1116,4685864846374794895368),(1117,3383679),(1131,4685968444013859700798),(1133,1148555358362935455),(1139,3579091732649453535280),(1141,1720444882952658999),(1145,84122639728692),(1158,463918594066292761),(1159,53198639728297634123858056),(1163,125354527137816),(1168,2629929),(1172,3837359667078345834504),(1185,572010484359241759),(1188,1148545463832068262),(1193,436900847075991614),(1195,17114833101),(1196,140204578291884),(1198,8781695131860396802182),(1203,1787965337157812228),(1211,7637672709877039988872),(1220,56829324605287432133439569433671221335),(1221,1148548761561579679),(1225,436899745752227857),(1226,125908712800453),(1230,153934379556886),(1233,292760366809817110),(1241,69825498456095),(1245,137454121574547),(1249,17613609744133712665672854680073576454),(1254,7674633752569565028488),(1257,968374535333118072),(1259,1135030266232430748),(1261,4685909891719199383577),(1268,8523251547150365376687),(1280,1130533264211607716),(1292,140203706032305),(1296,140202632208556),(1301,170437120548886),(1306,16913301625),(1312,1261030437598470149),(1317,62871669679760696973426833),(1320,175926222889001),(1325,1396149973036507155),(1331,139653278580857),(1332,125356540370998),(1334,1148541614802854033),(1337,128108541542441),(1341,14942159953224739758086),(1344,436900847075991600),(1348,15301845112),(1349,16913301624),(1350,968361341193584760),(1374,120960709066900),(1395,855784546460033047),(1402,14905446628855839596585),(1406,1148548762098712766),(1407,16912416869),(1410,1261055727171264537),(1411,122060220711062),(1412,67962582286406772106685809587392741382),(1416,1139538264174731440),(1426,31433842382079911780335624),(1439,8523224525002509770911),(1450,7674638256168252850309),(1456,193520556818449),(1469,140201625657503),(1473,120960977502356),(1482,33249297426092078395867158),(1491,38387195238940657437827097),(1501,2576128491667288936085707345477676),(1502,68009715161149554038136982),(1503,140204511650014),(1508,140202833731774),(1515,1031445275040972933),(1522,8523395679382683246727),(1524,153933305790481),(1529,126459139006569),(1531,47833118335007),(1537,140201625485471),(1539,1720444884026400823),(1543,1148544913673478303),(1557,15302656096),(1560,124809335308436),(1561,1261055726500126728),(1566,274853518764904977228000968708),(1570,14362542177),(1571,14906410421716555063337),(1587,1071984270166999175),(1606,154487222747158),(1607,292760366809817108),(1615,1540300898462031959),(1616,12987985065750416695304),(1620,7121271975400583823510),(1622,140203236565190),(1627,140204511649982),(1630,3800466180030907883537),(1663,125354929758238),(1664,193520556679197),(1667,824246153117728888),(1672,716156463525953656),(1675,1013432525396369528),(1681,1148541615004549240),(1725,154485075001366),(1743,15033630807),(1755,25233924137)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2733475 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x98422d86910555 0x1e8c119852503a2 0x22ec31386f300ce 0x8ac32886570cb6) (w 0x15ac101807305ca 0x14c020814e80a7 0x154a020c4b900e6 0x68c00489950bb2)) (q (w 0xe0c5bd88db01ae 0x35ec3204053803a 0x222c02987a90222 0x14bc01088230082) (w 0x5c039887d0002 0xc01d8203001a 0x1a1c00a80108043 0x14245468be5092a))) (q (q (w 0x11bc2ba82bd00d6 0xb942c5801d0a56 0x21dc00b800102f6 0x5601d88530042) (w 0x21dc00a803d1115 0x214c00182e50042 0xec42980c10076 0x12c1f1855a802b)) (q (w 0x51c6224017810e 0x3400a80218902 0x19442d185c0807b 0xd8408c814f090e) (w 0x155c4e682208083 0x5e1458c67002e 0x11ac00b85b10671 0x1ea403681b50e9a)))) (q (q (q (w 0x51c172863906c2 0x15d4035811900e6 0x1204095888b0a56 0x243443b803d10c2) (w 0xec001800d002a 0xcec4114017803a 0x5e00e803b002e 0x1e0201ec4b90629)) (q (w 0x97414382e703d2 0x228c1b885b10b5e 0x114176852b0ca2 0xf4430882b0f52) (w 0x21dc00b878b0aea 0x3400a8003121a 0x11600e803b0002 0x2fa43a6846b01c9))) (q (q (w 0xf44308119008a 0x104411882b0f52 0x21dc00b878b0aea 0xc0398015121a) (w 0x7401d8001001a 0x1e2c01e8861005a 0x40068015002e 0xcbc2cb403d8076)) (q (w 0x32b414782470d0e 0xf444582970f0e 0x21dc240814705ca 0xc0068015121a) (w 0xe00e80170076 0x4ca006c8a31455 0x138200ac01d01fa 0xc04122824903ce))))) (q (q (q (q (w 0x63200bc01d0426 0x214c445830301c2 0x208c07e87d7002a 0xec001880d00a2) (w 0x1f5c00a826f003a 0x1dc4001880d01fa 0x5a01ec01d0076 0x641e1883f081e)) (q (w 0x203416581ed0602 0x5e00e803b0006 0x8643a688011325 0x26cc3d4809b0062) (w 0x5c0a3830f04ba 0x21841cb803d08de 0x9ec10f8001092e 0xc01d880d0596))) (q (q (w 0xec3c5801d0202 0x8040cd85be8083 0x88c10b85930582 0x1f9c00e82cb043e) (w 0xe41ec892908a6 0x1d3406d8121020e 0x544520899d0f52 0x12e403789b31326)) (q (w 0x1814307804102f6 0x15ac039883d10fa 0x11bc10f8877002e 0x125c4308397007a) (w 0xec001880d10a6 0x18ca020c01d0002 0x65431686470036 0x13bc12180cf021e)))) (q (q (q (w 0x2e404986ab0d5a 0x116c37280f91326 0x118c05787ea8037 0x40408280ef0316) (w 0x61c4874045803a 0x21c17e803f0522 0x29c02289d3107e 0x16d400d874d04b6)) (q (w 0x21f4000830f04ba 0x218400b8147107a 0x9ec1c3803d092e 0xec40681010596) (w 0x24a200dc01d0006 0xf3c02a880108b6 0x26c18d80310e9a 0xe1c00d87a9027e))) (q (q (w 0x51c165810104f6 0x21dc00b856b00e6 0xe5c01e846f043e 0xc406849710c2) (w 0x6e00e80010076 0x137c0ab89c31501 0xd4402a831d160e 0xe41cb82cb070e)) (q (w 0x1e0201cc01d0282 0x118c23489290532 0xb04139804708a6 0x20f443e81410072) (w 0x264c3a6878b00e6 0xfe37983908073 0x268c32d8265053e 0xbf418e8107133a)))))) (q (q (q (q (q (w 0xb2c302838706a2 0x92022c01d072e 0xb840ce87910806 0xd544a984df092a) (w 0x11e00e82cb05fa 0xf2c2478a010c3d 0xb0402389d305e2 0xe411180450b26)) (q (w 0x20f443e86050fce 0x11bc10f88770ad6 0x1e2c25c89930e9a 0x74c43080170002) (w 0x203424b801b0326 0xf40a380030076 0xfa01cc01d072e 0x196c132836306b2))) (q (q (w 0xfe25c8151045e 0x328418b836b0775 0x1c8436286ef0c0e 0x7f4118867b0d02) (w 0x18241c389d305fa 0xe40ed81f303ea 0x1cc165883d0a5e 0x87c43b80170ad6)) (q (w 0x6c3c584b9007a 0x203424b88610002 0xe600e803b0006 0x275c12880311579) (w 0x1541f586870446 0x4fc1c788b50636 0xb2c10f80010c0a 0x203424b803d028e)))) (q (q (q (w 0xc600e80030076 0x3641e189d30729 0xc43d4803f0072 0x104445801b0f16) (w 0xb2c41e887d0002 0x125c430801700e6 0x20341cb803d10a6 0x6e00e80030076)) (q (w 0xb3c65483c313a5 0x214c00d882305fe 0xc01d880d0596 0x8401e401b803a) (w 0xb9c2a740218036 0x6d42668bbd02ce 0xce43e0801d005a 0x9ec01683851a2e))) (q (q (w 0x5c039821f10ee 0xc406803d0036 0x7401d802110c2 0xe60b987808063) (w 0xe201fc56b01a9 0x345c0de81a90c76 0x12ec20c86068073 0x13d4279845d0e42)) (q (w 0x53c44d87230ca6 0xe1401c825c8083 0xb9c5eb80868073 0x29405680cb050e) (w 0xe4160802504e6 0xec406802d1496 0x11ac01e81470006 0xf043bd4025837a))))) (q (q (q (q (w 0x18c464f843700ca 0x2bd444f86f50d86 0x1a6c328865706b6 0x3640a8822f191e) (w 0x41c0868117004a 0x1e2c01f874d0082 0x14bc45c87a90062 0x1cc41e887d0002)) (q (w 0xf5401e80170ad6 0x203410f88770036 0xec01088610006 0x7413d4025803a) (w 0x44c6468b04805b 0xf1c217403187aa 0x1ea419f838f1402 0x28840f985930062))) (q (q (w 0x1cc012888b016e 0x6c1ea803d002e 0xc406821f10ee 0x7401d802110c2) (w 0x27402781568043 0x105c073808900be 0x15ac03984b909d2 0x22e43d4402587aa)) (q (w 0x218400e82ff0aa2 0x20f443e8001004a 0xf5401e801700e6 0x1e2c10f88770036) (w 0x203401088230676 0x600e80030076 0xcf468380e30f51 0xbfc1e180011116)))) (q (q (q (w 0x1cc00d80211046 0x87c43b82cb002e 0xf401d8003101a 0x1fc0944001803a) (w 0x83c1a340038022 0x5e00e80790492 0x1fc1248211068d 0x3a400b80110006)) (q (w 0x7446234003803a 0x7c200bc6b10dde 0x7413e401b803a 0x9600e82fe8043) (w 0x3c2018c01d0201 0x740814039803a 0xf600e81888077 0x23ca01fc01d0595))) (q (q (w 0x7419c4041803a 0x11e00e833c808b 0xd1a025c01d0689 0x741a4404f803a) (w 0x15600e832e80a7 0x147202bc01d0669 0x7400f4059803a 0x16e00e862e803f)) (q (w 0x1ce202fc01d0f6d 0x743f84061803a 0x19e00e880680cb 0x1dba034c01d0729) (w 0x74079406b803a 0x1de00e80fc80df 0x154203ec01d0605 0x742024083803a))))))) (q (q (q (q (q (q (w 0x14600e80508113 0x7aa048c01d0615 0x741804093803a 0x26600e81e4812b) (w 0x49204dc01d0161 0x74226409f803a 0x7600e80c28143 0x42051c90d10a5)) (q (w 0x584430403d807a 0x118c05e40a7839a 0x118c04440a9818a 0x206c2f488228113) (w 0x424c8154815f 0x2a22058c001051a 0x28d205cc0010bce 0x10c61e40bd8002))) (q (q (w 0xba41758c0701be 0x228c45d815914b6 0x21a413486a70d5e 0x2fcc11b85430bd2) (w 0xd8405e826d0e86 0x8ac5348001003e 0x454440438002 0x37c07d83f08183)) (q (w 0x30e37781591a02 0x296c061826d0f15 0x1aac35788a30c5a 0x30444482690d4e) (w 0x10c406887d06c2 0x405780b10456 0x4c2021c0011856 0x2be000860f002a)))) (q (q (q (w 0x2c600089b319fd 0x30601c803b0021 0x7c04a809b00d2 0x2c4000813f015e) (w 0xec0498020815f 0x4401c80688077 0x25404d803b13a6 0x2bc00a8771003e)) (q (w 0x43078043007e 0xbec106804e8127 0x2be04a8057070a 0x24e00080930519) (w 0x4401c813900d1 0xfc04a809b0076 0x40498c2a8073 0xe400f875e80d3))) (q (q (w 0x1a440c8817002a 0x56000860f0086 0x2fc05d805d0509 0x148c39381988087) (w 0x1a62f480a080bb 0x24e00a804d0179 0x24c04dc0011515 0x1ba00ac015009a)) (q (w 0x1c16140938bda 0xfba050c00110da 0x19ac58440b18122 0x2e5414182070802) (w 0x11e41e2845b0dbe 0x250c0c283d50ac6 0x13a424084b1096e 0x1e2c43e82e50456))))) (q (q (q (q (w 0x1ea408e882306c2 0x1ea408e8271002a 0x54003826d0142 0x6dc4e6804e8177) (w 0x2d84229874d0056 0x2ec3fa86e90a46 0x400a84e9000e 0x5403780070ee2)) (q (w 0x2ee00a80a10bda 0x206c41185ed0395 0x5424080bb174e 0x92c02740bb8002) (w 0x1e5421883e8817f 0x8442d882a50ab6 0x17446b88e704f2 0x1e43a6845b009e))) (q (q (w 0xd8423080bf0056 0x1204003882310ee 0x5405880bb09d2 0x1bc00387710002) (w 0x5405085ed002a 0x12044ed81ca8057 0x464388882280bb 0x2842f3805c8143)) (q (w 0x1ba015c0150056 0x184027405d800e 0x1dc4406809f0f9e 0xac00a806f00ba) (w 0x4250402b8172 0x54009802a80bb 0x1cbc00b872c8057 0x13a4136878b11d6)))) (q (q (q (w 0x5e00a800710fa 0x2e0c05482950cd1 0x27e15b807d007e 0x1d3404f80890409) (w 0x21b42a18cbd14e6 0x2260008007009e 0x1ea40a982291285 0x21dc59f806113d2)) (q (w 0xd401780290112 0x1ac025804f03f2 0x5c406803f00fa 0x1c41187710082) (w 0xac27483b100de 0x52003c001002a 0x1e05c80070026 0x367a00bc04b03f1))) (q (q (w 0x1e00a800700a2 0x4436857710dd 0x540e488608057 0x1c42c85ed000e) (w 0x5624b80078002 0xaa01ac0011096 0x21b42f380350902 0x1062f480358002)) (q (w 0x214a025c5ed0069 0x1a00ac041002a 0x18602087710936 0x1ae00080950381) (w 0x1ac044c04b1111 0x10400380150902 0x124468380ae80d7 0x71c406803f0076)))))) (q (q (q (q (q (w 0x1c444811b1046 0x1ac02580010902 0x12e00a80610082 0x71a035c0250105) (w 0x120400380890002 0x20e00a8041101a 0x82044c4911045 0x22200bc001002e)) (q (w 0x5401a80070166 0x1b2010c0610082 0xe2c01f818f15ce 0x21c09d8a7280db) (w 0x292c4e68b551622 0x11ac0de82b70156 0x41c5826d007e 0x29ec0f087a6810f))) (q (q (w 0xd6c344885f12ce 0x7744908a508113 0x2741eb8088813f 0x22601a8571002a) (w 0x22c20681d70085 0x13d45dd8459077e 0x27c42f86430112 0x1d34153806d06b6)) (q (w 0x9b413c878b010e 0x20f443e8015009e 0x1ac4118193028e 0x15c404180070042) (w 0x1840208073006a 0x10401a8aff0096 0x208c0288770800f 0x862f4802a802b)))) (q (q (q (w 0x822015c0910ee1 0x1c000886d0942 0x214c16d888a806b 0x17a401a4041800e) (w 0x24285805e8087 0x12e4ab80571806 0x222c42982db1111 0x1ea2027c0070086)) (q (w 0x22240278bf70096 0x1c021888b101a 0x26ea01ac0350bda 0x82027c01100aa) (w 0x8601a83970072 0x25401f838d02f9 0x13e060804e80a3 0xbca010c5e70041))) (q (q (w 0xbd402483870132 0x114027821305f2 0x14404a803f0076 0x14b401a80211116) (w 0x400383970a86 0x16b400e8a8a8077 0x10c43b888b10a6 0x7600080070076)) (q (w 0x8ec11f895d1291 0x118405f800300f2 0x222c4368aff0b5a 0x74240803b10ee) (w 0x1c02187710056 0x367c00e40038002 0xe00181470a32 0x7424081c715fd))))) (q (q (q (q (w 0x21b4406800310c2 0xbca001c0010086 0x7604a80c700fe 0x64008804905e5) (w 0x7401c8143012a 0xbd41c3838f0132 0x222c43b821505f2 0xc01f80950042)) (q (w 0xe00383970076 0x40038a671115 0x3c2508126803b 0x860008003003a) (w 0x84411804d0135 0x128400f40038006 0xc000801e8043 0xe60328a348057))) (q (q (w 0x1ec03a80190021 0xf400b401982ba 0xc0ae807b00ea 0x30c40fb823c8077) (w 0x29421480c90f86 0x11a42d680770c52 0x96c21480ca807b 0x11cc02d816f08fe)) (q (w 0x48c0af803d0022 0x16a01ec46900ee 0x32c008825b02de 0x11a401e842b0c52) (w 0x48c2d6898b0012 0xb04234808c8023 0x16c11c81a6807b 0x242858b83094a)))) (q (q (q (w 0x441c4803d079a 0x46000812300ee 0x4420184630269 0xda00cc0190023) (w 0x2efa01bc3c9011e 0xf6004850b0bfa 0x144c05684f90fd5 0x1ec01b803d08c6)) (q (w 0x662d680770032 0x4603b803b0021 0x8844ac81f70ab5 0xf423489cd0196) (w 0xe2400285ad07d2 0xbc00d89770006 0x1600c80110052 0x1ea45fb80410125))) (q (q (w 0x46000886d101a 0xc01683890065 0x6e0d88d110033 0x11400c87c3033d) (w 0x3bc00483c9012e 0x5aa00cc56f0062 0x1b941c486ad15fa 0x6c00c8513005a)) (q (w 0x15c401388770b5a 0x214c038845b054e 0x1d34053886d101a 0xc01181b10932) (w 0x663b880070002 0x21dc3a681b70009 0x214c25c80631326 0x1264053880d0f16)))))))) (q (q (q (q (w 0x1c001804b00de 0x12c0378019122e 0x400e80430022 0x1f40298a34800b) (w 0x4600081310002 0x1f4029809310d9 0x1400887710002 0xa6c4ce4005803a)) (q (w 0xc6db87190cb6 0x4402580bc8023 0x3dc4064011801e 0x21840008003003e) (w 0x66002801d0022 0x4400c804b0135 0x1e82008c005003a 0x1c6432d8161160a))) (q (q (w 0x8400380031b6e 0x160018001000a 0x74002804b1469 0x20454540058002) (w 0x7400880050002 0x540008068800b 0x3c24e4005800a 0x4c0154007828e)) (q (w 0x74002800710c2 0x1882003c445000b 0xee2006c5ad001a 0xe400e400f853a) (w 0x88a008c001006a 0x6ac40980b50016 0x9441298085071e 0xa1c51087a914da)))) (q (q (q (w 0x180c05b81070226 0x21dc53983d50e16 0xc032803f00e6 0x3c1d2400b8002) (w 0x26240fe821b164a 0x2426f85d90bb6 0xfc5e48621196e 0x2600187b30b5a)) (q (w 0xe6414e82750ba5 0xe1c3d981c50b5a 0x227c357800906aa 0x44c61986510cb2) (w 0x214c0058c0f0f52 0x444368571092e 0x1400e800700e6 0x260008003006a))) (q (q (w 0xc40680a310ed 0x348c00686508017 0x174c1bb85991866 0x71408c82bf0f52) (w 0x203441181831432 0x17400585ad0f66 0xc0398497024e 0x240038005003a)) (q (w 0x600080388017 0x30427f8143002d 0x11c033805900d6 0x51c0008823004a) (w 0x2c00e8003007e 0x280070012 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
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
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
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
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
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
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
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
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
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
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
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
  have u30 := (R u94 Z1500 94)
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
  have good : Claims4 f s2733475 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4052,(R u1 Z3 1),(R u1 Z3 1)⟩,Z944,(R u37 (R Z1888 u5 5) 37),(R u121 Z3150 121)⟩,⟨⟨Z184,Z4158,Z184,Z184⟩,(R u21 Z1133 21),Z2170,Z3514⟩,⟨(R u106 Z504 106),Z1422,Z2416,Z3820⟩,⟨(R (R Z695 u16 16) u30 30),Z1588,(R u37 (R u21 Z2716 21) 37),Z3948⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4074,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z983 u81 81),(R u101 Z1933 101),(R (R Z3262 u123 123) u128 128)⟩,⟨(R Z323 u5 5),Z1190,(R u37 Z2278 37),Z3578⟩,⟨Z538,(R u94 (R u85 Z1478 85) 94),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3874⟩,⟨Z763,(R (R (R Z1631 u16 16) u28 28) u64 64),Z2804,Z3972⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4099,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1035,(R u101 Z1986 101),Z3384⟩,⟨Z400,(R u120 Z1224 120),Z2358,Z3654⟩,⟨Z558,(R u94 Z1541 94),(R Z2593 u122 122),Z3904⟩,⟨Z814,(R u36 Z1725 36),(R u120 Z2886 120),(R Z4011 u124 124)⟩⟩,⟨⟨⟨(R u36 Z150 36),(R Z4138 u124 124),(R u36 Z150 36),(R u36 Z150 36)⟩,(R u21 Z1077 21),Z2046,Z3451⟩,⟨Z471,(R u94 Z1331 94),Z2383,Z3746⟩,⟨Z618,Z1560,Z2649,Z3926⟩,⟨Z899,Z1809,(R u121 Z2943 121),Z4033⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4058,(R u65 Z23 65),(R u65 Z23 65)⟩,Z957,(R u101 Z1894 101),(R u94 Z3193 94)⟩,⟨⟨Z247,(R Z4165 u124 124),Z247,Z247⟩,(R u85 Z1156 85),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3521⟩,⟨Z513,Z1428,Z2421,Z3830⟩,⟨(R u94 Z705 94),Z1595,(R u101 (R u85 Z2746 85) 101),Z3954⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4083,(R u65 Z64 65),(R u65 Z64 65)⟩,Z995,(R u101 Z1938 101),Z3319⟩,⟨Z333,(R Z1205 u56 56),(R u101 Z2322 101),Z3615⟩,⟨Z543,(R u85 Z1490 85),(R Z2485 u128 128),Z3881⟩,⟨Z773,(R u94 Z1643 94),(R Z2829 u56 56),(R Z3978 u124 124)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4124,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1039,(R u101 Z1996 101),Z3399⟩,⟨Z404,(R u120 Z1228 120),(R u106 Z2366 106),Z3661⟩,⟨Z567,(R u94 Z1545 94),Z2613,Z3910⟩,⟨Z820,(R u106 Z1756 106),(R u120 Z2898 120),Z4018⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4142,(R u36 Z156 36),(R u36 Z156 36)⟩,(R u94 (R u85 Z1104 85) 94),(R u120 Z2053 120),Z3465⟩,⟨Z488,(R (R (R Z1363 u25 25) u28 28) u59 59),Z2388,Z3758⟩,⟨Z647,Z1566,Z2656,Z3932⟩,⟨Z922,(R Z1813 u100 100),(R u58 (R u57 Z2948 57) 58),Z4037⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4064,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z969,(R u101 (R Z1904 u69 69) 101),Z3231⟩,⟨Z287,(R u85 Z1167 85),(R u108 Z2205 108),Z3550⟩,⟨Z518,Z1437,Z2427,Z3860⟩,⟨Z719,Z1599,(R u120 Z2791 120),Z3961⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4087,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1013 u28 28),Z1958,Z3325⟩,⟨Z343,(R u120 Z1215 120),Z2333,Z3619⟩,⟨Z547,(R u94 Z1530 94),Z2577,Z3895⟩,⟨Z804,(R u37 (R u1 Z1666 1) 37),(R u120 Z2839 120),Z3983⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4128,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1060 85),Z2009,Z3432⟩,⟨(R u1 Z411 1),(R u121 Z1274 121),Z2370,Z3668⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R u94 Z1550 94),(R Z2619 u59 59),Z3917⟩,⟨Z825,(R u36 Z1770 36),(R u120 Z2908 120),Z4024⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4147,(R u36 Z160 36),(R u36 Z160 36)⟩,(R u85 Z1109 85),(R u121 (R u106 Z2096 106) 121),Z3496⟩,⟨(R u106 Z495 106),Z1373,Z2392,Z3763⟩,⟨Z657,Z1573,(R u36 Z2663 36),(R Z3937 u124 124)⟩,⟨Z926,(R u36 Z1824 36),(R u58 (R u57 Z2955 57) 58),Z4043⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4070,(R u1 Z39 1),(R u1 Z39 1)⟩,Z979,(R u37 Z1908 37),(R (R Z3236 u59 59) u64 64)⟩,⟨(R Z294 u69 69),(R u85 Z1171 85),(R u108 (R u106 Z2253 106) 108),Z3570⟩,⟨Z522,(R Z1445 u124 124),Z2435,Z3864⟩,⟨(R Z747 u16 16),(R (R (R Z1627 u16 16) u28 28) u30 30),(R u120 Z2795 120),Z3966⟩⟩,⟨⟨⟨Z88,Z4092,Z88,Z88⟩,Z1017,(R u37 Z1969 37),Z3335⟩,⟨(R Z375 u16 16),Z1219,Z2345,Z3639⟩,⟨Z554,(R u94 Z1537 94),(R Z2588 u122 122),Z3900⟩,⟨Z809,(R u101 (R u65 Z1703 65) 101),Z2849,Z3997⟩⟩,⟨⟨⟨Z139,Z4133,Z139,Z139⟩,(R u85 Z1068 85),(R u36 Z2024 36),Z3437⟩,⟨Z459,(R (R (R Z1309 u25 25) u28 28) u30 30),(R u106 Z2374 106),Z3719⟩,⟨(R u108 Z609 108),Z1556,(R Z2644 u123 123),Z3922⟩,⟨(R u21 (R u1 Z842 1) 21),(R u36 Z1775 36),(R u121 Z2939 121),Z4028⟩⟩,⟨⟨⟨Z175,Z4152,Z175,Z175⟩,Z1129,(R u108 (R u106 Z2145 106) 108),Z3508⟩,⟨Z499,(R Z1391 u123 123),Z2408,Z3789⟩,⟨(R Z669 u69 69),Z1584,(R u120 Z2680 120),Z3943⟩,⟨(R Z932 u81 81),(R (R u36 Z1840 36) u44 44),(R u121 Z3137 121),Z4048⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4055,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z945,(R u101 Z1889 101),Z3155⟩,⟨⟨(R Z189 u100 100),Z4159,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u21 Z1142 21),Z2188,Z3515⟩,⟨(R u106 Z505 106),Z1423,Z2417,Z3821⟩,⟨(R (R Z697 u16 16) u30 30),Z1589,(R u101 (R u85 Z2736 85) 101),Z3951⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4076 u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z985 u81 81),(R u101 Z1934 101),(R Z3263 u123 123)⟩,⟨(R Z326 u5 5),Z1193,(R u101 Z2310 101),Z3579⟩,⟨Z539,(R u94 (R u85 Z1481 85) 94),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3875⟩,⟨Z768,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z2806,Z3973⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4100,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1036,(R u101 Z1987 101),Z3388⟩,⟨Z401,Z1225,(R u106 Z2361 106),Z3656⟩,⟨Z560,(R u94 Z1542 94),Z2594,Z3905⟩,⟨Z817,(R u36 Z1728 36),(R u120 Z2888 120),Z4013⟩⟩,⟨⟨⟨(R u36 Z151 36),Z4139,(R u36 Z151 36),(R u36 Z151 36)⟩,(R u21 Z1079 21),(R u120 Z2047 120),Z3452⟩,⟨Z473,(R Z1338 u122 122),Z2385,Z3747⟩,⟨Z621,Z1561,(R u36 Z2650 36),Z3927⟩,⟨Z908,Z1810,(R u121 Z2944 121),Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4059,(R u65 Z25 65),(R u65 Z25 65)⟩,Z959,(R u101 Z1895 101),(R u94 Z3204 94)⟩,⟨⟨Z262,(R Z4166 u124 124),Z262,Z262⟩,(R u85 Z1157 85),(R (R Z2195 u44 44) u59 59),Z3524⟩,⟨Z515,Z1431,Z2424,Z3848⟩,⟨(R u94 Z713 94),Z1596,Z2753,(R Z3958 u124 124)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4084,(R u65 Z65 65),(R u65 Z65 65)⟩,Z999,(R u101 Z1940 101),Z3321⟩,⟨Z334,(R Z1206 u56 56),Z2325,Z3616⟩,⟨Z544,(R u85 Z1493 85),(R u121 Z2516 121),Z3883⟩,⟨Z774,(R u94 Z1646 94),(R Z2830 u56 56),Z3979⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4125,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1040,(R u101 Z1997 101),Z3415⟩,⟨Z405,(R u121 Z1265 121),(R u106 Z2367 106),Z3663⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),(R u94 Z1546 94),(R (R Z2615 u49 49) u59 59),Z3913⟩,⟨Z822,(R u106 Z1758 106),(R u120 Z2901 120),Z4019⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4143,(R u36 Z157 36),(R u36 Z157 36)⟩,(R u85 Z1105 85),(R u120 Z2057 120),Z3467⟩,⟨(R u106 Z489 106),(R (R (R Z1364 u25 25) u28 28) u59 59),Z2389,Z3759⟩,⟨Z648,Z1569,(R u36 Z2657 36),Z3933⟩,⟨Z923,(R Z1814 u100 100),(R u58 (R u57 Z2950 57) 58),Z4040⟩⟩⟩,⟨⟨⟨⟨Z35,Z4065,Z35,Z35⟩,Z970,Z1905,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨Z288,(R u85 Z1168 85),Z2214,Z3564⟩,⟨Z519,(R Z1442 u124 124),Z2428,Z3861⟩,⟨Z724,Z1600,(R u120 Z2792 120),Z3963⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4088,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1014 u28 28),(R u37 Z1959 37),Z3327⟩,⟨Z346,Z1216,Z2339,Z3620⟩,⟨Z548,(R u94 Z1532 94),Z2580,Z3896⟩,⟨Z805,(R u37 (R u1 Z1672 1) 37),(R u120 Z2840 120),Z3985⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4130 u124 124),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1062 85),Z2011,Z3433⟩,⟨(R u1 Z417 1),(R u121 Z1277 121),Z2371,Z3670⟩,⟨(R u108 Z598 108),(R u94 Z1551 94),Z2639,Z3918⟩,⟨Z826,(R u36 Z1771 36),(R (R u120 Z2909 120) u128 128),Z4025⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4148,(R u36 Z161 36),(R u36 Z161 36)⟩,(R u94 (R u85 Z1110 85) 94),(R u121 (R u106 Z2100 106) 121),Z3500⟩,⟨Z496,Z1384,Z2394,Z3764⟩,⟨Z660,Z1580,(R u36 Z2667 36),Z3938⟩,⟨Z927,(R u36 Z1825 36),(R u58 (R Z2972 u42 42) 58),Z4044⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4071,(R u1 Z40 1),(R u1 Z40 1)⟩,Z980,(R u37 Z1910 37),(R (R Z3258 u123 123) u128 128)⟩,⟨(R Z297 u69 69),Z1180,(R u108 (R u106 Z2262 106) 108),Z3572⟩,⟨Z528,(R Z1446 u124 124),Z2437,Z3866⟩,⟨(R Z749 u16 16),(R (R (R Z1628 u28 28) u30 30) u64 64),Z2796,Z3967⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4093,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1018,(R u37 Z1971 37),Z3337⟩,⟨(R Z377 u16 16),Z1220,Z2349,Z3641⟩,⟨Z555,(R u94 Z1538 94),(R Z2589 u122 122),Z3901⟩,⟨Z811,(R u101 (R u65 Z1704 65) 101),Z2850,Z4001⟩⟩,⟨⟨⟨Z141,Z4134,Z141,Z141⟩,(R u85 Z1073 85),(R u36 Z2029 36),Z3439⟩,⟨Z460,(R u94 Z1319 94),Z2375,Z3721⟩,⟨(R u108 Z610 108),Z1557,(R Z2645 u123 123),Z3923⟩,⟨Z883,Z1785,(R u121 Z2940 121),Z4029⟩⟩,⟨⟨⟨Z178,Z4153,Z178,Z178⟩,(R u21 Z1130 21),(R u108 (R u106 Z2154 106) 108),Z3509⟩,⟨(R u106 Z500 106),(R Z1392 u123 123),Z2411,Z3792⟩,⟨Z671,Z1585,(R u120 Z2686 120),Z3944⟩,⟨(R Z934 u81 81),(R (R u36 Z1842 36) u44 44),(R u121 Z3138 121),Z4049⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4056,(R u65 Z19 65),(R u65 Z19 65)⟩,Z946,(R u101 Z1890 101),Z3158⟩,⟨⟨(R Z190 u100 100),Z4160,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u21 Z1143 21),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3517⟩,⟨Z506,Z1425,Z2418,Z3823⟩,⟨Z698,Z1591,(R u101 (R u85 Z2742 85) 101),Z3952⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4077,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z988 u81 81),(R u101 Z1935 101),Z3317⟩,⟨Z331,Z1196,(R u101 Z2311 101),Z3613⟩,⟨Z541,(R u94 (R u85 Z1482 85) 94),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3879⟩,⟨Z771,(R u94 Z1635 94),Z2823,Z3974⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4101,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1037,(R u101 Z1988 101),Z3390⟩,⟨Z402,(R u120 Z1226 120),(R u106 Z2362 106),Z3658⟩,⟨Z564,(R u94 Z1543 94),Z2600,Z3908⟩,⟨Z818,(R Z1737 u42 42),(R u120 Z2892 120),Z4015⟩⟩,⟨⟨⟨Z152,Z4140,Z152,Z152⟩,(R u21 Z1080 21),(R u120 Z2051 120),Z3454⟩,⟨Z476,Z1341,Z2386,Z3752⟩,⟨(R Z644 u5 5),Z1562,Z2651,Z3930⟩,⟨Z920,Z1811,(R (R (R u121 Z2945 121) u122 122) u123 123),Z4035⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4062 u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,Z967,(R u101 Z1896 101),(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z284,Z4167,Z284,Z284⟩,(R u85 Z1159 85),(R u108 Z2201 108),Z3525⟩,⟨Z516,Z1432,Z2425,Z3854⟩,⟨(R u94 Z714 94),Z1597,(R Z2776 u56 56),Z3959⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4085,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1008,(R u101 Z1941 101),Z3322⟩,⟨Z335,Z1213,Z2329,Z3617⟩,⟨Z545,(R u94 Z1527 94),(R Z2537 u81 81),Z3885⟩,⟨Z775,(R Z1657 u128 128),(R u120 Z2837 120),Z3980⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4126,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1041,(R u101 Z1998 101),Z3417⟩,⟨Z406,(R u121 Z1268 121),(R u106 Z2368 106),Z3665⟩,⟨(R (R Z589 u28 28) u44 44),(R u94 Z1547 94),(R (R Z2616 u49 49) u59 59),(R Z3915 u124 124)⟩,⟨Z823,(R Z1761 u100 100),(R (R u120 Z2906 120) u128 128),Z4020⟩⟩,⟨⟨⟨Z158,(R Z4145 u124 124),Z158,Z158⟩,(R u85 Z1106 85),(R Z2059 u100 100),Z3488⟩,⟨Z491,(R (R (R Z1365 u25 25) u28 28) u59 59),Z2390,Z3760⟩,⟨Z654,Z1571,(R u36 Z2661 36),Z3934⟩,⟨Z924,(R Z1815 u100 100),(R u58 (R u57 Z2951 57) 58),Z4041⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4066,(R u1 Z36 1),(R u1 Z36 1)⟩,Z971,(R u37 Z1906 37),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨Z289,(R u85 Z1169 85),(R Z2222 u123 123),Z3566⟩,⟨Z520,(R Z1443 u124 124),Z2429,Z3862⟩,⟨Z742,Z1603,(R u120 Z2793 120),Z3964⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4089,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1015 u28 28),(R u37 Z1960 37),Z3328⟩,⟨(R Z349 u69 69),(R u120 Z1217 120),Z2343,Z3632⟩,⟨Z550,(R u94 Z1533 94),Z2583,Z3897⟩,⟨Z807,(R u101 (R u65 Z1692 65) 101),(R u120 Z2841 120),Z3987⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4131,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1064 85),(R u36 Z2016 36),Z3434⟩,⟨(R u65 Z434 65),(R u121 Z1280 121),(R u106 Z2372 106),Z3689⟩,⟨(R u108 Z600 108),Z1553,(R Z2641 u123 123),Z3919⟩,⟨Z829,(R u36 Z1773 36),(R (R u120 Z2910 120) u128 128),Z4026⟩⟩,⟨⟨⟨Z172,Z4149,Z172,Z172⟩,(R u94 (R u85 Z1111 85) 94),(R u121 Z2102 121),Z3501⟩,⟨Z497,(R Z1389 u123 123),Z2399,Z3784⟩,⟨(R Z665 u69 69),Z1582,(R u120 Z2674 120),Z3939⟩,⟨Z929,(R u36 Z1837 36),(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64),Z4045⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4072,(R u1 Z41 1),(R u1 Z41 1)⟩,Z981,(R u37 Z1911 37),(R (R Z3259 u123 123) u128 128)⟩,⟨(R Z298 u69 69),Z1182,(R (R u108 (R Z2274 u100 100) 108) u124 124),Z3575⟩,⟨Z531,Z1447,(R (R Z2456 u44 44) u64 64),Z3868⟩,⟨Z755,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z2797,Z3968⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4097 u124 124),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1020,(R u37 Z1972 37),Z3339⟩,⟨(R Z378 u16 16),(R u120 Z1221 120),(R Z2354 u42 42),Z3645⟩,⟨Z556,(R u94 Z1539 94),(R Z2591 u122 122),Z3902⟩,⟨Z812,Z1712,Z2852,Z4003⟩⟩,⟨⟨⟨Z146,Z4135,Z146,Z146⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R Z2035 u56 56),Z3447⟩,⟨Z462,(R u94 Z1325 94),Z2379,Z3722⟩,⟨(R u108 Z611 108),Z1558,(R Z2646 u123 123),Z3924⟩,⟨Z896,Z1791,(R u121 Z2941 121),(R Z4031 u124 124)⟩⟩,⟨⟨⟨Z179,(R Z4156 u124 124),Z179,Z179⟩,(R u21 Z1131 21),(R u108 (R u106 Z2158 106) 108),Z3510⟩,⟨(R u106 Z501 106),(R Z1393 u123 123),Z2412,Z3810⟩,⟨(R (R Z692 u16 16) u30 30),Z1586,(R (R Z2697 u100 100) u124 124),Z3945⟩,⟨Z936,(R (R u36 Z1843 36) u44 44),(R u121 Z3143 121),Z4050⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4057,(R u65 Z21 65),(R u65 Z21 65)⟩,Z956,(R u101 Z1891 101),(R (R (R Z3182 u30 30) u61 61) u64 64)⟩,⟨⟨(R Z191 u100 100),Z4161,(R Z191 u100 100),(R Z191 u100 100)⟩,(R u21 Z1144 21),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3519⟩,⟨Z512,Z1426,Z2420,Z3825⟩,⟨(R u94 Z700 94),Z1592,(R u101 (R u85 Z2745 85) 101),Z3953⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4078,(R u65 Z63 65),(R u65 Z63 65)⟩,Z989,(R u101 Z1937 101),Z3318⟩,⟨Z332,Z1199,(R u101 Z2317 101),Z3614⟩,⟨Z542,(R u85 Z1488 85),(R u108 Z2468 108),Z3880⟩,⟨Z772,Z1638,Z2824,Z3975⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4102,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1038,(R u101 Z1995 101),Z3395⟩,⟨Z403,(R u120 Z1227 120),Z2365,Z3660⟩,⟨Z565,(R u94 Z1544 94),Z2604,Z3909⟩,⟨Z819,(R u106 Z1755 106),(R u120 Z2897 120),Z4017⟩⟩,⟨⟨⟨Z155,Z4141,Z155,Z155⟩,(R u85 Z1103 85),Z2052,Z3458⟩,⟨(R Z484 u42 42),Z1358,Z2387,Z3756⟩,⟨Z645,Z1563,(R u36 Z2655 36),Z3931⟩,⟨Z921,(R Z1812 u100 100),(R u58 (R u57 Z2947 57) 58),Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4063,(R u65 Z32 65),(R u65 Z32 65)⟩,Z968,(R u101 Z1898 101),Z3211⟩,⟨Z286,(R u85 Z1166 85),(R u108 Z2203 108),Z3545⟩,⟨Z517,Z1434,Z2426,Z3858⟩,⟨(R u94 Z717 94),Z1598,(R u120 Z2790 120),Z3960⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4086,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1011 u28 28),Z1957,Z3323⟩,⟨Z336,Z1214,Z2332,Z3618⟩,⟨Z546,(R u94 Z1529 94),Z2541,Z3886⟩,⟨Z776,Z1659,(R u120 Z2838 120),Z3981⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4127,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z2000 101),Z3427⟩,⟨(R u1 Z408 1),(R u121 Z1271 121),Z2369,Z3666⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R u94 Z1548 94),(R (R Z2618 u49 49) u59 59),Z3916⟩,⟨Z824,Z1765,(R (R u120 Z2907 120) u128 128),Z4021⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4146,(R u36 Z159 36),(R u36 Z159 36)⟩,(R u94 (R u85 Z1107 85) 94),(R u121 (R u106 Z2093 106) 121),Z3495⟩,⟨(R u106 Z492 106),(R (R Z1366 u28 28) u59 59),Z2391,Z3762⟩,⟨Z656,Z1572,Z2662,Z3935⟩,⟨Z925,(R u36 Z1822 36),(R u58 (R u57 Z2953 57) 58),Z4042⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4069,(R u1 Z37 1),(R u1 Z37 1)⟩,Z972,(R u37 Z1907 37),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨Z291,(R u85 Z1170 85),(R u108 (R u106 Z2250 106) 108),Z3569⟩,⟨Z521,(R Z1444 u124 124),Z2430,Z3863⟩,⟨(R Z746 u16 16),Z1606,(R u120 Z2794 120),Z3965⟩⟩,⟨⟨⟨Z87,Z4090,Z87,Z87⟩,Z1016,(R u37 Z1961 37),Z3333⟩,⟨Z353,(R u120 Z1218 120),Z2344,Z3635⟩,⟨Z551,(R u94 Z1536 94),Z2586,Z3898⟩,⟨Z808,(R u101 (R u65 Z1698 65) 101),(R u120 Z2842 120),Z3990⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4132,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1066 85),(R u36 Z2022 36),Z3436⟩,⟨Z455,Z1288,(R u106 Z2373 106),Z3716⟩,⟨(R u108 Z601 108),Z1554,(R Z2642 u123 123),Z3920⟩,⟨(R u21 (R u1 Z836 1) 21),(R u36 Z1774 36),(R (R u120 Z2911 120) u128 128),Z4027⟩⟩,⟨⟨⟨Z173,(R Z4151 u124 124),Z173,Z173⟩,(R u85 Z1112 85),(R u121 Z2106 121),Z3505⟩,⟨(R u106 Z498 106),(R Z1390 u123 123),Z2401,Z3787⟩,⟨(R Z668 u69 69),Z1583,Z2677,Z3940⟩,⟨(R Z930 u81 81),(R (R u36 Z1839 36) u44 44),(R u121 Z3132 121),(R Z4047 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4073,(R u1 Z43 1),(R u1 Z43 1)⟩,Z982,(R u101 Z1932 101),(R (R Z3260 u123 123) u128 128)⟩,⟨Z300,Z1187,Z2276,Z3577⟩,⟨Z532,(R u94 (R u85 Z1475 85) 94),(R (R Z2457 u16 16) u44 44),Z3873⟩,⟨Z757,(R (R (R Z1630 u16 16) u30 30) u64 64),Z2798,Z3971⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4098 u124 124),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1027,(R u101 Z1985 101),Z3341⟩,⟨(R Z379 u16 16),(R u120 Z1223 120),(R u106 Z2356 106),Z3652⟩,⟨Z557,(R u94 Z1540 94),(R Z2592 u122 122),Z3903⟩,⟨Z813,(R u36 Z1724 36),Z2858,Z4006⟩⟩,⟨⟨⟨Z149,Z4136,Z149,Z149⟩,Z1076,(R u120 Z2045 120),Z3449⟩,⟨Z470,(R u94 Z1326 94),Z2382,Z3724⟩,⟨Z612,Z1559,Z2647,Z3925⟩,⟨Z898,Z1808,(R u121 Z2942 121),Z4032⟩⟩,⟨⟨⟨Z181,(R Z4157 u124 124),Z181,Z181⟩,(R u21 Z1132 21),(R (R u106 Z2168 106) u122 122),Z3512⟩,⟨(R u106 Z503 106),Z1421,Z2414,Z3816⟩,⟨(R (R Z694 u16 16) u30 30),Z1587,(R u37 (R u21 Z2710 21) 37),Z3946⟩,⟨Z943,(R (R u36 Z1844 36) u44 44),(R u121 Z3144 121),Z4051⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
