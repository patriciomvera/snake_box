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
private def s2731390 : Store4 := (node (node (node (node (node (lf 57349) (lf 170428463505446) (lf 1925347) (lf 11275075624)) (node (lf 14161207443) (lf 106115691372719) (lf 3162371) (lf 1925216)) (node (lf 303139) (lf 1695939) (lf 3342661) (lf 303139)) (node (lf 128655344124076) (lf 14832853149) (lf 139647641436176) (lf 128655344124076))) (node (node (lf 11074183301) (lf 12416639145) (lf 16040911023) (lf 15772057652)) (node (lf 30238247673875) (lf 175926223028272) (lf 3326223) (lf 30238247673875)) (node (lf 125905424130181) (lf 1695823) (lf 3490135) (lf 125905424130181)) (node (lf 4228243495) (lf 140202699612319) (lf 16912449560) (lf 4228243495))) (node (node (lf 1677795335) (lf 16980123835) (lf 2056403) (lf 12885606464)) (node (lf 1261021641035644936) (lf 1630403) (lf 3309863) (lf 1261021641035644936)) (node (lf 100617059377319) (lf 8781650092566125265038) (lf 3539303) (lf 100617059377319)) (node (lf 11215841098488869093392) (lf 1062977070777794724) (lf 10603487262) (lf 11215841098488869093392))) (node (node (lf 96216999387271) (lf 1135009372759752860) (lf 16846119099) (lf 876611)) (node (lf 10551960982613777399830) (lf 98531217821735768159698950) (lf 3506485) (lf 10551960982613777399830)) (node (lf 10920940892388331929608) (lf 188022797295686) (lf 3506559) (lf 10920940892388331929608)) (node (lf 12282405043) (lf 57731273498665) (lf 12885426211) (lf 12282405043)))) (node (node (node (lf 1597573) (lf 101717107957927) (lf 15906676909) (lf 15771959336)) (node (lf 29138736029715) (lf 140200686117039) (lf 3252619) (lf 15772450916)) (node (lf 24741763391493) (lf 1925339) (lf 3424585) (lf 24741763391493)) (node (lf 11879686309) (lf 1135028616763637916) (lf 11274616856) (lf 11879686309))) (node (node (lf 2617368583) (lf 864792845495992488) (lf 140203773452495) (lf 12214362166)) (node (lf 47830836387863) (lf 175926223028272) (lf 3424537) (lf 47830836387863)) (node (lf 1026919682631073957) (lf 7449731143) (lf 3375457) (lf 1026919682631073957)) (node (lf 12819243183) (lf 53332690051153) (lf 92369446043676) (lf 12819243183))) (node (node (lf 1677860873) (lf 12953493677) (lf 1728691) (lf 12885778496)) (node (lf 87421711769747) (lf 6778626117) (lf 3457321) (lf 87421711769747)) (node (lf 100617059360903) (lf 6510223377) (lf 3309935) (lf 100617059360903)) (node (lf 106114751783057) (lf 1612349146718330918) (lf 105563719991326) (lf 106114751783057))) (node (node (lf 113810124955783) (lf 35738356211759) (lf 139105000063196) (lf 17046683715)) (node (lf 122606218076311) (lf 5436399625) (lf 3473719) (lf 122606218076311)) (node (lf 128104984289447) (lf 1540282755446259734) (lf 98965710602256) (lf 128104984289447)) (node (lf 12282388627) (lf 15638257893) (lf 786467) (lf 12282388627)))) (node (node (node (lf 1409359877) (lf 855785096552530070) (lf 139104127590573) (lf 105565196386356)) (node (lf 10182836931262867980292) (lf 140200551866527) (lf 3350935) (lf 15772467302)) (node (lf 55528088969221) (lf 6241787981) (lf 3195211) (lf 55528088969221)) (node (lf 15906218149) (lf 53332690001999) (lf 548888) (lf 15906218149))) (node (node (lf 13355786375) (lf 1532059) (lf 16040927409) (lf 125356540198966)) (node (lf 47832446984211) (lf 106115691389105) (lf 3375389) (lf 47832446984211)) (node (lf 30239724216359) (lf 14966989007) (lf 3490145) (lf 30239724216359)) (node (lf 12819226767) (lf 193520556802128) (lf 10469531676) (lf 12819226767))) (node (node (lf 92918464454789) (lf 16980123821) (lf 827445) (lf 704579)) (node (lf 1286173) (lf 15369543813) (lf 3244331) (lf 1286173)) (node (lf 1035927981531660455) (lf 1794259) (lf 3449251) (lf 1035927981531660455)) (node (lf 11879686313) (lf 127008828350631) (lf 10603986974) (lf 11879686313))) (node (node (lf 7674638247921714299016) (lf 69823350956063) (lf 210015244632126) (lf 15435874390)) (node (lf 8191210140627843072142) (lf 1477237857080344584) (lf 3375425) (lf 8191210140627843072142)) (node (lf 8560118005452542083208) (lf 1810525) (lf 13087408144) (lf 8560118005452542083208)) (node (lf 101716973740181) (lf 15638257833) (lf 16912449571) (lf 101716973740181)))) (node (node (node (lf 9463472261) (lf 106115288719541) (lf 13503516619794991923246) (lf 12080382004)) (node (lf 12147990677) (lf 140200551768223) (lf 3547567) (lf 16913358972)) (node (lf 99517413531813) (lf 14027432133) (lf 3342667) (lf 99517413531813)) (node (lf 3288719399) (lf 69825498701855) (lf 15301640216) (lf 3288719399))) (node (node (lf 13355901063) (lf 16845889723) (lf 130857723101360) (lf 138550679928886)) (node (lf 86871553228934) (lf 1597507) (lf 3522847) (lf 86871553228934)) (node (lf 56628540137479) (lf 16040714439) (lf 3359079) (lf 56628540137479)) (node (lf 35737416622121) (lf 13134568226422339960868) (lf 125354795368476) (lf 35737416622121))) (node (node (lf 112710479126669) (lf 16980025501) (lf 16980599003) (lf 15301640259)) (node (lf 10805813397) (lf 6912925767) (lf 3244337) (lf 10805813397)) (node (lf 26940786663461) (lf 1810629) (lf 3416479) (lf 26940786663461)) (node (lf 12953460905) (lf 1044962122311188646) (lf 139648580960286) (lf 12953460905))) (node (node (lf 1543675923) (lf 69823216672799) (lf 140204511707326) (lf 17046683734)) (node (lf 106113677910161) (lf 1695949) (lf 3506497) (lf 106113677910161)) (node (lf 1433773) (lf 53332555702301) (lf 126453501706256) (lf 1433773)) (node (lf 12148056213) (lf 1908905) (lf 105564391079976) (lf 12148056213))))) (node (node (node (node (lf 9518817198302440767492) (lf 170428463505430) (lf 2056427) (lf 125355600674856)) (node (lf 7748434236364146507923) (lf 106115691372703) (lf 3187075) (lf 16912449632)) (node (lf 319523) (lf 1794255) (lf 3227975) (lf 319523)) (node (lf 1417261) (lf 16980353229) (lf 10469212184) (lf 1417261))) (node (node (lf 13221798021) (lf 12953526453) (lf 17114718415) (lf 138550545711156)) (node (lf 47830433718291) (lf 175926223028272) (lf 3277077) (lf 47830433718291)) (node (lf 125906229502117) (lf 5436465223) (lf 3539287) (lf 125906229502117)) (node (lf 7449468967) (lf 140202699514015) (lf 17046683672) (lf 7449468967))) (node (node (lf 22541666164741) (lf 12550840477) (lf 2056371) (lf 12885688384)) (node (lf 153933305790472) (lf 1728707) (lf 3326247) (lf 153933305790472)) (node (lf 127005338443943) (lf 1712209) (lf 3211631) (lf 127005338443943)) (node (lf 11215908654132681342992) (lf 1892455) (lf 92369580261406) (lf 11215908654132681342992))) (node (node (lf 96217938927759) (lf 1564735) (lf 2072701) (lf 1925187)) (node (lf 10551960982613777367054) (lf 113263053914246) (lf 3359031) (lf 10551960982613777367054)) (node (lf 10920940892388331913224) (lf 188022797295638) (lf 3539327) (lf 10920940892388331913224)) (node (lf 12550840499) (lf 7047274537) (lf 548899) (lf 12550840499)))) (node (node (node (lf 1597575) (lf 105015777091751) (lf 16980484301) (lf 138549740404776)) (node (lf 15944596496389) (lf 140200686117023) (lf 3260675) (lf 138553766936676)) (node (lf 55528357437477) (lf 1053962173398220994) (lf 3457353) (lf 55528357437477)) (node (lf 1450157) (lf 1826911) (lf 12080021528) (lf 1450157))) (node (node (lf 2617434119) (lf 4228341787) (lf 140203773452463) (lf 13087719478)) (node (lf 30238247673863) (lf 21475369008) (lf 3473689) (lf 30238247673863)) (node (lf 1026915284316102788) (lf 7449862223) (lf 3408225) (lf 1026915284316102788)) (node (lf 12819226791) (lf 1585320401457348688) (lf 98966515908636) (lf 12819226791))) (node (node (lf 2751602697) (lf 12953493661) (lf 137454121795762) (lf 15772155968)) (node (lf 102815008792731) (lf 6778560517) (lf 3506473) (lf 102815008792731)) (node (lf 127005875364007) (lf 14027448465) (lf 3342703) (lf 127005875364007)) (node (lf 12953460911) (lf 1612345848116068390) (lf 10603749406) (lf 12953460911))) (node (node (lf 927837191354310790) (lf 35738356211743) (lf 2089087) (lf 17047249022)) (node (lf 7010483411371519295630) (lf 7047012361) (lf 3506487) (lf 7010483411371519295630)) (node (lf 101716168335497) (lf 1794139) (lf 100065222246416) (lf 101716168335497)) (node (lf 837769598330101906) (lf 128108608659625) (lf 15301640227) (lf 837769598330101906)))) (node (node (node (lf 2483200005) (lf 828762948696850582) (lf 9298226494919463764140) (lf 12080144436)) (node (lf 10537312403) (lf 105015642808479) (lf 3449251) (lf 138553901154406)) (node (lf 55528894275589) (lf 5436448781) (lf 3244363) (lf 55528894275589)) (node (lf 1417357) (lf 69825498701911) (lf 1597464) (lf 1417357))) (node (node (lf 10134610055) (lf 2056379) (lf 130857723298000) (lf 126456051843126)) (node (lf 47832447049751) (lf 12953526449) (lf 3391773) (lf 47832447049751)) (node (lf 30239321546759) (lf 16040730831) (lf 3514795) (lf 30239321546759)) (node (lf 16040583343) (lf 15504023779) (lf 13087506460) (lf 16040583343))) (node (node (lf 92368171745412) (lf 16980123805) (lf 1908921) (lf 1597526)) (node (lf 1279072873654468628) (lf 1026932878448541828) (lf 3309867) (lf 1279072873654468628)) (node (lf 1035923583082487942) (lf 1728659) (lf 3187075) (lf 1035923583082487942)) (node (lf 106114751766673) (lf 131407143297191) (lf 125354929586206) (lf 106114751766673))) (node (node (lf 7674638256168252850316) (lf 69823216705591) (lf 210015244501054) (lf 876630)) (node (lf 8191210140077751713934) (lf 1477237857751449608) (lf 3408193) (lf 8191210140077751713934)) (node (lf 8560118009301034123400) (lf 68725987057755) (lf 9664380944) (lf 8560118009301034123400)) (node (lf 12148170917) (lf 1908965) (lf 17046683683) (lf 12148170917)))) (node (node (node (lf 11074084997) (lf 101717107974313) (lf 13503584176538449985582) (lf 125356405981236)) (node (lf 12147925125) (lf 7084410014100092207262) (lf 3383707) (lf 17046683755)) (node (lf 125905692598437) (lf 15906513101) (lf 3359063) (lf 125905692598437)) (node (lf 4228259887) (lf 69825364451415) (lf 15435874328) (lf 4228259887))) (node (node (lf 13356032135) (lf 16845856923) (lf 130857454665904) (lf 139650191573046)) (node (lf 13745439023113) (lf 565315) (lf 3178789) (lf 13745439023113)) (node (lf 88858040197222780681601030) (lf 13893165199) (lf 3424615) (lf 88858040197222780681601030)) (node (lf 35737416605737) (lf 1062977070778040516) (lf 126454307012636) (lf 35737416605737))) (node (node (lf 112711552966797) (lf 16979959965) (lf 16980598971) (lf 15302418532)) (node (lf 10537312397) (lf 5839052807) (lf 3375413) (lf 10537312397)) (node (lf 10920688686960707141640) (lf 1613973) (lf 3359103) (lf 10920688686960707141640)) (node (lf 11879653521) (lf 1071984270166769830) (lf 11274616867) (lf 11879653521))) (node (node (lf 1812111379) (lf 106115691405495) (lf 140204511576254) (lf 15301640288)) (node (lf 106113677893777) (lf 1679555) (lf 3522881) (lf 106113677893777)) (node (lf 1925293) (lf 68725987057693) (lf 9664552976) (lf 1925293)) (node (lf 828761849185206420) (lf 909419) (lf 11274838056) (lf 828761849185206420))))) (node (node (node (node (lf 1106053) (lf 170427993604118) (lf 16980484325) (lf 126455112319016)) (node (lf 1220629) (lf 140200686117047) (lf 3195139) (lf 17046683744)) (node (lf 1351717) (lf 1925327) (lf 3375433) (lf 1351717)) (node (lf 3288703013) (lf 14832738461) (lf 10603446296) (lf 3288703013))) (node (node (lf 1006706695) (lf 12416622761) (lf 17114718383) (lf 139650057355316)) (node (lf 17044108140551) (lf 21475369022) (lf 3375385) (lf 17044108140551)) (node (lf 125906229436549) (lf 7449747535) (lf 3277149) (lf 125906229436549)) (node (lf 7449600047) (lf 139652943790286) (lf 86871887822876) (lf 7449600047))) (node (node (lf 1677795333) (lf 16980074677) (lf 1859795) (lf 125357211287616)) (node (lf 153933305774088) (lf 1859779) (lf 3375401) (lf 153933305774088)) (node (lf 100616656707719) (lf 6510223439) (lf 3244399) (lf 100616656707719)) (node (lf 106114751783081) (lf 61029808136231) (lf 98966650126366) (lf 106114751783081))) (node (node (lf 113810124972175) (lf 35738356244535) (lf 208915598770268) (lf 16912449603)) (node (lf 122606352326807) (lf 126457193447558) (lf 3408183) (lf 122606352326807)) (node (lf 97318121824421) (lf 188022327394326) (lf 9663873040) (lf 97318121824421)) (node (lf 12148170899) (lf 7047258153) (lf 1597475) (lf 12148170899)))) (node (node (node (lf 1597587) (lf 101717107859607) (lf 16980484269) (lf 139649252048936)) (node (lf 29139004497941) (lf 105015911309471) (lf 3293443) (lf 139653278580836)) (node (lf 29139809902597) (lf 1679437) (lf 3490121) (lf 29139809902597)) (node (lf 15906250925) (lf 53332690034775) (lf 12214255640) (lf 15906250925))) (node (node (lf 10134560903) (lf 1564859) (lf 9372022478413690945710) (lf 12214517814)) (node (lf 47830433718279) (lf 12953575601) (lf 3490073) (lf 47830433718279)) (node (lf 1026919682631049348) (lf 7449731087) (lf 3440993) (lf 1026919682631049348)) (node (lf 11745419407) (lf 193520556818524) (lf 100066027552796) (lf 11745419407))) (node (node (lf 2751668233) (lf 16980123829) (lf 1024101) (lf 138551351017536)) (node (lf 120407194837147) (lf 11953940561512599404548) (lf 3522857) (lf 120407194837147)) (node (lf 127005875298439) (lf 14027432081) (lf 3482023) (lf 127005875298439)) (node (lf 11879702673) (lf 13208364209916567142438) (lf 13087522846) (lf 11879702673))) (node (node (lf 6493974569610265067656) (lf 69823350956087) (lf 69826438225983) (lf 786518)) (node (lf 8191210140627843104918) (lf 7047094281) (lf 3522871) (lf 8191210140627843104918)) (node (lf 101716705222821) (lf 14967070875) (lf 105562780467216) (lf 101716705222821)) (node (lf 1482805) (lf 1908967) (lf 15435874339) (lf 1482805)))) (node (node (node (lf 4630683653) (lf 855785096552431766) (lf 1957999) (lf 13087703092)) (node (lf 12147925139) (lf 140200551833775) (lf 3482023) (lf 139653412798566)) (node (lf 88255274378863047984037892) (lf 6241755205) (lf 3260747) (lf 88255274378863047984037892)) (node (lf 1941677) (lf 53332690001951) (lf 704536) (lf 1941677))) (node (node (lf 11208351879) (lf 12819325107) (lf 130857723297968) (lf 12214689846)) (node (lf 100615985488019) (lf 12953460897) (lf 3359007) (lf 100615985488019)) (node (lf 56628540153895) (lf 14027448463) (lf 3539297) (lf 56628540153895)) (node (lf 8781505959783715618958) (lf 1053968771944571074) (lf 10469687324) (lf 8781505959783715618958))) (node (node (lf 86321394720901) (lf 12148121757) (lf 1900728) (lf 786499)) (node (lf 1279072873654419468) (lf 1630279) (lf 3326251) (lf 1279072873654419468)) (node (lf 1035927981128999046) (lf 1810643) (lf 3219847) (lf 1035927981128999046)) (node (lf 12953460909) (lf 1071984270166999238) (lf 126454441230366) (lf 12953460909))) (node (node (lf 7674638256168252850312) (lf 34638307647519) (lf 1720444884026638398) (lf 1925206)) (node (lf 88521357631633) (lf 1477237857751433224) (lf 3440961) (lf 88521357631633)) (node (lf 8560118009301034107016) (lf 53332555816989) (lf 9664462864) (lf 8560118009301034107016)) (node (lf 12416622757) (lf 15638241449) (lf 98967321215016) (lf 12416622757)))) (node (node (node (lf 13221568645) (lf 12416639157) (lf 17114718439) (lf 126455917625396)) (node (lf 1237015) (lf 9371810785588751483038) (lf 3211535) (lf 17047576702)) (node (lf 99517145063557) (lf 15906480325) (lf 3424599) (lf 99517145063557)) (node (lf 3288719375) (lf 69825364418639) (lf 876568) (lf 3288719375))) (node (node (lf 1122313) (lf 12953542837) (lf 129757943038128) (lf 12885450816)) (node (lf 1261021641035644936) (lf 581699) (lf 3211559) (lf 1261021641035644936)) (node (lf 88859811084653856798556166) (lf 16040845519) (lf 3457383) (lf 88859811084653856798556166)) (node (lf 35737416605713) (lf 1062977070778040484) (lf 138548935098396) (lf 35737416605713))) (node (node (lf 918828892453707908) (lf 864793395117523100) (lf 17114816731) (lf 15435874371)) (node (lf 8117288054694580748428) (lf 56630687948871) (lf 3391797) (lf 8117288054694580748428)) (node (lf 10920940892388331929636) (lf 120960373522580) (lf 3383707) (lf 10920940892388331929636)) (node (lf 12953460881) (lf 1908841) (lf 12080021539) (lf 12953460881))) (node (node (lf 10134659219) (lf 106115691405471) (lf 140203706269886) (lf 15435874400)) (node (lf 88521290514576) (lf 1794253) (lf 3547567) (lf 88521290514576)) (node (lf 1532079) (lf 12839492372788972978204) (lf 15771762704) (lf 1532079)) (node (lf 1499191) (lf 1941739) (lf 13087604776) (lf 1499191))))) (node (node (node (node (lf 1204357) (lf 1396149973036613654) (lf 15906676941) (lf 11275165736)) (node (lf 15944596496403) (lf 106115691307167) (lf 3227907) (lf 126459138850916)) (node (lf 29140078370853) (lf 1794243) (lf 3408201) (lf 29140078370853)) (node (lf 7315267629) (lf 16980353181) (lf 286744) (lf 7315267629))) (node (node (lf 2617319431) (lf 12953526441) (lf 16040714415) (lf 105565330604086)) (node (lf 30238650343447) (lf 175926223028272) (lf 3408153) (lf 30238650343447)) (node (lf 810742502202318980) (lf 6375989319) (lf 3318163) (lf 810742502202318980)) (node (lf 11879702695) (lf 122610177917086) (lf 10469269532) (lf 11879702695))) (node (node (lf 22541666230281) (lf 16980074653) (lf 1859763) (lf 126456722931776)) (node (lf 1269787) (lf 1613893) (lf 3424553) (lf 1269787)) (node (lf 127005875314855) (lf 6510223437) (lf 3285391) (lf 127005875314855)) (node (lf 11879702697) (lf 1612349146718330950) (lf 100066161770526) (lf 11879702697))) (node (node (lf 113811198713999) (lf 69823350956091) (lf 16980484317) (lf 16913031292)) (node (lf 122606352326799) (lf 7047094343) (lf 3424567) (lf 122606352326799)) (node (lf 101716705222823) (lf 1540282755446259734) (lf 92368640737296) (lf 101716705222823)) (node (lf 12550856883) (lf 15638257893) (lf 704547) (lf 12550856883)))) (node (node (node (lf 106662426886276) (lf 855785096552530086) (lf 15906480301) (lf 100067638165556)) (node (lf 29138736029701) (lf 140200551866551) (lf 3326211) (lf 15435915366)) (node (lf 55528894308389) (lf 5436448837) (lf 3539273) (lf 55528894308389)) (node (lf 1417381) (lf 69825498701915) (lf 12885426200) (lf 1417381))) (node (node (lf 11208302727) (lf 1532083) (lf 16040927441) (lf 12214599734)) (node (lf 47832447000599) (lf 12953575585) (lf 3522841) (lf 47832447000599)) (node (lf 1368103) (lf 14027448519) (lf 3473761) (lf 1368103)) (node (lf 16040452263) (lf 193520556818512) (lf 105563585773596) (lf 16040452263))) (node (node (lf 92918464454791) (lf 12953428125) (lf 1024053) (lf 139650862661696)) (node (lf 981886983818403986) (lf 15369609413) (lf 3162411) (lf 981886983818403986)) (node (lf 819750800968704134) (lf 114912791199888) (lf 3252619) (lf 819750800968704134)) (node (lf 97318390276241) (lf 128108608413863) (lf 10603905054) (lf 97318390276241))) (node (node (lf 7674566190327676371080) (lf 69823350956079) (lf 210015244632158) (lf 15301640278)) (node (lf 8191210140627843104910) (lf 1477224662940811272) (lf 3350935) (lf 8191210140627843104910)) (node (lf 8560081976655523119240) (lf 9224371956933029675162) (lf 9664225296) (lf 8560081976655523119240)) (node (lf 169328347742228) (lf 15638257833) (lf 1925155) (lf 169328347742228)))) (node (node (node (lf 4630814725) (lf 855784546461073558) (lf 69826438291535) (lf 12080300084)) (node (lf 10537312389) (lf 140200551833759) (lf 3514795) (lf 16912449643)) (node (lf 88255274414894044026257412) (lf 7315628109) (lf 3293515) (lf 88255274414894044026257412)) (node (lf 1433647) (lf 69825498701903) (lf 786456) (lf 1433647))) (node (node (lf 11208417415) (lf 12819325083) (lf 1071986469257216176) (lf 15772074038)) (node (lf 100615985488007) (lf 869299194036617376) (lf 3490079) (lf 100615985488007)) (node (lf 56627600613383) (lf 14966972615) (lf 3391845) (lf 56627600613383)) (node (lf 1450033) (lf 1876069) (lf 10469769244) (lf 1450033))) (node (node (lf 95118293082253) (lf 16980025517) (lf 17114833147) (lf 1597536)) (node (lf 10537361549) (lf 5839118407) (lf 3178801) (lf 10537361549)) (node (lf 1384489) (lf 1728709) (lf 3391869) (lf 1384489)) (node (lf 11879686289) (lf 1071984270166999206) (lf 138549069316126) (lf 11879686289))) (node (node (lf 7674638256168252833928) (lf 69823216672815) (lf 140204511707358) (lf 16912449622)) (node (lf 106113677910173) (lf 12175328519692063703106) (lf 3473729) (lf 106113677910173)) (node (lf 10994736881380318609442) (lf 68725987057741) (lf 125353990062096) (lf 10994736881380318609442)) (node (lf 12416622741) (lf 15638241449) (lf 100066832859176) (lf 12416622741)))) (node (node (node (lf 11074117765) (lf 12953526455) (lf 16040911055) (lf 12080472116)) (node (lf 17044108140563) (lf 1581121) (lf 3293455) (lf 139654889193596)) (node (lf 125906229469349) (lf 8707854109071898083468) (lf 3473751) (lf 125906229469349)) (node (lf 7449485359) (lf 69825364418591) (lf 1925144) (lf 7449485359))) (node (node (lf 22541666164743) (lf 12953542813) (lf 2056419) (lf 13087801408)) (node (lf 153933305790484) (lf 1614019) (lf 3227943) (lf 153933305790484)) (node (lf 88859811120685952352403462) (lf 14966972559) (lf 3506535) (lf 88859811120685952352403462)) (node (lf 35737416572945) (lf 1044961022799544484) (lf 139648446742556) (lf 35737416572945))) (node (node (lf 9961593105863934074886) (lf 1135012671697289372) (lf 17114816699) (lf 15436636262)) (node (lf 10551960965571011592206) (lf 56630687883271) (lf 3473717) (lf 10551960965571011592206)) (node (lf 10920940888539839889416) (lf 52232641372183) (lf 3441023) (lf 10920940888539839889416)) (node (lf 7084346957107568115856) (lf 7047274597) (lf 12214255651) (lf 7084346957107568115856))) (node (node (lf 12013707411) (lf 140200686117051) (lf 1148555359906676926) (lf 876640)) (node (lf 105563922088092) (lf 1925325) (lf 3178821) (lf 105563922088092)) (node (lf 1925295) (lf 16980353243) (lf 138548129792016) (lf 1925295)) (node (lf 34638307581975) (lf 1958123) (lf 11274993704) (lf 34638307581975))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd82350c26b0549 0xd441d346a385b2 0x1a9e2a8852c8d4b 0x1aae1d686a98952) (w 0x11ca356c1e10421 0xa240c046af84f2 0x156429b427f84fe 0x126c28d83668a6f)) (q (w 0xe54358c0c3094a 0x1ad61ca83668d67 0x141435bc55d0a35 0x125429e83ca8d73) (w 0x4d41b384958a3e 0x138a35dc2d907c6 0x1afe25286bd8aba 0x155a360c0bf0406))) (q (q (w 0x10c00145578ab2 0x4c410046c3807e 0x134408a817704ee 0x121c24184890976) (w 0xf5a08ac0030902 0x1adc2524277888e 0x30c363c3630d8b 0x124c2af84728d93)) (q (w 0x2cc10144938a3a 0x1b3622b84688d97 0xd8a367c55d0ab5 0x2a435a46d18926) (w 0x9f414381808d6b 0x12ce2ac84b284fb 0x1564279452b8a56 0x1b5620286cc8da7)))) (q (q (q (w 0xbdc24e85550a21 0x1b5e2ae8528893b 0x153428f46d98ab6 0xa5c10846db8a7a) (w 0x1b7e20283ba8dbb 0xd8436bc6d70a35 0x1b8e0a383d88dc3 0x13e4298c5330a61)) (q (w 0xa9e15383af0dcb 0x7bc15086d309b9 0x193c36e86268543 0x1624113858e8da7) (w 0x1ba60f086dc8dcf 0x13c2375c26d08e5 0x1af427846ed8aba 0x1bc608c81808ddf))) (q (q (w 0xbdc26985270a2d 0x25400746f382ee 0x101421284348deb 0x5dc24884d48def) (w 0x6260c4818089ab 0x85237cc55909b9 0xa3c0c046fb8282 0x156e376855a851f)) (q (w 0x14e2376c22508a9 0x134c0bb46fd8aba 0x126c28d836289a7 0x3a380c5290dff) (w 0x1bbc15245cd8b9a 0x126c27182048e07 0x1bd604d86f48e0b 0x1632383c44d0b31))))) (q (q (q (q (w 0x1682384c58b043a 0x9b4100470b889e 0x1c3e27882a48e1b 0x9b4388c7030401) (w 0x131c2a884f48e27 0xdb61b683a48e2b 0x13b41b484990a45 0x1c66227858a8e2f)) (q (w 0xd8238dc4510b31 0x80427584970a42 0x147224bc26d0726 0x146c1b0451d8aa2) (w 0xaac278849b0e3b 0xe4c38fc43b036e 0x14262a885088e43 0x1c9617987238a5a))) (q (q (w 0x89438c4727875e 0x82c0d585a1029e 0x168c23b847d08ae 0x115c23b47198e42) (w 0x157c2a884e68e43 0x10ea273c4730402 0x87c0a78729834e 0x1c64373858f02ae)) (q (w 0x1cae02585648e33 0x60238ec3930e39 0x1544263472d84ae 0x1cb6122872c8e5f) (w 0x7ea378c6f103f5 0x1c6422a473183c2 0x1654171832f066e 0xf3c01d82d50582)))) (q (q (q (w 0xe4c1b0471987a6 0x14602881748e67 0x60239ac1e30301 0x11ca39bc24704b6) (w 0x124424747398db2 0xa340c78180891f 0x12460f086ad03f6 0x148239dc1e70895)) (q (w 0x1cf627585218a66 0xa9239fc1e70301 0xeb23a0c3ad0dca 0x63421946e18dc2) (w 0x1b5c1d6418d8876 0x1d1622786168e87 0x6ac105814f044a 0x1154171833708fa))) (q (q (w 0x81a3a3c03b0582 0x113c30780af0e06 0x1d2422786108e93 0x82c145814f044a) (w 0xcdc23e82630356 0xec09782c105c6 0x1d23a3c4550e8e 0xf4c3a3474981ea)) (q (w 0x11741d34747879e 0x11f423c83370e97 0x112c19b86a48e9b 0xa6c11c823508ee) (w 0x6ac105814f044e 0xec3a384550e9a 0x8e61e883d3079e 0x53a11ac2350895)))))) (q (q (q (q (q (w 0x1c62352c1a702ce 0x117c0c042398472 0x53c10e87448e8f 0xcbc394843b02ce) (w 0xf4c01d82c105c6 0x1cf41024729879e 0x1d1605783670e7b 0xb8c3a6c32f0875)) (q (w 0x87c0a781a70e9f 0x1d3a3a8c03b0582 0x53c0d3874f8582 0x2a435947538076) (w 0xd8435b84b08d67 0x16bc046837b01a6 0x172407980c70196 0xcdc0c681810d66))) (q (q (w 0x134171833b065e 0xb0432585f90c22 0x3d42d844b185aa 0xcbc38f47558ade) (w 0x1c7e16a82c105c6 0x17d42e2804d0d65 0x87438f84b08eaf 0x1d4c0a5820b041a)) (q (w 0x1ca43a8803b0726 0x1892258c3cf07a6 0x69c0a7821d089e 0x14cc286471f8876) (w 0xb8c197871e8a1b 0xf4c01d82c10962 0x113c30744b1879e 0x1d14313471f892e)))) (q (q (q (w 0x16fa38fc3930e3e 0x12404685810e92 0x126c25280c3017e 0xcec19784e30bb2) (w 0x1d141718205072a 0x1c7c31d8625015e 0x894113816702d6 0xb0439484b1028e)) (q (w 0x5ae01d812f05aa 0x314257c499095d 0x8e40b587188963 0xadc127827c82d7) (w 0x5ac22a40f781ee 0x121c001416b879e 0xd3c21942398912 0x1aae35580c489c7))) (q (q (w 0x10d421d831b0825 0x1ca61f282f08e3f 0x30a076c0cb01d9 0x1343944749808e) (w 0x1d4626a854a8e53 0x131a3a9c3490ad1 0x126426644c78d4e 0x126624c84ec899b)) (q (w 0x1cc2276c1430301 0x1c8c1d846a7843a 0x134626881768eb3 0xbda3adc04d05e1) (w 0x8f40c045138a26 0x95412181808ebb 0x110c11986f08487 0x116c39d46f18806))))) (q (q (q (q (w 0x69c0b38181029e 0xdba3afc43b031a 0x11741d0836f819a 0x13742ac84a68ec3) (w 0x156607a807689bb 0x142a3b1c01b00a5 0x1d96255850b8a9a 0x1d9e02680490acd)) (q (w 0x3143b4c6a90761 0x1db610e86ac8ed7 0x81a3b7c4110779 0x1afc0614771814e) (w 0x120c24080028ee7 0x120e040844a8903 0x12ac264c54d0991 0x1cf639e83648eeb))) (q (q (w 0x100c3a34777815e 0x1de605580c28e8f 0x122424386c30006 0x12262a884a8890f) (w 0x9ac10344a989ea 0xe4c3a187328d87 0x1df622b84788ef7 0x18b23bfc263040d)) (q (w 0x171a3c0c641043e 0xb0417147838152 0xf4c01d874e8f0b 0x1e260d38787879e) (w 0x1cdc118819504b9 0x8c6225835508d2 0x69420c82670ea1 0x3121aac46f08e6)))) (q (q (q (w 0x11442e94751808a 0x1d5e3ab804d0d66 0x1d5a150c08d0541 0x1014220823101e6) (w 0x82410684330ebe 0xaaa3abc14f0416 0x1e2e28d849b09e2 0xcdc3ab860d0e66)) (q (w 0xb8c182833b065e 0x82c3be82d50582 0xf440db803b029e 0x1e240a7821d0e32) (w 0xf4c1e784550076 0x8c407947578f0e 0x1d7c35984410b92 0xb8c19d832f066e))) (q (q (w 0x1d5c32585f9009a 0x874106820b0412 0xec16a82c1029e 0x115438c83d107a6) (w 0x1d3a3abc789079e 0xec3ab816782ce 0x1d5e1e7845507a6 0x11541e9803b02cd)) (q (w 0x9c41504167879e 0x1cdc08785cf0b6a 0x1014118866f01e6 0x6dc3af84330882) (w 0xcec19783370e9a 0x1e1433a86170cf2 0x8243be86410bfe 0x53c10e820d0416))))))) (q (q (q (q (q (q (w 0xec3c4875702ce 0x115438c83d107a6 0x1a943a74167879e 0xec22a8167043e) (w 0x1c720b3c3d3079e 0xebc29482098936 0x23425885228463 0x114431842a18e66)) (q (w 0x1a9622886448883 0x7941ae801d001d 0x62c0fd81750892 0x3a0bac6f50232) (w 0x7ec225811d06a6 0xe240ba87350dea 0xbe418183050486 0x50c11286f105c6))) (q (q (w 0xec37a83d1079e 0x14a41d641758582 0x5d40b5860a83cb 0x146c1b2430382ce) (w 0x1cd602680c28a37 0x126e24d874d894a 0x12a4061451b8a36 0x1d3e320804d0556)) (q (w 0xaac026871502b5 0x126c38e47578c9e 0x10dc0db874f0eae 0x27400781250826) (w 0x11fc225876d06a6 0x60411e8233045a 0xbe4182832f066e 0x1a9c082818f05c6)))) (q (q (q (w 0xc0c3c4814f03c2 0xb5416086f502ea 0xf4c1e7803b025e 0x5d60b3871907a2) (w 0x57a11ec08f0189 0x18e2181c10f07ca 0x113c32643d1889e 0x1bd602686b08937)) (q (w 0x1c761b386d7075d 0x1a2a3a7c7650185 0xe64239475788a2 0x17fc1c9860c8ebf) (w 0x24c06480828ecb 0x4bc3bb86388107 0xa842de40c98cee 0x77c2eb80f101ea))) (q (q (w 0x1a7c21d818d0d66 0x834305847d009a 0x8840a5821f0416 0x115431186770192) (w 0xcdc197833b02d6 0x1c641e983cf05aa 0x14d2064c17502ce 0x3243c241678962)) (q (w 0x113430d40c98076 0x5d637283b082d7 0xbca0c6c55d0989 0x6fc155420d807a) (w 0xcee124875c8543 0x1e12258c18f04bd 0x6ac23e8719866e 0x18623aec03b029e))))) (q (q (q (q (w 0x115c3c3c683089e 0x1e2438c84768f13 0x3243ae86ed0076 0xb8a38cc3cf07a6) (w 0x1c64105847d066e 0x11541e9803b0582 0xb8e0648685079e 0x1a7a1e7c21d08a9)) (q (w 0x9c423943d3889e 0xc6c21a4719873e 0x1dcc3b8475d8876 0x6b40354771814e) (w 0x1e363ba80c48f13 0xd9a3c7c04d02c1 0x2f23c8c2d9073e 0x18c03a47938d8a))) (q (q (w 0x1e5e2a8855e8f2b 0xf623ccc3ed08a9 0x2e23cdc3e90766 0xcea3cec007000a) (w 0x60234cc24d0d32 0x172211fc23f049e 0x1b4e04e80a90da6 0x1e7e01c803b0425)) (q (w 0xada357c39f0d5d 0xa0411f47a18396 0x1e5c29d47a3856e 0x1e9628f83608f2f) (w 0x14e229ec54d0a79 0x274109418d831a 0x8b42584539825e 0x18c0da44b183f6)))) (q (q (q (w 0x4bc16a83d88a9b 0x1ea6142820e8f4f 0x11e20c4c1a90311 0x123c00147ab887e) (w 0x1eb60e5833a891f 0x1ebe15b82810675 0x3c21e6c2d90799 0x8b414e47b180c6)) (q (w 0xa3e14a828e853b 0x7ea3d9c17d04bd 0x6bc10747b5824a 0x115c14a84790f6f) (w 0x1ab40d582128f73 0x1ab414e87bb83c2 0x1ef60c781fa853b 0xf2a27dc4fd09f5))) (q (q (w 0x124414e47bf85b2 0xa1435647c18f76 0x7843dc872c8d5b 0x1f0e3a384788f73) (w 0x16623e2c037041d 0x154429d47c787d2 0x94412081808a77 0x5e40be82608aa3)) (q (w 0x1f261d983d484c3 0x1d1a25cc4fd0971 0x13f623e847b084a 0x1eba3e5c26308f5) (w 0xa4423d47ad8f5a 0x1e223d7c7470302 0xffc2164035806a 0xed616283b4885b)))))) (q (q (q (q (q (w 0xb92169c2bf05a5 0xff420942c18582 0x104e10c86ac85cb 0x4fa09dc1030275) (w 0x40c09e413f8206 0xb3615d82cc827b 0x106a170c2bd05c1 0xfec20c441b87f6)) (q (w 0x45e08081168833 0x1e42356c3df0f7d 0x2cc36147898152 0x1b4e05786d28d87) (w 0x452248c7bb0921 0x123400141158202 0x12162428002891b 0x5da001c48b0005))) (q (q (w 0x144417b4177899e 0x133e28a82f68917 0xbda288c51705ed 0x157425a42f78a32) (w 0x12b629984ac896b 0x5da25bc533096d 0x155424241778aa6 0x122e2aa848a890b)) (q (w 0x140a25fc54f097d 0x151c00145038a9e 0x133e2a384ce8007 0x123224fc527093d) (w 0x149c288448d8a4e 0x128627784a08a23 0x3a261c4ef0985 0xb0c00743018602)))) (q (q (q (w 0xafe15f800e8587 0x3a277c5e5001d 0xb1400742b98572 0xbee17d800e858b) (w 0x3a183c307001d 0x196c00745158bfa 0x146631f800e8a2f 0x3a293c667001d)) (q (w 0x194c00745338cd6 0x153e315800e8a8f 0x3a2a9c65f001d 0x195c00745558b26) (w 0x164e30a800e8abb 0x3a2b8c571001d 0x34185400f8b66 0x26004830a801b))) (q (q (w 0x1b2a005c00b0615 0x1264101430b84d6 0x9e435785b38ac6 0x74412e45e58166) (w 0x1014234843d08b6 0x9e436545fd87ea 0x117c3de825e8c2b 0xa3c108445f8886)) (q (w 0x18fe16c861c8c57 0x1c8423d81b30535 0xa0415b465388ae 0x196e3ac82f48caf) (w 0x60232fc45708f5 0x8e20e4c1d30392 0x4d41e441d38142 0x19ae1c784728ccf))))) (q (q (q (q (w 0x582357c08b0189 0x5723acc0c303fe 0x1d620aec1030202 0x15da3acc4cd095e) (w 0xeb23c8c5d301f2 0x28410147cd8db2 0x1f461c783ac8f9f 0x1f4e31d828b0b8d)) (q (w 0x1f4c14182850bb1 0xe00184a28fa7 0x1f3c00980910156 0x1d6406280c302c6) (w 0x128e26684af0932 0xaaa3acc3750fa1 0x4d41e547d189f6 0x1f5e043848c8fab))) (q (q (w 0x24005800d0a31 0x2400585328a33 0x2ac0e947d98d3a 0x1f6e367847283a7) (w 0x67e0cd819f08e9 0x135a3eec41908dd 0x70e0e1817782ee 0x197a26bc2930a99)) (q (w 0xaec394454d852e 0x92427e47df857a 0x4040af47e1850a 0xc04847e38206) (w 0xc9c19583c68007 0xc9e11c84d88123 0x144a195c04d02bd 0x21c1be44d9868a)))) (q (q (q (w 0x144c26782390a4a 0x1f9e1fd846e8fcb 0x38a3f4c26708e5 0x175a0cec19b033a) (w 0x13417947eb852e 0xebc192846e8fdb 0x99c15247ef872e 0x1fce03c80028fe3)) (q (w 0x1de23fac34905e9 0x4c0af4779807e 0x3400585168fef 0x10c0b147f98012) (w 0xac3f947fb8222 0x5740b080c3018a 0x14620aec4af099a 0x108c39045198c96))) (q (q (w 0x6e40dd84d28ffb 0x10840a583d68fff 0x2400585469003 0xbd2401c675001a) (w 0x13c2391c3af0e46 0x1c540b047db8fb6 0x1f4429a48058552 0x9a440247d18762)) (q (w 0x13ec15248078262 0x1c9639283b09013 0x57a405c7db0549 0x13d4152480d825e) (w 0x58401587e4901f 0x1cbc06180c50ff6 0xf9415584f50912 0x1fa4379402b809a)))))))) (q (q (q (q (q (q (q (w 0x1fee244880e8fd3 0x12bc28987cf090d 0x14d416582c90932 0x1341f283b10cb6) (w 0x203e36786ea890f 0x12a406248118a52 0x205635e82029027 0x1f0a40bc27f09f9)) (q (w 0x1f0e0ea81cb04fe 0xb8240cc2cb05e1 0x1bf433385030ef2 0x14a42368513095e) (w 0xec424382c90a6a 0x1341f287250cb6 0x57a236c38f072e 0x4d40af4487831a))) (q (q (w 0x1dce3b982068ccf 0x11ca40dc41508dd 0x6cc3d747cd8f9a 0x207612b865f0e42) (w 0xf6a35fc6bf0f9d 0x1dd40af47cf8842 0x20861368202903f 0x107423b843f07ad)) (q (w 0x10fc1ea482387da 0x208c20e80c908ee 0x12642a0482387da 0x10541e488258402) (w 0xa6427e482788ee 0x1442414c2550486 0x201a415c397071e 0xe3c28948078372)))) (q (q (q (w 0x1afc061482d872e 0x158a0e9c1d30472 0xd1439346bf9012 0x19ac23a85130652) (w 0xb240e9882d0d7e 0x74e13683e50596 0x1ca428286cf08e1 0x1524281841905c2)) (q (w 0xe5c136882b105a 0x14dc0ac83b885c3 0xc5c28785070946 0xd1c23682f506f2) (w 0x4d41f2880705c2 0x566389813303a6 0xb8634e800d0fb1 0x1dc218bc81f0185))) (q (q (w 0x1b941d643b984d6 0x128e3ba80c288db 0x602281c37b0759 0x9fa0eac1d50396) (w 0x1aa41d7450784ae 0x175a2a4c0c50a6f 0x205427846e5889a 0x1f6622686868ee3)) (q (w 0x2052404c44d0a2d 0x6bc0a7481f84da 0xed20a7c3d907aa 0x13c415441af8802) (w 0xaa21dac26d103e 0x12bc2a047db8fb6 0xeb436c846e903f 0x20ae226869e8db3))))) (q (q (q (q (w 0xd1c1b5849d00bd 0xbcc1d38349068a 0xf6c07182d5066e 0x19c4411841d0716) (w 0x4c409984b50a16 0x1294255812f026a 0x29c13580c30ee6 0x13433986510b9e)) (q (w 0x60414884788263 0xdae0eb81cd0e8e 0xb2c29a837b02b9 0x13439183af0fa2) (w 0xa640ef415d87ca 0x57433b82570efa 0x6dc1b585730692 0xe8c1d088030eba))) (q (q (w 0x7b4411841d0716 0x4c4328867502ae 0x19041f283cf0c5a 0x77e212847882bb) (w 0x19da165c7cb104d 0xb2a24ec66f089a 0xe0c36642cb88ae 0xe8440184b58816)) (q (w 0x4d424e82cb0746 0x18b4098815d0ce2 0x19bc1f28641079e 0x73403180728263) (w 0x109414c847882bb 0x1d1e10e87b88597 0xee42e782cb0e59 0x115c3a3862d026a)))) (q (q (q (w 0x19d41f68671093a 0x4c63208131009a 0xaa24ec44d0cdd 0x19ac3f483ad0376) (w 0x13c427c86cf0a62 0x1c8c1a28347054a 0x564389813303a6 0x201c33986510bce)) (q (w 0x9b433783e5009a 0x7b424e83cf0c5a 0xae32081310cf2 0x9c404e87fb0185) (w 0x19e402685cf053a 0x4ce10e86410262 0x12ac10784c91019 0x41439680c30526))) (q (q (w 0x78424886a7013a 0x1eec3964159843a 0x26c2a380b703a7 0x19dc0998159012a) (w 0x19d4316821d093a 0x4ce33783e5009a 0x19c409981350e25 0x4c433c802b07da)) (q (w 0x14ec27a402b8c82 0x4ce1b5843a8263 0xac24e824d0ced 0x56602487f48057) (w 0xdae053826b0405 0xeba18ec31d05a5 0x9ac07140918122 0x5dc0e0449d814e)))))) (q (q (q (q (q (w 0xc9419183c682ef 0x150c20d40918122 0x1d400c80728647 0x6f60de82aa864b) (w 0xf5a20dc141041d 0x11ac1ea82e385c6 0x1c4e1a483ae8a77 0x1cc03a801900b9)) (q (w 0xcfc019806a8033 0x17620284688067 0x9042a881d50cad 0x1ce20e87c280d7) (w 0x154219fc7010759 0x4aa32bc77d084a 0xef2380c1fb0f7a 0xf5a391c4090246))) (q (q (w 0x1152064c3d50192 0xecc1dd47d187e6 0x6cc3db47f587d2 0x2d405b85148f6f) (w 0x26c04a8514900f 0x7843e2876c901b 0x2e401680708f8b 0xce07280fd0066)) (q (w 0x54a05cc5070cad 0xecc06440fd806e 0xfa422a450787d2 0x28c056848e904f) (w 0xf1a416c2f706c6 0xd92417c3670db6 0x69c0a948318d6e 0x39407480dc9067)))) (q (q (q (w 0xdcc1c6833e81bb 0x20d6057836481d3 0x2fa41bc3b30895 0x1342fd4839811a) (w 0x124a41dc2250186 0x17ea41ec39304da 0xfb41fc865d0faa 0x20fe29e82bd07ba)) (q (w 0xcfa420c42508f9 0x2415c4843872a 0x64409342b9801a 0x1f5615e87d48323) (w 0x211621183a308f9 0xb2a423c6b71069 0x1b1405f484988ae 0x2bc046884b86d2))) (q (q (w 0xaf411185910c26 0x148c24c86ca909b 0xf8c3ea46cb86d2 0x1dc63b882a48fab) (w 0x8de11d823708f5 0x8ee13580b30d95 0x20d21b4c0af06d1 0x13aa29fc53f0a42)) (q (w 0x9ac07084b7896e 0xef2053c0a706d6 0x13439346cb880a 0xaf441f87a4909f) (w 0x213412985b08f4b 0x80c332826d0c7a 0x12bc41d8613089e 0x1e9429184550932))))) (q (q (q (q (w 0x16441c98733015e 0x1e9632882bd0caa 0x30a41dc1f50779 0xaf441a484d8092) (w 0x214e0ed843a90a3 0xc2a42ac3930dd5 0xae2377c6a10dde 0xefa15cc6630016)) (q (w 0x1c5c30a46638766 0x2bc41046158166 0x89c2c8863d0e2f 0x216637e83ca90af) (w 0x125a42dc26d08e1 0xd6c0fd4497826a 0x147c41f845490bb 0x217e2c8862910a2))) (q (q (w 0x1de1a6805900ed 0x13f41d183a10572 0x1d540ed816f031e 0xf402485b10ade) (w 0xdac061808d0b96 0x215c31e8669017e 0x4bc131885f044e 0x1bb430987770406)) (q (w 0x12bc24c80af057a 0x214428f883f0a46 0x19a20b7c6290b22 0x1964283841d0f4a) (w 0x17ec3ea87df0cba 0x147c285853d02de 0x19542c8862910a2 0xae6111845482df)))) (q (q (q (w 0x19422d8c41d0a0d 0x178c0bb416f82de 0x13c435041778cc2 0x18a621384348bc7) (w 0xeea31ec3950759 0x5c20c8c3bf0322 0xa5c10b4171828e 0x86c08f87308cc3)) (q (w 0x1a860e682428437 0x1cdc21081c70869 0x50c0e381728e63 0x1e9620e83da8eab) (w 0x63c3eac023024d 0x10fc1de83bb107f 0x1b8a428c40508d2 0x2640fd48578766))) (q (q (w 0x155242fc1e1043a 0x167c004800b001a 0x218e147877c90c3 0x1af4432c0af0405) (w 0x654116818090cf 0x7c40f5486988d2 0xfac42b407f80fe 0x215e1c9836283e3)) (q (w 0x1772435c5ef0f81 0x11342f5486d889e 0x13c4367871890df 0x14842b0871890e3) (w 0x1ab436d83668e33 0x274435487385b2 0x21ae06280c3010a 0x1340af84cb095a))))))) (q (q (q (q (q (q (w 0x40c1ee83f90bb6 0x21d6235821d0202 0x1152435c21d10d5 0x21d614f821d10ea) (w 0x17bc10781410e59 0x17b243bc21d03c2 0x21e608183f110e6 0x17842f988750b0d)) (q (w 0x17bc3968281052a 0x21ee04d84ee90eb 0x1343f1877510d5 0x21dc2f787470bb6) (w 0x161c1e783dd10ea 0x1fec05f4775849a 0x1f141318085013a 0x1f603e887b043a))) (q (q (w 0x21be2f683e910dd 0x128e02684a30fc5 0x1f8e1ee83f90bb6 0x60404082330e75) (w 0x4941d9814b09de 0x17ac2f687c5041e 0xa941f283e304c6 0x12b426484f902be)) (q (w 0x40c02680c30956 0x7843de81010bde 0x27403e821d0d4e 0x122401e886a8103) (w 0xa940c484f502e6 0x83c131822d051e 0xa7c10e81e10bde 0x1bc40d78482824b)))) (q (q (q (w 0xdc0a0814709de 0x176c10d811d024a 0x1a9c3de87e30102 0x78410e809d00fa) (w 0x2061ee84a280fb 0x49602682d90d65 0x87404e808108a9 0xcec140841a8103)) (q (w 0x1f42f080810bb6 0x1f610e81e10bde 0x1db412180950961 0x1dd43dd85ef0676) (w 0x21ec10e81e100fa 0x90c2588213028a 0x1db43ba833b03c2 0x17bc10e807d0f76))) (q (q (w 0xb6442c84f08103 0x40c2f382a507c6 0x26c277814d0bda 0x12c404085db012a) (w 0x17bc19d82430bc2 0x78410987bb0eea 0x1f43b68263043a 0x40c3df407d8b0e)) (q (w 0xcaa0a6c86f0103 0xd8a080c1010206 0xe4c23741898716 0x8ce1e485ec8437) (w 0x812195c0470189 0x12643bf43c9815e 0x1ab42f985410cbe 0x21e42f6838b0726))))) (q (q (q (q (w 0x106e081845507e2 0x106c2f583f708a9 0x89403e85df015e 0x106e2c385e70bd2) (w 0x81427584ad0e69 0x40c2c385e7015e 0x106c2ed807d0bbe 0x120e20e877c8837)) (q (w 0x40c20a842b0465 0x10541c5847c8467 0x13be1fc84548947 0xf74274853d0299) (w 0x8140578586829b 0x179c03e85df0206 0x179c20d85f1029a 0xf2608183c8829b))) (q (q (w 0x30c02686ed0bb5 0x2bc1e484eb095a 0x177c2f3814d0b0e 0x50c3e7407d80fa) (w 0xcec13f87a0829b 0x1f443642498492 0x178619c87848837 0x16c42f646f187ae)) (q (w 0x13122d8c3e30bd6 0x107429d473b8e0a 0xe2c11984768eeb 0x1cdc3bb836305d6) (w 0x169c42b85f308ae 0x148405f80c3011a 0x13a4275853d095a 0x17bc08183c9015e)))) (q (q (q (w 0x106c2f8807d0bba 0x169c42487368467 0x314054808d0b82 0x17742f784ad0186) (w 0x106c2f8804d00fa 0x40418185b08793 0x177408183c90996 0x1fd21e4c04d00fa)) (q (w 0x214420284e986b2 0xc0c1f185eb0bda 0x1f42ee81030202 0x17aa081c5db009a) (w 0xdc4428853d88a2 0x40c2658531075a 0x176c1e485f30726 0x161c11985df0442))) (q (q (w 0x17c403e85dd08aa 0x1cca081c5e90836 0x20f442b423385aa 0x40a20dc0af0793) (w 0xfa429e45a787f2 0x131437e80810bda 0x17742d385db0202 0x161c08183dd00fa)) (q (w 0x20613882a480fb 0x1dd2080c31106f9 0x1f42f3410387da 0x10f4199842c80fb) (w 0x8743e2437d886a 0x14f63ef8590885b 0x5322c3c3ef0ea9 0x115c22f414d87de)))))) (q (q (q (q (q (w 0x169e10c87ac88bf 0x1cc214ec21d0539 0xfcc42843ef87de 0x1f404587d68b63) (w 0x176e026872a8b83 0x10f22eec22108a9 0x17222efc40d03ae 0xe4c1ca864f103a)) (q (w 0x74a2f3c64b0716 0x2740578627043a 0x192c32185e70d62 0xfb4323864105b2) (w 0x163c1fc85f9009a 0xf6c210872c83a7 0x129435e8205025e 0x1ac4061864705aa))) (q (q (w 0x179c325804d0d76 0x189c32080af0c86 0x163c2fc81d3079e 0x20d20e9c1d30dda) (w 0x28c1b245e78d8a 0xfe42ee45e985b2 0x7040bb83268bd7 0xb641e3417780fa)) (q (w 0xc9e05780c08383 0x112a2f6c6890ff1 0x28c1b145ef88ae 0x17ce16c83648be3) (w 0x1b161d888310a51 0x21ca08bc185022d 0xb4c1ae472b813a 0xe641ca86788e63)))) (q (q (q (w 0x173c1c985d88733 0x10ac1ed43998732 0x1dd636b83668eab 0x15c23bbc4150369) (w 0x15f40058009001a 0x15f61cd846e8ae3 0xeb23bfc44506b9 0xd523d0c3af0622)) (q (w 0x1f4240435580fa 0x121603e84848903 0x8e2247c07d091d 0x1f4246423980fa) (w 0x134e03e84d2891b 0x134226ac07d09a9 0x1f43f444d180fa 0x1bce03e86f28f5b))) (q (q (w 0x70a3dfc07d0ffd 0x1f43f241c380fa 0xe03e80028f8b 0x20b23e7c07d0fe5) (w 0xd0c21e407d80fa 0x1d7e138875e8faf 0x4f23efc7a105ed 0x14923f1c48d0982)) (q (w 0x382080c101099e 0x151203cc07900f6 0xca416d84190472 0x17fa070c6a30e66) (w 0x1d7a194c66f021e 0x18e2138c2710d7e 0x1572267c63b0e42 0x1a0400680090016))))) (q (q (q (q (w 0x151624782f68a4b 0xa9415582650f7d 0x1d7e1bf88608abb 0x9723f2c4ed07b5) (w 0x144a3f4c17902fa 0x1cfa3f9c391071a 0x88410a82110282 0xc601887848283)) (q (w 0xf5239fc3e707ad 0x10041ff83d70076 0x1ffe09a82008ff3 0xbfc1ff81dd09c5) (w 0x1a241f983fd060a 0x20b623c869c89c7 0x1882428c153041d 0x138c111885988a2))) (q (q (w 0x83c07e821090d7 0xc14184880281fb 0x784428486d85fe 0x5fc34c4851885a) (w 0x11c39d81608d33 0x167c09a83e1015e 0x214431b81dd0ae2 0xc1417f817f036e)) (q (w 0x18241e182ad0612 0x1bd2023c86d09c6 0x11c42c42ad85b2 0x11e0ec886b09c6) (w 0x17b4226869910b1 0xc2418282ff07d2 0x1e120ecc0470d22 0xffc0ec83d50ff2)))) (q (q (q (w 0x11c3488401060a 0x7660578704808f 0x5ec1de87d50775 0xd8a0bdc40107fa) (w 0x32434040b18162 0xd9a17fc40107fe 0x2bc1da44e38e32 0xe4c41e8366876b)) (q (w 0xbfe1f682fe8ae3 0x1bca34cc2d91061 0x219431b46f584d2 0x1af42ee86750b3e) (w 0x11e413182a309e2 0x192c0db83ff0806 0x1e2c1b342a3808e 0x192c0db8215013a))) (q (q (w 0x1adc3514719808e 0x98c15484f10e77 0xed431b82210e32 0x19d42cf839305b2) (w 0x11c32581b70d02 0xa8c34e82ff0d22 0x5ec22886888547 0x20120bdc21d0c42)) (q (w 0x4d4136859f009a 0x6dc1f1817b0c6e 0x182417f86910c96 0x98c3ed417b808e) (w 0xe4c16c86370e32 0x1a440db886d076a 0xa8c2cf817b05fe 0xa8e34080470c96))))))))) (q (q (q (q (q (q (q (q (w 0x1a441c586a30ce9 0xa9a1dac6b705fe 0x10cc131838b0686 0x1a74340847908ee) (w 0xff41ff84030546 0xa8e023864b036e 0x6dc15483b509e1 0x11dc13180470c96)) (q (w 0xa9e1ff840308f2 0x21621dac0a90d61 0xa8c1f98689043a 0x84c0f088588c43) (w 0x1a7416c84970c6e 0x192c17f8691054e 0x1cd42cf4719808e 0x2741b38523095e))) (q (q (w 0x1a7416c83930e32 0x1a2417f8691054e 0x1824151868107e6 0x1a0424b86370c42) (w 0xbfc348864b05b2 0x11c30482a70d3a 0xa8e15183f910da 0xff40b481650779)) (q (w 0x1ab20b2c2a30802 0x1a440db82ab0262 0x192c151812f05fe 0x19d40b28689008e) (w 0x82c0bd882c808f 0x5441ff840308aa 0xbfc151817f008e 0x13343c7859e8263)))) (q (q (q (w 0x1a2433a86ad0a82 0x6dc09883dd07e6 0x11c304812f0d22 0x2192023c2ff0546) (w 0x11c21a41318e06 0x11d20a8c3fd07fe 0xe4c057826d0b66 0x5a624684c082cb)) (q (w 0xe4c2b883c509cd 0x596057826d02ca 0x5ee30483f902a1 0x18dc09a88250d59) (w 0x11dc13183a7052e 0xc141ff840308f2 0xfcc344817b0612 0x5441f686910cea))) (q (q (w 0x14243f6859e82ff 0x5ec0a883dd0a5a 0x5fc34e8393075e 0xff41ff84390686) (w 0x1a4433a82d9008e 0x11e340815107da 0xaaa0a8c46d0555 0x16cc375417b9026)) (q (w 0x58a0bfc26d015e 0xa8e155820b8e2a 0x11ba153c39306d1 0xd8217fc397082e) (w 0x1efa182c2d90736 0x6ec0b14309891a 0x2d4041410b8216 0xec2041c35303d2))))) (q (q (q (q (w 0xbd61a382f5062a 0x123a1b4c26708e1 0x8121fec0a3015a 0x134a1ffc0af004e) (w 0xd92200c26f04ce 0xd961fe848f05be 0x57c0b18199027d 0x57c08b81608333)) (q (w 0x57e12784fc822f 0x84413d82810301 0x443fb427b808e 0x11b608381ee8807) (w 0x45608781070229 0x11c61f3841d0f91 0x14b62d682530c4d 0xa3a2cfc04710c5))) (q (q (w 0x1b54311428f808e 0xecc20e873e8b67 0x188621f83ba8c13 0x9fa208c411024d) (w 0x11c0c0427f808e 0x9f6023827c8303 0x3da248c0470921 0x11c38f40f7808e)) (q (w 0x192e02387368c6f 0xcea121c0470485 0x11c11f433b808e 0x19d602387a2847f) (w 0x15422d3c0470b4d 0x11c3964551808e 0x1a2602387ae8d03 0x1ee2348c0470f81)))) (q (q (q (w 0x11c315469d808e 0x2602380088c57 0x2a0e4c0470391 0x11c006400b808e) (w 0x1bae023881c801b 0x205a381c0470f85 0x11c4144719808e 0x2e602380b88e3f)) (q (w 0x75232bc0470cad 0x11c09941d5808e 0x1cb602387468267 0x1ca124c0470491) (w 0x11c0354073808e 0x1cde023886880d7 0x1a821f7c04707dd 0x11c0a046a1808e))) (q (q (w 0x1cfe02387e48283 0x164a023c04709d9 0x9a426944ed8012 0x24006854e89a7) (w 0x3400585528e8f 0x2c276478b8012 0x10241de44ed801a 0xf021dec3f50236)) (q (w 0x1e8e1fa811b0812 0x14523d7c28f09f9 0x1a2228ac009001a 0xa6442047b98596) (w 0x1f0e14c81808f83 0xf021f5c3eb0cc5 0x832331c3f5080a 0x47c1f5420d8686)))))) (q (q (q (q (q (w 0x1f56031806c8f93 0x1f6e0e381d10301 0x602065c0cb0301 0xe9a146c293051a) (w 0x1f9632f877d067a 0x14661d083a30a31 0x24006800b001d 0xe841d18524801f)) (q (w 0x1b4c3e982108a4b 0x1452369c0a9013a 0x2c3a345158016 0x6860d0813c8e8f) (w 0x1bea3fbc24d0d05 0x3b40c047f98526 0x101431040ed851a 0xf62310c05d07ea))) (q (q (w 0x1a42378c3f10de2 0x9ee0f087bd04f6 0x6040e8803102e5 0x9dc37181b30672) (w 0x79c223821507e2 0xfc422a41d18426 0x46e08d876e84ef 0x20d219cc42107ad)) (q (w 0x2bc05f4495892a 0x1b6e36d81c0900b 0x129240bc50b05e5 0x11c19c46998d32) (w 0x10541ed481d8302 0x7460a381d0904b 0x502378c1470de1 0x1b6c3514829851a)))) (q (q (q (w 0x20b609782048db7 0x20c605a80b70a4d 0x1772409c8130549 0x1e6431945dd87ee) (w 0xb7c16e8544907b 0x151616a882485bb 0x134a412c06500e9 0xa643be44d384ca)) (q (w 0x1f6c31448518856 0xfd420282470c96 0x79c19c818090b3 0x218e1468217088e) (w 0x192a0e8c22103a1 0x2a405f4869829a 0xe841d1874690d7 0x21be16a86b490db))) (q (q (w 0x45243ac0f500d9 0x131c0b14115821a 0xfb41f98686898f 0x21e6128827e90ef) (w 0x197a218c4310e05 0x1c0e22b8479067a 0x1e6a0a7c5e1029d 0x7222f0c2d5025e)) (q (w 0xa0c07c82b70482 0x88c10f860e90f7 0x21fe206827e90fb 0x1842440c18f024d) (w 0x10441df488383a6 0x21fc21a44118776 0x1ce039841d0906 0xf5a43fc42b0ef9))))) (q (q (q (q (w 0x1bdc306442b8856 0x9fc43f46f78c06 0x7ba43fc55104a2 0x11c21544dd89ba) (w 0x102c21e40478302 0x82e0df820a8857 0xb8620e841f05c1 0x10ea442c2910301)) (q (w 0x62c21a4887839a 0x7343ca4889881a 0x96c212859e8f2b 0x8a422a488b8c96) (w 0x223e17080c8911b 0x125a3e1c2910f85 0x14942a6489185b2 0xfe01f80c28a4b))) (q (q (w 0x1e2a2a6c04d0a91 0x8b412e478b8742 0x5ee026817a9127 0xb7244ac8670949) (w 0xa2c0af42dd857a 0x1b4e0fe86d282bf 0xc721aac7e706a9 0xf7c0e04897800a)) (q (w 0x1b4e23586d29133 0xc9a421c0a91085 0x219c2c44327809a 0x1ee244dc48304c6) (w 0x101441d489d90da 0x228602480c4913f 0x85a451c7990c39 0x1ec407648a58886)))) (q (q (q (w 0x214434040ed851a 0x1c1638284a48f63 0x14ea0adc7bf02b5 0x14ee1d983e90852) (w 0xa3a453c22d0535 0x22a6241841d1112 0x11d2455c4470421 0x111c20a821704c6)) (q (w 0xb5404e83d907b6 0x1adc367873306c6 0x2dc29942178726 0x1ec63d885c6915b) (w 0x10842c380310e7d 0x24162458782fa 0x1b1a457c00b001a 0x1892458c86b0152))) (q (q (w 0x186a459c68d08a2 0x8c245ac5f507ca 0x8c61c982eb05da 0x14d439982e7075d) (w 0x31425284af0d6e 0xd52118c3930462 0x12940dd82e78d9e 0x1534062834502f6)) (q (w 0xbae2288603009a 0x1b3c264810b06a9 0x3141a284a50956 0x17d430d804d0a9a) (w 0x8c41c983c305d6 0x19ea118c8a91166 0x8c430c82eb88a2 0x1c6c2c5423187da))))))) (q (q (q (q (q (q (w 0x8a43cc42318462 0x8c614f823106ab 0x1a32363c6c7017d 0x28c36348b388a2) (w 0x22e62288602916f 0x16c245dc4010549 0x8c445ec40509d2 0xdfc1c185148463)) (q (w 0x230610f8454917f 0x1a9422a821f0881 0x183c46086109187 0x8c611883ed1186) (w 0x2a41d786a9017d 0x22f411848c1872a 0x127e24f84c08463 0x10ea07dc0fb0ce9))) (q (q (w 0x65436646758842 0x230e1ca88b0832b 0x1cca28bc4510a2d 0xe0c43048c5857a) (w 0x19407848c786fe 0x3c419880749193 0xe437148cb80ca 0x8c201cc3f10de2)) (q (w 0x6a40c046e38bd6 0x123c08986308de3 0xd141b882f70bfa 0xebc1d687590686) (w 0x18d4307816f0f42 0x1140bb41138b5a 0x3140cf818504ce 0x1b3c15582a51142)))) (q (q (q (w 0x14d429484fb095e 0x44e31381570226 0x1cdc1bf83830e8d 0x118c267865f0852) (w 0x11a20bbc63b08ae 0x5dc43683830816 0x67e31d845710a2 0x44c1f784050881)) (q (w 0xd82089c60f03de 0x14c406283af05d2 0x136c27086b7095a 0x171c0cf83930226) (w 0x44e05480a3015a 0xeb41b887370905 0x5dc22b838b033f 0x21bc2e341778c76))) (q (q (w 0x5dc0a188510eaa 0x1adc29a88570c76 0x44c05f84a5095e 0x8c4371862f07e2) (w 0x20643880808227 0x9da0bbc8170955 0x8c40898469844e 0xdfc1c1800e8227)) (q (w 0x215a267c387001f 0x17ac2c645fd8d6e 0x2fa089c2310226 0x2bc37f4231894a) (w 0x208442b86428dc7 0x201425286bd0d6e 0x197a37fc113015e 0x1d5634281898312))))) (q (q (q (q (w 0xec416d831505dd 0x1bcc25f8347027a 0xbbe1c6839109a2 0x6160f781850555) (w 0x4f41ff82ef06c5 0x7f40b784d1097e 0x120c34d413d815e 0x8141e18185027a)) (q (w 0x9a41328263015e 0x98c057875510ca 0x142c27c853510ca 0x12bc37c86bd0d6e) (w 0x129c25284ab095a 0x44c37f8157100a 0x6161318482827b 0x2fc25286bd10ca))) (q (q (w 0x2bc37f813d0c9e 0xe4c371413d8226 0x12642b1847285df 0x6d406580ee862b) (w 0x1292065c3330662 0x4f2077c80505de 0x9ac098413d88d2 0x61405786c087ff)) (q (w 0x2fc25282ef0c4a 0x44c057813d0c32 0x44c0fe8354827b 0x9040ea4185827a) (w 0xc5618a886483ab 0x1804077887f0c19 0xd5645e867a81df 0x215c0c488bd0d19)))) (q (q (q (w 0x1144432826306aa 0xc9c25286bd0d6e 0x44c09e80af01de 0x17f425240ef830a) (w 0xbbc2418624830b 0x129430c886704c6 0x4f407785f5064e 0x8cc3cd40ef8226)) (q (w 0x14742288599027b 0x1264386812f0abe 0x165c2c788550ac6 0x62608980ef0b16) (w 0x8ce22888bd0b31 0x162c0c4835588d2 0x231c39b418981de 0x1c842c282990852))) (q (q (w 0x115c1c583950cbe 0xd5c11788368853 0xecc3b783eb008e 0x7bc08284510b32) (w 0x67a023c3f108ae 0x14c4185858510a2 0x115c26d84e10d7a 0x11443e3888c833f)) (q (w 0x7f42c7819f008e 0x6242d184290b16 0x21fc07781130b2e 0x11e07781890b46) (w 0x51c0a1864b0b59 0x2c00682be81df 0x192a089c2d1059e 0x51c10b41898296)))))) (q (q (q (q (q (w 0xfae22885b8833f 0x1ac215ec2bd06c1 0x38216dc04105b6 0x1f42be866b04de) (w 0xfa070c393068a 0x2b416d403f815a 0x12fe1a287c486c3 0xe1c22c835106dd)) (q (w 0x138616a883486df 0x219a2bec0af10ad 0x67c2db45fd84c6 0xe4c0f2419f8b5a) (w 0xdc41c385b7033e 0xb4c0028784833f 0x101421d877f065e 0x7960e383390816))) (q (q (w 0x192c1f788690842 0x67c2f580ef0b5a 0xfc4023808d010a 0x3bc45e82ea81df) (w 0xbd407083ae833f 0xe4c3f3850d0a62 0x66408388ba81c3 0x1f9c07084f90996)) (q (w 0x121425e848d0726 0xf94056808f0112 0x16a42dc804d06c6 0x23140a5864b0b5e) (w 0xf0c35b86cf042e 0x1f72083c393011a 0x14842a181970ac2 0x16a41b384850c96)))) (q (q (q (w 0xba416d83450bf6 0x224047808d009a 0xf0c1d780c30726 0x177c43142d38726) (w 0x159c2e183398312 0xf940cc450d8b52 0xce42bb4199821e 0x66219cc5b90ba6)) (q (w 0x143419c853d02d2 0x2b405d83c30e26 0xb4c1a1809d0152 0x13142828529075e) (w 0x8a445e8107094a 0x67c1c9879907da 0x11c044808f011a 0x87c29640ef81de))) (q (q (w 0x234077829f0f32 0x62410b40ef808e 0x134364410787da 0x21a40a181e48313) (w 0x192c21083ed07de 0x94c1144143870e 0x1e642db81998286 0x11a40a185ae833f)) (q (w 0x22f412983ea83cb 0x67c1e481e50452 0x11c04680850f32 0x3be07780af03fa) (w 0x1dfc16a82c70e51 0x200430d850507b6 0x8a4083814b0842 0x50c32585f5117a))))) (q (q (q (q (w 0x21430c838704a6 0x11c1f683c31146 0x99c3df410781de 0x132c3c78143854a) (w 0x85c070812f09f2 0x52e02686b70d9e 0x13c40a1c1430555 0x1b2405685c10296)) (q (w 0x17d445e804d116a 0x183c43e85eb0c22 0xfb41c986130c3e 0x22c04383c31146) (w 0x11c30c81070b56 0x1d6425f414b81de 0x14a41d783ad0f42 0x52c05782ef05b6))) (q (q (w 0x118c08385ab0116 0x18641c986130c3e 0x1e0a077c0ef008e 0x740b84107815e) (w 0x2dc299877f0046 0x8840e880b50072 0x1e74096401d87e2 0x7c40b98171039e)) (q (w 0xfc411081d1028e 0x134024860d0b02 0x22f4459412d807a 0x2342df8387003a) (w 0x760778047010a 0xb54257812d0185 0xe641d7871d0a6a 0x19d2096c5d90152)))) (q (q (q (w 0x16041f6864b039a 0x7409683430692 0x23407785bf0d0a 0x6643cc401d808e) (w 0x3bc2df801d025b 0x760238085011a 0x22a20a5c5370185 0xe8c390417187da)) (q (w 0x98c09885ae8333 0x16b41f6848300e6 0x21400e8171025a 0x13b200ec047011a) (w 0x18420cfc37f0706 0x1cc131860f0262 0x18941f684831152 0x1362077c0ef003a))) (q (q (w 0x73e3d083af0eb2 0x11d409785450e65 0x1af435b86cf0e1a 0x8ca0f2c26d0726) (w 0x7c6077858b0bd6 0x79613681e50e1d 0x16340f283550b1d 0x165c2c583ed03e2)) (q (w 0x1cda0f2c0ef0b46 0x163c3a083710fd2 0x120c096807304c6 0x10a40b8845707da) (w 0x79402380850b2e 0x2cc368404781de 0x1c1405f407384f2 0x5c604688b081df)))))))) (q (q (q (q (q (q (q (w 0x1b1a0f2c08d0b59 0x85e05781f1811a 0xd24179873b0a09 0x8ce16c83e30096) (w 0x129213cc73b0a51 0xb6e06282d38e76 0x3c2039c39300e5 0x18c46580eb06da)) (q (w 0x97411785ee81e3 0xd4436a8195035e 0x1af4185433986fe 0xd56433874c8617) (w 0xdb6128827f0cad 0x2c32982c30469 0x115c1d3800d0012 0xb6411d42358fca))) (q (q (w 0x114443b43eb8b86 0x24c18e835c87df 0x8bc0f5825d000e 0xd440ca86cd0896) (w 0x1f440d7823506fe 0x12d422b82290f32 0x120c19c87e48127 0x173404688c2846b)) (q (w 0x34004800b10c2 0x8d439b837f001e 0x12d4049888b0fd2 0x8bc225409388ae) (w 0x1fa445382348673 0xd74003831c846b 0x1b2003c07f03d6 0x4b401880db01b2)))) (q (q (q (w 0x1c22581af0e7e 0xe9c0d8834f06a2 0x71c329877d0876 0x91c36a86cd084a) (w 0x8d41c3864b04b6 0x24c1fc85eb09de 0x10e2018c457096a 0x17e203fc40d0316)) (q (w 0x1484351409387d6 0xfbc04987ff09d6 0x2a4156409387f2 0x20f42e3858d0bee) (w 0x10ec1fc82290126 0x222c131829b0352 0x1c0c116807f04ba 0x108c39083310716))) (q (q (w 0xcc403f40318062 0x24e03d80a680ff 0x29e2d482170b11 0x3662d282170b09) (w 0x1aec2dd82170b35 0x29e05380d90166 0x171c2c681710b59 0x2bc2c240a7814e)) (q (w 0x1b5c35a40d98166 0x604161833881b7 0x6bc00680090016 0x197c24188450742) (w 0x65439b884908ae 0x212425a84570daa 0x17b41f98410825b 0x2c15f82c508a2))))) (q (q (q (q (w 0x12d4422800d0012 0x6620b8c12d06fe 0xa5c0f541998846 0x85c43041eb8522) (w 0x3c0b885eb0e8e 0x7ac32f838b070e 0x2c16282c30896 0x66400684570012)) (q (w 0x3e25a812d06fe 0x5c622b82990e6d 0x114434680730ba5 0x1adc3c4860480e7) (w 0x20e410f84a50f32 0x16a42fb85890152 0x1caa0f5c60d0b86 0x8d61078211025e))) (q (q (w 0x1c6c22881250ba5 0x1e620f5c07303d6 0x11443188687043e 0x1ce03981eb04bb) (w 0x18cc0f5c1250b8d 0x1ce12980728523 0xe1c10f88bd014d 0xe6403985b10fa2)) (q (w 0x29e228868680e7 0x16e40468185017d 0x1c6c05784510d1a 0x5dc062429984a6) (w 0x1241a482d90537 0x11542b3860507ba 0x23410f887b0f32 0xab62d485f70b12)))) (q (q (q (w 0xd2419582d902ed 0x11542bb804d07ba 0x18c4046821f10f6 0xab438d84510b72) (w 0x94c14c825d0532 0x10d4199800882ef 0x9441598127087a 0xdfc1c183590782)) (q (w 0x16c420283f30fa2 0x9740bb807284bb 0x176409285a280e7 0x1ab40c6830282ef) (w 0x97626e80c4831b 0x1d3c1794299811a 0x188422c8112855b 0xcae42c830380ba))) (q (q (w 0xd64089845900b9 0x101428387f5083e 0xd3e41683d88673 0x6160578185064d) (w 0xc9e16c81350e79 0x161409681990ebd 0x6ac34043a7896a 0xc740fb877e8357)) (q (w 0x1e141bf80050d9a 0x6ac3d2833710c2 0xfb408184830672 0x1aec2cd88230f32) (w 0xe542c484b50166 0x1cb42c641f7874e 0x80a0fbc5a303ee 0x105424c877d04c6)))))) (q (q (q (q (q (w 0x2bc1b3882f0a46 0xc7630183df05b2 0xe2c1ca87b90b85 0x1c0c0d486f6874f) (w 0x1b541f988bf0d02 0xc9c1d3831d076e 0x7dc057825708ae 0x1b3444b835c863b)) (q (w 0x21419b88bf0f0a 0x12940d580bf0f4a 0x40c241889b088a 0x2bc302882307da) (w 0x1c0c3c585d4866f 0xc2c2fe865f0906 0xcdc02680c3094a 0x2e405781d3096a))) (q (q (w 0xcde1ac83c08173 0x1b5420283f303ea 0xc7405c43a78fa2 0x7aa18ec3a703ee) (w 0x115c39685f7113a 0x6ac3d241eb84ae 0x120c3d886b305aa 0x17dc319804d07da)) (q (w 0x12d418e81eb0e5a 0x9340e941ab83ee 0x167c03f872083a7 0xe8c3e0407f8846) (w 0xc76057835483d7 0x14e4356435584da 0xb6435b86fd06ce 0xfae1458844874f)))) (q (q (q (w 0x46c3ed86290301 0xfd4202843f08b6 0xfbe1cf86148237 0xc0a160c2c10681) (w 0x4d424a411b8236 0x4d416c84948607 0x103629f83c68683 0x19f2208c4510c31)) (q (w 0x1cb42084429826a 0x16c421f883a8823 0xfcc202805d0fa2 0x9ac44a886a888b) (w 0xf6c35b84e088b7 0x1dcc061812f094a 0xe7c1da43db815e 0x5ce0ed8172873f))) (q (q (w 0x221a1dac3e30681 0x7ac4424475884a 0xe8c3c541eb908a 0x662058018897f) (w 0xdd4205c5110ab9 0xebc1d687a1068a 0xd1c1bc83b0898b 0xaa60dc82a889b3)) (q (w 0x1364205426984d2 0x16fc2628391071a 0x9bc15444dd8d36 0xeb4131873884df) (w 0x13860e681808553 0x1aba286c04307f9 0x10c11e452d8086 0x14ce36787ee847b))))) (q (q (q (q (w 0x106229bc1bb0555 0x13fa20cc46f034a 0x73407844ff8902 0xfec44c868e8a73) (w 0x122c0d183228a7b 0xc8e29e88990d5a 0xd3a245c1b70879 0x17ca16ac2d506be)) (q (w 0x224247434f815e 0xb64370435f811e 0x14fe05a88ac8a7b 0xeea2a1c37f09d9) (w 0x1a5218cc31b0632 0xb643ad431b8792 0x167e1a887608a8b 0x1722e6c0451031))) (q (q (w 0x2224449411b8236 0x1e5c0e045ed8846 0xd3e35b834e8bdf 0x130424285c10ea1) (w 0x1d442464485897a 0x1cc35244bd8b82 0xf8c1a0871a8983 0x17d21a0c8b9014e)) (q (w 0xd0430e858b076a 0x17e41b680728683 0x4942e440738c02 0x1cc1b6858f001e) (w 0x17f6142865680e7 0x18ca30ac6430c5e 0x185403986470bfa 0x1ce17584c10682)))) (q (q (q (w 0x18941a483930e4d 0xa0c43d86570ad2 0x134092887d0b8a 0x184431f860f07c6) (w 0x18742c586190bea 0xc2039c34100e6 0x3e039829f001e 0x3c33d84110c5d)) (q (w 0x1414178400f8682 0xff4280873b059a 0x1341f182d9021a 0x57406b80ea8063) (w 0x3d4325829300c6 0xc414c85b900e7 0xd1c1a4809d0aee 0xe4c39386b10686))) (q (q (w 0x114432c868d0ba6 0x1c6c02681250882 0x22e405382d907c6 0x3e1a0800f05d6) (w 0x12d409681990a85 0xbdc1ba86e08063 0xb6c045c08b07fa 0x15a403985ab01af)) (q (w 0xd141a38349013a 0xe4c39386b10686 0x184c30f80310c4a 0x4942e2804d07c2) (w 0x18fc307858b0bea 0x3c30e861b0c32 0x98c387400f8682 0xc60f08235074e))))))) (q (q (q (q (q (q (w 0x1e7403a802d00a5 0x1eec0d881a901fe 0x95c3408565051a 0x14a41d783430692) (w 0x16340f08235074e 0x7dc1c984970e12 0x74c12685970b32 0x96416c81ed0b12)) (q (w 0x6ac306402d801e 0x1ce057857080a7 0x1cc2fb821d0061 0x180430180530726) (w 0x1ab2018c1d305b2 0x27409780c3103e 0x1a0414687bb041e 0x874039c1e104ae))) (q (q (w 0x1340d5863b02ee 0x4b616c83e30606 0x5bc31a80d70b59 0xd1c1a286b10606) (w 0xb641f183930e4e 0x1cc14e40d7809a 0x1ac404e80d7043a 0xb64096846b0726)) (q (w 0x35e026800f04b2 0x1a141cf80730ba1 0x35c317821d0e5a 0xf8c181804d049a) (w 0x3c016803105b2 0x2743dd868080e7 0x1cb434683930d62 0x1cc33d8631043a)))) (q (q (q (w 0xc41f1804d0606 0xb616c800f005a 0x166c05780b90635 0x9ec04e86c88063) (w 0xd143d64073810a 0x42c13787590173 0x1b3c26484f90a6a 0x12ac25684af068e)) (q (w 0x1cc0628549094a 0x87439686950726 0x19740e980310c66 0x19f434383e50d1e) (w 0x166c02682590b76 0x3e016800f0c0a 0x1bca016c46b0355 0xe4c364403184ce))) (q (q (w 0x12c26383ae80e7 0x1eb4174810a8097 0x1adc367872f0e66 0x1e8427884f5068a) (w 0x20442628759075e 0xe4c1f28681032e 0x4b6210868081af 0x12e0df83490095)) (q (w 0x1c9c29482d705cd 0x5761c983e5075e 0x2e20d4c2e70a51 0x13641d787590372) (w 0x1cbc29881630216 0x13c427a84f90d9e 0x144445d40b987ca 0xd141a381a90eb2))))) (q (q (q (q (w 0x57629b839302ba 0x1adc367811101c1 0xf9427884f90172 0x2e60ae804d0726) (w 0x16742c180d70e11 0x3860f680d78b32 0x384039c04d00e5 0x18d405c85ac81c3)) (q (w 0x13405180af0c62 0xf0c07080d702de 0xf3c0b781ed0f32 0x17da05cc3ed008e) (w 0x96405c85890836 0x3c1f68047079e 0x9b409683da8173 0x18042cb862f009a))) (q (q (w 0xfb402383cf0172 0x98c1ed40b9801e 0x18bc20e8483009a 0xf3c30086850b2e) (w 0x137206bc3ed008e 0x12b425784f90a6a 0x18ec02680af0186 0x35c01681f700a6)) (q (w 0x9641e7816f0172 0xb600783ed008e 0x3c01681d3008d 0xb604d87b4801f) (w 0x1e12029c44f0c15 0xf5c1ec841f0f3e 0x35e228866e8173 0x2fa070c3810b3d)))) (q (q (q (w 0xa8a008c0c30022 0x9b43b841118376 0x127425b86c2825b 0x30c0018025004e) (w 0x116c25280930022 0x9605783950616 0x9e1d983e907a9 0x1822049c25104f9)) (q (w 0xefa01dc4710076 0xe54271415d87d2 0x6ae34c80c28353 0x31404e80850921) (w 0x1a6405f41b98186 0xb9421b41d3811a 0xa7601585fe83ef 0x97a0c8c3f30321))) (q (q (w 0xa8e11681790512 0x86420980370f51 0xd3c33c42db83c2 0x8c633c80af0462) (w 0x12941c686fd0645 0x30c3588345068e 0xb641ef83c3055a 0x16041fc817285cb)) (q (w 0x4bc172803d0092 0x168c33480af092a 0xf7c3428625044a 0x5ce33c82d90d1a) (w 0x17a173c53f1051 0x104024813b093e 0x4ec03c816885d3 0x142c01480bd0b9a)))))) (q (q (q (q (q (w 0x38c19682e9095e 0x147c13181a30972 0x8d4439882f0a46 0x17641cc80a90d6a) (w 0x5cc31d81e105ce 0x168c33483df05b2 0x1a34312822502ae 0x9da014c6790d0a)) (q (w 0x4640148695044a 0xa6312811f023a 0x1a3203cc1f50f31 0x19a429f87b505ca) (w 0x18ec13d809d009a 0x1a541f182d90606 0x1e743e8870081c7 0x18ec13d80e30233))) (q (q (w 0x19e41f182d90606 0x7cc03c86950d0a 0x18342d181f503f2 0xe4416b86b080f3) (w 0xd1c1bb83b081c7 0x4ee026814a823b 0x1e20a5c3b50c75 0xf4a014c6250052)) (q (w 0xa6403cc5bf070e 0x5ce02383d282d3 0x8444041a38d2a 0x7b4440402183da) (w 0x7d610582a083e7 0x3d4032834b00dd 0xf8c0bb81f50b02 0x101c004888f0d2a)))) (q (q (q (w 0xd743bf83510776 0xfcc16885a3009a 0xa642df868502d2 0x6c00f85a3009a) (w 0x193c010867903e6 0x4a2037c60d020a 0x7b40378129831e 0x168c026829880df)) (q (w 0x5de10f87d082d3 0x1e20c7c2e10a0d 0x1e6306810502d2 0x1a541da81770c75) (w 0x18341ae8351031e 0x1a1441f86790b46 0xfcc20383ba82d3 0xb3c0f9c77f031f))) (q (q (w 0x840f6812902d2 0xa82010c07900de 0x22ca037c34902ea 0x5cc33c407987ee) (w 0x168c0f682310d2a 0x18ec2ee88b28253 0xe441a2871c82d3 0x10d420283d282e7)) (q (w 0x1c140614175882a 0x30a09cc0410272 0x1a7a0fac0af0bce 0x1b141b883770656) (w 0x7d4176871d0fe6 0x11443468175081a 0x4e411c82d90d36 0x19e40d18669015e))))) (q (q (q (w 0x1e422a868502da 0x224046808f0b7e 0x168c0f681690252 0x1f8a010c0290042) (w 0x76400885f104ea 0x134333402990ce 0xe141c0800880f3 0x4e62e0855c8253)) (q (w 0x5720b4c30f0599 0xb8c013415d8766 0xe4c36c40278766 0x7643d3836682eb) (w 0x18720d1c0af0d6e 0x50430741d9808e 0xf7c417809d015e 0x162c023861d0c7e))) (q (q (w 0x10540cf8195001e 0x197c3be87030716 0x50630d86170c46 0x183c30888470bc5) (w 0x5c4147827f0b8a 0x36c2e24171832a 0x1ff41c583a3075a 0x18fc0b88371033e)) (q (w 0x185c30c858b008e 0x16cc06dc1410c46 0x21e41f985ec8283 0x5041c3819f0e06) (w 0x6dc0db0c46 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,19949194611137382822494212),(3,4807495643222028572967662907719859),(4,119860593524869),(5,119860593524871),(6,119860593524883),(7,139103523110999),(8,153933305790469),(12,5132036476173130536090726915252366),(14,9335092931772841107481),(16,17047003262),(18,1967609153070722035388248335024153),(19,1071984270167023742),(20,37728824822166080827849078368070783847677957423110),(21,8412530502476195242009),(22,1031425481885761669),(24,21103644591356310488466182758950354988),(25,4523492377869821477881241731743884),(26,113260906135695),(28,1040455771018829975),(29,140203236565127),(31,1261055727171215367),(35,139103724535895),(37,31435650401704760047861777),(40,70124486732194071404748933),(41,138549739823144),(46,139105000005852),(53,1139516820946346144),(55,436899745752227857),(57,4685909891717588525078),(59,7563957791726800871560),(60,89464348038150891455676441),(62,56826646987983072070380302455355416580),(63,140204712779959),(64,69824827367455),(65,100615985537171),(69,1182071540700682063875114361678087732961927189),(72,13209454081026391023695),(73,139101174489247),(83,126459138850869),(88,1540282755446136851),(92,70126220951325229083672742),(100,1071984270166999137),(101,34730280319139297086324911542025560206),(107,15301525557),(108,86867257516055),(109,140199813152820),(110,67405731727066671241920652),(112,140202430685341),(113,3579060206899621445640),(116,563003285842878486),(118,549700692145356836058130727057),(119,247718871904206868),(120,5152202509741645876319907145195656),(123,869295894964723869),(125,7121271975400449482897),(126,69520245219352135872135336),(128,2515281262251981717995589676318748),(129,17114652898),(131,819741999438700567),(133,89464348029149190027550728),(136,3837215526049129201672),(137,125908712800453),(138,421971238626495623837783361260723659489286),(139,6004316231099598000573751083728900),(140,55617266225360728147288212),(141,139103590645929),(142,193522435891277),(146,3800466176179530096665),(148,121509860581509),(150,69823350890518),(152,391848905870336025),(153,9408911461860494270609),(156,53171269930242354252782666467992838150),(157,3579091732647842619414),(158,103371681004228430906794071),(159,10847144912193109417990),(161,14906410433264178700329),(165,76773504727881966606950425),(166,127006881996969),(167,72241878051680065372356742),(168,436900847075991600),(172,12101532540045589946385),(173,8194826372417464354146006098804744),(174,127008962543780),(175,1148539963723473053),(178,38387195238940657437827097),(179,194065480187912),(180,1459221260285812740),(181,125356406186036),(183,1491011),(185,436896997912920086),(186,572017632325894231),(187,15369511095),(189,292760366809817108),(191,4685896380920317272089),(192,12483674284),(194,38386973832958182852599828),(196,423386196480303126),(198,31133566489221897969254408),(199,125909249663172),(200,8449626707038980866180),(204,140204712779935),(206,10551960975468025602070),(207,1139532215585505332),(208,10847144917140509089798),(209,1022608598670675382811293573145),(212,38386973832966430800470038),(213,463918592052871176),(215,15436906723),(220,84631596599101415626055688),(222,175926222888977),(224,1612349146718330967),(225,32038895664264827462058000),(228,106115355779217),(231,980554901272097694702830632989),(232,127005875314838),(233,3800421121490753363990),(234,16980123825),(236,1139509668617052212),(239,140204511314095),(242,6715317434062517510165),(245,140201625485471),(248,3468379728163981434902),(249,1031445274705821844),(251,623993719446414914264226988204),(260,1860056471602651206),(262,1477295585937391686),(267,3468379729265103708185),(269,1720444884026662999),(281,3800466180030907883537),(282,470472832268456805746699124823),(283,140202632241307),(284,1787965337157812228),(285,3468379737512246435871),(286,1261037035473543173),(287,12953436317),(289,12148129949),(292,1148524020201070752),(302,238710573137821704),(304,138550546129052),(308,1441187618577834025),(311,1441221704109383721),(312,69825498456095),(315,15503655081),(316,194070715285591),(317,9371774752393350267028),(318,106115691282591),(326,105015642783903),(328,569507430025675416369499545625),(333,3837283093786361233416),(334,8412530541509596594201),(336,175926222856209),(337,1148556456263803036),(339,103367843486942513972305945),(340,860257354326458460),(342,3837283093786361249800),(348,15570837685),(350,188022797295683),(351,108311694327940),(352,71939572769257822666997894),(353,116008275722372),(354,124804368744580),(357,140204511191199),(361,154488296685655),(362,767592950577887046731829927991),(365,1148524020133961863),(366,262474421489161483201370275844),(373,15301607477),(375,15237582615368918556697),(378,12987985065750416695304),(379,15053020595190753755202),(381,112709740839044),(383,1720444883556900943),(384,113809252466820),(386,1540300898462031959),(387,120406322233476),(388,2150098845719447346883892655210500),(394,4685896380920115945497),(395,31433584114150981452873736),(396,1044961022799651021),(398,391847256133017625),(402,7674638256168252850309),(403,463918594066292758),(404,1026913079789002789),(411,1062977070777999524),(412,139103724937313),(413,12953493678),(415,436900847076171798),(426,4685864843627626569753),(431,15089733919008555704326),(432,51682885181447),(434,1012738319093439244299231444996),(436,1720444884026400827),(437,1396151622303997977),(438,17114833089),(439,1139532766213562525),(446,9372008966515296960686),(460,139648580722783),(463,4685864846374794895368),(474,463918594066292761),(476,2398324448454548594696),(478,125909249401001),(484,4685909891719199383574),(486,13208364209916567281702),(487,15570755765),(488,138550679355445),(489,139654889193525),(493,589329584920166268654061821960),(501,140201625657503),(503,572004986129932319),(510,15089828501747556081668),(511,391848905400377369),(512,14905541226988472623148),(513,10920940888539839766533),(517,6490633543660572011995914073202729),(521,1148524020133961878),(524,115465919361872275654164543),(525,4685909891719199383577),(532,1035880694544670759),(533,1139538263033880752),(534,104465887043719),(536,140203370487985),(544,125356539822133),(546,139103590645928),(559,77078282130749907755303060),(564,15503728809),(566,1387137825308483604),(568,140203236565190),(570,1148545462288375953),(576,1751936540138848260),(578,89168609670513698986409990),(579,13245230641827243393032),(580,3449113),(581,129757943038001),(582,1823994134176776196),(583,1842008532686258180),(585,188574767759422),(588,3547447),(589,138551350526005),(592,3350799),(593,140200484135007),(596,2629913),(598,3514649),(599,3547417),(600,623979815286658158755778363540),(601,3416349),(602,17114833101),(604,3547423),(606,122414069709916001290829830),(607,9408875428115404546150),(609,3350823),(612,3481897),(614,3547433),(615,139103053660188),(616,1783483730447679532),(617,14905446628856175190060),(618,1842030525603495980),(619,71937838568131166416920721),(620,193520556679197),(624,102266461061265),(627,572008833883758630),(628,129757876101341),(630,981897982156111924),(631,1507497),(637,3547457),(638,140202632265900),(639,1463706163987136516),(641,1585335794821480477),(643,130857387728993),(644,3449161),(645,3481929),(646,123615875086324775648419849),(648,14942340130748496445506),(649,14610298737421724516418),(650,981897982156013608),(651,1026900988382969909),(652,9408843892471847182400),(653,391851653239873558),(654,3449175),(656,3514711),(658,9408979000460064317536),(659,1134987379439861884),(661,2892061),(662,1261030437598470149),(664,3514721),(665,1860180168674123855),(667,175926222889001),(668,628930970390485963694517919880),(669,140203236565199),(670,463924094242095191),(674,99135754595085518851350553),(675,80273342496854),(678,3579091732647842619412),(679,819735405523927094),(680,16980123822),(681,1035908187637710950),(682,80273342496792),(683,3416445),(684,62870636590033324993511560),(685,3137857),(686,14906410421716555063337),(702,12618144956902162227225),(707,70126220861253235999342761),(713,810728206269186100),(723,106115154485408),(728,1139536614571540648),(736,14942159953224739758086),(742,12101532542244747419653),(749,9664012297),(750,15369429161),(751,1139538263033618577),(752,127008961519655),(754,69824827285535),(755,1265559328744988697),(756,1540287703248216083),(757,1499305),(759,1724939137402593367),(760,1540282755445891091),(761,188023401275414),(789,9408668240540568223894),(795,9298230997419579277484),(798,1585320401323089951),(799,1035926876180766772),(805,16979968157),(813,3837359667078345818120),(815,140204712902846),(816,9408663734191356371094),(817,1139536612960837796),(832,16980025518),(836,1148539962448511135),(840,76773873924016205959708820),(846,1148557005549920437),(848,99517681868945),(850,125357210992693),(851,100617461989524),(852,2892057),(853,3579091739243838603272),(854,1612345298226176038),(856,3468379737509561810952),(858,12618009843414641926169),(859,3383639),(860,2810185),(862,3383607),(863,25703227454),(864,279253415144636436),(867,423386195406536724),(869,1139538264443338916),(870,140204713017564),(871,3383679),(873,631405037375556232685008658455),(874,140204712960220),(876,572017632325910620),(877,495453140528382039),(878,9408668240540568117398),(879,1139538264443338948),(880,436900847076171846),(882,138549069127710),(883,101709120864280),(884,9408668240540769443990),(885,1148557008100040863),(886,15570739369),(887,47833118335007),(888,105015844151468),(889,262470492037476332793191841836),(890,17614096554156082120668585983862038572),(892,3416373),(893,7010591510958125162646),(894,3383655),(899,15301845016),(900,101708449873944),(901,16911867928),(904,35738289102886),(905,193520556818449),(906,2629929),(907,11437553330685716389913),(908,140202632290476),(909,15301255192),(910,3579091736498750930966),(911,1148539962918166685),(912,140204713033950),(913,1044961022799421613),(914,3837359667078345834504),(915,3837359668177857462280),(916,12101519014403300991001),(919,3449129),(920,8412706204991989383300),(922,153934379556886),(923,1139548159443722414),(925,227056064118871),(928,436900847075991614),(929,188572754493532),(930,3468379737511575207961),(932,1261030437330010129),(933,1148555908655726750),(934,226502146990102),(937,810727104274112564),(939,138553766936629),(940,1585336894333083677),(942,130857454641328),(945,92370050818182),(946,1144006670839177256),(947,92368640614409),(948,154487894016080),(949,3579082725447514095624),(950,104465887043734),(952,35738289102870),(953,2287643984011888607240),(954,1589822351347335190),(955,7010555477762455486575),(956,1261038134985170951),(957,572010485164728390),(958,140204713033918),(960,101710597455926),(962,13826056326),(963,16912908384),(964,12618144960200696913945),(966,163279154610184),(967,10920940892388331929625),(968,8412584580857035210768),(969,1544748417559986184),(970,7674633752569565028488),(972,1892536),(974,10604437637),(976,193520556818509),(977,125907236135081),(981,140203706310846),(983,140202632208556),(985,1135012670959091868),(987,1076461478293684399),(989,828762948898250902),(990,828761849185280148),(992,140202632143007),(993,140200551743647),(994,168797668150216573936684183442075429158916),(996,1040457421158785193),(997,140204511576127),(998,572010485298987070),(999,19949194611138482535448580),(1000,1876152),(1001,869299739899117598),(1002,53199193144132843315757192),(1003,129757942775889),(1004,126459139039334),(1007,1010265461440143036158426333250),(1008,1148539963723669685),(1011,210015244607582),(1013,9408974489713611079710),(1014,12101532530699875459097),(1016,175930383802427),(1017,119687567288493311217205314),(1019,106115019800672),(1020,6789226074075533926550),(1021,18858123326),(1024,1044962122311065775),(1025,119860593524822),(1026,1261055728110739476),(1027,6752265023136403062824),(1028,1026900988382969981),(1029,69825297129534),(1030,815243901531111464),(1031,1860056471401144375),(1033,292768062317428744),(1034,227053312335894),(1037,210022760964190),(1038,8560329705972452130985),(1041,140203236507745),(1042,62871780364728738858016904),(1043,15504023736),(1044,824253301151490198),(1045,139654889193573),(1047,33249297426092078395867158),(1048,9297983259302731743356),(1049,1035925232349929606),(1050,1540278906014588953),(1051,1126026915805282482),(1056,140202632265903),(1057,436899747228540953),(1058,140201625632927),(1060,140204712517791),(1061,3468379737509561810964),(1062,153933305790481),(1063,31435650401713008331268121),(1065,1071984268623028369),(1066,14093884482798926438455),(1069,1720444884026400823),(1070,887310293809905828),(1071,100617461989533),(1074,1396163717401862169),(1075,1860034479021023257),(1077,1261055726500126740),(1078,9408843892471176093750),(1081,3800484194429417340950),(1082,53198602834803988945272968),(1086,106115287662644),(1089,139101106339892),(1093,140204712583325),(1096,38387195238940657437827113),(1100,1612349146651205719),(1103,9335097462319832572085),(1104,153933305774097),(1106,1130507972356915350),(1109,1022421581367271574),(1111,124809201172684),(1113,139653278580789),(1115,423386195406520339),(1119,1139532215585407016),(1120,3579060207449779937300),(1121,436896994691325972),(1122,1540300898059345987),(1124,67103020796430335752716433)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2731390,get4 s2731390 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2731390 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18420a0c80f09e1 0x5c6113858b02ca 0x188c27787d1001d 0xd1c0458166832b) (w 0x13442786b1075a 0x67c2c585ab0642 0xb642228371070e 0xe4c30f861307c6)) (q (w 0x3c2fa80db0c4a 0x59e31181d90c46 0x11c30781710c39 0x188c0ca81670442) (w 0x36e30b80db0c4a 0x22820b3c34d0855 0x18620b8c3490ed2 0x6560b580db81b6))) (q (q (w 0x1c20cfc87d08a9 0x8540a98035005e 0xcf421781930066 0x11ec23c84550302) (w 0x3f422181e703d2 0x3ec15b826101f2 0xbe142879903ba 0xe2c22182350c2d)) (q (w 0x93c21287af08f2 0x18743e8861b047e 0x185a019c2850f32 0x11ec1c583ab04f2) (w 0x9841bd80fd0886 0x1e6430e80330b56 0x186406d8463050a 0xd63d580c88067)))) (q (q (q (w 0x187420e83db04c6 0x114c2fa804d076a 0x186430b822710fa 0xbc3a940718b16) (w 0x17d41da860f0066 0x1c43cc84ef0c3a 0x36c23186190b16 0xfcc0b5402f8c2e)) (q (w 0xfe411384548067 0xed4019819e80e3 0x17d406d87990c3a 0xce30b858b00e2) (w 0x8fc12784210c6d 0x2bc177874c81f7 0x185c2c5803310fa 0x1c42fa802f0c4a))) (q (q (w 0x3dc0e5823e805f 0x1c61c983148067 0x8e2017c02f0c31 0x1e1207bc0450082) (w 0x183a01dc4710076 0x2a405785c5052e 0x64e20c847282d7 0x11ec39b81b30e41)) (q (w 0x3dc289419f88ae 0x8b40c586f08367 0x165404685b48317 0xbe419781f68397) (w 0x90c0e3814d0b0e 0x8e20a6c22507f2 0xf3a04fc09f014a 0x18ac34840a587ce))))) (q (q (q (q (w 0xeea0ecc1e10f7a 0xbf41d241e98226 0xfc11c41f585f2 0xfa401341f78a5a) (w 0x80c0d08204804f 0x11cc0d2846e8343 0x7e6140833a834b 0x3b2101c3e30a89)) (q (w 0xb5c0b940ed81ea 0x1e61f1807882e7 0x402077c0af01dd 0xcd406541018622) (w 0xbdc1cd81928197 0x5e43d941938a96 0x16c207831e8417 0x8b6227869280b7))) (q (q (w 0x8c613686bf10b5 0x602130c44d0c61 0x22ac37d8275877a 0x111c0f3827484ff) (w 0x8440f3827e84eb 0xbcc0b482f084ff 0xa3e3ab862282d3 0x76214cc4ff02d1)) (q (w 0x51c05c42cd843a 0x12bc29a85328173 0x10fc3914147894a 0xd620e803485c3) (w 0xb8e22e83a108f5 0x1aaa172c3990759 0x143406242e7809a 0xe4c0d242e9817e)))) (q (q (q (w 0x3f63db80fc834b 0x1fca176c1d709c1 0x1f3c04580a303ee 0x187c01f80c50e6a) (w 0x22e02686190c26 0x696137855b0349 0x13c427c85310a65 0x426084811085e3)) (q (w 0x4461ca87750c79 0xea17cc26d0549 0x4fc0ad403b8a76 0xba40d287f10026) (w 0x600084c30836 0x42fa803903a1 0x1444289807d01ee 0x17c41d7834505ee))) (q (q (w 0x12bc266851d0a62 0x15841b9837709f6 0x86c36c85630abe 0x183c1f680c9082a) (w 0x40c312841b0726 0x36c309861f0c2e 0xbc30886190b16 0xb5c39340018786)) (q (w 0xecc0ca4013868a 0xe3437040018002 0x17ac012860e8073 0x49408885f506f6) (w 0x186406d86130152 0x17d203ec02f0c22 0x1c72088c5dd0a36 0xf041c5816d0fae)))))) (q (q (q (q (q (w 0x13b43d1840709fa 0x186442282e30226 0x1dc209fc3f30fa2 0x8a409f815b84c6) (w 0xbc30881110c1e 0x162c3e8807d0b8a 0x4bc24381c08223 0x41423c8661082a)) (q (w 0xf8c1e0843f088e 0x17d4203818f009a 0xb8c2ee811309da 0x2bc0b5860f108a) (w 0x1f42e28111013a 0x80a03ec58b07e6 0x141404580c5002a 0xd1439d804d094a))) (q (q (w 0x1341f18727068e 0x18641c9858b0bea 0x164c04185aa802b 0xb443e6814506f6) (w 0x9d43d182630426 0x18643fc882904fe 0x142045c22101b6 0xd24090856903b6)) (q (w 0x2dc05a871d0b26 0x18641c9808b013a 0x6a2028c22107e6 0x5402885c50152) (w 0x1f431281650c1e 0x184430c858b0c7e 0x654000861d005e 0x229423f40018c2e)))) (q (q (q (w 0xbe1a283ae802b 0x14602f807b01bd 0xf2c20a812f0029 0x4416e4015878e) (w 0xcec000401186ce 0x1ee126800080bf 0x203ec44f0001 0xf9c391408b88a2)) (q (w 0x113c34540b58766 0x37e226864481b7 0x9f4143840906f9 0xacc07d41118562) (w 0x9e20e802681f7 0x4860a988330fa9 0x209fc2190001 0x1f8400041458b4e))) (q (q (w 0x5b6125800082d7 0x1860a480610369 0x18ba0a4c3d10001 0x5260a481958672) (w 0x105408181750c75 0xfa41d9862f0192 0x108412141758c5a 0x5d41bd85ad034b)) (q (w 0x18bc06481950c72 0x5260a483e90766 0x11b41b4826f09a9 0x1be436784f90326) (w 0x12942568147068e 0x134062854d094e 0x1e840c941758726 0x13e417886cf0a62))))) (q (q (q (q (w 0x1234247814309e2 0xd840ba808f0112 0x1a5c33286770726 0x40c34f84150786) (w 0x41f483b30192 0x2e2044c60b014a 0x1684044822104ea 0x1f41d983e91002)) (q (w 0x2260a48339014a 0x29419c807d0c99 0x2260a481770112 0x52404480a50f0d) (w 0x2e4023866c8173 0x2260a48089014a 0xd9a052c44f0d05 0x22413040b98e86))) (q (q (w 0x5d62f881f68293 0x182a0c9c21f0b1d 0x20cac603089a 0x113c33b41a98056) (w 0x746226867a8383 0x1eaa0fbc04d062d 0x532109c103083a 0x894023414d8842)) (q (w 0xfb422a8089001e 0x52631681490c72 0x4044804701ad 0x8660a483ed079e) (w 0xf3c10c8089051d 0x4227814907da 0x2261f68149079e 0xae20a4c3430e39)))) (q (q (q (w 0x1f434f421987da 0xfc4376821b808e 0x19e2126c6790c1a 0xb5439442758436) (w 0x1af416381130d1a 0x12940d184ab0a16 0x107c057804d0186 0x78c230883684ff)) (q (w 0xbf439880b50302 0x53c210800504fe 0x168c0ab81fd0192 0xd5c1f686790112) (w 0x157417a85108193 0x3241d9868d07ca 0x38c34d81fd02de 0x12b427c84ab0a16))) (q (q (w 0x13406184af0a6a 0x22433c85a3015e 0x53e1c683628193 0x30c25286b70192) (w 0x9d42d1804d015e 0x1a141ad8679049a 0x18da064c64f0112 0xfb40bc84210a0e)) (q (w 0xfb415c821a83c7 0x22a064c6790192 0x3c415402b8056 0x3261ac80c88117) (w 0x22a10dc22300f9 0x20aa045c68d02ae 0x18341f886ed008e 0x3240ae868d0116))))))) (q (q (q (q (q (q (w 0x1462045c6790042 0x107441181db0eba 0x12140d040c987e2 0x57606180870082) (w 0x3262b680c90115 0x14a425786b70051 0x2bc0fe816f0a6a 0xd0c20e88528053)) (q (w 0xd8401483af07e2 0x15b406485c9072a 0x22c0ab80890786 0xebc1c588228053) (w 0x21341a484af0a6a 0x22c04480af0052 0x4c413180348053 0x224045802907e2))) (q (q (w 0x11940c382aa8053 0x129c256855709f2 0x6f4254884c8193 0x6861328770830f) (w 0x1652014c4690051 0x894000870b008e 0xae402341bd84ee 0x168415c807c808f)) (q (w 0x11e2c783e9008e 0x3c126c44d0b41 0x16540de80470b32 0x139c097813c808f) (w 0x21541c9855f0a3a 0xecc081808b04da 0x2242ca844d0b32 0x1682081c0470b2e)))) (q (q (q (w 0xfa41d98103113e 0x2240fe88270452 0x1664023829f037a 0x16840078594808f) (w 0x11c1db8103037a 0x40e00482c2808f 0x5cc07486f50261 0x181c2fc860b0342)) (q (w 0x4f605781fd02de 0x19b20dec2310c81 0x178441a4231853a 0x157c24c851d040e) (w 0x2bc136885b0ac6 0x22a103c089008e 0x224131826d0426 0xfb420e83da8427))) (q (q (w 0x19b43008213009a 0x9d602380890c86 0x84c02683ed07b5 0x11c321866d0c02) (w 0x81c0e842778112 0x9d40458277082a 0x2172103c66d0c86 0x1f2408f881d045e)) (q (w 0x74405ac3b3016a 0x81c00083ed044a 0x10142748444823f 0x1a0c3cc8225001e) (w 0x8643368001023e 0x864000411f8002 0x106c01a808a83a3 0x47c25287350bf2))))) (q (q (q (q (w 0x22402380af03a2 0xd4177808a840f 0x1e6422982070433 0x81e08f80470112) (w 0x90c0bc80b50299 0x412c83f1044a 0x141a0a6c207016b 0x4023829d034a)) (q (w 0x5360a6811f034b 0x81e000822509dd 0x1bb4000414d829a 0x9d604c8000845f) (w 0xc27585210161 0x129402280bf10ca 0x2bc43383db06c2 0x411881fd02de))) (q (q (w 0x2d40a6826301a2 0x9c1f68089008e 0x208c1c5841d08d6 0x2c0814003823e) (w 0x47c05a81a4804f 0x98c001808b00e2 0x47c0238089029a 0x11c43380888007)) (q (w 0x2c413182188163 0x47c39a84a507da 0x2d60448047015e 0x7442fc82130161) (w 0x30c04380f68163 0x144c05884a5100a 0x11c05781fd02de 0xc2d486070112)))) (q (q (q (w 0xe341ba833e8163 0x12bc0ae880481a3 0x2c426c85350932 0x2d42d4817301a2) (w 0x7f40b783c3015e 0x47c02380030112 0xec0de808a8007 0xc14e8507082a)) (q (w 0x47c00080470112 0x35a001c20703a2 0x11c00181ed003a 0xec19c866c8077) (w 0x11c00181ed003a 0x8e41648512803b 0x2c622780028077 0x182a05ac01d0cee))) (q (q (w 0xd40148263063a 0x1a0c05a808908d6 0xa600e83ed008e 0xe4c0d183b301f5) (w 0x7740f1823e806b 0xd425287490afe 0x182c0c2808d0b7a 0xf2432684690f32)) (q (w 0x1a0c1f680290116 0x2d4057801d0006 0xe0588089008e 0x83a00ec2250001) (w 0xa343b180550242 0x7643de80b7100e 0x784014c0030d4e 0xc9201ac0f50496)))))) (q (q (q (q (q (w 0x110c11a404785da 0x87c23e84790716 0x78403e4089850a 0xa14302808901fa) (w 0x87c1b6860b0006 0x170c1c5815e80fb 0x1d2a044c6b506ce 0x6d423c806300ce)) (q (w 0x93c11f8719084a 0x21941028263025e 0x21342b381dd015e 0x2242918499095e) (w 0x2bc001860505b2 0x652033c6010bfe 0x22615c83f306da 0xe2c131865f00a5))) (q (q (w 0x4046884b0d82 0xb6403385a90112 0x17fc05780030c0a 0x19e111824880a7) (w 0x17dc0bb807d0c05 0x14e2c485ff00a6 0x2e203ec2230001 0x16243b282d9015e)) (q (w 0x18140bb85ff0bee 0x113430180530006 0x2262d4860106f6 0xedc305800f0bfd) (w 0x10d419988be8117 0x111420281d5087a 0x182c045860307e6 0x170c10d80328117)))) (q (q (q (w 0x5dc2fb85ff0bca 0x224029860d0c06 0xdc0aa40538116 0x22c2268052806f) (w 0x2261c5821680a7 0x22e04288050b11 0x142058c3a31191 0x3dc04f80bf033a)) (q (w 0x1ba2020c0450082 0x17dc04e8765043a 0x201405f85030b86 0x13e4244853110d6) (w 0x140a022c5ff09ea 0x32437985350722 0x99404580d1095e 0x66c21685f7015e))) (q (q (w 0x11415282ab04c6 0x20342c485a906f6 0x181c2fd80850132 0x42ff80530bf2) (w 0xf4350855880a3 0x2bc01285c30d62 0x14c2fc80010bf6 0xd408c408b8b52)) (q (w 0x17dc10e81e103b2 0x1c4c2b380590116 0xebc2d4834305b2 0x400186050a06) (w 0x17fc029830d00a2 0x2bc16685f6806b 0x4202cc053013a 0x14a425786b70be2))))) (q (q (q (q (w 0x3a430380350a6a 0x4186805100b2 0x462ff80030c0a 0x17e422f87cb0549) (w 0xe542e1871f00a6 0x144008838b0eca 0x17fc000860b061a 0x134c0c184fc806b)) (q (w 0x8742fb82a504c6 0x1d941c88511006a 0x16407480110716 0x14c2fc86070bf6) (w 0xc3402880010bfe 0x6ca008c5890c16 0x3a406181730bd2 0x1adc244858900b2))) (q (q (w 0x14400884f109ea 0x182c30385fb0002 0xc30285ff061a 0xd61b980388023) (w 0x42017c391005d 0x17fa008c60b089e 0xb8a01cc0851186 0x402282a504c6)) (q (w 0x3842d480530bf2 0x113c04280390b86 0x3cc11b80ce8117 0x1a402282a504c6) (w 0x26440680950b52 0x14541d1844f0002 0x17e401c85c30116 0x14201cc053010a)))) (q (q (q (w 0x113c06a83b10626 0x129c259808506f6 0x2642d484af0a6a 0xaa2022c44f0002) (w 0x4028876d06ee 0x17dc3068765089e 0x2fc04e80af0072 0x162404285ff008a)) (q (w 0x1eba01cc0110c16 0x11610e81e10f7a 0x146001853d0c09 0x16a407a87950485) (w 0xaaa034c34306f6 0x12e403485c30082 0x148c25084fb095e 0x144c1a4803d0ece))) (q (q (w 0x1c74358836705ee 0x14416c817306ee 0x42c4805901d2 0x14c2fc86070bf6) (w 0x113c1c580030c0a 0x1062ff80390c16 0x17dc04080450c19 0x1624421837b004a)) (q (w 0x14c2fc85fb0002 0xa2012c5c3089e 0x1d9c10e81e101ea 0x1d940bf86b10bee) (w 0xb6402985f90c1a 0x16242ff80030c0a 0x3d435088248053 0x1c7401e87670686)))))))) (q (q (q (q (q (q (q (w 0xda028c2d90d62 0x15402b80cb100e 0x6dc058806d00ea 0x13ec15282ab04c6) (w 0xf407b85e90a46 0x17e400186050bf6 0x4ca01bc06500a6 0xab41ee84230696)) (q (w 0xc30282d9006e 0x4f402285f6806f 0x14c2fc8567030e 0x1562ff80410072) (w 0xea402a80f5006d 0xa4070851500a2 0x162402c81730a26 0x181c2fd844f0002))) (q (q (w 0x9400880030c0a 0xdcc01c85ff0082 0x182c1bd85a906ee 0x11dc17087c28053) (w 0x1d941f98423108a 0x17fc226833f0c06 0x11ec0ad85f6806f 0x14c2fc845d008a)) (q (w 0x1143b2833e808b 0x9402c80370a2a 0x113c00085890bfe 0x4401c80410052) (w 0xa5c17140118c16 0xa60598326804b 0x201bc2550001 0x874000403983f6)))) (q (q (q (w 0x11604a80008083 0x2028c09b0001 0x914000405583c2 0x166091800080af) (w 0x49a034c1ed0451 0x964000406d83da 0x22e12b80008103 0x204ac2430001)) (q (w 0xf3c00040998d4e 0x27e20980008137 0x2058c7bd0001 0x1a0400040b58962) (w 0x2e634e8000816f 0x205fc7bb0001 0x7b42d840c9885a 0x33e42f80008197))) (q (q (w 0x2068c2b90001 0x1fdc00040d584f6 0x3f6375800081f7 0x2003c1ed000d) (w 0x7b40c841038372 0x47e16d80008233 0x2090c1f90001 0xb4000412383b2)) (q (w 0x49e1188000805b 0xf02000c0670001 0x119c228866f07e6 0x70a033c1ef020a) (w 0x8040b081590456 0x1af4264850b01a6 0x129c25284ab0966 0xb1c1f1804d018a))))) (q (q (q (q (w 0x15440cb866d00ce 0xc33881350ce6 0x72c2da846d06e2 0x17fc03e829f0f02) (w 0xe1c0654067844e 0x32a099c22700fa 0x1144337813300ce 0x1be4033c22700fa)) (q (w 0x132403c413389ca 0xdb433c413d89be 0x45409e8066829b 0x81413980a10156) (w 0x19cc0a681330402 0x1e0409a807d0ca2 0x19c411385ff053e 0x19e03e81c10006))) (q (q (w 0x97c15182b50369 0x12240ba411582fa 0x50c27884f50d6e 0xdd41c985110a26) (w 0x170445b413386f2 0x1004268803f0472 0x14dc137852d04ce 0x4cc1788147054a)) (q (w 0x21c45b403f8726 0x2cc1ca8872810f 0x4ce03385948167 0x4f63be818b0869) (w 0xa9413785370061 0x53609984ee8063 0x19bc0a68451024d 0x19042ca81330fa2)))) (q (q (q (w 0x22bc20281e8824f 0xe1c1bf81338712 0xd4c1a88026829b 0x102402c83c0804f) (w 0xeb429580d280b3 0x2e602080b881a7 0x1c840cf8423117d 0x3ca0acc6010022)) (q (w 0x31c2b3826300ca 0x34c0b88741013a 0x1b1c1b888bf0b86 0x26c2228271011a) (w 0x3c0b285f707e6 0x17fc00186050b12 0x183402985f90022 0x14e30081590eca))) (q (q (w 0xe1c2ff8445001d 0x180400880530b52 0xcc419e843280a7 0xfcc2028445117e) (w 0x14e2ff800f00a6 0x4602980110c01 0x17ca029c0af1095 0x12340a140c783fe)) (q (w 0xa042a840d3847a 0x3cc385812081e7 0x284055848081e7 0xae015866e8143) (w 0x2ae2ca866d07e6 0x10e047804304b9 0x1654047c04d04b9 0xe1c06580d68243)))))) (q (q (q (q (q (w 0x32e09081570396 0x48620283370889 0x55c06581050652 0x4840d440cb8156) (w 0x32c0ab866d0b2a 0x1e3403c41218156 0x4e42da4159809a 0x12b427b8779070e)) (q (w 0x1e40ac84cb0992 0x11143168121020a 0x2ac06581a90136 0x19c4328867302ae) (w 0x1e633685950006 0x1e4055c2070021 0x46e08d80d70197 0x19e2090c0790022))) (q (q (w 0xdac2e7819905f2 0x136c37c86bd09e6 0xdfc0e5880303de 0x32c09083870706) (w 0x442f5862d020a 0x198a065c59500f2 0x4406580d706b2 0x441fc822f00f2)) (q (w 0x1e4008811b00f2 0x44194808e80f3 0x1ec12981cb09de 0x1e432080670fa2) (w 0x3e415b40678b2a 0x135203cc27d0392 0xa9415582670376 0x4a406e408f84de)))) (q (q (q (w 0xe2c11a40cb8746 0x1f4400785ce81af 0x3762eb80410bd6 0x4ca08dc3f50dbd) (w 0x81c007844507e6 0xbec18083070102 0x46400741218a4e 0x3c08d8516801f)) (q (w 0x149c15f82c50242 0xa240ef400f8a8e 0x46e1ef86da8233 0x32a009c3910025) (w 0x5e408a40cb812e 0x1e2248006822b 0x42090c3f90021 0x8840084129838a))) (q (q (w 0x4e611380108267 0x420acc1db0021 0x13c008415b838e 0x4600e8010809f) (w 0x54a00ec15702a9 0x55c095415382ae 0x1b60ab806c8257 0x3a034c15700d1)) (q (w 0x4e422a4155889e 0x55405541578242 0xc2a98555076a 0x3c3e888088157) (w 0x2ac2a781550082 0xc347400f8a8e 0x55620b83c68157 0xf020aec0030b35))))) (q (q (q (q (w 0xa620afc407059e 0x1e3c0b18137002e 0xb6428e872f0bd2 0x5e2848203009a) (w 0x6fc00b84f50541 0x561e28014802f 0x4cc0b0c12108a9 0x2c006800e82c7)) (q (w 0x8c03640098012 0x1a4c1da86388017 0x8e1718008801b 0x45a032c0650011) (w 0x100c05080bb0976 0x2ee1d080088143 0x2208bc7eb0c71 0x19403a417186fe))) (q (q (w 0x22032c0f500ee 0x56403b80650696 0xe3c1a3803080cb 0x19607a806480eb) (w 0x1de29a85410121 0x10fc21383190011 0xbfa048c43d086a 0xe5c1d785290d9e)) (q (w 0x50417c4175868a 0x6040f382108283 0x12bc069417f851a 0x2c1dd40d389f6) (w 0x101402e843f0d96 0x1014048400b87e6 0x22048c45900ba 0x1d20c0c3850702)))) (q (q (q (w 0x13417380c50952 0x1d6026876b068a 0x60e42686a90e25 0x31407b8279039d) (w 0x28c046839305a6 0xd7c17340f783a6 0x4061a3810105ee 0x40418280d30a45)) (q (w 0xd8435887270146 0xf8c00982d90726 0x99c18440d3809a 0xd7c0a787de830b) (w 0x51c16f86b70a6a 0x30c35884a5095e 0xa842548748828f 0xadc0948550830f))) (q (q (w 0x77407885508253 0xb641f1872681e3 0x6461c981408317 0x13643ac802f05ed) (w 0xbe2788529011e 0x1b82047c2930a71 0x2bc319419586f6 0x18ca0cbc00302ba)) (q (w 0x5bc0a0863501ee 0x24c09441418726 0x22432f40938272 0x702044c6c104c6) (w 0x434021412980ce 0x19e03386768087 0x1c92086c6b7029d 0x1fb20a7c377068e))))))) (q (q (q (q (q (q (w 0xed434a419b8a0a 0x68e06c8326833b 0x2114004811303e5 0x3020d2c025052e) (w 0x30605782d90bce 0x1152049c0f90125 0x4e401941338266 0xe4c02481468273)) (q (w 0x4a432186490ada 0x484099816f02ae 0x16f20a3c129015e 0x6d209cc1390126) (w 0x4bc2b082631036 0x1d14290849300c6 0x16bc1c982a70c96 0xb6409c86430c9a))) (q (q (w 0x172209cc1590252 0x4e42eb85a504a6 0x4a416c83ef028e 0xe4c16c8053011a) (w 0x55c32186470c4e 0x48409981290006 0x2bc04485ae80a7 0xd0c46085c88113)) (q (w 0x22432584751092 0x4a406080490ada 0x9a044c0030c8e 0x6bc21d844b0662) (w 0x1b34212815b000e 0x192c12386d5033e 0x22404685af070e 0x193c25a845708aa)))) (q (q (q (w 0x55c321864d0c4e 0x14c00181210266 0xd2c1604007889e 0x24031804f084e) (w 0x59c1b7864b00ca 0x15d41c5868302b2 0xd9c22785b70ba2 0xb640e98789109a)) (q (w 0x19f425680af0242 0x13ac290857d0006 0x9e00381290e2e 0x9ac32f84bf0ba9) (w 0x1a5425a813104c6 0x13e09480030d26 0x1b2a029c0c70409 0xe1c459805d087e))) (q (q (w 0x48434f80210b7e 0x22609480af03a6 0x169413181990045 0x8e09483ff0262) (w 0x56c1c581490875 0xe1c325819f084a 0x74c16c81210046 0x12d40038129015e)) (q (w 0xe2c11d85d08047 0xe1c325819f1092 0x74c16c80230b6e 0x8e0038129015e) (w 0xf402480650afd 0x1adc02988148093 0x12406184a50d7a 0x8ea024c0af01c2))))) (q (q (q (q (w 0x16f402485d7072a 0xb6404480230d06 0x2bc013804f03a6 0x1e22780070252) (w 0x1144318809100b9 0x16b41c3864b02b6 0x18cc0b7812101ee 0x4a431786350006)) (q (w 0x67c21181708047 0x192a013c4b50e42 0x16b42b5834308ea 0x41c0f881830e3a) (w 0xb64013838b10da 0x18e4011863b096a 0x18bc00186330242 0x4cc2278129000e))) (q (q (w 0x65c0c440078242 0x8e0948393000e 0xdc431882510015 0x1c1da82e708a2) (w 0x94c0f240498252 0x8c1da86270092 0xe4c0038003001a 0x32011c44f0252)) (q (w 0xc33e4049889e 0x14e1da862e809f 0x1760038129009e 0x113c06940238046) (w 0x50420d86330c6a 0x8c33e806582de 0x14c0018129000e 0x1c011800300ca)))) (q (q (q (w 0xdb402440238252 0x1c00186470d2a 0x32024c1290046 0x63a032c003096a) (w 0x192044c0090226 0x1f4c1718009089e 0x18ec09285c707d6 0x4a40038023076a)) (q (w 0x4a402483b50c4e 0x29a011c05d000e 0xa7c03480030fa2 0x1102024c0070046) (w 0x4a402483b50fa2 0x1c011829f00d2 0x8c0bb80a68047 0x12600186470006))) (q (q (w 0x4ec252810d0201 0xd840f881730e6a 0x23401f807480bb 0x11c030800e80cb) (w 0x3340048331084e 0x18c07680eb03ea 0x12c2bc80f5039a 0x20c343810f07ca)) (q (w 0x5f42ea800b051a 0x192c04e80a902f2 0x8c231838700ba 0x1942dd839308d6) (w 0x1c32e868f0092 0xc11680030252 0x852023c0030cfa 0x1e440c6812f055e)))))) (q (q (q (q (q (w 0x1ac3588233013a 0x134011821f02ee 0x4a4003812505b2 0xe1c12d800a8093) (w 0xdc42ef800a8097 0x8cc17383430ada 0x12c2d7808d109e 0xb6400383e307e6)) (q (w 0x12435280490252 0x2e02381290726 0x27410a82830dc9 0xb6409283930d62) (w 0x36c026818d025e 0x1c011821f02ee 0x11c005849b0252 0x8c0bb82ea8017))) (q (q (w 0x34a005c00b0c86 0x1ae4101404980ca 0x1f9a02ec2bb118a 0x122030c3fb0bde) (w 0xe4c02e8061089e 0xc3c288404987c6 0x142c27c82030286 0xab406184ab095a)) (q (w 0xe6c16c83e3009a 0x614409405d873a 0x134046817b0086 0x1c02585b680c3) (w 0x2b4030c0610cf6 0x2c024805d0146 0x1760948007008e 0xd8435880a300c1)))) (q (q (q (w 0x12402682d900ba 0x4a400380470016 0x2c02480a508a2 0x19fc0948007008e) (w 0x1c00580490caa 0x1402005c0470252 0x142c2f4816906ca 0x31425284ab0d6e)) (q (w 0x13404684510086 0x8b2021c2d907c6 0x21140128009096a 0x2c34a8023052e) (w 0x12c11640478006 0x2a41ca81f10b76 0x4a434380470baa 0x11e2288003000e))) (q (q (w 0x10c2df804b07a5 0x11c003800b0d1a 0x10c02340498252 0x133a021c129000e) (w 0x16942de86d50332 0x1b41a1805a80bb 0x57c04280970536 0x44c0c08009034a)) (q (w 0x175c08b8025108a 0x7f41f9805d0096 0x96003804d0046 0x94345888b0b71) (w 0x113c09280430046 0x1c02383e305b2 0x9622880490252 0xf2c04e838b0029))))) (q (q (q (q (w 0x1bf439a82bd078e 0x143c28284af0d6e 0x19a42e58203052e 0xb6409280250576) (w 0x1c094804707c6 0x13c00ac00b0046 0x1ac405485d0804b 0x12d401385250716)) (q (w 0xb64003804d014a 0x543428129004a 0x574003c0230016 0x159413c87128017) (w 0x113c2d083930126 0x165400585a30b1e 0x6442c6400b800e 0x2c09085a30266))) (q (q (w 0x1632005c0070b2a 0xb641f780158266 0x16540ae85a30b0a 0x1612011c121000e) (w 0x2c011402584e2 0x10f410680f08017 0xc3e884050222 0x1c2c07c81dd07e6)) (q (w 0x1cec04e85650a0a 0x5dc2c683270466 0xf8c2c784510b32 0x168c1c9815d05b2) (w 0x1c6a011c0070b2a 0x1c2c7858d02ee 0x1c2ca815d0052 0x2c00380230b0a)))) (q (q (q (w 0x160c39d802e8047 0xe4c2ce85910096 0x1c2ca80030b36 0x1644104802e8053) (w 0x166c2ca82d90b3a 0x1dda017c0070006 0xb64439882f025e 0x109c09784d68087)) (q (w 0xf40668009031a 0x3b404780eb03ea 0x7340318043013a 0x3d432581790526) (w 0xa42cc802f0b06 0x1594448858d07c6 0xe4c001859b0466 0x2c38580070b2a))) (q (q (w 0x92005c0070046 0x2e011800b000e 0x2e00580070b45 0x2ea011c6e702c1) (w 0xe2c11d85850332 0x1c2ca84b5004e 0x57416c80150e16 0x2c01181210b2a)) (q (w 0x12d43854015800e 0xfac14582e30012 0x163c2ca815d0346 0x128c1d54023800e) (w 0x142c37e852f1132 0xdec1a482f30a0a 0x3e42c185db0aca 0x9616c83e30066))))))))) (q (q (q (q (q (q (q (w 0x110c23c84150235 0x942c28395046a 0x166421885a1056e 0x3cc0bb845506da) (w 0x163c011858d0326 0x2c003815d0b2a 0x1f442cc4023802a 0x1c0fe845100d2)) (q (w 0x1fc0a64025853e 0xfcc38584b50daa 0x1c6c00380250b1a 0x2c00a8023000e) (w 0x1e2003c0070b2e 0x5c2005c24104a2 0x128c39d40158706 0x1612011c6fd079a))) (q (q (w 0x1c0404025872a 0x1b7401688308053 0x1ea016c00700aa 0x1c54050402f800e) (w 0x1364018403385f2 0x13e429a80770eb2 0xc61f184ad095e 0xf600380110fa1)) (q (w 0x48c0bf835b00b1 0x1ac42eb809d017e 0xfcc16c804d024a 0x18e40208393007a) (w 0xc349806702ca 0x1c32685a10d06 0x10401685d68087 0x1684033800d024a)))) (q (q (q (w 0xf400186930d06 0x5dc006402d800e 0xb434f80430006 0xb603385a1007a) (w 0x1c2403e88910b1d 0xc2cd87d10b2e 0x10e0338007007a 0x9c09e833d0029)) (q (w 0x5620283f30daa 0x9e01680430b46 0x10f2021c00700ad 0x62c2b5834305da) (w 0x11e02683b50466 0xe4c02383550c65 0x11c029867c808f 0x26c03e88830086))) (q (q (w 0xc20283f30fa2 0x19c013803d000e 0x52c34a4047805a 0xfcc01e80150136) (w 0x9c02380070006 0x1c4200ac067005a 0x1c0b64027826a 0x11e057812c805b)) (q (w 0x1fec3b980330189 0x7f40b7813507c6 0xce003826d009a 0xda00bc3e3002d) (w 0xb643bd4037800e 0x10fc044404986f6 0xdc04a81eb0596 0x196a01bc00701c2))))) (q (q (q (q (w 0x75c163843d0686 0x12e003840900b2 0xd34203848b02a1 0x13f417188030716) (w 0x15cc02587c303d6 0xdc2da837b00de 0x19c41f1801507e6 0xee433c85cf0006)) (q (w 0xf409a804d0066 0xedc31686710cda 0xce09385950006 0x14e2cd88910b2d) (w 0x14a02bc3b50cf9 0x14e01e80330006 0x9b4029807100ad 0x14e01e80330006))) (q (q (w 0x2114171811300b1 0x9c1c5826309fa 0xfcc01b8583032a 0x165c02985a305b2) (w 0x166c19380d9002a 0x1c0198003007a 0xcc01e83b5004f 0x14d408e840a80a7)) (q (w 0x3a425684af09f2 0x19f402680e30186 0x5bc00a80530156 0x9c057803d0006) (w 0x14e2c680278066 0xff440581090801 0x53c358851105ee 0x1341c98175006a)))) (q (q (q (w 0x18bc01ac3e305b2 0xc319863502de 0x1f04025868880af 0x65400b838b0ad6) (w 0x171c01b85ad06f6 0x15c31d862f024a 0xfcc02682d907c6 0xcc0b78015076e)) (q (w 0xc0138633007a 0x3442c7401580a6 0x5e003801507e6 0xf41da80d10c8d) (w 0x5c00a800307e6 0x1f4200bc0070066 0x5400b862700fa 0x1043e84015800e))) (q (q (w 0xe200ac007002a 0x1c03e4017800e 0xce003813e804f 0x11201bc00704e9) (w 0x1c0284039800e 0x1160038054807b 0x252025c0070e11 0x1c04c4051800e)) (q (w 0x156003805e80a7 0x27a02bc0070135 0x1c0a24059800e 0x17600380b080b7) (w 0x2da02fc0070169 0x1c0454061800e 0x196003816a80c7 0x33a034c0070191)))))) (q (q (q (q (q (w 0x1c441406b800e 0x1be00380d480db 0x3f2038c00701f5 0x1c0684075800e) (w 0x1e6003810280ef 0x47a03dc0070171 0x1c091407d800e 0x106003804080ff)) (q (w 0x42000c0070001 0x1c06e4011800e 0x2061dc85d0800f 0x54a041c26300d1) (w 0xf400740898416 0x5406f400f8072 0x19bc22680668073 0x440b0403d802a))) (q (q (w 0x16e416c81948023 0x19e22680150d0e 0xe4c0dd803f02a1 0xe4c01f87408117) (w 0x23602e812a807f 0x6c407f80190871 0x18414682ed0f6e 0xebc1a180630086)) (q (w 0x11411a873b0a52 0xa4025858d0aca 0x16642cd88910466 0x4401e83930b42) (w 0xf200cc0150006 0xb4c03c404386aa 0x494020804d000e 0xc1c986930c72)))) (q (q (q (w 0x12f4200803e800f 0xd84043808b0062 0x5bc31a86330b5a 0x4bc0fb40318726) (w 0x1843ce8293041e 0x174082809d0256 0x114235805300de 0x202a01fc0150082)) (q (w 0xfc007806904c6 0xa4018805707ba 0x10c00380030726 0x1e008803d0032) (w 0x1e003806d0c99 0x18ca00cc0150e0e 0x106c0b78635006a 0xfe1c980668063))) (q (q (w 0x15ec2bc856f0069 0x83c0d381ad10ea 0x7c00d818704c6 0x4ac04e880b0f3a) (w 0x1ac028805d00de 0x114020803f006e 0xe4c23580190062 0x1c0018011007a)) (q (w 0x1e0038039002a 0x161409081350165 0x1c4c2b2800b00ee 0x9c1c9873b0a52) (w 0x93400a859902ba 0x8d200cc0150b32 0x642c6804501e6 0x9c1c9815d0b32))))) (q (q (q (q (w 0x1cc0ab4019802a 0xf40038019015e 0x54017868a8037 0x21cc09b87c48063) (w 0xb9405e85cd0eb2 0x12942828529020e 0xd1c2b5873b0016 0x16b4009818b0466)) (q (w 0x18d4319802905b2 0xe4c235816f0c72 0x8d2005c3e5009a 0x1141c98693055e) (w 0xc005805b005e 0x1e4a005c031004e 0x2c0ab4013810a 0x6c01e80070032))) (q (q (w 0xb402485b88017 0xc22680150d0e 0x1e01e80070016 0x1c01e80470b2d) (w 0x173409b803a8017 0xc1435681550406 0x1adc37e850b0bd2 0x174403c84a50956)) (q (w 0xf9402682d9073e 0x2c317804102c6 0x19fc32a85970cf6 0x1c01e80030cfa) (w 0x1c4321400b802a 0x19ec22680070016 0x5a003c015000e 0x83a005c015011a)))) (q (q (q (w 0x11400180690112 0xe8403a40198082 0x12d403181eb0012 0x6e00385a28013) (w 0xa600880150055 0x210400f80cb0f39 0x144005807f052a 0x104022806b006e)) (q (w 0x9a4008401f8022 0xac001819c805f 0x1c31d86850036 0x204a00dc0150022) (w 0x14c042800f0106 0x4400385a3009a 0x3c14080688063 0x193c019801700aa))) (q (q (w 0x8400d80450062 0x2cc2ca4007800e 0x1614001859b026a 0x442cc85970b1a) (w 0x1c1c2d04017802a 0x5400380170012 0x65414b8024802f 0x7c16c85830032)) (q (w 0x1ec2cd85a10b2a 0x1c00b85970006 0x175200dc011053e 0x4401586ef076a) (w 0x6ac3194021802a 0xac08380030042 0x860088015009a 0x18bc04080030851))))))) (q (q (q (q (w 0x86008804d0042 0x42c17a802f0de5 0x132428584f90a6a 0x12ac25684af07ca) (w 0x68407480ab0d0e 0x2bc1da873501c6 0x54008802b009a 0x96001800d04c2)) (q (w 0xc33e83b50cd9 0x8400d402f8c5e 0x5bc012802a8043 0x240178011002a) (w 0x4400d80070042 0x4402688128043 0x64131805f010a 0x11414f8041003e))) (q (q (w 0x6c010807b0022 0xed43ec401b800e 0x4414880150022 0xdb403640218006) (w 0x440018021001a 0x189c1da8646801b 0xd240cd40218022 0x18cc2b582d90046)) (q (w 0x14005808501de 0x39c08a812f003a 0x109408c87c10886 0xb407c83dd00aa) (w 0x403b80270516 0x3400480030042 0x49a002c0110052 0x18bc001867d076a)))) (q (q (q (w 0x6c0038017000a 0x35c03240058022 0x163c2ca8009850a 0x6c2cc804102ba) (w 0x540038005008a 0x5e016801e801b 0xb6402f80130d69 0x1142e486470032)) (q (w 0x440208003009a 0x1e74007800a8007 0x1b4c001805900fa 0xe00880450082) (w 0x6403280e50001 0x10402282970dba 0x2402740018022 0x4001867b0c86))) (w 0x1ec0938041002e 0x6c0028045001a 0x15000e 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H4 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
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
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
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
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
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
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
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
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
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
  have u30 := (R u94 Z1500 94)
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
  have good : Claims4 f s2731390 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z1363 u25 25) u28 28) u59 59),(R u101 (R u85 Z2745 85) 101),(R Z4025 u112 112)⟩,⟨(R u65 Z447 65),Z1584,Z3317,(R Z4136 u112 112)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1894 101),Z3641,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u106 Z2362 106),Z3917,(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩⟩,⟨⟨(R u65 Z69 65),(R u124 Z1429 124),(R u120 Z2839 120),Z4045⟩,⟨Z515,(R (R (R Z1627 u16 16) u28 28) u30 30),Z3390,Z515⟩,⟨Z925,Z1958,Z3722,Z925⟩,⟨(R u21 Z1140 21),Z2424,(R Z3938 u76 76),(R u21 Z1140 21)⟩⟩,⟨⟨(R u36 Z150 36),(R u94 Z1530 94),(R u121 Z2940 121),(R Z4069 u107 107)⟩,⟨(R (R Z589 u28 28) u44 44),(R u101 (R u65 Z1698 65) 101),Z3505,(R (R Z589 u28 28) u44 44)⟩,⟨Z967,Z2009,Z3792,Z967⟩,⟨(R Z1205 u56 56),(R Z2593 u122 122),Z3961,(R Z1205 u56 56)⟩⟩,⟨⟨Z332,(R u94 Z1551 94),(R u121 Z3150 121),Z4091⟩,⟨(R Z747 u16 16),Z1791,Z3569,(R Z747 u16 16)⟩,⟨(R Z1014 u28 28),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3885,(R Z1014 u28 28)⟩,⟨(R u121 Z1265 121),Z2651,Z3987,(R u121 Z1265 121)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1369,(R u120 Z2792 120),Z4029⟩,⟨Z462,Z1588,Z3322,Z4143⟩,⟨Z895,(R u101 Z1901 101),Z3654,Z895⟩,⟨(R u85 Z1103 85),(R Z2379 u112 112),(R Z3922 u76 76),(R u85 Z1103 85)⟩⟩,⟨⟨(R u1 Z100 1),(R Z1441 u76 76),Z2849,Z4051⟩,⟨Z519,(R (R (R Z1631 u16 16) u28 28) u64 64),Z3434,Z519⟩,⟨(R Z931 u81 81),(R u37 Z1970 37),Z3758,(R Z931 u81 81)⟩,⟨(R u85 Z1157 85),Z2437,Z3943,(R u85 Z1157 85)⟩⟩,⟨⟨(R u36 Z159 36),(R u94 Z1537 94),(R u121 Z2944 121),Z4073⟩,⟨Z645,(R u36 Z1724 36),Z3512,Z645⟩,⟨Z979,(R u36 Z2029 36),Z3824,Z979⟩,⟨Z1216,(R (R Z2616 u49 49) u59 59),Z3966,Z1216⟩⟩,⟨⟨Z344,Z1558,(R (R Z3205 u122 122) u128 128),Z4101⟩,⟨Z763,(R u36 Z1825 36),Z3577,Z763⟩,⟨Z1022,(R (R Z2196 u41 41) u59 59),Z3901,Z1022⟩,⟨(R u121 Z1277 121),(R u124 Z2675 124),(R Z3999 u112 112),(R u121 Z1277 121)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z1390 u123 123),Z2797,Z4035⟩,⟨(R Z484 u42 42),Z1595,Z3328,Z4149⟩,⟨Z899,(R u37 Z1907 37),Z3663,Z899⟩,⟨(R u85 Z1109 85),Z2387,(R Z3926 u76 76),(R u85 Z1109 85)⟩⟩,⟨⟨(R u65 Z118 65),(R u94 (R u85 Z1481 85) 94),(R u120 Z2892 120),Z4057⟩,⟨Z528,Z1637,Z3451,Z528⟩,⟨Z941,(R u101 Z1986 101),Z3762,Z941⟩,⟨(R u85 Z1169 85),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3947,(R u85 Z1169 85)⟩⟩,⟨⟨Z179,(R u94 Z1541 94),(R u58 (R u57 Z2955 57) 58),(R Z4083 u107 107)⟩,⟨Z671,(R u106 Z1758 106),Z3521,Z671⟩,⟨(R Z984 u81 81),(R u121 (R u106 Z2096 106) 121),Z3861,(R Z984 u81 81)⟩,⟨(R u120 Z1221 120),Z2636,(R Z3972 u112 112),(R u120 Z1221 120)⟩⟩,⟨⟨Z402,Z1563,(R (R (R Z3233 u59 59) u61 61) u64 64),(R Z4126 u107 107)⟩,⟨Z775,(R (R u36 Z1842 36) u44 44),Z3614,Z775⟩,⟨Z1039,Z2329,Z3905,Z1039⟩,⟨Z1317,(R u124 Z2682 124),Z4013,Z1317⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1421,(R Z2829 u56 56),(R Z4041 u112 112)⟩,⟨(R u106 Z504 106),Z1599,Z3339,Z4159⟩,⟨Z920,(R u101 Z1932 101),Z3670,Z920⟩,⟨(R u21 Z1130 21),Z2392,(R Z3932 u76 76),(R u21 Z1130 21)⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1488 85),(R (R u120 Z2909 120) u128 128),Z4063⟩,⟨(R (R Z560 u76 76) u107 107),Z1659,Z3467,(R (R Z560 u76 76) u107 107)⟩,⟨Z956,(R u101 Z1996 101),Z3784,Z956⟩,⟨Z1187,(R Z2564 u49 49),Z3953,Z1187⟩⟩,⟨⟨Z288,(R u94 Z1545 94),(R u121 Z3137 121),Z4087⟩,⟨(R u94 Z709 94),(R u36 Z1773 36),Z3547,(R u94 Z709 94)⟩,⟨Z990,(R u108 (R u106 Z2154 106) 108),Z3875,Z990⟩,⟨(R u120 Z1226 120),(R Z2644 u123 123),Z3980,(R u120 Z1226 120)⟩⟩,⟨⟨(R u1 Z408 1),Z1572,(R (R Z3259 u123 123) u128 128),(R Z4132 u107 107)⟩,⟨Z811,(R u101 Z1889 101),Z3618,Z811⟩,⟨(R u85 Z1060 85),Z2344,Z3911,(R u85 Z1060 85)⟩,⟨(R u94 Z1331 94),(R u124 (R u120 Z2691 120) 124),Z4019,(R u94 Z1331 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R (R Z1364 u25 25) u28 28) u59 59),(R u101 (R u85 Z2746 85) 101),Z4026⟩,⟨Z455,Z1585,Z3318,(R Z4139 u112 112)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1895 101),Z3645,(R u21 (R u1 Z842 1) 21)⟩,⟨Z1076,(R u106 Z2372 106),(R Z3918 u76 76),Z1076⟩⟩,⟨⟨(R u65 Z71 65),(R u124 Z1433 124),(R u120 Z2840 120),Z4048⟩,⟨Z516,(R (R (R Z1628 u28 28) u30 30) u64 64),Z3417,Z516⟩,⟨Z927,(R u37 Z1959 37),Z3724,Z927⟩,⟨(R u21 Z1142 21),Z2428,(R Z3939 u76 76),(R u21 Z1142 21)⟩⟩,⟨⟨Z155,(R u94 Z1532 94),(R u121 Z2941 121),(R Z4070 u112 112)⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R u101 (R u65 Z1703 65) 101),Z3506,(R (R (R Z590 u16 16) u28 28) u44 44)⟩,⟨Z969,Z2011,Z3820,Z969⟩,⟨(R Z1206 u56 56),Z2594,Z3963,(R Z1206 u56 56)⟩⟩,⟨⟨Z334,Z1553,Z3158,Z4092⟩,⟨(R Z749 u16 16),(R (R Z1813 u100 100) u107 107),Z3572,(R Z749 u16 16)⟩,⟨(R Z1015 u28 28),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3886,(R Z1015 u28 28)⟩,⟨(R u121 Z1268 121),(R u36 Z2657 36),Z3989,(R u121 Z1268 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1372,(R u120 Z2793 120),Z4032⟩,⟨Z470,Z1589,Z3323,Z4146⟩,⟨Z896,(R u101 (R Z1904 u69 69) 101),Z3656,Z896⟩,⟨(R u94 (R u85 Z1104 85) 94),Z2382,(R Z3923 u76 76),(R u94 (R u85 Z1104 85) 94)⟩⟩,⟨⟨(R u1 Z102 1),(R u21 Z1461 21),Z2850,Z4052⟩,⟨Z520,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z3436,Z520⟩,⟨(R Z932 u81 81),(R u37 Z1972 37),Z3759,(R Z932 u81 81)⟩,⟨(R u85 Z1166 85),(R (R Z2457 u16 16) u44 44),Z3944,(R u85 Z1166 85)⟩⟩,⟨⟨(R u36 Z160 36),(R u94 Z1538 94),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4074⟩,⟨Z647,(R u36 Z1728 36),Z3514,Z647⟩,⟨Z980,(R u120 Z2047 120),Z3825,Z980⟩,⟨(R u120 Z1217 120),(R (R Z2618 u49 49) u59 59),Z3967,(R u120 Z1217 120)⟩⟩,⟨⟨(R Z352 u69 69),Z1559,Z3211,Z4102⟩,⟨Z771,(R u36 Z1828 36),Z3578,Z771⟩,⟨Z1023,Z2276,Z3902,Z1023⟩,⟨(R Z1282 u81 81),Z2677,Z4001,(R Z1282 u81 81)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z1391 u123 123),Z2804,Z4036⟩,⟨(R u106 Z492 106),Z1596,Z3333,Z4152⟩,⟨Z903,(R u37 Z1909 37),Z3665,Z903⟩,⟨(R u94 (R u85 Z1110 85) 94),Z2388,(R Z3927 u76 76),(R u94 (R u85 Z1110 85) 94)⟩⟩,⟨⟨(R u65 Z125 65),(R u94 (R u85 Z1482 85) 94),(R (R u120 Z2906 120) u128 128),Z4058⟩,⟨Z531,(R u94 Z1643 94),Z3452,Z531⟩,⟨Z944,(R u101 Z1987 101),Z3763,Z944⟩,⟨(R u85 Z1170 85),(R u121 Z2516 121),Z3948,(R u85 Z1170 85)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R u94 Z1542 94),(R u124 (R u108 Z3098 108) 124),(R Z4084 u107 107)⟩,⟨(R (R Z694 u16 16) u30 30),(R Z1761 u100 100),Z3524,(R (R Z694 u16 16) u30 30)⟩,⟨(R Z985 u81 81),(R u121 (R u106 Z2100 106) 121),Z3866,(R Z985 u81 81)⟩,⟨Z1222,Z2639,Z3973,Z1222⟩⟩,⟨⟨Z403,Z1566,(R (R (R Z3234 u59 59) u61 61) u64 64),(R Z4127 u107 107)⟩,⟨Z776,(R (R u36 Z1843 36) u44 44),Z3615,Z776⟩,⟨Z1040,Z2332,(R Z3908 u107 107),Z1040⟩,⟨(R u94 Z1319 94),(R u124 (R u120 Z2684 120) 124),Z4015,(R u94 Z1319 94)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1422,(R Z2830 u56 56),Z4042⟩,⟨(R u106 Z505 106),Z1600,Z3341,Z4160⟩,⟨Z922,(R u101 Z1934 101),Z3716,Z922⟩,⟨(R u21 Z1131 21),Z2394,(R Z3933 u76 76),(R u21 Z1131 21)⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1493 85),(R (R u120 Z2910 120) u128 128),Z4064⟩,⟨Z567,(R u37 (R u1 Z1666 1) 37),Z3488,Z567⟩,⟨Z957,(R u101 Z1997 101),Z3787,Z957⟩,⟨Z1193,(R Z2588 u122 122),Z3954,Z1193⟩⟩,⟨⟨Z293,(R u94 Z1546 94),(R u121 Z3138 121),Z4088⟩,⟨(R u94 Z714 94),(R u36 Z1774 36),Z3563,(R u94 Z714 94)⟩,⟨(R Z1010 u28 28),(R u108 (R u106 Z2158 106) 108),Z3880,(R Z1010 u28 28)⟩,⟨(R u120 Z1227 120),(R Z2645 u123 123),Z3981,(R u120 Z1227 120)⟩⟩,⟨⟨(R u1 Z411 1),Z1580,(R (R Z3260 u123 123) u128 128),(R Z4133 u112 112)⟩,⟨Z817,(R u101 Z1890 101),Z3619,Z817⟩,⟨(R u85 Z1064 85),Z2345,Z3912,(R u85 Z1064 85)⟩,⟨(R Z1338 u122 122),(R u37 (R u21 Z2716 21) 37),Z4020,(R Z1338 u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z1365 u25 25) u28 28) u59 59),(R u120 Z2790 120),Z4027⟩,⟨Z459,Z1586,Z3319,(R Z4140 u112 112)⟩,⟨Z883,(R u101 Z1896 101),Z3652,Z883⟩,⟨(R u21 Z1077 21),(R u106 Z2373 106),(R Z3919 u76 76),(R u21 Z1077 21)⟩⟩,⟨⟨(R u1 Z89 1),(R u124 Z1435 124),(R u120 Z2841 120),Z4049⟩,⟨Z517,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z3432,Z517⟩,⟨Z929,(R u37 Z1961 37),Z3746,Z929⟩,⟨(R u21 Z1144 21),(R (R Z2429 u107 107) u112 112),Z3940,(R u21 Z1144 21)⟩⟩,⟨⟨(R u36 Z156 36),(R u94 Z1533 94),(R u121 Z2942 121),Z4071⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R u101 (R u65 Z1704 65) 101),Z3508,(R (R (R Z591 u16 16) u28 28) u44 44)⟩,⟨Z970,(R u36 Z2016 36),Z3821,Z970⟩,⟨Z1213,Z2613,Z3964,Z1213⟩⟩,⟨⟨Z335,Z1554,(R (R (R Z3182 u30 30) u61 61) u64 64),Z4099⟩,⟨Z757,(R (R Z1815 u100 100) u107 107),Z3574,Z757⟩,⟨Z1016,(R (R (R Z2194 u41 41) u44 44) u59 59),(R Z3895 u76 76),Z1016⟩,⟨(R u121 Z1271 121),(R u36 Z2663 36),Z3990,(R u121 Z1271 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1375,(R u120 Z2794 120),Z4033⟩,⟨Z471,Z1591,Z3325,Z4147⟩,⟨Z897,Z1905,Z3658,Z897⟩,⟨(R u85 Z1106 85),Z2383,(R Z3924 u76 76),(R u85 Z1106 85)⟩⟩,⟨⟨(R u65 Z116 65),(R u94 (R u85 Z1475 85) 94),Z2858,(R Z4055 u107 107)⟩,⟨Z521,(R u94 Z1634 94),Z3437,Z521⟩,⟨(R Z934 u81 81),(R u37 Z1974 37),Z3760,(R Z934 u81 81)⟩,⟨(R u85 Z1167 85),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3945,(R u85 Z1167 85)⟩⟩,⟨⟨(R u36 Z161 36),(R u94 Z1539 94),(R u58 (R u57 Z2951 57) 58),Z4077⟩,⟨Z648,(R Z1737 u42 42),Z3515,Z648⟩,⟨Z982,(R u120 Z2053 120),Z3830,Z982⟩,⟨(R u120 Z1218 120),(R Z2619 u59 59),Z3968,(R u120 Z1218 120)⟩⟩,⟨⟨Z400,Z1560,Z3231,(R (R Z4124 u107 107) u112 112)⟩,⟨Z773,(R u36 Z1837 36),Z3579,Z773⟩,⟨Z1026,(R u101 Z2317 101),Z3903,Z1026⟩,⟨Z1288,(R u124 (R u120 Z2678 120) 124),Z4003,Z1288⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z1392 u123 123),Z2806,Z4037⟩,⟨(R u106 Z495 106),Z1597,Z3335,Z4153⟩,⟨Z906,(R u37 Z1910 37),Z3666,Z906⟩,⟨(R u94 (R u85 Z1111 85) 94),Z2389,(R (R Z3930 u76 76) u107 107),(R u94 (R u85 Z1111 85) 94)⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1484 85),(R (R u120 Z2907 120) u128 128),Z4059⟩,⟨Z550,(R u94 Z1646 94),Z3460,Z550⟩,⟨Z945,(R u101 Z1988 101),Z3764,Z945⟩,⟨Z1180,(R Z2537 u81 81),(R Z3951 u107 107),Z1180⟩⟩,⟨⟨Z284,(R u94 Z1543 94),(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128),(R Z4085 u112 112)⟩,⟨(R (R Z697 u16 16) u30 30),Z1765,Z3525,(R (R Z697 u16 16) u30 30)⟩,⟨(R Z986 u81 81),(R u108 (R u106 Z2144 106) 108),Z3868,(R Z986 u81 81)⟩,⟨(R u120 Z1223 120),(R Z2641 u123 123),Z3974,(R u120 Z1223 120)⟩⟩,⟨⟨Z404,Z1570,(R (R Z3236 u59 59) u64 64),(R Z4128 u107 107)⟩,⟨Z805,(R (R u36 Z1844 36) u44 44),Z3616,Z805⟩,⟨Z1041,Z2333,(R Z3909 u112 112),Z1041⟩,⟨(R u94 Z1325 94),(R u120 Z2686 120),Z4017,(R u94 Z1325 94)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u124 Z1424 124),(R u120 Z2837 120),Z4043⟩,⟨Z512,Z1603,Z3384,Z4161⟩,⟨Z923,(R u101 Z1937 101),Z3719,Z923⟩,⟨(R u21 Z1132 21),Z2399,(R Z3934 u76 76),(R u21 Z1132 21)⟩⟩,⟨⟨Z141,(R u94 Z1527 94),(R (R u120 Z2911 120) u128 128),Z4065⟩,⟨(R (R Z587 u16 16) u44 44),(R u37 (R u1 Z1672 1) 37),Z3500,(R (R Z587 u16 16) u44 44)⟩,⟨Z959,(R u101 Z1998 101),Z3789,Z959⟩,⟨Z1196,(R Z2589 u122 122),Z3959,Z1196⟩⟩,⟨⟨(R Z298 u69 69),(R u94 Z1547 94),(R u121 Z3143 121),Z4089⟩,⟨Z719,Z1782,Z3564,Z719⟩,⟨(R Z1011 u28 28),(R (R u106 Z2168 106) u122 122),Z3881,(R Z1011 u28 28)⟩,⟨(R u120 Z1228 120),Z2647,Z3983,(R u120 Z1228 120)⟩⟩,⟨⟨(R u65 Z434 65),Z1582,(R (R Z3262 u123 123) u128 128),(R Z4134 u112 112)⟩,⟨(R (R Z825 u76 76) u112 112),(R u101 Z1891 101),Z3620,(R (R Z825 u76 76) u112 112)⟩,⟨(R u85 Z1066 85),(R Z2354 u42 42),Z3913,(R u85 Z1066 85)⟩,⟨Z1341,(R u101 (R u85 Z2736 85) 101),Z4021,Z1341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z1366 u28 28) u59 59),(R u120 Z2791 120),Z4028⟩,⟨Z460,Z1587,Z3321,Z4141⟩,⟨Z894,(R u101 Z1898 101),Z3653,Z894⟩,⟨(R u21 Z1080 21),(R u106 Z2374 106),(R Z3920 u76 76),(R u21 Z1080 21)⟩⟩,⟨⟨(R u1 Z91 1),(R u124 Z1438 124),(R u120 Z2842 120),Z4050⟩,⟨Z518,(R (R (R Z1630 u16 16) u30 30) u64 64),Z3433,Z518⟩,⟨(R Z930 u81 81),(R u37 Z1969 37),Z3756,(R Z930 u81 81)⟩,⟨(R u85 Z1156 85),(R (R Z2430 u107 107) u112 112),Z3941,(R u85 Z1156 85)⟩⟩,⟨⟨Z158,(R u94 Z1536 94),(R u121 Z2943 121),Z4072⟩,⟨Z618,Z1712,Z3510,Z618⟩,⟨Z971,(R u36 Z2022 36),Z3823,Z971⟩,⟨(R u120 Z1215 120),(R (R Z2615 u49 49) u59 59),Z3965,(R u120 Z1215 120)⟩⟩,⟨⟨Z336,Z1557,(R u94 Z3204 94),Z4100⟩,⟨Z759,(R u36 Z1824 36),Z3575,Z759⟩,⟨Z1020,(R (R Z2195 u44 44) u59 59),Z3900,Z1020⟩,⟨(R u121 Z1274 121),(R u120 Z2674 120),(R Z3997 u107 107),(R u121 Z1274 121)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R Z1389 u123 123),(R u120 Z2795 120),Z4034⟩,⟨Z473,Z1592,Z3327,Z4148⟩,⟨Z898,(R u37 Z1906 37),Z3660,Z898⟩,⟨(R u94 (R u85 Z1107 85) 94),Z2385,(R Z3925 u76 76),(R u94 (R u85 Z1107 85) 94)⟩⟩,⟨⟨(R u65 Z117 65),(R u94 (R u85 Z1478 85) 94),(R u120 Z2891 120),(R Z4056 u112 112)⟩,⟨Z522,(R u94 Z1635 94),Z3439,Z522⟩,⟨Z936,(R u101 Z1985 101),Z3761,Z936⟩,⟨(R u85 Z1168 85),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3946,(R u85 Z1168 85)⟩⟩,⟨⟨Z173,(R u94 Z1540 94),(R u58 (R u57 Z2953 57) 58),Z4078⟩,⟨(R Z669 u69 69),(R u106 Z1755 106),Z3517,(R Z669 u69 69)⟩,⟨(R Z983 u81 81),(R (R Z2059 u100 100) u112 112),Z3854,(R Z983 u81 81)⟩,⟨Z1220,Z2630,(R Z3971 u107 107),Z1220⟩⟩,⟨⟨Z401,Z1562,(R (R (R Z3232 u59 59) u61 61) u64 64),(R Z4125 u107 107)⟩,⟨Z774,(R (R u36 Z1840 36) u44 44),Z3613,Z774⟩,⟨Z1038,Z2325,Z3904,Z1038⟩,⟨(R (R (R Z1309 u25 25) u28 28) u30 30),(R u120 Z2680 120),Z4006,(R (R (R Z1309 u25 25) u28 28) u30 30)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z1393 u123 123),Z2823,(R Z4040 u107 107)⟩,⟨(R u106 Z503 106),Z1598,Z3337,Z4158⟩,⟨Z908,(R u37 Z1913 37),Z3668,Z908⟩,⟨Z1129,Z2390,(R (R Z3931 u76 76) u112 112),Z1129⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1487 85),(R u120 Z2908 120),Z4060⟩,⟨Z555,(R Z1657 u128 128),Z3465,Z555⟩,⟨Z946,(R u101 Z1995 101),Z3776,Z946⟩,⟨Z1182,Z2541,(R Z3952 u112 112),Z1182⟩⟩,⟨⟨Z287,(R u94 Z1544 94),(R u121 Z3132 121),(R Z4086 u112 112)⟩,⟨(R u94 Z705 94),(R u36 Z1770 36),Z3545,(R u94 Z705 94)⟩,⟨Z989,(R u108 (R u106 Z2145 106) 108),Z3874,Z989⟩,⟨(R u120 Z1224 120),(R Z2642 u123 123),Z3979,(R u120 Z1224 120)⟩⟩,⟨⟨Z405,Z1571,(R (R Z3258 u123 123) u128 128),(R Z4131 u107 107)⟩,⟨Z806,(R u37 (R Z1888 u5 5) 37),Z3617,Z806⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2343,Z3910,(R u21 (R Z1059 u5 5) 21)⟩,⟨(R u94 Z1326 94),(R u124 Z2688 124),Z4018,(R u94 Z1326 94)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u124 Z1427 124),(R u120 Z2838 120),Z4044⟩,⟨Z513,Z1606,Z3388,Z4167⟩,⟨Z924,Z1957,Z3721,Z924⟩,⟨(R u21 Z1133 21),Z2401,(R Z3935 u76 76),(R u21 Z1133 21)⟩⟩,⟨⟨Z149,(R u94 Z1529 94),(R u121 Z2939 121),Z4066⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),(R u101 (R u65 Z1692 65) 101),Z3501,(R (R (R Z588 u16 16) u28 28) u44 44)⟩,⟨Z962,(R u101 Z1999 101),Z3791,Z962⟩,⟨Z1199,(R Z2591 u122 122),Z3960,Z1199⟩⟩,⟨⟨(R Z323 u5 5),(R u94 Z1550 94),(R u121 Z3144 121),Z4090⟩,⟨(R Z746 u16 16),Z1785,Z3568,(R Z746 u16 16)⟩,⟨(R Z1013 u28 28),Z2188,Z3883,(R Z1013 u28 28)⟩,⟨Z1229,(R u36 Z2650 36),Z3985,Z1229⟩⟩,⟨⟨(R u65 Z440 65),Z1583,(R Z3263 u123 123),(R Z4135 u112 112)⟩,⟨(R (R Z826 u76 76) u112 112),(R u101 Z1892 101),Z3632,(R (R Z826 u76 76) u112 112)⟩,⟨(R u85 Z1068 85),(R u106 Z2361 106),Z3916,(R u85 Z1068 85)⟩,⟨Z1358,(R u101 (R u85 Z2742 85) 101),(R Z4024 u107 107),Z1358⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
