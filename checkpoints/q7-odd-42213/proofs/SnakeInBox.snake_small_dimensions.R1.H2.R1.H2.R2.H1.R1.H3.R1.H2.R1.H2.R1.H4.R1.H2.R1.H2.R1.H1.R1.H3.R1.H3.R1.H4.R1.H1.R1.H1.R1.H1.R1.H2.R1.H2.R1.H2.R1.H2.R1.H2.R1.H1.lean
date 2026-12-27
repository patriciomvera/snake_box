import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s2743080 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 138549069316126) (lf 155655) (lf 155655)) (lf 1333088032240467976) (lf 1925327) (lf 2056403)) (node (node (lf 112709673787525) (lf 139650862661696) (lf 112709673787525) (lf 112709673787525)) (lf 1450033) (lf 14430134419) (lf 1157564758855778496)) (node (lf 819742003734659206) (lf 1116994424628740264) (lf 53332690001999) (lf 3408193)) (node (lf 123705863954589) (lf 175926223028284) (lf 196819964190758) (lf 3375473))) (node (node (node (lf 4630683653) (lf 17046683683) (lf 4630683653) (lf 4630683653)) (lf 385069) (lf 13758931085) (lf 17249018041)) (node (node (lf 113810124955783) (lf 126458199326806) (lf 113810124955783) (lf 113810124955783)) (lf 106114751766673) (lf 14967038151) (lf 3293455)) (node (lf 102815008776339) (lf 35738221977629) (lf 123710025162911) (lf 3457353)) (node (lf 29139809902597) (lf 565315) (lf 136355080093924) (lf 3375485))) (node (node (node (lf 4764852231) (lf 105565196386356) (lf 4764852231) (lf 4764852231)) (lf 4094009381) (lf 14027448519) (lf 139105000063196)) (node (node (lf 7674638256168252833928) (lf 136354743648356) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 101716973740181) (lf 16846151899) (lf 3178789)) (node (lf 88521223397517) (lf 35738356146207) (lf 53332690051153) (lf 3490135)) (node (lf 1026919682631073957) (lf 5839118407) (lf 7315497005) (lf 117657408552976))) (node (node (node (lf 2751537157) (lf 125356540198966) (lf 2751537157) (lf 2751537157)) (lf 4228243495) (lf 663629) (lf 1153061709118423230)) (node (node (lf 3556941829) (lf 139654889193596) (lf 3556941829) (lf 3556941829)) (lf 855785096552530070) (lf 14832853149) (lf 3260715)) (node (lf 105014166282395) (lf 140200686117023) (lf 59930162274341) (lf 3514795)) (node (lf 96218610196615) (lf 4765294601) (lf 110621361574202983892762670) (lf 125354795368476)))) (node (node (node (node (lf 1106053) (lf 12214255651) (lf 1106053) (lf 1106053)) (lf 128104447402149) (lf 1679437) (lf 1728691)) (node (node (lf 95118293049477) (lf 15033983072) (lf 95118293049477) (lf 95118293049477)) (lf 35737416605737) (lf 1728661) (lf 3252619)) (node (lf 18790645768) (lf 4228358203) (lf 53332689936415) (lf 3522881)) (node (lf 106113677893777) (lf 106115691389089) (lf 128108608413863) (lf 3482023))) (node (node (node (lf 11074084997) (lf 11274838056) (lf 11074084997) (lf 11074084997)) (lf 10994736881380318609442) (lf 8707854109071898083468) (lf 16980599003)) (node (node (lf 44533509398543) (lf 138552827412566) (lf 44533509398543) (lf 44533509398543)) (lf 864788446912544912) (lf 1843415) (lf 3277077)) (node (lf 981886983818403986) (lf 68723839311901) (lf 140202699612375) (lf 3195211)) (node (lf 88255274414891845003001860) (lf 1728707) (lf 893035) (lf 3383707))) (node (node (node (lf 11208302727) (lf 123157382692916) (lf 11208302727) (lf 11208302727)) (lf 11879686309) (lf 14966972615) (lf 210015244632158)) (node (node (lf 10403094675) (lf 15772467302) (lf 10403094675) (lf 10403094675)) (lf 99517749035156) (lf 9224371956933029675162) (lf 3211559)) (node (lf 720662262378037388) (lf 69823216705591) (lf 193520556818512) (lf 3277149)) (node (lf 1368103) (lf 6912794631) (lf 130307497500845) (lf 136349106503696))) (node (node (node (lf 139273) (lf 136351656640566) (lf 139273) (lf 139273)) (lf 7449600047) (lf 663569) (lf 141304359002337)) (node (lf 12147925139) (lf 106115288719541) (lf 15101304989) (lf 3375413)) (node (lf 122606352326807) (lf 105015642808479) (lf 130307766132933) (lf 3424615)) (node (lf 127004935774343) (lf 180324605132808) (lf 140203773255855) (lf 138548935098396)))) (node (node (node (node (lf 1597575) (lf 14362001443) (lf 1597575) (lf 1597575)) (lf 128105521160357) (lf 6241755205) (lf 991285)) (node (node (lf 9961593105863934074886) (lf 16643981379) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 4362477609) (lf 1613973) (lf 3350935)) (node (lf 50029859676187) (lf 12550824091) (lf 69825364418639) (lf 3293509)) (node (lf 1008894837821505680) (lf 141300197695665) (lf 1071984270166999206) (lf 3375481))) (node (node (node (lf 11074183301) (lf 125355600674856) (lf 11074183301) (lf 11074183301)) (lf 1532079) (lf 7449747535) (lf 9372081034554964132026)) (node (node (lf 114908697043081) (lf 15033262176) (lf 114908697043081) (lf 114908697043081)) (lf 12550856883) (lf 16644833494) (lf 3473689)) (node (lf 51131384569883) (lf 95509714816837451367415836) (lf 122609976598687) (lf 3342667)) (node (lf 125905692598437) (lf 6778560517) (lf 1925347) (lf 3539327))) (node (node (node (lf 13355835527) (lf 15772057652) (lf 13355835527) (lf 13355835527)) (lf 15906218149) (lf 14966972559) (lf 1720444884026638398)) (node (node (lf 14161207443) (lf 16643981419) (lf 14161207443) (lf 14161207443)) (lf 20804255799) (lf 68725718605853) (lf 3375401)) (node (lf 990878240020267148) (lf 106115691405495) (lf 15101305041) (lf 3277151)) (node (lf 56628540153895) (lf 127008023109831) (lf 1957999) (lf 10469269532))) (node (node (node (lf 92918464454789) (lf 117660629778496) (lf 92918464454789) (lf 92918464454789)) (lf 16040468655) (lf 123159329751244) (lf 141304358772929)) (node (lf 810733704834072708) (lf 136902151184567) (lf 14832738461) (lf 3359031)) (node (lf 7010483411371519295630) (lf 7084410014100092207262) (lf 1062977070778040516) (lf 3309933)) (node (lf 819750800968704134) (lf 745551) (lf 7449747505) (lf 98966650126366)))) (node (node (node (node (lf 872488965) (lf 876579) (lf 872488965) (lf 872488965)) (lf 8560081976655523119240) (lf 15906513101) (lf 2039929)) (node (node (lf 96217938927759) (lf 17046683715) (lf 96217938927759) (lf 96217938927759)) (lf 97318524493969) (lf 22952001623) (lf 3547567)) (node (lf 102815008792731) (lf 35738222026781) (lf 105785658223678075989245982) (lf 3342663)) (node (lf 319523) (lf 1153027620231119008) (lf 136904835916005) (lf 3506553))) (node (node (node (lf 1006706695) (lf 136350717116456) (lf 1006706695) (lf 1006706695)) (lf 1417261) (lf 5302181903) (lf 141304224653533)) (node (node (lf 7674566190327676371080) (lf 139653010145376) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1482805) (lf 1558297154291458074) (lf 3391773)) (node (lf 51131384569869) (lf 69823350956091) (lf 8265145767599913156766) (lf 3359055)) (node (lf 125906229502117) (lf 125907840311429) (lf 7315693645) (lf 92368640737296))) (node (node (node (lf 7305658333200028598407) (lf 105565330604086) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3288719399) (lf 6510223439) (lf 140204578824415)) (node (node (lf 1946329107) (lf 17046683755) (lf 1946329107) (lf 1946329107)) (lf 105015777091751) (lf 12839492372788972978204) (lf 3522857)) (node (lf 1288081174635470874) (lf 106115691372703) (lf 9445746397716005126304) (lf 3408225)) (node (lf 88858040197222780681601030) (lf 963883583311200390) (lf 8523735119) (lf 105563585773596))) (node (node (node (lf 92368641532036) (lf 12885778496) (lf 92368641532036) (lf 92368641532036)) (lf 12819226767) (lf 1761491) (lf 141303956119745)) (node (lf 100615985488007) (lf 136901614280873) (lf 1826911) (lf 3522871)) (node (lf 8191210140627843072142) (lf 9371810785588483047582) (lf 1062977070777794724) (lf 3260783)) (node (lf 1384489) (lf 1794253) (lf 1657385143260282928) (lf 123155906297886))))) (node (node (node (node (node (lf 286727) (lf 139648580960286) (lf 286727) (lf 286727)) (lf 1333091880732508168) (lf 1794243) (lf 2056371)) (node (node (lf 95118293082253) (lf 14362001475) (lf 95118293082253) (lf 95118293082253)) (lf 35737416622121) (lf 14698569875) (lf 1157563659344150720)) (node (lf 963857191810515078) (lf 1116998273120780456) (lf 69825498701911) (lf 3440961)) (node (lf 106113677910161) (lf 1441187619047702576) (lf 196819494158374) (lf 3408241))) (node (node (node (lf 4630814725) (lf 98967321215016) (lf 4630814725) (lf 4630814725)) (lf 876589) (lf 15906611405) (lf 16712016057)) (node (node (lf 113811198828687) (lf 14362173526) (lf 113811198828687) (lf 113811198828687)) (lf 106114751733905) (lf 14430036119) (lf 3326223)) (node (lf 120407194820755) (lf 68723839311925) (lf 140202833862863) (lf 3490121)) (node (lf 55528894308389) (lf 581699) (lf 128108541542568) (lf 3391869))) (node (node (node (lf 4765048839) (lf 12080144436) (lf 4765048839) (lf 4765048839)) (lf 7315234853) (lf 14966989007) (lf 140754468831452)) (node (node (lf 1204243) (lf 138553766936676) (lf 1204243) (lf 1204243)) (lf 101167217918116) (lf 14967070875) (lf 3227941)) (node (lf 86322065875085) (lf 69823350956079) (lf 1585320401457348688) (lf 3539287)) (node (lf 1026915284316102788) (lf 6912860231) (lf 110016824868412175078228012) (lf 123154966773776))) (node (node (node (lf 73733) (lf 126456051843126) (lf 73733) (lf 73733)) (lf 3154436111) (lf 6510223437) (lf 1153061708313116862)) (node (lf 10182836931262867980292) (lf 828762948696850582) (lf 139103053766813) (lf 3309867)) (node (lf 122606352326811) (lf 105015911309471) (lf 1603340847750348836) (lf 3539297)) (node (lf 127005338443943) (lf 5436383241) (lf 140203773452495) (lf 126454307012636)))) (node (node (node (node (lf 1204357) (lf 12885426211) (lf 1204357) (lf 1204357)) (lf 101716705222823) (lf 5436448837) (lf 137454121795762)) (node (node (lf 112711552966797) (lf 15302418532) (lf 112711552966797) (lf 112711552966797)) (lf 3288703017) (lf 14161584277) (lf 3260675)) (node (lf 2293768) (lf 12819325107) (lf 69825498701855) (lf 3547567)) (node (lf 123705863938193) (lf 141300197744825) (lf 127008828350631) (lf 3506545))) (node (node (node (lf 13221568645) (lf 13087604776) (lf 13221568645) (lf 13221568645)) (lf 1433773) (lf 1695823) (lf 16980598971)) (node (node (lf 10035389090457605750792) (lf 139652339056726) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 12282405043) (lf 2040023) (lf 3375385)) (node (lf 981886983952621714) (lf 33538661785629) (lf 122610245099679) (lf 3244363)) (node (lf 88255274414894044026257412) (lf 1859779) (lf 909419) (lf 3441023))) (node (node (node (lf 13355786375) (lf 125356405981236) (lf 13355786375) (lf 13355786375)) (lf 11879686285) (lf 16040714439) (lf 210015244632126)) (node (node (lf 14161191059) (lf 136354877866086) (lf 14161191059) (lf 14161191059)) (lf 101167217803412) (lf 1810525) (lf 3227943)) (node (lf 8117288054694580748428) (lf 69823216705567) (lf 193520556802128) (lf 3293533)) (node (lf 30239724216359) (lf 56630687948871) (lf 139104127393965) (lf 138548129792016))) (node (node (node (lf 2751602697) (lf 138550679928886) (lf 2751602697) (lf 2751602697)) (lf 11879702695) (lf 6510223377) (lf 141304359002305)) (node (lf 10537312389) (lf 101717107974313) (lf 139103322218701) (lf 3391797)) (node (lf 105014032031895) (lf 140200551833775) (lf 130307766132901) (lf 3457383)) (node (lf 127005875364007) (lf 180325276237832) (lf 1076488969238724782) (lf 139648446742556)))) (node (node (node (node (lf 1597587) (lf 15033172003) (lf 1597587) (lf 1597587)) (lf 128104447385737) (lf 7315497029) (lf 1024101)) (node (node (lf 9961593105864873598982) (lf 16644595832) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 3288670225) (lf 120960373522580) (lf 3449251)) (node (lf 50029725442067) (lf 16845856923) (lf 52232641437727) (lf 3342661)) (node (lf 1008911880453079196) (lf 141300197695649) (lf 1044962122311188646) (lf 3424633))) (node (node (node (lf 13221798021) (lf 126455112319016) (lf 13221798021) (lf 13221798021)) (lf 1925295) (lf 5436465167) (lf 2072701)) (node (node (lf 114910844559501) (lf 15772418144) (lf 114910844559501) (lf 114910844559501)) (lf 12282388627) (lf 1794139) (lf 3490073)) (node (lf 33537050976269) (lf 1564735) (lf 140202699579551) (lf 3391821)) (node (lf 99517145063557) (lf 11953940561512599404548) (lf 2056427) (lf 85771570872336))) (node (node (node (lf 11208417415) (lf 136351522422836) (lf 11208417415) (lf 11208417415)) (lf 15906218125) (lf 16040714383) (lf 141304358985919)) (node (node (lf 12013756563) (lf 16644923512) (lf 12013756563) (lf 12013756563)) (lf 20804198438) (lf 68725987057741) (lf 3424553)) (node (lf 990879889489035404) (lf 106115691405471) (lf 15101304993) (lf 3293535)) (node (lf 56627600613383) (lf 118211393151111) (lf 8523735143) (lf 92369446043676))) (node (node (node (lf 79174032212100) (lf 123158187999296) (lf 79174032212100) (lf 79174032212100)) (lf 12819226791) (lf 114912791199888) (lf 141304224751841)) (node (lf 100615985488019) (lf 136901614297257) (lf 16980353181) (lf 3424567)) (node (lf 8191075032088930599054) (lf 9371810785588751548590) (lf 1062977070778040484) (lf 3342701)) (node (lf 1035923583082487942) (lf 12175328519692063703106) (lf 202317522370640) (lf 100066161770526)))) (node (node (node (node (lf 1409359877) (lf 1925155) (lf 1409359877) (lf 1409359877)) (lf 8560118005452542083208) (lf 14027432077) (lf 3080313)) (node (node (lf 113810124972175) (lf 17047249022) (lf 113810124972175) (lf 113810124972175)) (lf 106114751783057) (lf 22951944262) (lf 3383707)) (node (lf 120407194837147) (lf 68723839311931) (lf 140202833862875) (lf 3375433)) (node (lf 1351717) (lf 1153027620231053472) (lf 128108608659625) (lf 3539321))) (node (node (node (lf 2617319431) (lf 138549740404776) (lf 2617319431) (lf 2617319431)) (lf 3288703013) (lf 7449862223) (lf 1153060609606910172)) (node (node (lf 7674638247921714299016) (lf 126459138850916) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 33538661720085) (lf 14967087323) (lf 3522845)) (node (lf 10478020865789331144716) (lf 35738356211759) (lf 9371954918371161129118) (lf 3359063)) (node (lf 125905692565637) (lf 15369543813) (lf 7315693613) (lf 98965710602256))) (node (node (node (lf 1122313) (lf 13087719478) (lf 1122313) (lf 1122313)) (lf 4228259887) (lf 663631) (lf 140204578824383)) (node (node (lf 3556941843) (lf 17047576702) (lf 3556941843) (lf 3556941843)) (lf 105015777091735) (lf 15101305051) (lf 3162411)) (node (lf 1288081174635470862) (lf 140200686117047) (lf 15504023779) (lf 3440993)) (node (lf 88859811084653856798556166) (lf 1035941177349128326) (lf 8523735087) (lf 13087506460))) (node (node (node (lf 9887652997286160605188) (lf 15772155968) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 16040583343) (lf 1794259) (lf 1157564759124410592)) (node (lf 118208171532423) (lf 136902151184553) (lf 53332690034775) (lf 3277117)) (node (lf 8191210140077751713934) (lf 1581121) (lf 1892455) (lf 3285391)) (node (lf 26940786663433) (lf 1925325) (lf 202317522141232) (lf 125354929586206))))) (node (node (node (node (node (lf 286739) (lf 11274616867) (lf 286739) (lf 286739)) (lf 1333091880732491784) (lf 1925339) (lf 1859795)) (node (node (lf 112710479126669) (lf 14362894422) (lf 112710479126669) (lf 112710479126669)) (lf 3288719401) (lf 1810643) (lf 3195139)) (node (lf 18790645768) (lf 1116998273120764072) (lf 53332690001951) (lf 3473729)) (node (lf 123705863954577) (lf 175926223028272) (lf 1612349146650951718) (lf 3441009))) (node (node (node (lf 9463472261) (lf 100066832859176) (lf 9463472261) (lf 9463472261)) (lf 385059) (lf 14832738445) (lf 140754200363192)) (node (node (lf 927837191354310790) (lf 15772336214) (lf 927837191354310790) (lf 927837191354310790)) (lf 864788446912544936) (lf 122609976533143) (lf 3457297)) (node (lf 981871590655615122) (lf 35738221912093) (lf 123710025097375) (lf 3539273)) (node (lf 88253503491431971867082756) (lf 1614019) (lf 136355080093864) (lf 3416479))) (node (node (node (lf 9597689991) (lf 13087703092) (lf 9597689991) (lf 9597689991)) (lf 7315365933) (lf 16040730831) (lf 2089087)) (node (node (lf 1812111379) (lf 139653278580836) (lf 1812111379) (lf 1812111379)) (lf 101167217918100) (lf 14698569883) (lf 3309861)) (node (lf 121506572230797) (lf 69823350956063) (lf 1585320401457348688) (lf 3359067)) (node (lf 1026919682362613892) (lf 6912925767) (lf 139104127590605) (lf 125353990062096))) (node (node (node (lf 2751537157) (lf 12214689846) (lf 2751537157) (lf 2751537157)) (lf 7449468967) (lf 794705) (lf 1148555359906676926)) (node (lf 99516339626131) (lf 855785096552431766) (lf 15101305037) (lf 3326251)) (node (lf 88521357582479) (lf 140200551866551) (lf 130307497681093) (lf 3391845)) (node (lf 100616656707719) (lf 180325276237892) (lf 140203773452463) (lf 10469859356)))) (node (node (node (node (lf 1597573) (lf 548899) (lf 1597573) (lf 1597573)) (lf 101716168335497) (lf 6241787981) (lf 1024121)) (node (node (lf 918828891648401540) (lf 15435874371) (lf 918828891648401540) (lf 918828891648401540)) (lf 4362477613) (lf 1810629) (lf 3293443)) (node (lf 18790645768) (lf 12819325083) (lf 69825364451415) (lf 3178821)) (node (lf 123708011454621) (lf 141300197744817) (lf 131407143297191) (lf 3539313))) (node (node (node (lf 11074117765) (lf 117659019165736) (lf 11074117765) (lf 11074117765)) (lf 1532077) (lf 5436465223) (lf 17114816731)) (node (node (lf 10035389090457605734408) (lf 125359358771296) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 12550840499) (lf 16711950551) (lf 3408153)) (node (lf 1286173) (lf 68723570810909) (lf 140202699612319) (lf 3260747)) (node (lf 99517413531813) (lf 1613893) (lf 1941739) (lf 3473791))) (node (node (node (lf 10134610055) (lf 126455917625396) (lf 10134610055) (lf 10134610055)) (lf 15906250925) (lf 13893165199) (lf 210015244501054)) (node (node (lf 10403111059) (lf 138553901154406) (lf 10403111059) (lf 10403111059)) (lf 1499191) (lf 68725987057755) (lf 3309863)) (node (lf 990879889489084564) (lf 69823216672815) (lf 17248821471) (lf 3342685)) (node (lf 56628003282983) (lf 56630687883271) (lf 1067481769849749676) (lf 139647641436176))) (node (node (node (lf 335881) (lf 139650191573046) (lf 335881) (lf 335881)) (lf 12819243183) (lf 123709085573265) (lf 141304358969569)) (node (lf 12147990677) (lf 136901614297269) (lf 139103322218653) (lf 3506485)) (node (lf 122606218076311) (lf 140200551833759) (lf 128108474179749) (lf 3506535)) (node (lf 127005338427527) (lf 180325276221448) (lf 1144045712696787118) (lf 10603487262)))) (node (node (node (node (lf 106662426886276) (lf 15301640227) (lf 106662426886276) (lf 106662426886276)) (lf 6789194545579406164104) (lf 7315628109) (lf 1024053)) (node (node (lf 87420906365063) (lf 16912449603) (lf 87420906365063) (lf 87420906365063)) (lf 4362477585) (lf 1761367) (lf 3482023)) (node (lf 10404369013426366930962) (lf 1126004372998078618) (lf 69825364418591) (lf 3227975)) (node (lf 1008911880453062800) (lf 869299194036617376) (lf 1071984270166769830) (lf 3449251))) (node (node (node (lf 7231862348606289805445) (lf 11275165736) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1925307) (lf 6375989319) (lf 68726792364093)) (node (node (lf 97317584773257) (lf 136354475212896) (lf 97317584773257) (lf 97317584773257)) (lf 12550824083) (lf 6376104027) (lf 3522841)) (node (lf 51129237020685) (lf 35738356244535) (lf 140202699514015) (lf 3457357)) (node (lf 125906229469349) (lf 15369609413) (lf 1941613) (lf 86871082516496))) (node (node (node (lf 13355901063) (lf 138550545711156) (lf 13355901063) (lf 13355901063)) (lf 1062946280693858444) (lf 8781650092566125265038) (lf 141304358887647)) (node (node (lf 7748434236364146507923) (lf 16912449643) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 170428463505446) (lf 53332555702301) (lf 3457321)) (node (lf 1302559) (lf 140200686117051) (lf 17248821457) (lf 3318163)) (node (lf 56628540203047) (lf 127007486173319) (lf 7449927759) (lf 98966515908636))) (node (node (node (lf 92368171745412) (lf 125357211287616) (lf 92368171745412) (lf 92368171745412)) (lf 11745419407) (lf 123159329751184) (lf 141304224751809)) (node (lf 118208171532435) (lf 106115288703145) (lf 139103053652125) (lf 3473719)) (node (lf 8191210140627843104918) (lf 9371810785588751548574) (lf 1044961022799544484) (lf 3162479)) (node (lf 1035927981128999046) (lf 1695949) (lf 202317522370608) (lf 105563719991326)))) (node (node (node (node (lf 4630585349) (lf 16643981347) (lf 4630585349) (lf 4630585349)) (lf 8560118009301034123400) (lf 14832738501) (lf 17249018089)) (node (node (lf 113811198713999) (lf 123159664394326) (lf 113811198713999) (lf 113811198713999)) (lf 106114751766697) (lf 188022797295686) (lf 3293453)) (node (lf 120407060603027) (lf 33539064504349) (lf 123710025195679) (lf 3408201)) (node (lf 29140078370853) (lf 9445602264933327044768) (lf 136904835915945) (lf 3187075))) (node (node (node (lf 4764803079) (lf 139649252048936) (lf 4764803079) (lf 4764803079)) (lf 4094042157) (lf 7449731087) (lf 140754468946156)) (node (node (lf 7674638256168252850316) (lf 15301697636) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1387141674136010772) (lf 16846135515) (lf 3490079)) (node (lf 10478164998020038557708) (lf 35738356211743) (lf 9371950412022486253726) (lf 3424599)) (node (lf 125906229436549) (lf 1026932878448541828) (lf 8389501005) (lf 100065222246416))) (node (node (node (lf 2751537159) (lf 117659958689846) (lf 2751537159) (lf 2751537159)) (lf 3288719375) (lf 6510223439) (lf 1153061709118554334)) (node (node (lf 1946329093) (lf 138555109113976) (lf 1946329093) (lf 1946329093)) (lf 101717107859607) (lf 139103322218715) (lf 3195179)) (node (lf 88521357615255) (lf 106115691307167) (lf 1053968771944571074) (lf 3473761)) (node (lf 88859811120685952352403462) (lf 1035945575395639430) (lf 69826438291503) (lf 117658213859356))) (node (node (node (lf 86321394720901) (lf 136352327729216) (lf 86321394720901) (lf 86321394720901)) (lf 16040452239) (lf 1728659) (lf 1157564759124410560)) (node (lf 118209782210711) (lf 864792845495992488) (lf 69825498701915) (lf 3350935)) (node (lf 88521357631633) (lf 35738356260913) (lf 61029808136231) (lf 3309935)) (node (lf 10920688686960707141640) (lf 1695939) (lf 202317387923504) (lf 126454441230366))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 12080021539) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 101716168335525) (lf 1053962173398220994) (lf 1859763)) (node (node (lf 112711552868493) (lf 15033172035) (lf 112711552868493) (lf 112711552868493)) (lf 4362477615) (lf 1728709) (lf 3227907)) (node (lf 2293780) (lf 1531963) (lf 69825498701903) (lf 3506497)) (node (lf 123708011454623) (lf 175926223011888) (lf 131407277777063) (lf 3457393))) (node (node (node (lf 10000343173) (lf 105564391079976) (lf 10000343173) (lf 10000343173)) (lf 483363) (lf 15906480269) (lf 17114833147)) (node (node (lf 1187857) (lf 136353804124246) (lf 1187857) (lf 1187857)) (lf 797232803100295312) (lf 999917328870719638) (lf 3522833)) (node (lf 981886983952629915) (lf 68723839311917) (lf 140202833862815) (lf 3162443)) (node (lf 88255274378863047984037892) (lf 1630403) (lf 136355080077480) (lf 3359103))) (node (node (node (lf 10134560903) (lf 117659824472116) (lf 10134560903) (lf 10134560903)) (lf 90673421238059478307602444) (lf 14027448463) (lf 69826438225983)) (node (node (lf 10134659219) (lf 15435915366) (lf 10134659219) (lf 10134659219)) (lf 828761849185206420) (lf 16846119067) (lf 3326245)) (node (lf 88521223348365) (lf 34638576148511) (lf 193520556818524) (lf 3178845)) (node (lf 1026919682631049348) (lf 5839052807) (lf 139104127590573) (lf 126453501706256))) (node (node (node (lf 2751602697) (lf 15772074038) (lf 2751602697) (lf 2751602697)) (lf 4228243471) (lf 6510223377) (lf 141304359002361)) (node (lf 10537312403) (lf 855784546461073558) (lf 16980386013) (lf 3391789)) (node (lf 105014166282391) (lf 140200551866527) (lf 125909316706469) (lf 3359079)) (node (lf 127005875314855) (lf 1477224662940811272) (lf 131407143362735) (lf 136349911810076)))) (node (node (node (node (lf 1204359) (lf 1597475) (lf 1204359) (lf 1204359)) (lf 128104984289445) (lf 5436448781) (lf 991333)) (node (node (lf 918828892453707908) (lf 15436636262) (lf 918828892453707908) (lf 918828892453707908)) (lf 35737416572945) (lf 1810581) (lf 3326211)) (node (lf 1269787) (lf 16845889723) (lf 52232909938719) (lf 3227973)) (node (lf 123708011454609) (lf 141300197744801) (lf 1071984270166999238) (lf 3252619))) (node (node (node (lf 13221601413) (lf 123156577386536) (lf 13221601413) (lf 13221601413)) (lf 1925293) (lf 6376005711) (lf 17114816699)) (node (node (lf 97316510998665) (lf 126458870415456) (lf 97316510998665) (lf 97316510998665)) (lf 12148170899) (lf 2040033) (lf 3424537)) (node (lf 15944730714125) (lf 68723570745373) (lf 140202699579599) (lf 3293515)) (node (lf 95119098552453) (lf 6778626117) (lf 1958123) (lf 3506559))) (node (node (node (lf 11208351879) (lf 12080472116) (lf 11208351879) (lf 11208351879)) (lf 11611185293) (lf 16040845519) (lf 1720444884026638398)) (node (node (lf 12013723795) (lf 139653412798566) (lf 12013723795) (lf 12013723795)) (lf 170428463505446) (lf 53332555816989) (lf 3326247)) (node (lf 990879889489084556) (lf 69823216672799) (lf 15101321377) (lf 3211615)) (node (lf 30239321546759) (lf 98531217821735768159698950) (lf 1135037413930401964) (lf 86871887822876))) (node (node (node (lf 92918464454791) (lf 13087801408) (lf 92918464454791) (lf 92918464454791)) (lf 11879702671) (lf 123709085556881) (lf 141304358969537)) (node (lf 12147925125) (lf 106115288719529) (lf 16980353229) (lf 3522869)) (node (lf 105014031999119) (lf 140200551768223) (lf 130307497435301) (lf 3539303)) (node (lf 127005875298439) (lf 647245) (lf 7449976881) (lf 92369580261406)))) (node (node (node (node (lf 1089541) (lf 15435874339) (lf 1089541) (lf 1089541)) (lf 8560118009301034123428) (lf 100344827939109294114897932) (lf 827445)) (node (node (lf 113809185431687) (lf 16913031292) (lf 113809185431687) (lf 113809185431687)) (lf 106114751783081) (lf 188022797295686) (lf 3514795)) (node (lf 87421711769747) (lf 35738222026805) (lf 105785658228184424664121374) (lf 3293511)) (node (lf 303139) (lf 1153027620231119024) (lf 1071983720075411622) (lf 3473785))) (node (node (node (lf 1105927) (lf 15771959336) (lf 1105927) (lf 1105927)) (lf 128655344124076) (lf 7449731143) (lf 1711436585126035516)) (node (node (lf 6493974569610265067656) (lf 138553498501216) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 837769598330101906) (lf 6241869851) (lf 3277083)) (node (lf 51131384569877) (lf 35738356244511) (lf 9371954918371161194702) (lf 3490125)) (node (lf 125905424130181) (lf 13758931077) (lf 8389501029) (lf 9663963152))) (node (node (node (lf 13356032135) (lf 139650057355316) (lf 13356032135) (lf 13356032135)) (lf 1433647) (lf 1712209) (lf 141304358887615)) (node (node (lf 1220629) (lf 16913358972) (lf 1220629) (lf 1220629)) (lf 170428463505446) (lf 68725987057693) (lf 3506473)) (node (lf 1288081172555055118) (lf 106115691372719) (lf 17248821409) (lf 3375457)) (node (lf 56628540137479) (lf 127008023044231) (lf 7449927727) (lf 100066027552796))) (node (node (node (lf 92368641532038) (lf 126456722931776) (lf 92368641532038) (lf 92368641532038)) (lf 16040452263) (lf 123159329734800) (lf 141304224555201)) (node (lf 118209782145171) (lf 136902151184565) (lf 9298167940976811278492) (lf 3506487)) (node (lf 8191210140627843104910) (lf 9371810785588751483038) (lf 1062975421309026468) (lf 3211631)) (node (lf 1035927981531652230) (lf 1679555) (lf 1657385143260282928) (lf 117658348077086)))) (node (node (node (node (lf 2483200005) (lf 16912449571) (lf 2483200005) (lf 2483200005)) (lf 8560118009301034107016) (lf 15906480325) (lf 141303956185273)) (node (node (lf 96217938911367) (lf 125358687682646) (lf 96217938911367) (lf 96217938911367)) (lf 97318390276241) (lf 188022797295686) (lf 3211535)) (node (lf 120409073885339) (lf 35738221977645) (lf 140202833862871) (lf 3424585)) (node (lf 55528357437477) (lf 1153027619828400288) (lf 136904835899561) (lf 3219847))) (node (node (node (lf 2617368583) (lf 100067638165556) (lf 2617368583) (lf 2617368583)) (lf 7315267629) (lf 100949364644900102929432590) (lf 140754468946140)) (node (node (lf 7674638256168252850312) (lf 15772450916) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 101716973740197) (lf 14832853147) (lf 3522847)) (node (lf 88521223397525) (lf 69823350956087) (lf 1843297) (lf 3473751)) (node (lf 810742502202318980) (lf 1630279) (lf 8389500973) (lf 105562780467216))) (node (node (node (lf 73735) (lf 123157516910646) (lf 73735) (lf 73735)) (lf 7449485359) (lf 6510223437) (lf 1153061709118554302)) (node (node (lf 3557007381) (lf 139654620758136) (lf 3557007381) (lf 3557007381)) (lf 855785096552530086) (lf 16980353243) (lf 3244331)) (node (lf 88521357615247) (lf 140200686117039) (lf 1876069) (lf 3490145)) (node (lf 100617059377319) (lf 5436399685) (lf 69826438094895) (lf 123155772080156))) (node (node (node (lf 95117487743109) (lf 138551351017536) (lf 95117487743109) (lf 95117487743109)) (lf 8781505959783715618958) (lf 14698602707) (lf 1157564759124213952)) (node (lf 118209782145159) (lf 1116998273120780468) (lf 53332690034719) (lf 3375425)) (node (lf 106113677910173) (lf 1441187619047702576) (lf 196819964190790) (lf 3342703)) (node (lf 1333091880732508196) (lf 1794255) (lf 2056419) (lf 136350046027806))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x125a471c33d0701 0x13cc3f348e5878a 0x14e2473c3210c82 0x1e543ad48e988f6) (w 0xaac17048eb8d5e 0x23be1a7864c91db 0xd7e1aa835f046d 0x14940bc805508a9)) (q (w 0x8c413682710256 0x1d963d2876491e3 0x1a6c479c73b0939 0x23de08586ab11eb) (w 0x108404648f98a0a 0x23f6282849c91f7 0x160a47fc7a90e75 0x1a5639f86950ed6))) (q (q (w 0x1ea43784901893a 0xb44482c6ab1207 0x23ba484c107120f 0x1e943d1490b8a16) (w 0x1a486c7590f47 0x1642030c05d00c2 0x174c325490f8c0e 0x244e47f86aa9223)) (q (w 0x245e08589158932 0x1cf434987ab0c99 0x246e313863a9233 0x246a48ec7a90f4d) (w 0x19cc439491f8cce 0x19e443f49218cea 0x8da491c921116e 0x1ae21a9c35306ba)))) (q (q (q (w 0x19ac31f46b98f4a 0x61c43e49258c4e 0x21fa493c8b50ffe 0x2202494c66f0cce) (w 0x24ae49488e10cea 0x18fa496c79f0e51 0x1ea43ab492f8c4e 0x1524499c7a71263)) (q (w 0x24de334892e926b 0x237446f866b10f9 0x1e2439f49399256 0xdb4172493b8ed6) (w 0x24fe1b682e0927b 0x164a4a0c9310e75 0x1d843af494383ce 0x15244a2c7070ebf))) (q (q (w 0x252634b87ae928f 0x8da4a5c6270c79 0x25360d681b5117e 0x1bfa4a7c33f0c99) (w 0x240c37f49518f52 0x25561c282cf12a7 0x19024abc29d046d 0x1e024acc4cb0b6a)) (q (w 0x25763b3895b8f52 0x15224afc6030c79 0x1d5439749618eae 0x258e11483f30dc6) (w 0x3a44b2c2af0589 0x25a6074801492cf 0x1b924b5c439092d 0xb82372c2290d22))))) (q (q (q (q (w 0x18ac11b496d8566 0x25c6199838492df 0xe124b9c2ab0589 0x8da4bac549128a) (w 0x1e9437549778492 0x224e449801492f3 0x16524bdc1170029 0xd9411b497d83ce)) (q (w 0x25464a887a686cb 0x199c312497f870a 0x260e17c86249303 0x1e4a4c2c5b50c85) (w 0x1d9a3c9c7030f2a 0x18a426449878f52 0x1b8e37182289313 0x1e9a4c5c4e7126d))) (q (q (w 0x7a410e47a792b6 0x120c08e84c892b7 0x1a6c3b3857e823b 0x26364a889108907) (w 0x263e34d873b0931 0x264e2a489918eae 0x254c1c049958a06 0x1a6c37882d2932f)) (q (w 0x25a607789689333 0xc84454867510e1 0xcfc4aa432d865a 0x267619f82ce9337) (w 0x267e139826b0729 0x265e19f8997059d 0xe1c36987950e05 0x268e20f85ce9343)))) (q (q (q (w 0x112429bc4c30a6d 0x1d0a4d2c17902e2 0x269e37c849f0d32 0x26a619f8503059e) (w 0x1eac39ec7950e79 0xe124d6c4971357 0x1e5438f49af868a 0xfac4d9c75b1363)) (q (w 0x19724dbc549136b 0x1e5437949b98c4e 0xb3c4ddc7ab0de7 0x23d44b049bd8c9a) (w 0x26fe28183bf11eb 0x26fa4e0c46512c1 0x140c47949bf88ca 0x15d412885ce91e7))) (q (q (w 0x124416549c38ae2 0x271e0da89c58aea 0x1e144e4c7950da5 0x273626584929397) (w 0x270a498c9310de1 0xaac16349cf8776 0x46c27184c893a3 0x275619f838493a7)) (q (w 0x19324ebc5c50ae5 0x142c2a489d99266 0x1a3e348868e93b7 0x268a348c2af01a9) (w 0x15cc10f8575049a 0x182a4d1c2f9036a 0x1d843a049dd8562 0x25924efc6f70e83)))))) (q (q (q (q (q (w 0xccc326496581ca 0x278e158823693c3 0x2796285834f1379 0xe024f3c4650a91) (w 0x11942a549e9928a 0x27b64a0854693d7 0x128433149ef91fa 0xbe430a884693e3)) (q (w 0x198c13982d903e2 0x12ac31283d90892 0x2ea4f9c057074e 0xca43dd87d50106) (w 0x1bfc085838100d2 0xb54378869b0d56 0x21024fac615107e 0x82c10689f50c2a))) (q (q (w 0xd8411b81f105f2 0x18bc199827305b2 0x1104224865d0cc6 0xe9c1ec8401089a) (w 0x27cc24a80570392 0x5f405f49f58c4a 0x16242c689f493ef 0x1124316853893eb)) (q (w 0x23a24fcc6630cbe 0xc2c32e860b0892 0x7c417d8371061e 0x18944fc827305b2) (w 0x14fc4f9849513ea 0x162c2c6858900ae 0x23a631782368617 0x211c4388323132d)))) (q (q (q (w 0x21740f882f905f6 0x268410149f38392 0x211c03682910646 0xbc4176882d10e2) (w 0x26860e489f303ce 0xbdc44f81a3108d 0xa440cd88710ae6 0x1a5c36b82030402)) (q (w 0x1b423283eb0e46 0x8ac0f1882d0b9e 0x22941ec83f51342 0x7241df83a71156) (w 0x1624319858b00ae 0x119403689b68b17 0x277c1694697877e 0x20924f9c49d1343))) (q (q (w 0x140c4f989f58d2e 0x1a6439249f9877e 0x119403686f907d6 0x20f443689fb85a6) (w 0x1a5a4fcc3bf13f2 0x140c4f949fd8a06 0x72417889f893ff 0x1a5e34b88269403)) (q (w 0xefc34b89a913e9 0x23d234bc5030392 0x26fc2c549f588ca 0x28163b087229407) (w 0x80c1f58a078dae 0x1b4504c29108ca 0x280c41e88811417 0x162c0e483bf1402))))) (q (q (q (q (w 0x26a430a883e9403 0x280c4f988589407 0x27dc3f54a038a06 0x41c03480df0f9a) (w 0x200c34d86ab0216 0x141422684410de2 0x215c4f983d905a6 0x82c1068a0310da)) (q (w 0x28040f382f905f6 0x7241df83a70b16 0x1a6435a458b80ae 0x162a4f9c10d0d6b) (w 0xe7a185c30b0956 0x11ac2a4458b82fe 0x162418586249403 0x1a2434380068617))) (q (q (w 0x9cc13583969407 0x9cc135839a941b 0x284608c8174941f 0x151a509c0670215) (w 0x1a4e34984f90eb6 0xb8250ac0d70589 0xb0a50bc1eb13c6 0xaac4284a198556)) (q (w 0x1b6634c86d89437 0x5237cc6990df1 0x78c11b4a1d855e 0x288623283ea943f) (w 0x1a643774a2380da 0x289617689d08ddf 0x2102513c9b30a95 0xf92514c06d1412)))) (q (q (q (w 0x1b7c1144a2b88ca 0x1cae39583f28dbf 0xb2c16281b31439 0x1e1e3c48786943b) (w 0x152c2fe8a2d8eba 0x230c33388c4945f 0x28ce08d84c89463 0x1ab251ac62d0a5a)) (q (w 0x1e32375c6eb0f4a 0x1a6638485fd0d32 0x1d251bc0310589 0xbec3124a398052) (w 0x1e243904a3b8cea 0xada51ec6b10e43 0x28f40864a3f81a6 0x1a6c378899c9483))) (q (q (w 0x28624cec5490eae 0x1a43dc4a4385da 0x29045104a4580da 0x23ac2a54a4780da) (w 0x1a1c0304a49821a 0xbb447640618d12 0x1a262e385728d0f 0x1b52482c9050215)) (q (w 0x292e35886d58f12 0x27ba526c9a10935 0x16cc47449ef8a0a 0x1b4c349866491d3) (w 0xa3c4cd81fd1156 0x27943fb469380ce 0x19bc4cf88ab02fe 0x2ec3e0869310e2))))))) (q (q (q (q (q (q (w 0xabc0cd8015005a 0x72416282cb0c06 0x1a4e135827304ea 0x1aba369c1830729) (w 0x267e38186af8f2a 0x293e1c289e5820e 0xb52528c05b0215 0x189c32f4a53867a)) (q (w 0x295e19982d494ab 0x296643882f110b9 0x2204255869710e1 0x29761d383d894b7) (w 0xf4452fca0b1059 0x12ac52e4a61877e 0x15c0e48a6114c7 0x299e505883c94cb))) (q (q (w 0x1a5e0e483bf0d2e 0x7ac52a8a5b14ca 0x29962c6827303c6 0x384534c0630219) (w 0x29b628189f494d7 0x7241df89bf14cd 0x29940f882d914aa 0x16342c4862500ae)) (q (w 0x29be23289b6937f 0x2204538c06d0a06 0x29541df89bf104e 0x15c53281f105b2) (w 0x26fe2c685890c4a 0x26e45368a4d10d9 0xefc1d383d90892 0x7244df81e7092a)))) (q (q (q (w 0x1fda4dfc58d00ae 0x142c3e087dd13ee 0x265c4ce82950642 0x11944dc88ab1336) (w 0x211c22684410892 0x12ac4388a5d10ba 0x26fc2c680570392 0x83410582f903ce)) (q (w 0x2972105c5890c4a 0x82c255887114c2 0x82e02b81c9137e 0x27e441689fb10b9) (w 0x9cc52a83bf0956 0x82c51d82f103e2 0x162402b81c90c4a 0x294405f420b8b1a))) (q (q (w 0x1f743e086ab02fa 0xcb414082950d36 0xb3c4cb899b0de2 0x1fdc2268441067e) (w 0x21c41ec884710ba 0x140c02b81c9074e 0x83633a84ab0a16 0x12ac196ca5f10e1)) (q (w 0xefc281820d03ce 0x23ca106c6750392 0x1a6e2a487570d36 0x265e1df88f388ca) (w 0x26fe041817d02a5 0xefc25589970659 0x82c10686750392 0x185c430499783ce))))) (q (q (q (q (w 0x21d24fcc83f13ef 0x23cc42e49fb8c2e 0x11944ce48f3877e 0x27fc43848f391e6) (w 0x265c25588f310b2 0x19d40e483bf041a 0x12ac455420d8416 0x12ac52688aa91e7)) (q (w 0x199c0e483bf10da 0x299a4cbc20b041a 0x834495899703ce 0x199c31981c9077e) (w 0xbe450e420d8416 0xefc4958a67132f 0x25a433386330392 0x7c24cec3a700ae))) (q (q (w 0x140c34d49ff92e6 0x298c23283d1065a 0x265c02b81c9077e 0x19d41068969133a) (w 0x82e02b83a70416 0xe9c02b8969132d 0xcb602b89fe841b 0x27b234dc7570a8d)) (q (w 0x140c249849d0996 0x199400a883d0066 0xb2c3018609055e 0x11241968273058a) (w 0xefc255882d07b2 0xe9c02b89690b1a 0x20ec1858621041a 0x15d2196c20b041a)))) (q (q (q (w 0x1cec24d49978776 0x2676036810a8e77 0x1a5c53049ed8d56 0x724310866314b6) (w 0xe9c1ec84490b1a 0x199433f469780ae 0x1a5c31282c50c06 0x8344b4858d0b12)) (q (w 0x7ac139853f0416 0xe9c25583d90892 0x27f4401469780ae 0x21724f7c3bf13de) (w 0x13dc0bf89ef0d26 0x5401984930996 0x19bc30482af1472 0xe5450682c50596))) (q (q (w 0xffc220869705ee 0x7ac25583d907ea 0x25a42c6827304d6 0x82c10683a700ae) (w 0x42a196c32d0a7e 0x1a5e1c38693933e 0xbb44b949ef80da 0x83419681f113fb)) (q (w 0xcb602b83a712d2 0x21aa50ec36d0cc9 0x45c0a64a398c2a 0x294604180bc9477) (w 0x22a252dc20b1471 0xefc30a84ab149a 0x296e52d820b0392 0x54c0a6807d12f5)))))) (q (q (q (q (q (w 0x42a4bdc491091a 0x141447a4a3d947a 0x298606d810694bf 0x20ec2558a711151) (w 0x82c1df86151256 0x282a532ca5b03ce 0x20ec53281c9077e 0x299e1058a5b03ce)) (q (w 0x299a539c6171185 0x142c3264a678c2a 0x20b4281883c94eb 0x11f4159860a94ef) (w 0x39c08b80d494f3 0x29f623e82b314f7 0xdec5338a291045 0x28a619683bf0392))) (q (q (w 0x208c3378a7110ad 0x28a453288471082 0x28a61e8832d077e 0x211c3378a6d10ad) (w 0x8dc1b3866494cb 0x5f405c808311d2 0x141426b87f10faa 0x1eec23288f50a96)) (q (w 0x42c42b805b00d2 0x1d5c53288411352 0x20fc39d87a90d56 0x78c52d884710aa) (w 0xefc0e48a2903ce 0x1004196820b0b1a 0xf4422684410892 0x20ec505887e865b)))) (q (q (q (w 0x21aa4d4c2f305e2 0x26a445481c9149a 0xf44196830b0c4a 0x82c2c483bf0392) (w 0xc2e4f987628417 0x82c531432d81ae 0x184c425420b80ae 0x2dc20d84709353)) (q (w 0x1ea436849f3817e 0x532378c6f11417 0xc443054a298236 0x24b43a74a5b8626) (w 0x126a496c51907e6 0x298a16bc2d713be 0x9cc33189df8892 0x2122532c05703e2))) (q (q (w 0x29b62578a678c2a 0x29b4538c4af116d 0x197253fc62714db 0x260c02b8a7f13be) (w 0x16242c6820b14ca 0x198c22483d893bf 0xe9c4ef82d913e2 0x1624312858d00ae)) (q (w 0xf6625788b885b3 0x189216cc20b05b2 0x185447049df85da 0x299645c867313e3) (w 0xf6253fc41f0ae5 0x272c10143d98416 0x1cee3d4873a9503 0xa4403682030da2))))) (q (q (q (q (w 0xf4444e866f10e6 0x19b410581c9077e 0xe1a541c2d907b2 0x2a0c5314a8593ca) (w 0xca41c34a6380ae 0x22dc1068a669507 0x19b4531882f0cce 0x83610582d907b2)) (q (w 0xb6628a83450c99 0x80c1ecca4b0219 0x1b41014a6380da 0x180c12482c294cf) (w 0xfaa543c24d0c7a 0x28c0bb4a8988d2 0x2a3604c80be9517 0x1eaa547c5d30c91))) (q (q (w 0x25243264a918f2a 0x8b41bb49498d66 0x156c2c94a938456 0x240814a958b32) (w 0x20c0a94a978016 0x2a6e2f282369533 0x28de1558a371485 0x1db254ec0f71125)) (q (w 0xb0a391c7230ec2 0x2a7e11682ad0386 0xb8a520ca4107d5 0x17b2550c05500ae) (w 0x93c0a94aa38896 0x25a61d38968954b 0x2a9e2fa895d0afd 0x1e12554c55b0b21)))) (q (q (q (w 0x1e042fd4aab8f2a 0x23be28a88ee955b 0x1da43ca87ab0ca1 0x2a443b446518b02) (w 0x1dae3c4876a8ed3 0x165a3b3ca0b0ecd 0x2aac38f4795877e 0xfb4505c5fd0e3f)) (q (w 0xe72548c06b08d2 0xa841a94aab84d6 0x9fa557c399073e 0x180c1624ab18132) (w 0x7241df85929567 0x2ade0f582de956b 0x126455cc8ff0f21 0x2af61a882369577))) (q (q (w 0x190a55fc1190629 0xd6c16f4ac189ce 0x9c01482ca9587 0x2b1e08c814c958b) (w 0x164a4bbc26d12ed 0xab44bb4ac98096 0x2b2e1cf82c50596 0x197a566c02b0ae9)) (q (w 0x2b462cb8acf8bfe 0xfb2569c6070585 0x11a41f64ad5875a 0x2b6630382c695af) (w 0x23a56dc2710cbd 0x1a3c0034add884e 0x2b7e03583ec8d1f 0x2aae1ab8aab05bd)))))))) (q (q (q (q (q (q (q (w 0xd92570c09902f1 0x6f4163436586d6 0x2b9613b82de95c7 0x2b9e313836b0cbe) (w 0xaac476827305c5 0x25464a8864e95d3 0x174c2fd871f07d5 0x174c2fa4aeb88d2)) (q (w 0x2bbe2e8866495db 0xb7a384c70b0e11 0x9d40bc4af18666 0x17f2579c36905ca) (w 0xf142c14af588d2 0xb644d5849895ef 0x94432149ab8a2a 0x2bee1ad88ec95f3))) (q (q (w 0x2da57ec2930f95 0x182a027c049009e 0xd4c1ce4aff8196 0x14c16f4b01830e) (w 0x2c161ac82e49607 0xe1235fc70b0d7d 0xd144bf4b078e12 0x17fc2bb4b0985b2)) (q (w 0x1982586c63b1617 0x2c3e474823706ce 0x2b2c30185ad0c79 0x70a565c399058a) (w 0x23ea016c02d049e 0x16cc31848fb805e 0x17ae2d785ea8c63 0x15721edc3a707b5)))) (q (q (q (w 0xe941de455d8756 0xf761d383dc877b 0x17322f6c5af0bd9 0x16b42e745cd8b5a) (w 0x28fe1888a3e8b9f 0x2a8a57dc2e915f5 0x16a42e14aa38b5e 0x7660cc81d88b87)) (q (w 0x76a0eec19903b9 0xe841d941db8332 0xf3e1d183ce8767 0x17820d2c1970349) (w 0x65c0d345e18b56 0x6ae0cb81aa834f 0x28da0d4c1970351 0x60c5574a3785da))) (q (q (w 0x25ae288896a955f 0x23c2548c2931521 0xe944bd48f184de 0x1a36346800692f7) (w 0x1a342c685000d 0x1b6c11440078d16 0x1b6e36e82288d17 0x91a114c6e10451)) (q (w 0x1c9c1f942478dce 0x1b8639483f28dbb 0xfca373c72d07e5 0x1cc41f947278e5e) (w 0x1ca6399841687e7 0x105a396c737082d 0x1ce421f44178e6a 0x12e63a284b8887f))))) (q (q (q (q (w 0x12e221fc7a9087d 0x1e9412344b98f52 0x1ca63d28728848f 0x105a352c7890d49) (w 0x1d8435944178f12 0x1af63b086bc8d67 0x1aea396c7610e59 0x1c2c35346bb8e16)) (q (w 0x1c2e3ce87748d4f 0x1b72345c79d0d15 0x1e7c34246dd8f3a 0x1b6e3cf86da8d0b) (w 0x1b0a370c79f0dc1 0x1e3c36546c38f1e 0x1c3e3c7870e8d97 0x1de238ac78f0e29))) (q (q (w 0x1dec003472f8ef6 0x8a63bd8228800f 0x1a72373c77b0dcd 0x1d54350469d8eaa) (w 0x1c463aa87108d43 0x1d2a38bc7550e2d 0x1d543a947318eaa 0x1a363aa868c8e67)) (q (w 0x1a8a393c7550e4d 0x1bf436346a38dfa 0x1b3e37e86ce8d8f 0x521fec3fd0029) (w 0xe9400a43a98752 0x1bf64078014874b 0x521d3c3a70029 0xfdc00a43ab8756)))) (q (q (q (w 0x100e201801487ef 0x5239ac82b0029 0x21bc00a47379116 0x1d1644b80148e73) (w 0x523a5c89b0029 0x216c00a4753910a 0x1d8644780148eab 0x523bac8890029)) (q (w 0x1f6c00a4779908a 0x4e0098406802b 0x101a006c00d080d 0x285c17240118022) (w 0x1dee00788f0880f 0x25ea3c4c59f1345 0x4c449478f82fa 0x1e76469800d0022))) (q (q (w 0xb423cfc33d05a1 0x1ea63d887a58df2 0xaa23edc34f11de 0xd9417042a984da) (w 0x20ae3c98380901f 0x211614a85b715e9 0xdc242dc3c51099 0x189c4dc866104f6)) (q (w 0x144c287872690df 0x22160d982c68a27 0x183c46148898556 0x1844425488b8c1a) (w 0x272c2fe488f8c1e 0xa4c033846b040a 0x226e2da88e6912f 0xe6414d82a11579)))))) (q (q (q (q (q (w 0x13c17148f1873e 0x1744325404f81fe 0x288a4bdc5ff0b2e 0xc416149a3877e) (w 0x285e54f82ad1397 0xe64543826d046e 0x54a54fcacb073e 0x11941f64abd805a)) (q (w 0x289e51383ec9597 0x108c57ac2510b99 0x18fc126896e9623 0x189c330496f8c86) (w 0xc412881c29627 0x18fc30182c3058a 0x285c1624b158c86 0xa6c11b4a17855a))) (q (q (w 0xccc1ca4b178542 0x2c6e0e885809633 0x13f43264b1d8ba6 0x117423183f2963f) (w 0x2c8e30186409643 0x20c04282c90b9a 0x17ca592c153005a 0x13f43244b278b72)) (q (w 0x192a594c5f11642 0x25642fe45f18be2 0x13fc2a349598a96 0x2cb61568abe9657) (w 0x2cbe2fd86470a91 0x17d2598c291070d 0x7fa599c5a90b56 0x274a59ac199032e)))) (q (q (q (w 0x11fe314852b08fe 0x3524e9c6b50f19 0xabc06ac48101ea 0x42a59bc0e5022e) (w 0x1e345974b398d6a 0x6243eb4b3b8ec6 0x1dc42e14b3d8f7a 0xd6417047718e4e)) (q (w 0xba45a0c0fd167f 0x2d0e43487ff0556 0x26125a2c4fd0a8d 0x152c2fe8b478996) (w 0x21b41b087f29693 0xd641ad88029697 0xba450c4b4b9696 0x2d3e21185cc969b))) (q (q (w 0x113c5a8c5290f39 0x17ea5a9ca551626 0x66c1644b558ba2 0x18fa5acc0d716af) (w 0x8a437d4b5b8c56 0x2540bc42298662 0x4345ac82048663 0x23ea37dc9c90d5e)) (q (w 0x54c2498b2504a6 0x2c9627980ed0c82 0x3b40a9802d0591 0xd845894b5989e6) (w 0x2d7e335853316bb 0x2c965ac86031649 0x2ce2003c0070d51 0x133c5a246a980da))))) (q (q (q (q (w 0x2d66210808e968b 0x23125b0c6a90f35 0x2d8430d4b638c1e 0x2d96307886096c3) (w 0xb145b3c0d7020d 0x1f625b4c2ab05d2 0x183c43a4b6b82fa 0x2dae5b587be96db)) (q (w 0xef25b7c5d30b01 0x107c1648b718066 0x18fc32184930c06 0x2dce23c84f301da) (w 0x1b7a5bac0d9020d 0x2dc2030cb3900c2 0x142c3274b71883e 0x183c44f4b77869e))) (q (q (w 0x268c2d3858e96f3 0x2cbc2ff87a50e4a 0x232c2e881f912b2 0x1824d1c5fb0ba6) (w 0x1ad45ba87a50692 0x16ec2ed89a30ec6 0x234440e85fd0bf6 0x1e32030c8c11122)) (q (w 0x18623280610d52 0x1c943e4846b07d9 0x2c940368b390312 0x3b424983ad03f2) (w 0x1a0423c87e709e6 0x237c03087e716e6 0x108c31f40618a7e 0x189c4a58b531347)))) (q (q (q (w 0x108c26f879c965f 0x2d4e313894b0c7e 0x2ce43b1878d12b1 0x184313806d08ca) (w 0x14c4295879c80c3 0x2da44d7887c96e7 0x15243b187090d6a 0x1e345a44b698a16)) (q (w 0x1a040368b390ec6 0x237c2328b691686 0x229c03088690a7e 0x1e144ac4b4996c2) (w 0x1b423286fb0eb6 0x21a41558b490c4e 0x1865b088a700c2 0x15fa37dc0d90d19))) (q (q (w 0x4c39c4b498ba6 0x17f25b4c00d0022 0x11941f682050ac2 0x1f40604b7580da) (w 0x34008874a96f7 0x19ac5894b7d91b6 0x2e062da85f296ff 0xcc25c1c3610735)) (q (w 0x20c05b433181f6 0xb825c3c095170b 0xd2c3264b8985d2 0x16a42d585f28697) (w 0x2e3621d85f29717 0x152c1d680d71399 0x1b423283ed021a 0x17c41a486e4971f))))))) (q (q (q (q (q (q (w 0x19ac5ae45f19652 0x2d76157860a9653 0x28143af8479171d 0x186c3cd86b50f32) (w 0x190a5c8cb79171f 0x13c170838f091e 0x70c449825101fe 0x286407480ef005a)) (q (w 0x13e15582e9058a 0x2c7451181cf079d 0x240c4c38721059e 0x1b408586ab0d62) (w 0x1c9c38a86e30692 0x152426a85070e56 0x2244468881d0a96 0x7ec0854b93968a))) (q (q (w 0x1be435a8349059e 0x17c459087b10dca 0x2d145c9828b050a 0x234440e828b050a) (w 0x1aa43b141fb9122 0x1aa60c48b248be3 0x5620fdc5f103f5 0x24743264b258d7e)) (q (w 0x13c0fd88689727 0x11e435487e70502 0x21f414987c9114e 0x2e440fc80610522) (w 0x11c5628074809f 0x129c05e80bb0712 0x26e4222844b08a6 0x13bc2e6852f04a6)))) (q (q (q (w 0x24944a58b2f16a6 0x11e402788df1272 0x2e44453887d0f92 0x18414082930522) (w 0xef2027c1f90c66 0x54c2498421005e 0x13c445406181da 0xe2630988c083f7)) (q (w 0x13c0fd86a991ba 0x3d407d8892809f 0x2a7607f8a9c83f7 0x2b1612d825f0c95) (w 0x2cbe12d825f0c9d 0x4325c8c66b1295 0xaac1814b9581ae 0x2e0a5cbc2cb0592))) (q (q (w 0xba41624b8382fe 0xda45584b998556 0x2e6e1b68b129563 0x2e7607f80f70e89) (w 0x2e7e0cc81970401 0x2e5a003c00701c5 0x10ec2bf40e38336 0x1b40864ba1886a)) (q (w 0x2e9635a879a9747 0x1caa5d3c06d0401 0x36426c4ba988b2 0x1cac3738a030e92) (w 0x2eb6301863e9757 0x9740ad4baf8592 0x2e9430d425d84b6 0x2ec623c8492974b))))) (q (q (q (q (w 0xe025d9c06d07d5 0xaac5c44bb58672 0x2ede01983a49713 0x2ee618d83370701) (w 0x1cda5ddc05d0215 0x2ef600680130022 0x1d125dfc3ad1761 0x2e940834bc181de)) (q (w 0x43452582049787 0x2f1e5028798978b 0xb9a5dfc0d7177d 0x5fc0954bc983de) (w 0x11e407684929797 0x2af655e8b96979b 0x1e4e1c387930c35 0x21fa5b4c87b16d1))) (q (q (w 0x3ec39b4bcf8c1a 0x2f4e475810a97a3 0x1d4a5dac31b1769 0x2294009800d0022) (w 0x2f5e1ab839697ab 0x26cc1f64bd985d2 0x1c245da49b38a92 0x2e4e5c986fe97b7)) (q (w 0x129a5eec7090701 0x2f861df8bdf88f2 0x8024dac9b50a95 0x2e545d84be38392) (w 0x2f963b183ad0d6a 0xe025f3c5491366 0x4325f4c6af0e06 0x25441c24beb933e)))) (q (q (q (w 0x13d4271879c92a3 0x13d648182d089c7 0x2fb6358872107d9 0xfa25f7c3d10b2d) (w 0x3b45cc4bf18762 0x2fd63b3820097e7 0x8025fbc4ef0f39 0x241c0854bf983a2)) (q (w 0x2ff6204879c97f7 0xb525ffc61311b9 0x2fd42c14905920a 0x300636a820497eb) (w 0x1922601c9990d55 0x59405d4c058ba2 0x26ec48541658182 0x3026255804e980f))) (q (q (w 0xbb450c8a370385 0x303652582009817 0xef2607c3ad07d1 0xcfc1684c11801a) (w 0x305637c876e9827 0x305e28384fd0e4d 0x306628384fd0e55 0x192a60dc6f9059d)) (q (w 0x12d428c4c1d923a 0x236c0098b7c8a33 0x307e333894a96fb 0x80c525ca4b0215) (w 0x308e34983849843 0x27244d8878716e9 0x15225bac7030e0a 0x11042384c2597a6)))))) (q (q (q (q (q (w 0x30a626b8546984f 0x16bc2d9865d11b5 0x30b61df84a69857 0x30be08688eb0a91) (w 0x30c607680ef0029 0x1bfa619c6131001 0x184c43f4c3589ea 0x1cda61cc875186f)) (q (w 0x3a46184c3b8c26 0x30f630987449863 0x7c261fc33f09e9 0x31062c9858f04ee) (w 0xe122aec5b10ab9 0x310e19f8c3f0dfe 0xb125c9cb930709 0x9ec2f549cb9396))) (q (q (w 0x311e58989b9188b 0xe12624c9a3183d 0x24cc324498d931a 0x312e30988e09267) (w 0x30cc3fd4c4d918a 0x313e04281529867 0x314644f86131151 0x16dc2fe8b390f19)) (q (w 0x198a629c6671152 0x2ce427c878d16aa 0xe141998c53184a 0x13c232829116ea) (w 0x302444f806d10e2 0x2ade1b48ab696ab 0x227a629c0ed0589 0x315e6048c558c26)))) (q (q (q (w 0xe1462ccb391675 0x22ac232829116ea 0x21c444f806d16aa 0x25405b4b559812) (w 0x18f41288a4296eb 0x302e33386271816 0x316e01686090591 0x17b262ec6f10401)) (q (w 0x2f4c4f54c5f888a 0x2c542658bd380da 0xbdc62b88a90cea 0x7e40278c0916aa) (w 0xf9421a8548809f 0x17c0854b5588b2 0x315e20f83bc9813 0xf3a630c1e90431))) (q (q (w 0xf3e1f683e500be 0x56a5d0cba10a91 0x7541674c63867a 0x10b42bf4c658676) (w 0x2f25d0cba10862 0x1522633c0bf004a 0x8342c84c698a12 0x1914635c58f041b)) (q (w 0x11242528a5c98db 0x14143f744a580aa 0x31c63af879898df 0x23a639c56f0925) (w 0x31d605e80bf004a 0xdd61ba823106f1 0xe621bcc4f9092d 0x1e1c2f9449786b6))))) (q (q (q (q (w 0x2bae1e28aea98ef 0x151a564c0491591 0x19ac24b4c799322 0x31f63358a5498f7) (w 0x15fa63fc46b0bf9 0x193a640c5d50786 0xd142858c838ba6 0x17ec516854a990b)) (q (w 0x322663b875c990f 0x70e019856d0385 0x124a645c5c70c81 0x18444114c8d88f6) (w 0x163c1058590991f 0x324e28285489923 0x32562cc855b0ae1 0x9ec5724c978b6a))) (q (q (w 0x3cc07c873495cb 0x3bc07487349933 0x32760f78a949937 0x2c0e1558b030d0d) (w 0x18fa64fc7690b01 0x642650c6270cce 0x12ac41641918176 0x329602981f29947)) (q (w 0x17d2653c4f31249 0x156c6484ca98502 0x16643124cab8b32 0x32be06f8104995b) (w 0x17641e0896b087d 0x24ec2bf443f91fe 0x16d463b496b893a 0x62458b839e98ef)))) (q (q (q (w 0x1e9e3d385f29963 0x32ce0bf83610731 0x198c3308ae511d1 0x2c5c1ca4cb586ca) (w 0x19bc3304cb78306 0x2bae0348aea9973 0x25da65dc06915ad 0xfaa65eca1906a2)) (q (w 0x1da43254cbf8e36 0x330e0c788f09983 0x5b60b4816d0295 0x331626684fb18f1) (w 0x182a663c199059d 0xabc5db4cc98ab6 0x41a5dbc2cb058a 0x2edc2494ccb81be))) (q (q (w 0x2462667c0ed199b 0x32aa668c503067e 0x1e943a14cd38ba2 0x335633a863e8f4b) (w 0x28aa66bc27d02f1 0x281466cc3a10746 0x186a66dc61b0f32 0x199255cc49b1572)) (q (w 0xc7c1c34cdd8c4e 0x2f1c1f44cdf851a 0x33862918662978f 0x1902671c251037d) (w 0x1cec3c84ce589e6 0x33a62e3894a99cf 0x2ae2361c6c3034d 0x244c0834ceb8746))))))))) (q (q (q (q (q (q (q (q (w 0xbdc16249138936 0x127e3d2849e99db 0xe02677c6671625 0xcf424f4cf1986a) (w 0x33ce2578890893f 0x156267ac34f05a1 0x107c2e64cf7831a 0x33ee19e838499f3)) (q (w 0x56435ec6bd0ded 0x129a67ec79f067a 0x17240df4cff81f6 0x340e2ff8c6c9a03) (w 0x1982682c0690215 0x126a622c65d188a 0xf4c2534d078746 0x342e3c8861a9a13))) (q (q (w 0x1e7a686c5b519c9 0x6340a64d0f8df2 0x12a467588829a23 0x344e12985ce99d7) (w 0x18fa68ac55b0ae9 0x18b42644d178cee 0x11143314d198a36 0x11a42fd4d1b8886)) (q (w 0x26c43814d1d852a 0x33ae6758cf29a3f 0x1c846758cd9110d 0x12ac683888299b3) (w 0x17ea66cccd90e7e 0x1e1c2fc4cf38522 0x34864c385829a0f 0x193a691c33f0c95)))) (q (q (q (w 0xbdc3124d25926a 0x33ac66d88869a4f 0x336666c889119b7 0x15c2675c5050a8d) (w 0x338e302857519c6 0x24da694c3210701 0x79c10d4d2b89d2 0x25c64b882e69a5b)) (q (w 0x246a697c4570ab1 0x79c1714d318cd2 0x34d617582c49a67 0x34de17581b513a1) (w 0x17b2596c3671659 0xab41614d3984e2 0xa5c4ab4d3b836a 0x105425a83f292af))) (q (q (w 0xd241a689629a7b 0x350601981be9a7f 0xb1a6a1c55b1285 0x351615582ed01da) (w 0x351e23e80e90d21 0x8526a4c36514a9 0x8626a5c031004e 0x353603881af053e)) (q (w 0x350a6a7c5c90aed 0x114c2f54d438b36 0x140c24c4d5184fa 0x3556309881e9aa7) (w 0x20526abc615100d 0x247416c4d598c26 0xf144804d5b8dfe 0x9445ec82369203))))) (q (q (q (q (w 0x190c58a820f0c56 0x349c5a6848f0c7e 0xbb440d8b990cea 0x1ac436a8b9e97b3) (w 0xb7a5cfc06d0216 0xccc40b8d5d83ce 0x1d5c48e864d151e 0x2e7c40284650a92)) (q (w 0x357e28182ed0556 0x28dc16280c70df9 0xbb415586871606 0x4c405483829ac3) (w 0x3582054c091022a 0x2a208ac50313c2 0x1b9c1f986b70d46 0x151c2068433096e))) (q (q (w 0x89400280030a92 0x56440c880d044e 0x1c2435f875f02b6 0xe28587b10f5e) (w 0x205a002cd4b1111 0x167428a80a99202 0x11c07f821d1022 0x167405442258332)) (q (w 0xc08a40a98332 0x2a431286731026 0x2044001c51505da 0x1411286fd01ee) (w 0x272459a400585da 0x45614883850e06 0x2012113cd5f009d 0x1fb44108005022a)))) (q (q (q (w 0x9cc136836b1016 0xbb41ab8ae906d2 0xc50b40058666 0x1fb4199837b06ee) (w 0x1bf407f881101f2 0xbb415582c5018e 0xe3228005146e 0xe0018bd91015)) (q (w 0xb0c1b281ad1815 0xdae17682ab1036 0x1bf42ae830f15fd 0x6b40f281e7046e) (w 0x204a1bbc2ab1036 0xddc4028227095e 0xb0c410800305c6 0xaac00282c5146e))) (q (q (w 0x299a001c36b05da 0x89e1c287031392 0x20141a881151015 0xc0dc81b5046e) (w 0x206c19980050586 0x1bf2001c2ed0556 0x2e7c402400581de 0xe0018d6086d7)) (q (w 0x20821c1cbe9020d 0x6b41078365044a 0x14c1768b031036 0xe0a112c0f90fda) (w 0x3b43e8832901ae 0x2c0c1998003103e 0x16063800505da 0x10ce40b85991ab1)))))) (q (q (q (q (q (w 0xaac17680050589 0x1ade6ac881e800b 0x203603683c511f1 0x87240cc4651369) (w 0x11c0298225197a 0xb0c06386fd1606 0xaac40d8a37058a 0x202c5cf880505da)) (q (w 0x6d41bb4005800a 0x2fc0a380ba844b 0xdde2858546828f 0x89440283330229) (w 0xb1451b82c305c6 0x1a1c1768ae90556 0x6e46ac4115800a 0x4544058351046e))) (q (q (w 0x206c0028ae90d0e 0x207c17682ab0586 0x12ac40840038006 0x4560cc8af6800b) (w 0x2dbc40b42258866 0x65c0cc8ba68867 0x20142cd8432832f 0x1e6c36c8199032e)) (q (w 0x2212219c791130e 0x183440e46fd81de 0x20540da82c2910b 0xc40e82ab0c1e) (w 0x1b640cb488985d6 0x2cd247cc61b0f36 0x13e424c49e18526 0x2aa60f58aa895ff)))) (q (q (q (w 0x20725b7c5030c91 0x2224402800311f2 0x22261488b348007 0x23e637a876b0b01) (w 0x13ac5cfc5cd0c79 0x2e9e4818d0a89d7 0x2e9c5ecc19905a5 0x20725d3c0031012)) (q (w 0x295a5f4cba7095e 0x20843b78cef0df2 0x205c27c850315ee 0x664312859d0152) (w 0x295e2cf86248153 0xbe400180a91011 0x2a60028be91026 0x267257bc1b90d11))) (q (q (w 0x32f616986f70d66 0x201400188090332 0x2e9c40e40a98152 0x261c08a40a98152) (w 0x202c44488049a17 0x186c40e867505f2 0x1bd448186d50f22 0xa043694d4b8152)) (q (w 0x278459a87b70da7 0x2b4c21989c68f6f 0x1fb43db8805036a 0x1b646638333069e) (w 0x205430d879b0df2 0x19ac40e88210c1e 0x2a400188090cea 0x1ede37c82d28867))))) (q (q (q (q (w 0xcfc4de85030009 0x2e9c40e86671042 0x204c00188090332 0x10cc40580a917d2) (w 0x24442e98c9e8153 0x1fb6138890e8867 0x6640548d4b05a5 0x192a054c0031012)) (q (w 0x2a435b49bb9376 0x199430084a68d6f 0x271e3368624937b 0x89637a876b0449) (w 0x8940018bd91011 0x12ac40880a9103e 0x27860548d54844b 0x35c02d8ad90f11))) (q (q (w 0x1bdc35981070216 0xbe4054881b17b2 0x1e260018809036a 0x19245478cd3102d) (w 0x27843c488149037 0x6643db87b08f13 0x349a001c0031012 0x11942fd41998cde)) (q (w 0x222436c878d0f6f 0x20840cc880b0522 0x1e24402822516de 0x204425788130006) (w 0x342c36840038956 0x20840cc880b1112 0x1e2440282250ba6 0x89600184ab1022)))) (q (q (q (w 0x89440b8cab0d6d 0x12bc40980030ba2 0x89626b854a8007 0x34ea35bc4670a95) (w 0xc442478985ea 0x355c001c0a9103e 0x202e2258a5c8153 0x17442f948118b22)) (q (w 0x22264088942910b 0x126a40ec6111039 0xac416f49e1877e 0x109c12985cc966b) (w 0x354c4978820974f 0x41c06f87d109e6 0x2f6437b86b30e82 0x2a440f8003100e))) (q (q (w 0x2f6630b88148fa3 0xdaa5f4c75f13cd 0x18943e8880905e6 0x124a1b5c4af1026) (w 0x185c40347d18c02 0x206c40a48098006 0x199c41085031012 0x204c054881f06d6)) (q (w 0x15243ab891d095e 0x199c410850308ca 0x204c054881f06d6 0x33446a940a9895e) (w 0x201c2cf8bd886d7 0x2f62404c0a90006 0x261c08a88170b32 0x202440281970da2))))))) (q (q (q (q (q (q (w 0x2a60548003100e 0xe0208ac2991519 0x103426c4197868a 0x20261588abe900b) (w 0xc40380a91039 0x204e1ad8c7c8153 0xe12002c0a90009 0x1440e40a99676)) (q (w 0x344a001c003100e 0xbb45814005884e 0x20563358ce8900f 0x312240bc5a91a79) (w 0xffc3bd481b8c4e 0x1dc62d487708ef7 0x10fa40ec6771985 0x2403c443f8a22))) (q (q (w 0xfd423a407780ee 0x199c40d407988ee 0x10fe22d843e88eb 0x11de00180dd0df5) (w 0x190c5d7860118e5 0x3b427986fb8c7e 0x18045b884929037 0x18fc5d7881f8c86)) (q (w 0x54a410c4f301da 0x2c0e3218a8d974e 0x190a5b8c2f30c49 0x12ac4384bd9883e) (w 0x2c5424782c49893 0x13bc26f8b6898fb 0x330e1e2849a993f 0x15fa184c309059d)))) (q (q (q (w 0x22fc5de4cc7878a 0x3346313860a977b 0x145a669c60f11bd 0x178228bc6e10e9e) (w 0x184c46b474f84ca 0x142c28288aa9a17 0x1fdc28188029a27 0x17942ca4d139a26)) (q (w 0x34f62f286649a77 0x12626a5c60f1159 0x352c45a4d558a2a 0x356630688b69aaf) (w 0x2a6a6afc5d104fd 0x26e254dc5970b5e 0x13b43204d618cce 0x96413285fa9ac7))) (q (q (w 0x17ec11f87709acb 0x24d45474d678be6 0x34d61558d34926b 0xdfa545c36f1515) (w 0x19226b4c33f186a 0x143c24c4d6b8a1a 0x143428889628a1f 0x11b40064d6d8006)) (q (w 0x19a45cd4d6f88de 0x35ce30284929ae3 0x35d62a4840d0a8d 0x1a3a342c0030d09) (w 0xc501468f8006 0x1a36001868c9407 0x1b92371c0030dc5 0xc36f46e58006))))) (q (q (q (q (w 0x1a2e001868a8dbf 0x258a36dc0030db5 0xc11449638006 0x2eae0018baa8453) (w 0x34fa003c003000d 0x11644b140038006 0x29d61a28a749a7f 0x35de34686cd03b5)) (q (w 0x2014373c6e70e91 0x201606281588e93 0x16426bcc90f05c5 0x35ee2ad81e70b36) (w 0x35f644f81a31059 0xd1453a8bdd0f61 0x19462e9865094eb 0x2f764368d6110d5))) (q (q (w 0x4c00680110ee9 0x1a3c1f94d7f9166 0x5440b181529b03 0x107620e8bd882c7) (w 0xa610e8029042d 0xe6a5ecc25302a5 0x6ec2bc4d83849a 0x36161758a188377)) (q (w 0x361e28084fb0e55 0xb9417081df13c5 0xd9433249e385e6 0xb444a988e29b13) (w 0x3bc2494953867a 0x17fc30383149b17 0x1e560e487949b1b 0x363e2d685b30c79)))) (q (q (q (w 0x16bc5d9879514cd 0x281c1024d918b62 0x36560258a5c9b27 0x182a6cbc1a30409) (w 0x15c2c74d998912 0x16c42d78d9b8b22 0x33fe1eb8cfe9b3b 0x236c61583610a71)) (q (w 0x2f52615c4050802 0x16fc4b14d9f8956 0x368e25788b29b43 0x197a6d2c65f11b5) (w 0x185c4284da78cde 0xb7c65282e09b53 0x10042028d9e994b 0x1acc66543fb87f6))) (q (q (w 0x10161e283e48803 0x1e1436c89b11b21 0xb7a665c5fd0f1a 0x8140e481a31436) (w 0xefc2ca4a1b8406 0x2b560368ad49b23 0x165c6cfc3bf0939 0x36b60cd85729b57)) (q (w 0x8bc2b98d410ae1 0x2882117c5b10b5a 0xeec01a4daf877e 0xeec2bb4db180fa) (w 0x8be11788be9b67 0x8cc45f894d0ae5 0x8d62d885ad046a 0xb7a4a6c3c50e75)))))) (q (q (q (q (q (w 0xc7c3724db58556 0x23fc4724db7862e 0x36ee19389629b73 0x2c1e3db8b070f19) (w 0x1e426dec06d0409 0x1b943bf4d219a42 0x15e02b83da8eff 0xe1a6dfc5d712c5)) (q (w 0x16b42b94dc18576 0x277c6d44dc38b62 0x8be4ef82f3045e 0x36762c88d9d03e1) (w 0x36726d4cd8f11ad 0x8ce2d882330b5e 0xbdc6cec61510a1 0xccc19f8da49b8b))) (q (q (w 0x36726d2c5af0b66 0x89a6e3cda905f2 0x8cc46481d10522 0x21ec6d28dc7106e) (w 0x8bc4338da91b8a 0x2fa43d7422f8c4a 0x8ce28185d316de 0x3244464866f11b6)) (q (w 0x19e445985b10b5e 0x193a33cc3fb045e 0x3696281833f0f52 0x16bc64882331191) (w 0x22cc33388db0b62 0x36a61fd822f0ce6 0x364c5d94dc59a16 0x229423283c500da)))) (q (q (q (w 0x19e443d82910956 0x8d46e188370336 0x31b44648dc5117e 0x19b445985b10b5e) (w 0x36a446b8d9d045e 0x229634686cc846b 0x8bc6c9c4af0cfd 0x8be11a8da90cf2)) (q (w 0x363a11ac19b0579 0x30ac6d346798cea 0x30ae2d785b311b6 0x288a33cc6791a15) (w 0x174c5b787ab1362 0x20dc24a83c51856 0x14fc2cc88c90b3e 0xfec1178679117e))) (q (q (w 0xfee117861d1b46 0x342a33cc50b1269 0x8bc2cf88bf1b1e 0x25764ae8cc69857) (w 0x8bc41b861d1855 0xccc27c8974906f 0x30ae3338a551ac2 0x157c2d185b71995)) (q (w 0x66c1024ccb83f2 0xeb43b185770db2 0x16c42d689b30a92 0x2ecc2be87b69a17) (w 0x1c0c38289b10f0e 0x19941998227070a 0x16644648d0b09f2 0x30ac46b8ccb117e))))) (q (q (q (q (w 0xa4411785af0b66 0x21ec41b806d08ca 0x1b6450d45af87f6 0x219c4ba83331676) (w 0x11941488c430a06 0x1c14054486780da 0x13a054c6d50db2 0x157c0d1885110ce)) (q (w 0x1b423280a9040a 0x1c7c3db48518522 0x23241d685d307da 0x214445f85990aee) (w 0x236c05482050336 0x16c42d6806d0b5e 0x21ec41b8291045e 0x258a054c46507f6))) (q (q (w 0xe1a1fdc5bb0b72 0x1ea44a745af97d6 0x2a46d145b1867e 0xf144d68a8e8153) (w 0x8bc31180a8906f 0x8be3af89ea8153 0xf6a185c30b13d5 0xccc168485180a2)) (q (w 0x67c144820490cf 0xacc0798a7a833f 0x10442a5487b88fa 0x192a45fc45f07da) (w 0x139c32048c98672 0xfb246dc5ad0b66 0x1334590497580da 0xdfa4d6c5470a92)))) (q (q (q (w 0x286e193837f851a 0x29ee2fd823f0be5 0x2cee30d8be90f31 0x17ca55dcabb0c35) (w 0x236c46b4be9882a 0xec16948b39166 0x2fae26589ea91b7 0x1d7c2d685b30c82)) (q (w 0x2a4469861b0f32 0x234c30688b311ae 0x10d41f240a98152 0x16ce1d685ad885e) (w 0x22ce1a183390dc5 0x234e33b84ed0c85 0x235e17281c90b09 0x54a615c1c905a9))) (q (q (w 0x10c44b14ccb805e 0x342e265854a8863 0x17f2415c82b0c35 0x11942a14d8f848a) (w 0x367602584a68a87 0x17ea6d1c1c70431 0x35c2217c43b085e 0x13b455e4d718a4e)) (q (w 0x36a60338204957b 0x2c126e1c6771629 0x2c16435880105d2 0x21643fa8b9b1101) (w 0x5fc0c687f89b8b 0x372614a85fc9b8f 0xe7a0ffc1ab03fd 0xa445994dcb8cee)))))))) (q (q (q (q (q (q (q (w 0x373e0f785929b9b 0xb841a88357046d 0x7c1024dd18152 0x10dc2f9401f8036) (w 0xc7c15e4437885a 0x171c2bb419d833a 0x375604a80589ba7 0xd926a4c0a91a91)) (q (w 0xa1436f43658152 0xd0436f4dd78516 0x1b3c0ee4dd9866e 0x7761e083c507e6) (w 0x22da049c2670125 0x17f2133c8b9124a 0x376e59083f30826 0x19826eec35b16fd))) (q (q (w 0x171c0df4ddf86b6 0x378e09b83809bc3 0x8da1afc0a906bd 0x2a41a942378152) (w 0x273e05489ce86a7 0x270a203c0a9080d 0x2a44bb49c38152 0x2abe0548aae92ef)) (q (w 0x2c3a580c0a91601 0x2a44074b0f8152 0x36054800c901f 0x23c254fc0a9153d) (w 0x2a44b748f18152 0x2c5e0548b1692df 0x4a008c0a90021 0x2a460840138152)))) (q (q (q (w 0x32d60548cb49823 0x207265bc0a9196d 0x2a4658481d8152 0x255e05489569963) (w 0x278a6b7c0a91add 0x2a46c449e38152 0x2a60548a1e9b13 0x1fc44208b2910ad)) (q (w 0x90e12181aa943f 0x17cc2f082850bf9 0x37965558ca49653 0x1de26f3c2ab06b6) (w 0x3e41724de9801a 0x37b614885fc9bd7 0x145a6f7c33b0dc5 0x145e0018963068e))) (q (q (w 0x1732133c26710e5 0x54c320842717b2 0x3400987549be3 0x2af60c08abc9be7) (w 0x37c26fac0130e89 0x443b04df78c4e 0x19726fcc00d0026 0x5fc3d94dfb8bfe)) (q (w 0xe625b5cb6b0306 0x37f61cf829d06be 0x371c3ef81870f9d 0x4c0088de89bff) (w 0x32ce65987f09bd3 0x38061a989570729 0x380e00680130e69 0x13aa209c4130be5))))) (q (q (q (q (w 0x255c4b787890c56 0x13ae6e58297150e 0xe7c1cc835112ad 0x372e1b78236950f) (w 0x3452702c2ad10dd 0x446fa4d158b36 0xc7c3714df5801a 0xca43e94e07862e)) (q (w 0x34f61b78d3c9c13 0x3452705c31b1055 0x26405b4d15836a 0x383e08c82369c1b) (w 0x38460a9814d0106 0x36120d3c6c1034d 0xd8c11b4d85836a 0x113c29c4e1386d2))) (q (q (w 0x190270acb1314aa 0x4400a4e1797b2 0x380a00ac00d0026 0x446f94e038022) (w 0x38661a882369be7 0x34ca70dc5d70bf5 0x2b1c11b4e1d8556 0xb4413081da958f)) (q (w 0x4647004e1f85a6 0x232710c14d1c03 0x5241ca84250546 0x109670083531c42) (w 0x37aa275c67709d5 0x2acc31f4deb83ca 0x19dc0c38a869c03 0x388e14e83529c43)))) (q (q (q (w 0x1dd270cc3571c31 0x192a712c0f301f2 0x2a8c6bd4e278bb6 0x14946f44e299a86) (w 0x284411b4e2b8a3a 0xccc46b4e2d9c26 0xb9c70b8e1291af 0x335a70bc5ff0c0e)) (q (w 0x250c2c88aa306d2 0x38be20683e499af 0x38c607c80f31125 0x20462ce88110b25) (w 0x330a719caa30b21 0x28b42fd493b9276 0x38de6a881769c6b 0x87271cc7af151d))) (q (q (w 0x9ec5514e3b9b2a 0xb942ce890f1286 0x189271ec2e30c0e 0x6c43444e3f8b3a) (w 0x11b4237879c9c83 0x8dc4748b2c9c87 0x1a5634a849a965b 0x2e1a722c5250f39)) (q (w 0xf0465f4b8780de 0x171c11b4e47887e 0x392e0c483949c93 0x31b2726c9411985) (w 0x2002727c59d0bca 0x173a728c7cb155e 0x1e32729c573083e 0x173460f4e558e12)))))) (q (q (q (q (q (w 0xa6410b4e5788ea 0x39344f54e5983c6 0x397633389829cb7 0xb2c15681ad046d) (w 0xdc3464e5f858a 0xa7c5c347758eea 0x11741e588f4970f 0x19d43124e618a02)) (q (w 0x175c0ea85809cc7 0x36862de8da09ccb 0x2b5a733cac91021 0x39a63c280691362) (w 0x1e72735c3611971 0xa546114e6d8236 0xa1c1c24e6f80d2 0x24c649889ea9ce3))) (q (q (w 0x14d4739c5e90cc9 0x39d63048a350f3a 0xfaa5f6cbed0215 0x25343554e778e42) (w 0x146c291879c9cf3 0x1e963d28cc29cf7 0x42273eccef0666 0x17442ca410980be)) (q (w 0x3a061e28b489cff 0x3a0e0bc8d510cc9 0x2042742c3c71b01 0x384c4f14e8783ce) (w 0xb9432b890e93c7 0xe1a744c1e71a66 0x3a362a58e8b928a 0xe9a660ccc10b01)))) (q (q (q (w 0x16747444e8f9542 0x3a4e0e482d29d23 0x3a5607980f90e89 0x32fa74bc59b1a59) (w 0x3a661e28cbf8e76 0x325e2f983ad192d 0xe364ab838d1669 0x2842361c6c31bb1)) (q (w 0xa542d74a1186ce 0xda417345af80d2 0x3a6e2cf8b70966b 0x361a0a5c11b0295) (w 0xf2c6c04e9d8d96 0xefc73f43cb879a 0x39fe2ff8e409b03 0x17f274fc2950709))) (q (q (w 0xa6411b4ea18f0e 0x140c45a4ea3853e 0x18cc43e89390cee 0x3a9e14683869d4b) (w 0xf360eb83cd1499 0x31fa754ca5d0b2d 0xcd46f74eab852a 0x320e1a28c829bdf)) (q (w 0x237a756c29712dd 0x3abe27c85031736 0x13e428a8ddd11bd 0x141475787fe9d63) (w 0x3ace23383ea9d5f 0x28b62f98a2d0a91 0x162c711ce230731 0x388c1cf4eb582fe))))) (q (q (q (q (w 0x268424c4e23830e 0x3ade136896e9343 0x3a8256bc06b15ad 0x20541af4eb98b6a) (w 0x2c4a75dc661102b 0x3af6313865f089e 0x1eda405c80b1881 0xd4c1cd4ebf8f0e)) (q (w 0x3b0e0e48a949d83 0x60c4784ec5877e 0xb7c5068ca491e3 0x3b2625d8de89d8f) (w 0x3b2e17b82f1107d 0x2c4c1b78ce9161d 0x3b3622e8baa99d3 0x8da767c5e7046d))) (q (q (w 0x12ec3ce4abf957e 0x3af44a589250846 0x37842ba4ed19626 0x14c2c94de18ae2) (w 0x3b564ab821c9da7 0x2aa276bc5e50b21 0x38cc2c94ed984e2 0x3b7670c82de9db7)) (q (w 0x2afe17381eb157d 0xb4a76fc5cd0c81 0xbbc71048f991f2 0x3ab6756839a9c43) (w 0x1fc2375c6eb0579 0x2a476b4e219c42 0x384c55f4ed7846e 0x20264048236957f)))) (q (q (q (w 0x372a770c009037d 0x17ac52a4dcb86ce 0x3b965cd87ee9dc7 0xa92773c4f90a0a) (w 0xa9606080b904de 0x381a774ce13080d 0x3bb60e58eeb8d1a 0x2022724c62b1c91)) (q (w 0x202632085c71c26 0x3af423a8ec90c7d 0x189c1c2833319de 0x3bbe0368c2e9d93) (w 0x392631f8e490c85 0x3bba771cebd1dc5 0x7ac59a4ef188ca 0x163c0f78a5c966b))) (q (q (w 0x190a779c5ed0b22 0x35bc6334ef58b8e 0x2ccc4ae88c698cf 0x191c2fd495d8b56) (w 0x72454a88ce9adf 0x291c53183bf078a 0x17645564ef78522 0x3782556c45b087e)) (q (w 0xa1c7034ef9875a 0x281e5038aca9df7 0x392277ec01b003e 0x17945544eff89da) (w 0x36fe2ea8dbe9e03 0x2a124a3c947070d 0x130c0954f038522 0x27c13e8ea88987))))))) (q (q (q (q (q (q (w 0xbc5ac409f8146 0x2d661758e1c84fb 0x398a545c5351515 0xbd46fe4e1d85ee) (w 0x13ae17a84ea9bfb 0x2dc2731c2f31d21 0xbbc5434e918cde 0x38161558e04950f)) (q (w 0xe326f3c2e91bcd 0x16a46d0438d8722 0xfee2d483fa9b43 0x36fa1e5c3a30795) (w 0x9d404f4dbf8b56 0x60008e1e813f 0x772723c45b1c8d 0x5fc21241dd878e))) (q (q (w 0x39d63018e74884b 0x315a1d0c3a11bb5 0x124c2b78ccd0012 0xb1430186410c12) (w 0x333607682cb09e6 0x2e1a40dc81b1041 0x19dc711482182fa 0x7761d181dc970f)) (q (w 0xe821d1c36f1ce9 0x171c60f43a19666 0x329460583651667 0xaac176866715ce) (w 0x21be674886e95cf 0x17fc3158e41046d 0x1a40864ddb9012 0x39d628a8c829c47)))) (q (q (q (w 0xb9a66bc1e719ad 0x14747224ea98c06 0x5d40518e6c9c8b 0x358c2e28e4502f2) (w 0x376c0ef83691d52 0xc843f384ed0302 0x1ee03d84169bb7 0xe1220bcba31071)) (q (w 0x2b847164e6d9166 0x7244b84ae19c26 0x33cc2308d6c92e3 0xce41a186470482) (w 0x1e1c3838385070e 0x1b435886b3178a 0x234441c84170522 0x268c4a54e2d9122))) (q (q (w 0x10602080929297 0x5d2049c77f0bc1 0x19c611477f8236 0x21be333886e9347) (w 0x39ca503ca070409 0x31b2739c53506de 0x3c162ad85990bc6 0x2df65be85e718d5)) (q (w 0x1562635c5db12a1 0xe12783c1811c8a 0x236c0854f09986a 0x1c0c48186af1e17) (w 0x1ad46824f0d8dfe 0xa3414386e49e1f 0x3c4e2f38a5c9e23 0x1d2a78ac503131d))))) (q (q (q (q (w 0x2d6c11b4f1781f2 0x3c662ff863e96b7 0xb7c30382b11dad 0x38a278dc1e706ca) (w 0x185c4604e2984f6 0x3c7e48a81069e3b 0x22b2790c06d1045 0x12bc4244f238c2e)) (q (w 0x2312793c8531e4b 0x31ac3714f298c2e 0x3bec18b831f1166 0x3cae30b883098d7) (w 0x3cb603681a31789 0x3cc64628f2f8522 0x1fea799c5031de1 0x3bbc27c85051736))) (q (q (w 0x2302797cf2f08ca 0xa4479786671e5a 0x41a796cf331e62 0x3cde3b18f358d6a) (w 0x125453b8f398a92 0x16d448d4f3b88ca 0x324c27c8ee49e7b 0x3cec3338f370a92)) (q (w 0x3b96796883908ca 0x3cb61908d2b0fcd 0x230479dc4af1159 0x12bc4174f3f8c2e) (w 0x25627a1c8391e83 0x1d8c42b8f458c4e 0x1ac435a85030f0e 0x1b4232810d1dde)))) (q (q (q (w 0x3b9677288230522 0x3cfa79dc6171e75 0x3b967728f271dca 0x27e27a3c6290c7d) (w 0x3b1453149f99dca 0x303a772c291148e 0x2a542ba8c0f877e 0x1ac40e4819b0e42)) (q (w 0x156c0868a63178a 0x27e4148806d0b32 0x3d2e23d89dc9e93 0x3bbc6b284b503b9) (w 0x119453189eb117e 0x1e1c3b18291148e 0x43435886b50e42 0x12620eec8d100da))) (q (q (w 0xe1c79688df1c5a 0x1aac35988ff0e0e 0x2ada6b2c291082e 0x3ac2498ac70c12) (w 0x38b67748e310776 0x3d240ee8d651169 0x29dc499854883bb 0x380a499c495107a)) (q (w 0x380a6b2c4df09de 0x3bd42e282371e96 0x3c143338d650c76 0x119449986271e02) (w 0x16647a18c910ba2 0x156c0ee8839104a 0x3b9442441dd93f2 0x7744298823095e)))))) (q (q (q (q (q (w 0x38d42a441dd93f2 0x27e61ad8ebc9267 0x13e42818ddd1189 0x43435a87630a92) (w 0x27dc30b806d08ca 0x141450f4e3593f6 0x30bc50fc4f90a06 0x38d4772c06d08ca)) (q (w 0xbc44394e3583ba 0x248c31284af10be 0x3cec7924ee98c66 0x141479c4e359c6a) (w 0x13e46ee8a769e03 0x1a447887b89e5b 0x3cb47808c2f0fde 0x12bc4178465092a))) (q (q (w 0x209441382f10cea 0x13e42818dc49e5b 0x3ba42328f01185e 0x140c6174dc58b32) (w 0x1b42328dc51256 0x16647748f2d0c66 0x21b45a58cee9b8b 0x3c0461784f90a06)) (q (w 0x1894178806d08ca 0x16647748dc50cea 0x37160ee8f2d1c6a 0x190a350c6a10d99) (w 0x12542584e3589e6 0x371479dc53f1e5b 0xe6c14d896e9e87 0x66c2da8b0c9e93)))) (q (q (q (w 0x2b5c5e285fd075a 0x2b5e036829308d2 0x249c3ff83591e91 0x21f445a84e70cee) (w 0x237c56b87c91aaa 0x1c8435588ff124a 0x19dc78e86b10f0e 0x105c45a84e710fa)) (q (w 0x21a47a1883910a6 0x4320eec1dd1b8a 0x20fa56bc06d174a 0x2b5c6474b0d8c22) (w 0x141478f41dd83ba 0x323e30b8736974b 0x8da6e2c61110ad 0x3bec1c24f4383d6))) (q (q (w 0x3d2e4598efb8702 0x3d3603e80eb02a5 0x2fa7a7c09b02f1 0x3d4604d81790886) (w 0x3d4e2e283b50aed 0x3ade1cc8eb7073d 0x38f27aac59d16e1 0x3d5e0f382f31cc6)) (q (w 0x250a7accf551d5d 0x3a1e2ce8e8700aa 0x85c0148251038d 0xe145d287f49eb7) (w 0x384c08386b30e0e 0xccc7ad8281049a 0x181c2ad864105be 0xbcc7ab8e870bfe))))) (q (q (q (q (w 0x2e960f384950b3a 0x3c7a7aecd5311bd 0x140c63c4f599eb2 0x18e464a88c51ebf) (w 0x199c5d2848d0996 0x2fde26f8bf6974b 0x23046a183bf1225 0x77430b8f59174a)) (q (w 0x2e9635981069227 0xa047ad4f598dda 0x1c1c3ef838519ca 0x41c1c186b30642) (w 0x181c2ad82df0666 0x260471e8e870bfe 0x22d4439859d05e6 0x7740f384951226))) (q (q (w 0x11942818f389227 0xbcc4c088571c7b 0x244c42988490b3a 0x13bc6f9491383ba) (w 0x2f742f1863f09be 0x2f7643686270c66 0x2f746f9c4f913cd 0x1ad447f87631aa6)) (q (w 0x21b25eec1070d56 0x217c5ee86671c7a 0x3d52489c91310d2 0x2cd45514bdd8ce6) (w 0x3c6430185911286 0x3c727adc1e70c7e 0x139c7ad4f618b36 0x79c4444d719ae2)))) (q (q (q (w 0x35c407c8f191113 0x237a6b8c4e7092a 0x2474273893705b2 0x17ca7adc1070d56) (w 0x3d846b84f6388c2 0x214c43e8f5b0ffe 0x385c4444d7197ba 0x385e0f3800901d6)) (q (w 0xa542348ea10d61 0x16d441087c91c46 0x17fc30388e7157e 0x368a55fc3210fce) (w 0xf545518d390456 0x2afc2c889431592 0x60453e8e171126 0x79c1908ddb0fce))) (q (q (w 0x2afe5ee84e710a6 0x17fc2ad8a8d11cd 0x38c40c0888901d6 0xc8455f87e701f2) (w 0x2afe2738bdd10a6 0x13e4173860719ad 0x79c1c18f1f0666 0x16bc3e481850cd2)) (q (w 0x29742ca4da397ba 0x15541fa81150bda 0x17fc2ad86410b9a 0x38c44448d4d00e2) (w 0x1f240c28da301f2 0x79c24a8abf0b5e 0x21f45ee866909ce 0x39dc3584abf97ba)))))))))) (q (q (q (q (q (q (w 0x3536711806908d2 0x1f426d1cbdd1ec1 0x2a340a98641005e 0x376e273818101d6) (w 0x2f744298da3157d 0x368e28a8f1e957f 0x19a446f8abf0ffe 0x21a255fcbdd1ae2)) (q (w 0x7744898abf095e 0x2afe33a8f549227 0x26525eec4950962 0x24540824d7188ca) (w 0x1ffc3e48eb100d2 0x2afc5ee8b87103a 0x19d471f491585de 0x24544348abf85f6))) (q (q (w 0x52489c1dd1226 0x22ca48ac4df09de 0x93410c4b87851a 0x156c0db899697bb) (w 0xeac1d389429c2f 0x384c0d78d2c9c47 0x3e40798e2305b6 0x35ee7148d7a9cef)) (q (w 0x212c47f89e11a85 0x1844083860f0d56 0x3c64719897a9c53 0x244a4bdc3330c7e) (w 0x1b8a0eec1dd1c52 0xe1a714c319064a 0x1cb25c3c381170e 0x1cb62dc83af08c2)))) (q (q (q (w 0x35ac1f985b91ec5 0xc7419586e29c67 0x2e1c1108e06863b 0x3d2e346832b9e96) (w 0x77648981dd1619 0x1de2489c6ab020d 0x39c51d4b0d81ce 0x304c257887c9477)) (q (w 0x77408386ab1206 0x354c4394f5b9786 0x1aac48188ff1826 0x3d6e0ee8f5b020e) (w 0x12bc7b0c93711bd 0xfec4604f6389ce 0x85a7b2c59b0be6 0x8d6140837d046a))) (q (q (w 0x8d41c3889b0bf1 0x140433285d11eca 0x27ac2a484b509f2 0x22d446f862708ca) (w 0x25e41668cd905fe 0x1c1c35887870d5a 0xccc35a87630d66 0x724168833b066a)) (q (w 0x41c355890305a6 0x7745e18f5b1ec6 0x226e57f8cee846b 0x10441f34f659172) (w 0x117c0ed854b078e 0x140436f89630d96 0x8ec1c343e789f6 0x126211dc31f057a))))) (q (q (q (q (w 0x1b2c0ed88db07ce 0x33ba0edccd90dbe 0x8ec0ed88d91be6 0xcd419982d30af6) (w 0xccc7b282d10676 0x1d8c11a83e785a2 0x240c47f87210e0e 0x1ac435986b512f2)) (q (w 0x7e408386ad0d56 0x7745e18f5b1ec6 0xccc6f98660846b 0x1ad4481876305a2) (w 0x220431381070d56 0x3d8c11a893910e6 0x7745e186331eb6 0x3d6e021849a846b))) (q (q (w 0x3ab27b1c2fb1c7d 0xb446aa8333124e 0x41c355890311fe 0x3d8c273853f06f6) (w 0x383c0bb4f678cee 0x383e222844304fe 0x3d9e7b38e3d1169 0x2fdc75e83331211)) (q (w 0x3d9c49c88df124a 0x18cc11a837b157e 0x2c4a11ac1dd1786 0x199c48483331be6) (w 0x1ad478a876310ae 0x12bc42481070d56 0x2f0c0ee823510a6 0x1bdc3598ba2846b)))) (q (q (q (w 0x304c7b04b139072 0xfb27b3cb1309ce 0x119421a84fb0742 0xa440368a471de2) (w 0xb4419a833b0dca 0x240c3908787033a 0x1ab435586b112f2 0x21f47b388b5020e)) (q (w 0x3d920cec8d11072 0x23fc1688c130666 0x2e8c1d0c6ab1206 0x11947a24f65905e) (w 0x3d162cc8f310522 0x3d144c08ef71e61 0x23fc356897907ce 0x1c1c35887870e42))) (q (q (w 0x304c35a87630d66 0x3d9408386ab1206 0xb3417e819d095e 0xf9e5e1823503ba) (w 0x7241df8a9513f5 0x240c39082d31446 0x21cc5d186ab0d62 0x67425783e7104e)) (q (w 0x67611a8bc303ba 0xb441a789271d6d 0x19dc29f837b1626 0xf9e273892511be) (w 0x354c49c8ed111bd 0x240c47f82d10666 0x41c1bd86330d56 0xb3418083e7116a)))))) (q (q (q (q (w 0x6740ee82351786 0x27aa589c4af07cf 0x3b4608388eb91d6 0x38f441e89250996) (w 0x2477c4e3d905e 0xefc2258a5d07d2 0x156c2cc8a950b22 0x36bc54a4ef7915a)) (q (w 0x3bdc6a9889b118a 0xb4416983330392 0x240c47f87210c2e 0x2e8c03686ab0d62) (w 0x77411a84951c7a 0x67658983e7033a 0x1acc33387071d91 0xa44621810710ae))) (q (q (w 0x208c5e188531082 0x7760ee8235033a 0xdec2578ee51091 0x674429882303ba) (w 0x20cecbc3046a 0x77636f868d0d96 0x2c0a11ac4f30c7d 0x4452e43e789ce)) (q (w 0x222402a8cd69137 0x2c4e2cd855b1a86 0x164c2c8844b1135 0x18a424980a9076a) (w 0x166c2ad86010c56 0x335e30888b49137 0x30162ff8c051b55 0x24746024dab8c7e)))) (q (q (q (w 0x18444604c0591fe 0x3bd444d863e9b5f 0x367c6a14e3d89ce 0x3b96273889a9d93) (w 0x125430b8e3d1b5d 0x1f9a6d7c19d01ae 0x36bc66b4e3d8c22 0x36be06f8e3c99af)) (q (w 0x185c3fd81811605 0x8ac7164ef989ce 0x21a43ff8eff0302 0x35c6d78ef90c22) (w 0xc140ce851509ce 0x37066e082049b5f 0xed400880130749 0x1b448b4e2d8776))) (q (q (w 0x124a77cc6111072 0x3460880130752 0x36bc77c4c118022 0x38402e8f4a9b5f) (w 0x36bc258405d81b6 0x335e79d849519ae 0x42a6d7c17d1605 0x3be637f86ab00ba)) (q (w 0x3a1277fc6170fc1 0x3a161f683eb075e 0x22c6b183bd0fa1 0x2b1c6ed8a8d02a6) (w 0xa8d8302 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,11438305440069153259539),(1,2576128490155799620174094440783916),(2,16913375373),(3,19949194611137382822494212),(6,119860593524869),(8,119860593524871),(9,119860593524883),(10,981897982155915292),(15,1333091880732368901),(20,8560118009301034123397),(22,125355601207437),(32,9961593119610983661583),(39,1026920227353051177),(43,126457663250599),(46,6490685541977482505021463168458761),(48,8412706204990445977757),(59,11275468937),(60,15034097808),(61,578524555094182224912445523076310490021892),(73,311994441502579288907440308268),(79,8523413693229088104591),(84,1040433780048076967),(106,7932901679850289528979),(113,9150449851205470552101),(132,18790645767),(138,62870599741582824055120008),(142,9224371956933029240979),(163,62870636581021727692275848),(165,66499000473372251483439244),(177,8228238736214193242252),(178,62870636590030026458628232),(182,67405731727066671241920652),(200,4543774787472993519448473048547464),(203,1441221704109490207),(204,1148554809747972277),(206,1139537711398051860),(207,10920927390935567114248),(210,10773132750418941878276),(211,14315123785353289572356),(212,10773348927599102173188),(213,10773348927599370608644),(221,8707908163811694452869),(225,1049447026616762533),(236,10846928735012546469894),(237,263428914341566775888561648077682767080676116606025767),(238,4516322870451773063211001960486841058456551428),(253,9150553421901131186296),(255,6004316229888901275515296751599620),(261,1121523314164293729),(262,75264413966151874183225470),(274,1585335794821365789),(275,292768063861104678),(276,307041168527758110209454997532),(279,28790497372),(281,69825901371479),(282,140754468946077),(283,12483674284),(285,11807303351597028188180),(289,10773389486384832880644),(291,126034501461787381667758092),(302,1288081173763186719),(307,8265132206217455468608),(318,108313439338637),(338,515041091128496350622567727240),(340,864796143695265936),(363,391851654649405478),(364,1720444882482896927),(388,1396149423549374502),(389,53332488126472),(398,14905446626656480772125),(405,14906410433264178700341),(406,23690649608),(408,67103315944335515105501319),(421,1720444882952609823),(425,106115691282591),(431,140200686117036),(434,140200551833772),(437,572010484829003831),(442,1144019871287656606),(443,1585336894333091871),(444,188031454339142),(447,1441187619047702573),(449,35738289143828),(452,136354743689336),(454,9482495749231985631398),(464,695798775823961747594892812343),(465,5172628533689108663350128387793016),(466,108311694327940),(467,109411205955716),(468,116008275722372),(469,124804368744580),(473,1459221259950268420),(478,125358017388676),(485,262474421489161483201370275844),(486,56630687752199),(487,99143944944950097314693188),(492,19931496456),(493,126457663250566),(494,126458200121478),(499,77380587534781985051615380),(505,15053020595190753755202),(507,112709740839044),(509,32946955232168386186657838),(510,113809252466820),(512,28790136861),(513,120406322233476),(514,1477237308465479748),(515,8523251547150365327510),(521,1657385141381210181),(523,1261144246380855316),(526,140754468577477),(530,477900472098300216167921516676),(535,202316515500080),(536,2251609936497483573855380341899308),(537,69825901084710),(539,202317387915335),(543,227057674674255),(570,140204713124045),(571,1823994134915096582),(575,1139531116677685405),(577,227056533954630),(587,9445881489759491514528),(591,3468379737512246435871),(594,14966907031),(604,1860038329325281306),(609,1004404982089474194),(625,9335169515514481582200),(629,9335065917328211648672),(634,27716468791),(647,188022595969055),(649,122407650373614628820762655),(651,144295676237479092629783422816950273032236),(652,105785658223679725256687646),(667,9371954918370892693659),(673,193520556818524),(686,15436906723),(709,9445602261634255151261),(726,180326282944580),(727,35738154598417),(728,69825297129527),(729,180333128179791),(737,13429788191944442740780),(742,130307430383788),(743,138554371571884),(752,13503584176538181550126),(757,131407076245678),(758,139654017433774),(760,2891817),(792,1144052860663316666),(808,572013783833624614),(828,572013784035098655),(834,1769950938648330244),(835,1121500773102297238),(836,9335097462319832473764),(837,1751958533056086060),(838,1823994134176776196),(839,1842008532686258180),(840,7748447747163028619411),(841,2629640),(842,56630687875110),(843,35738154827784),(844,176478864670768),(845,226505905651804),(846,3318029),(848,2416911),(849,3350799),(850,3481873),(851,3547409),(852,138555109965944),(855,3449113),(857,3514649),(858,3547417),(859,193520556802065),(860,3416349),(861,3547421),(862,2547999),(863,3547423),(865,2150183025642303197664776273780740),(867,3350821),(869,3252519),(871,3350823),(873,7121298997546828570673),(874,3481897),(876,3547433),(877,1769972931565568044),(878,14352044320389790793794),(879,1783483730447679532),(880,14499618272979467206722),(881,1819512527466643500),(882,1842030525603495980),(883,12876304794493026664514),(885,1265544484197007380),(887,3547445),(888,2548009),(889,3449143),(892,3547447),(893,9445872502353861976212),(894,828761849185247365),(900,3547457),(901,3187055),(903,3252549),(904,3318085),(906,3252551),(907,3318087),(911,3023177),(912,3481929),(913,2941257),(915,14942340130748496445506),(916,126034501605920164077404172),(917,14610298737421724516418),(918,1932099771653791756),(919,3285359),(920,3318109),(921,3318111),(922,756685010740740136),(923,1026900988382969956),(924,864771401797632064),(925,27716673606),(926,3449175),(928,3514711),(930,1134987379439861884),(932,2515281262251981717995589676318748),(933,1143994578694602878),(935,13503584176538181550119),(937,963850593599782998),(938,819735405523927094),(943,3514721),(944,1035908187637710950),(946,3416421),(947,2941225),(948,3137895),(949,3481959),(952,307042076661112988414421516332),(954,1002799137054100239357063610372),(956,810728206269186100),(957,557135889458790364289495687303),(959,67103463518288104782012566),(963,3481969),(964,1031430430090764457),(967,887296548303675526),(969,66524816048176),(970,1071983720074371111),(974,1117012568181407864),(975,170428664832031),(977,3416445),(978,56630687809591),(979,210563859578960),(980,25703202871),(987,202317522280496),(1000,138003474841748),(1005,69824827285535),(1014,8560329680133324923046),(1026,10551960982613777358867),(1027,1121500773102297223),(1028,626473226191728011716364329117),(1029,591805464999363113123472277638),(1030,463924093771915295),(1031,9408668240540568223894),(1032,75264155684703894810968198),(1033,1148557009173881015),(1034,1148557008569901247),(1035,15053034108739421585474),(1036,53332488536072),(1037,140754468380829),(1038,9335065917328413089937),(1039,77380587638366429775175828),(1040,6383334645262242160775),(1045,66524816064572),(1051,69825901346903),(1058,1657393389127606289),(1064,126457663250575),(1069,1035926876180766772),(1075,20805312567),(1079,631425893781144560574555177142),(1085,100615985537171),(1090,202326179414096),(1092,70126220951341721758015622),(1093,16913301625),(1095,15302295673),(1097,1116972980930379896),(1099,486442088821719057),(1101,5132071145447509560596825059434644),(1106,1328598175166021636),(1113,14905541226988472623148),(1119,1585447395251560456),(1124,1720444884026400827),(1129,1139540463197888669),(1131,886420685468218481171663208511),(1133,170427993366535),(1137,1441187618913443871),(1138,188023401332823),(1139,626473226892776309469433274421),(1140,140204578291884),(1141,18858385500),(1142,855785096552554646),(1143,1720444882482815007),(1144,9445602261634724913297),(1145,139654687866966),(1146,436900846740570182),(1147,51682885550088),(1148,60480052191270),(1149,108313439240333),(1150,1540284404713701407),(1151,3383639),(1152,56631157776422),(1153,3383607),(1154,34088551759880),(1155,18858098743),(1156,4161200148),(1157,1720444883153903647),(1158,3121505),(1159,1071984270166614182),(1160,210015244574782),(1161,3375124),(1162,1139532215585308700),(1163,6308945928),(1164,188574767759422),(1165,1153061709319864540),(1166,3383679),(1167,1148557009912430812),(1168,1157564209166024768),(1169,1157562001754161216),(1170,140204712886465),(1171,9150310206077084893214),(1172,1157565308677881920),(1173,1157562001888608320),(1174,2555846082063747991168796903096350),(1175,140754603188444),(1176,20871651420),(1177,495449291633590320),(1178,572013784035213392),(1179,140204712927452),(1180,1157494381789249600),(1181,24092926039),(1182,9408668240539762811030),(1183,9408668240540568117398),(1184,2892119),(1185,8560329705973257527465),(1186,2892097),(1187,3579091732649453518896),(1188,154489907298366),(1189,1153061709319979213),(1190,27716804695),(1191,1720444882952658999),(1192,4685968442362645954608),(1193,35738154885151),(1194,292768064330924070),(1195,106115355779241),(1196,111234163051921926785728560),(1197,70126220762169645747732615),(1198,126451018555440),(1199,140754468831411),(1200,226505905651792),(1201,262470492037476332793191841836),(1202,101167217746067),(1203,12349513875),(1204,109413554888838),(1205,495452590168531014),(1206,855785096552300691),(1207,1153060607593160878),(1208,96720817879224513078886439),(1209,101167352160404),(1210,180325276221481),(1211,105015844151461),(1212,3416373),(1213,519993997103417596593592936390850587705471),(1214,8781695141206178586793),(1215,210560839303216),(1216,1148557009912398008),(1217,1153058409375244457),(1218,140754468700269),(1219,3383655),(1220,9335052421375286984858),(1221,17114833121),(1222,572013781887467568),(1223,27716730967),(1224,23690199127),(1225,53332622893136),(1226,69825498636368),(1227,1044961022799282309),(1228,27716411430),(1229,571992890495336486),(1230,2293801),(1231,2629913),(1232,51682885427238),(1233,292768063861104657),(1234,5152286701149998147341654684778638),(1235,170980367065158),(1236,125356406186036),(1237,69824827367455),(1238,123323420671528301392281666),(1239,1441221704109391903),(1240,3449161),(1241,436900846270709768),(1242,436899746759098376),(1243,436900846270726152),(1244,1153061709319880926),(1245,170982581846078),(1246,77077802650529023699435670),(1247,8117346602589449519249),(1248,27649646686),(1249,9298203974172413624516),(1250,8560320698773063245988),(1251,1148554809748234424),(1252,3449129),(1253,101167217918085),(1254,115461875466333),(1255,9298203974172413624453),(1256,828762948898160788),(1257,3023129),(1258,1441221704109449264),(1259,9335097462319832735908),(1260,194072325898302),(1261,572010484359217183),(1262,1126024165750956215),(1263,1153058409375260853),(1264,22952861783),(1265,9187302802008508194966),(1266,2629652),(1267,23623114846),(1268,194068164886588),(1269,23623114844),(1270,3375145),(1271,35738154827817),(1272,139654889193525),(1273,67707446749699107198189704),(1274,53332622893126),(1275,125356539822133),(1276,9445881522746383933623),(1277,125357210992693),(1278,136901480063124),(1279,55617266207346330241761414),(1280,193520556818449),(1281,1787965337157812228),(1282,3514697),(1283,3578974621465345032200),(1284,3578983638010448625672),(1285,180876911181872),(1286,1153027619828392103),(1287,1153027619224346784),(1288,77077212197062438848536726),(1289,18790817809),(1290,101167217917973),(1291,1026923531727184040),(1292,101167352160420),(1293,1441220604597878829),(1294,9408965508355497320607),(1295,76471199355393227235000372),(1296,180326417088520),(1297,180326417088553),(1298,1121496924677243028),(1299,436899746759081992),(1300,8117553768722198667412),(1301,180326417088580),(1302,495455339148984400),(1303,486442092244631600),(1304,9482747975546707083364),(1305,75566055071195379098968221),(1306,9408830389920510238877),(1307,136901480063109),(1308,138550679355445),(1309,990879889623326867),(1310,2695176),(1311,100067639189659),(1312,43985162895368),(1313,136901480063140),(1314,11275468809),(1315,53331011903508),(1316,436899746758688776),(1317,2433032),(1318,47833453879334),(1319,35738289045524),(1320,62870636653085369849487502),(1321,1396151622304055327),(1322,1153061709319880894),(1323,1153058409173942441),(1324,9187442420738211446838),(1325,124258908332187),(1326,117661570228358),(1327,436896997980028959),(1328,18790916115),(1329,26391030841364),(1330,9482770505089715798069),(1331,162730942472230),(1332,18790645765),(1333,18790916101),(1334,138555176681568),(1335,53332622753800),(1336,138555176222816),(1337,138553766936629),(1338,572010483352567839),(1339,9371909852130196578344),(1340,137454121574547),(1341,202317522141229),(1342,824246153520529555),(1343,8560320698774472663204),(1344,1661854653530554376),(1345,1441220604597764125),(1346,35738154827796),(1347,1153027619761234080),(1348,180324604715016),(1349,9408771818932743168154),(1350,626466576952146173717418057876),(1351,210015244574814),(1352,59378191638545),(1353,1144019871287582878),(1354,1121523316177813670),(1355,117658348609669),(1356,8117346603139205333137),(1357,77077544414117043620905126),(1358,9150553435095270719608),(1359,633901773084789919550507647136),(1360,896317493198864519),(1361,139654017376430),(1362,8117346605888185802900),(1363,495455339551440944),(1364,8781695141208258961583),(1365,77378373727311667765043360),(1366,69824827482160),(1367,1153027619828261009),(1368,71937838568131166416920721),(1369,138001058799764),(1370,1044962122310148135),(1371,8523224525002509770911),(1372,8120885318),(1373,8120942679),(1374,42041865968848337170699733651432906900),(1375,1139547610426122409),(1376,140754468831457),(1377,9408708773487305965734),(1378,210015244132399),(1379,66497340320449363042345108),(1380,1044962122310688903),(1381,180326417072136),(1382,8560320698771720708229),(1383,1153061708313157822),(1384,77380661366797577248817318),(1385,124806919266468),(1386,180333128056873),(1387,8120508436),(1388,1022418282630906004),(1389,9445881521095975510191),(1390,1067447680156934276),(1391,1477224662806372369),(1392,549700692145356836058130727057),(1393,8449437547608159715461),(1394,1076461478293684399),(1395,77078356174456670255489192),(1396,828762948898250902),(1397,572013783363747857),(1398,1657394489109307440),(1399,1148555358832672879),(1400,828762948696850495),(1401,67102172214685994126139542),(1402,130307430383781),(1403,9335097462319832539309),(1404,1153060607593128101),(1405,1148524020133961878),(1406,1134986279256465449),(1407,22953058391),(1408,77379554359465331444252831),(1409,77380587534779236272545940),(1410,623980117149097099099533393950),(1411,495449289687285808),(1412,572004985794330655),(1413,1130533264211607716),(1414,6641535013599545688116),(1415,9445881505701738938527),(1416,130307430523045),(1417,5152304036844868624546789428822175),(1418,77380587534779237883355304),(1419,106115355779217),(1420,869295894964731967),(1421,1612349146650828841),(1422,1612358492499664937),(1423,1720444883154198590),(1424,15053020599039849799746),(1425,139104060407987),(1426,1950110319858933786),(1427,1657385142790520909),(1428,911234490275600572310266429481),(1429,1585320401323122719),(1430,9408654724793481027741),(1431,1720444882952527919),(1432,175926223011881),(1433,1148557009912373421),(1434,8523220018653901873302),(1435,968373436358566035),(1436,3547144),(1437,8120967262),(1438,7121262956098378498064),(1439,7121271975400583717014),(1440,7932969247590541836447),(1441,74961333785352945877303326),(1442,1585336894333083677),(1443,140754467790941),(1444,196821105041478),(1445,869299739899117598),(1446,106115154485412),(1447,130307430523052),(1448,77078171589914098054824056),(1449,9445881522749135503480),(1450,1585447395251576900),(1451,99517748903973),(1452,1040432131384615062),(1453,1153060607593136300),(1454,1126024165750907027),(1455,1148557007630377119),(1456,991273),(1457,139653278580857),(1458,125356540370998),(1459,2293909),(1460,981897982156210240),(1461,725166955476254736),(1462,125357211459648),(1463,1720444884026662999),(1464,1153058409375260841),(1465,9150589481488032718968),(1466,53198639737299335484866695),(1467,14093884489946423025695),(1468,125358687854678),(1469,62870636594536924620849285),(1470,5152348603593309358403423781118078),(1471,1148557008100139198),(1472,202326045212752),(1473,9445881489758954447005),(1474,53199119357155448965939336),(1475,14906410433264178700348),(1476,869299193969549462),(1477,24696938576),(1478,1657384042876239951),(1479,118205620953129),(1480,140204713017537),(1481,572008834085142576),(1482,18791702536),(1483,9150449851205470683284),(1484,106115154485396),(1485,9445881522747390484639),(1486,9298127387684947132540),(1487,9445872513899271127212),(1488,1612482187558133839),(1489,18790817812),(1490,3514388),(1491,15906668685),(1492,119687567288490562035482690),(1493,20605184100368234123130393486312914948),(1494,140754468700339),(1495,9445872497403442266260),(1496,120960709066900),(1497,180325276237865),(1498,1441221708136063035),(1499,887310293809660038),(1500,1441220604597854239),(1501,18790817799),(1502,1026940575633997924),(1503,120960708026389),(1504,9297974246605583335548),(1505,991252),(1506,216195324518236168),(1507,207262640013320),(1508,8523251546600273789063),(1509,65893578449967793822720146),(1510,990910128676315293),(1511,138551350992960),(1512,68916704534140921744228452),(1513,6510313513),(1514,981902380337037398),(1515,9445602261634725052591),(1516,8744747577974843482260),(1517,1950128466028929083),(1518,71637414880632635242348680),(1519,122060220711062),(1520,122060220317767),(1521,1333157301674344456),(1522,1589891629169811464),(1523,8117535719684710203400),(1524,1657385142253649997),(1525,23624130657),(1526,5369266184),(1527,8781690634858913194150),(1528,1477236207812411397),(1529,106115154485405),(1530,3800344553700622368776),(1531,1139547059999326328),(1532,10920936392636995239944),(1533,4161200136),(1534,1117012568180719693),(1535,138555109081189),(1536,1914056232663285768),(1537,18858041382),(1538,124830852181158246394609751),(1539,1400689309610598431),(1540,2293767),(1541,77078356174455570743861416),(1542,1265534037829910536),(1543,180333263233032),(1544,8412706209390170570900),(1545,170432825663543),(1546,2941239),(1547,122408425186410819356295234),(1548,119688342092277903713206338),(1549,238048428613670),(1550,227057674862654),(1551,140204713124076),(1552,26391030841352),(1553,35738289045512),(1554,53332622835720),(1555,123159329734855),(1556,1585335794821480477),(1557,170435509993527),(1558,999917328870326343),(1559,436900846270316552),(1560,99515802632220),(1561,138553767215134),(1562,21542453303),(1563,138551350829120),(1564,138553767493696),(1565,1026900988382969981),(1566,1134987379439861861),(1567,227057674494007),(1568,70126220951332925597876358),(1569,69823350890544),(1570,9445881521098660233422),(1571,9445881522747927675086),(1572,136902083264576),(1573,139654889193573),(1574,139654890029182),(1575,8117490718327281189009),(1576,138553767673942),(1577,101167217918109),(1578,125358687887446),(1579,130307430326404),(1580,4685909887870774411272),(1581,8412665656650008526989),(1582,1400642026651025416),(1583,139654017458350),(1584,70126220726137000102527111),(1585,10551960984264655495182),(1586,1396172513696210991),(1587,68010120926460533521105029),(1588,1585320400517718047),(1589,122106193731505510781788213),(1590,9408961004756541432034),(1591,6198817630840223883304),(1592,3088737),(1593,8744788136213368578196),(1594,515044718053547161499015979150),(1595,233662126604368),(1596,53332622934103),(1597,9408978994412817670304),(1598,77380587534759446472704168),(1599,1657384043010195473),(1600,24025817167),(1601,14093884486097931083807),(1602,14093884486098132410399),(1603,495449291499372592),(1604,194071185162320),(1605,1139548160047939757),(1606,120960977502356),(1607,1026900988382969909),(1608,9187550532977523703905),(1609,1585320400987488287),(1610,1121526065091354820),(1611,111230362923552006816268357),(1612,6752265023136403062824),(1613,815243901531111464),(1614,9187519006128649724039),(1615,1139532215585603648),(1616,140204713124060),(1617,136900472651816),(1618,69520245219352135872135336),(1619,140204712665245),(1620,202322018680940),(1621,1121527164602982497),(1622,1153058409308528824),(1623,153935184896008),(1624,9445602262734303633553),(1625,633902376256387107108145233950),(1626,77380661294714143680905388),(1627,7121298998648018034833),(1628,9408965514402811355326),(1629,22012264465),(1630,3691323430),(1631,47834125090824),(1632,572017632728301606),(1633,22952075351),(1634,68725987041367),(1635,196819964190807),(1636,1126026915805282482),(1637,8117454689530262225029),(1638,139100570427549),(1639,8117513249521168261254),(1640,1148557008368713906),(1641,139654620758117),(1642,1139548161390117057),(1643,42540427928835113841530887830573072437),(1644,67),(1645,991299),(1646,1148557009174118590),(1647,175926222954541),(1648,9445881514501254799550),(1649,70126147096801536703266948),(1650,139105000063133),(1651,25300754502),(1652,9445881522747860566175),(1653,1585320401323089951),(1654,1121502422235496596),(1655,1148557009912316094),(1656,35738289143863),(1657,1657385141381111849),(1658,170432825581599),(1659,77379554490089513994952861),(1660,130307430326444),(1661,1441187618577842207),(1662,423374102791970842),(1663,8523395679382683246727),(1664,71637304344289428509073540),(1665,9408970018003512787175),(1666,2293777),(1667,1914090322020401200),(1668,8191322758109539254407),(1669,193528878342224),(1670,139104999415917),(1671,238048629940255),(1672,8302025731200729170068),(1673,1144031963700273247),(1674,1040457421158785193),(1675,1139548159779504321),(1676,9408852908469007302810),(1677,1153061706366836926),(1678,202317522018321),(1679,2695489),(1680,207264854622246),(1681,1720444884026400823),(1682,4685968444013859700798),(1683,1153058409375342773),(1684,1441187619047645213),(1685,140204712927389),(1686,70126220762173494038659208),(1687,9445746397716004733009),(1688,1148557009039925468),(1689,8523224525002509721750),(1690,100617462030484),(1691,1031424932129874068),(1692,139654017433777),(1693,9408884439712303276198),(1694,9408965504507206557855),(1695,2150175605558518084890695901233196),(1696,887308094182588581),(1697,1040457421293019305),(1698,1121496924677243037),(1699,99516138307731),(1700,9445881522748464226476),(1701,125359358943328),(1702,4697784337),(1703,8449626711987856973988),(1704,16040902799),(1705,188025011970135),(1706,188025011888159),(1707,136354744500320),(1708,138553498476640),(1709,1445725305213296671),(1710,8523251547150365376681),(1711,7010555477762455486575),(1712,1148557009912447198),(1714,1139532215585407016),(1715,7464233776522707283905759834374210),(1716,571992890830938160),(1717,1720444884026613847),(1718,2576128491667288936085707345477676),(1719,13577375647635077586992),(1720,8523620439),(1721,124809335308436),(1722,193520556818509),(1723,252559716987521837668862312452),(1724,71939646596753318401589398),(1725,9371986446865275478185),(1726,8412679160296561352741),(1727,1008926177124515936),(1728,1044962118283944007),(1729,9445800424966601416864),(1730,125906363785385),(1731,119687567288493311217205314),(1732,9408965508355497320620),(1733,990907379897245829),(1734,124807321968794),(1735,1657368647431487533),(1736,1071984270166507591),(1737,1157564759124418752),(1738,117661570228361),(1739,10920927384338698674184),(1740,137454121533589),(1741,1071984270166999175),(1742,8191322758105713942663),(1743,188029843783767),(1744,37782953658532082238308398),(1745,69824827088916),(1746,4685968444013389815863),(1747,9408965514403885097150),(1748,1333091880732491793),(1749,63477574016715954998033748371801096279),(1750,1062977070778040357),(1751,633901773084911502994940526737),(1752,69217054412140212074381445),(1753,1062975421308764293),(1754,855785096552554662),(1755,15089914069593136472110),(1756,227056064118871),(1757,20771337592410081520240230993746149422),(1758,162730942472228),(1759,33551491928950896100589612),(1760,792371088051610305247890808840),(1761,626466576952146184164456439976),(1762,139650057355385),(1763,869283249305419806),(1764,1657384041869484049),(1765,140200551743647),(1766,202317320691753),(1767,8560329705973257527431),(1768,7121271975400583823510),(1769,9335083949869669654692),(1770,59847953106111429574983815),(1771,1783483730447704105),(1772,14610298723676822274079),(1774,1148557008100139191),(1775,9445881521098123124919),(1776,626467786025566774630070681732),(1777,11806335077677747380245),(1778,5192866369290580291373765932417184),(1779,633902377621486702610177392800),(1780,981897982156111924),(1781,7010591510957722427527),(1782,1657384041869484073),(1783,14905446628856175190060),(1784,76473782489603822134206612),(1785,23624147041),(1786,1135026966690889852),(1787,77078356079875578978869396),(1788,1035947774888738918),(1789,1153061708313157854),(1790,9445881489759290073248),(1791,869283245211238428),(1792,9445872497403643732116),(1793,981897982156013608),(1794,633902378470167539337812926622),(1795,14905446628856040955950),(1796,6198808639032118452264),(1797,563016478237376571),(1798,53199193144132843315757192),(1799,34730280319139297086324911542025560206),(1800,66497340266405617623793809),(1801,105015642783903),(1802,633902378470176560832933511326),(1803,1044962122512277637),(1804,106115691372716),(1805,1657381293090275375),(1806,1139547610493231285),(1807,11438305440069153259526),(1808,626465669077023212141118128158),(1809,70126220757662196286144644),(1810,8264965591174996852832),(1811,210015244238895),(1812,14905446628856040898589),(1813,8302039248048468779060),(1814,125908712800453),(1815,1477231810236170308),(1816,9150409306713055330424),(1817,67798376576661560823769888034120122434),(1818,140754468831389),(1819,72241804224151581202047130),(1820,235304012013662),(1821,574468863360720706075104714918),(1822,136349911261212),(1823,1153058409308160169),(1824,9335097462319832473769),(1825,9150598490336890331256),(1826,9150598493085333971064),(1827,69824827482120),(1828,1153060608197492910),(1829,7121298997547969519761),(1830,23690272855),(1831,9408961000907847622825),(1832,77380550483645308269215760),(1833,76170886956420411942076580),(1834,3023169),(1835,1148557009912365228),(1836,70126220762169095992148113),(1837,56631359144023),(1838,9408979025202364457129),(1839,828761848916811924),(1840,56631359103055),(1841,77682892871240829436764310),(1842,196819494035503),(1843,616564265785070718620582330505),(1844,24763727889),(1845,9408965514402811355295),(1846,122113314269300151913152556),(1847,4362584081),(1848,175926223028271),(1849,1148555357825917087),(1850,14093884486097461321759),(1851,574474000741979680196294533256),(1852,18858434647),(1853,9408956494009484279928),(1854,77078356174452266839498807),(1855,9335183032362221281449),(1856,196821105041495),(1857,631424986385772032009985843350),(1858,446468079719961639672241948649216935002116),(1859,75264155684703895750516887),(1860,636378257774015576790543966358),(1861,194068164870192),(1862,3579082725450198777904),(1863,7342632904285098229892),(1864,9408961001455388909737),(1865,20805115959),(1866,9297983259302731743356),(1867,69823915520293541906776200),(1868,56630687957000),(1869,1153058409173934249),(1870,89162190343223924555874370),(1871,175926223028241),(1872,233653469315120),(1873,102266461036689),(1874,77682819079699906169593920),(1875,175926223011885),(1876,1130507972356915350),(1877,1657384043010334737),(1878,77380587498735597859971232),(1879,633901773822614611312606175319),(1880,626472620400485963268558086175),(1881,1477234008789229576),(1882,9445602261633785389213),(1883,9445872497404247736480),(1884,233662126358576),(1885,77380661434362019100475585),(1886,1153061709319626942),(1887,233653603672112),(1888,9445602257235940212895),(1889,1121523316177813543),(1890,1121523316176773159),(1891,633894820470041539474336661672),(1892,103371681004237779574177879),(1893,1121502422502916148),(1894,168797668231353643618488548762674710757380),(1895,1076487318427615404),(1896,6510313492),(1897,8560329705973257265287),(1898,70124818818631641123307656),(1899,77077581330138582339649705),(1900,8560329707621518287023),(1901,9371990951566763212966),(1902,7121271975400583823526),(1903,9335178526562966929580),(1904,810742502202318983),(1905,9445881522747927412910),(1906,5132071145447509583114823196287124),(1907,5192928284426173528085037966876712),(1908,9335174025154040168502),(1909,2150098845719558045365482201071620),(1910,144290691023950803611259243151416832868356),(1911,436900846270488596),(1912,53332622516244),(1913,628943666177924521372056740014),(1914,1153060608197492909),(1915,3657666619691253345022654584600287157351612424),(1916,1020100979676933127932691685397),(1917,14906410421716555120693),(1918,3578974621465344909317),(1919,125354794983452),(1920,436896997979709460),(1921,35738154770452),(1922,1148554809681158351),(1923,5192910944804508034723052925460600),(1924,35738289102896),(1925,170443093237767),(1926,21542395911),(1927,3547153),(1928,1842030526073356337),(1929,8818584116408188526726),(1930,227057674756183),(1931,76773541770015293968515198),(1932,140754468757724),(1933,77077581330115492394139817),(1934,136354743648309),(1935,6308945940),(1936,98967321214985),(1937,125359358738485),(1938,136901278040116),(1939,98964100350004),(1940,139653278580789),(1941,125355600289832),(1942,16644833367),(1943,348491518001420816473666465092675322585108),(1945,572010484828807188),(1946,3547156),(1947,2891796),(1948,53332622835732),(1949,16643792983),(1950,1153061709319733357),(1951,125352379416629),(1952,136900472733736),(1953,1040433780786299047),(1955,140754468700379),(1956,77380587498735597859897489),(1958,990879889489010821),(1959,67103020796430335752716433),(1960,512564606734553706001419346056),(1961,1139536614974398628),(1962,1153058409308151977),(1963,9482747977199800098966),(1964,2531348),(1965,188022327140359),(1966,12618716997070181113943),(1967,69825498677335),(1968,9335169517714444107896),(1969,1153058409308233897)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2743080,get4 s2743080 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2743080 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x319a6b1c05505c9 0x2b840bb8e310236 0x8ac0c080990532 0x28f4742436986d2) (w 0xda43e4846900d2 0x60458988c1151a 0x143428a85110ffe 0x384322849509f2)) (q (w 0x224446884e701b6 0xda606b80df0fce 0x60478e854d1625 0x37c3f38645092a) (w 0x17c1e388f698cf 0x1a346ad832a9bb7 0xda463387ff1bb6 0x21a4468889110fa))) (q (q (w 0x67406d80e10c22 0xda666b86450d02 0x243c07c8f130b25 0x7ac55b8af30c0e) (w 0x7bc07c805898cf 0xe9403b83d50142 0x124c04480831c5a 0x180431481531476)) (q (w 0xe9203bc809158e 0xacc07c84930776 0x1dc55b8af30c12 0x169c6338a8c80ef) (w 0x153403bc18100ee 0x14544c78ef88113 0x35c24a80890ffe 0x1f9c44888d109ce)))) (q (q (q (w 0x21a443e883901be 0x1a041b483050c22 0x2860ce8cd70c8a 0x3b921b4c53f0961) (w 0x63431f8b030b8e 0x63475b480991a6 0x23ec70c8f4891a7 0x12c255bc15317b2)) (q (w 0x18042498ab7031a 0x1f9c2798e350c7e 0x35c24a861110d2 0x2ade050819d01be) (w 0x12c2633c70d0765 0x12540508ab70cee 0x4cc396884a8143 0x2e1c3958b13026e))) (q (q (w 0x1eec23b8a03030a 0x213c322806900be 0x42c06e80d91086 0x2ade24a84f90a1a) (w 0x23fc48e843f1b56 0x1e443cc87090d6a 0x1fc40f3861b0f36 0x1f5427388411356)) (q (w 0x356e5b0882299af 0x214c41f819d19ae 0x2c4c1f34cd78142 0x182459a43e78302) (w 0x107c213849302da 0x3b246028a8d0c76 0x23fc1f384f91c56 0x12540f3861b0f22))))) (q (q (q (q (w 0x263a0b6c4e70c8a 0x186c03b879109f2 0x35c24a816d060a 0x26ac3f8883f033a) (w 0x28427388531082 0x3cec424407799ae 0x1de050807702db 0x23fc21f8ab70931)) (q (w 0x1e443cc87090d6a 0x26ac3f8861b0f36 0x22cc5dd847687cf 0x1ad41c38385064a) (w 0x186c148879b0e12 0x210c42783e71046 0x1eec2aa811487cf 0x42c0c0805b00d2))) (q (q (w 0x6042738b13151a 0x1e6c35a854d01ae 0x1fc432284950c36 0x2a361f387d51356) (w 0x1f5454683050111 0x125434084e707ce 0x20fc322819d01ae 0x214c42089ab0fe2)) (q (w 0x212203bc0770142 0xdec50f85151c42 0x267441140899576 0x356a50fc6b507cf) (w 0x1dc429883f0112 0x7ac60240778142 0x18a423d8a328113 0x364424d40a189e6)))) (q (q (q (w 0x2f4042879d0bce 0x390456382990132 0x13cc78e855b0b36 0x13e40508e430302) (w 0x1bdc3a082d90ffe 0x1f9c60986f90f62 0x22d419f8e6f0f92 0x22d40c08e1103c6)) (q (w 0x1ffc19f8e6f0f92 0x304c37c87b105b2 0x1d0424c87e709e6 0x1d046a98c130dee) (w 0x184443e8c130dee 0x7f40e78eec8143 0x1b5437f82bb00ba 0xa4437a89031ad2))) (q (q (w 0x234443e88391826 0x336406b80a10c22 0x17606d80e101be 0x28630d8c3f0f21) (w 0x67402e88531082 0x19dc404405d80ee 0x24647ae41fd89e6 0x42a15dc5030c8a)) (q (w 0xd344d08d770076 0x336478a86ab0576 0x7e40fe88b50a06 0x234a0fec57b092a) (w 0xa6c70848098cee 0x284c0bf87c9072a 0xaec199834f0ffe 0x1aac2798809116a)))))) (q (q (q (q (q (w 0x202445a8503131e 0x13cc0fe83011072 0xb3406b86110fce 0x38406f807700ba) (w 0x13d20fec19d01b6 0x61c75682bb8666 0x1e4447f8d550fe2 0xc0627386770c36)) (q (w 0x1e42469c4f50f21 0xc04424861b1e2a 0x1740fe88531ab6 0x3c543ef405d80ee) (w 0xb7c0158e7680ef 0x3e440886071ae6 0xbcc0f387f91c4a 0x217c16c8b711eae))) (q (q (w 0x167425784951dd2 0x7f647f8d53123a 0xc062ce8f5716e1 0x3cfa0fec0d703f9) (w 0x217c1808e870ab6 0x279a48cc4af0c32 0x7f43ab89190a06 0x7f602e819d092a)) (q (w 0x1f7c03b85030d35 0x12bc0fe84cb09e6 0x1de02e819d01be 0x1acc36a87071b81) (w 0xa44036810b0d62 0x7240d18ef683fb 0x1a6e4178a67040a 0x12bc43981fd105d)))) (q (q (q (w 0x246603b805d033a 0x24624e0c5031381 0xeb454849199ae2 0x18040c484930f86) (w 0x38d431f8eb70b6a 0x1f7c41782f109e6 0x28ce257867510be 0x270406b80df1e2a)) (q (w 0x246406f80d71466 0x1de03b819d00ba 0x381c7a68a3b0ee9 0x95c678817d1162) (w 0x39bc3e1817d1c22 0x336406d80e101ae 0x1fe406f87df09e6 0x304c37b87411aaa))) (q (q (w 0x1dd655f8873067e 0x1bd436a87210d35 0x20bc0368c130522 0xd4c7a488fa8d37) (w 0x1fe46ff815317b2 0x180424987db0fbe 0x21cc4918e350c7e 0x35c31984950d36)) (q (w 0x1dd406f87df09e6 0x12bc0ce805d00ee 0x3c544b0407780ba 0x1de6b880768d37) (w 0x1dd62578d711091 0x237a02ec07700ba 0x38f425886111a56 0x67406f805d092a))))) (q (q (q (q (w 0x2466313823480ef 0x15246ba803d1d99 0x23f42878ceb0216 0x236444c8d131006) (w 0xac6964961892a 0x3e43a58d730066 0xbcc18080f31d0e 0x1b646e049c18b3a)) (q (w 0xbc475b4a338e12 0x7f4495888102fe 0x18cc24a89c1107a 0x35c06f87eb09e6) (w 0xa7c54b81c69383 0x79c6a1821d1a5a 0x1f342ce82f30602 0x16c0368069107a))) (q (q (w 0x6744e08076951b 0x2a3408549c180ba 0x23d43b183bf0d6a 0x119424a8d130a92) (w 0x1dc25788b91382 0x383c23849c180ba 0x2dc67880850666 0xa6408a81e31c0e)) (q (w 0x384404c822b04ae 0x1a434687cd02fa 0x226446c805b00be 0xcec66f81da822b) (w 0x1d8c16882d3066a 0x240c47f87210e0e 0x1aac35886b30d6a 0x23642bd81150216)))) (q (q (q (w 0x2afc44088b903f2 0x392208ac4f3095e 0x18a4213859916fa 0x18fc78c81531606) (w 0x24ac440817f1c6a 0x20f40fe84f30c66 0x1dc06d80e1022a 0x67406f87eb01ae)) (q (w 0x45602e89c110da 0x1acc3a0875f12c1 0x280c6eb85fc83b7 0x11946ed883d0b6a) (w 0x24ac4408f631c6a 0x1e2c168879f068e 0x344c40181db0dee 0x1fac4e0886d022a))) (q (q (w 0x125445c88d91132 0x38406f805d0c66 0x67403b84af01b6 0x37c23a8014822b) (w 0x2e6c75e852d1232 0x1f7a0edc66706da 0x119461243479232 0x1f4c4b0c50500da)) (q (w 0x37c48c89c18f9e 0x37c7aa81db068e 0x35820edc667095e 0x24ba1a3c5e30a6a) (w 0x199c48c80df122a 0x343c3b14a8d868e 0x2afc2a487d9156f 0x1f3c28289c108ca))))))) (q (q (q (q (q (q (w 0x2a3411a87df0fae 0x454313866703b6 0x1dc0ce80df095e 0x215c4c5816c80ef) (w 0x27aa08ac07700ba 0x37a20b6c61b18e2 0x24bc42b41db89de 0x76e26f81da9383)) (q (w 0x215c33383471382 0xf842dc87289383 0x4bc0888e850e56 0x3c1450181591096) (w 0x37a406c80dd0666 0x137c27787d51c2a 0x26c465084cb09e6 0x1d8c3ac875b0d7e))) (q (q (w 0x23d42a483c70782 0x210c427849508ca 0x1fc428288570cce 0x12bc424805d1382) (w 0x17603b819d022a 0x3842088c50d0931 0x2d145d4411582fa 0x1272097cd750a92)) (q (w 0x8477e419d878e 0xf1e26a89628043 0x16e62328291128d 0xf542cb845300b1) (w 0xaa654982a88e53 0x41a4a3c0950171 0x2a360e889c19806 0x1aaa55dc0df1e3d)))) (q (q (q (w 0x100437b4b139b72 0x37c546440185a2 0x5c429b8178951b 0xc5229bc0991ea2) (w 0x183c45d4125824a 0x2df630787fa862b 0x2ea617a81ad0585 0x1e7a602c6b51425)) (q (w 0x1a43e44cd79206 0x27b627a89ec99bf 0x315a687c47b0c15 0x31467e4d2b8016) (w 0x356e17d8a5699fb 0x125470a84df0c7d 0x150a6b4c6270a7e 0xccc16886f70ebe))) (q (q (w 0x35a4313863f0996 0x364620080148a87 0xd6c40a854313ed 0x2a343fe45439ad2) (w 0x35843e787ef0bc6 0x36442a184f90a0a 0x11d440a835b13ee 0xccc313863f09be)) (q (w 0x23f22a1cd69194e 0x8b41b849419282 0xdb415b49f78456 0x2aec77f4a8d86ce) (w 0x2aee67784f9194e 0x441d480f10925 0x17147168013001a 0x329c48d8abb1ad3))))) (q (q (q (q (w 0xd84677852d1d7a 0x36465d18d649577 0x364455f8cc71bf1 0x1d8c3ab86b5130e) (w 0x245406f84650a8a 0x329c55d84cb09de 0x33bc29684f91d7a 0x189c1b08da70ba2)) (q (w 0x31ec0b4893c8a8b 0x24561b08cef05e2 0x14b42a284751bd1 0x15161b08cef1d7a) (w 0x240249ec34f0801 0x22ea55dc2df0392 0x20344014c7b8c2e 0x1bae375810c9b23))) (q (q (w 0xfaa6d3c32101be 0x3a4c2c94a3d947a 0x36e615187cc9b57 0xf14526c1d11499) (w 0x375e24685789b83 0x174416a8c151635 0x7446778d610666 0x180c57a863c9637)) (q (w 0x123c6768c158596 0x376e17b8b1509de 0x9e421384190321 0x1734109839706ba) (w 0x2ea41618957046e 0x190c75b86030c56 0x64617c8d2719aa 0x33b41158603173d)))) (q (q (q (w 0x644277848f1cbe 0x105a0c8c2f91036 0x35fa109c34f120e 0x4a220bc4df09de) (w 0x2e7e0bc8177019a 0x179c0f683d50b2d 0x6d430182c283db 0x2b026fcc2f50c7e)) (q (w 0x18fc3018ba90b9a 0x34e42c84ba989ce 0xba46e14dff8736 0x38565e581509c23) (w 0xe8606f83a1020d 0x217a6d3c1a31b4d 0x369c4248c0b17f6 0x3886456882f00da))) (q (q (w 0x381416884f9134d 0x397c1e2860b1ce6 0x123c24288af0aba 0xe8442482f91c7e) (w 0x3af41998e210c4e 0x105c27987df10e6 0x105e19e89088743 0x1aac2ca88ff13c1)) (q (w 0x269e482810b0392 0x152a4f0c51511ed 0xe12702c45f09aa 0x1d5c67542838506) (w 0xa0a710ccd719d7 0x3745d542838686 0x38ae1b087ee8687 0x3af271ec6191e59)))))) (q (q (q (q (q (w 0x18642584e49902a 0x326c0f68e029d0b 0x18fc37d8b5b0c52 0xa346f74ead8ab6) (w 0x4ea764c3870702 0x1ad406e810d0032 0x3b46fb40198d76 0x316c0a9413b89e6)) (q (w 0x1b9c26c46bb80c2 0x316e29f8e3c8dcf 0xec603283b11595 0xe1a6f8c4f31be1) (w 0xeca144c3250512 0x119451083e500ca 0x1784110877080cb 0x1ddc03283c51652))) (q (q (w 0x16ac36e86e10e1a 0x32da032c4651ace 0x156c2d24221855a 0x16d40cd85770af2) (w 0x2b7c2fe8205075a 0x21323bbc29300d6 0xaac6684adf8c22 0x37de26a8baa996f)) (q (w 0x15242a384cf1641 0x39c619d8e709d9b 0x1c9c772cec91c52 0x3bb67148ec89dd3) (w 0xfac1f2801d0765 0x31c6638861a803b 0x3bde3f98ddd0fe9 0x26e42f18c9f125d)))) (q (q (q (w 0x36ae1df8daa993f 0x1b9a77cce051dd1 0x17ca77ec5f3082a 0x3bf42a54aef95de) (w 0x1e5c3c387990ebe 0x3bfe1758ccc9dfb 0x3c5a789c23310d9 0x6d45a64f1781e6)) (q (w 0x3cfe62d8d4a9e63 0x339e30d83c519cd 0x11dc7144315862a 0x339c5b088329e8b) (w 0x28d623d8a349e97 0x2fc27abc0f905cd 0x11dc7764bf180c6 0x19dc6fc4f5d820e))) (q (q (w 0x1a1423b8a689bf3 0x1cb2342c6c90d9a 0x2e1c39581370266 0x12643468a030a1a) (w 0x42c00d80d900be 0x37e456f4133820e 0x339c457831509ce 0x3d72366cf4b18b6)) (q (w 0x24dc467472d9e16 0x339c62d88af09ce 0xcfc7138f5c94d3 0x35c02f8d3710c6) (w 0x231c44681070216 0x3bfc609886295bf 0x18444268adf0fc6 0x1be435a891d14d2))))) (q (q (q (q (w 0x186c3cd87910e12 0x3d2c18a86cd10ee 0xa4c6d4431599ce 0x114c22781768d9b) (w 0x4a40e483330b2e 0xabc15682d305a2 0x326459a4a698c0e 0x10742494adf8fde)) (q (w 0x107612886010b9a 0x19dc5d7881f1a2d 0x267441345cd89ce 0x1e6c35a888f0b9a) (w 0x37fa40fcf3f0c36 0x7b650781ed06ba 0x207c507c0d71785 0x2be657c8b5a903f))) (q (q (w 0x209a6d4cb61104d 0xa446de4ad795ae 0x37fe49b883c9bf3 0xa4403680e30409) (w 0x223c27386191bfe 0x3cfc30d879b0db2 0x1f4a071c81f06f6 0x1fbc21f8abd0266)) (q (w 0x23fc30c88351062 0x1e6a099c9ab06f6 0x2d840994abd9672 0x1e643c8888f01c6) (w 0x186c3cd86b50e12 0x38e40f8cdb1e7e 0x1e6c07180d71e69 0x7bc7ab40e38c36)))) (q (q (q (w 0x207e2348a408267 0x165c55cc3bf1571 0x255c5ad839704f6 0x3c6431585cb0152) (w 0xbd468b8ba90c86 0x3cfc27383150cee 0x2db65b680e3111e 0x3cfc273893716c5)) (q (w 0x2db430d8791187e 0x2ea61758db496db 0x223c5b68d3516c9 0x79c5d440e381c6) (w 0x38e50780e296db 0x19025d4c05d0629 0x30fe301860918e6 0x31ce320856f0591))) (q (q (w 0x38f45d484e70df5 0x30fc16246fb81c6 0x19dc6d44c3f972e 0x2e8a37dce3d0df6) (w 0x186c756879b0d6a 0x19dc32185c50b8e 0x139c37d80d715ae 0xc540718e3d1752)) (q (w 0xb341818c3e8df7 0xdec5d484e70c32 0x2b5e0718e3d0df6 0x2b7a61fc1bd1b65) (w 0x37fc41289ab0556 0x29e45e483a895bf 0x18ac1b189dd1932 0x26ac15582370fde)))))))) (q (q (q (q (q (q (q (w 0x156c6ff882515be 0x37e4273831501c6 0x6f430d879b0db2 0x2b5c5cb819b0372) (w 0x1bec1bd8ba90c32 0x1bee50780e31c7a 0x243c4eec2710431 0x2b5e05482371592)) (q (w 0xe9256fcc0908ed 0x2b5e15782ad15ae 0x139c24a889b18e5 0x6d468a8ad71c7a) (w 0x166c70b8e411752 0xc54071855b0df6 0xa0454240e3941e 0x232c7528836862b))) (q (q (w 0x21da37dc6331272 0x19d444dc503106e 0x18cc49c86fb1242 0x29dc41b883c8df7) (w 0x2ea624a882f1066 0x2f267958dc118f5 0x2f244268dc11045 0x31ce2d186249793)) (q (w 0x15142a14cdb85e2 0x38c37d8f2d13f6 0x21cc66d885e8a87 0x38c37d8543116a) (w 0x38c78e45439792 0xbc411988808a8b 0x15142d18f130c4a 0x150c5e480e30df6)))) (q (q (q (w 0x336c43145439e46 0x1bec2a188cb10ee 0x31ca2a1cbc901c6 0x150c42988411d96) (w 0x150e07186fb1792 0x3b9c2a2ce4d0a91 0x291a639c82508ca 0xf146398cdb83fa)) (q (w 0x218c0fe8f2e98e7 0x2f242a18c731066 0x36a62798ca098e7 0x1b46d38db38fbe) (w 0x31cc456882f116a 0x336a639c54301c6 0x2ea463d8da7878a 0x3a043b382049b6b))) (q (q (w 0x36d479147678522 0x20e2639c54318e6 0x336c5d44db599b6 0x38c1e28db50cce) (w 0x31ee63d8c730a86 0x1b433387671171 0x22b441788b50346 0x38c6398c7b115e)) (q (w 0x199c5cd45438a86 0x8cc4db885709f2 0x1b440687f108ca 0x2124411885b107e) (w 0x2f242a18853109a 0x12bc78e454381c6 0x2f262a180e30ecf 0x150c5e484af10a5))))) (q (q (q (q (w 0x3abc434454381c6 0x11940368a4d136e 0xf1407188b51072 0x23d427c8e7c9793) (w 0x20bc5d4882508ca 0x13ec6fb4c73878a 0x26dc4da80210a02 0x28242328a4703a6)) (q (w 0x217c43287d70522 0x31cc0368a4d10b2 0x2f246ed89df19b2 0x150c319881b0b46) (w 0x1b451e49b7878a 0x22d441c8bc988ca 0x37da639c0e3078a 0x282406e89b503a6))) (q (q (w 0x23643f58465148e 0x140c28084fb1132 0x29bc1e2806d0c66 0x1b478982ed199a) (w 0x1dba0e9c3c5149a 0x74c45c8e811672 0x31cc3338ba900da 0x150c07189b70df6)) (q (w 0x26d63838ee883a7 0x140427d86b3075e 0x218c612810b17da 0x376c4ef846510ee) (w 0x206c3f1806d0b46 0x223407188cb0a86 0x20cc45d88af118e 0x35c4fe488d83a6)))) (q (q (q (w 0xa446218eef10c6 0x199c467850308ca 0x22bc419888d0df6 0x150c07181d31196) (w 0xce619c896283a7 0x3d7237dc503122d 0x331a446c6ff0d56 0x1c244c383850c8e)) (q (w 0x34ba48bc7250e36 0x1ffc3e48bb3030a 0x278457584f9122e 0xa4449b88df106e) (w 0x37044348e1110fa 0x20e446583c500da 0x150c0e984e701c6 0x192a2a1c1d3095e))) (q (q (w 0x116c2dd87271166 0x33cc2fa8d6b08c2 0x261c3b587810f5a 0x237c14885d31d02) (w 0x230441c88cb10fa 0x19dc334889111a2 0x38c0e985430ce6 0x44c26784b883a7)) (q (w 0xec46f68a0307f6 0x26c43c386df033a 0x176c192831911fe 0x16e43ab875b0eba) (w 0x140c23285491266 0x324a089c291155a 0x1b437d419d956e 0x37b42b082048763)))))) (q (q (q (q (q (w 0x12e623282911596 0x1e1c39086d5118a 0x1c8436a84b88a87 0x13ec03244b98f0e) (w 0x288c25c8549086a 0x1e1c3b188bf08ca 0x42c35886b50e42 0x19666c806d0c66)) (q (w 0xd1c3ab8cd70fdd 0x18fc2658d6513d6 0x20f46058627104a 0x74c796805d00ca) (w 0x24bc1d0885e80cb 0x17403288b91816 0x1961bd81d31e5a 0x264a1a3c05d03a5))) (q (q (w 0x123c60a43a188ca 0x16e658a8c7d09de 0x218443281130fad 0x44e66c82911886) (w 0x308a37dcd7100c9 0xbb42dc48b3867e 0x17403688b310be 0x19437d882f0522)) (q (w 0x22ca032c1d31e5a 0x16e6417806d0522 0xb843fc8a371c49 0xaac6118333068a) (w 0x1b42dc885f05da 0x20bc45c829100ba 0x3cb4032866703a6 0x326c1d8874a8b73)))) (q (q (q (w 0x7ac4ff8a3701d2 0xbb4155880705be 0x1ac408546fb80ba 0x44e0898543122f) (w 0x150e41e833f1049 0x44a4dbc6211999 0xccc37d854300da 0x29dc34d411383a6)) (q (w 0x308a2a1c465107a 0x150c34dc06d0522 0x1744db8113092a 0x1942dc866703a6) (w 0x35c449541139e5a 0x150e0898f2d0c66 0x3c5427c8c9f1101 0x42c35588ff0932))) (q (q (w 0x1746ed882700da 0x74c79685430226 0x21cc6ed805c8a87 0x3cb408985431242) (w 0x150e257811383a6 0x360c1998c2b12f5 0x7b4481891d16b6 0x2e8c3ff89270d56)) (q (w 0x21f417488690426 0x237c78c805d1072 0x1ca477941ed81c6 0x1ffc0f78e31166a) (w 0x7b41bd8da30606 0x2b0478c88df1592 0x3bc1608893126e 0x14fc24a80d701d2))))) (q (q (q (q (w 0x7b6071805d09ce 0x2b0431f841d172d 0x44c0f685cd09ce 0x150c0e9805d0b4e) (w 0x84e148869683db 0x74c02e81ed1629 0x21a20f6c11309ce 0xb06071887d1166)) (q (w 0x66c71880ef172d 0x1b5416c82050ffe 0x42c35586b1123a 0x299a16cc87d1072) (w 0x1acc36a870712e2 0x42c20ec2910d62 0x1b416082ab05b2 0x38c41c887d0522))) (q (q (w 0x38c33488df00ba 0x44c2a181ed0cee 0x112c2f541d383a6 0x3aa425382770b1a) (w 0x7b633086630c02 0x1892160c4651715 0xb662ce82f31cc6 0x2b8a2a1c4ab1145)) (q (w 0x12a4451458d81de 0x11d42b58af48b73 0x15ae4ef8a43183e 0x173635a8a330219) (w 0x186c3cb87870581 0x16e4458854311a2 0x16e61788b3e8a87 0x211a37dc291154d)))) (q (q (q (w 0x12ac45447298956 0x248619e8c229167 0x330249bc5b70be9 0x17e24b8c34d03aa) (w 0x38c438497b9caa 0x2826308884693ff 0xdca537c295070d 0x12bc453437384f6)) (q (w 0x2ade4238611154f 0x19dc31484dd0c7d 0x156422b8e9889bb 0x237c036883709f2) (w 0x2a1c41c4af59196 0x2a7a58ac677095e 0xd1e1a38a8705d2 0xe6254fc677150e))) (q (q (w 0x2d3417481b91c32 0x27e42578af49673 0x8d458a863b1ad2 0x2ce402e80e309ce) (w 0x137633b84dd153e 0xe6c3e4828115d5 0x232c46f8e191e92 0x139c32184af0b8e)) (q (w 0x2ce402e862701c6 0x2a1c1a384dd0cee 0x22457c43478cee 0x232c02e8d17169a) (w 0x341447b86ab078a 0x153c6ee88df00d2 0x63c3e484e70cee 0x14fc1bd89271d62))))))) (q (q (q (q (q (q (w 0x412044c4af01c6 0x2241a344dd9626 0xd1e50682de8113 0x6e470c8397054e) (w 0x20745a682ab0cee 0x139c6e1454f85d2 0x227a2a7c2e90a9e 0x12a4453481d8c2e)) (q (w 0x153c2548ab6941b 0x3cc4504454f8112 0x153c0448a0d0952 0x183c453454f895e) (w 0x22444f84af1413 0x872044c4a90a9e 0x165a2a7c02900e6 0x402543c55b1e86))) (q (q (w 0x138451a4a9f8012 0x11ec3168b5c946b 0x178c0f48e2d1126 0x385c2ad858f0b26) (w 0x2f742e74ab78b36 0x29746ca8bf703d2 0x25a415782c895d7 0x318257ac3d51126)) (q (w 0x2b5c449824d0096 0x11ec316860b055e 0x2adc2b98af51c5a 0x166c70b855b036a) (w 0x2d4c32a84c8956f 0x9342e78ed70622 0xed42b78aeb0432 0x18b4305804b07ae)))) (q (q (q (w 0x7a42c88e2d08f6 0x22d256bc55b0b36 0x132468c84f913ea 0xc4423d848d0c5a) (w 0x2b5c2b981b11dae 0xefc2cd83d7114e 0x11ec2ad862d0c16 0x123426443119c5a)) (q (w 0x224c52e80d30a52 0x11ec316860b0622 0x166c70b855b1c5a 0xc4625183dc81a7) (w 0xf762f183d10b1d 0x2b5e07f80f70749 0x2bae085801b020d 0xec63186bd14a5))) (q (q (w 0x42c00380398072 0x105c3558cfd15d6 0x1a0201dc50519ae 0x1af632186410c4e) (w 0x2bd62ad85990b1d 0x2be61168231054d 0x1d12589c4cd07e5 0x11a43bb4b158c1a)) (q (w 0x1b943b985c28eef 0x1dce2318b268b87 0x15d2593c32114e9 0x9ec6bc4b398b32) (w 0x101e11581eb080e 0x42a59fcdbf0be5 0x31c0814b5b9cf2 0xbcc2ce8d2c96bb))))) (q (q (q (q (w 0x2ea673c81069717 0xbd472f4bdd81be 0x211c2328a5e982b 0x297e31082c50fe2) (w 0xb6c629869b1045 0x23da34dcf55019e 0x198c1768d131e42 0x13dc34d8c1f85be)) (q (w 0xffc25283bf00ca 0xef4249820b019e 0xfd4005844b1956 0x344063805514ba) (w 0x20b2032cf5501e6 0x1a6e42380d1809e 0x1a6c0328333183d 0x12bc1df8a5f1eaa))) (q (q (w 0x32ac10580cf094a 0x31c02a8a5d0896 0x38c423406581e6 0x82e30a8778819f) (w 0x3b8a34dc6170ef1 0xf144fa4a5f8cce 0x308e2088e2e983f 0x5e422684531379)) (q (w 0x30ae2328224937b 0xf6a630c3db094d 0x33743414c638882 0x2e344b14c738cc6) (w 0x31ee4428596971b 0x2f1263ec3490c95 0x3f45704c9f8522 0x3b241938dee99bb)))) (q (q (q (w 0x34665078bb09a2f 0x1e643af8beb074a 0xff42548d7f0c36 0x1e72696c40307ee) (w 0xfdc1fe8d2d0956 0x16747114d2d8806 0x35962cf8c3a9a5f 0x164c2c782770bd9)) (q (w 0x360e1558cec9ad7 0x36d637c87b1151d 0x1d42326c7a90c99 0x20c0a4472f8e5e) (w 0x135c61884928ea3 0x38c58a47a98996 0x24c41694b159126 0x271c3a28d7f0f52))) (q (q (w 0x35ac3aa81c91302 0xeac69788110b3a 0xbe41d483a7074a 0x100c1fb83fd1a5a) (w 0xeac4e18c3a9263 0x35943a283f7074a 0x167c4e149c78e8a 0x199c27c8c449877)) (q (w 0x8cc3a58c1f0c4e 0x271c697c4af1afe 0x34b45ea89310ec2 0x24c620183f707fa) (w 0x166439b81d31879 0x24c41d383ab1882 0xfdc1fe8d2d17aa 0x314c00a49c78806)))))) (q (q (q (q (q (w 0x124a00ac2ab05da 0x1ea427b89eb065a 0x35aa196c12d0c66 0x13de0e98cb70b32) (w 0x5427b832d0e89 0x1b41d383ab138e 0xe941d489310e6a 0x12bc6bf8d2d17aa)) (q (w 0x5620183f707fa 0x1d743a287a913d5 0x1d2c3aa872115ce 0xf141198a4d07d6) (w 0x35fc23280150ec2 0xea41d2806d095e 0xfdc1fe8d2d17aa 0x5649887350806))) (q (q (w 0xcb65ec8aa50aed 0x1a6a105c0150415 0x18cc61d8737002a 0x13de1d583a507ee) (w 0x5402e8d2f0ec1 0xfdc1fe8d2d17aa 0x13de27b87450806 0x1d846b58599191d)) (q (w 0xe9c1d5874b0466 0x34b45ea80150ef2 0xfdc1fe84af1afe 0x336c39c469b8806) (w 0x8c413b82b7122a 0x14e45468a5f14aa 0x16643b08c45078a 0x189c3338de10c16)))) (q (q (q (w 0x1a6c105874503a6 0x13dc39a84af1afe 0xe941d580150ef2 0xff46968bd50752) (w 0x2f5458a840307ee 0x100c1fe83f71a5a 0x182c2638012802b 0x2e5a105c55b07a2)) (q (w 0xaac57181bd05d2 0x11f452d43a99a6e 0xa4460044039a8e 0x13de4ce806d0d62) (w 0x15d229cc62d1a1d 0xa0458488df01a6 0x79c02583d50432 0x21f42ad82ff1112))) (q (q (w 0x2adc68a40d3914e 0x1a6c3ed88de8d37 0x229c06982eb10d2 0x1ac439083e881a7) (w 0x15d44ce83ad00da 0xefc2ad80d31072 0x1d3c12185f481a7 0xfa4362877d0046)) (q (w 0x1c843c3851314ce 0x23dc4f0845b0daa 0x28f4358829108c2 0x267427b82b900da) (w 0x34c2cd8839060a 0x157c44888d110fa 0x34e1df88a70af6 0x90e38486b51eb9))))) (q (q (q (q (w 0x2b0a182c29113dd 0xaac1748afb00a6 0x474e84988d37 0x280c6c384988e6b) (w 0x1d3e4a688aa8e73 0x231430e81911895 0x1d3c4894191895e 0x64476a474f8956)) (q (w 0xbe402d86950392 0x8c425588ab078a 0x119465f80d7182a 0x12bc45c88571102) (w 0x64625588ab078a 0x1d561e284651479 0x27ac1d786130dcd 0x1c6c3ab8ef907ca))) (q (q (w 0x398427d894d0dfe 0x1d3c0c88465183e 0x12bc45c889911b2 0x12ac45583c5118a) (w 0xebe78b89e28323 0x1a40ec86a10121 0x201445246a180be 0xfc0828bf103b2)) (q (w 0x10f435086b50e42 0xccc13286bf02b6 0x24044b587430e7e 0x200c68988fd1576) (w 0x64443682ab075e 0xbe40fc8899078a 0x12bc45c88c510ae 0x4120c8c4ab1156)))) (q (q (q (w 0x28043b186b5142a 0x1943a5443d8556 0x2b9410e8595008e 0x22e417c82371d46) (w 0x12ac180859d095e 0x386444081e70556 0x196436885716da 0x41435a876313cd)) (q (w 0x1941188e5f01ae 0x215c17c843d0f9a 0x21b41d784ab1a26 0x24ca032c4af1172) (w 0xa0423288f51b02 0x344c032805b043a 0x22e443683af03ce 0x167425588ab095e))) (q (q (w 0x1ac2032c85705f2 0x123c08386411d72 0x119472f862b01ae 0x3a8c14c82a30cfe) (w 0x22e417c821d0502 0x1bc4ad443d895e 0x1bc0f4843c8d43 0x6cc3e689670e96)) (q (w 0x237c2ce82f91c7e 0xb143f68e5e887b 0x4e434b892a8e7f 0x1d8c056854b09ae) (w 0x1fac35886b50d4a 0x1cfc06b80ed020a 0xbe471f859d0502 0x135c77c892a815b))))))))) (q (q (q (q (q (q (q (q (w 0x28042a584fb0a02 0x1acc35a87070ec6 0x35c07681050fd6 0x1a4233889911b2) (w 0x2b24056821c8273 0x397c3a5860703c6 0x167417c8967058a 0x10f423380690272)) (q (w 0x6444678e3f00ca 0x12bc25588b91156 0xbe40da81b3035a 0x312a032c8df10ae) (w 0x12ac25788ab0226 0x44c62640ad918a 0x4e603687548227 0x6464558d1309b9))) (q (q (w 0x64470981b90225 0x259c06b874b100e 0xaac1768a37058a 0x22e41e28a4d10da) (w 0x1b425588ab095e 0x30340834191907a 0x2a54089443d8392 0x1aac47f849b077e)) (q (w 0x20f4036843d020e 0x22ac257819b01ae 0x1d8c5f541138956 0x42c1d686b50926) (w 0xb14304843d97da 0x81226ec46500da 0x220414882059496 0x12bc45c84dd05ee)))) (q (q (q (w 0xf0447b44dd80da 0x134c2a5473f8a02 0x13723aac45f0e97 0x233c41e819b0226) (w 0x1b461241138322 0x137603682048323 0x237c42b80650225 0x44e27989f080cb)) (q (w 0x1faa3b0c6151271 0x317416941138226 0x1fb602e89f08f53 0x7f464f4889919e) (w 0x233c1e28a4683fb 0x7140df8251192a 0xae406b80310922 0x12ac45584af1172))) (q (q (w 0x7f444048a5907a 0x7f641e819b00da 0x244e0608447016d 0x37c18549158312) (w 0x156c4e1493180da 0x24c4089495b8b32 0x20f425788b90996 0x2aac30e89ce8227)) (q (w 0x16e41788ca51e2e 0x36444368b4b02fe 0x256c4678dc1101a 0x20f42498d730c12) (w 0x2fb22dcc4ab1156 0x54c0c487cd08ce 0x16e41d68d41049e 0x16e641e806d1172))))) (q (q (q (q (w 0x225c3e681891e99 0x66c67185710b6a 0x37924adc83d1172 0x36444368b4b02fe) (w 0x16644678dc1101a 0x18244ad861d0c46 0x16e41da84931ae6 0x12ac45588b9107a)) (q (w 0x24c626b89308b73 0x54c24984c51795 0x8b4005803302a2 0x16e401681c1038a) (w 0xae447089310fd6 0x229425788b9107a 0x1f32016c11303fa 0x1c9447886d90d9a))) (q (q (w 0x36444368a2105e2 0x1744678dc1078a 0x1b40fe802d0cea 0x12bc45c84ab1156) (w 0x20f415c88df0336 0xce1488b06805b 0x307a089c59f1e51 0x1fb445541c18a0a)) (q (w 0xae43a788cf0956 0x21b474d8f28838b 0x1c142e08ea083fb 0x307c764828d1b0e) (w 0x116447a44c588ca 0x300c08545b98a02 0xb5a3a7c05f03ae 0x37ba16bc1d50676)))) (q (q (q (w 0xb5c7038cf1098a 0xf143a7868d1406 0x2204444889911b2 0x12ac45c82fb1156) (w 0x38408984af0c4a 0xae40fe81c501b6 0x237c01687610227 0x44e5328112838b)) (q (w 0x17e20fecf2900c9 0x1ce42be84630b82 0x23fc3c382d30936 0xa3437f87051206) (w 0xf343468def1d92 0x384470805d119e 0x236415e861501b6 0x131667882b91132))) (q (q (w 0x36c46d868d1d91 0x1c04083810b15d6 0x1bb44bc89030d66 0x226446c84c50dd2) (w 0x714089819b11e6 0x6dc0d883af10da 0x237c032802d03fa 0x36c0708eea8227)) (q (w 0xf143a78ba905ae 0x12ac455805d119e 0x21b4089832311c2 0x7f40db81b1075e) (w 0x237c44c88d9038a 0xb6032802d0572 0x233c25781c11171 0xae425588ab00ba)))))) (q (q (q (q (q (w 0xb44f8880311be 0x6d46e2402d80ca 0x186c0164065907a 0x7160368bf88227) (w 0x42c35987990225 0x196016806500da 0x32089ced31881 0x2d8a0fec4f109c2)) (q (w 0x522016c02d00ca 0x4aa032c0c7019a 0x136c64640cd897e 0xcbc2df86368257) (w 0xcbe20583b285af 0x38b21d7c55b1671 0x9ac6ea440b8a56 0x12fe04a89a50a6e))) (q (q (w 0x8362ad820d15e9 0x23c13e84270af1 0xefc761899884fb 0x20fc2a488f50eae) (w 0xa4449944c59d36 0x266455a849c89b7 0x325c4ba453791fe 0x3b2c29b871b0f02)) (q (w 0x131441184db1082 0x11942cc855b0c4a 0x165a262ccab0ba2 0x17442644db9bf6) (w 0x151c4a087f08a6f 0x1db22e0c4f90a6a 0x35842e88cc7045e 0x24bc26581db0b82)))) (q (q (q (w 0x212402e884d10b6 0x12ac4238667095e 0x13d467545c190aa 0x7446da82d28dd3) (w 0x215c11985368ddb 0x14de39488550b82 0x128c2038aa31af1 0x3c600480f0880f)) (q (w 0x2e022e0ca1f0f19 0x14dc79247398f16 0x2fb23b0c9a90a6f 0x183442a47ed88d2) (w 0x12ac4c988469113 0x1c8c2c248a588ca 0x13d43ab47239446 0x20fc3dd8a0111e3))) (q (q (w 0xccc1aa835b1962 0x1eec787876286ab 0xd541cc81890a92 0xd56429866f08ca) (w 0x19bc1aa85051965 0xd564298f2510a6 0x211a498c46b0321 0x13144d4435586aa)) (q (w 0x19bc29b8dc1109a 0x3b2c17d882310a6 0x30143c644c590a6 0xa0415087b70f76) (w 0x21342f28b0f0736 0x5fc33185d11b82 0x13e428287f106c2 0xbec411866f098a))))) (q (q (q (q (w 0x214c1aa8ecb108e 0xd565678c908543 0x214c25582a11e4d 0x131625588528543) (w 0x2ecc4118a571351 0x1d6c4d8846510b6 0x26a24a0c53713d6 0x135c4238941195a)) (q (w 0xf9a4a0c5371092 0x1d8c35a894105f6 0x135c262866f13d6 0x1f5425788490a6e) (w 0x37a2150c8530542 0xa2c2fe44c58236 0x211c28188a49283 0xa8442b88530956))) (q (q (w 0x2222150c8531e4a 0x3cdc2a548a5819e 0x25ae5ca849292b7 0x2cea4c9c4a91091) (w 0x142c59d49a989f2 0x278607e84a6938f 0x18c50fc05f1405 0x152a532cabd14bf)) (q (w 0x38dc3324a8d98e2 0x2aae726854a954b 0x11c255ac60d10a5 0x12bc55bc3f907fe) (w 0x24744884ab5956a 0x33c2548ab69577 0x2ad442a853710a6 0x142c1a2864e956b)))) (q (q (q (w 0x2b3e07a8778956f 0x3922571c66b1d75 0x142c2a44ae78cd6 0x2c260be8cdc95eb) (w 0x3492587c07116f5 0x119457a4b15869e 0xacc07b82e29673 0x2c360758b0c9697)) (q (w 0x352567c0fb159d 0xed444740d58242 0x3c600780f08243 0x2db62558bc310a5) (w 0xd25bdcc270175 0x20c5868779035e 0x2c2407e8a7d1042 0x52e270814a806b))) (q (q (w 0x1caa0d7cb390fe1 0x3645a2810b143e 0x117c22c8b0f0faa 0x5c427884308ae) (w 0x15245328c1888bf 0x1e643af80d91c0a 0x52c48a8de89043 0x117c41087d500fa)) (q (w 0x213c42182a30306 0x1d7c3cd86b501ae 0x2b3c038861b0f32 0x21245b689c70fe2) (w 0x117e25588530952 0xf9a410c23d0709 0x210468287bb08be 0x1fc44f0883f0142))))))) (q (q (q (q (q (q (w 0x1ad423c84a3138e 0x12a4424861b0f36 0x13121f3c4ab10a6 0x117e0bc81750136) (w 0xd4584848d1531 0x117c19982d1107e 0x16c4ce88230df2 0x34143dd810b0faa)) (q (w 0x1e6c35a80d707ce 0x2db425588530c36 0x186c3cc875f035e 0x12ac42984a91092) (w 0x142c1a28804806b 0x5f40c487f11082 0x210c3ea8007006a 0x42c02f8aeb0d7e))) (q (q (w 0x1e6c35a8d050f76 0x12a44248b6d0c36 0x4ba01ac4ab10a6 0x3814501812f9832) (w 0x42c02f803501b2 0x1ad4427884315d6 0x186c3cc875f0f36 0x214c254884916da)) (q (w 0x4845d840358956 0x13c4255885301ae 0x280a090c0350faa 0x36406e812f1812) (w 0x1e6435a875f0242 0x213c421861b0f36 0x12ac42984a91092 0x214a01ac0350812)))) (q (q (q (w 0x2db2090c4ab18e2 0x11944244035806a 0x13e409085490952 0x12a442480350243) (w 0x6be30682a0806b 0x215c26b892510a9 0xf9e3ea84cb006a 0x311222fc0691479)) (q (w 0xeec5d844c58c5a 0xf9c6538888900b 0x215c15084a91092 0x234c30d43e7806a) (w 0xe1c1a08dba91a7 0x212248acbb9070a 0xd442b851f0242 0x12d45d581068243))) (q (q (w 0x16b41d68d18943f 0x2af4031805f143e 0x132c42788431676 0x28143cd86b50812) (w 0x14dc429861b0f32 0x215449786691092 0x287e265803510ae 0x212c7168b671761)) (q (w 0x198c2e885f30b6e 0x1e6c35a83f907ea 0x48423287970f0e 0x132c01a88570c36) (w 0xa1c5c64a65943e 0xe147058a1b0c6a 0x2cec53283331056 0x1e5c384878708ca))))) (q (q (q (q (w 0x1a0c266861b0f36 0x102442788431092 0x214c4208a1f0c66 0x287e25584a907ce) (w 0x1fc441f833d11a5 0x1972532c0fb01fe 0x21243418465110a 0x31a232ec6330b6e)) (q (w 0x2994420488588b2 0x29961f384ab10a6 0x199405d82790149 0x3bf45d885d1005e) (w 0x34b4402884b0cba 0x4b44278843161a 0x12cc1ff87970f0e 0x2cec284811d156a))) (q (q (w 0x1b44118ea300b6 0x119455e80690f76 0x214c30d84a91092 0xf9c51a87f10956) (w 0x132408f803510ae 0x29623c84cb0242 0x14405d8141017d 0x3a8c0528a65094e)) (q (w 0x1a403687bb1046 0x2ad408f8abd00b6 0x214c30d84790992 0x14626581210956) (w 0x48423c8a651a11 0x34b4402888e814b 0x210c5e180070186 0x2af402f8063025a)))) (q (q (q (w 0x37a40528b0d0c36 0x12ac4298a1f00a2 0x189c44440518996 0x214c01a885700a2) (w 0x2eac5e140518956 0x186c55e805f00c6 0x17cc2da86bc814b 0x119459d80a50876)) (q (w 0x186c42a87970f0e 0x212426b84cf09aa 0x12ac429884f1086 0xf9c02887d50996) (w 0x128433240518952 0x47619f8432814b 0x390208fc27b0bd9 0x2d22090c55b0b36))) (q (q (w 0x1f720a0cc830ed2 0xf9e423827981be 0x2061db80810851 0x10ce1a083370d15) (w 0xaac16282dd0d21 0x197613d82e685bb 0x2972348c1eb1552 0xb9c225876981ee)) (q (w 0xc3c00785930b22 0x156c155847d0c16 0x1eec07482dc8f77 0xb762ad847d14b6) (w 0x6e43ddc0e90591 0xb7415581eb046e 0x182c32d811e943f 0xaac06380cb05ce)))))) (q (q (q (q (q (w 0x287c2c885930896 0x6e416440cb8ab6 0x8dc3b4869094b7 0x164422580cb14b6) (w 0x3c16e8a1f0b26 0xe92065c2ab0ab6 0x6f416ec575132e 0x16442c781ef074e)) (q (w 0x523b4c0cb0ab6 0x15d216ec2dd037a 0x182c0dc8a5b0916 0xb9c551865b06ca) (w 0x7bc2c980550d22 0x32c155855b05ba 0x2f1c30d40cb8ed2 0xf5c6e7448b80da))) (q (q (w 0x17141b286308d23 0xc3e1fc830f0b92 0x40a3b4ca450215 0xb7c55082e306b2) (w 0x21f250fc2ab05d2 0x166c2cc883909ee 0x20b424588a694b7 0x34e06987fe8917)) (q (w 0xb9c02a80f3074d 0xaac0de81b91c26 0xba44b38a1e94cb 0x29f6306883a943f) (w 0x2aa641c8aa181c6 0x287c55ac19b14b5 0x432567c0cb0b12 0x35c0778e31083a)))) (q (q (q (w 0x2b3c50c82c901a6 0xaac55c883900da 0x162450f859b0b32 0x9045c340d38196) (w 0x17d40d582650bc2 0x1c442da870b0d8e 0xcbc2bb870d0e26 0x2ecc0cd802308b6)) (q (w 0x28143c38a671b7a 0x1e643cb87090db2 0xa441d6861b0f36 0x20b445188a70916) (w 0x156c2bd855f01a6 0xefc2cd85990572 0x27fc5e740d38196 0x34c120c87d0357))) (q (q (w 0x32c2c48599143e 0x12f4211800c81a7 0x49a20ec805187e 0x124c2bb84f114ca) (w 0x82c26383b5061e 0x3dc6a3840305ce 0x25a4305841d074e 0x34c1eb83d108f2)) (q (w 0x32c155855b0b12 0x18c4299812681a7 0xed424984ef09e2 0x1af2105c4c708f2) (w 0x49c2e38b9909e6 0x14bc2988a870c62 0x12a41058013089e 0x351c20184a7098e))))) (q (q (q (q (w 0x34c065859901ee 0x156c15584790c16 0x82e0de82c8824f 0xb9c2278659023d) (w 0x3fc0f784a70b2e 0x82e077820a861f 0x82c69680e9024d 0x156c23c860b061e)) (q (w 0x1972093c0d30556 0xaac11b8a8703d6 0x267c4ce420b81a6 0x1ad41528768861f) (w 0x13a42a8879b011e 0x12c430d855309ca 0x15b40dc8a5b0926 0x166415582c90336))) (q (q (w 0x166c03a847d024e 0x2e6400580cb001e 0xffc2f6407581d2 0x2ad416442a58c62) (w 0x18344d588a88807 0x10746aa8870883b 0x107630d879111fe 0x1fdc071860d1001)) (q (w 0x122e550882c8847 0x186c3cd86d91bf2 0x32c2cd82ab16ae 0x100c09381ab024e) (w 0x26720d5c0cb0556 0xc3c54144038d5e 0x12f60dc8d4e861f 0x4920d5cb990355)))) (q (q (q (w 0x17b431783650266 0x237a092c2ab0462 0x229c43e87ff1356 0x3e457282e91786) (w 0x49454d820b046e 0x3b41fb81ef0b2e 0xaac0d580d701de 0x49c06980cb0b32)) (q (w 0x12f41fc83f500ea 0x2d32092c55b076a 0x47a0d5ce190372 0x20f2105c0110a72) (w 0x186c3cd86b5133a 0x1e4448e864b0aa3 0x25fc32545538c36 0x154c41c88df0522))) (q (q (w 0x6ac120820b0bc6 0x4942cd82ab0666 0x156c0f785970ba2 0x32c2cc812701a6) (w 0xd1428a89508417 0x237c3ff82910483 0x108a2c4c8a71072 0x16242a88553068a)) (q (w 0x156c2cb859b0ba2 0x32c2cc812701a6 0xaac0f7820b0266 0x1fd420e88808847) (w 0x49c211887d13fe 0xba409980cb0b32 0x7bc155820b05be 0x178c29c8010824f)))))))) (q (q (q (q (q (q (w 0x7bc2cb81270417 0x156c155812501a6 0x5407783a881a7 0x1d4065859901a6) (w 0x32e34989ae80eb 0x2372069c1b91ba5 0x38b42b841258c2a 0xeba1d4c5c9024f)) (q (w 0x156c71681271a02 0x108464a441d8b32 0x2aa44164421884e 0xa9c1378b9e8847) (w 0x172c321426f95f2 0x17fc3178ed6854f 0x8362cc820c8a73 0x151c2a484cd1a7d))) (q (q (w 0x4640bb45479aea 0x154e33589f88aa3 0xc422b8c59b1c2d 0x3b4586431180aa) (w 0x35615a80d48b13 0x15aa276c4ed1011 0x14d44de456b8cce 0x170e2d485c28b97)) (q (w 0x2b82318c0eb1b61 0xf042dc465982fa 0xa3e14789a28783 0x383a206c40d0e91) (w 0x3b435d4447888e 0x197603487ec8b73 0x1dda349c3ff14d1 0xbbc6ae46bb83f2)))) (q (q (q (w 0x19c467b470b9c32 0x3600680148e27 0x2c523a4c11b022e 0x185446647698a16) (w 0x8c42f58d888eef 0x3dc6304809845a 0xba476e497f801e 0x268e3098860933f)) (q (w 0x26be07184a91141 0x232a2e1c5c30be5 0x12bc46549af935e 0x26bc25688a101c6) (w 0xeec6b98574935f 0x38c41d49bd836e 0xfac19783e893f3 0x287e19f87a4865f))) (q (q (w 0xb5208ec1d10239 0x85a378ca670de2 0xbd40da878912ae 0x166c2ad8daa8f13) (w 0x112c2038d9494b7 0xac448789431daa 0x79c74882f30c0e 0x297402a89a494cb)) (q (w 0x2a8c225809f04f6 0x269652e8c40813f 0x2a92376c5030dd9 0x1982534c62d0236) (w 0xb8a543c62d0a5a 0x13cc5e64aa58556 0xfcc590874a9553 0x1d2e4d6850109f6))))) (q (q (q (q (w 0x14a40ed8d690c75 0x189c6538ae31c92 0x223c01a88570cd6 0x6be15081af10aa) (w 0x33a0edc4951149 0x215429b8853035e 0x1e5c03684b8835f 0x264c29b88530c36)) (q (w 0x214c06781af1082 0x33e30988550a6e 0x11940fc85c11bd9 0x321c31a8212835f) (w 0x17444248465035e 0x212c656820d0cda 0x14dc32280cf0522 0x1b430c82a11082))) (q (q (w 0x16c42818f24835f 0x1864150884110ae 0x370442681af107e 0xa840fc82fd107e) (w 0x33c42541af8c32 0xbf618d8cf0819f 0x1d2a2e0c2871e11 0xbf450d86e511e2)) (q (w 0xa84420883f0b82 0x213c42185370c32 0xeba336c83f186a 0x7240cd8a95181e) (w 0x26c44e482031b7a 0xc9c03d484b80da 0x345c31b869d0e4e 0x1d7438482430f46)))) (q (q (q (w 0x11944f587630eb2 0x341419d83351b42 0x1ee085805f15d6 0x134c26b8735000d) (w 0x42c575805f00f6 0x1cf435786f3020e 0x33141e08843109e 0x210425788490a6e)) (q (w 0x1c9a03dc6190542 0x1d6c68b89eb09a6 0x135c74642438e06 0xcfc1c0469d8652) (w 0x20fc74382d88de7 0xf8424d475990ae 0x1cf4357807b0216 0x19b41e08cc50486))) (q (q (w 0x210c42782cd035e 0x210425788490a6e 0x1e1203dc6190542 0x32ac2e88cf31096) (w 0x33c0d7c29108ca 0x191403d87591046 0x186415088411092 0x1ee25788470af6)) (q (w 0x215a067ce870601 0x211c03d83018eea 0xb642518d4280f7 0x1ee255807a85b3) (w 0x1ee03d855b0ec1 0x21ec2c489bd0ef1 0x37ac26584d70faa 0x14dc4118aab0b3e)))))) (q (q (q (q (w 0x20fc257884908ca 0x14143f8883f06da 0x12bc4248bc913ea 0x162639e8cc287c3) (w 0xf84166866d0486 0x27d427d8501109e 0xa8442084af1092 0xf8642185370c32)) (q (w 0x19b4121873d0935 0x208c1f082f3107e 0x27d428084fb1792 0x212429b8843109e) (w 0x18641508841095e 0x1ec426885b0602 0x23a4332407b8ec2 0x1ec39442a18bd6))) (q (q (w 0x1cc01581ba80f7 0x85c74b829f049a 0x166c02a8f1b0362 0x214a0ddc1e71a86) (w 0x1992180c07b114a 0x15221bcc60106f2 0xd418043e188b2 0x211c028816c806b)) (q (w 0x76c424807b10a6 0x1612028c07b10a6 0x22220edc25904be 0x3140ab425f9316) (w 0x97c42b40918122 0x1ec4298051006a 0x14619d868a806b 0x190203dc5bf1281)))) (q (q (q (w 0x330c39a40c59cfe 0x94c56e41578d1e 0xc0602481f684bf 0x2142262c3ff0989) (w 0x8f42184537889a 0x2c7c1a58d750a92 0x1d7c0cb8ab7165e 0x1e443cc8709123a)) (q (w 0x65e1a28b930f36 0xd21a5c7d10469 0x185c01a44318c2a 0x30544b38bc08b0b) (w 0x339c466466d85ea 0x166c3c4468b81c6 0x78c33647298d16 0x38c445466d83d2))) (q (q (w 0x19b4394888a8eb3 0x3a41d5466d81c6 0x19b6336868a8757 0x20ec03683c517e9) (w 0x23340e48b4d0336 0xaac4e5874503de 0x2c12345c2e912ce 0x368c43588011d2a)) (q (w 0x1d1434d88e10d16 0x259c5cc89cb01ae 0x1a2e43582ab05d2 0x2382394c0e91781) (w 0x12a445b47458466 0x16343bac04f0ec3 0x1de645482ab173a 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,11438305440069153259539),(1,2576128490155799620174094440783916),(2,16913375373),(3,19949194611137382822494212),(6,981897982155833478),(8,119860593524871),(9,119860593524883),(10,9798992004),(12,1950091625946628101),(14,12102523333613684621382),(15,1333091880732368901),(16,436875554885640197),(20,8560118009301034123397),(22,17047003262),(25,495449289687285801),(26,1474612),(28,3468280650071824998407),(29,240186664193203373460479533084),(32,9961593119610983661583),(39,1026920227353051177),(40,117571946960034927953240108),(43,126457663250599),(46,139103724535895),(48,8412706204990445977757),(50,720662262176702604),(58,127008962437301),(59,1139537711398051893),(60,15034097808),(61,1657393387718156329),(64,8707854109071897665669),(68,139103321989303),(72,47525377332660031543699623028686192646),(73,311994441502579288907440308268),(79,5152323844490107719444132795777183),(80,69827109068855),(82,9408965508355027689662),(84,1040433780048076967),(86,1144051209851961470),(98,76473265998789108605231273),(101,571992890025435144),(102,995397782834733202),(103,9187519004480456024233),(104,8412679167448890220630),(105,9335083949869669720237),(106,968376734893375635),(113,16979533911),(120,98966516703367),(132,18790645767),(136,188025011920983),(137,70126220951332925597876375),(138,8117351106189076889745),(142,572013781887410217),(143,139654017433791),(144,1139537714687090857),(146,138555109081141),(147,8707908163813708087502),(149,123709756571796),(151,980554901272097694701622673437),(153,8523251546600273862791),(156,56631359103017),(157,9408979013654069641373),(160,4685936917165589930015),(163,62870636581021727692275848),(165,8080394567646874599564),(171,4560967950887195288532213997449777114878361604),(177,8228238736214193242252),(178,62870636590030026458628232),(182,8120967260),(200,53332622835753),(203,933445176927096136221992689695),(204,1148554809747972277),(206,3579060207452061884447),(207,10920927390935567114248),(210,10773132750418941878276),(211,14315123785353289572356),(212,10773348927599102173188),(213,1031430430359216309),(215,9187519006121870762025),(221,77077544427620145720270999),(224,56631359103007),(225,1049447026616762533),(226,1333122118241820708),(233,139103523110999),(236,10846928735012546469894),(237,1612345296145489967),(238,4516322870451773063211001960486841058456551428),(246,77380661294731186580938902),(253,9150553421901131186296),(254,121509860581509),(255,6004316229888901275515296751599620),(258,26391030824968),(261,77077839584555615481380999),(262,1121527164602982526),(265,35738154770440),(272,58337681387915716561461393),(274,1585335794821365789),(275,292768063861104678),(276,307041168527758110209454997532),(279,28790497372),(281,69825901371479),(282,140754468946077),(283,12483674284),(285,11807303351597028188180),(288,4685968438514355142687),(289,69787005342381147886644387434130300983),(291,126034501461787381667758092),(302,1288081173763186719),(303,130302598029444),(307,8265132206217455468608),(311,36890498918795727779632172291293675664),(316,963856087936049173),(318,70126146921143557438939268),(321,1441221704109383721),(324,1441187617906696221),(327,35738288988177),(336,77077507502618896007282860),(338,9372081034555299414190),(339,1153060607593390253),(340,9371810785588147372176),(349,27717525559),(352,24696938593),(363,1711436584051908637),(364,77078208519438739678093481),(366,8560320698772861632646),(382,562985691710447671),(384,1035927981531652233),(386,4362567721),(388,1396149423549374502),(389,53332488126472),(391,562985690770776093),(392,15436669079),(394,97311141625876),(398,14905446626656480772125),(405,14906410433264178700341),(406,567044850418962585529831628948),(407,12102523333613012975620),(408,67103315944335515105501319),(412,21103644591356310488466182758950354988),(417,20605184100368234123130393486849908742),(419,77378373754333815620649135),(421,9445872497404448841876),(425,106115691282591),(426,633902378322665666335762530401),(431,140200686117036),(434,140200551833772),(436,16644751457),(437,572010484829003831),(441,9372022455321329352886),(442,1144019871287656606),(443,1585336894333091871),(444,103372566488501108851007558),(447,1441187619047702573),(449,35738289143828),(452,136354743689336),(454,9482495749231985631398),(464,6510329943),(465,5172628533689108663350128387793016),(466,108311694327940),(467,109411205955716),(468,70126147164367627486863533),(469,1022416631215734916),(471,1121523316177797284),(472,69825498636329),(473,1459221259950268420),(478,125358017388676),(480,6510272591),(483,17614238568165740544017971682778382365),(485,262474421489161483201370275844),(486,56630687752199),(487,99143944944950097314693188),(492,19931496456),(493,126457663250566),(494,9408884439714182652111),(496,193520556818511),(499,963869286773473301),(505,15053020595190753755202),(507,112709740839044),(509,32946955232168386186657838),(510,113809252466820),(512,34088551882781),(513,3448873),(514,1477237308465479748),(515,628943666177874973528342061222),(517,8449613206687204286623),(518,307041169708493862060008423452),(521,1657385141381210181),(523,35737819144212),(526,5050891988826462662457761843183748),(528,1121523316177870989),(529,136353804517416),(530,477900472098300216167921516676),(535,202316515500080),(536,1474685),(537,14352044306644888551455),(539,202317387915335),(542,945837292118474760),(543,227057674674255),(547,4239536171769933726358021428469917),(559,5369282577),(570,140204713124045),(571,1823994134915096582),(575,1139531116677685405),(577,227056533954630),(581,117659019452456),(587,9445881489759491514528),(591,3468379737512246435871),(594,14966907031),(604,15680187379546159652872),(606,8449626711987857039533),(607,345764107516461581816024105375965100703879),(609,1004404982089474194),(610,1153061707776245979),(621,77380661366797578859495590),(622,3221561380),(625,9335169515514481582200),(629,9335065917328211648672),(630,1139534413736378525),(634,27716468791),(635,4362412068),(647,188022595969055),(649,122407650373614628820762655),(651,144295676237479092629783422816950273032236),(652,105785658223679725256687646),(667,15436669071),(668,9408970008657193697449),(673,876630),(674,463924094242054224),(675,7139717697535322645810782765695020),(679,70124486732194071538958470),(680,67102393593621030745907342),(681,1148557007093506231),(686,15436906723),(693,1148557009911996597),(696,127008962322565),(706,1474661),(708,28253675607),(709,9445602261634255151261),(710,1031425481885761669),(726,180326282944580),(727,35738154598417),(728,69825297129527),(729,180333128179791),(732,8412706189046654959773),(736,35738289102895),(737,7464233776522707238867563194990636),(741,77076954032733892203765910),(742,15975173130948530479112),(743,138554371571884),(752,13503584176538181550126),(757,131407076245678),(758,139654017433774),(760,2891817),(792,8449347462419258081413),(806,69825297104951),(808,572013783833624614),(812,67102135271649454511538321),(814,557073),(822,7121258456901496021079),(828,572013784035098655),(834,10884840047670129213446),(835,1121500773102297238),(836,9335097462319832473764),(837,76169447894177989746417718),(838,1823994134176776196),(839,1842008532686258180),(840,8560329705974398378119),(841,51512270585850958381636400341054619703),(842,56630687875110),(843,35738154827784),(844,176478864670768),(845,1148524020133961863),(846,4612122911576070422557),(848,70126220762169645747806343),(849,3350799),(850,3481873),(851,3547409),(852,138555109965944),(855,3449113),(857,3514649),(858,3547417),(859,193520556802065),(860,3416349),(861,111233277801860082050605073),(862,9335169523762027266240),(863,3547423),(865,2150183025642303197664776273780740),(867,3350821),(869,3252519),(870,162730472669201),(871,3350823),(873,7121298997546828570673),(874,3481897),(876,3547433),(877,1769972931565568044),(878,14352044320389790793794),(879,1783483730447679532),(880,14499618272979467206722),(881,1819512527466643500),(882,1842030525603495980),(883,307041169708493860410606764060),(884,3579082729298288107551),(885,270245117116448776),(886,4685936918815998140457),(887,3547445),(888,279253416688295974),(889,1441221704109490231),(892,3547447),(893,4058770141605404352553),(894,828761849185247365),(900,3547457),(901,8523265057399156080809),(903,3252549),(904,3318085),(905,77077323035185856701276317),(906,3252551),(907,3318087),(911,3023177),(912,3481929),(913,4058747620308732420134),(915,14942340130748496445506),(916,1135006621899997308),(917,14610298737421724516418),(918,6491138680621609851474539748638749),(919,3006815),(920,3318109),(921,3318111),(922,465557787682868470582723969438175038078995),(923,1026900988382969956),(924,235311394046032),(925,27716673606),(926,3449175),(927,53332153065480),(928,3514711),(930,9372080964727183515735),(932,7600977380114030616710),(933,123323420671528301392224322),(935,6912663559),(936,6383294111765882896529),(937,963850593599782998),(938,193522435891277),(940,15301812311),(943,3514721),(944,138552894521440),(946,3416421),(947,125359426043957),(948,4685968444012919971871),(949,3481959),(952,307042076661112988414421516332),(953,1657385142790660173),(954,76170739319392683571200041),(955,138553900974133),(956,623977397139857497022895145001),(957,557135889458790364289495687303),(959,67103463518288104782012566),(963,3481969),(967,887296548303675526),(969,66524816048176),(970,1071983720074371111),(974,1117012568181407864),(975,170428664832031),(977,3416445),(978,56630687809591),(979,210563859578960),(980,247720522044178440),(987,202317522280496),(989,99517749035155),(1000,138003474841748),(1005,69824827285535),(1014,4563542024),(1026,1031445275376517253),(1027,1121500773102297223),(1028,77078245408419438575182007),(1029,591805464999363113123472277638),(1030,463924093771915295),(1031,9408668240540568223894),(1032,75264155684703894810968198),(1033,1148557009173881015),(1034,1148557008569901247),(1035,15053034108739421585474),(1036,53332488536072),(1037,140754468380829),(1038,125358687567925),(1039,38484249288712),(1040,1441187619047710765),(1045,66524816064572),(1051,69825901346903),(1058,1657393389127606289),(1061,15533280033379619045417),(1075,20805312567),(1079,631425893781144560574555177142),(1085,100615985537171),(1090,193520556695583),(1093,16913301625),(1094,1020094631340636116135104978950),(1097,1116972980930379896),(1099,486442088821719057),(1101,8486367034860347514944),(1113,138555176222806),(1119,1585447395251560456),(1124,1720444884026400827),(1129,8120680503),(1131,886420685468218481171663208511),(1133,170427993366535),(1137,1441187618913443871),(1138,188023401332823),(1139,626473226892776309469433274421),(1140,140204578291884),(1141,18858385500),(1142,855785096552554646),(1143,1720444882482815007),(1144,23689936951),(1145,139654687866966),(1146,436900846740570182),(1147,51682885550088),(1148,60480052191270),(1149,108313439240333),(1150,1540284404713701407),(1151,3383639),(1152,56631157776422),(1153,3383607),(1154,34088551759880),(1155,18858098743),(1156,4161200148),(1157,1720444883153903647),(1158,3121505),(1159,1071984270166614182),(1160,210015244574782),(1161,7637744768020833730696),(1162,53171655395067583412431608611286155295),(1163,3473416),(1164,140754603188381),(1165,1153061709319864540),(1166,3383679),(1167,1148557009912430812),(1168,292764215570325512),(1169,1157562001754161216),(1170,140204712886465),(1171,9150310206077084893214),(1172,1157565308677881920),(1173,1157562001888608320),(1174,2555846082063747991168796903096350),(1175,140754603188444),(1176,53332622516241),(1177,495449291633590320),(1178,572013784035213392),(1179,1657393389731881008),(1180,1157494381789249600),(1181,24092926039),(1182,571987392802840605),(1183,9408668240540568117398),(1185,8560329705973257527465),(1186,2892097),(1187,62870046294216368882516103),(1188,154489907298366),(1189,1153061709319979213),(1190,27716804695),(1191,1720444882952658999),(1192,4685968442362645954608),(1193,35738154885151),(1194,292768064330924070),(1195,106115355779241),(1196,111234163051921926785728560),(1197,53332488618004),(1198,126451018555440),(1199,140754468831411),(1200,53332152754207),(1201,262470492037476332793191841836),(1202,101167217746067),(1203,12349513875),(1204,109413554888838),(1205,1261128856037261320),(1206,855785096552300691),(1207,1153060607593160878),(1208,572017632728244271),(1209,101167352160404),(1210,180325276221481),(1211,105015844151461),(1212,3416373),(1213,1445715960773869616),(1214,8781695141206178586793),(1215,69521425950599287018021011),(1216,1148557009912398008),(1217,1153058409375244457),(1218,140754468700269),(1219,3383655),(1220,9335052421375286984858),(1221,17114833121),(1222,572013781887467568),(1223,27716730967),(1224,23690199127),(1226,69825498636368),(1227,1044961022799282309),(1228,27716411430),(1229,571992890495336486),(1230,2293801),(1231,7121267470701444825254),(1232,51682885427238),(1233,125356540403766),(1234,574474002033391397286920388742),(1235,71939646596699983966560264),(1236,14966268001),(1237,69824827367455),(1239,139103657795686),(1240,3449161),(1241,436900846270709768),(1242,8681133780854952417782217212092445),(1243,1157564209166721181),(1244,1153061709319880926),(1245,170982581846078),(1246,8560320695473521459333),(1247,8117346602589449519249),(1248,3691298836),(1249,9298203974172413624516),(1250,8560320698773063245988),(1251,69827109330975),(1253,101167217918085),(1254,115461875466333),(1255,9298203974172413624453),(1256,828762948898160788),(1257,3023129),(1258,1441221704109449264),(1259,9335097462319832735908),(1260,194072325898302),(1261,572010484359217183),(1262,72241877799447149084442760),(1263,1153058409375260853),(1264,8191322758108935544991),(1265,9187302802008508194966),(1266,2629652),(1267,23623114846),(1268,194068164886588),(1269,23623114844),(1270,4161200169),(1271,35738154827817),(1272,139654889193525),(1273,67707446749699107198189704),(1275,864796144030818462),(1276,756672915240050728),(1277,125357210992693),(1278,136901480063124),(1279,1139528366354800704),(1280,193520556818449),(1281,1787965337157812228),(1282,3514697),(1283,3578974621465345032200),(1284,136353803968598),(1285,180876911181872),(1286,136354542321750),(1287,1220729),(1288,77077212197062438848536726),(1289,18790817809),(1290,101167217917973),(1291,1026923531727184040),(1292,101167352160420),(1293,1441220604597878829),(1294,9408965508355497320607),(1295,572013783363887159),(1296,180326417088520),(1297,180326417088553),(1298,1121496924677243028),(1299,436899746759081992),(1300,8117553768722198667412),(1301,180326417088580),(1302,495455339148984400),(1303,486442092244631600),(1304,9482747975546707083364),(1305,130868618288730361684992008),(1306,140202430685341),(1307,136901480063109),(1308,138550679355445),(1309,990879889623326867),(1310,5369282568),(1311,100067639189659),(1312,43985162895368),(1313,136901480063140),(1314,11275468809),(1315,53331011903508),(1316,436899746758688776),(1317,2433032),(1318,463918595073040425),(1319,35738289045524),(1320,62870636653085369849487502),(1321,1396151622304055327),(1322,1153061709319880894),(1323,1153058409173942441),(1324,9187442420738211446838),(1325,11438021783119267946551),(1326,117661570228358),(1327,218257487446025),(1328,18790916115),(1329,26391030841364),(1330,75264192600698496434462889),(1331,162730942472230),(1332,631418941461512542885877375133),(1333,18790916101),(1334,138555176681568),(1335,175926223011857),(1336,138555176222816),(1337,138553766936629),(1338,572010483352567839),(1339,9371909852130196578344),(1340,137454121574547),(1341,202317522141229),(1342,138549740380200),(1343,8560320698774472663204),(1344,1661854653530554376),(1345,1441220604597764125),(1346,35738154827796),(1347,1153061707037786271),(1348,180324604715016),(1349,9408771818932743168154),(1350,66526963794000),(1351,210015244574814),(1352,59378191638545),(1353,1144019871287582878),(1354,1121523316177813670),(1355,117658348609669),(1356,8117346603139205333137),(1357,77077544414117043620905126),(1358,9150553435095270719608),(1359,819742003734659205),(1360,92367097618472),(1361,139654017376430),(1362,828762948898177174),(1363,123709420404822),(1364,1139528916379541661),(1365,463924094107836496),(1366,69824827482160),(1367,1153027619828261009),(1368,71937838568131166416920721),(1369,138001058799764),(1373,227057674805310),(1374,3088392),(1375,1139547610426122409),(1376,140754468831457),(1377,9408708773487305965734),(1378,210015244132399),(1379,66497340320449363042345108),(1380,1044962122310688903),(1381,180326417072136),(1382,8560320698771720708229),(1384,77380661366797577248817318),(1385,124806919266468),(1386,180333128056873),(1387,968382234062151812),(1388,1022418282630906004),(1389,9445881521095975510191),(1391,1824111785142362133),(1395,1148557008570015937),(1396,828762948898250902),(1397,2293765),(1398,1657394489109307440),(1399,111230584370045441329168464),(1400,828762948696850495),(1401,67102172214685994126139542),(1402,1585336894332993567),(1403,9335097462319832539309),(1405,1148524020133961878),(1406,1134986279256465449),(1407,22953058391),(1408,77379554359465331444252831),(1409,77380587534779236272545940),(1411,495449289687285808),(1412,67103315912816914783772817),(1413,1130533264211607716),(1416,130307430523045),(1417,1010196854899879905402200621122),(1419,106115355779217),(1420,869295894964731967),(1421,77078356174452266839236649),(1422,1612358492499664937),(1425,139104060407987),(1426,1950110319858933786),(1427,4685909879623765975069),(1428,911234490275600572310266429481),(1429,1585320401323122719),(1430,9408654724793481027741),(1432,175926223011881),(1433,1148557009912373421),(1434,8523220018653901873302),(1435,968373436358566035),(1437,8120967262),(1438,7121262956098378498064),(1439,7464194160325460987491691713216556),(1440,7932969247590541836447),(1441,74961333785352945877303326),(1442,1585336894333083677),(1443,140754467790941),(1445,968375087236694163),(1447,130307430523052),(1448,77078171589914098054824056),(1449,9445881522749135503480),(1450,1585447395251576900),(1452,1040432131384615062),(1453,6912925704),(1454,963857191810539654),(1455,1148557007630377119),(1456,991273),(1457,139653278580857),(1458,125356540370998),(1459,2293909),(1460,981897982156210240),(1461,725166955476254736),(1463,1720444884026662999),(1464,1153058409375260841),(1465,9150589481488032718968),(1466,53198639737299335484866695),(1467,14093884489946423025695),(1468,125358687854678),(1469,554658800159247563837660037256),(1470,125354929758238),(1471,1148557008100139198),(1473,9445881489758954447005),(1474,53199119357155448965939336),(1475,14906410433264178700348),(1476,869299193969549462),(1477,9187518980837935972488),(1479,118205620953129),(1480,140204713017537),(1484,106115154485396),(1485,9445881522747390484639),(1488,1612482187558133839),(1489,18790817812),(1490,3514388),(1491,15906668685),(1492,6912925716),(1493,20605184100368234123130393486312914948),(1494,140754468700339),(1495,9445872497403442266260),(1496,120960709066900),(1498,1441221708136063035),(1499,887310293809660038),(1500,1441220604597854239),(1501,18790817799),(1502,1026940575633997924),(1503,120960708026389),(1505,991252),(1506,216195324518236168),(1508,6510133289),(1510,990910128676315293),(1511,138551350992960),(1512,68916704534140921744228452),(1513,6510313513),(1514,981902380337037398),(1515,9445602261634725052591),(1516,8744747577974843482260),(1517,1950128466028929083),(1518,56630687735837),(1519,122060220711062),(1520,122060220317767),(1521,1333157301674344456),(1522,1589891629169811464),(1523,8117535719684710203400),(1524,1657385142253649997),(1525,23624130657),(1526,5369266184),(1527,8781690634858913194150),(1528,180326685523973),(1529,106115154485405),(1531,1139547059999326328),(1533,4161200136),(1534,1117012568180719693),(1535,138555109081189),(1539,1400689309610598431),(1540,2293767),(1541,77078356174455570743861416),(1544,8412706209390170570900),(1545,170432825663543),(1546,869294245563146388),(1547,122408425186410819356295234),(1548,119688342092277903713206338),(1549,238048428613670),(1550,227057674862654),(1551,56631359160407),(1552,26391030841352),(1553,180326148710470),(1554,53332622835720),(1555,123159329734855),(1556,1585335794821480477),(1557,193522435891229),(1558,999917328870326343),(1559,436900846270316552),(1560,99515802632220),(1561,138553767215134),(1562,21542453303),(1563,138551350829120),(1564,138553767493696),(1567,1062975421308903557),(1569,69823350890544),(1570,9445881521098660233422),(1571,9445881522747927675086),(1572,136902083264576),(1573,139654889193573),(1574,139654890029182),(1575,8117490718327281189009),(1576,138553767673942),(1577,101167217918109),(1578,125358687887446),(1579,130307430326404),(1580,4685909887870774411272),(1581,8120967255),(1583,139654017458350),(1585,126457864577158),(1586,1396172513696210991),(1587,1747451636101980164),(1589,122106193731505510781788213),(1590,9408961004756541432034),(1591,6198817630840223883304),(1593,77078171657473041341350078),(1594,515044718053547161499015979150),(1595,233662126604368),(1596,53332622934103),(1597,111229698818230316463652944),(1598,1720444884026351671),(1599,1657384043010195473),(1600,24025817167),(1602,14093884486098132410399),(1603,495449291499372592),(1604,194071185162320),(1605,1139548160047939757),(1608,9187550532977523703905),(1609,1585320400987488287),(1610,1121526065091354820),(1611,111230362923552006816268357),(1612,6752265023136403062824),(1613,815243901531111464),(1614,9187519006128649724039),(1615,292756518183534600),(1616,140204713124060),(1617,136900472651816),(1619,140204712665245),(1620,202322018680940),(1621,1121527164602982497),(1622,1153058409308528824),(1623,153935184896008),(1624,9445602262734303633553),(1626,77380661294714143680905388),(1627,9408979012556504359093),(1628,9408965514402811355326),(1629,22012264465),(1630,3691323430),(1632,572017632728301606),(1633,22952075351),(1634,68725987041367),(1635,196819964190807),(1636,1126026915805282482),(1637,8117454689530262225029),(1638,139100570427549),(1639,8117513249521168261254),(1640,1148557008368713906),(1641,139654620758117),(1642,1139548161390117057),(1643,227053513662495),(1644,67),(1645,436887651124420649),(1647,136349106503689),(1648,9445881514501254799550),(1650,139105000063133),(1651,8121016407),(1652,9445881522747860566175),(1654,1121502422235496596),(1655,1148557009912316094),(1656,35738289143863),(1657,1657385141381111849),(1658,170432825581599),(1660,130307430326444),(1661,1441187618577842207),(1662,3468280650071825096723),(1663,8523395679382683246727),(1665,9408970018003512787175),(1666,2293777),(1667,1914090322020401200),(1668,8191322758109539254407),(1669,193528878342224),(1670,139104999415917),(1672,8302025731200729170068),(1673,1144031963700273247),(1675,122113314260292952658534455),(1677,1153061706366836926),(1678,202317522018321),(1679,2695489),(1680,207264854622246),(1681,1720444884026400823),(1682,4685968444013859700798),(1683,1153058409375342773),(1684,1441187619047645213),(1685,130307430326419),(1688,1148557009039925468),(1689,8523224525002509721750),(1690,100617462030484),(1692,139654017433777),(1693,9408884439712303276198),(1694,9408965504507206557855),(1697,1040457421293019305),(1698,1121496924677243037),(1700,9445881522748464226476),(1701,125359358943328),(1702,4697784337),(1704,16040902799),(1705,188025011970135),(1707,136354744500320),(1708,138553498476640),(1709,1153058409174016169),(1711,7010555477762455486575),(1712,1148557009912447198),(1713,7342659926432953974919),(1715,7464233776522707283905759834374210),(1717,9371990951566763475142),(1718,2576128491667288936085707345477676),(1719,13577375647635077586992),(1720,8523620439),(1721,124809335308436),(1722,193520556818509),(1723,252559716987521837668862312452),(1724,71939646596753318401589398),(1725,9371986446865275478185),(1726,8412679160296561352741),(1727,1008926177124515936),(1729,1121502422369738900),(1730,125906363785385),(1732,9408965508355497320620),(1733,990907379897245829),(1734,124807321968794),(1735,1657368647431487533),(1737,1157564759124418752),(1738,117661570228361),(1739,10920927384338698674184),(1740,137454121533589),(1741,1071984270166999175),(1742,8191322758105713942663),(1743,188029843783767),(1744,37782953658532082238308398),(1746,4685968444013389815863),(1747,3800466176181140889641),(1748,140204713123997),(1750,1062977070778040357),(1751,633901773084911502994940526737),(1753,9408979025201826889756),(1755,15089914069593136472110),(1756,9371815281490656215056),(1757,20771337592410081520240230993746149422),(1758,162730942472228),(1759,33551491928950896100589612),(1760,56630687752233),(1763,869283249305419806),(1764,1657384041869484049),(1765,140200551743647),(1766,202317320691753),(1768,7121271975400583823510),(1770,59847953106111429574983815),(1771,1062977070777999524),(1772,14610298723676822274079),(1775,9445881521098123124919),(1777,11806335077677747380245),(1779,633902377621486702610177392800),(1783,14905446628856175190060),(1784,9335178526558940012692),(1785,23624147041),(1786,1135026966690889852),(1790,9445881489759290073248),(1792,9445872497403643732116),(1793,981897982156013608),(1794,193520556679197),(1795,14905446628856040955950),(1796,6198808639032118452264),(1798,53199193144132843315757192),(1801,105015642783903),(1802,4462669912998029629435390536597644),(1804,106115691372716),(1805,1657381293090275375),(1806,1139547610493231285),(1807,11438305440069153259526),(1808,3579082729298489434143),(1809,70126220757662196286144644),(1810,8264965591174996852832),(1812,14905446628856040898589),(1813,9408708777334588899358),(1814,125908712800453),(1816,9150409306713055330424),(1817,67798376576661560823769888034120122434),(1818,140754468831389),(1820,235304012013662),(1821,574468863360720706075104714918),(1825,9150598490336890331256),(1826,9150598493085333971064),(1827,69824827482120),(1829,7121298997547969519761),(1831,9408961000907847622825),(1832,77380550483645308269215760),(1833,76170886956420411942076580),(1835,1148557009912365228),(1836,70126220762169095992148113),(1837,56631359144023),(1838,9408979025202364457129),(1839,828761848916811924),(1842,196819494035503),(1843,616564265785070718620582330505),(1844,24763727889),(1845,9408965514402811355295),(1846,122113314269300151913152556),(1847,4362584081),(1848,175926222970927),(1849,1148555357825917087),(1850,14093884486097461321759),(1851,574474000741979680196294533256),(1853,9408956494009484279928),(1856,196821105041495),(1857,631424986385772032009985843350),(1858,15034138745),(1860,636378257774015576790543966358),(1861,194068164870192),(1863,7342632904285098229892),(1865,20805115959),(1866,9297983259302731743356),(1868,56630687957000),(1869,1153058409173934249),(1871,175926223028241),(1875,175926223011885),(1877,1657384043010334737),(1881,1477234008789229576),(1882,9445602261633785389213),(1883,9445872497404247736480),(1886,1153061709319626942),(1887,233653603672112),(1888,9445602257235940212895),(1890,1121523316176773159),(1891,633894820470041539474336661672),(1892,14906410421716555104311),(1894,123323420585954960468361245),(1895,1076487318427615404),(1896,6510313492),(1900,8560329707621518287023),(1901,9371990951566763212966),(1903,9335178526562966929580),(1904,810742502202318983),(1906,14906410421716555063325),(1908,6490633543660572011995914073202717),(1910,122113314174702019078897693),(1911,436900846270488596),(1912,53332622516244),(1914,1153060608197492909),(1915,77078356052819889910890526),(1916,58492522448082075042694697135748079645),(1917,14906410421716555120693),(1920,436896997979709460),(1921,35738154770452),(1922,1148554809681158351),(1923,5192910944804508034723052925460600),(1924,35738289102896),(1926,21542395911),(1928,1842030526073356337),(1930,227057674756183),(1932,140754468757724),(1934,136354743648309),(1935,6308945940),(1941,125355600289832),(1942,16644833367),(1945,572010484828807188),(1948,53332622835732),(1949,16643792983),(1950,1153061709319733357),(1952,136900472733736),(1954,262463238002875734110222065670),(1955,140754468700379),(1956,77380587498735597859897489),(1958,990879889489010821),(1959,67103020796430335752716433),(1960,512564606734553706001419346056),(1961,1139536614974398628),(1964,2531348),(1965,188022327140359),(1966,6491064351629503831386682147708934),(1967,69825498677335),(1968,9335169517714444107896),(1969,1153058409308233897)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2743080 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1de45c481ab0ee9 0x21ac174868b1152 0x2d8441d468b9076 0x1de625488a88eeb) (w 0x19823c4c1d11979 0x325c1f647d58c5a 0x3c54232871b0f02 0x32b42e889390fe3)) (q (w 0x12bc45b837b1956 0xec449c482391ba 0x237425788b706f6 0x394241fc83b0eea) (w 0x210628189310fb6 0x2b42421c5050321 0xefc3c385f70ba2 0x28f435885610392))) (q (q (w 0x284c1028c2117da 0x2abc1b087cb15fa 0x11946e088cd00da 0x20022b0c84111c2) (w 0x230c41f856112c2 0x1b46e088cd1046 0x12bc45b82f71076 0x22cc345877511ba)) (q (w 0x27122b0c77511ba 0x3e439b45f795a6 0x1854461468b90f6 0x28d429a8bbc9047) (w 0x14742928bbc907f 0x3ec07a87368a3b 0x14c42958bbc9083 0x2c60588454908f)))) (q (q (q (w 0xf4c139827b00b2 0x46c07d801102f2 0x5f451d814d0e6e 0x214423809900fa) (w 0x51442081729093 0x2140be88471092 0x2182420c09900fa 0x1a2c462884986d6)) (q (w 0x2ef445681731516 0x51627084e9028a 0x310c6d282811abd 0x11b43bd80be909b) (w 0x9fc05984548ef7 0x22b442688c50bd2 0x15402988610ef6 0x440b5868b008e))) (q (q (w 0x2640a28a3b0e6e 0x46c042807d02fa 0x2c602580b08167 0x2c402c8441017d) (w 0x5e4139827b04da 0x1cdc08d80110166 0x5f40a28a3b029a 0x227c04c807d010a)) (q (w 0x213443040b19082 0x9b413584bf0d16 0x227c04c807d02fa 0x28a2059c8ad118a) (w 0x2ac4424414589c2 0x2fa135c0af0092 0x227c04c826b0166 0x22b441f88c51082))))) (q (q (q (q (w 0x2ef4221844f0a3a 0x2c4042817d028a 0x1cdc43d88488167 0x147446288ad0166) (w 0x210444f80b1107e 0x5da058c07d010a 0x2f42059cdcb0a6a 0x21841b5889f01aa)) (q (w 0x4642a881731c26 0x9b6709884884d7 0x9b40b8868b1091 0x23141358847113e) (w 0x53427488ad0166 0x20c05882370232 0x5145de809b00fa 0x22ea058c08502fa))) (q (q (w 0x20c40f886ed0b2e 0x9ae43082a30167 0x12c2059c0b310c1 0x9ac1ca80b305f6) (w 0x3634118889f115a 0x22ec37688308167 0x14c05f85970546 0x1a2c43080b3008e)) (q (w 0x5f408c8d8d02e2 0x2182059c89f115a 0x12439b887b1342 0x2c5c05f827f0392) (w 0x231444f80b3046e 0x211c22784430892 0x1f427c883f0a3a 0x5f40a28bbd0136)))) (q (q (q (w 0x2c443a8353010a 0x111c05f40498106 0x45c39b804700a6 0x15440bb8179162e) (w 0x2c443a83530092 0x5f40a28bbd0136 0x12603e80850106 0x13045d38ce51045)) (q (w 0x11c0a38443177a 0x5dc0b880ed006a 0x1f40738737012a 0x214024814302fa) (w 0xa8c79988308163 0x21841b588750162 0x1a2c46288ad113e 0x5c441f851d108e))) (q (q (w 0x35c042817d02ee 0x39c39b80950286 0x2302058c07d0092 0x354c456861b095e) (w 0x1bdc48187410f22 0x5cc07d82d1113e 0x1cdc04a814302fa 0xccc03e804901ce)) (q (w 0x384c4308dcb118a 0x227a024c0830162 0x147442388ad06d6 0x21d443088c50092) (w 0x2c41a98e131b96 0x27aa024c0850106 0x39c0a440b193d2 0x126024817d022e)))))) (q (q (q (q (q (w 0x2d42059c07d0175 0x6ec6bd41438a5e 0x51e0f382df1a66 0x21d20b8cab30069) (w 0x88467641bb8c26 0x14a4262422181da 0x3ac073801484d7 0x9ce6038cf484db)) (q (w 0x2e444928b110595 0x13063088034897f 0x52174c2e90069 0xd2262c0ff01ee) (w 0x34ac70a451d97e6 0x180426383130926 0x19b43ba431382a2 0x38c45044c79152))) (q (q (w 0x1a2e071889c8cdb 0x10c2376c0e3113d 0xeba39bc86b036a 0x28e401a47758922) (w 0x17439b8774907f 0x1cde42e8775036a 0xeba3bac66f0bd9 0x6fc2cc855b1ca6)) (q (w 0x17b42298a509083 0x2092423c22b18be 0x2dba424c2f9035e 0x140c2a48757123a) (w 0x1744424898110da 0x217402e84651922 0x21262ad85990956 0x1744248e1d10b1)))) (q (q (q (w 0x21262cc84ab10ba 0x217a426c1af10b1 0x2126424884f895e 0x1092428c05502f1) (w 0x1fcc3eb82a3108e 0x2bd461487bd167a 0x11943d7875f1402 0x21b439b8b6f0a06)) (q (w 0x21ac6ad866f05f6 0x213c64885d11092 0x21742b885990ab6 0x212433f44258956) (w 0x1096212884f0a7e 0x20fa423c97b070d 0x393c72f883f9092 0x156c3108737084a))) (q (q (w 0x260c21844258956 0x1664424886b084a 0x1cde255885c884b 0x213c2cc81991099) (w 0x20fe41f8425104a 0x17442328c971595 0x21262cc855b1922 0x1eb44d8884d8f0e)) (q (w 0x1fc443648538f56 0x12ac42e806d107e 0x156c4278c910ba2 0x109621288250b32) (w 0x1fc60f78d631939 0x336a41fc1af1059 0x1d401a8c9d077e 0x107400948559076))))) (q (q (q (q (w 0x29e4152862d1e0a 0x2104116822b0ab6 0x185442a42a580ea 0xd406782a5002a) (w 0x16642ad8c9100ea 0x6bc41d48558956 0xd41d781b70c2a 0xee642a83b900ea)) (q (w 0x273a42bc44508e1 0x21542cc855b0772 0x33c16c84068773 0x156c17981e71a86) (w 0xee402e883f0b32 0xb6621284ab00ea 0x1d402e843110fd 0x18b41d48b688773))) (q (q (w 0x1c8442643a991d2 0x18b6296877e880f 0xb6421283b91891 0x273c15283fc85b3) (w 0x1dd455183f5193a 0x19bc33a85990ab6 0x2972152c2f1195a 0x179c13d8a950fe2)) (q (w 0xbc425582a503d6 0x1664532814683d7 0x324416c81eb05e2 0x51e21285990ab6) (w 0x22740f5c05d0cfd 0xb6603a8a6c854b 0xb621dcc51b0fa9 0x227216cc425028e)))) (q (q (q (w 0xb6402e851b895e 0x10940a380750956 0xb6630a8a70828f 0x181c4a184a3019d) (w 0x3a2432b82df019f 0x16745b881e705e6 0xb7c06782e4884b 0x33e2ce81e705e6)) (q (w 0xa9402e8b0710e1 0x92476f42a58cfe 0xa9472f82c3091e 0xe3425782810cfe) (w 0xccc5b881e705e6 0x17fc08f83f50ba2 0x9ec55189430c0e 0x16740a38425019e))) (q (q (w 0xe3c05e42a58956 0x71a127ca93049e 0x3cc063824f1cbe 0x87402380731c46) (w 0x79c1528029042e 0x47c2298c5f16e2 0x2a8c4a186071a66 0x51c21280cf04f6)) (q (w 0x293a152c2f30b3a 0x12bc33f805d07ce 0xa040678333084b 0x79c2ce8b71071a) (w 0x21c402e8d928caf 0x2d405780650cae 0x31c69a81c71716 0x2a5c08182a91526))))))) (q (q (q (q (q (q (w 0x79c2ce8b71071a 0x37c40f40af819e 0xd421287d90f7e 0x1c401282c50292) (w 0x39dc747805b004e 0x2bc079816b02ce 0x2dc40f38281071a 0x15425183bf0666)) (q (w 0x962ce82f3019e 0x2be179896518e9 0x2bc2ab89650325 0x3cc127870b038e) (w 0xa410b854f074e 0x2dc40f382f3004a 0x113422083f5019e 0x1542ce84a314ba))) (q (q (w 0x85c14f8072804b 0x79c179859d1716 0x16c40c82d880e7 0x132c0398249043a) (w 0x79c17983bd0926 0x29741fa83bf0b3a 0xe9c06382c5006a 0x36244c0836d152e)) (q (w 0x128c2ff8605004a 0x35e448784a500aa 0x33c152897d0b22 0x16740a382f303ce) (w 0x1560f18d3a804b 0x21ac039c1471345 0x28ec00a40af804a 0x19bc7b140b59e9a)))) (q (q (q (w 0x1bf41d58e5e818f 0x165430380cf83c6 0x174414086a10b1e 0x3aac2f985fd0f7a) (w 0x38cc46486e48207 0x5ae2dd82870bde 0x165430381e9019d 0x5ac49985d10b1e)) (q (w 0x24744328cd90206 0x1d743c38757087e 0x367c23285030a92 0x140c2a4875711fe) (w 0x17417c8e5d10da 0x11940a388610b3a 0x33e0128abf10b2 0x1cda081cc170655))) (q (q (w 0x9442f80af019e 0xa544234025895e 0x33e20d8856815f 0x21ac25581d310b9) (w 0x1ce012814700e6 0x1b920b5c3ad1399 0x5a45ae41c7864e 0x125c2c38d830cc6)) (q (w 0x66434d835b1586 0xaac1768afb0cde 0x230c0d184dc82d3 0x3432127c6150522) (w 0x13cc24985fd0c02 0x35c1f383ad0f1a 0x1b464f8a071466 0x93c02e8d7d08ca))))) (q (q (q (q (w 0x944fd80350522 0x1cc176803505e2 0x940a38f2b028e 0x93e03982ed006a) (w 0xa961e88531094d 0x20ea127c4ab049d 0xe3641882a98c26 0xc4a1d3c04f0069)) (q (w 0x8d471a8b03174e 0x22a41f3867509e6 0x22a2189c0d710e2 0x74c41143ab8c2a) (w 0x940a38617113e 0x74c15443e78956 0x3bba212c82d1062 0x313221fc465142a))) (q (q (w 0x74c155843f0a06 0xd4212804f084a 0xa44232869c887f 0x113630988750fc2) (w 0x10940b482ab18a6 0x1b425c8916892f 0x125c461887f094b 0x10fc6058169084a)) (q (w 0x93c25583e7006a 0x1ce0398025028e 0x22da0b4c6131159 0x12ac44e816903a6) (w 0x1cc2578147004a 0x1ce0668148804b 0x2382066c291126d 0x1eea0a3c05d0862)))) (q (q (q (w 0x1b45654149855e 0xae40f5424f9172 0xf9e165803483d7 0x1096016862103d6) (w 0x16742128983028d 0x124425588ab107a 0x1ac4390824e828f 0x51c127c06d0216)) (q (w 0xb2a0a3c4af075a 0x12bc127442585ee 0x36e410f424f875a 0x27c2218c05b00d2) (w 0x85a21fc147157e 0xd460a81e3052e 0x167417d8491087e 0x51c016824f107a))) (q (q (w 0x93e0278584828f 0x109221fc1d31895 0x125e01a842581da 0x10fe46281f9087d) (w 0x16744c1805d1895 0xebc462843f107a 0x10fe479802d028e 0x2b2182c3290609)) (q (w 0x2b60168147075e 0x1d8c4f584cf1df1 0x41c35986b50e0e 0x26dc16587eb01ae) (w 0x7ac1e080350cfe 0xb446c8cd906f6 0x12bc45c843f0c42 0x7ae01284ab1156)))))) (q (q (q (q (q (w 0x12e608584d711d5 0x10c42c284250fd6 0x22e405686210c3a 0x7ac49c8881095e) (w 0xebc462843f0c32 0x393a056c02d028e 0x51e0768e5f15b2 0x15473982991c75)) (q (w 0x6b472f853903c6 0x7ae2ce814701da 0x53a218cd030cc9 0x13c412882370232) (w 0x2da409383af0842 0x156c7828e4f1c5a 0x10fe0568a350b3a 0x126a0f5c2f903d5))) (q (q (w 0x1d5c37c88ff14b6 0x2dac21f44dd8ec6 0x13742a584d70fb2 0x1dc43f861310ea) (w 0x10fe23280250572 0x36402f86851c3d 0x1be435a81070216 0x135c2a584dd8ec6)) (q (w 0x39740f5887f0fb2 0x15ec232843f006a 0x942ce81f919b2 0x7ae3df8495015a) (w 0x7ac3fa85050741 0x198472783a883d7 0x21d4199855b1e0a 0x24bc43f861305a2)))) (q (q (q (w 0x20421d4c59d004a 0x21d40e480370ab6 0x15ec30982d31c3e 0x1b3c012849503f2) (w 0x132c1d489290e96 0x1d8c2a4854b09f2 0x119c35586b51206 0x2b466c81eb1a0a)) (q (w 0x119405741eb90f2 0x13c40a9817d0f96 0x17446fa85b5000a 0x156c1068f05024e) (w 0x200451a86171186 0x1fa406b859d12a6 0x9405681eb0c2a 0x2be15c807701be))) (q (q (w 0x1a94169803f0155 0x1aac358868d1206 0x1a47378d051bde 0x2d201fc46519b2) (w 0x2004346817d006e 0x235466c833d1bde 0xdc01f87ca806f 0x14d4218403791aa)) (q (w 0x13c401b403f8bc6 0x200451a803f1bea 0x947848333067a 0x313a01bc2b900ee) (w 0x13c43e5820d82fa 0x28d401f8df5052a 0x54c0b081508753 0x2e120b0c4f10116))))) (q (q (q (q (w 0xa543e5817d0136 0xea46e581611bea 0x10321d4c281146a 0x127c649850f085a) (w 0xea44008e210a0a 0x1d043af810b00b6 0xdf416886f70d66 0x3364057831f006e)) (q (w 0x38406d80d70b3a 0x7ac30a87e911aa 0x1dc06f8025015a 0x3d6c70f40378572) (w 0x15ec46a86db0d92 0x23fc15c807703f2 0xb4419a833b05a6 0x9408386ab1206))) (q (q (w 0x25e4383823b0c2a 0xdc08386ad0d66 0x1b943a5403783d6 0xcec35a876319b2) (w 0x1acc3838381066a 0xdf60da85f6815f 0x940578613117a 0x2be08382f90b3a)) (q (w 0x1d2c372833b0b81 0x181c72743a999b2 0x3b4206ce5f058a 0x1f941d4442d85f2) (w 0x2bc194831b085a 0x9408386b50ec6 0xc9c1468a84815f 0x8fc1c340af815e)))) (q (q (q (w 0x1acc3d187070c6e 0x1a3a11fc3270d5a 0x18dc3a584d30e6a 0x240c47f87a30ebe) (w 0x1c043838f0d0036 0x16fc1c386970dfe 0x15ec1118327051a 0x88e01281f919b2)) (q (w 0xea217ec33505f9 0x37ba218c2fd11e2 0x236c218833b03ba 0x1be435a810b15d6) (w 0xbf466c83a90ec6 0xd421687e483bb 0x27ac4868636887f 0x16a421f84d70652))) (q (q (w 0x940fc822303ba 0xca405842238af6 0x88c05740b189ae 0x34f440040af806a) (w 0xefc47a84f90a0a 0x397c0d680550a72 0xbe4232814701da 0x103202ac59d1cba)) (q (w 0xbe435a810701ae 0x1abc5758156828f 0x1bfc3818f0d1206 0x38142678ee907e6) (w 0x51c3a1876313d6 0x23541e080550fd2 0xdc01a8e5d015e 0x16740fc8cd903d6)))))))) (q (q (q (q (q (q (q (w 0x2b406380ad004a 0x18ac15a8cc8806f 0x8dc4ee859080ab 0x130c0a740af8152) (w 0x51e2f18ce0818f 0x7ae456861314e1 0x2272111c59903a5 0x110426d42b58956)) (q (w 0x1d0c24c443f8bc6 0xfe420e44418a06 0x349c02e441d8416 0x29fc1d7405d8cea) (w 0xb344058c6c893f 0x11940ce44c3804a 0x136e2e28126833b 0x5da287c4f30fb9))) (q (q (w 0x2cb229cc09906de 0x45c29cc5390ea2 0x382441d40e581ca 0x2cc441a8ec88a9f) (w 0x209c226887e8aaf 0x5840b186608b0b 0x20b40ee883a82c7 0x1b44d34587906a)) (q (w 0x209a2d4c831113e 0x92c047454f8a9e 0x32047c0bf0172 0x34444e400d8022) (w 0x2e614889208023 0x20bc43987f900da 0x4e009800c8497 0x1c7422d843707c9)))) (q (q (q (w 0x6bc43844378f06 0x176469240118022 0xb54762849a8b83 0x1ec43d586f90e7a) (w 0xb56012833f1a46 0x127e2cc855b093d 0x17be2f1852f1371 0x7aa16ac2d502d1)) (q (w 0x35fa0f5c4af0c66 0x2b44eb8ebd150e 0xe144ea819b0666 0x156c4258703040a) (w 0x74c125806d0522 0xbe43108623105e 0x12ac44e8873006a 0x17da32bc025095e))) (q (q (w 0x1b414882050336 0x227441781d30446 0x21cc01a86570956 0x7a476d4685895e) (w 0x3bc0748ad3002a 0x397a34dce591cbe 0xa0414c8a4f01ae 0x1a844b380148d4b)) (q (w 0x1f0c34d81b30d4a 0x3974056833f1cde 0xd432b86850b3a 0x195e01284af10e6) (w 0x10b6194842d0fbd 0x1c043568c091eb9 0x103433f468599b2 0x12bc32b859d1306))))) (q (q (q (q (w 0xc54350440d806a 0x3a42d780150f86 0x10b420680d701de 0xd42ce89830cfe) (w 0x195c53884af10e6 0x10362cc8168862b 0xb2c216c19b0409 0xa4418287df01da)) (q (w 0xd418a882f00da 0x195c53884af10e6 0x13c40458162862b 0x28d42f28d7f165a) (w 0x112c2e882d5015a 0x299c0e485930b22 0xb2430186071496 0x188c31084f70336))) (q (q (w 0x3b4148806d0496 0xbe441783050fbe 0x12ac44e8873062a 0x12bc32b8a71004a) (w 0x7243d4408b806a 0x92e149820482c7 0x1674111840d0ac1 0x5a216ac08b006a)) (q (w 0x248c17b819b0bee 0x22c16a8d2706f6 0x27c2c84315806a 0x12540b1809f8b26) (w 0x156c0b4416380da 0x92c3e1818302c6 0xdec491806d062a 0x2b469387db0ff2)))) (q (q (q (w 0xd404582d50332 0x184c4914163804a 0x22c16a837b1a4e 0xdf4456424b806a) (w 0xbdc0b1882f0496 0x22e04582d5006a 0x58e01a82f706f9 0x22e257808b0569)) (q (w 0x60c36c8be3013d 0x225c2f987c10f1a 0x1fdc28384fd1b42 0x242c63e8649069a) (w 0x66c42984650c96 0x2b425585610bee 0x32ac0cc86750ba2 0x1b42ad8599195a))) (q (q (w 0x9466c81f9009e 0xd417b808b0a7e 0x58c628404f9946 0x13c2ce8abf0956) (w 0x13c6b88036809f 0x8843dc409f8116 0x267417b87d30fde 0x1d5c1998d051852)) (q (w 0x1f6c78a864d0d56 0x17405685610a06 0x22c02780350332 0x341202ec025013e) (w 0x31ba0b1c08b11d6 0x26743dc8499155e 0x1d8c3ab86b511fe 0x187417b816313d6)))))) (q (q (q (q (q (w 0x27c045804f00ba 0x1df45944163806a 0x1ad422087270f0e 0x11942db873f0d62) (w 0x1f943f0806d133a 0x134c26684d70fa6 0x166466c857b02c6 0x13c02e82230ac2)) (q (w 0x13e01a809f0116 0x2732110c33317f5 0xe5c12481630386 0x18246588a450442) (w 0x3b42128ced142e 0x1742cc861d009e 0xd401282f7013e 0x140c33080ac809f))) (q (q (w 0x22c300849909f2 0x27ac0b58aca80bb 0x23fc390876300ba 0x42c35586b10d6a) (w 0x134c0ab409f8116 0x240c66c854b0e96 0x1c9c2ab415791fe 0x27c036838c82c7)) (q (w 0x16fc2fc409f995a 0x11942c385d1051a 0x20ec1b580ad06aa 0x1aac3c0899d104e) (w 0x1254027808b0af6 0x8e40ee416b804a 0x20ec01d87ef165a 0x33640368827106a)))) (q (q (q (w 0x119421e812d006a 0xd440d80ed0af6 0x3c5405683550bca 0x23fc02e8025009e) (w 0x3b404f862302d6 0x17601a808b1036 0x1c843c388490375 0x209c036899d0d62)) (q (w 0x286a04fc08b009e 0x1abc66c83a90486 0x1ad43b186b30e0e 0x5ae35887870582) (w 0xc9c1468e8b02ad 0x2bac2c3883500be 0x11940b5899d0216 0xbf466283c1092a))) (q (q (w 0x33342bd809f02af 0x174310808b004a 0x13dc43f409f806a 0xb2c0cd809f1076) (w 0x188466680ed009e 0x58a04fc03500ba 0x342c38409064e 0x2b4061803f146a)) (q (w 0x33141b580070fde 0x20d441d805f0076 0x26740858aeb104e 0x27c37f86ab020e) (w 0x187431083c1199a 0xd466c857b00ba 0x1254012812d009e 0x188440d400d8116))))) (q (q (q (q (w 0x191433f403f999a 0x13c2ce8983006e 0xd4045853f007e 0xfc01a400d801a) (w 0xd4255801080bb 0x328c045804f0a7e 0x3b472f400d801a 0xf5c4b280148023)) (q (w 0xa42c9821d1b2a 0x397c0f182710bce 0x181c629402981da 0x167401a82f90052) (w 0x3b401a4029801a 0x324430382c5013f 0xbe4045802902c7 0x36006859d006a))) (q (q (w 0xbe40b1827b0021 0x3404580350b3a 0x269c03682a88023 0x12ac01f80d10b52) (w 0xccc04580351956 0xa60128011001a 0x372c51a81610025 0x58401d8c3282c3)) (q (w 0x30e46d280ad0bc6 0x12ac076803f01a2 0x44096808b19b2 0x342e88025009e) (w 0x10840a8403b806a 0xc34664820b090a 0x130c0b08371055a 0x9416684ab01da)))) (q (q (q (w 0xd413d8011009e 0x196c2f1803b0ab6 0x24120b0c029001a 0x7240b9817d148a) (w 0xc34229844f0226 0xdcc08f8aa31db6 0xec2ad816106ea 0x34199802904f6)) (q (w 0x94166804f0022 0x1d5c50d83a88053 0x20ec0ab82fd186a 0x3444f68827106a) (w 0xa42cc84ab007e 0xccc04580350af6 0x940278011001a 0x460e98584801b))) (q (q (w 0x4427d8ee90fd1 0xb0445f81d3089a 0x336423288490322 0x1e1c390806d0e7e) (w 0x1d8c35987070d62 0x94006899d0d6a 0x3be2008c08b009e 0x1c1c41a882719b2)) (q (w 0x42c35a87630d66 0x15ec481800114be 0x13c012808b19b2 0x6365800d0fa6) (w 0x41c08580d914bd 0x336439580010d56 0x600687d3106a 0xa627d84cf18f1))))))) (q (q (q (q (q (q (w 0xa400084dd1c09 0x15ec00887d30782 0x22c006802519b2 0x34441f88708003) (w 0x13c04580350002 0x35c443840018956 0x1aac6f181068023 0x3c547af803b8dfe)) (q (w 0x141c774403f867e 0x1d5c7028549168a 0x119427a8cd90dfe 0x297c08540d1867e) (w 0xfc45180d08227 0xfc6b887dc807f 0x22c01284ab0022 0x36056800d009e))) (q (q (w 0x167401a82f906f9 0x442558c508023 0x343228e5d006e 0x22c01a80010b3a) (w 0x13e41998cee8003 0x18fc25d8012801b 0x46313866708ea 0xfe12c8265160d)) (q (w 0x415c80771039 0x81c77081f0809f 0x179c656808b952a 0x2f542e386390896) (w 0x137c2778c95075e 0x32ac01282cd091a 0xae403b84af113a 0x22a056c04f0002)))) (q (q (q (w 0x94166844b0bce 0x2692045c0010572 0x3462ad80090ae2 0x332208fc92f0bd9) (w 0x2f520abc47b0c52 0xadc0ab81270b8a 0x2044007811f0462 0x22c06881bf040e)) (q (w 0x941668cad1dea 0x156c00082b900ee 0x9dc71d408b8b32 0x3462f68d391ad6) (w 0x7a41fe847d00a9 0x112c2f38a95046e 0x20b409081b701a2 0x19d43338871035e))) (q (q (w 0x16642ad808b0c42 0x13c257889d1956 0x2b400082b900ee 0x1c844ba882c8117) (w 0xb4c1d286f503d2 0x2a5411b81c900aa 0x32ac012844b0bce 0x1dc257889d08ca)) (q (w 0x1a244cb80010572 0x121c1d6855b0b32 0x156027808b075e 0x20b40d78cd510e1) (w 0x34600082b900ee 0x47e11880110bd9 0x47c0548e67015d 0x55c51f898901a2))))) (q (q (q (q (w 0x121c02a8bd50c52 0x22c24f83af0d12 0x12bc44e8cab015a 0xb34027855b0b32) (w 0x415c8077004a 0x13bc009404f8956 0x22e492805589be 0xd3c054c9d915e9)) (q (w 0x1be467a40ad8a16 0x185400040af8f62 0x12ac02788a901a3 0x3b6c225841c823f) (w 0x8b415b822b152a 0xae402780091082 0x1664405800f0002 0xb342ad811f092a))) (q (q (w 0x265401b4121804a 0x1b746334037823e 0x55e06b8d72823f 0x72416984070de9) (w 0x940fc806d0242 0x13c0688a711956 0x9401b883a804b 0x13c0688a7108ca)) (q (w 0x13c00080d114e6 0x9617c80348003 0x14201bc5bd0005 0x2914759404f866a) (w 0xbdc01a40518f72 0x48602981f481a3 0x441982331945 0x28b20b0c4af105e)))) (q (q (q (w 0x13e42e880551e7a 0x205465c865f1d7a 0x20f4337862703a6 0x1194255882d02c2) (w 0x2aaa0b1c4af105e 0x20b20b5c46509ae 0x441984ab0b12 0x1414715866282e7)) (q (w 0x20f4337854909f2 0x12ac416846502c2 0x5cc3ad84af105e 0x20bc3ad89e6835f) (w 0x1fba0ddc173095e 0xa040dd85051706 0x1e140d785d10f6e 0x20ec0b587d302e6))) (q (q (w 0x20cc255882d02c6 0x19bc257882f0002 0xb0a0b0c161107a 0x2bc5bb41638372) (w 0x5ce2e98768815f 0x6be0b0860d1071 0x6ee0b0861b1071 0x2caa0e1c1610845)) (q (w 0x297c492872b0996 0x2214083810b01b2 0x6bc41d8b5f0fde 0x1ad43af81c31c0a) (w 0x20a40dd879b0f32 0x2ec20d7c83d106a 0x29f20ddc0eb076e 0x20f40d787d3194e)))))) (q (q (q (q (q (w 0x1a3a0d7c1611072 0x70e28483f314c2 0x3d3a0eec9cb0069 0x12a424541f18a6a) (w 0x20bc0b0883903eb 0x30245d541af835e 0x2a3426b8bc301ba 0x119441a88291c0a)) (q (w 0x1e643af879b0d6a 0x141c0b088390c36 0x1302103c1af09fa 0x886181820b999a) (w 0xe041c281db1c51 0x2dc0258c6283b7 0x88e29b808314a2 0x20cc2e983bf0905))) (q (q (w 0x20e40d7861b0f22 0x2d43e9424382c2 0x5840b688388493 0x92410385488497) (w 0x271c23287ef0306 0x1d7c4fc882d07ae 0x1e64502824300a2 0x20e41df81af0c36)) (q (w 0x81e12584cb02c2 0x9260c483d70169 0x9244168a770931 0x23fc32289c70fde) (w 0xefc26580510f22 0x6bc30d8799140a 0x1f4c0b088390486 0x6be125820709ae)))) (q (q (q (w 0x2420cbc50b032d 0x17c52f810704ba 0x2f340e180348123 0xfac5f883ad00be) (w 0x1ad42a0801d07ca 0x281461184cb0f36 0x24408541c38f32 0x2454351870d0386)) (q (w 0x1b9c1f986dd0e56 0x1e6c35f86b50e12 0x4b43cc8a051846 0x70e4b484c08123) (w 0x81e5d883ad1455 0x28141df84cb0386 0x441c861b0f32 0x429f84b107ae))) (q (q (w 0xedc0a58c108387 0x7f403e8bb1100a 0x70c0b6414b82fa 0x5b20e1c0011072) (w 0x281402880a70122 0x20d43cc875f110a 0xefc47e882d1052 0x209c30d879111fe)) (q (w 0x38143704091835e 0x2440ec87d30d92 0x160c2bf8c0904ca 0x221459d84ff0f3e) (w 0x20cc1df88351052 0x1e6c35a86f90386 0x1e643af8791130e 0x2460d788270c36))))) (q (q (q (q (w 0x1c9c496864703b5 0x8ac32c40a79c0a 0x333425181150606 0x29c3e984f301da) (w 0x2e8401a89f9105a 0x20d441486110afe 0x1e6c3848619077e 0x1e643af8791130e)) (q (w 0x20ec3f788270c36 0xf8c2a584b509f2 0x281402881c31066 0x1e643af8091077e) (w 0xefc51081af0c36 0x28ac30d8799140a 0xefc30d8799140a 0x27a028c60d1676))) (q (q (w 0x209c319854f0646 0x1d8c2808c288123 0xa435a823f12c6 0x201c412833516ce) (w 0xe041c3833304b6 0x326c3e984d713ca 0x20a406b809101da 0x20b40b08827106a)) (q (w 0xe8441640a7806a 0x41e28832835f 0x3b244b988248387 0x58441388350a9e) (w 0x28f41068a4483b7 0x1c9c0ed84f108ca 0x331441a88290a02 0x6bc0e185050fde)))) (q (q (q (w 0xd441d8409014e 0x10c20e1c4ab105a 0x1c9c2ab8d17064e 0x331441a88290a02) (w 0x70c1768825035e 0x20ec2048161104e 0x6be255882d006a 0x6bc0e1c94d0dfd)) (q (w 0x441984ab105a 0xd20d7c83b0c2a 0x4fc0bc41db8d0e 0x103c053413f82f6) (w 0x135c30a813d0a96 0x1ae40b080d70122 0x1f4c35a87630d5a 0x41c30a803501da))) (q (q (w 0x24641d84ab01ae 0xd2053c5311c05 0x307c41940ed855e 0x4f63f785050002) (w 0x29dc2d889fd1049 0x7f60b08827107a 0x20c2238c990241 0x7c405b80bf00fa)) (q (w 0xe041c383330502 0x16c66187430e12 0x58441380011066 0x20cc1e28a3d0136) (w 0x291451e407d8002 0x20b40008833078a 0x5f403e41218956 0x380c60f85410242))))))))) (q (q (q (q (q (q (q (q (w 0x185401a81fd146a 0x4f40d780011066 0x1f4c04884ab105a 0x48203ec83b09ae) (w 0x307c5968541137e 0x7f41e0896304ae 0xc8c193831b006a 0x20cc41a882900fa)) (q (w 0x4f40b088270002 0x132c04884ab105a 0x135c3e984d3099a 0x396c419407d9076) (w 0x12ac416807d0002 0x24651b803480fb 0x4862ed8ac50bf5 0x1e6c3848d6f0709))) (q (q (w 0x235209ec7970f0e 0x6b401a41af81c6 0x7f61618034835b 0xd2106c2c70069) (w 0xb1401a423f91da 0x92617680348487 0xd2125c2c90069 0x3bc01a40e981d2)) (q (w 0x95e17a803481df 0xd20d9c1b30069 0xaac01a425b85d6 0x99615f803484bb) (w 0xd213bc2ad0069 0x6e401a41b5836a 0x6f60de80348373 0x6fa13dc2b905fd)))) (q (q (q (w 0x286401a41bf8572 0xaae52180348553 0x28fa156ca250069 0x277c01a42af8572) (w 0xafe5748034856f 0xd2161cad30069 0x2cdc01a42c59686 0xb265c48034858f)) (q (w 0xd2165cb990069 0x18401a42d5979a 0xbae5d7803480c3 0xd2176cc530069) (w 0x201c01a42f59862 0xbe6676803485ef 0xd217fcbb70069 0x274401a430d999e))) (q (q (w 0xd566a28034862b 0xd21b5cd350069 0x25a401a43719036 0x6660cc803486e7) (w 0xd21bacd8b0069 0x379c01a437d92e6 0xe865ac8034871b 0xd21d2cb2d0069)) (q (w 0x37f401a43a99b0a 0xf8e2758034875f 0xd21fece010069 0x2bdc01a4407999a) (w 0x1de15c8076881b 0xd2207ce5f0069 0x4ec01a441d8d26 0x10862dc80348277))))) (q (q (q (q (w 0xd2211cc3f0069 0x259c01a44258ad6 0x10f665b80348863 0xd203ac0750069) (w 0xb7401a41ab8356 0x110625e803485bb 0xd2078c2b901e1 0x34c01a44478b1a)) (q (w 0x11364cf803481a7 0xd223acaa50069 0xae4189447b9552 0xc4e26380348573) (w 0xd2241c5f70069 0x1ca401a41498292 0x121e25f8034890b 0xd2072c0e50069))) (q (q (w 0x58c01a448b8a72 0x80c3ca83ea806b 0x3e4079875282c7 0xfae0348cae8407) (w 0x127e27084f10025 0x296225dc06d0615 0xbec416837b163a 0x1bd43b580011142)) (q (w 0x29640e882d2897b 0x228417d882d06f6 0x17442c044bf8002 0x1dac44f881514aa) (w 0x22ac25f86f50c2e 0xdec52c81d101a2 0x445082fb105a 0x74416984bd0cea)))) (q (q (q (w 0xbec416837b14b2 0x3441d580011142 0x43c488a0897b 0xdec6ad82b8897f) (w 0x266a260c8a90cea 0x205a261c1d5050e 0xe044f585f31b6e 0x13d437f87570f02)) (q (w 0x174c2618d250a0e 0x3622261c465067e 0x9dc30544c78ba2 0x2a641d244dd8c5e) (w 0x25408b83f689c3 0x7c40bc81750f3a 0x5d61b68e3114d2 0x22d20f8c2770495))) (q (q (w 0xfde28285151ec2 0x3d720e3c31b038d 0x1ad4085805f1ce2 0xc6e4f587630e12) (w 0x2402275c0d91e3d 0x1de445b44f78a0a 0x14e603a83a68a6b 0x182039c07302a5)) (q (w 0x27c2798df10c02 0xc8428788a88a9f 0x305c2a3450f8646 0x69e02781a68a8f) (w 0x35222abc295160d 0x33ca2b0c6671666 0xa2419c456b8ba6 0x2a6a141c3810506)))))) (q (q (q (q (q (w 0x2de4453428984ee 0x15c61428e1a8673 0x21aa1e3c4cf078d 0x183446645818c1a) (w 0x237c3ed87fe8b07 0xc76142831c8b0b 0xb922c3c81516fd 0xb222c6c1ab05d2)) (q (w 0x17140924591898a 0x16663728ecc8b27 0x33bc1998d290849 0x1d7c18c85988b3b) (w 0x1ebc1c0823d050e 0x174c73a83450482 0x20a441a859d107a 0x58441380011066))) (q (q (w 0x90628280e31072 0x1fbc120819d1049 0x38c41c8161104e 0xf601e868e8483) (w 0x313a053c52b014d 0xb6c10544f189e2 0x199419982d1104a 0x1b9c20a85f30ba2)) (q (w 0x35c24983ad0b5a 0x1be450287871786 0x1e643cb84b5094e 0x5b402884f90f36) (w 0x189c59d84650c36 0x20bc23c8829106a 0x20ec279812d03ea 0x82e550882d0c1a)))) (q (q (q (w 0x1fbc02889a913c1 0x11e44148835032e 0x2a84416820b107a 0x14630d81f5105e) (w 0x183441d86190441 0xcc2028c37b00a2 0x1ee41da878f014e 0x271c65d84210fde)) (q (w 0x101c1d683930716 0x7d4417837108f6 0x209c550882d09e6 0x1e64502860d1076) (w 0x82c41e80510c36 0x16cc24940518c22 0x41c06b8bab014f 0x281455e806300be))) (q (q (w 0x132c26a84cf0d6a 0x5b459d879b0f32 0x11e441488350c36 0x1f4c3068aa1105a) (w 0x1460fa882f00a2 0x20e20cbc4651a49 0x20e20fac0510956 0x902105c051095e)) (q (w 0x1d8c41287091736 0x24bc26589eb0636 0x209c41488350cce 0x1f40fa882d02c2) (w 0x14441c820b105e 0x4119883282c3 0x14441c882d0443 0x20bc0fa8161107a))))) (q (q (q (q (w 0x88441e41618416 0x5843e984f31942 0x20b4028883900fa 0x1f6105882f03ea) (w 0x1f427c8c1f1e81 0x14441c80011066 0xaaa028c1f5105a 0x92415f82370372)) (q (w 0x58622d85f280fb 0x1e1c3c8891d0241 0x208441541218f2e 0x120407b84a683eb) (w 0x88606b824a8417 0x1f9a005c00b153d 0x90606f827901c6 0xd3c15fc98b11bd))) (q (q (w 0x9044848611124e 0x12bc1bd853f031a 0x346c2ac42db8952 0x100446f83330a46) (w 0x337c520431b927a 0x39142ac84571c86 0x232c1e2831b0ffe 0xfd445387e700ee)) (q (w 0x12a433b84e707fe 0xc6e30882db095e 0x115c7218cdf1d31 0x1f6c46587ff1e0e) (w 0x184445388df00ee 0xffc1fa831b194e 0x12bc254867709ce 0x184447288a68637)))) (q (q (q (w 0xccc16886f70e82 0x11242c78f49135e 0x15642b484f9089e 0x23ec017846d077a) (w 0x8d45ec85ff02a6 0x35c120834b1c6a 0x12a425782db0636 0x90633b84e707ea)) (q (w 0x255c3ff89271d81 0x229c46f81d30fb6 0x18fc2e2862b095e 0xdec29f8ac11316) (w 0x19dc27382a70c22 0x1f9c5ee88ca85b7 0x8d43088aa700ee 0x90416d80130c52))) (q (q (w 0x8d625484af0cee 0x171c0e9c1d30671 0x12bc25483e31582 0x90633b8235030e) (w 0x149400985c503a5 0xd4c1cd8f4904de 0xdc425484af0482 0x139c31f86291582)) (q (w 0x8d40c383e30cee 0x4141fb8948830f 0x74e07187ff19be 0xccc0e98bc3114d) (w 0x7f41cb80d7005a 0x255c0c784af07fa 0x180c4c583e304ae 0x8d4273863f0c56))))))) (q (q (q (q (q (q (w 0x2fea0e9c1870cee 0x1fdc0368235869e 0x9060c3898b1156 0x90407184af0b09) (w 0x61c4c581d300a2 0x174422a41878952 0x9062e2801283a7 0x2754562805f1e89)) (q (w 0x1ec4083810b0702 0x240c37c86b30dfe 0xb4419f8cd90dee 0x237c3f3833f04df) (w 0xdc407188d110fa 0x12bc0c3898b0672 0x153c13787e685b7 0x39bc3ff87c9030a))) (q (q (w 0x21f446f833f0fb6 0x19a419c80e311a2 0x9be0c382db0ce6 0x9be13786110ece) (w 0xb6e31e8b4f0c7d 0x224a18dc34f1211 0x2dc028807100de 0x52a198c2810522)) (q (w 0x1314407414b81d6 0x97415481dd035a 0xe2e1d480508697 0xfb41f2801b0079) (w 0x13e02786c0807b 0x40d586751d8d 0x22821cdc24904ba 0x227a08ec001023a)))) (q (q (q (w 0xf640e2424f849e 0x11ac33c43bd80da 0x6240bf87c10fee 0x13cc4928eb71156) (w 0x445084ed113a 0x1021ecc4bd0cea 0x2ac3258a230d3e 0x1a9c48e89b10dc2)) (q (w 0x1e1427e850709aa 0x24d4643878d0f02 0xa4c2358c7f0cf2 0x19e2020c5d300ce) (w 0x1f0455787f708ca 0x190c45585b50082 0x228444188a3124a 0x227425e86750002))) (q (q (w 0x1061ec87dd00a2 0x19e0c3808910b9 0x12ea055c4bf00a1 0x2274028839b04f2) (w 0x19c02084cb07b2 0x18942d180ab10ba 0x1060008675097a 0x3282055c24f00a1)) (q (w 0x11942e88c870996 0x21c402882910ac2 0xca055c0ab0082 0xa44232806d18b2) (w 0x228405588ab0ba6 0x10443880510002 0xa4423289328157 0x3afc358424f8ba6))))) (q (q (q (q (w 0x291c531810d0afa 0x146a1cdc29100da 0x328445540ab8156 0x1044388051023a) (w 0xf6627380ab10ba 0x1b4113800d1849 0x474455829108ca 0x14400088a103a2)) (q (w 0xf6444e80ab10ba 0x33ba006c04110e2 0x199c1998ebd0022 0x27ac28789e88083) (w 0x18fc25784cb113a 0x2ae02086670c4e 0x1042a9890910b9 0x2ac438800d0982))) (q (q (w 0x4462240ab8c66 0x199c31380010156 0x2ae2da8a2c8023 0x1542e884f9123e) (w 0x18fc247840e823b 0x89c1158e56844f 0x199c008802514ae 0x1d5a008c00d0c4e)) (q (w 0x12bc44e89eb183a 0x228400888ab0ba6 0x17ca113c4cb0002 0x192c3d68787130a) (w 0x12bc113889d08ca 0x228400888ab0ba6 0xf6619982278002 0x97416f82090551)))) (q (q (q (w 0x192a104c02516e2 0x18ac16d43e38f4e 0x21c41cb829d12ae 0x217452b8227067e) (w 0x4445583d90412 0x80a104c00d004a 0x21743fb81db0122 0x89e199833f068a)) (q (w 0x76c00a80f316b9 0x12dc4f542db85ee 0x10e40ec86c90dc2 0x1dcc0ac815b04c6) (w 0x10c35f87870ebe 0x19443d887ad0f5e 0x1fdc6898c850282 0x227c0d682db1c26))) (q (q (w 0xea4155809106d6 0x7e444188a310ba 0x89c00088a10ba6 0x26ec16840439156) (w 0x445085d30123 0x227402188ab044e 0x21c400680110ce6 0x3492021c2090cea)) (q (w 0x27aa0a0cd130666 0x1e1c3b185f3168e 0x56e23286b10d6a 0xa8c5578141072d) (w 0x56c08280690f82 0x343198e9b0572 0x10c00888ab0ba6 0x228425e867506f6)))))) (q (q (q (q (q (w 0x19c44e84650002 0x1f040ad83ea820b 0x1fdc75a8aaf0fba 0x34082885d015e) (w 0x228400888ab0ba6 0x12f433a80430002 0x312033c067113a 0x31dc2bc40c58b8e)) (q (w 0x41c1dd81b70d62 0x4162cf89e30406 0x1fdc6898345032d 0x13cc4de41419156) (w 0x41410180d704f2 0x130c42e846513c6 0x50402188a31106 0x22ac2e9806710e2))) (q (q (w 0x167c00880011142 0x375c0624011801a 0x167c00885c70362 0x146c021881d001a) (w 0x462348dc8801b 0x1642021c21f00a1 0x181c12140678356 0x4160da8050818b)) (q (w 0xb220a0ce190591 0x2b6c1cb415b8356 0x237a0dac35f046e 0xebc1c641d98c1a) (w 0x86c02842038ce2 0x14c42958d7e8437 0x89e0cb88de843f 0x98e12d825d03b9)))) (q (q (q (w 0x8b4041806500e5 0x1ce1e8801280cb 0xe82116c09f02a5 0x9e60288263098a) (w 0x2aea15cc4950a72 0x200c262823f0666 0x8fa131c34b04c6 0xe140ee8333098a)) (q (w 0x1ff413180510522 0x1e6c3c887090572 0x1ffa131c25d0c36 0x299a131c2630956) (w 0xa4430d879b0db2 0x41c0de82208573 0xae40e482e7098a 0x1c2435a83850666))) (q (q (w 0xa441d3861b0f36 0x96c12480510ffe 0x125425487f904c6 0x8cc3fc422184ba) (w 0x109425787fd1006 0x1fdc07187ff0002 0x252a110c8010442 0x38c42e42638c4e)) (q (w 0x14a429780128573 0xd2e58586408593 0x311210fc521043d 0x974226436b8002) (w 0xe86240897e871b 0x24a1d4c443087d 0x17744b840938b56 0x2d60be80b4875f))))) (q (q (q (q (w 0x31ca04ec09d0ef5 0x109443743d98002 0xfe130803e87d7 0x13821f6c17d0915) (w 0xa7402843f782fa 0xa7e14f8050853b 0x1420d6c1ad00a1 0xa8c0284297852e)) (q (w 0xff62cf80508547 0x1421ffc59b00a1 0xbec02842f385e6 0xbbe177805085f7) (w 0x14212bc25700a1 0x83c02842998532 0x1c60388050841f 0x142037c06f00a1))) (q (q (w 0x96c02841b38366 0x846108805084b7 0x1420efc1df00a1 0x78c02841e183c2) (w 0x7a60f4805083c7 0x1420f3c1e700a1 0x6dc02841b18362 0x7960f28050836f)) (q (w 0x142012c02500a1 0x8540284217842e 0x87610e8050842b 0x7ca028c21900a1) (w 0x7e40df41f383f2 0x8660fc8302837f 0x1692181c1f90b4d 0x7e42d1440183f2)))) (q (q (q (w 0x103e2668b2a83f3 0x15d2210c53317bd 0x7dc0284439820a 0x1fec02487c4887f) (w 0x35d41e540498fc2 0xa7c03880c08797 0x17941ec444380fe 0x4463444986de)) (q (w 0x138c0dd444d91a2 0x18ec09241bb87ea 0x19dc092444f8bfe 0x1f2466f8a8888d7) (w 0x49c235844e8903 0x109c27283f907ea 0x1394227448b895e 0x28f2227c4af084e))) (q (q (w 0x12f63e48cdf08d2 0x15641ce835f0a79 0x6c458084bd031e 0x113c2bb8211041e) (w 0x232c1e283f907ea 0x13941da84a9114e 0x122c25784270836 0x10a2107c4af08d6)) (q (w 0x13941da846f0b26 0x25344654211895e 0x232c1e284810e36 0x95c1618576873b) (w 0x1394214820f020a 0x390c1ce420f876a 0x12a445383f9041e 0x3a4249420f895e)))))))) (q (q (q (q (q (q (w 0x1c4037801508fa 0x63c15182110182 0x10642e28005073a 0xed425488a7041e) (w 0x7ca107c4af09ca 0x2bcc0bc858d012a 0x20dc28a87ff1c62 0x80c223854d11be)) (q (w 0x21a412e82e90732 0x63c25788cb1b82 0x22446e861503e7 0x232c6e088691c32) (w 0x80e25784a9114e 0x299c0e485930719 0x120414987250db2 0xf142e482030f92))) (q (q (w 0x232c1078dc110d2 0x80e25784a9114e 0x15e436c819b0d99 0x1f2424084010e4a) (w 0x232c10783c50423 0x12bc1da84a9114e 0x10042bc438d8406 0x7ca20dc4af073b)) (q (w 0x21c70c841b037e 0xe3423780810852 0x83c6e088690406 0x13941da84a9114e) (w 0x2f12040c4af1196 0x1004148812702ae 0x1b41da83f907ea 0x1394040887d0336)))) (q (q (q (w 0x12bc1da839d095e 0x5d407587d0810f 0x174446f8527143a 0x62c46585f515da) (w 0xc9c28986e282af 0x1ffc1098bb911ee 0x1e142fa81570bae 0xc3c3f385890e06)) (q (w 0x16d42e288dd0522 0x22444688409010e 0x1b4040887d078a 0x229c4658dc110d2) (w 0x12bc27283b50952 0x8442da8010810f 0x21f445388cb078a 0x21c2c487850f92))) (q (q (w 0xed425488a71196 0xaf2043c4af0102 0x347c53741579eb2 0x1f9c04287c90902) (w 0x414191815701be 0x2ea20abc3c50336 0x15dc6b9817581ae 0x21f445388cb02ae)) (q (w 0x13941da84a9010e 0x55e25788dd0102 0x115c7218cdf1479 0x1bfc195838a837f) (w 0x143443487270e76 0x237c50f88370a22 0x102421481571a62 0x6fc043889111a2))))) (q (q (q (q (w 0x232c1e2808110fa 0x13941da84a9114e 0x1e820abc3f9095e 0xe2c43441bf929a) (w 0x21f419a861503e7 0x1c7c00e420391ba 0x36fc22d87110be6 0xa1c10189630dc6)) (q (w 0x157c5418381051a 0x1f9c194889111a2 0x582101c8dd10fa 0x70c10141618baa) (w 0x6fc31b84d1078a 0x237443e87e70652 0x62c30a822c837f 0x1e020c5c0110f92))) (q (q (w 0x229c0df818b129a 0x12bc46e887d0952 0x55c2da85c5000a 0x12bc04388cb0812) (w 0x10e2040c08109ca 0x21e1ff81270b26 0x2041fc855b07ea 0x492093c3b5095e)) (q (w 0xc143f3415780ee 0xf9c46e809f0317 0x864102819b1ea6 0x1b4148815700ea) (w 0x12a4453837b024e 0x49e25780810ab6 0x9dc1688b171631 0x70e47787fe837f)))) (q (q (q (w 0xe54338835311be 0x66c1028281073e 0x247448181bf03fa 0x6fe0c7810b0d56) (w 0x80e46f8c7d1ad9 0x21f42ad8441037d 0x1e1c35d87c9024e 0x42c35887210daa)) (q (w 0x229c040807510d2 0x12bc03683b50952 0x237c04c81c2837f 0x8c414d8a9b017a) (w 0x30402280bc8387 0xe4457f8558808b 0x92c0778015008a 0x1aac47f823704ee))) (q (q (w 0x83e0a4818f0216 0x11452e82750385 0x14107829b017a 0x156c22083f50aee) (w 0x63c355891d030e 0x1f24237812710fa 0x1c8436a87870d76 0x1d4434810b0d62)) (q (w 0xed425488a70102 0x6fc257806d09ca 0x17443388202817b 0xefc27c85970ab2) (w 0xa140e4849b0932 0x66c10282010516 0x1f240c7846f017a 0x224446884090d76)))))) (q (q (q (w 0x23fc093887d0ab6 0x1c8436a86ab123a 0x21a408586b10f0e 0x12a4453808100ea) (w 0x2f6257806d09ca 0x2042548157114d 0xfd404380bd095e 0x156c1fc84af076a)) (q (w 0x27c1f340818102 0x79407f82e4810f 0x49e18f837e817b 0x265a0abc2810429) (w 0x6fe1ff855b036e 0x2420e1c35b0b21 0x11843b84091869e 0x80e2e98aed0bf6))) (q (q (w 0x174c4c388d71575 0x8460828314841f 0x6b47128e13047d 0x3a400a42138366) (w 0x1fe410982aa845b 0x109445c88370a2a 0x1f7a109c001115e 0x22bc075823197ba)) (w 0x35ca11fc2130002 0xeec31285790c72 0x22b40db83fd132e 0x8fe109823f0c2e))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2040039),(1,2576128490155799620174094440783916),(2,16913375373),(3,19949194611137382822494212),(5,100066162565253),(6,139104932773974),(8,202317387800593),(9,14631420108),(10,9798992004),(12,1950091625946628101),(14,12102523333613684621382),(15,1333091880732368901),(16,436875554885640197),(18,136901613223976),(20,53332421566493),(22,17047003262),(25,495449289687285801),(26,1031425481684394036),(27,21104030004188964360348868416266231852),(28,3468280650071824998407),(29,1855534178129920029),(30,123624766480033544593907730),(31,53330676408359),(32,140204713123903),(33,8560118009300698333224),(34,7674638256168252833927),(36,8412377381734373883920),(39,10810269444492654731308),(40,8560081975006121230376),(42,16980353230),(43,126457663250599),(46,139104932306996),(48,8412706204989036666932),(50,52291945368091361784529041),(51,8449577165794013380660),(55,79723788034088),(56,79723788017704),(57,1040451375120089287),(58,127008962437172),(59,139103723774005),(60,15034097808),(61,1657393387718156329),(62,9187509975288888082484),(64,125909182554232),(67,101166076895284),(68,139103321989303),(69,140204712771777),(71,515044717463179285298995593348),(72,69826370789407),(73,38085258954455229361668140),(78,557135586046667267725002342535),(79,10537312308),(80,69827109068855),(82,9408965508355027689662),(83,12102055019730141175887),(84,4685909895568496771103),(85,1067413591336665168),(86,572010484359159839),(87,572017632325591071),(88,563003284097843229),(89,62870636581019528467644549),(90,990879339733196934),(92,292764215100563464),(94,7932955736791659372584),(98,124806918996020),(99,552187755304267865441906606220),(101,571992890025435144),(102,13577366648683569356841),(103,131406673617037),(104,136902151184436),(105,9335083949869669654580),(106,968376734893375635),(113,16979533911),(114,631416521322206814367086944308),(116,10000425012),(118,12013690932),(119,10000310324),(120,85771907293237),(129,6490685541978626338274668043575349),(130,125905154768936),(132,18790645767),(136,188025011920983),(137,218271849136146),(138,8117351106189076889745),(142,631425893781189597121523490896),(143,262473514794756239832709087236),(144,207266465316911),(146,138555109081141),(147,1441187619047645229),(149,123709756571796),(151,980554901272097694701622673437),(153,8523251546600273862791),(156,56631359103017),(157,9408979013652660330548),(158,13909417040961849532464),(159,67102393467518591308046478),(160,869295344940400692),(161,9408956492909435781240),(162,986376289995956372),(163,9445881510652964102334),(164,11007057972),(165,7933027780640057204869),(171,6789149506832339181608),(173,1031430429822074932),(176,202317388111951),(177,6653363282440614524867427883622408),(178,62870636590030026458628232),(180,125359358976096),(181,563006584780415005),(182,8120967260),(184,138001058529332),(185,4685936918815528378399),(186,10000064599),(195,139103321989175),(197,9150287690829337731113),(200,53332622835753),(203,572017632325910590),(204,1148554809747972148),(206,436896996973273119),(207,10920927390935567114248),(210,10773132750418941878276),(211,2150183025642303247206571399487492),(212,10773348927599102173188),(213,1031430430359216180),(214,95118829191208),(215,68177841971287),(216,125905692565544),(217,90718635196456),(218,77380661420819881250980012),(219,125905155432488),(220,125905692565556),(221,76473708644072485601452152),(222,125905155432500),(223,127008962027560),(224,56631359103007),(225,9408807857626910064692),(226,1333122118241820708),(227,15089999660526313381934),(233,8191291231262276173935),(236,139654620758141),(237,1121500773102043188),(238,101167016222772),(239,100617059360808),(240,96218475716648),(241,127005338427432),(242,100616522227752),(243,127005875298344),(244,127004801294376),(245,136904499503200),(246,77380661294731186580938902),(248,102815344263220),(249,9150616450848927416360),(250,1441218405574623277),(252,128108541542441),(253,9150553421901131186296),(254,101167016476724),(255,6004316229888901275515296751599620),(257,61147063979166057188102532543797395500),(258,26391030824968),(259,12102055022478920261702),(260,9445872513348574822452),(261,999917328065290387),(262,828760198978109492),(263,124828380101270791107960902),(264,8449437548705657290792),(265,5132066191570071861085427443597352),(266,6789194543930004275240),(267,8560118009300832780328),(268,1116998273120780329),(269,8560118003803140194344),(270,8560118009300832550952),(271,1004420928095117408),(272,6752219967892903854110),(273,69520577224711166858862737),(274,1585335794821365789),(275,76775939671081947465760830),(276,307041168527758110209454997532),(278,81922609938484),(279,28790497372),(280,8264843963195040915509),(281,69825901371479),(282,69822679605256),(283,12483674284),(285,11807303351597028188180),(287,5132066191570071861105769012977704),(288,1139541013222342862),(289,101167016345652),(291,126034501461787381667758092),(292,136901614297140),(293,97867541938228),(295,4685936918816467984425),(299,106115287646248),(301,101717106917416),(302,12282388532),(303,130302598029444),(305,140754603188429),(306,101716839407668),(307,8265132206217455468608),(309,1153061707776221399),(310,10537312390),(311,1139536065151549495),(313,69825498374175),(315,12550823988),(316,1040449723703918632),(317,1116998273120780341),(318,70126146921143557438939268),(321,435582533303392589543607963695422059651101),(324,631419243840446817494164095028),(327,35738288988177),(331,106114751782952),(332,97318524297256),(334,106114751766568),(335,97318390079528),(336,77077507502618896007282860),(337,106114751537192),(338,8523364151436311257238),(339,1153060607593390253),(340,101167352021044),(341,136901479923764),(342,1121496923536261172),(343,100067571884085),(346,136904230830166),(347,1153058409375260724),(348,1139528365683712054),(349,27717525559),(351,1139547060267106424),(352,24696938593),(353,124806919127092),(354,74961333785319406343454750),(355,968361341596360756),(356,140202699579596),(357,106115154214964),(362,990910128676118580),(363,1711436584051908637),(364,138555175993397),(365,75263528333258758328188980),(366,8560320698770512724020),(372,106115288719412),(373,9445872497402301284404),(374,101167016419380),(375,106115288719400),(377,136901614297128),(378,81922609283100),(379,1121500773101920308),(380,1121502422033924148),(381,136902151184424),(382,68723839295543),(383,887310291594952756),(384,1035927981531652233),(385,136355080077353),(386,68723839148061),(388,1396149423549374502),(389,53332488126472),(390,8117513249519557460020),(392,15436669079),(393,9298122889581065871412),(397,69822679605268),(398,122105418765569890686672925),(405,14906410433264178700341),(406,567044850418962585529831628948),(407,12102523333613012975620),(408,5030433766649328198130347639578673),(412,136354744418390),(417,20605184100368234123130393486849908742),(419,77378373754333815620649135),(421,9335115476717939490980),(425,106115691282591),(426,1121496923536334900),(431,140200686117036),(434,140200551833772),(436,16644751457),(437,9445881521099935301838),(440,140754468184116),(441,109411407282228),(442,990907379896852532),(443,1585336894333091871),(444,103372566488501108851007558),(446,101167351889972),(449,35738289143828),(452,136354743689336),(453,125906362728488),(461,463924092295520276),(464,8486502191234995904659),(465,5172628533689108663350128387793016),(466,9408623198495705374772),(467,1026874047126208553),(468,9445881510651890360486),(469,138552827101237),(471,69825901027375),(472,69825498636329),(473,1459221259950268420),(476,1153061707440677054),(478,463901000940683284),(480,6510272591),(483,2150175606465101724096830399414301),(485,58488182004999253497139698105057427460),(486,56630687752199),(487,99143944944950097314693188),(492,77077802691066369758724286),(493,126457663250566),(494,9408884439714182652111),(496,193520556818511),(497,572017633063993406),(499,101166076821556),(501,631425893781144560574555177012),(502,631416521285304317371212767284),(505,15053020595190753755202),(507,631415917375805841116434145332),(509,32946955232168386186657838),(510,136904835899432),(511,128108608659496),(512,136355080093737),(513,3448873),(514,1477237308465479748),(515,139100570230836),(517,8449613206687204286623),(518,9335097462319832473652),(519,1585335794821455903),(521,1657385141381210181),(523,35737819144212),(526,51512270585850958307763855103338405940),(528,1148536115768320150),(529,1062975421308510260),(530,1148557009911996468),(534,90712930852872),(535,202316515500080),(536,12349235252),(537,14352044306644888551455),(539,228705666981956),(540,8560320698773867495464),(542,9408979012556504358964),(543,4706088535477877643378293350645800),(545,7674624745369370665000),(547,1031425481684066356),(548,77077544405123038908375199),(550,8053940326),(559,5369282577),(570,828762947891413044),(571,1823994134915096582),(573,1139528916379344948),(575,1139531116677685405),(576,1477317026884026438),(577,1044961019980709940),(578,1134989028707237940),(579,77078356079860737182433332),(587,1121502421094473780),(591,14832746653),(594,55531847295017),(604,68725986533384),(605,53332488298516),(609,314468810313172542133776080949),(610,118209782145156),(611,9408965499556786962543),(621,76473118411324070645317837),(622,1148542163887808564),(629,51682885214227),(632,923325895078477969),(634,27716468791),(635,463924093771890719),(651,144295676237479092629783422816950273032236),(652,105785658223679725256687646),(653,136903559741526),(654,106115154288692),(666,138546787385430),(667,15436669071),(673,876630),(674,463924094242054224),(675,551315923019910383822771350907974771392556),(680,67102393593621030745907342),(681,1148557007093506231),(683,495449289687285777),(686,15436906723),(693,13577375652033124114473),(696,1657381293090267177),(704,138550679904310),(705,138553901129830),(707,1148557008570138817),(708,28253675607),(709,9445602261634255151261),(726,180326282944580),(727,35738154598417),(729,180333128179791),(736,4685909895568496910398),(737,7464233776522707238867563194990636),(741,77076954032733892203765910),(742,15975173130948530479112),(743,138554371571884),(752,13503584176538181550126),(757,131407076245678),(759,9445881522747994726607),(760,2891817),(790,77077101530108795473338518),(792,8449347462419258081413),(806,69825297104951),(812,67102135271649454511538321),(814,557073),(822,1139537163924217958),(828,572013784035098655),(834,15348168486624667484189),(836,9335097462319832473764),(837,1139533865389334624),(838,1823994134176776196),(840,8560329705974398378119),(842,56630687875110),(843,35738154827784),(844,176478864670768),(846,4612122911576070422557),(852,138555109965944),(855,3449113),(857,3514649),(858,3547417),(859,193520556802065),(861,111233277801860082050605073),(862,9335169523762027266240),(863,3547423),(865,2150183025642303197664776273780740),(867,3350821),(869,3252519),(873,7121298997546828570673),(874,3481897),(876,3547433),(879,1783483730447679532),(881,1819512527466643500),(882,1842030525603495980),(883,307041169708493860410606764060),(884,3579082729298288107551),(885,270245117116448776),(886,1139536064412590180),(887,3547445),(888,279253416688295974),(889,1441221704109490231),(892,3547447),(893,4058770141605404352553),(900,3547457),(903,3252549),(904,3318085),(905,77077323035185856701276317),(906,3252551),(907,3318087),(911,3023177),(912,3481929),(913,4058747620308732420134),(915,14942340130748496445506),(917,14610298737421724516418),(918,6491138680621609851474539748638749),(919,3006815),(920,3318109),(921,3318111),(924,235311394046032),(925,27716673606),(927,53332153065480),(930,9372080964727183515735),(932,7600977380114030616710),(933,123323420671528301392224322),(935,6912663559),(938,193522435891277),(940,15301812311),(943,3514721),(944,138552894521440),(946,3416421),(955,138553900974133),(963,3481969),(967,887296548303675526),(969,66524816048176),(974,1117012568181407864),(975,170428664832031),(977,3416445),(978,56630687809591),(987,202317522280496),(1002,1153061707239350462),(1005,69824827285535),(1014,4563542024),(1026,1031445275376517253),(1028,77078245408419438575182007),(1030,463924093771915295),(1031,9408668240540568223894),(1033,1148557009173881015),(1036,53332488536072),(1045,66524816064572),(1051,69825901346903),(1057,436896997979791391),(1058,1657393389127606289),(1063,136901412257846),(1064,67102725648525156399825031),(1075,20805312567),(1085,100615985537171),(1090,193520556695583),(1093,16913301625),(1094,1020094631340636116135104978950),(1097,1116972980930379896),(1101,8486367034860347514944),(1119,1585447395251560456),(1129,8120680503),(1137,1441187618913443871),(1139,626473226892776309469433274421),(1144,23689936951),(1145,139654687866966),(1147,51682885550088),(1148,60480052191270),(1151,3383639),(1153,3383607),(1155,18858098743),(1156,4161200148),(1160,210015244574782),(1161,7637744768020833730696),(1162,53171655395067583412431608611286155295),(1164,140754603188381),(1165,1153061709319864540),(1166,3383679),(1168,292764215570325512),(1169,1157562001754161216),(1170,140204712886465),(1171,9150310206077084893214),(1172,1157565308677881920),(1173,1157562001888608320),(1174,2555846082063747991168796903096350),(1175,140754603188444),(1176,53332622516241),(1178,572013784035213392),(1180,1157494381789249600),(1181,24092926039),(1183,9408668240540568117398),(1186,2892097),(1187,62870046294216368882516103),(1191,1720444882952658999),(1192,4685968442362645954608),(1193,35738154885151),(1194,292768064330924070),(1196,111234163051921926785728560),(1197,53332488618004),(1198,126451018555440),(1199,140754468831411),(1201,262470492037476332793191841836),(1205,1261128856037261320),(1206,855785096552300691),(1207,1153060607593160878),(1210,180325276221481),(1211,105015844151461),(1216,1148557009912398008),(1219,3383655),(1220,9335052421375286984858),(1221,17114833121),(1222,572013781887467568),(1223,27716730967),(1224,23690199127),(1228,27716411430),(1230,2293801),(1233,125356540403766),(1237,69824827367455),(1240,3449161),(1241,436900846270709768),(1242,8681133780854952417782217212092445),(1248,3691298836),(1249,9298203974172413624516),(1257,3023129),(1258,1441221704109449264),(1261,572010484359217183),(1264,8191322758108935544991),(1266,2629652),(1268,194068164886588),(1269,23623114844),(1271,35738154827817),(1273,67707446749699107198189704),(1275,864796144030818462),(1279,1139528366354800704),(1281,1787965337157812228),(1282,3514697),(1284,136353803968598),(1285,180876911181872),(1286,136354542321750),(1287,1220729),(1288,77077212197062438848536726),(1294,9408965508355497320607),(1295,572013783363887159),(1297,180326417088553),(1299,436899746759081992),(1301,180326417088580),(1302,495455339148984400),(1303,486442092244631600),(1304,9482747975546707083364),(1305,130868618288730361684992008),(1306,140202430685341),(1309,990879889623326867),(1310,5369282568),(1312,43985162895368),(1315,53331011903508),(1316,436899746758688776),(1318,463918595073040425),(1319,35738289045524),(1321,1396151622304055327),(1329,26391030841364),(1331,162730942472230),(1333,18790916101),(1336,138555176222816),(1338,572010483352567839),(1340,137454121574547),(1341,202317522141229),(1344,1661854653530554376),(1346,35738154827796),(1350,66526963794000),(1351,210015244574814),(1352,59378191638545),(1356,8117346603139205333137),(1357,77077544414117043620905126),(1358,9150553435095270719608),(1366,69824827482160),(1374,3088392),(1379,66497340320449363042345108),(1380,1044962122310688903),(1381,180326417072136),(1382,8560320698771720708229),(1386,180333128056873),(1387,968382234062151812),(1391,1824111785142362133),(1395,1148557008570015937),(1397,2293765),(1399,111230584370045441329168464),(1400,828762948696850495),(1401,67102172214685994126139542),(1402,1585336894332993567),(1411,495449289687285808),(1412,67103315912816914783772817),(1417,1010196854899879905402200621122),(1419,106115355779217),(1421,77078356174452266839236649),(1425,139104060407987),(1426,1950110319858933786),(1427,4685909879623765975069),(1432,175926223011881),(1434,8523220018653901873302),(1437,8120967262),(1439,7464194160325460987491691713216556),(1440,7932969247590541836447),(1442,1585336894333083677),(1445,968375087236694163),(1449,9445881522749135503480),(1450,1585447395251576900),(1453,6912925704),(1456,991273),(1457,139653278580857),(1458,125356540370998),(1461,725166955476254736),(1465,9150589481488032718968),(1466,53198639737299335484866695),(1468,125358687854678),(1469,554658800159247563837660037256),(1470,125354929758238),(1475,14906410433264178700348),(1479,118205620953129),(1485,9445881522747390484639),(1488,1612482187558133839),(1489,18790817812),(1490,3514388),(1491,15906668685),(1492,6912925716),(1493,20605184100368234123130393486312914948),(1494,140754468700339),(1496,120960709066900),(1498,1441221708136063035),(1500,1441220604597854239),(1501,18790817799),(1503,120960708026389),(1505,991252),(1506,216195324518236168),(1508,6510133289),(1511,138551350992960),(1513,6510313513),(1515,9445602261634725052591),(1517,1950128466028929083),(1518,56630687735837),(1519,122060220711062),(1520,122060220317767),(1522,1589891629169811464),(1523,8117535719684710203400),(1524,1657385142253649997),(1525,23624130657),(1526,5369266184),(1527,8781690634858913194150),(1531,1139547059999326328),(1534,1117012568180719693),(1535,138555109081189),(1540,2293767),(1545,170432825663543),(1547,122408425186410819356295234),(1548,119688342092277903713206338),(1549,238048428613670),(1551,56631359160407),(1552,26391030841352),(1553,180326148710470),(1554,53332622835720),(1555,123159329734855),(1557,193522435891229),(1558,999917328870326343),(1559,436900846270316552),(1562,21542453303),(1563,138551350829120),(1571,9445881522747927675086),(1572,136902083264576),(1578,125358687887446),(1579,130307430326404),(1581,8120967255),(1586,1396172513696210991),(1589,122106193731505510781788213),(1594,515044718053547161499015979150),(1597,111229698818230316463652944),(1598,1720444884026351671),(1600,24025817167),(1603,495449291499372592),(1604,194071185162320),(1605,1139548160047939757),(1616,140204713124060),(1619,140204712665245),(1620,202322018680940),(1626,77380661294714143680905388),(1632,572017632728301606),(1634,68725987041367),(1635,196819964190807),(1636,1126026915805282482),(1637,8117454689530262225029),(1640,1148557008368713906),(1641,139654620758117),(1643,227053513662495),(1644,67),(1647,136349106503689),(1650,139105000063133),(1651,8121016407),(1652,9445881522747860566175),(1655,1148557009912316094),(1656,35738289143863),(1658,170432825581599),(1660,130307430326444),(1661,1441187618577842207),(1662,3468280650071825096723),(1663,8523395679382683246727),(1666,2293777),(1667,1914090322020401200),(1668,8191322758109539254407),(1669,193528878342224),(1672,8302025731200729170068),(1673,1144031963700273247),(1678,202317522018321),(1680,207264854622246),(1684,1441187619047645213),(1694,9408965504507206557855),(1701,125359358943328),(1702,4697784337),(1704,16040902799),(1707,136354744500320),(1708,138553498476640),(1712,1148557009912447198),(1715,7464233776522707283905759834374210),(1720,8523620439),(1722,193520556818509),(1723,252559716987521837668862312452),(1735,1657368647431487533),(1739,10920927384338698674184),(1740,137454121533589),(1741,1071984270166999175),(1742,8191322758105713942663),(1744,37782953658532082238308398),(1747,3800466176181140889641),(1748,140204713123997),(1750,1062977070778040357),(1751,633901773084911502994940526737),(1753,9408979025201826889756),(1755,15089914069593136472110),(1757,20771337592410081520240230993746149422),(1758,162730942472228),(1759,33551491928950896100589612),(1760,56630687752233),(1763,869283249305419806),(1765,140200551743647),(1766,202317320691753),(1768,7121271975400583823510),(1770,59847953106111429574983815),(1772,14610298723676822274079),(1775,9445881521098123124919),(1777,11806335077677747380245),(1785,23624147041),(1794,193520556679197),(1795,14905446628856040955950),(1798,53199193144132843315757192),(1801,105015642783903),(1804,106115691372716),(1807,11438305440069153259526),(1810,8264965591174996852832),(1812,14905446628856040898589),(1814,125908712800453),(1816,9150409306713055330424),(1820,235304012013662),(1825,9150598490336890331256),(1826,9150598493085333971064),(1827,69824827482120),(1829,7121298997547969519761),(1832,77380550483645308269215760),(1835,1148557009912365228),(1837,56631359144023),(1842,196819494035503),(1844,24763727889),(1845,9408965514402811355295),(1846,122113314269300151913152556),(1847,4362584081),(1848,175926222970927),(1849,1148555357825917087),(1853,9408956494009484279928),(1856,196821105041495),(1857,631424986385772032009985843350),(1858,15034138745),(1865,20805115959),(1866,9297983259302731743356),(1868,56630687957000),(1871,175926223028241),(1875,175926223011885),(1883,9445872497404247736480),(1886,1153061709319626942),(1894,123323420585954960468361245),(1895,1076487318427615404),(1896,6510313492),(1900,8560329707621518287023),(1901,9371990951566763212966),(1906,14906410421716555063325),(1908,6490633543660572011995914073202717),(1910,122113314174702019078897693),(1912,53332622516244),(1915,77078356052819889910890526),(1916,58492522448082075042694697135748079645),(1917,14906410421716555120693),(1920,436896997979709460),(1921,35738154770452),(1923,5192910944804508034723052925460600),(1926,21542395911),(1928,1842030526073356337),(1932,140754468757724),(1934,136354743648309),(1942,16644833367),(1948,53332622835732),(1949,16643792983),(1954,262463238002875734110222065670),(1955,140754468700379),(1956,77380587498735597859897489),(1958,990879889489010821),(1960,512564606734553706001419346056),(1961,1139536614974398628),(1966,6491064351629503831386682147708934)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2743080 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13cc0be8af30229 0x1e0468e87c30462 0x14543fc8e25041e 0xf142e9883709f2) (w 0x22bc5ee8db2841f 0x2dd213ac2130002 0xa7c041829b80de 0x21ec32c8015061f)) (q (w 0x1f0c118831582fa 0x35c3fc8d4d1c4a 0x20dc10784f90a2a 0x84c11f82751172) (w 0xbcc00088af078a 0x84e1ed8bde841f 0x246a118c04b00a1 0x161c02a85290482))) (q (q (w 0x17bc045423f95ce 0x23346e0886a8117 0x51c1dc80128483 0x20c14f8254828f) (w 0x94402142758362 0x1b0c6944251849a 0x6b4154431f8476 0xd6e3468efa8647)) (q (w 0x96c0f280ff08e9 0xc8e12d832286ff 0x14cc1b680fd03d9 0xe3678883f283db) (w 0x8f46c74391922a 0x87408285a0847b 0x10d42bf421d842a 0x17cc53d841512c6)))) (q (q (q (w 0xcd419d86650ba2 0x12d427c8cd90666 0x172c3168012873b 0x21404b8012873f) (w 0x3482022c045017e 0xe9204bc3c903ae 0x5fc1ca829d052e 0x18d459f41d786c2)) (q (w 0x8521d2c4cd09a6 0x372c167829f0392 0x171c13a42cf8666 0x203c0ee84c484eb) (w 0xed612e825b0646 0x2b9c13582630025 0xa8c72542638cd6 0x75e12b81d68773))) (q (q (w 0x11c20abc1c902ad 0x30448982550832 0x95614f80c18106 0x37521f9c5e51b35) (w 0xf5c0f4806f01f6 0x1424269838c87eb 0x2a343c98337096a 0x1066232882b1676)) (q (w 0x10ec2f0872f0a31 0x26414c827e8837 0x78e2f281e306de 0x16d42e384c70be5) (w 0x36fc2e1436f8c4e 0x7240328a9a884f 0x182413b82d3094e 0xfb2032c1550c0e))))) (q (q (q (q (w 0x7fa08dc52d0236 0x7c1348261019a 0x41c19386c7038e 0xa441c287930e96) (w 0x1e6c36c86b50e12 0x1e5c3c387990ebe 0x372c3f9401f8c36 0x3ec68440cd86ca)) (q (w 0x13cc23c80b503ff 0x2eac2e88be884c3 0x18cc19981070cca 0x9a627c84b50c4e) (w 0xb74028805317bd 0x15bc06183bf0aca 0x1c6118cf90ad2 0x35c6f18bab1762))) (q (q (w 0x174433289f7020e 0xa0435e85b50be6 0x1fcc4428269070a 0x189c3198cd90c32) (w 0x12d426584950a86 0x28143cd86b50e12 0x1e5c3c387990ebe 0x2af4031805f00b6)) (q (w 0x216430d8b3b09f2 0x24b21f6c85f08ca 0x17442f984151902 0x12d42328cd90853) (w 0x3346458b648883 0xfb40aa84410cca 0x132c27c89870f0e 0x5b459d87910f2e)))) (q (q (q (w 0x217c2a188630c36 0x184431384950c8a 0x308c2be8308819b 0x17cc77c86e70452) (w 0xa1c35e85b502c2 0xe7441581f5070a 0x2cec54684cb096a 0x1c2431386330c32)) (q (w 0x1e444c3879b0df2 0x1e1c3cc875f140a 0x586232861b0f2e 0x29ec36f86cb1c3d) (w 0xcd419d86650ba2 0x2af402f82d10666 0x1be4313846502c2 0x186c3cb87870f36))) (q (q (w 0x107c2f4801282c3 0x27c1fb8a3519ca 0x7d6279862708f6 0x3343088cd902c1) (w 0x1e1c16086190d06 0x1d7c6f9861b0f2e 0x1f7a114c61b0f32 0xcec33281f51eba)) (q (w 0x14cc45886270666 0x1a402f87c305a2 0x1ad437c8709157a 0x1be43cf87f90f36) (w 0x8a40fac61b0f36 0x1a0c066861119b2 0x9a416842298c32 0x9a64f58465110a)))))) (q (q (q (q (q (w 0x9a422088670cc9 0x13e455e805f00c6 0x12543228b3b13d6 0x1a0c066862719b2) (w 0x21cc43b88790c32 0x261c3cd86b50df2 0x1e1c3cc875f0f22 0x8a6114861b0f2e)) (q (w 0xc265aa83ad05a9 0xe7603780710029 0x10645dc823d0749 0xb541d68b55125a) (w 0x1d5426b87d70c22 0x191443180cd10d6 0x1e6c3848cd9092a 0xb043cc875f140a))) (q (q (w 0x12d426587970f0e 0x186c2328b3b02da 0x24b418487ce819b 0x1254400875509ae) (w 0x12d4265875f140a 0xccc2148662847b 0x160c27c84b50c8a 0x1e7c308816111a6)) (q (w 0x119459d84f9019a 0x8a466c849502da 0x1e444c3879b0df2 0x186c3cb87870582) (w 0x18440fa8d58819b 0x336066885f19b2 0x7d66e581ad04a9 0x27ac265892f179d)))) (q (q (q (w 0x1e643af88730452 0x308a066c0cd0c36 0x3ac37384c5185a 0x12542a18479025a) (w 0x95630883b48453 0x13142da8ca90165 0x82c2538ce5073a 0x174431384790896)) (q (w 0x21413880ba8167 0xe8400985eb073a 0x332059cd510166 0x2ee41c840cd84aa) (w 0x54042829a8417 0x129a12ac14b0026 0x952184c05700a6 0x12a4066439182fa))) (q (q (w 0x10663358c46819b 0xa7414b835f0541 0x15c025821c8543 0x11c10e405787b6) (w 0x10a602b84a70612 0xa8c3db807903a5 0x134023821d0502 0x18641e984a700a6)) (q (w 0x70a026c25708f2 0xf6a029c25d03ba 0x18c20e1c53710a2 0x38145d541d3836e) (w 0x142400d80070ebe 0x1e6455e8097096a 0x2cec5468bc30186 0x235425381010c36))))) (q (q (q (q (w 0x15c214886b119a 0x11e430c84190542 0x3364066861104ae 0x123c243401b88ca) (w 0x2ec402682fe812f 0x1e5c26580d70f0e 0x6c30d8a8d1786 0x33430882570952)) (q (w 0x25c497401b88ca 0x2002026c2630cd6 0x13425488b70036 0x6e066861104ae) (w 0x6a04bc35f0cc9 0x2640fb401b8c1a 0x60c21489f3043a 0x24b43e5842b0546))) (q (q (w 0x12d426a805b00d2 0x186c59d8a8d157a 0x22dc46a87e908ca 0x11e432284950c32) (w 0x336412b804d0952 0x184400d81d702aa 0xdcc103401b819a 0x183400d404d877e)) (q (w 0x6c12b80528037 0x4a00dc0cd0c22 0x3324157898909b6 0x14e2ad862700aa) (w 0x2ec2045c66b0115 0x28ac00a83ad01ce 0x131425383bf07ae 0xacc00a409988f2)))) (q (q (q (w 0x131425382e707ae 0x5841f640cd83ce 0x336430889eb0582 0x1e5c3c387990ebe) (w 0x1e7c3fc40e78c36 0x39c080c6f910be 0x106a073c61b0f36 0x11942fe85f3050e)) (q (w 0x8da0b0c9eb1676 0x3a406a8149035a 0x110c0af80ba81ab 0x1e643af816082bf) (w 0x75e30d87970f0e 0x1e1c0eb80110f85 0x13240af861b0f2e 0x33e40098471049a))) (q (q (w 0xdd41db802f0056 0x16d406a8015037e 0x5542248cff0d7a 0x191424a861901ce) (w 0x184400d857b08f2 0x9a20ebc0550c4e 0x2bac0858b3b00be 0x1d7c3cd86b50df2)) (q (w 0x186c3cb87870f32 0x11c40b287be83ef 0xbc0158d050502 0x542fe8375076e) (w 0x1af406a84a70b6a 0x1fd42248cff009a 0x21e4439846503ee 0x186402a81d710b2))))))) (q (q (q (q (q (q (w 0x3364308801b08f2 0x1e64502879b0d6a 0xbe30d87970f0e 0x221443587550415) (w 0x2cec25a823d0f3e 0x1c2466c864513d6 0x1e643af879b0df2 0x1e6c08082c10c36)) (q (w 0x35630d87970f0e 0x3d41d683750029 0x13449684a70b5a 0x58426584b5082a) (w 0x191424a89eb1676 0x1d7c50286110af6 0x11e467f81550f32 0x186c3cb87870582))) (q (q (w 0x35466c8d590036 0xbe0178bcf0c22 0x1c403f829f016d 0x3d422a801500f2) (w 0x7fc0b3816f1b96 0x1361e884a70bc6 0x13430880e701a9 0x6c01785e307b2)) (q (w 0x7dc43f407188f2 0x216443c88730c1a 0xf6402680710fea 0x6c23c802f0bc6) (w 0x624032402f99b2 0x38141df87e90486 0x35c5d587cb1846 0x341457584b500be)))) (q (q (q (w 0x2cec5468abd020e 0x184412b860d110a 0x1e6c35a86f90116 0xb043cc875f140a) (w 0x6c30d87970f0e 0xf5c144404d88ca 0x6b412180c503d2 0x21c04f849f061a)) (q (w 0x25a032c25708f2 0x1940d681710bc6 0x95c00d8087013e 0x8943e740658c22) (w 0x22c232804d1002 0x1e643af80650036 0x33642c08d590c36 0x136017801b0116))) (q (q (w 0x28145d885b31259 0x1e6425a84cb09aa 0x121430d8b3b151a 0x191424a88d50fd2) (w 0x1844306846519b2 0x33fc0aa80650116 0x22c6ac84790036 0x12a400d802f009a)) (q (w 0x6e00d861104f2 0xf6c0bd800f0251 0xdf2017c5370622 0x1361bf825b090a) (w 0x2c240be822313c1 0x6e5b0801a80cb 0x217a038c6150fd1 0x6c28f84f91676))))) (q (q (q (q (w 0x1fe7168bb080f3 0x35c5d8841f0c81 0x189c19e8907020e 0x14bc294801309de) (w 0x2cec3fc408b8036 0x14cc28f84f90116 0x2cec133408b8036 0x191427780790116)) (q (w 0x14a4009851f09f2 0x22da03cc01b0a5e 0x147c27c80791676 0x6e30883b50036) (w 0x1e6262896d0029 0x6e5b0860d0035 0xf3a045c3590179 0x11942b540978e2e))) (q (q (w 0x141c2ec8196816f 0x35628385c0818b 0x8ea073ca7b084d 0x306a080c7090dde) (w 0x193c4a887b104b2 0x58619f85070bbe 0x5963b1876f1741 0x1d342a48db713d1)) (q (w 0x1364283845902c2 0x2f9a0b0c33f0dce 0x59e3e48cdf08ce 0x1cc419e8c351df5) (w 0x1f24140839082df 0x23020bdc557160e 0xccc09f861700fe 0x84c29b800f02f6)))) (q (q (q (w 0x4c0dd81fb17be 0x5bc3ff8533146a 0x10ac46888cb0baa 0x22144a28efa827f) (w 0x315c5d8416f867a 0x339413681bb0b8a 0x14cc51a8cff0026 0x234409f816f0ffe)) (q (w 0x1cc4215862708f2 0x10cc6db8ea6827f 0x1d8c3848efb0682 0x1c7c68e416f910a) (w 0xefc18a87c90902 0x287407e89e10ba2 0x189c23c813f10d2 0x28d400981bb0a66))) (q (q (w 0x1d34398816f0ffe 0x136421588d10e8e 0x4b431984cb0dce 0xd6a09fc89111a2) (w 0x242448180db0dfe 0x14a0b7c33d05a2 0x14e1ff855b07ba 0x2fb402f806302dd)) (q (w 0x420b7c89111a2 0x4c13087c91cd2 0x50c0b787ff146a 0x201456b8bde8023) (w 0x308c11483bf1762 0x239a0b7c3ef0996 0x1c243c5838106de 0x18cc0b78725140a)))))) (q (q (q (q (q (w 0x10240a186271122 0xccc3c58aee82f7 0x18cc0b7817b140a 0x50c20a86271122) (w 0x444348f1d0812 0x4fc2048411082a 0xb3a008c8df08ca 0x2844037829b12ee)) (q (w 0x7ec04282131d06 0x9840be814b0026 0x9ec3cf87ff0a66 0x216313837b10d2) (w 0xdec78e85c50d79 0x1114059413f8a7e 0x199419981588167 0x4c13087ff0166))) (q (q (w 0x189c042813f0286 0x1e1c3b186bf0df2 0x59c23285490eba 0xa1c04980aa8167) (w 0xe14093831711ce 0x1c2446f86270702 0x452055c5490ec6 0x78c67f812784da)) (q (w 0x165a09fc4790a66 0x195417386070942 0x3360f380cd098a 0x50c00985e307b1) (w 0x21a448c80cd0376 0xccc09f87ff067a 0x59c059857b0156 0x119423c853f06f6)))) (q (q (q (w 0x12cc25a84b711be 0x46265801107e2 0xa043e480650ffd 0x2c1c2ab84f90a16) (w 0x19646585d3032e 0x1cc4055c7090655 0x2ce37384d902ca 0x1e141df89b11845)) (q (w 0x10545b985f313c2 0xd143ff80b30812 0x130c2e9886900ca 0x2244468812d1196) (w 0x1f22032c46508f2 0x7ec73781bf1b5e 0x4c13683d1094e 0x1ffc5b9847f19fe))) (q (q (w 0xcfc0b089db0812 0x234409686330996 0x191434084791122 0x119429f837b0022) (w 0x26c404b8e068167 0x1ffc3ad85db14ea 0x13e45b98d75044e 0x119432288d1092a)) (q (w 0x26c41e740978812 0x2bd4635875b0e2e 0x50e232850b14ea 0x11fc039c07313c1) (w 0x104404b81430ffe 0x125406286e70812 0x11e444888d1025a 0x25e31980650af6))))) (q (q (q (q (w 0x141c062c3f502cd 0x10240dd86e7002a 0x234409686330996 0x2dcc03941439122) (w 0x1ffc23f887b0286 0x2cc4348097068a 0x4423c863300ca 0x164228853a80cb)) (q (w 0xf5c1fa806f0132 0x2ec413680eb01fe 0x21a41e781e7075a 0x26c4195894f0e2e) (w 0x1d6c4658709123a 0x59c49a87630eae 0xfc425984fd0a92 0x132c24a846500ca))) (q (q (w 0x4432288d10a7e 0x279437940118956 0x37c27c8f3880b3 0x1bbc18f82bc80cb) (w 0x30bc3b180630e12 0x18e06f83210a92 0xe0c54283370719 0x3c742af80630a12)) (q (w 0x1194190889111a2 0x37c79c406381be 0xe740db815680df 0x3d40fd8a8511f2) (w 0xaf2039c0df0642 0x40400c8381034e 0x43c39287090dde 0x1fc1d689891456)))) (q (q (q (w 0x1cc10980f11762 0x24b421a843b0856 0x224446888cb00de 0xc8406f85af0f92) (w 0x3c742af846500ca 0x12543f380630ffe 0xdec13d886908f2 0x3c74232806500a6)) (q (w 0x6623c88df0fce 0x1af41fc825f16f5 0xa64017839d0012 0x17ac40483a10426) (w 0x112c1b680fd0a6e 0x332017c627143a 0x27841b6802f037e 0x18c3ff8f1d0032))) (q (q (w 0x16bc3e48065125e 0xc8429f837b01be 0x237c23284790fce 0xbe232806e8033) (w 0xefc4d886170039 0x40c4f0870f0e06 0x21a401784f91832 0x234406f805908ca)) (q (w 0x1ffc23c83211122 0x133c3f38019164e 0x4426587e709aa 0xffc2b940118956) (w 0x4600881248033 0x42017c3fd0c49 0xac417040118956 0x102a029ce13046e)))))))) (q (q (q (q (q (q (q (w 0x28cc3b140598a62 0x11940368ef10a92 0x4427c80638522 0x1054505897480cb) (w 0x142414886e70822 0x44031854109fe 0x1ce30a889111a2 0xeb44ba85cd0e49)) (q (w 0x9b414884651762 0x1cc3ff8cff00da 0x4426588cb00ca 0x2b52032c7e708f2) (w 0x35c5198bb10e4a 0x18c2a082910736 0x194008806d0996 0x37c1908f0280c7))) (q (q (w 0x46255801100c6 0xe7400a80310181 0x4540a7829b022e 0x20c14f822b02fa) (w 0x6dc56680508063 0x1a4476d80151db2 0x18e0f383ff0ab6 0x44032c4a91169)) (q (w 0x142c77840118956 0x25e14c8e0c80e7 0x2ce1788357068d 0x8da066c5d307c5) (w 0x180c31585c70166 0x2ce33a863f0c86 0xe740a780c902a5 0x38640d880c10106)))) (q (q (q (w 0x3060c482a30772 0x22fa064c92510d9 0x1ac43ad86e70e42 0x43420184fd0a0e) (w 0x1b444888d11de2 0x52075c12d0c66 0x16403f80f183fe 0x1ffc23f887b01eb)) (q (w 0x2b2c390875d15ea 0x35c5d88805075a 0x1b423c84cb01d6 0x3d2080cf1d08ca) (w 0x1ffc0bf847f1476 0x2b2c39286f919ea 0x35c5d88805075a 0x11e4265806d01d6))) (q (q (w 0x404434801110fa 0x3ae25588b51e3a 0x1c3c39083bf0039 0x13e460c86b113c2) (w 0x1cc778810d0ffe 0x23442af806d08ca 0xc72039c4791122 0x3bc45e286eb182e)) (q (w 0x68c07ac0df00da 0x224446880731182 0xf3a039c7e701be 0x1c540e887210766) (w 0x68416986b10e1e 0x43437b85071832 0x11945d28ef101ea 0x2244468855f00da))))) (q (q (q (q (w 0x1cc4348f1d01be 0x125407587e709aa 0x2f5a039c4ab116a 0x1ffa075c29705de) (w 0x9b440240f5815a 0xbbc1ac808b00f2 0x18c0f38b4a8203 0x1ffc285816680c7)) (q (w 0x22d417780c10202 0x9b440280148183 0x7fc5fe86e68203 0x234427c84fd0a0e) (w 0x952081c4791122 0xe74086c3531ea2 0x11fc0bf82750546 0x132c0818166821f))) (q (q (w 0x28ec08080fb021e 0x18cc265817f08fe 0x30443480f5025a 0x44232887d0996) (w 0xc408640c1916a 0x28ec23f82a3073a 0x332c5d8403182fe 0x3c7207ac26d002a)) (q (w 0x31c04c40c18182 0xe3c59188cb04a6 0xb8c5478e1906a2 0x240f280ff017a) (w 0x3e3ff850b001e 0xb42045c2ef0115 0x3ce42838d670c8e 0x2e9437b878b08ca)))) (q (q (q (w 0x157c06f86331122 0x322c11b4099916a 0xb9430182b103be 0xbbc1ac80fd1682) (w 0x2f404c8868817b 0x3043f384cf09aa 0x132c008887d116a 0x18c33c88ca8133)) (q (w 0x1ffc18d886905de 0x4443e84650132 0x1f9c06f88b50c8a 0xac5d840638182) (w 0x14c5918251004e 0x1e40f381df0b42 0x3f45a0808b05ca 0x18c78e402786b2))) (q (q (w 0x2fba029c4ab00e6 0x232c2e8879d03ce 0x8dc33c85f3054e 0x3c64075862b0b6a) (w 0x1e1c7a3863f0c86 0x31ea031caf50eba 0x181c59184a30b6a 0x3c72039c2df05ca)) (q (w 0x14c46f8939047e 0x18cc255801110fa 0x52029c4ab024a 0x1e623c8cff037e) (w 0x2260c3808910d1 0x14c008887d024a 0x1b5439081628023 0x4204cc6b10117)))))) (q (q (q (q (q (w 0x3b44008c053095a 0x22d43f3805381be 0xbbc05e80268183 0x1adc5f28a26804f) (w 0x3ec01887c919be 0x5fc2328a3b01ea 0x232c2e980af0ffe 0x329c46f84f30022)) (q (w 0x13e40b34031916a 0x28ec07a8cff07ea 0x1be467a87ff02fe 0x11e400889eb0ec6) (w 0xc465388df09e6 0x38e44654031916a 0xe3c03940af8a16 0x2d2c031800f01ea))) (q (q (w 0x26c43c380af03ce 0x1d6c3ae875f123a 0x11943ff83770eae 0xc443482ef004e) (w 0x4465384f311be 0x3e09280c1116a 0x1ad4013cd050f91 0x212018c9eb0ec6)) (q (w 0xc4279847f027e 0x1ffc60988df059a 0x27ac3b186f90f3e 0x49400888b510fa) (w 0x22d400780530fce 0x14e06f895a8063 0x1a0a031c29912dd 0x7b41cf83150376)))) (q (q (q (w 0x1ce1b6853302fa 0x2160088ed11169 0x21a407e8073004d 0x37647038ea6804f) (w 0x237c01387ff0682 0x1a34501832b1df6 0x21407080db1812 0x1c2435a80530fce)) (q (w 0x21f423289eb0ec6 0x444688891116a 0x289a007c00f0062 0x119403684bb177e) (w 0x3c45a801109e6 0x3e25480c1024a 0x174c0e88a810f6d 0x9e15182148023))) (q (q (w 0x42018c3530731 0x22a029c06b0526 0x321c3ae80738ba2 0x31f437140858d6e) (w 0x5fc14e80308117 0x73454040318b16 0xba057c571050a 0x3a05ec2fb0cde)) (q (w 0xc04021400f8956 0x8cc45a40c1842e 0x229c03b80891196 0x237c46e887d001e) (w 0x3a04055876e818f 0x31c00788a711a2 0x232c41b85110e4e 0x3c45388dd00ee))))) (q (q (q (q (w 0x2ae44888d111be 0x28143c084130809 0x31e230876d130e 0xf142e980ab0afe) (w 0x237c46e80771196 0x20da055c00f114e 0x1dc46580ab0a1a 0x3c45388df11ba)) (q (w 0xd340e586f080ef 0x185403b40ab850a 0x36e007836880ef 0x49200cc55b0031) (w 0x36c45a80771316 0x36e4c588b480ef 0x12c2070c699070d 0x9bc43440eb8112))) (q (q (w 0x3f675e8b5281eb 0x212081c29d046d 0x1ae232806b0526 0x21f2042ca9906bd) (w 0x2332086c8dd0112 0x43e00088a90e8a 0x10c2b9829d0b9d 0x3c30a810e8087)) (q (w 0x140c037411780ee 0x1bc5ee88ce80df 0x1dc007800d0002 0x8cc3f5406f88ca) (w 0x3403781258fc6 0x1be03b8001001e 0x1f1c3e682330f85 0x2f74431413f8f82)))) (q (q (q (w 0x52e50f885e8287 0x22ba0a7cd13183d 0x340abc00117ba 0x1bc3ef8077001e) (w 0x1bc16c811700df 0x226c440406f80ee 0x37c0208908822f 0x1dc00680010286)) (q (w 0x4744094041801e 0x189c3338ddf0aa6 0x24bc75e8054823b 0x37c78087fd06da) (w 0x199c007800d0002 0x2e6c77b40df80ee 0x151416684f90a0a 0x2fc3da41438cce))) (q (q (w 0x2064140829500b6 0x132c0c98445190e 0x2e6c1b585d108a6 0x13e42828d611942) (w 0x151423286270cce 0x47406f83c50286 0x3c03b800d08ca 0x3282020c06f0082)) (q (w 0xf1439d875717d6 0x3400087e3017f 0x1bc0208077001e 0x1040ab87de8083) (w 0x10603b800f001a 0x1dda037c00f0755 0x1bc03b800117ba 0x12bc02080710082))))))) (q (q (q (q (q (q (w 0x34454404180ee 0x1ff44c88af4801b 0xbec46780310a06 0x21dc2328ca70cea) (w 0x3400088af119a 0x20dc28a8dc680df 0x29c449184f31d6e 0x53a038c00d0466)) (q (w 0x1c445c892b0062 0x1c6037800d05f6 0x4038811710e5 0x7044004071801a) (w 0x329c17d803114e2 0x2fc43f40df9252 0x1bc03880df10e6 0x3c03b800d0082))) (q (q (w 0xccc7a4813e80df 0xbc4431864d1262 0x1ff4281817f1d6e 0x19d46538843119e) (w 0x22bc466846509e6 0x3c00680410002 0x322038c07700de 0x3266e0885f0466)) (q (w 0xbc405981f90c49 0x427986750192 0x2cc09c8a708167 0x1bc007800d0082) (w 0x45a037c07100ee 0x1bc439887f1b52 0x1dc00680410002 0x3284467406f801e)))) (q (q (q (w 0x1c627980011ae2 0x2ce00088af119a 0x2cc119820f0295 0x37e14c80508193) (w 0x18c10a862300a1 0x5d408a406389e6 0x14208ac4f30532 0x18c08a82150c3e)) (q (w 0xb402d8069027e 0x2fc51e88030392 0x324000819d0d2a 0x3403780b3078a) (w 0x119403b8041001e 0x18c05f886c80c7 0x3402080c90166 0x18e037800f00ee))) (q (q (w 0x4fc0ef81e5024d 0x13cc02d80690436 0x185c46283fd147a 0x324000814f005a) (w 0x2cc1e2806305e6 0x104007800d00de 0x2cc05f846500ee 0x1dc007800d0082)) (q (w 0x45665088b880c7 0x1bc27980c900c6 0x3c03b800d0082 0x114067827e80c7) (w 0x154411b8299012e 0xc3c04a817d1b96 0x1f2c05a804582fa 0x13e402d8069146a))))) (q (q (q (q (w 0x307c51e88010392 0xf14435819d0d2a 0x2cc11988e108ca 0x104007800d00de) (w 0x25e03b806314e2 0x5f47a68e950629 0x200427c80690f96 0xf140e08c1f147a)) (q (w 0x104007800d0166 0x1dc0318a7108ca 0x132c72d4097812e 0x2cc0318a71012e) (w 0x3c03b800d0082 0x1046d3807080c7 0x18c03b800f001a 0x369c466407180de))) (q (q (w 0x1dc006800100e2 0x1c60378063001e 0x29ac6cb870f065d 0x1aac368871b0e56) (w 0x3a6439d850d08c2 0x1b41e28837155a 0x22bc4588887022a 0x3c00682910002)) (q (w 0x1c403b8a7109e6 0x12bc03780630082 0x233a007c61500ee 0x12bc45740419b82) (w 0x1be257887280c7 0x33fa038c00100c5 0x14c40ff407789f2 0xf3c01e8718812f)))) (q (q (q (w 0x2ce33688cc807b 0x40a064c0e311c1 0x33fc00a40cf852e 0x217400d886c8207) (w 0x238400d88a8822b 0x220400d8870823b 0x227400d88b8824f 0x228c00d88d8827f)) (q (w 0x52e07188b68287 0x1c9a0a7c2b910d5 0x38145a28c1707c2 0x3dc1598dd082af) (w 0x231400d889e81ef 0x5860d7854282b3 0x38b4402805901e1 0x6c3ee40f188f2))) (q (q (w 0x134c58941638fd6 0x3e308800e82cb 0x59e0a284f10025 0x28bc1928319078d) (w 0x134435416f81c2 0x2cec09e82910142 0x22a408e861b08ca 0x111c74a404d801e)) (q (w 0x5d6007825d127e 0x1320bdc53f1d09 0x142026c53518b6 0x52416e81e91592) (w 0x10e420f85cf049a 0x2cc2ad83ff0032 0x13424a810519ce 0x842026cb61001e)))))) (q (q (q (q (q (w 0x2ce0a7825b141e 0x2d14702812101cd 0x1e1c3cc875f08ca 0x31f43b085d30f2e) (w 0x47444a855f0ba6 0x186c3c8891d0fd2 0x22a40828257010e 0x39e007804d10fe)) (q (w 0x10c2188ac90029 0x640df8439083e 0x95c082855b07fe 0xe2c435417f801e) (w 0x21fc0bf88cd01ce 0x1d82073c00f009a 0x39e07388a9171e 0x13a42788085028d))) (q (q (w 0x39c24a8312810b 0x136007804d10fe 0x31f453d81570dc5 0x1e4448e85d30242) (w 0x1e5c3c387990ebe 0x52403c40e788ca 0x52203cc57500b2 0x1c447764121801e)) (q (w 0x10bc21a8287003a 0xdc40b18e051dd2 0x119459d8681096a 0x336430c853f02da) (w 0x1d7c502879b0e12 0x186c3cb87870f32 0x3c071814306f6 0x7425488b8803b)))) (q (q (q (w 0x13400d855f0142 0x141c08f803c803b 0x2d1459d80dd01b2 0x1f647028ba501ce) (w 0x1864340846506e2 0x1d7c5028cd901c6 0x3c29f861b0f32 0xf9c06b8ba4807b)) (q (w 0xb0401e80e784ae 0x1e6400d81050abe 0x3c30d87970f0e 0x34c14b8236807b) (w 0x7fc253849100ae 0x2443fc821f01f6 0x11e430c88af0ba6 0x7f413b82c31ea6))) (q (q (w 0x95c1f380ef002a 0x24600781050292 0xffc0f48ac90435 0x3bc00a80910287) (w 0x95c0a482c307ce 0x12a4007810510e6 0xf600e804d007a 0x24612b8a0f07cd)) (q (w 0x38c00e803d024e 0x760078105009a 0xdfc10884470459 0xf6007825d04b6) (w 0xa1c0ab8e29170d 0x15241b8813d0fae 0x336429f84650d02 0x1e643af879b0e12))))) (q (q (q (q (w 0x217a093c00f06f6 0x6c30c81270952 0x58e30d80e3022a 0xf40b1809110b1) (w 0x414026801d02c2 0x262c455401d801e 0x38c0bd889d0142 0x24407389fe8123)) (q (w 0x414026861b0f32 0x74059800f003a 0x164081401d801e 0x652026c4790776) (w 0x3bc03340598176 0x2d8400e40678596 0x1f7419d8f5c803b 0xa442038bbb070a))) (q (q (w 0x220c30c89ff0432 0x186c3cd86b50e12 0x24600782cd01c6 0x85427c80471b39) (w 0x16d414b81e1145a 0x180c6458b23046e 0x3c08281fd04ee 0x7425588dc8167)) (q (w 0x16d464489ea8177 0x92c175895f0996 0xd2a071c00f08ca 0x12442478ba50e72) (w 0x174c23280e301ae 0x14fc32286811196 0x7405d81050956 0xffc03c40e3801e)))) (q (q (q (w 0x276c3ff80e30ab6 0xf44348105067e 0x74255846510fa 0x16c06f4079801e) (w 0x19740f08bed0f92 0x322c1d68569046e 0x11ec0f88ce50202 0x52425584f3013e)) (q (w 0x27aa06fc00f020a 0x1d7c37f81071bc6 0x1e7c37b89030d66 0x8c421040e3867a) (w 0x7ec449830904e2 0x201473986650ad2 0x18e411b8dcb1762 0x12ac08284790b8e))) (q (q (w 0x1af2073c00f0c4e 0x33a40738577091a 0x3d4c16480e30ffe 0x14fc125860704ee) (w 0x4140a4803d10d2 0x119431380df0fce 0x39e00784ab10fa 0x70c2f5827100b1)) (q (w 0x29429b804b184e 0x10842e2825f1b96 0x7ec0ff834b1916 0x1ffc2998491091e) (w 0x39c077889301c6 0x11e40a480df0fce 0x14fc01e8869020a 0x237c313846510fa))))))))) (q (q (q (q (q (q (q (q (w 0x7425580bb00f2 0xfcc449403d801e 0x13743448121046e 0xf42ad83ff037e) (w 0x11e400e807911be 0x3c25581050176 0x174c24780b2807b 0x11e4465826311be)) (q (w 0xf9c077889308ca 0x4140a484ab04ae 0x3bc4498143001e 0x95c0a482c307ce) (w 0x41405d801d007a 0x12ac032800f0956 0x1c24141403d803a 0x321c3c684d5026e))) (q (q (w 0x174c05b850709fa 0x1194148839b049e 0xcc039870480b3 0x1d4434833f13aa) (w 0x1f9c02c88cb0ab6 0x2344322868106e2 0xa4429f806d1122 0xce007846510fa)) (q (w 0x339410c85650879 0x189c23c840708f6 0x7446104059801e 0x8ba039c29100da) (w 0x36f424986d70996 0x92c148819b0ace 0x1cc434825d19a2 0x11e4465839b01ae)))) (q (q (q (w 0x10b41f34079801e 0x72c1e340a5801e 0x292418c8325086a 0xa447818a4714c6) (w 0x2ce232806d184a 0x86405980d70149 0x1f9c03c807510d2 0xa4401988df00b2)) (q (w 0x21f444888d10176 0x3c01e801d00da 0xce255801d00ca 0x1b423d83ad17d9) (w 0x3c04488b508ca 0x11dc48e808a80b3 0x1e60e283bd0da2 0x3d4c07d8b73094d))) (q (q (w 0x3c23c860705ba 0x13543c58d668117 0x3bc41858ba509fa 0x524045824b01ae) (w 0xf0c1e480790336 0xa2c39187ff077e 0x157c00881d102e6 0x174c200889111a2)) (q (w 0x1f9c0368465015e 0x22445a88cb00b2 0x7405d803d0066 0x3c0334059801e) (w 0x19c02c886880cf 0x13202cc01d0066 0x26cc28587ff058e 0x1e6007847b075a))))) (q (q (q (q (w 0x28c3e4818302ed 0xd4c11b806b0252 0x34c26584df00aa 0x1345b982770926) (w 0x11e40a48f530496 0x3c2ad8089116a 0x1fe5fb807e80d7 0x14ac4c481230099)) (q (w 0xa945fb807f1762 0x11e403581bd03f6 0x1dc449406b801e 0x35c07480ef1de2) (w 0x1b423c807900d6 0x19c43480ad0ffe 0x3c04488b508ca 0x2ec019803d00b2))) (q (q (w 0x8fc46f403d803a 0x2ec00e803d1272 0xce255803306f6 0x3c4658a1f03e5) (w 0x2b1c1ce809c807b 0x28ec3c7814d02ce 0x251a02cc18509ce 0xbac1ce88930aaa)) (q (w 0x61427381050292 0x41402c827d001e 0xffc2068439037e 0xcc202cc00f0ab6) (w 0x293c13e8893012a 0x16406b809f01d2 0xffc20681bf020a 0x39bc3e481850ab6)))) (q (q (q (w 0x3c03a8869067e 0x1d443487db0ffe 0x229c6b888b5007a 0x3c00e88dd0066) (w 0x1acc26a89b4807b 0xda202cc10712b6 0x237c06d80678066 0x7443e88dd007a)) (q (w 0x80c1228b30807b 0x143438187850bea 0x232c41b85890ba6 0xa44448855f00ea) (w 0x1ae007806d1c8e 0x73c5278f450d2d 0x2ac20386f10fce 0x1ac4348219067e))) (q (q (w 0xcc453889111a2 0xf4148806d11ba 0xafc007801d10fa 0x7446e8067116a) (w 0xcc00e88dd01d6 0x72402d821a803b 0xf1401ec695147a 0x29c400088cd08ca)) (q (w 0x3c1fe8025020a 0x19e00e8033001a 0x29c40198645021d 0x5d4400406b803a) (w 0x34120880d0492 0x44668a710066 0x19e0078067003a 0x19e033806b11c1)))))) (q (q (q (q (q (w 0x120a035c00f0715 0x1de082802507fa 0x1f203cc00f003a 0x111c71281db06c6) (w 0x217c3fc825d0492 0x22bc41b8dc10a2a 0x3400080790762 0x3c00e84af0066)) (q (w 0xff4232803c80f3 0xf146e08105004a 0x1ac436403d801e 0x3c01283fd1302) (w 0x1e41e2803d1792 0x74019800d00ce 0xbe012802e807b 0x199c212885f1b82))) (q (q (w 0x1e4257803d1172 0x74019800d00ce 0x3c017403d801e 0x39ac1b383ea805f) (w 0x6443fe84f919de 0x189c232802f1086 0xf446788af0cce 0x3403384af00f2)) (q (w 0x3c019801d0002 0x34f2017c60d003b 0x27c27483f702e2 0x212019c00f0a4e) (w 0x3c338818f013e 0x3b4074820c807b 0x3c12b808680cf 0x22140ea8dba80f3)))) (q (q (q (w 0x336452988e3081e 0x2f6c1c6407d8eaa 0x24442de84fd0f62 0x232c066898d126a) (w 0x1fe23280d511a2 0x156c1ff804d0871 0x2c43f382c700fe 0x3364056833f0ffe)) (q (w 0xbc45a8465003a 0xe944f5407f801e 0x1bdc19387870ebe 0x33643cf89530dea) (w 0x7d40bc408588ca 0x14cc0be81fb012a 0x30c44980850ffe 0x17c66f800703a6))) (q (q (w 0x42c0838aeb00b6 0xbf403f88df19b2 0x232c00e88b50fce 0x3c202fc00f005e) (w 0x132c3ff82d5058e 0x1c1c3b189eb00fa 0x1aac35986b51206 0x232c13582fd00be)) (q (w 0xdec34188b511a2 0x1fc46f801d0c66 0x3c01787e7013e 0x1344fb87d480bf) (w 0x52471682c90b9e 0x641ee8439083e 0x74319855b07fe 0x3d72026c00f020a))))) (q (q (q (q (w 0x1d8c38486b50e9e 0x17c05882250676 0x1fc46f804d1196 0x3364319837b0d06) (w 0x119400e88d1059a 0x852026c02f116a 0x16c66f82a31d26 0x1d8c37c86b50216)) (q (w 0x95c03c87e7044a 0x22d4232804d10fa 0x3c0178105003a 0x13601788a70952) (w 0x3c033405f9e5a 0x1f2466f87ec80cf 0xe8c2bb83f7075a 0x54c12580050c0e))) (q (q (w 0x3c04f801d0c66 0x1e9419e87ff0302 0x4143f384e90102 0x13450f88df00be) (w 0x17e007802f1196 0xb5c2df8135048d 0x1b1437181a9051a 0x1e8c5d480dd08ee)) (q (w 0x75402f83290d0a 0x232c1e683c50d2a 0xbf44688cd90abe 0x3c026801d005e) (w 0xa542e88d0680bf 0x1f242ca86b108d2 0x16c1ce804b0216 0x93416e81e900a2)))) (q (q (q (w 0x16d420f85cf0292 0x156c1ff80190872 0x41400e863300be 0x9a025c00f005e) (w 0x1c6c085848100b6 0x1cec00782570d56 0x232c1e286950392 0x107c5648042804f)) (q (w 0xffc00c843905ba 0x19c00e86330ab6 0x9c007810504ae 0xbc026804b10fa) (w 0x115200cc00f020a 0x4641ea80831d9e 0x54c292846d0136 0x13a40b38d11016a))) (q (q (w 0x9e007818f013e 0xeb43b18d0b05a9 0x3c0858bed0d6a 0x1f9c25488b508ca) (w 0x10e00c802f00da 0x6403684b90039 0x19401788a70086 0x3cec021c02f114e)) (q (w 0x1f240a28e428097 0xcfc33e828f1e0e 0x13a404f86330c8a 0x24843ff818106f6) (w 0x136007806d0522 0x11a468285e30131 0xcc51a87c90026 0x24843ff804d11be))))))) (q (q (q (q (q (q (w 0xb341bd82910432 0x1366e088cb00da 0x23fc16881110005 0x1c9438d85bd0df2) (w 0xcb41d689751522 0x1f2404684690472 0x1f6c72387ff004e 0x108c03688d119b2)) (q (w 0x6342748153000a 0x27c040804d10fa 0x74319804b116a 0x10c6e088cb0ab6) (w 0x16007802f0032 0xccc14981c90de1 0x51c3e484730752 0x39ec338803d0e26))) (q (q (w 0x13443e800511be 0x12c45a84e90102 0x3704465855b003a 0x1601780190086) (w 0x9e66c851705a1 0xa2c2e78dad0409 0x263c08880270472 0x1aac230890311fe)) (q (w 0x391c055810b17da 0x156c4e183ad00da 0x370446588d10c66 0x741d888b50102) (w 0xf601780190086 0x254001823918e9 0x9dc44982d1162e 0xeec2b6824b0292)))) (q (q (q (w 0x249c72388d119b2 0x23fc0888903007a 0x1ffc22b84610d56 0xc1443e806d046a) (w 0x1c843c386bb0f92 0x22d404086b10daa 0x143f3801d0762 0x3c01780190086)) (q (w 0x8141408c748007 0x1074125819b0372 0xc09580130136 0x2fb41f48457077e) (w 0x249c3ff8dc11196 0x22d40408305046a 0x240c00287e70762 0x1e1c35d87c90d56))) (q (q (w 0x1ac436a8721003a 0x10c00c806d0216 0x17ca001c00f005e 0x11542e8864b006e) (w 0x336451e807b077e 0x1ac43c386ab123a 0x2f1201bc06d0216 0x37401180270516)) (q (w 0x11841ef811f093a 0x390c009809b006e 0x1f2400183ad0256 0x1c843c381110d76) (w 0x1ac448188ff0daa 0x33642af810b0d56 0x391472380ab11a2 0x1b411a87ff0102))))) (q (q (q (q (w 0x1f9c00e83b1116a 0xbc00c8043000a 0x17cc32384988007 0x336416883491b42) (w 0x4440368e470156 0x11c43381788047 0x39140118457011e 0x1aec3e480950102)) (q (w 0x23fc36a87210f0e 0x224c35586b11206 0x35c07480ef1746 0xec445a89270006) (w 0xc1403682350ffe 0x143f38019003a 0xe007802f0086 0x19c415d8081028d))) (q (q (w 0x1ad43b18c2b116a 0x232c036810b0d56 0x74182887d1b82 0x10c00287e70032) (w 0xe017800311be 0x3dc22380ff0029 0x1f6417480350282 0x16007825d0fba)) (q (w 0x3c017800303e5 0x13341e1811e8033 0x2f4c51e8bed09a6 0xa441cd84650042) (w 0x2244468801d0abe 0x1d4465801900da 0x21a445384a9116a 0x86007802f0006)))) (q (q (q (w 0xd46e884471539 0x229c010887d05d2 0xc017886904ba 0x2d6c4654021801e) (w 0x8400c806d00ea 0x3c017800310d2 0xa00cc4ab0007 0x1cc010c00f00ee)) (q (w 0x400c885d1142 0x1b4c3e040238006 0xccc03680530022 0x174c660834f0fee) (w 0x9dc0da401183a2 0x125c0dc82f902e2 0xc33780d1013e 0x17c46154027801e))) (q (q (w 0x22ac01387dd005f 0x344257889d0022 0x6442e88a110e2 0x400e80230042) (w 0x82008c00f0006 0x38200cc0111b82 0x72c2a08165038e 0xf046108c250c6a)) (q (w 0x1b45e9846513de 0x113414884af115e 0x336430c801d0032 0x8400180010022) (w 0x8409c80108047 0x8c001800110c6 0x8e0018023109e 0x233c013802f0fc5)))))) (q (q (q (q (q (w 0x8400c88770762 0x440018001003a 0x6403140218046 0x6600180010042) (w 0x1f5c390875d1855 0x21b405e80271446 0x4400e83c50466 0x6442c800110c6)) (q (w 0x6442780030046 0xbdc00a40118006 0x35c21682ac8033 0x12ac45082910736) (w 0x1ac001806d0002 0x12010c00f0022 0x12ac438851d005e 0x44035801d0042))) (q (q (w 0x62002c00f0006 0x9741b6893f01e6 0xd5200cc00f0492 0x1f3a010c00f085a) (w 0x1a7401081250032 0x1b414884651086 0x1ac12e8447003a 0x4412480050002)) (q (w 0x1fd2010c00f0006 0x21dc08b880d0032 0x30ac3e740198002 0x1b5c232875f1086) (w 0x724079819b0402 0xb6c16f8015055a 0x14740d5815b05ee 0x1254010806d0032)))) (q (q (q (w 0x974223801d000a 0x4403580030492 0x12ac28d8005801e 0x72457840198006) (w 0x1b543838a67070a 0x1b408586b10d66 0xc124825d0522 0x76007801100d6)) (q (w 0x86001800500de 0x389441b85150ff1 0x84257815b1172 0x97422380710032) (w 0xc00880050492 0x13e447b4021801e 0x19bc1e2806d196a 0x842578873006a))) (q (q (w 0x1400c801d00e2 0x4412e824900d6 0x7f2001c00f0006 0x3c1064005801e) (w 0x6600782428023 0xf9a00ec00f0495 0x3c04f4021801e 0x9e00780e88047)) (q (w 0x692017c00f01dd 0x3c12e4035801e 0xf60078264806f 0xaa2021c00f04ed) (w 0x3c1554047801e 0x13600782b68097 0x5c2028c00f0589 0x3c0304053801e))))) (q (q (q (q (w 0x1e007800680bf 0xbb2030c00f074d 0x3c17b4063801e 0x19e00781dc80cb) (w 0x662035c00f06e1 0x3c1be406f801e 0x1ce007813a80e3 0x17203ac00f0849)) (q (w 0x3c218405d801e 0x1ee007847a80ef 0x121a03ec00f05e9 0x3c203407f801e) (w 0x20e00782488103 0x1372042c00f01c9 0x3c0124087801e 0x2260078256804b))) (q (q (w 0x822045c00f0441 0x3c0d9408d801e 0x256007825a811f 0xc8a04cc00f0359) (w 0x3c1bf409b801e 0x15e0078056813b 0x46a00fc00f003d 0x3704453400f801e)) (q (w 0x28e53888dc813f 0x21f2052c13f1169 0x2ae00188750c1e 0x2d92056c60d0711) (w 0x2be5be800304e6 0x2c63aa85470dc5 0x4ba059c0030711 0x3643af8e050226)))) (q (q (q (w 0x19c00a40b5974a 0xbc00a406780ee 0x23c00840b7804e 0x7940334011805e) (w 0xdc04d8e1305ca 0x9c038409b812a 0x9e04e8011002a 0x2c2038c037012a)) (q (w 0x284093886b176a 0x1d7c14682870a86 0x1e6c3cc813d0e12 0x191430d84651676) (w 0x23c40ab409d99b2 0x28619f8c351dca 0x2843f3806b17fd 0x27443488d11182))) (q (q (w 0xc66c86450d02 0x27605580031aae 0x352c001806100e1 0x18445a40a18006) (w 0xc04e80710142 0x85204ec0030672 0x286044829d0132 0x54055c08f0041)) (q (w 0x22401b80268163 0x2ee35a80b4804f 0x2be0018027015d 0x2243f4867b0061) (w 0xd4c04c80c08063 0xfd41ca85a106ba 0x34145b587b30546 0x1e6c35a808906f6)))))))) (q (q (q (q (w 0x2c205ec0030c36 0xc404080bd00fa 0xc6013808900ee 0xbe00a802f0155) (w 0x1ad43c382c10169 0x186c3cd87990f2e 0x2bc66c86450062 0x23c00a4031813a)) (q (w 0xc6306803080fb 0x352a017c077005d 0x17a018c0030062 0x20403584f30726) (w 0xc202fc00308f2 0xc6a5800300c2 0x1aa2018c00316f2 0x229a035c0310006))) (q (q (w 0x274035803100be 0xd3c23280a880bf 0x1ffc285802710d2 0x25c02a4027916a) (w 0x314465405588f2 0xbc02a8465126a 0x25c02b84a680ab 0x2241fd8307019e)) (q (w 0x1e2a02bccff01f6 0x15c2f9878d0176 0x33fc46585d3075e 0x15427c84fd0a0e) (w 0x224423c802f08ca 0x14404488c111a2 0x22d4013800302aa 0x1f9c04e806b114e)))) (q (q (q (w 0x22d4030803100be 0x12ac013c0030062 0x227c309800c805f 0x9e013802f0006) (w 0xa44e080dd0795 0x21a2017c75709d6 0x2640104031829e 0x230437688c280a3)) (q (w 0x35c401340558006 0x7547a2810680af 0x1a5467883cd0d56 0x3a0202fc3c509ea) (w 0x22d400088af1276 0x184c02b80270296 0x9e0018057115a 0xc44f80578952))) (q (q (w 0x1254257805480d7 0x1ae306802700d6 0x230403bc4af004d 0x183c035c00300d6) (w 0x1ae309806a812f 0x26a046c08d114d 0x194033409b9c62 0x3d72032c083006e)) (w 0x3450440678212 0x184c0018057113e 0x15e0018057113e 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2040039),(1,229),(2,12349489316),(3,2435096330065307287556),(5,100066162565253),(6,136903559970902),(7,9408825853331977175185),(8,101167016222760),(9,14631420108),(10,9798992004),(12,12349489300),(13,17114521721),(14,11946721428),(15,309521583738535051880781324329),(16,12349374612),(17,1286293),(18,16711622696),(19,1835135),(20,53332421566493),(22,17047003262),(23,68457391973386122543904731461111300125),(24,1117010367546884150),(25,77077544409605745600077969),(26,1315075283132653572),(27,1499315),(28,3468280650071824998407),(29,1855534178129920029),(30,12416606373),(31,53330676408359),(32,9371981886633818906665),(33,1532083),(34,347125237146473934421170951861652834803752),(35,12349530276),(36,8412377381734373883920),(37,16711606436),(38,140754200363191),(39,10810269444492654731308),(40,101166680801320),(41,16845832340),(42,136353804157028),(43,1040470),(44,17614238560735077993756657309341425684),(46,16980582557),(47,262474421378386437119020556317),(48,125350835830825),(49,12349489309),(50,16711663799),(51,6491064351629503831386682147708948),(53,1040509),(55,140204444549313),(56,14429904936),(57,1148557008502522013),(58,140204713124023),(59,2039935),(60,106113879220264),(61,139102650925213),(62,90719508283432),(63,9408979013654875144340),(64,16980050077),(65,16711622839),(66,77077212075464699019419793),(67,140202900865211),(68,12953526312),(69,824245601549426718),(70,1153060607190040662),(71,11074052136),(72,76472454161846499010863145),(73,38085258954455229361668140),(74,12416639016),(75,1040505),(76,11611185192),(77,9150409306711780163624),(79,9150548896857805217833),(80,869289846979493928),(81,138546787582048),(82,1117015861346697302),(83,12102055019730141175887),(86,16644866173),(89,16644022392),(91,1220742),(92,292764215100563464),(95,9408979025193706725463),(99,1616852746278461517),(100,1143983582907146327),(101,571992890025435144),(103,106115355779112),(113,436884901674082333),(122,76473708702630279699153016),(126,9445881522749135372408),(134,1117016410968490048),(137,218271849136146),(138,819724409534857270),(142,1134976383652405334),(153,8523251546600273862791),(156,56631359103017),(167,963870384137904182),(172,1026889992394014806),(175,34563498022873369502708616679178412072),(180,125359358976096),(181,563006584780415005),(183,17946728118698900377011748447791202333),(197,9150287690829337731113),(206,436896996973273119),(207,10920927390935567114248),(218,77380661420819881250980012),(236,139654620758141),(242,100616522227752),(243,127005875298344),(245,136904499503200),(252,128108541542441),(268,1116998273120780329),(288,9298194941127789568041),(311,1139536065151549495),(338,8523364151436311257238),(346,136904230830166),(382,68723839295543),(385,136355080077353),(386,68723839148061),(417,20605184100368234123130393486849908742),(431,140200686117036),(434,140200551833772),(444,103372566488501108851007558),(452,136354743689336),(454,262470492037476332793661702193),(480,6510272591),(483,2150175606465101724096830399414301),(486,56630687752199),(509,32946955232168386186657838),(514,1477237308465479748),(523,35737819144212),(534,90712930852872),(539,228705666981956),(543,4706088535477877643378293350645800),(550,8053940326),(559,5369282577),(571,1823994134915096582),(594,55531847295017),(634,27716468791),(635,463924093771890719),(652,105785658223679725256687646),(686,15436906723),(837,1139533865389334624),(842,56630687875110),(855,3449113),(857,3514649),(858,3547417),(874,3481897),(879,1783483730447679532),(882,1842030525603495980),(884,3579082729298288107551),(892,3547447),(893,4058770141605404352553),(900,3547457),(912,3481929),(915,14942340130748496445506),(918,6491138680621609851474539748638749),(921,3318111),(925,27716673606),(927,53332153065480),(932,7600977380114030616710),(935,6912663559),(940,15301812311),(943,3514721),(946,3416421),(963,3481969),(975,170428664832031),(1051,69825901346903),(1057,436896997979791391),(1058,1657393389127606289),(1090,193520556695583),(1093,16913301625),(1094,1020094631340636116135104978950),(1119,1585447395251560456),(1137,1441187618913443871),(1145,139654687866966),(1151,3383639),(1153,3383607),(1170,140204712886465),(1173,1157562001888608320),(1174,2555846082063747991168796903096350),(1180,1157494381789249600),(1194,292768064330924070),(1196,111234163051921926785728560),(1197,53332488618004),(1198,126451018555440),(1201,262470492037476332793191841836),(1205,1261128856037261320),(1219,3383655),(1220,9335052421375286984858),(1221,17114833121),(1228,27716411430),(1230,2293801),(1233,125356540403766),(1237,69824827367455),(1240,3449161),(1257,3023129),(1269,23623114844),(1271,35738154827817),(1286,136354542321750),(1304,9482747975546707083364),(1306,140202430685341),(1310,5369282568),(1312,43985162895368),(1318,463918595073040425),(1321,1396151622304055327),(1336,138555176222816),(1340,137454121574547),(1346,35738154827796),(1366,69824827482160),(1391,1824111785142362133),(1397,2293765),(1411,495449289687285808),(1421,77078356174452266839236649),(1426,1950110319858933786),(1432,175926223011881),(1434,8523220018653901873302),(1457,139653278580857),(1491,15906668685),(1494,140754468700339),(1520,122060220317767),(1535,138555109081189),(1540,2293767),(1551,56631359160407),(1563,138551350829120),(1572,136902083264576),(1578,125358687887446),(1579,130307430326404),(1586,1396172513696210991),(1600,24025817167),(1634,68725987041367),(1635,196819964190807),(1641,139654620758117),(1643,227053513662495),(1644,67),(1650,139105000063133),(1660,130307430326444),(1661,1441187618577842207),(1662,3468280650071825096723),(1663,8523395679382683246727),(1666,2293777),(1723,252559716987521837668862312452),(1740,137454121533589),(1760,56630687752233),(1765,140200551743647),(1766,202317320691753),(1777,11806335077677747380245),(1794,193520556679197),(1832,77380550483645308269215760),(1835,1148557009912365228),(1842,196819494035503),(1846,122113314269300151913152556),(1848,175926222970927),(1856,196821105041495),(1871,175926223028241),(1894,123323420585954960468361245),(1901,9371990951566763212966),(1906,14906410421716555063325),(1908,6490633543660572011995914073202717),(1926,21542395911),(1942,16644833367),(1966,6491064351629503831386682147708934)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2743080 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x3d204ec60f00a9 0x15c24a8027095e 0x28a054c003012e 0x9c29f80a900d6) (w 0x184c051406b812e 0x2ae04b83888153 0x26c3ff89ab00ad 0x1ac01b80950022)) (q (w 0x26e04b8027021a 0x1c9c38485bb1cd9 0x14343b780c70df6 0x174c41b8e81078a) (w 0x2ab4460889111a2 0x25c086809b0522 0x15e0018057004e 0x19043578c5712d5))) (q (q (w 0xe142ff86050e06 0x4cc59a83331db6 0x191400480f903de 0x1ac01384e7006e) (w 0x10b400e40af8006 0x22c05780b7003b 0x1b402b88cb0196 0x43404d82910606)) (q (w 0xdc013853f0146 0x2ac001809700d6 0x562013c0770006 0x9c00188c10eb2) (w 0x124a035c60f00af 0x17441d684cb06f2 0x1d7c66384050a96 0x1c1c47f89871362)))) (q (q (q (w 0xf1423286ff0e06 0xf940058be080ef 0x15241d68c5709f2 0x1c843af807b19ca) (w 0x38c37a86f70fce 0x189c43487ff0f3e 0x9c00188df08ca 0x8ac126843e8017)) (q (w 0x315c67c80090056 0x20403d8ce5007a 0x14642a4403d8006 0x3d7435a876313d6) (w 0x1ccc2328e651902 0x19a045c0271dca 0x1dbc37c86b518ca 0x1d3c77284770116))) (q (q (w 0x3814267892c80cf 0x1d7c64089eb0a92 0x19c37f8707130e 0x2c0aa803d0fce) (w 0x182c2d080a508ca 0x15ec2ae84790952 0x237431388d119b2 0x1ac46f88a710d2)) (q (w 0x378a01ec003004e 0x1ba466b84170dfe 0x2bac0034067867a 0x335c20b86ab19fa) (w 0x162003c50500ce 0x3b94774847708c6 0xc0be807280cf 0xccc06b80768117))))) (q (q (q (q (w 0x1f9c02f806700b2 0x13ec22f87c90116 0xf043ff8c1f08ca 0xf141e688b5000e) (w 0x237401e849504de 0x1ac46888df10d2 0x184c013800319b2 0x14c53c403d80ae)) (q (w 0x1c404e4057802a 0x2dc02b4071807a 0x1c6306807080af 0xb7c1b28099008d) (w 0x4402b81e50117 0x237c008c095006e 0x15ec2ae803d00e2 0x2d8a01ec003004e))) (q (q (w 0x56202bc003004e 0x1d6400180270c1e 0xa943a440718006 0x544004800b02ba) (w 0x33945d38c57083e 0x189c03984f300f6 0x8c23c803d1196 0x237c45384a9014a)) (q (w 0x2ffc013800300e2 0x2600180711182 0x22142848b250ec5 0x44a005c3c70262) (w 0x256c3b180d90d6a 0xa1c36f800b13d6 0x238c67d83250632 0x35da005c33d08ca)))) (q (q (q (w 0x2bac604803f01b2 0x240c3578a53020e 0x2e00586ff0e06 0x1f2401a804f1d3d) (w 0x1d944c4815f0ac6 0x5c015801308e2 0x10ac21b8239049a 0xeb467c8c57083e)) (q (w 0x124c77485b5174e 0x132c26a84cf0c82 0x33fc05b86271182 0x2c3ff853308f2) (w 0x1f9c46e84a9014a 0x336446888690012 0x229c01e88cb11be 0x4e013800300e2))) (q (q (w 0x1d8c35a8adf12b5 0x3364772801313d6 0x243f3886911a2 0x229c25480a508ca) (w 0x24b2009c02700e2 0x152426584cf014e 0x26c43af8e0513d6 0x2dc00987030e0e)) (q (w 0x2c3ff853319fe 0x11e425480a508ca 0x232c43488d119b2 0x229c00487e7007a) (w 0x2cc013807111be 0xe4085400980e2 0x14140038cd70d56 0x2e27a803a800f)))))) (q (q (q (q (q (w 0x1c2437c86b50e59 0x3c341a140138ec6 0x3ba41928a85002f 0x3b3422e86e5071a) (w 0xcec19a80130a92 0x2e26a80290016 0x1404774801700b1 0xa426a800b0a82)) (q (w 0x14fc79680088017 0x5e1378bfe8027 0xae42289d31a09 0x22d40048495002d) (w 0x1c446088690026 0x4446740098006 0x4e00180270aba 0x15c1b280990009))) (q (q (w 0xf400981e705be 0x4e0048095006e 0x22a00bc095008d 0x4c46f88cb03ce) (w 0xf40048037012a 0x14472b4009804e 0x18fc2478003004a 0x9c47980088027)) (q (w 0x2e005895a806b 0x119401080d7006a 0x12bc04088b90fd6 0x3364004802511c2) (w 0x184c01388d910da 0xc01388c5005a 0xe60128020806b 0x5f402280850029)))) (q (q (q (w 0x1dc03387e9001e 0xe404c808f1b96 0xf041e688d50a7e 0x13ec27c819d1002) (w 0x28f402d8cd9183e 0x117c3e586950392 0x3400088cd078a 0x24232886b0956)) (q (w 0x8c00587e8801f 0x12ac006800f01ae 0x119466c886b11aa 0x199c009400b8012) (w 0x2401a800b0c4e 0x1cec19d888c8017 0x1f7c1e283cd00be 0x227442f88af1162))) (q (q (w 0x29c425584af00ba 0x2466c80010016 0x3625580088017 0xc0068c550015) (w 0xe4022807c801b 0x72402487c500b6 0x1a5422f8a3d09f2 0x1fec1e28c1f146a)) (q (w 0x1194000853f1176 0x2a007c003025a 0x184c00740138c26 0x33640038009006a) (w 0x1f82003c00b001a 0xc007c8bb02d6 0x2c00480010026 0x4c01180068027))))) (q (q (q (q (w 0xc00589a3001a 0xc005800903d6 0x1c0168016800f 0x42ae8011004e) (w 0x1e00180070012 0xc0138b6311bd 0x1fc24789248013 0x6d2006c8dd0017)) (q (w 0x1e430180118132 0x21f2009c08900c6 0x243098003001a 0x1c43e80891182) (w 0x232004c0710006 0x24ac43f84ab017e 0x220400088770c32 0x184c01380070012))) (q (q (w 0xc003887310ea 0x2eb2006c009095e 0x23840108005091e 0x2401280071256) (w 0x23143098027005a 0x2a002c003004e 0xc0068009004a 0x18c0218012800f)) (q (w 0x24006866f004a 0x14c02180108017 0x19bc01280190042 0x227a008c009001a) (w 0x446188ad001e 0x2c00380090956 0x282005c003000a 0xe5c27b835f0392)))) (q (q (q (w 0x16c03480cf1ca2 0x35c2448a41010e 0xf14337855d0022 0x12ac4548001119a) (w 0x1c0048025001a 0x184c00284650006 0x1c00580a90016 0x12bc00480050c32)) (q (w 0x466940058012 0x22e446280610082 0xc002802710da 0x15c02588de800f) (w 0x9c0168007004e 0x22fc7388962800f 0x1c843838763033e 0x1ac435986b50daa))) (q (q (w 0xbf4662844d1176 0x1b46e0899d0e7e 0x26001800500c2 0xdec00d80911115) (w 0x186c3cb87871b9a 0x452005c0050006 0x2c42f814f003e 0x186c3cb87871b9a)) (q (w 0x9c0028cd90036 0x236400f80c88017 0x1401380611132 0xfec0b7400d8006) (w 0x14148801c801f 0xc0ac88c08023 0x37040024013804e 0x25540e58092802b))))))) (q (q (q (q (q (w 0x9c0028291160e 0x5c19d800e802f 0xc6419283c10052 0x1400a84650522) (w 0x1e1c3af8958801f 0x3c59887050e0e 0x234431384650522 0x237a00ac7e7000a)) (q (w 0x3601388b9001a 0x21a403080810029 0x2c45a88c111ba 0x33641bd8219001a) (w 0xad2005c003000a 0x36002800300c2 0x22ec4f7800f0fc5 0xa444ae8dc1115e))) (q (q (w 0x218a007c003000a 0x3c42f80158272 0x4006824100ba 0x2e0028cd90016) (w 0xc01380610149 0x1294002400d800a 0x22dc34588b4801f 0x3424a8055001e)) (q (w 0x22e403a88b6802f 0x7e43128a31001e 0x2c00b80010106 0x2e0028003004e) (w 0x52007c003015a 0x1466c80610012 0x186400081690006 0x366400c40098006)))) (q (q (q (w 0x13433f80650ca6 0x7e400480370106 0x18cc00780010aba 0xc002837b0016) (w 0xc13780308013 0x9c66980128017 0x4e3098012801f 0x6c0a7826f0239)) (q (w 0x3c50680270006 0x2c44580a2801f 0xc29f800f092a 0x762007c0130017) (w 0xcc3e44013804e 0xc1401587ff0fce 0x21a404f80b91196 0x1254009860d1182))) (q (q (w 0x1b410c800b001e 0xc002800906f6 0x240388a0c8017 0x237c4c588dc801f) (w 0x9c24a80550c1e 0x24007860d0027 0xdc0118010802b 0x3c00980150316)) (q (w 0x14004800b00da 0x2c25780088017 0xc3ac800c8013 0x24e407e88dc8017) (w 0xd84309802711be 0x230423288430ffe 0x2c43e88df116a 0xc0028009001a))))) (q (q (q (w 0xe24086400b804e 0xc035800b0012 0x2c0048c488017 0x3e0fc806e801b) (w 0x2c00084ab1156 0x9c0028003001a 0x1f6402e8c36801b 0xc005800910ea)) (q (w 0x7444cc802e8023 0x2c6c61b4013800a 0x2934008801309f2 0x21e443a888110b2) (w 0x24439800110ee 0xc002800d0016 0x1d461b400d804e 0x2c43a8881001a))) (q (w 0x2601380030012 0x2600484af0015 0x2c0048001001d 0x1a000c0050006) (w 0x58001095e 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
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
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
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
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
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
  intro h11 h12 h16 h28 h36 h44 h52 h56 h58 h59 h64 h81 h94 h106 h108 h123
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2743080 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3979,(R u1 Z9 1),(R u1 Z9 1)⟩,(R (R Z1013 u28 28) u52 52),(R u101 Z1896 101),(R u121 Z2940 121)⟩,⟨⟨Z286,Z4078,Z286,Z286⟩,Z1182,(R u121 Z2106 121),(R Z3315 u120 120)⟩,⟨(R Z559 u76 76),(R Z1444 u76 76),Z2387,Z3615⟩,⟨Z807,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z2616 u49 49) u52 52) u59 59),Z3826⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4015,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1044 21),(R u101 Z1938 101),(R u108 Z3097 108)⟩,⟨⟨Z344,Z4126,Z344,Z344⟩,Z1222,(R u108 Z2201 108),Z3388⟩,⟨Z656,Z1512,Z2415,Z3656⟩,⟨Z897,(R u37 (R u1 Z1666 1) 37),(R (R Z2694 u100 100) u120 120),Z3873⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4035,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u21 Z1081 21),(R u101 Z1985 101),(R (R Z3209 u94 94) u122 122)⟩,⟨⟨Z405,Z4145,Z405,Z405⟩,Z1317,(R u101 Z2316 101),Z3488⟩,⟨Z699,Z1561,Z2437,Z3722⟩,⟨(R Z931 u81 81),(R u36 Z1770 36),(R u56 Z2769 56),Z3908⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4057,(R u12 Z155 12),(R u12 Z155 12)⟩,(R u21 Z1140 21),(R u56 (R u36 Z2023 36) 56),(R Z3260 u123 123)⟩,⟨⟨(R u12 Z473 12),Z4167,(R u12 Z473 12),(R u12 Z473 12)⟩,(R Z1390 u123 123),(R u106 Z2362 106),Z3522⟩,⟨Z753,Z1589,Z2560,Z3763⟩,⟨Z968,(R u36 Z1822 36),Z2832,Z3953⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3985,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1019,Z1905,(R u121 Z2944 121)⟩,⟨⟨Z290,Z4086,Z290,Z290⟩,Z1193,(R u108 (R u106 Z2147 106) 108),Z3322⟩,⟨(R (R (R u12 (R Z589 u11 11) 12) u28 28) u44 44),(R u21 Z1449 21),Z2391,Z3619⟩,⟨Z817,Z1638,Z2630,Z3830⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4020,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 (R Z1059 u5 5) 21),Z1957,(R u121 Z3137 121)⟩,⟨⟨Z363,Z4131,Z363,Z363⟩,(R Z1232 u120 120),(R u108 (R u106 Z2250 106) 108),Z3417⟩,⟨(R Z669 u69 69),Z1516,Z2420,Z3663⟩,⟨Z907,(R u101 (R u65 Z1703 65) 101),(R u37 (R u21 Z2710 21) 37),Z3881⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4041,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1103 85),(R u101 Z1995 101),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R u65 Z437 65),Z4149,(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R Z1339 u94 94) u122 122),Z2325,Z3500⟩,⟨(R Z718 u94 94),Z1566,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3746⟩,⟨Z936,(R u36 Z1775 36),Z2798,Z3915⟩⟩,⟨⟨⟨(R u36 (R u12 Z159 12) 36),Z4062,(R u36 (R u12 Z159 12) 36),(R u36 (R u12 Z159 12) 36)⟩,(R u21 Z1144 21),(R u56 (R u36 Z2030 36) 56),Z3293⟩,⟨(R u106 Z495 106),Z1421,(R u106 Z2368 106),Z3563⟩,⟨Z757,Z1596,Z2579,Z3787⟩,⟨Z972,(R (R (R u36 Z1842 36) u44 44) u52 52),Z2852,Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3997,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1030,(R u37 Z1910 37),(R u58 (R u57 Z2950 57) 58)⟩,⟨⟨(R Z323 u5 5),Z4097,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u56 Z1200 56),(R u108 (R u106 Z2158 106) 108),Z3328⟩,⟨Z622,(R u85 Z1490 85),Z2399,Z3639⟩,⟨(R Z825 u76 76),Z1650,(R Z2642 u123 123),Z3858⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4026,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1066 85),(R u37 Z1961 37),Z3155⟩,⟨⟨Z392,Z4135,Z392,Z392⟩,(R u121 Z1274 121),(R u108 (R (R Z2274 u76 76) u100 100) 108),Z3436⟩,⟨Z681,Z1525,Z2426,Z3670⟩,⟨Z922,(R u36 Z1728 36),(R u101 (R u85 Z2745 85) 101),Z3886⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4045,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1109 85),(R u101 Z1999 101),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R u65 Z447 65),Z4156,(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R (R (R Z1364 u11 11) u25 25) u28 28) u59 59),Z2339,Z3508⟩,⟨(R Z722 u94 94),Z1580,(R u108 Z2472 108),Z3754⟩,⟨Z945,Z1808,Z2806,Z3941⟩⟩,⟨⟨⟨Z179,Z4069,Z179,Z179⟩,(R u85 Z1159 85),(R (R Z2058 u100 100) u120 120),Z3300⟩,⟨(R Z506 u76 76),Z1427,(R u106 Z2373 106),Z3572⟩,⟨Z771,Z1600,(R Z2588 u122 122),Z3816⟩,⟨(R Z983 u81 81),(R u37 Z1879 37),(R u56 Z2869 56),Z3964⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4005,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1038,(R u101 Z1934 101),Z3052⟩,⟨⟨Z334,Z4101,Z334,Z334⟩,Z1214,(R (R (R (R Z2193 u11 11) u41 41) u44 44) u59 59),Z3339⟩,⟨Z647,Z1503,Z2408,Z3651⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1655 u94 94),Z2675,Z3863⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4031,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1076,(R u37 Z1971 37),Z3198⟩,⟨⟨Z401,Z4140,Z401,Z401⟩,Z1288,(R (R Z2299 u41 41) u61 61),Z3452⟩,⟨Z691,Z1557,Z2430,Z3680⟩,⟨Z927,Z1757,(R u56 Z2765 56),Z3900⟩⟩,⟨⟨⟨Z139,Z4050,Z139,Z139⟩,(R u21 Z1130 21),(R u36 Z2016 36),Z3251⟩,⟨⟨(R u12 Z460 12),Z4160,(R u12 Z460 12),(R u12 Z460 12)⟩,Z1372,(R Z2354 u42 42),Z3515⟩,⟨(R (R Z747 u11 11) u16 16),Z1585,Z2485,Z3759⟩,⟨Z957,(R Z1813 u100 100),(R u56 Z2814 56),Z3946⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z4073,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,(R u85 Z1169 85),(R u121 (R u106 Z2093 106) 121),Z3309⟩,⟨Z555,Z1435,Z2382,Z3579⟩,⟨Z775,Z1604,(R Z2593 u122 122),Z3822⟩,⟨Z989,(R u101 Z1891 101),(R (R u56 Z2883 56) u64 64),Z3972⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3980,(R u1 Z10 1),(R u1 Z10 1)⟩,(R (R Z1014 u28 28) u52 52),(R u101 Z1898 101),(R u121 Z2941 121)⟩,⟨⟨Z287,Z4083,Z287,Z287⟩,Z1187,(R u121 Z2109 121),(R Z3316 u120 120)⟩,⟨(R Z560 u76 76),(R Z1445 u76 76),Z2388,Z3616⟩,⟨Z811,(R (R Z1630 u16 16) u64 64),(R (R (R Z2618 u49 49) u52 52) u59 59),Z3827⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4017,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1048 21),(R u101 Z1939 101),(R u108 Z3098 108)⟩,⟨⟨Z346,Z4127,Z346,Z346⟩,Z1225,(R u108 Z2205 108),Z3390⟩,⟨Z657,Z1513,Z2416,Z3658⟩,⟨Z898,(R u37 (R u1 Z1672 1) 37),(R (R Z2696 u100 100) u120 120),Z3874⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4036,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1083 21),(R u101 Z1986 101),(R (R Z3210 u94 94) u122 122)⟩,⟨⟨Z406,Z4146,Z406,Z406⟩,(R (R Z1336 u94 94) u122 122),(R u101 Z2317 101),Z3491⟩,⟨Z702,Z1562,(R (R Z2456 u44 44) u64 64),Z3724⟩,⟨(R Z932 u81 81),(R u36 Z1771 36),Z2778,Z3909⟩⟩,⟨⟨⟨(R u36 (R u12 Z156 12) 36),Z4058,(R u36 (R u12 Z156 12) 36),(R u36 (R u12 Z156 12) 36)⟩,(R u21 Z1141 21),(R u56 Z2025 56),(R Z3262 u123 123)⟩,⟨(R Z484 u42 42),(R Z1391 u123 123),Z2365,Z3524⟩,⟨Z754,Z1591,(R (R Z2564 u49 49) u52 52),Z3764⟩,⟨Z969,(R u36 Z1831 36),Z2849,Z3954⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3987,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1020,(R u37 Z1906 37),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z293,Z4088,Z293,Z293⟩,(R u56 Z1195 56),(R u106 Z2152 106),Z3323⟩,⟨(R (R (R (R u12 (R Z590 u11 11) 12) u16 16) u28 28) u44 44),(R u85 Z1484 85),Z2392,Z3620⟩,⟨Z818,Z1639,Z2636,Z3831⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4021,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1060 85),Z1958,(R u121 Z3138 121)⟩,⟨⟨(R Z378 u16 16),Z4132,(R Z378 u16 16),(R Z378 u16 16)⟩,(R u121 Z1265 121),(R u108 (R u106 Z2252 106) 108),Z3432⟩,⟨(R Z670 u69 69),Z1517,Z2421,Z3665⟩,⟨Z908,(R u101 (R u65 Z1704 65) 101),(R u37 (R u21 Z2716 21) 37),Z3883⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4042,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1105 85),(R u101 Z1996 101),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u65 Z441 65),Z4151,(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R Z1340 u94 94) u122 122),Z2329,Z3501⟩,⟨Z719,Z1569,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3747⟩,⟨Z941,Z1782,Z2799,Z3916⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4063,(R u36 Z160 36),(R u36 Z160 36)⟩,(R u85 Z1156 85),(R u56 Z2031 56),Z3294⟩,⟨(R u106 Z503 106),Z1422,Z2369,Z3564⟩,⟨Z762,Z1597,Z2580,Z3789⟩,⟨Z980,(R (R (R u36 Z1843 36) u44 44) u52 52),(R Z2855 u120 120),Z3960⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3999,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1031,(R u37 Z1911 37),(R u58 (R u57 Z2951 57) 58)⟩,⟨⟨(R Z326 u5 5),Z4098,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u56 Z1201 56),(R (R u106 Z2168 106) u122 122),Z3333⟩,⟨Z625,(R u85 Z1493 85),Z2400,Z3641⟩,⟨(R Z826 u76 76),Z1651,(R Z2644 u123 123),Z3860⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4027,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1068 85),(R u37 Z1962 37),Z3158⟩,⟨⟨Z395,Z4136,Z395,Z395⟩,(R u121 Z1277 121),Z2276,Z3437⟩,⟨Z688,Z1553,Z2427,Z3672⟩,⟨Z923,(R Z1737 u42 42),(R u101 (R u85 Z2746 85) 101),Z3896⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4047,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1112 85),(R u101 Z2000 101),Z3241⟩,⟨⟨(R u65 Z449 65),Z4157,(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R (R (R Z1365 u11 11) u25 25) u28 28) u59 59),Z2343,Z3510⟩,⟨(R Z723 u94 94),Z1582,(R u108 Z2474 108),Z3755⟩,⟨Z946,Z1809,(R u56 Z2811 56),Z3943⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4070,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,(R u85 Z1166 85),(R (R Z2060 u100 100) u120 120),Z3302⟩,⟨Z550,Z1429,(R u106 Z2374 106),Z3575⟩,⟨Z772,Z1601,(R Z2589 u122 122),Z3817⟩,⟨(R Z985 u81 81),(R u37 (R Z1888 u5 5) 37),(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3965⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4006,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1039,(R u101 Z1935 101),(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64)⟩,⟨⟨Z335,Z4102,Z335,Z335⟩,Z1216,(R (R (R (R Z2194 u11 11) u41 41) u44 44) u59 59),Z3341⟩,⟨Z648,Z1504,Z2411,Z3652⟩,⟨Z883,(R Z1656 u94 94),Z2677,Z3864⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4032,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1077 21),(R u37 Z1972 37),(R Z3205 u122 122)⟩,⟨⟨Z402,Z4141,Z402,Z402⟩,Z1305,(R u101 Z2304 101),Z3458⟩,⟨(R Z692 u16 16),Z1558,Z2432,Z3716⟩,⟨Z928,(R u106 Z1758 106),(R u56 Z2766 56),Z3901⟩⟩,⟨⟨⟨Z141,Z4052,Z141,Z141⟩,(R u21 Z1131 21),(R u56 (R u36 Z2017 36) 56),Z3252⟩,⟨⟨(R u12 Z462 12),Z4161,(R u12 Z462 12),(R u12 Z462 12)⟩,Z1373,(R u106 Z2356 106),Z3517⟩,⟨(R (R Z749 u11 11) u16 16),Z1586,(R u121 Z2516 121),Z3760⟩,⟨Z959,(R Z1814 u100 100),(R u56 Z2815 56),Z3948⟩⟩,⟨⟨⟨(R Z268 u5 5),Z4074,(R Z268 u5 5),(R Z268 u5 5)⟩,(R u85 Z1170 85),(R u121 (R u106 Z2096 106) 121),(R Z3311 u120 120)⟩,⟨Z556,Z1438,Z2383,Z3602⟩,⟨Z776,Z1606,Z2594,Z3823⟩,⟨Z995,(R u101 Z1892 101),(R (R u56 (R Z2884 u52 52) 56) u64 64),Z3973⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3981,(R u1 Z15 1),(R u1 Z15 1)⟩,(R (R Z1015 u28 28) u52 52),(R u101 Z1901 101),(R u121 Z2942 121)⟩,⟨⟨Z288,Z4084,Z288,Z288⟩,(R u56 Z1189 56),(R u108 (R u106 Z2144 106) 108),Z3319⟩,⟨(R (R (R u12 (R Z587 u11 11) 12) u16 16) u44 44),(R Z1446 u76 76),Z2389,Z3617⟩,⟨Z812,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R Z2619 u52 52) u59 59),Z3828⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4018,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1049 21),(R u101 Z1940 101),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R Z352 u69 69),Z4128,(R Z352 u69 69),(R Z352 u69 69)⟩,(R Z1230 u120 120),Z2214,Z3395⟩,⟨(R Z666 u69 69),Z1514,Z2417,Z3660⟩,⟨Z904,(R u101 (R u65 Z1692 65) 101),(R (R Z2698 u100 100) u120 120),Z3875⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4037,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1085 21),(R u101 Z1987 101),Z3211⟩,⟨⟨(R u1 Z411 1),Z4147,(R u1 Z411 1),(R u1 Z411 1)⟩,(R (R Z1337 u94 94) u122 122),(R u101 Z2320 101),Z3495⟩,⟨Z706,Z1563,(R (R Z2457 u16 16) u44 44),Z3733⟩,⟨(R Z933 u81 81),(R u36 Z1773 36),Z2796,Z3910⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4059,(R u36 Z157 36),(R u36 Z157 36)⟩,(R u21 Z1142 21),(R u56 (R u36 Z2028 36) 56),(R Z3263 u123 123)⟩,⟨Z491,(R Z1392 u123 123),(R u106 Z2366 106),Z3525⟩,⟨Z755,Z1592,Z2573,Z3776⟩,⟨Z970,(R (R (R u36 Z1839 36) u44 44) u52 52),Z2850,Z3955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3989,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1023,(R u37 Z1907 37),(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨(R Z296 u69 69),Z4089,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u56 Z1197 56),(R u108 (R u106 Z2154 106) 108),Z3325⟩,⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R u85 Z1487 85),Z2394,Z3632⟩,⟨Z819,Z1641,Z2639,Z3832⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4024,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1062 85),(R u37 Z1959 37),(R u121 Z3143 121)⟩,⟨⟨(R Z379 u16 16),Z4133,(R Z379 u16 16),(R Z379 u16 16)⟩,(R u121 Z1268 121),(R u108 Z2255 108),Z3433⟩,⟨Z671,Z1519,Z2424,Z3666⟩,⟨Z920,Z1712,(R u101 (R u85 Z2736 85) 101),Z3884⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4043,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1106 85),(R u101 Z1997 101),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R u65 Z443 65),Z4152,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1341,Z2332,Z3505⟩,⟨(R Z720 u94 94),Z1571,(R u108 Z2467 108),Z3749⟩,⟨Z943,Z1785,(R Z2802 u120 120),Z3917⟩⟩,⟨⟨⟨(R u36 (R u12 Z161 12) 36),Z4064,(R u36 (R u12 Z161 12) 36),(R u36 (R u12 Z161 12) 36)⟩,(R u85 Z1157 85),Z2046,Z3296⟩,⟨(R u106 Z504 106),Z1424,Z2371,Z3569⟩,⟨Z763,Z1598,Z2583,Z3791⟩,⟨Z981,(R (R (R u36 Z1844 36) u44 44) u52 52),(R Z2856 u120 120),Z3961⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4001,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z1036,(R u37 Z1913 37),(R u58 (R u57 Z2953 57) 58)⟩,⟨⟨Z331,Z4099,Z331,Z331⟩,(R u56 Z1202 56),Z2170,Z3335⟩,⟨(R Z643 u5 5),(R Z1496 u94 94),Z2401,Z3645⟩,⟨(R Z829 u76 76),(R Z1653 u94 94),(R Z2645 u123 123),Z3861⟩⟩,⟨⟨⟨Z87,Z4028,Z87,Z87⟩,(R u85 Z1073 85),(R u37 Z1969 37),Z3178⟩,⟨⟨Z396,Z4138,Z396,Z396⟩,(R u121 Z1280 121),(R u37 Z2278 37),Z3439⟩,⟨Z689,Z1554,Z2428,Z3675⟩,⟨Z924,(R u106 Z1755 106),Z2753,Z3897⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4048,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1128 u94 94),Z2009,Z3245⟩,⟨⟨Z455,Z4158,Z455,Z455⟩,(R (R (R Z1366 u11 11) u28 28) u59 59),Z2344,Z3512⟩,⟨Z724,Z1583,(R u108 Z2478 108),Z3756⟩,⟨Z954,Z1810,(R u56 Z2812 56),Z3944⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z4071,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,(R u85 Z1167 85),(R (R Z2062 u100 100) u120 120),Z3303⟩,⟨Z551,Z1431,Z2375,Z3577⟩,⟨Z773,Z1602,(R Z2591 u122 122),Z3818⟩,⟨(R Z986 u81 81),(R u101 Z1889 101),(R (R u56 (R Z2881 u52 52) 56) u64 64),Z3966⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4011,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1040,(R u101 Z1936 101),(R u108 Z3095 108)⟩,⟨⟨Z336,Z4124,Z336,Z336⟩,Z1219,(R (R (R Z2195 u11 11) u44 44) u59 59),Z3378⟩,⟨Z651,Z1506,Z2412,Z3653⟩,⟨Z894,Z1657,Z2682,Z3866⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4033,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1078 21),(R u37 Z1974 37),(R (R Z3206 u94 94) u122 122)⟩,⟨⟨Z403,Z4142,Z403,Z403⟩,(R (R Z1309 u25 25) u28 28),(R u101 Z2310 101),Z3465⟩,⟨(R Z697 u16 16),Z1559,Z2434,Z3719⟩,⟨Z929,(R Z1761 u100 100),(R u56 Z2767 56),Z3902⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4055,(R u12 Z149 12),(R u12 Z149 12)⟩,(R u21 Z1132 21),(R u56 Z2019 56),(R Z3258 u123 123)⟩,⟨⟨(R u12 Z470 12),Z4165,(R u12 Z470 12),(R u12 Z470 12)⟩,Z1375,Z2358,Z3519⟩,⟨Z751,Z1587,(R Z2537 u81 81),Z3761⟩,⟨Z962,(R Z1815 u100 100),Z2824,Z3951⟩⟩,⟨⟨⟨Z284,Z4076,Z284,Z284⟩,(R u85 Z1171 85),(R u121 (R u106 Z2100 106) 121),(R Z3312 u120 120)⟩,⟨Z557,(R Z1441 u76 76),Z2385,Z3613⟩,⟨Z805,Z1608,Z2613,Z3824⟩,⟨(R Z1010 u28 28),(R u101 Z1894 101),(R (R u56 (R Z2885 u52 52) 56) u64 64),Z3974⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3983,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1017,(R u101 (R Z1904 u69 69) 101),(R u121 Z2943 121)⟩,⟨⟨Z289,Z4085,Z289,Z289⟩,(R u56 Z1191 56),(R u108 (R u106 Z2145 106) 108),Z3321⟩,⟨(R (R (R (R u12 (R Z588 u11 11) 12) u16 16) u28 28) u44 44),Z1447,Z2390,Z3618⟩,⟨Z813,(R (R (R Z1632 u16 16) u28 28) u64 64),Z2627,Z3829⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4019,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1053 21),(R u101 Z1941 101),(R u121 Z3132 121)⟩,⟨⟨Z353,Z4130,Z353,Z353⟩,(R Z1231 u120 120),(R Z2222 u123 123),Z3399⟩,⟨(R Z668 u69 69),Z1515,Z2418,Z3661⟩,⟨Z906,(R u101 (R u65 Z1698 65) 101),(R (R Z2699 u100 100) u120 120),Z3880⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4040,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1102,(R u101 Z1988 101),Z3231⟩,⟨⟨(R u65 Z434 65),Z4148,(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1338 u122 122),(R u101 Z2322 101),Z3496⟩,⟨Z708,Z1565,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3742⟩,⟨(R Z934 u81 81),(R u36 Z1774 36),Z2797,Z3911⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4060,(R u12 Z158 12),(R u12 Z158 12)⟩,(R u21 Z1143 21),(R u36 Z2029 36),Z3291⟩,⟨(R u106 Z492 106),(R Z1393 u123 123),(R u106 Z2367 106),Z3528⟩,⟨Z756,Z1595,Z2577,Z3784⟩,⟨Z971,(R (R u36 Z1840 36) u44 44),Z2851,Z3958⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3990,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1028,(R u37 Z1909 37),(R u58 (R u57 Z2948 57) 58)⟩,⟨⟨(R Z298 u69 69),Z4090,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1199,(R u108 (R u106 Z2156 106) 108),Z3327⟩,⟨Z618,(R u85 Z1488 85),Z2395,Z3635⟩,⟨Z823,Z1642,(R Z2641 u123 123),Z3854⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4025,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1064 85),(R u37 Z1960 37),(R u121 Z3144 121)⟩,⟨⟨Z391,Z4134,Z391,Z391⟩,(R u121 Z1271 121),(R u108 (R u106 Z2261 106) 108),Z3434⟩,⟨Z676,Z1520,Z2425,Z3668⟩,⟨Z921,(R u36 Z1724 36),(R u101 (R u85 Z2742 85) 101),Z3885⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4044,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1108 85),(R u101 Z1998 101),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u65 Z446 65),Z4153,(R u65 Z446 65),(R u65 Z446 65)⟩,(R (R (R Z1363 u25 25) u28 28) u59 59),Z2333,Z3506⟩,⟨(R Z721 u94 94),Z1572,(R u108 Z2468 108),Z3752⟩,⟨Z944,Z1791,(R Z2803 u120 120),Z3940⟩⟩,⟨⟨⟨Z173,Z4066,Z173,Z173⟩,(R u85 Z1158 85),Z2052,Z3297⟩,⟨(R u106 Z505 106),Z1425,(R u106 Z2372 106),Z3570⟩,⟨Z767,Z1599,Z2586,Z3792⟩,⟨Z982,(R u37 Z1873 37),(R u56 Z2863 56),Z3963⟩⟩⟩,⟨⟨⟨⟨Z35,Z4003,Z35,Z35⟩,Z1037,Z1931,(R u58 (R u57 Z2955 57) 58)⟩,⟨⟨Z333,Z4100,Z333,Z333⟩,Z1213,(R (R (R Z2191 u41 41) u44 44) u59 59),Z3337⟩,⟨Z645,Z1501,Z2406,Z3649⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1654 u94 94),(R Z2646 u123 123),Z3862⟩⟩,⟨⟨⟨Z88,Z4029,Z88,Z88⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u37 Z1970 37),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z400,Z4139,Z400,Z400⟩,(R Z1282 u81 81),(R u37 Z2285 37),Z3446⟩,⟨Z690,Z1556,Z2429,Z3677⟩,⟨Z925,(R u106 Z1756 106),(R u56 Z2764 56),Z3898⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4049,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1129,Z2011,Z3246⟩,⟨⟨Z459,Z4159,Z459,Z459⟩,(R (R (R Z1367 u11 11) u25 25) u59 59),Z2345,Z3514⟩,⟨(R (R Z746 u11 11) u16 16),Z1584,(R u108 Z2480 108),Z3758⟩,⟨Z956,Z1811,(R u56 Z2813 56),Z3945⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z4072,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,(R u85 Z1168 85),(R (R Z2063 u100 100) u120 120),Z3306⟩,⟨Z554,Z1433,Z2379,Z3578⟩,⟨Z774,Z1603,(R Z2592 u122 122),Z3820⟩,⟨(R Z988 u81 81),(R u101 Z1890 101),(R u56 (R Z2882 u52 52) 56),Z3971⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4013,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1041,(R u101 Z1937 101),Z3096⟩,⟨⟨Z343,Z4125,Z343,Z343⟩,Z1220,(R (R (R Z2196 u11 11) u41 41) u59 59),Z3384⟩,⟨Z654,Z1511,Z2414,Z3654⟩,⟨Z896,(R Z1658 u94 94),Z2688,Z3868⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4034,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u21 Z1080 21),Z1983,(R (R Z3207 u94 94) u122 122)⟩,⟨⟨Z404,Z4143,Z404,Z404⟩,Z1316,(R u101 Z2311 101),Z3467⟩,⟨Z698,Z1560,Z2435,Z3721⟩,⟨(R Z930 u81 81),Z1765,(R u56 Z2768 56),Z3903⟩⟩,⟨⟨⟨(R u36 (R u12 Z150 12) 36),Z4056,(R u36 (R u12 Z150 12) 36),(R u36 (R u12 Z150 12) 36)⟩,(R u21 Z1133 21),(R u36 Z2022 36),(R Z3259 u123 123)⟩,⟨⟨(R u12 Z471 12),Z4166,(R u12 Z471 12),(R u12 Z471 12)⟩,(R Z1389 u123 123),(R u106 Z2361 106),Z3521⟩,⟨Z752,Z1588,Z2541,Z3762⟩,⟨Z967,(R u36 Z1819 36),Z2826,Z3952⟩⟩,⟨⟨⟨Z285,Z4077,Z285,Z285⟩,Z1180,(R u121 Z2102 121),(R Z3314 u120 120)⟩,⟨Z558,(R Z1443 u76 76),Z2386,Z3614⟩,⟨Z806,(R (R Z1628 u28 28) u64 64),(R (R (R Z2615 u49 49) u52 52) u59 59),Z3825⟩,⟨(R (R Z1011 u28 28) u52 52),(R u101 Z1895 101),(R u121 Z2939 121),Z3978⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
