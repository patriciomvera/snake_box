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
private def s2743080 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 15772336214) (lf 155655) (lf 155655)) (lf 15906250925) (lf 663569) (lf 3260675)) (node (lf 96216999387271) (lf 105015777091735) (lf 139103053652125) (lf 3375433)) (node (lf 981886983952629915) (lf 106115691405495) (lf 61029808136231) (lf 3506559)) (node (lf 1026915284316102788) (lf 1477224662940811272) (lf 2056403) (lf 11274838056))) (node (node (node (lf 4630814725) (lf 139653278580836) (lf 4630814725) (lf 4630814725)) (lf 12819226791) (lf 1613973) (lf 3473689)) (node (lf 1812111379) (lf 136901614280873) (lf 69825364418591) (lf 3539287)) (node (lf 1288081174635470862) (lf 7084410014100092207262) (lf 128108608659625) (lf 86871887822876)) (node (lf 127004935774343) (lf 1053962173398220994) (lf 16712016057) (lf 123157382692916))) (node (node (lf 9597689991) (lf 4362477585) (lf 2040033) (lf 3457321)) (node (lf 99516339626131) (lf 16980123835) (lf 9371954918371161194702) (lf 3457383)) (node (lf 123705863954589) (lf 565315) (lf 7315693645) (lf 10603487262)) (node (lf 101716705222823) (lf 15906480269) (lf 2089087) (lf 136351656640566))) (node (node (lf 2751602697) (lf 12550824083) (lf 53332555702301) (lf 3506487)) (node (lf 963857191810515078) (lf 1135012671697289372) (lf 17248821409) (lf 3252619)) (node (lf 55528894308389) (lf 5839118407) (lf 8523735087) (lf 12214255651)) (node (lf 385059) (lf 14966972615) (lf 141304359002337) (lf 15033983072)))) (node (node (node (node (lf 1204357) (lf 125359358771296) (lf 1204357) (lf 1204357)) (lf 1417357) (lf 123159329751244) (lf 3416479)) (node (lf 96217938911367) (lf 855785096552530070) (lf 69825498701915) (lf 3539273)) (node (lf 51129237020685) (lf 106115691372703) (lf 1612349146650951718) (lf 9663963152)) (node (lf 30239724216359) (lf 647245) (lf 1728691) (lf 125355600674856))) (node (node (node (lf 13221568645) (lf 138553901154406) (lf 13221568645) (lf 13221568645)) (lf 16040583343) (lf 22952001623) (lf 3522845)) (node (lf 12013723795) (lf 1116998273120764072) (lf 123710025195679) (lf 3211615)) (node (lf 122606218076311) (lf 21475369022) (lf 128108541542568) (lf 100066027552796)) (node (lf 127005875298439) (lf 5436448781) (lf 16980598971) (lf 15772057652))) (node (node (lf 13355835527) (lf 106114751766697) (lf 6241869851) (lf 3195179)) (node (lf 10537312389) (lf 12953493677) (lf 1843297) (lf 3342701)) (node (lf 106113677893777) (lf 1728707) (lf 7315497005) (lf 105563719991326)) (node (lf 128105521160357) (lf 6376005711) (lf 210015244501054) (lf 117660629778496))) (node (node (lf 79174032212100) (lf 12148170917) (lf 15101305051) (lf 3408193)) (node (lf 18790645768) (lf 35738356244511) (lf 1876069) (lf 3473785)) (node (lf 88255274414894044026257412) (lf 6912794631) (lf 131407143362735) (lf 14362001443)) (node (lf 1925293) (lf 14966972559) (lf 141304358772929) (lf 1925187)))) (node (node (node (node (lf 1597587) (lf 136354475212896) (lf 1597587) (lf 1597587)) (lf 3288719399) (lf 1728659) (lf 3547567)) (node (lf 97316511015053) (lf 106115288719541) (lf 53332690001951) (lf 3260747)) (node (lf 88521223397517) (lf 140200686117023) (lf 127008828350631) (lf 117657408552976)) (node (lf 56628540137479) (lf 1679555) (lf 991285) (lf 136350717116456))) (node (node (node (lf 13221798021) (lf 16912449643) (lf 13221798021) (lf 13221798021)) (lf 35737416622121) (lf 14967038151) (lf 3227941)) (node (lf 7748434236364146507923) (lf 1532059) (lf 140202833862815) (lf 3375457)) (node (lf 7010483411371519295630) (lf 12953575609) (lf 893035) (lf 123155772080156)) (node (lf 1035927981531652230) (lf 14027432133) (lf 2072701) (lf 105565330604086))) (node (node (lf 7305658333200028598407) (lf 797232803100295312) (lf 14967070875) (lf 3391789)) (node (lf 100615985488019) (lf 16980123821) (lf 193520556818524) (lf 3285391)) (node (lf 1008894837821505680) (lf 6778560517) (lf 130307497500845) (lf 126454441230366)) (node (lf 6789194545579406164104) (lf 5302181903) (lf 141304358887615) (lf 12885778496))) (node (node (lf 112709673787525) (lf 828761849185206420) (lf 139103053766813) (lf 3522881)) (node (lf 87421711769747) (lf 69823350956087) (lf 128108474179749) (lf 3219847)) (node (lf 99517145063557) (lf 127008023109831) (lf 7449976881) (lf 876579)) (node (lf 128655344124076) (lf 6510223439) (lf 141303956119745) (lf 16912449603)))) (node (node (node (node (lf 1409359877) (lf 15301697636) (lf 1409359877) (lf 1409359877)) (lf 7449468967) (lf 1810643) (lf 3277077)) (node (lf 7674638256168252850316) (lf 136902151184567) (lf 69825364451415) (lf 3359063)) (node (lf 10537312397) (lf 105015642808479) (lf 1044962122311188646) (lf 9664552976)) (node (lf 96218610196615) (lf 1794255) (lf 2039929) (lf 105565196386356))) (node (node (node (lf 2617319431) (lf 138555109113976) (lf 2617319431) (lf 2617319431)) (lf 3288703017) (lf 999917328870719638) (lf 3309863)) (node (lf 1946329093) (lf 12550824091) (lf 140202699579599) (lf 3490145)) (node (lf 8191210140627843072142) (lf 12953526449) (lf 1925347) (lf 15771861020)) (node (lf 1333091880732508168) (lf 15906480325) (lf 141304224653533) (lf 125356540198966))) (node (node (lf 73733) (lf 12550840499) (lf 68725987057755) (lf 3522869)) (node (lf 118208171532423) (lf 16980025501) (lf 17248821471) (lf 3457393)) (node (lf 319523) (lf 125907840311429) (lf 8523735143) (lf 138549069316126)) (node (lf 8560118009301034123400) (lf 14027448519) (lf 1153061709118423230) (lf 139650862661696))) (node (node (lf 774704907479523460) (lf 20804198438) (lf 123709890863261) (lf 3293509)) (node (lf 120409073885339) (lf 34638576148511) (lf 1044961022799544484) (lf 3359103)) (node (lf 125905692565637) (lf 963883583311200390) (lf 1657385143260282928) (lf 17046683683)) (node (lf 11068532859376786243596) (lf 663629) (lf 1157563659344150720) (lf 123159664394326))))) (node (node (node (node (node (lf 286727) (lf 136353804124246) (lf 286727) (lf 286727)) (lf 1417381) (lf 6510223377) (lf 3293443)) (node (lf 113809185431687) (lf 101717107859607) (lf 9298167940976811278492) (lf 3424585)) (node (lf 981886983818403986) (lf 106115691405471) (lf 196819964190790) (lf 3539327)) (node (lf 1026919682362613892) (lf 180324605132808) (lf 2056371) (lf 13087604776))) (node (node (node (lf 9463472261) (lf 15435915366) (lf 9463472261) (lf 9463472261)) (lf 11745419407) (lf 120960373522580) (lf 3490073)) (node (lf 10134659219) (lf 136902151184553) (lf 105785658228184424664121374) (lf 3178845)) (node (lf 88521357615247) (lf 9371810785588751483038) (lf 136904835915945) (lf 10469269532)) (node (lf 100617059360903) (lf 1679437) (lf 140754200363192) (lf 125356405981236))) (node (node (lf 10134560903) (lf 106114751783081) (lf 16644833494) (lf 3506473)) (node (lf 10537312403) (lf 12550840477) (lf 8265145767599913156766) (lf 3506535)) (node (lf 106113677910161) (lf 581699) (lf 7315693613) (lf 92369580261406)) (node (lf 101716168335497) (lf 8707854109071898083468) (lf 69826438225983) (lf 138550679928886))) (node (node (lf 335881) (lf 837769598330101906) (lf 68725987057693) (lf 3522871)) (node (lf 963870385950048390) (lf 1135009372759752860) (lf 9445746397716005126304) (lf 3375481)) (node (lf 55528894341157) (lf 6912860231) (lf 110621361574202983892762670) (lf 12885426211)) (node (lf 10994736881380318609442) (lf 16040714439) (lf 141304359002305) (lf 15302418532)))) (node (node (node (node (lf 1597573) (lf 126458870415456) (lf 1597573) (lf 1597573)) (lf 1941677) (lf 114912791199888) (lf 3449251)) (node (lf 113811198828687) (lf 828762948696850582) (lf 53332690034719) (lf 3162443)) (node (lf 1279038238836817932) (lf 140200686117047) (lf 131407277777095) (lf 92368640737296)) (node (lf 56628540153895) (lf 745551) (lf 137454121795762) (lf 126455112319016))) (node (node (node (lf 11074117765) (lf 139653412798566) (lf 11074117765) (lf 11074117765)) (lf 16040452239) (lf 22951944262) (lf 3490079)) (node (lf 14161207443) (lf 1531963) (lf 140202833862871) (lf 3277151)) (node (lf 105014031999119) (lf 175926223028272) (lf 136355080093864) (lf 105563585773596)) (node (lf 819750800968704134) (lf 6241755205) (lf 17114816731) (lf 136351522422836))) (node (node (lf 11208417415) (lf 97318390276241) (lf 14967087323) (lf 3244331)) (node (lf 12147990677) (lf 12953493661) (lf 53332690051153) (lf 3162479)) (node (lf 123705863938193) (lf 1859779) (lf 110016824868412175078228012) (lf 117658348077086)) (node (lf 128104447385737) (lf 7449747535) (lf 1720444884026638398) (lf 123158187999296))) (node (node (lf 92368171745412) (lf 12416622757) (lf 139103322218715) (lf 3440961)) (node (lf 2293768) (lf 69823350956091) (lf 59930162274341) (lf 3506553)) (node (lf 99517413531813) (lf 56630687948871) (lf 140203773255855) (lf 15033172003)) (node (lf 1532079) (lf 16040714383) (lf 141304224751841) (lf 1925315)))) (node (node (node (node (lf 106662426886276) (lf 138553498501216) (lf 106662426886276) (lf 106662426886276)) (lf 4228259887) (lf 14698602707) (lf 3383707)) (node (lf 6493974569610265067656) (lf 101717107974313) (lf 69825498701903) (lf 3293515)) (node (lf 10537361557) (lf 105015911309471) (lf 131407143297191) (lf 123154966773776)) (node (lf 88858040197222780681601030) (lf 1794253) (lf 1024101) (lf 138549740404776))) (node (node (node (lf 7231862348606289805445) (lf 16913358972) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 3288719401) (lf 14967038103) (lf 3309861)) (node (lf 1220629) (lf 2056379) (lf 140202699612375) (lf 3408225)) (node (lf 8191075032088930599054) (lf 12953575601) (lf 909419) (lf 125354795368476)) (node (lf 1384489) (lf 14832771277) (lf 208915598770268) (lf 13087719478))) (node (node (lf 1122313) (lf 864788446912512144) (lf 16846119067) (lf 3375413)) (node (lf 118208171532435) (lf 16980123805) (lf 193520556818512) (lf 3309935)) (node (lf 1008911880453079196) (lf 11953940561512599404548) (lf 1067481769849749676) (lf 10604077086)) (node (lf 8560118009301034123428) (lf 7449862223) (lf 140204578824415) (lf 15772155968))) (node (node (lf 95118293082253) (lf 1499191) (lf 15101305037) (lf 3547567)) (node (lf 102815008792731) (lf 35738356146207) (lf 130307497435301) (lf 3375485)) (node (lf 125906229469349) (lf 118211393151111) (lf 202317522370640) (lf 1925155)) (node (lf 3288703013) (lf 663631) (lf 1157564759124410560) (lf 16913031292)))) (node (node (node (node (lf 4630585349) (lf 15772450916) (lf 4630585349) (lf 4630585349)) (lf 11879702695) (lf 1728709) (lf 3375385)) (node (lf 7674638256168252850312) (lf 136901614297257) (lf 52232909938719) (lf 3424599)) (node (lf 8117288054694580748428) (lf 140200551833775) (lf 1071984270166769830) (lf 136349106503696)) (node (lf 127005338443943) (lf 1925327) (lf 3080313) (lf 12080144436))) (node (node (node (lf 4764803079) (lf 139654620758136) (lf 4764803079) (lf 4764803079)) (lf 4362477613) (lf 1843415) (lf 3326247)) (node (lf 3557007381) (lf 16845856923) (lf 122609976598687) (lf 3514795)) (node (lf 8191210140077751713934) (lf 17248559281) (lf 2056427) (lf 136349911810076)) (node (lf 1333091880732491784) (lf 13758931085) (lf 17249050861) (lf 126456051843126))) (node (node (lf 2751537157) (lf 12148170899) (lf 53332555816989) (lf 3359031)) (node (lf 118209782210711) (lf 16979959965) (lf 141302345490641) (lf 3482023)) (node (lf 1351717) (lf 15369543813) (lf 7449927759) (lf 139648580960286)) (node (lf 8560118009301034107016) (lf 14966989007) (lf 1153061708313116862) (lf 14362001475))) (node (node (lf 918828892453707908) (lf 170428463505446) (lf 16980353229) (lf 3227975)) (node (lf 120407194820755) (lf 69823216705591) (lf 1062975421309026468) (lf 3383707)) (node (lf 125906229436549) (lf 1035941177349128326) (lf 202317522141232) (lf 98967321215016)) (node (lf 11879686309) (lf 6510223437) (lf 3195139) (lf 125358687682646))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 138552827412566) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11611185293) (lf 123709085573265) (lf 3326211)) (node (lf 96217938927759) (lf 105015642742935) (lf 1826911) (lf 3457353)) (node (lf 981886983952621714) (lf 140200686117051) (lf 196819964190758) (lf 85771570872336)) (node (lf 1026919682631049348) (lf 180325276237832) (lf 1859795) (lf 117659019165736))) (node (node (node (lf 10000343173) (lf 15772467302) (lf 10000343173) (lf 10000343173)) (lf 16040452263) (lf 1761367) (lf 3522841)) (node (lf 12013707411) (lf 1116998273120780468) (lf 105785658223678075989245982) (lf 3277149)) (node (lf 122606352326807) (lf 1581121) (lf 136904835899561) (lf 92369446043676)) (node (lf 127005875364007) (lf 5436448837) (lf 17114833147) (lf 126455917625396))) (node (node (lf 11208302727) (lf 97318524493969) (lf 1794139) (lf 3522857)) (node (lf 12147925139) (lf 16980074677) (lf 9371954918371161129118) (lf 3539303)) (node (lf 123705863954577) (lf 1614019) (lf 8389501005) (lf 98966650126366)) (node (lf 128104984289445) (lf 1695823) (lf 210015244632158) (lf 139650191573046))) (node (node (lf 92918464454791) (lf 1482805) (lf 12839366271999406604316) (lf 3350935)) (node (lf 18790645768) (lf 1564735) (lf 15504023779) (lf 3424633)) (node (lf 88255274378863047984037892) (lf 6912925767) (lf 140203773452495) (lf 548899)) (node (lf 1433773) (lf 13893165199) (lf 141304358969569) (lf 15435874371)))) (node (node (node (node (lf 1204359) (lf 15033262176) (lf 1204359) (lf 1204359)) (lf 15906218125) (lf 1761491) (lf 3482023)) (node (lf 927837191354310790) (lf 855785096552431766) (lf 53332690001999) (lf 3195211)) (node (lf 1279072873654419468) (lf 106115691307167) (lf 131407277777063) (lf 98965710602256)) (node (lf 56627600613383) (lf 12175328519692063703106) (lf 1024121) (lf 11275165736))) (node (node (node (lf 13221601413) (lf 16643981419) (lf 13221601413) (lf 13221601413)) (lf 8781505959783715618958) (lf 188022797295686) (lf 3522847)) (node (lf 12013756563) (lf 1564859) (lf 140202833862863) (lf 3293535)) (node (lf 122606218043535) (lf 175926223028272) (lf 136355080077480) (lf 13087506460)) (node (lf 1035923583082487942) (lf 7315497029) (lf 17114816699) (lf 138550545711156))) (node (node (lf 13355901063) (lf 106114751766673) (lf 16846135515) (lf 3309867)) (node (lf 12147925125) (lf 16980123829) (lf 1585320401457348688) (lf 3211631)) (node (lf 123708011454621) (lf 1613893) (lf 139104127590605) (lf 123155906297886)) (node (lf 128105521225897) (lf 5436465167) (lf 141304358985967) (lf 125357211287616))) (node (node (lf 86321394720901) (lf 12416622741) (lf 16980353243) (lf 3473729)) (node (lf 18790645768) (lf 35738356211759) (lf 130307497681093) (lf 3539321)) (node (lf 95119098552453) (lf 56630687883271) (lf 1076488969238724782) (lf 15301640227)) (node (lf 1925295) (lf 8781650092566125265038) (lf 141304224751809) (lf 16643981379)))) (node (node (node (node (lf 1089541) (lf 139653010145376) (lf 1089541) (lf 1089541)) (lf 7449485359) (lf 14430134419) (lf 3293455)) (node (lf 7674566190327676371080) (lf 136901614297269) (lf 53332689936415) (lf 3342667)) (node (lf 10537361549) (lf 140200551866551) (lf 1071984270166999238) (lf 125353990062096)) (node (lf 88859811084653856798556166) (lf 1925325) (lf 1024053) (lf 139649252048936))) (node (node (node (lf 1105927) (lf 17046683755) (lf 1105927) (lf 1105927)) (lf 4362477615) (lf 14430036119) (lf 3211559)) (node (lf 1946329107) (lf 12819325107) (lf 122610245099679) (lf 3440993)) (node (lf 8191210140627843104918) (lf 12953575585) (lf 1941739) (lf 126454307012636)) (node (lf 1333091880732508196) (lf 15906513101) (lf 139105067180253) (lf 117659958689846))) (node (node (lf 2751537159) (lf 864788446778294416) (lf 9224371956933029675162) (lf 3391797)) (node (lf 118209782145171) (lf 12148121757) (lf 193520556802128) (lf 3375473)) (node (lf 1008911880453062800) (lf 15369609413) (lf 1135037413930401964) (lf 15771877406)) (node (lf 8560081976655523119240) (lf 7449731087) (lf 1153061709118554334) (lf 136352327729216))) (node (node (lf 112710479126669) (lf 170428463505446) (lf 16980386013) (lf 3178821)) (node (lf 120407194837147) (lf 69823350956079) (lf 1062977070778040516) (lf 3391869)) (node (lf 125905424130181) (lf 127007486173319) (lf 202317522370608) (lf 16643981347)) (node (lf 7315267629) (lf 6510223439) (lf 1157564759124213952) (lf 17046683715)))) (node (node (node (node (lf 2483200005) (lf 136354743648356) (lf 2483200005) (lf 2483200005)) (lf 12819243183) (lf 1728661) (lf 3408153)) (node (lf 7674638256168252833928) (lf 106115288703145) (lf 69825364418639) (lf 3473751)) (node (lf 1302559) (lf 140200551833759) (lf 1071983720075411622) (lf 138548129792016)) (node (lf 100616656707719) (lf 1794243) (lf 17249018089) (lf 13087703092))) (node (node (node (lf 2617368583) (lf 139654889193596) (lf 2617368583) (lf 2617368583)) (lf 4362477609) (lf 2040023) (lf 3375401)) (node (lf 3556941829) (lf 12953542837) (lf 140202699579551) (lf 3539297)) (node (lf 88521357631633) (lf 17248559265) (lf 1941613) (lf 138548935098396)) (node (lf 101716168335525) (lf 15906611405) (lf 17249050845) (lf 12214689846))) (node (node (lf 2751602697) (lf 12550856883) (lf 68725718605853) (lf 3424567)) (node (lf 118209782145159) (lf 864793395117523100) (lf 123709890896033) (lf 3506545)) (node (lf 29140078370853) (lf 1026932878448541828) (lf 7449927727) (lf 11274616867)) (node (lf 385069) (lf 16040730831) (lf 1148555359906676926) (lf 14362894422))) (node (node (lf 9961593105863934074886) (lf 101717107957911) (lf 14832738461) (lf 3293511)) (node (lf 120409073901723) (lf 69823216672815) (lf 1062977070777794724) (lf 3441023)) (node (lf 810742502202318980) (lf 5436399685) (lf 202317387923504) (lf 100066832859176)) (node (lf 1450157) (lf 794705) (lf 3227907) (lf 126458199326806))))) (node (node (node (node (node (lf 1106053) (lf 139652339056726) (lf 1106053) (lf 1106053)) (lf 15906218149) (lf 123709085556881) (lf 3350935)) (node (lf 113810124972175) (lf 855785096552530086) (lf 53332690034775) (lf 3490121)) (node (lf 1286173) (lf 106115691372719) (lf 196819494158374) (lf 86871082516496)) (node (lf 1368103) (lf 180325276221448) (lf 1859763) (lf 123156577386536))) (node (node (node (lf 11074084997) (lf 136354877866086) (lf 11074084997) (lf 11074084997)) (lf 12819226767) (lf 188022797295686) (lf 3391773)) (node (lf 10403111059) (lf 1116994424628740264) (lf 140202833862875) (lf 3293533)) (node (lf 87421577519247) (lf 175926223028272) (lf 136355080093924) (lf 98966515908636)) (node (lf 127005338427527) (lf 6241787981) (lf 16980599003) (lf 12080472116))) (node (node (lf 13355786375) (lf 106114751783057) (lf 6376104027) (lf 3162411)) (node (lf 99516339626117) (lf 16980074653) (lf 9371950412022486253726) (lf 3309933)) (node (lf 123708011454623) (lf 1630403) (lf 8389500973) (lf 100066161770526)) (node (lf 101716168319113) (lf 5436465223) (lf 210015244632126) (lf 13087801408))) (node (node (lf 92918464454789) (lf 169328347742228) (lf 12839492372788972978204) (lf 3375425)) (node (lf 2293780) (lf 35738356244535) (lf 1053968771944571074) (lf 3449251)) (node (lf 88255274414891845003001860) (lf 5839052807) (lf 140203773452463) (lf 1597475)) (node (lf 1532077) (lf 16040845519) (lf 141304358969537) (lf 15436636262)))) (node (node (node (node (lf 1597575) (lf 15772418144) (lf 1597575) (lf 1597575)) (lf 1433647) (lf 1794259) (lf 3514795)) (node (lf 44533509398543) (lf 855784546461073558) (lf 69825498701911) (lf 3244363)) (node (lf 88521223397525) (lf 140200686117039) (lf 128108608413863) (lf 105562780467216)) (node (lf 56628540203047) (lf 1695949) (lf 991333) (lf 15771959336))) (node (node (node (lf 11074183301) (lf 16644923512) (lf 11074183301) (lf 11074183301)) (lf 1450033) (lf 188022797295686) (lf 3178789)) (node (lf 14161240211) (lf 1532083) (lf 123710025097375) (lf 3318163)) (node (lf 122608365592727) (lf 21475369008) (lf 1925227) (lf 117658213859356)) (node (lf 1035927981128999046) (lf 7315628109) (lf 9372081034554964132026) (lf 139650057355316))) (node (node (lf 13356032135) (lf 106114751733905) (lf 16846151899) (lf 3326251)) (node (lf 810733704834072708) (lf 12953428125) (lf 1585320401457348688) (lf 3260783)) (node (lf 123708011454609) (lf 6778626117) (lf 139104127590573) (lf 125354929586206)) (node (lf 128105521160329) (lf 6375989319) (lf 141304358887647) (lf 126456722931776))) (node (node (lf 95117487743109) (lf 12148056213) (lf 14832853149) (lf 3506497)) (node (lf 1269787) (lf 35738356211743) (lf 130307766132901) (lf 3187075)) (node (lf 125905692598437) (lf 98531217821735768159698950) (lf 1144045712696787118) (lf 15435874339)) (node (lf 1925307) (lf 1712209) (lf 141304224555201) (lf 16644595832)))) (node (node (node (node (lf 872488965) (lf 126459138850916) (lf 872488965) (lf 872488965)) (lf 4228243495) (lf 14698569875) (lf 3326223)) (node (lf 7674638247921714299016) (lf 106115288719529) (lf 69825498701855) (lf 3359055)) (node (lf 10805813397) (lf 140200551866527) (lf 1071984270166999206) (lf 126453501706256)) (node (lf 100617059377319) (lf 1695939) (lf 827445) (lf 100067638165556))) (node (node (node (lf 1006706695) (lf 17047576702) (lf 1006706695) (lf 1006706695)) (lf 35737416605737) (lf 122609976533143) (lf 3227943)) (node (lf 3556941843) (lf 16845889723) (lf 140202699612319) (lf 3473761)) (node (lf 8191210140627843104910) (lf 141300197744801) (lf 1958123) (lf 10469859356)) (node (lf 1333088032240467976) (lf 14027432077) (lf 16980599021) (lf 123157516910646))) (node (node (lf 73735) (lf 12282405043) (lf 1810525) (lf 3506485)) (node (lf 100615985488007) (lf 16980025517) (lf 15101321437) (lf 3441009)) (node (lf 303139) (lf 13758931077) (lf 1957999) (lf 136350046027806)) (node (lf 8560118005452542083208) (lf 100949364644900102929432590) (lf 1153061709118554302) (lf 138551351017536))) (node (node (lf 112711552868493) (lf 20804255799) (lf 15101304989) (lf 3227973)) (node (lf 120407060603027) (lf 69823350956063) (lf 1062977070778040484) (lf 3416479)) (node (lf 125906229502117) (lf 127008023044231) (lf 1657385143260282928) (lf 16912449571)) (node (lf 7315234853) (lf 6510223437) (lf 1157564758855778496) (lf 17047249022)))) (node (node (node (node (lf 4630683653) (lf 138553766936676) (lf 4630683653) (lf 4630683653)) (lf 16040468655) (lf 1810629) (lf 3424537)) (node (lf 1204243) (lf 136902151184565) (lf 52232641437727) (lf 3490135)) (node (lf 1288081174635470874) (lf 140200551768223) (lf 136904835916005) (lf 139647641436176)) (node (lf 127005875314855) (lf 1925339) (lf 17249018041) (lf 117659824472116))) (node (node (lf 4765048839) (lf 3288670225) (lf 16711950551) (lf 3424553)) (node (lf 10182836931262867980292) (lf 12953542813) (lf 140202699514015) (lf 3359079)) (node (lf 106113677910173) (lf 9445602264933327044768) (lf 8389501029) (lf 139648446742556)) (node (lf 128104447402149) (lf 14832738445) (lf 1153060609606910172) (lf 15772074038))) (node (node (lf 139273) (lf 12282388627) (lf 68725987057741) (lf 3473719)) (node (lf 819742003734659206) (lf 1135012671697354924) (lf 17248821457) (lf 3539313)) (node (lf 29139809902597) (lf 1630279) (lf 8523735119) (lf 12080021539)) (node (lf 876589) (lf 14027448463) (lf 141304359002361) (lf 15033172035))) (node (node (lf 87420906365063) (lf 105015777091751) (lf 16980353181) (lf 3342663)) (node (lf 837756402579759250) (lf 69823216672799) (lf 1892455) (lf 3473791)) (node (lf 1026919682631073957) (lf 180325276237892) (lf 2056419) (lf 105564391079976)) (node (lf 11879686285) (lf 6510223377) (lf 3252619) (lf 14362173526))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x109a41fc2ef0651 0x103c261484186ca 0x187c37386b49087 0x211e12b8288908b) (w 0x7c2424c2ff0b91 0x10b2182c305061e 0x2136309884b8d32 0x1244427c0eb0c36)) (q (w 0x214e248842c90a3 0x141a42ac6fb0d31 0x183634e860d0d82 0xd940c58857885a) (w 0x216e37d865a90b3 0x217e13b885d8c36 0x125c424486181ce 0x1bd637b86f490c7))) (q (q (w 0x171a432c5870a2d 0x215430d48678ab2 0x21ae07588698852 0x1bf42e4486d80be) (w 0xe82437c69b0c16 0x16fa438c4af0952 0x1bec37c48738b4a 0x21de2ef887290eb)) (q (w 0x21e63d587ad0f5e 0x21ee2f685eb0f95 0x21ec40985f10fad 0xc0c18681f090fb) (w 0xc3637b86268607 0x20443ab81470fa9 0x179c2ef87d68c4f 0x20f42f687d890ff)))) (q (q (q (w 0x1bc4346488190fe 0x221637d86b09107 0x222626988878df2 0x20e441d85e30fa9) (w 0x1b6c34e488b9102 0xc74146488d8d82 0x224618e8288911f 0x1462449c8850d31)) (q (w 0x1aec35c4895833e 0x134c44bc66f0d73 0x5cc40d81f09133 0xbc42e4489b82d6) (w 0x227e37d8666913b 0x7c2450c85b0ccd 0x9240f848a382d6 0x229e37d86d4914b))) (q (q (w 0x1a4a454c6b109a5 0x78c1c6864d0d5e 0x22b606280129157 0x193a1e8c3d1084d) (w 0xcb2327c1e30c0e 0x7c2457c4d3112e 0x1bdc32a48b183f6 0x1fbe3f780129167)) (q (w 0xa3245ac19f0a35 0xc540f848b7832e 0x227e44f86f8862b 0x177c2d148b9865a) (w 0x22f615085a29177 0x1b9633586e70dc9 0x115235fc6fb0d7d 0x19340f148bf8b4e))))) (q (q (q (q (w 0x1be645386f88c9b 0x1152453c1a103b1 0x219a07bc41701ee 0x1a642144417913e) (w 0x230e35888c18c26 0x231e24788c589a6 0x9e2464c8a10651 0x22b2465c6130cb6)) (q (w 0x8bc19748ad819a 0x233e1788274919b 0xbc4464c8c904e9 0x18fc373866a91a3) (w 0xee42aa48d3865e 0xf8422884c091ab 0x1a82228c1390262 0x10be331842f0c22))) (q (q (w 0x18240ad865504cd 0x123c21782748983 0x1b9c34d460985e2 0x109c46cc6fd11af) (w 0x2376373868291b7 0x23861c288df8d6a 0x16942ea48e389a6 0x1976373865c91cb)) (q (w 0x239e2e482750dfa 0xd7c426c84d1151 0xff445448e9891e 0x23a61fe88e891d7) (w 0x1552425c48f1095 0x23b627a84f9040e 0x108a477c2d703e1 0x23c613885890b7a)))) (q (q (q (w 0x1b5c31fc6e70c7d 0x23d622b842291e7 0x196a477c2c511dd 0x228c1384885910a) (w 0x23de1ad88ec9147 0x109a47cc25704e1 0x11c422a48fb891e 0x9640f848fd81ea)) (q (w 0x24062a684f691ff 0x240e16382db03e1 0x1812482c8870b91 0x96c05846058c0e) (w 0x13e410088d48c0f 0xa840b984f703b6 0xc4c10181f091ab 0x241e12b884704e2))) (q (q (w 0x1332484c25d0b15 0x218c24b87010d72 0x243635d869e9217 0xb942e4490f8cc2) (w 0x244e12e81f09223 0x245624b82ff11cd 0xca248bc3fd09a5 0x246e2688919912e)) (q (w 0x134248ec3fd09a9 0x10c42ed491f9126 0xa842ca879e9243 0x176c110827f0356) (w 0x10f42d1837907c2 0x1e5a491c04f068e 0x1e62464c5951192 0x6ac15088c90b2a)))))) (q (q (q (q (q (w 0xb94110827f0622 0xd1c1bc83e10bb6 0x248c212804f030e 0x4f404d48c98b46) (w 0x143c28988c8924b 0xf842d584c29193 0x210a493c5db0bae 0xad42ea858b07c2)) (q (w 0x6ac1518321056e 0x168c493822104fe 0x132449184251192 0x1444289850f009e) (w 0x210e2d681f0856b 0x6ac15188d10f91 0x6e2464c1870f6a 0x1f24031823d11a6))) (q (q (w 0x23240cf82990f0a 0x5843cf48c9830e 0x1f2427b829f0ff6 0x6e40db823d02b6) (w 0xe14343860f0c86 0x1e142aa806307fa 0xe3c46481e50336 0xd1c403880106f2)) (q (w 0x1444027818706be 0x238a464c50f0b62 0x248e1af83fd00c6 0x10b4487c90f04f1) (w 0x24a6491877c924f 0x24ae1af848f124e 0x198c1c286110d11 0x24b613c83fd00c6)))) (q (q (q (w 0xd7c49587950f8a 0x24be24789229257 0x24aa498c48f124d 0x1dfa499c1870532) (w 0x182449449239246 0x123c0c3835f1246 0x24a61fe884c9247 0x1a1a49ac8e91191)) (q (w 0x24de32186878d76 0x8f41fe81b9070a 0x1f6449dc0631273 0xd7c49989350f2a) (w 0x1e5a499c8c9030e 0x1ec249ac6090b2a 0x24d62478935124e 0x2ec38f89250e7d))) (q (q (w 0x186c07580e700be 0xf6432d875b0c26 0xde413c849107ca 0x24d43e287af124e) (w 0xa8415181c10386 0xd1c4648933033e 0x706027818706be 0x3b40e1c6110c49)) (q (w 0xad421e81c08c4b 0xcfc16783028383 0x7042d142b5827e 0x17f400241c18a1e) (w 0x3cc09a45fd8bfe 0x232602e80ea8bff 0x249e0d289130511 0x1912499c2570f51))))) (q (q (q (q (w 0x184433146458c22 0x24d60cd81f08cc7 0x18c49ec3fd0709 0x18463088658927f) (w 0x135232cc29511f1 0x24e43cc494191be 0xff41bf494380c6 0x192e32581e2928b)) (q (w 0x7c2347c68f0719 0xb0c0f84947857a 0xacc451494985aa 0x1b62451c53b0b06) (w 0x252e35b86d98db6 0x12dc4a6c0f508a9 0x1bdc30e494f8b56 0x9c03546558caa))) (q (q (w 0x17b415185a292a3 0x1a1636d868492a7 0x2b413149558c42 0x25664aa80ec92af) (w 0x1ac4309865b119d 0x24ec3be48cf89a6 0x17c385495b8f62 0x256449e495d80c6)) (q (w 0xa54423495f80c6 0x258e2a784f692c3 0x162a42ec85d01d5 0x1b6c32040ab8156) (w 0x10aa4b2c6210c83 0x14ec421490f921e 0x259e0d289489087 0x187a4b4c0f50741)))) (q (q (q (w 0x25ae335861f8dce 0x14c075496d81ce 0x25c6177827a92df 0x23ee247891f11f5) (w 0x1d6a48fc5a50bad 0x9ea4b9c80710a6 0xa643da497585ca 0x248c3e449778f92)) (q (w 0xde24bcc7d9087a 0x24ec3c2497b868e 0x25fe1af837112fb 0x25fc4c0c43d12f5) (w 0x1e524c1c04f030e 0xd7c49189859276 0x25e44c18923830e 0x8840cd81a5123e))) (q (q (w 0x16407649838a26 0x26262478928930f 0x61c1af88e91309 0x260c0d5827f123e) (w 0x144c28785a3009e 0x262e1fe88e291d3 0x1f644c6c063091e 0x247c1af88e90efe)) (q (w 0x13c4c181ab04fe 0x23a6289850f0b46 0x23944c4890f0f89 0xd7c1a3837907c2) (w 0x61c474819f084a 0x201a474c513009e 0x1ed41f088e511a2 0x61c21e87c912f6))))))) (q (q (q (q (q (q (w 0x67c4748513009e 0x1f244bf897a9307 0x61c4748983087a 0x24b43da48e9809e) (w 0xd7c21e892b0f0a 0xa640d58221123e 0x61c2d188e912a6 0x23a6289850f009e)) (q (w 0x61c3e488d10f69 0x23462f6843d091e 0x10f4495c97d0f91 0xd7c24788d1033e) (w 0x212a468c5ed030e 0xff426986b10c26 0x10f4495835f1097 0x23442f6818706be))) (q (q (w 0x1ee2496c19f11d2 0x25f63cb89538b2e 0x1ed24bfc5970f99 0x233a425c35f1096) (w 0x1f22425c84b07fa 0x10f442587b11262 0x61c1af88d1125a 0x201a425c8e90bda)) (q (w 0x243c40348cf887a 0x61c1af87c5087a 0x2346474884b0bbe 0x2204468819f1309) (w 0x16c40c3835f1096 0x4a425c8e90bbe 0x162412d84230052 0x5ac0fe827103b6)))) (q (q (q (w 0x104400948d1915a 0x22b4138858b02e2 0x252424188d111fe 0xde41c783990736) (w 0x66c15088a3087a 0x13c45685110a1e 0x23ec3ca48d1868e 0x7c415982ad0bba)) (q (w 0x1964392820308c6 0x13c1af81ab12ce 0x1e22474c78f0a26 0x1044009817b0b26) (w 0x1c2a47dc3470b16 0x25c402f8743124a 0x183c30d866101d6 0x10ac34c869f0c26))) (q (q (w 0x16bc2f382e10efe 0xd7c138895111f6 0x1e3c3c98347115a 0xcf409c460f8efa) (w 0x218c44e87430efe 0x10b434d860b0dfa 0x17740718795091e 0xd7c307858304b6)) (q (w 0xf841ec83e50732 0x1e143be834706f2 0x183e35884d08c17 0x88410d81a50c15) (w 0xf8447481e503d6 0x61c21e878506f2 0x13c45685110a26 0x23443c981c1068e))))) (q (q (q (q (w 0x7042cf884b0992 0x132442588d10f26 0x16bc2cf85da8c17 0xf841cc884b0a26) (w 0x1a6e027834706f2 0x25e234fc35b09f1 0x1a6c2ee892b1246 0x144c0c3835f053e)) (q (w 0x7ac264884b11a2 0xde41f081a50442 0x1a6e02781ed068e 0x25cc48a892f0e95) (w 0x24fc34086130d32 0x24bc44048e986be 0x4dc47448fb900a 0x17d4165833d0206))) (q (q (w 0x9c42c1825b0bba 0xf841cc88ad0992 0x23a62d1834706f2 0x13242fa832511f5) (w 0xff4231890a91f7 0x23fe497872f0e96 0x23fc40388510eb5 0x4dc47d835f00c6)) (q (w 0x17d4165833d0206 0xe642c585dd0822 0x168c1a3837907c2 0x88434d88e904d2) (w 0x132430581eb0446 0x143c28985111096 0x10aa134c187009e 0x18c075433d8d32)))) (q (q (q (w 0x184c34cc61b0a23 0x16bc2f3892b067a 0xd7c34d85a304d2 0x212c468850f030e) (w 0xe640f5860b0992 0x13c0f6834706f2 0x179c49787c484d3 0x7043da835f12b6)) (q (w 0x23440c382690f86 0x69430584c91096 0x17742fa4269887a 0x184e4b580ea8c17) (w 0x23a6031869b865e 0xaf415982ad0c15 0xde41cd83e103e2 0x19642d18203087a))) (q (q (w 0x234413481ab052a 0x13c2648347115a 0x9a642585130a1e 0x182e10582b305c1) (w 0x1f0a47dc31d0bb9 0x1cc04c48ff8b2a 0x245642588fe9217 0x165421e890f1009)) (q (w 0x2454425818706be 0x248e4aa80ea922b 0x1e4c21e898d1009 0x212c1af85951102) (w 0x24ea492c915033e 0x1e4c492818706be 0x24ae4258915033e 0x24aa496c597103d)))))) (q (q (q (q (q (w 0x125c2e4492b8b2a 0x1e142478794925f 0x104412f858a9263 0x30c07880b092ab) (w 0x259e208825f12b7 0xc9449589430ef5 0x24ae134835f030e 0x1dec2f3898d0f5d)) (q (w 0x24ac492879f0f32 0x24961b8826906be 0x1e7c2f389890f5d 0x7c418b85dc9257) (w 0x4f404a80731086 0x124423187450e4e 0x1c341fe884d09aa 0x3ac3d7805300be))) (q (q (w 0x1ac449587990c12 0x1e5c19e86fb0c36 0x66c48a879f0f5a 0xd7c0c38925033e) (w 0xe6c134884b0a26 0xdc41f283d907c2 0x1e4c49d87d684d3 0x1f0a304c29b0532)) (q (w 0x18244028187121e 0xdc413481c10b46 0x212c287835f030e 0x9a631286bc8383) (w 0x7044c046098166 0x164c3d141c1809e 0x24c1db84088c4b 0x1bec31e484b8136)))) (q (q (q (w 0xae42c5465b8cb6 0x224c26642bb8576 0xe3444186a8922b 0xac416f4883894a) (w 0x249616489468563 0x2602495c20305c1 0x8842ed893b87c2 0x1e824a1c04f0356)) (q (w 0x25ce22089478b2a 0x25cc4bcc4411025 0x17524c1c5a512e7 0x22f402789831276) (w 0x143c28981c11286 0x176c1f083789277 0xd1c49d827f1242 0x143c2d18513009e))) (q (q (w 0xde6220881484ff 0x168a13fc1c104fe 0xf944b44921852a 0xd1c4388139026a) (w 0x24ee2ca883c90e3 0x13da4a1c8150bd6 0x7041bc49698772 0xcf637d833c86f3)) (q (w 0x8f403181b90c7a 0xdc43fc85e70f96 0x17940e0818706be 0xcba4c1c27f06f2) (w 0x260c4c0498592da 0x23444a34981809e 0x26043c385df1026 0x70413f83790bca))))) (q (q (q (q (w 0x128417b85c884ff 0x6e44b280ec86f3 0x18c0dc48d180c6 0xcfc1238924928f) (w 0x260e20083849303 0x17124c4c0850135 0x79c191498d8ab2 0x139428c498f83ca)) (q (w 0x1c07049918a3e 0x159c0f849938012 0x87c0fe8250932b 0x3543f74997867e) (w 0x266e20781029333 0x267616688331249 0x267e15f82cf03e1 0xe124d0c4b10bb1))) (q (q (w 0xf8c2b7495992b2 0x22b61a388ac9347 0x1b5a4d2c4e50a2d 0x128442446e78dce) (w 0xcfc183899e9093 0x1b0636d86c0934f 0x24aa36dc35f0a39 0x1a0a495c271055a)) (q (w 0x1b9e2be86838dce 0xc0c4d4c21b067d 0x8b24d5c2c9124a 0xc0c12389ad810a) (w 0x26ae16489251356 0x26be0c3835f0a31 0x1b8a4d8c1a5050d 0x26d621489b390aa)))) (q (q (q (w 0x22c24dbc30b050d 0x11c28c48b1843a 0x26ee01484f89373 0x14744dec57f0bad) (w 0x27061a68386937f 0x9c24e1c401070d 0x181400249c58b0e 0x271e03083868c0b)) (q (w 0x26a618389a9050d 0xc8a4e4c0850271 0xc6c18a4323855a 0x272e0f582e0862b) (w 0xa1a4e6c17b04e1 0xc6c2eb89cf844a 0x88414549d18b4a 0x172a4e9c257108e))) (q (q (w 0xe1244fc32b113e 0x10042ac857b0d06 0x211c4e9832293ab 0x275e10182708647) (w 0x19c24ecc5570bb9 0xb9414346718ce6 0xa34111813893b7 0xd9428349dd8632)) (q (w 0xde446c842893bf 0x241c19148d98942 0x2744477432393a6 0x8fc38e490784ae) (w 0x51c181833e93a3 0x278e025828693c3 0x279616882c103e1 0x279e4f2821f123d)))))))) (q (q (q (q (q (q (q (w 0xa324f4c5830bad 0x19cc31649eb8612 0x27b6338832c8c5b 0x27be1bc82f71171) (w 0x27c62df857f09f5 0x210c0f883170bb1 0x27d625085c893e7 0x15b22d7c53b0b5d)) (q (w 0xd1c1bd456d8a6e 0x139e1a584e686f7 0x15ba1aec34506b9 0x14d42a9456f8a6e) (w 0x155629a85548aa7 0x182a4abc2b912ad 0x14dc4d1460b8b6e 0x152e298854a9347))) (q (q (w 0x6520c9c1590325 0xd041a9419582b2 0xdbe1a1836e86a7 0x5922b1c5330ac5) (w 0x55c0b4416582ae 0x59e0ab816682d3 0xf42438c14110e1 0xcec4f343d1893a)) (q (w 0x26ae0a189aa8677 0x12301c6030009 0x180400245fb8bf6 0x180632381e2800b) (w 0x7e20f1c64903c5 0x1a2c1c641f98ca2 0x1926346838c8c8f 0xe32328c6910719)))) (q (q (q (w 0x1a541c6468b8d26 0x1bec34b83d6871b 0x7e637b81f887af 0x18aa311c6bb0c45) (w 0x19cc314462b8d76 0x19ce37786ca8c53 0x191a300c6ef0c01 0x1bc42fd46478dde)) (q (w 0x78e37881e28bf7 0x18c2324c6f10c91 0x1b8431b46318dc2 0x19de37086768c6f) (w 0x1b3a33dc6e10cf5 0x1b44002468d8da2 0x19463688650800b 0x19e230ac6af0c29))) (q (q (w 0x1abc33e46798d5e 0x1a4635786a68cfb 0x180a349c6af0d59 0x1abc34546038d5e) (w 0x185e33286168d17 0x4a31dc6650c75 0xe5c00946658fd6 0xd261a48012872f)) (q (w 0x4a1a2c3450025 0xd1c00946958ece 0xd2e1a58012868f 0x4a1c8c3910025) (w 0x1e0c009439d873a 0x1a9e3f180128d2f 0x4a356c7c70025 0x1fdc00946af8fe6))))) (q (q (q (q (w 0x1b2e3ee80128d77 0x4a367c7b30025 0x1f8400946d18fce 0x1bbe3ce80128dc3) (w 0xe82009c72d0025 0x2c1d040118022 0x3e00783a08017 0xcea1d0c9270519)) (q (w 0x149446a43338666 0x3c00887ee8677 0x9da378c82f0016 0x198c13b46f785de) (w 0x2124396c7030df7 0x82c2a9476785fe 0x16b44eb82e08aa7 0xc5414447838b06))) (q (q (w 0x1ece37283288f3b 0xc823e3c3650f49 0x169447285d90452 0x127c24d868a8643) (w 0x1f760b88270893f 0x154c2df47e184ae 0x16342c7881e8aa7 0x163c2c887a28fc7)) (q (w 0x6ec479857c8fcf 0x1fae11f805d0806 0x2794199830f067d 0x1fce183833e8667) (w 0x108a3fbc9e5048e 0xff41c34849869a 0x23ce4a0838691ab 0x7c2493c5a50bb1)))) (q (q (q (w 0x1412126c24d048e 0x279e2ac89418316 0x27de1fa83fb0719 0x27e62bd85c309a5) (w 0x15d24fdc23d065d 0x6d24fec5310a66 0x23f20dac15902ae 0x104e2d384b50826)) (q (w 0x2c247ec1c30dbd 0x3c412d841501a6 0x93438d40c18182 0x70c07549ff905e) (w 0x1af436f89f89403 0x1a2c363854a93f3 0x280e18482888d8f 0x1d1a502c48909a1))) (q (q (w 0x1d6a503c7c50622 0x281e50383090616 0x15ea504c4b30de1 0xc444934a0b8aae) (w 0x160028618941b 0x281230cc0631401 0xeec03d4a0588b6 0x283e30c86ec8777)) (q (w 0x166a508c58f1041 0x2cc0734a0f941e 0x285609e872a9427 0x1c3a50bc58f0f99) (w 0x163c3fd4a15942a 0x12ec25a86f09433 0x287605a86029437 0x1ab250fc5590a05)))))) (q (q (q (q (q (w 0x2886005800f0022 0xe1c0dd84eb0af9 0x1f34511c06307fa 0x191434386d9065e) (w 0x1bb437586e90ce2 0x2072512c2cd0b36 0x18fc46e86d91446 0x1f54197866b0cda)) (q (w 0x272512c2cd144a 0x178c4934a2780da 0x1fc03980929453 0x28b614882889457) (w 0x28be29885330ae5 0x13541a680b311e9 0x18c1fe838701da 0x28362f18a0c9463))) (q (q (w 0x28c2519c25b0b15 0x1bac34386b9081a 0x28c62cd86ed0386 0x186435e4a359432) (w 0x28d416687d48c33 0x1f8c512ca25047a 0x28de2c9881c946b 0x289451a8a399072)) (q (w 0x34c06c87ee944b 0x266606e8998946b 0x85610982150b8d 0x26b251dc0b301d9) (w 0xc7449349ad8632 0x14dc11288ee947b 0x37406a86ae947f 0x5640ab81b69483)))) (q (q (q (w 0x1600280be9487 0x2fe1e783d30a05 0x1cf2522c06301d9 0x1bb2523c2cd0596) (w 0x18c0db4a498386 0x29361f8868e9497 0x17f435280b508cd 0x1f42527c68f0ca2)) (q (w 0x166a528c831059a 0x294e0758a499492 0x6dc32086e90b35 0x295e206842294ab) (w 0xca252cc0630709 0x95c5164a5b85d6 0x29761748328945b 0x1a9a52fc05501d5))) (q (q (w 0x29860058011001e 0x1aba531c34d14ad 0x29240734a65819a 0x3b44b281ba94cf) (w 0x29ae34386ea94d3 0x108a531c0b314c5 0x166a536c40d0196 0x2882537c32f0dca)) (q (w 0x16343eb4a218fa6 0x29ce42280ea94e3 0x8c611882370c99 0x44005800f0d95) (w 0x237c1c342379002 0x19c452d48df89a6 0x29de338832894eb 0x135253cc40d0871))))) (q (q (q (q (w 0x61c0db48e191c2 0x70c51d8a5694f7 0x134c46f86bd069a 0x187c33583289477) (w 0x25ae4b580ec94fb 0x29fe24084710de1 0xe1a540c85b04ed 0xe0a541c6210d0a)) (q (w 0x11ec378435186a2 0x217e42f80ea950b 0x9ea543c5931071 0x19040dd485d90ba) (w 0x2a2e465861a9513 0x2892546c5570b89 0xd341c14a8f887a 0x2a4e16c87389523))) (q (q (w 0x9da54ac00b06b9 0x198c3624a9785e2 0x124c244868a9533 0x124c244868e9537) (w 0x129622384a4953b 0x6e44b2c96501d5 0x2a86309832c953f 0x18fc46e86d91445)) (q (w 0x134a511c66b0cda 0x8a44924aa394e6 0x26ae0a189ab1302 0x20da552c46309a1) (w 0x2a9e29b853b0baa 0x10e2554c58304e1 0x21142694aab86be 0x3340094aad81da)))) (q (q (q (w 0x2a043334aaf8196 0x2ace2c987d69563 0x164c3534ab58f9a 0x2abe0628aae956f) (w 0x2a0255cc5930d5d 0x8940d54abb85e2 0x139a55ec5190a2a 0x199c19644e78a72)) (q (w 0x15b255fc2f11576 0x249c4728ac18452 0x105e20b832c9587 0x1712562c44d0b5d) (w 0x164c41e4887910e 0x2012564c821158f 0x1b7a565c7fb0b26 0x201429f857d1402))) (q (q (w 0x282c2ed4acd8bbe 0x2a8c50084850dbe 0x288c19682e5159a 0x1f2451283fd047a) (w 0x282e54787fb00c6 0x1fea512c3191361 0x2b3e5478acd8b26 0xcb4568ca0113f1)) (q (w 0x201c1fe823d1446 0x1f243fd80631416 0x1fc0494a0b951e 0xa542ef89069447) (w 0x2b5632d81b695a7 0x247256bc3dd0add 0x2012539c06314e6 0x2a3c5058acf059a))))))) (q (q (q (q (q (q (w 0xdfc1e784d29417 0x15c0754a8f87e2 0x2b661dc835c959f 0xdba56dc1a103a9) (w 0xdbe1c3837f00ae 0x48205fc0bf09a5 0x14c0ea4add85de 0xf2c1e3850295bf)) (q (w 0x8c04c40bf817e 0x125426943c78136 0x2b860cb82868797 0x145a571c40d0b15) (w 0x170428a8ae584fe 0xf8421b897a95cf 0x29c08243e1809a 0x10de2488742820b))) (q (q (w 0x108a574c6b90dd5 0x8c03d4aeb89e6 0x109a011c0990136 0xd944ea4aed890a) (w 0x26e602289b893ab 0xcca461c8c309a1 0x178c48f43338bc6 0x156c1b1850295df)) (q (w 0x15ec4a584d495e3 0x9c44eb818095e7 0x2bde207842295eb 0x145a57cc5910ef5) (w 0x134a0e0c5150382 0x139427a4afb8922 0x2bfe29e8afd8a3e 0x1a5a4e7c229139d)))) (q (q (q (w 0x1a5a580c0d101ae 0x2642581c0cd018a 0x278c4b04b058352 0x10f43c249e384ae) (w 0x159c4f489b6960f 0x12c0d649e9834a 0xafc12682b49613 0x147c27281c0857f)) (q (w 0x2c3628f85a29617 0x157c1b083d107ad 0x223428143d190aa 0x61c42b43d7885a) (w 0x1be42b94b0f850e 0x176c10f899e8df3 0x210a588c2b50622 0xc542ed85d9139e))) (q (q (w 0x2c562f385d89627 0x270a58bc05f13a9 0x86c0d64b1980be 0x2c7634083849637) (w 0x46a3fbc14f0fed 0x230a094c1250252 0x162a58fc459090e 0x102404b4b2189ca)) (q (w 0x2c9605d80e69647 0x21be24782f110dd 0x1a82593c5571615 0x8ac09c46fb8df6) (w 0xd041a189449653 0x166c37586871657 0x10ac4d9859a965b 0x2cbe2d285dc9367))))) (q (q (q (q (w 0xe0a598c23b065d 0x12b42ed4a6b94d6 0x2cd6103817c9667 0x1b8a59bc4b10bb5) (w 0x18c40b24b39867a 0x2cee1a189b28c63 0xca259ec5df124d 0x155c2814b3f9562)) (q (w 0x2d0e22087ec9683 0x47c315c62b0cc1 0x10e25a2c6f705de 0x15440be4b4781b2) (w 0x2d2e2bf8ae69693 0x17625a6c05f01d5 0x10aa560c5d51582 0xdcc21c4b4f8686))) (q (q (w 0x16a4229810286e7 0x2d4e371859a96a3 0x138a5aac6630ded 0x2cec3ed4b5788ee) (w 0x8342aa4b3b8876 0x2d6627284f8841b 0x2d6e25385ab08a9 0x2d7612084010af5)) (q (w 0x19aa5afc20b0aa9 0x2cec5a14b6191ba 0x2cec59587de9677 0x2d3c3ed4b2b8d0a) (w 0x2cae595869d087a 0x141a5a1c23d0af5 0xbc42e345078d7e 0x172e44485ca969f)))) (q (q (q (w 0x1f7a5b1c29f0b45 0x1fb43efcb3b165a 0x12142694b2b9656 0x2cee24884d0965b) (w 0x161427c8b3509e9 0x2d960cf81d6966b 0x138a5b3c671065d 0x2dae2428b6987de)) (q (w 0x11d45b6c5e110e5 0x2dc60cf828a96df 0x23e25b9c31d051d 0x46a5bac29302e6) (w 0x15ba23cc47900ea 0x90c4524b77843e 0xbec17e88aa914b 0x2dee018817c96f3))) (q (q (w 0x9c25bec4e51129 0x2dfe12b82950196 0x181e20880c50c0d 0x247a5c0c5e11341) (w 0xab40f84b83862a 0x7425c2c5bf0416 0x752012c02f004a 0x2e1e033816d0496)) (q (w 0x2df25c4c55109f5 0xfac2b64b7d8a42 0x160c4d44b8b8456 0x2e3e2478428971b) (w 0x1d7a5c8c5930eed 0x164c3b64b938b2a 0x199c43a8378972b 0x215e1b28856972f)))))) (q (q (q (q (q (w 0x3ac31086411485 0x67c1434a4380c6 0x2634172876f1733 0x134c35888750b92) (w 0x95c521875d07fa 0x23ba2e4c48f052a 0x95c3b98287032e 0x23c1954b9b852a)) (q (w 0x24445cd408f80fa 0x185c047432b891e 0xe9c1e68449071a 0x78400184d309a2) (w 0x48408f87710eca 0x1c04338862d0d72 0x1f82001c4970e06 0x215c3b74025804a))) (q (q (w 0x1da429184a1011f 0x56402180dd03b2 0x564291808e83c3 0x1dac001832a811f) (w 0xa5404785a30bd6 0x1a5406a87690942 0xe14a802503c2 0xcb4335863f0369)) (q (w 0x1de4001875d047a 0x87418d87630e82 0xc1c4e983190442 0x251a001c2e5052a) (w 0x96196866b0c7e 0xe3b9800311dd 0x1d720f0c0cd0d29 0xc5cd832b9486)))) (q (q (q (w 0xf3653e80e68007 0xa544f182e50166 0x2c3a0f0c0a303c2 0x1de418a8b13090a) (w 0x10f43b485c906ca 0x11043b589d70ee6 0x17260f0829504ae 0x185e3b7851f1729)) (q (w 0xc3bb89210b92 0xa1c18a85f48b93 0xc941958773037e 0x76430f896e837f) (w 0xab419488b10cd6 0x95c3b9828705ca 0x139c0554741852a 0x65c0cf86951146))) (q (q (w 0x2dd40b887410096 0x17240df8a430eba 0x78432c89d70882 0x2ae12b82950006) (w 0x21420dfcb950eed 0x23820f0c06306ca 0xc1c57045c987fa 0x1d8c521875d124a)) (q (w 0xa5412b87730156 0xd9428386668157 0x56421e87690652 0x33434a81a90ede) (w 0x25243b1892b018a 0x274c0018773124a 0xb9414a82570516 0x1da2001c0ab12c2))))) (q (q (q (q (w 0x5644ef40ab887a 0x292a30bc6170e83 0x1f720abc15702b2 0x16343ba4765819a) (w 0x1dda3eec0030ee3 0x1c223f0c7dd059a 0x8bc12081d100ca 0x23bc34a8a6f0332)) (q (w 0x1db40b98b75018a 0x95c3b987650b1e 0x1f743bb80030eea 0x1a563f087630526) (w 0x166c376864502ad 0x1f7624284288e13 0x17123f0c1a51349 0x14143b74851891e))) (q (q (w 0xc38487749147 0x3b2001c6950eba 0x8f40da469580ba 0x197c3608504836b) (w 0x244623a85be8e13 0x2d4a495c58904e1 0x56413c496f90b6 0xc3b0896f134b)) (q (w 0x25bc220877492df 0x2cf433189749487 0x123c4ef87790d8a 0x148c047876f090a) (w 0x168a047c1590b46 0x23c3b049758a4a 0x290c3b582a10006 0x188c288408f8156)))) (q (q (q (w 0x5644efc2790cc2 0x23c3ae80030ec2 0x23c4b78774811f 0x292e35f8740811f) (w 0x9e253ec24114dd 0x123c0554ae18cc6 0x177c3bc82f111ce 0x1d840ac896f0eea)) (q (w 0x23c521876b0006 0x228a047c2cd0ec6 0x228e0ac85570ace 0x10e20dfc08f037d) (w 0x168a473c5dd0b02 0x1b0430b496f8bca 0x26943b046178cbe 0x23c3bb86170006))) (q (q (w 0x2e4230bc43d0ed2 0x271419d4a43811e 0x39c07580b300a6 0x1dcc4d286610c46) (w 0x1d840b982a1011e 0x2c9c3b7433b8006 0x1db2587c5c5131a 0x1c0a19dca430676)) (q (w 0xc3b0815915c2 0x5662f38b628007 0x1b7c521c3fd0af5 0x1d8c11e81b50c8a) (w 0x185c428877902b2 0x1dac001833b0eba 0xe21e87690882 0x1d8c0da8a4b0c79))))))))) (q (q (q (q (q (q (q (q (w 0x185c2ac877902b2 0x10f43b4833b0eba 0x2c2c0df41b58006 0xc2ab81b50ede) (w 0x1352001c4410ed6 0xc3b841b588c6 0x2e4c001c08f0eee 0x6fe1f1897a811f)) (q (w 0x155c2b9433b8a2e 0x1d8e19d88948c2f 0x10aa3b4c5910ee9 0x228c2ea477186be) (w 0x16944818429090a 0x2ec3918b8f0ef2 0x1b04311890d01ce 0x1dcc4d2865f0cc2))) (q (q (w 0x23c3bb80030ebe 0x1dce2cb876c8e47 0xcaa3bac6b9122d 0x168c39187610536) (w 0x1d7a195c4410ed6 0x1db2391c0030b2e 0x1de42478723161e 0x23c3bb832b0bbe)) (q (w 0x1ac443a84410ed6 0x1de424783fd09a6 0x23c3bb832b0bbe 0x2e3a047c4410ed6) (w 0x14943b9432b90de 0x1c8e04780030ebe 0x1d043b7851f0ee5 0x1d740ab863d0d7e)))) (q (q (q (w 0x23c001875f0e46 0x55e1228988811f 0x1da231ec2f70651 0x23e001875f011e) (w 0x2aa391c30b15dd 0x27e4196408f811e 0x1d7c04787688157 0xf0410640038006)) (q (w 0x83614a89e2811f 0x1e0a23cc14b08f1 0x14c436347418b4a 0x1d762f787f68d8f) (w 0x9521e8c49d07a1 0x27a2129c25303ca 0xfcc1e842558636 0xc05c8a1c87a3))) (q (q (w 0x1d862f088e48ebf 0x1f223b4c29b0b45 0x11b4510476b887a 0xd94215476d88f6) (w 0x1dce1b285028edf 0x162a3bbc81b14c1 0x163c41d47798b4a 0x192435484a28f07)) (q (w 0x1aa610c85628947 0x201a3fbc5931065 0x1d6a437c4970922 0x21be437874b091e) (w 0x162a451c5670a35 0x159c2ee45cd8b9a 0x278e2c78808934b 0x20424f4c4a10851))))) (q (q (q (q (w 0x16344094a1d93c6 0x147429b89949497 0x29862ef88e4932b 0x15cc2bd81f50d8d) (w 0x2226444898c95c3 0x1712587cab1064d 0x126c2144b278932 0x126424e88aa8937)) (q (w 0x10140054b538006 0x178451e4b91880e 0x2e562c284229727 0x2e6e26983a709a1) (w 0x18122fdc0030bf5 0xc2fe46058006 0x180e00186028bfb 0x193a326c0030c99))) (q (q (w 0xc325464f8006 0x180600186008c97 0x22aa0f1c00303c5 0xc11848ab8006) (w 0x293e0018a4e8463 0x2de2002c0030009 0x112c26140038006 0x2e761f888aa96f3)) (q (w 0x652497c2f7125d 0x1a925cfc6030c72 0x28408f46518ca2 0x2e86432828a8d4b) (w 0x13940cf85210a2d 0x2e9653b87029747 0x1f0a497c2f7125e 0x1b825d3c7c514c2)))) (q (q (q (w 0x203c008800b001e 0x2eae302838c9753 0xca419782e70461 0x76401381d28463) (w 0x2ebe2c185be975b 0x266a5d8c9350a35 0x1a8c23240af815e 0x5e427e44658c8e)) (q (w 0x7940f582dc82f3 0x1234243868e9337 0xa240cb89129767 0x1772489c29b051a) (w 0x228441f4bb5862a 0x1d92450c2ef04ee 0x3342114bb78526 0x1b6e0c386da9773))) (q (q (w 0x14725ddc4410985 0x1b6c4a34bbd833e 0x2efe29c853714b2 0x20ba5e0c9370375) (w 0x11c4bd4bc38b22 0x2f1e29084f6978b 0x14525e4c58d1065 0x14dc5e5c517009e)) (q (w 0xddc5a34bcd8a72 0x2a9c18884c2968f 0x2a9e1cf839b106e 0x8da5e7c5910f51) (w 0x151c4554bd1887a 0x2f56220880e97a7 0x2f5e29d85351221 0x175a5ecc5d7106d)))))) (q (q (q (q (q (w 0x165c3d44bdb8bce 0xa1c584828897bb 0xe6c1cf8bd09613 0x7b44ce4395872a) (w 0x2f4623a880e873f 0x2b8a5efc36506fd 0x2b8e12b85390a76 0x1b5c32288dd177d)) (q (w 0xa1a5f0c57d0dbe 0x6ec0c381611266 0xd7c28d49338372 0x2f961af842c97c7) (w 0x2dec27a4be78a3a 0x14d40f48be989ee 0xd7c49e41e98a72 0x1b41ad803297d7))) (q (q (w 0x2fbe1ad84fa97db 0x12442ee831d0ea9 0x2fc629b853b090a 0x175a5f9c1e91035) (w 0x226c27b4bf585ca 0x14d40f781ed1036 0x14dc5de41ef8a72 0xd9419e489b8a72)) (q (w 0x20dc25e85dc977b 0x2fe612b828697ef 0x1d52332c0d70cc9 0xb9417782f117ee) (w 0x21025fbc5370a76 0x14ec5fa4bfb90aa 0x27b436f4bf58a6e 0x18c0dd49ed9486)))) (q (q (q (w 0x141e28386e297fb 0x22aa027c04f06f5 0x14d427b455d8aba 0x24845ee4bff8a72) (w 0x2fce490829b17e6 0xcc4407891b0fa5 0x175c24284d705ca 0x16fc22b853714c2)) (q (w 0x6aa198c53b0a6a 0x20945e6c517179a 0x99c32986bf13ce 0x1ce440d80bb02c2) (w 0xb4c3d481e90f1e 0x14e40f6839f0546 0x20dc5f987bf0a6e 0x2f420f4c8330662))) (q (q (w 0xca433786b9123a 0x14ec29a85bf08ae 0x1efc0f487d305e2 0x20cc198883717e6) (w 0x7b429b8bcc83d3 0x16543d443318a72 0x2f62600c29f179b 0x14dc29d82e505e2)) (q (w 0x7a41508bcc97b3 0x62c11e80249807 0x300c3c78331104a 0x7a460087d317b2) (w 0x7a62d18bf30f7e 0x156442887750e01 0x179c41b8331891e 0x14e429b81c1104a))))) (q (q (q (q (w 0xe540f485f1101e 0x70419888248be3 0x177c41b85390a6e 0xe540f485eb101e) (w 0x29625ecc7f70e03 0xff41b280631782 0x1f4c11e843d1002 0x2ffc3c7815b0be2)) (q (w 0x20945ec881b03de 0x203c29c853715ce 0x20cc5e681e90bca 0x180c31c41ef8e02) (w 0x2f0622085f48bcb 0x7bc38085f103d2 0x7be1668bdc83d3 0x13ea2f8c15b04cd))) (q (q (w 0x3b420f861d0982 0x1e3c03185390a6a 0x2ec0f7881b0a4a 0x14ec29a85bf03d2) (w 0xb343d482d30e72 0x2a9c5ed41ef8bda 0x130629b853b106e 0x24fa0f7c1ef0fed)) (q (w 0x156442886fd11ba 0x1e3c21283650982 0x132428f88250a4a 0xe540f481ef1036) (w 0x7be0f4859d17aa 0x203a260c4971111 0x121417284d71236 0xe6c29b8ac10bae)))) (q (q (q (w 0x7a429181ef0fa6 0x14ec29a85bf08ae 0xff424784cc8737 0x1dcc36186b917a2) (w 0x20dc1ca855908ae 0x14d429d85bf0736 0x1fdc0f48523104a 0x16740f485251036)) (q (w 0x22ba1cac1e90f1e 0x247c53082e5090a 0x14fc5f0439b8bbe 0x13360d984e90a52) (w 0x13ec322815b0375 0x237c269834d0d7a 0x290a26bc5390a6a 0x237436c8a590a02))) (q (q (w 0x94196866b0cda 0x135c24285dd05ca 0x133440d851f104a 0x14dc29d839b1066) (w 0x18c1fe823d03d2 0x960f787d3072a 0xb944fc86451265 0x2afc24787bf115e)) (q (w 0xe6e03183fd047a 0x1904322866d0155 0x1ea41cd8a0a8157 0x2ac0dd84e902c2) (w 0xe6e11e806307fa 0x15641c386831485 0x147c27d8825069a 0x6ec0ad839b1036))))))) (q (q (q (q (q (q (w 0x18c01288370156 0x8f40f485390a6a 0xff40f787d3072a 0x150c2a088aa804b) (w 0x7be4b5832e8157 0xe56178872d1139 0x2632012c02517a9 0x921cdc36511b6)) (q (w 0x2472012c1e90b42 0x9a448e41e98d72 0x1336024837a84d3 0x9da26bc0251785) (w 0x3444ad470185ca 0x1352396c41104be 0x1ce61fb83870756 0x1bb23fbc2eb0b8d))) (q (q (w 0x29bc417481b96ce 0x1e3c11e88af804a 0x14ec2f7891091b7 0x18c1c348df8a6a) (w 0x1f4c46f8bc89223 0x203c012882f11b6 0x15645df882491b7 0x1a1c37686450af6)) (q (w 0x166c37486d90dd6 0x246e1fe8025105e 0x2674499c4d70f51 0x7b448d823d0fa6) (w 0x20bc2c6878f11b6 0x14d45b748db804a 0x2bbc3e94535906e 0x236c41b8537115e)))) (q (q (q (w 0x944178bc905ca 0x134c22c89f6915f 0xe7c49948db89a2 0xcb41cfc7d30b1a) (w 0x22bc2cd86ed0ce2 0xe7a457c025105e 0x20bc3c788af047a 0xd7c44d439f804a)) (q (w 0x109e4c68427104a 0x1b8c43a8855073e 0x1efc012882f0b36 0x17845fa478f85e2) (w 0x1f4a3c7c78f106e 0x1994423482591be 0x14e629c853b12aa 0x1efc43a8855084d))) (q (q (w 0xe7c2cd86e31502 0x1e3c29a8025105e 0x2002213c833104a 0x203c21385358876) (w 0x109e012882f0b1a 0x15ca332c23b064d 0x1baa3c7c57b03ea 0x166a3bac59b0eea)) (q (w 0x1dd42134825936a 0xcfa213c025105e 0x17842ea489b852e 0x15ca29bc5370a76) (w 0x2edc29c453b875e 0x135c3d4829304ae 0x12843aa839f05ca 0x109c2428537106e))))) (q (q (q (q (w 0x2f5c2f787d30652 0x1bb4338880f1066 0xe7e012882f0b36 0x17bc41b8a970fa5) (w 0xe7c3df8bd70bc2 0x20bc2cd86ed0cc6 0x14d44078833004a 0x2fc441b439f901e)) (q (w 0xe413c44d7891e 0x14bc527891c8a6b 0x109c243848d0fd2 0x1184549452f8032) (w 0x14ba29bc3fb09aa 0x1efc07380eb0a6a 0x70c331842709ae 0x1bac35c85370dda))) (q (q (w 0xe7c012882f0b36 0x115c48e439f9066 0x135e5fb8328884f 0x1efc26b899d0fa5) (w 0x7b41cf880115c6 0x20bc2cd86ed0ce2 0x944178bcf004a 0x96012882f0b1a)) (q (w 0x7b61e483cf06fd 0xbac326439f869a 0xc2444d44d785ea 0x14de1758b528a5f) (w 0x142614681870a11 0x135229cc8751319 0x1ecc2cd475588ae 0xf4c1e4857a8f53)))) (q (q (q (w 0x1ece2588b928793 0x27aa3dfc05d0375 0x1f4e3e187590522 0x1ec43a48a3d0fb1) (w 0x58e0b182668fd3 0x1462400c23d13f9 0xc1c0f8480f8352 0x20be01282890602)) (q (w 0x7600c801d0375 0x1420aec15d04cd 0x945c1483380fe 0xc560128314906f) (w 0x226e17482f30c95 0x22be3d082cd1025 0x15f246fca510f4d 0x246e4fb838d075a))) (q (q (w 0x1762499c30b1451 0x159c3b0495b8616 0x26362a7817c8ec3 0x7c2182c0250609) (w 0x9418141f1804a 0x23de01288f68607 0xad21d0c0250741 0x9448142b5804a)) (q (w 0x252601289489207 0x2492476c02511d9 0x944cf4925804a 0x21c60128870933b) (w 0x22c24cfc025134d 0x944f048b1804a 0x26d601289e4934f 0x27ca477c02511dd)))))) (q (q (q (q (q (w 0x9419149e1804a 0x241e01289068647 0x1e724c0c0251301 0x94005479d804a) (w 0x936012824c8017 0x42007c025001d 0x9454a4011804a 0x26ae01289aa93cb)) (q (w 0xcca4f5c02515a5 0x945894333804a 0xafe01282be93e7 0x1d724fcc0251621) (w 0x945c2475d804a 0x229601288a494a3 0x244a549c0251721 0x945da4913804a))) (q (q (w 0x2a9e0128bb0952b 0x1eba012c0251269 0x24d63a28799141a 0x15f20b4c1f702d1) (w 0x7de2b985630466 0xc2c506c9a91611 0x2c3774ad384ae 0x2c4606b828c95c7)) (q (w 0x1932589c23d0af9 0xbe42514b6f85da 0x1f2a17cc0031156 0x4436744a3915e) (w 0x4435748af8016 0x4400786d09707 0x4fc3824b858016 0xc12382ca150286)))) (q (q (q (w 0x249250ac33f0592 0x2b8a50aca150486 0x2292571c011001e 0x4434b4b918582) (w 0x229419f4b938016 0x178c16882c1060a 0xeb61d685729763 0xb044da88a50fe5)) (q (w 0x2ed618f81f08fe7 0x2d625dbc2590641 0x3c5c14b598a42 0xd9c2154b838016) (w 0x269618f89a4977f 0x24a5acc17316b1 0x46c0938903048a 0x214049412780da))) (q (q (w 0x2f2607981f09787 0x5360a0814d0e91 0x420b2c62f02c9 0xc4c0f8462f96b6) (w 0x2e4429743138632 0x247c1f384c28a5f 0x3c0094b91924e 0x247a009c00b0022)) (q (w 0xfbc1c34bcd8ace 0x2e4e0078b92979f 0x7c2457c00f115d 0x85c0ca43018602) (w 0x2c425e8c27904ee 0x51c2974b11833a 0x22944d3452f8bde 0xc025eac2d10582))))) (q (q (q (q (w 0x35c3704301860e 0xc6445b46e181a2 0x2df44d18ba2916f 0x12a42578ae297af) (w 0xc4c2ff81f097b3 0x1426172850897bb 0x240a5f0c5610ae9 0x2fc62c3828f0632)) (q (w 0x145c4d183191651 0xe9c1bf4b29912a 0x35c06887ee874f 0x148c19d851897e7) (w 0x2fd64d185168677 0x140c5fbc88d0edd 0x15ea5ffc7a50f8e 0x20bc1914c019296))) (q (q (w 0x762601c25713ae 0x8a44d14c05978a 0xa342918865112a 0x168a603c28b0b0e) (w 0x5bc4b14c098a46 0x101420386f09817 0x1836306842a981b 0x138a607c4af0de1)) (q (w 0x12c42a985bf076a 0x28aa608c5a50bc2 0xd8458e4a2b80ca 0x224c3b74c1387a2) (w 0x148c2b38ae6982b 0x1c744d58758982f 0x13dc1dc85549833 0x307633886de9837)))) (q (q (q (w 0x2472446c88d0ee5 0x177c45e4c1f982a 0x28ae1258a2a9843 0x12341fa836b1099) (w 0x1f3c2f3882a9847 0x309e2f685a2984b 0xcea5e9c54517a5 0xc4458a4c299372)) (q (w 0x17c1208aa09857 0x2216442891c985b 0x3aa617c56b0bb9 0x2ef430d4a839506) (w 0x129c25686f09863 0x30ce12c81f0895b 0xb9437dc6fb0edd 0x8d45f04c35967a))) (q (q (w 0x30de02b80e897c3 0x177250fc365143d 0x2eaa61cc1391716 0x67c19d4c3b86ce) (w 0x30fe1898912987b 0x2dc414685d110c9 0x225c1974c41833e 0x2102621c4d5112f)) (q (w 0x148c620488d911a 0x311e0c38278988b 0x312606880d70d5d 0x2c72625c52116c9) (w 0x210258ec365067a 0x2bfa420c3fd122a 0x226a48ac573069a 0xc5c2ff46318c62)))))))) (q (q (q (q (q (q (q (w 0x17c12081ee8bff 0x2bfe18c828e83df 0x1da24b5c96b0651 0x3d408d4c4d8a4a) (w 0x314631b8bb2989f 0xdae1b6836b1755 0x7c25d5c6d90af9 0x2042629c24b048a)) (q (w 0x1f5444585ef091e 0xdb44874c558b62 0x25ec28e436d8322 0x2dbe1738b6e98af) (w 0x31662b3831f123d 0x12142478a3d1075 0x1284499883a98b7 0x316c3ab4c5d890a))) (q (q (w 0xd7c4294c5b8922 0x15cc4a584d298bf 0x270e03089c29297 0x1764630c2d10609) (w 0x175c1f3892698c7 0x6fc55e4c658b4a 0x290e36c8a42837f 0x932633c1871321)) (q (w 0xc240a1833f0582 0xa7c14c879698d3 0x249c18f88ee98d7 0x31be1fa8a4e98db) (w 0x31c657785671369 0x263627a898d09f1 0x2bba639c8a503b1 0x159c28b4c758ace)))) (q (q (q (w 0x31e610f87e098ef 0xa1a5facbf50a31 0xc1463a4c7b8602 0x9e263ac9b505a2) (w 0x195413347098e12 0x14be29787448cab 0x31de0f8802518ed 0x2ed263ec00702f9)) (q (w 0x159c41b4bb5862e 0x32062b6891e98ff 0x1244641ca3d0e85 0xc4c1d04c85890a) (w 0x153424085be990f 0x2fa62bf8be89913 0x18c5564c8b8b7e 0x323e1da8552991b))) (q (q (w 0x16fa640cc651901 0xff46464c8f991e 0x2bfe0d28afe9923 0x145c28a81a912f5) (w 0x80c4b14c938ade 0xf1e54983c6992b 0x263264bc5c30af5 0x24dc46a4c99869a)) (q (w 0x1f8200ec019003a 0x156c2ae49378ace 0x226644c832e8abb 0x315a64dc23d1309) (w 0x22e04580890456 0x309a1ddc02d0775 0xa7450a4c27853e 0x311614d8c44942b))))) (q (q (q (q (w 0x1fca62bc5e70ed1 0x95c5db47f3852e 0x2b4e1488ad2976f 0x2aa5e9c53117a5) (w 0xd0c1b540ab8a62 0xdae299855c8687 0x2f42045c2230115 0xfcc60940018002)) (q (w 0xd061a0891a8abb 0x2f5248dc13d1455 0x27f41a04a2b8bde 0x49e09e81268683) (w 0x27f6493876114a1 0x1bc25eacc6d0641 0x67c5944c138ad6 0x31b62c1828e9653))) (q (q (w 0x1e42607c4a9181d 0x27245ee4c9d948a 0x31fc47749c98626 0x3d409a4bdd85ae) (w 0x2f562ef8bd4993f 0x30be25f831f185d 0x139428f856515cd 0x101620284e29943)) (q (w 0x187c651c53501d5 0x3296333866b10b6 0x329e11d82350c9d 0x2302654c56912f5) (w 0x35c35d4cab891e 0x161c12e8c76995b 0x32be0cf8315050e 0x2072658c22917ad)))) (q (q (q (w 0x21a40734cb38b2e 0x32de220883a996b 0x1e8265cc5971011 0x32f63d58cbb8882) (w 0x1e2265fc5971041 0x5845344cc18b2e 0x331611e8cc380c6 0x123c6484cc79042)) (q (w 0x124451e874e9993 0x33141fe8c8d090a 0x177c661881c991b 0x3324663823d191a) (w 0x1af40e180e6991b 0x24c4662c4d31987 0x21ca663c3fd084a 0x12146414cc98a7a))) (q (q (w 0x177c66184d315f6 0x32343c883fd198e 0x323622088089907 0x1e1a663c597103a) (w 0x33363c88ccb8882 0x320e6418c9b0ef5 0x331a646c5971919 0x320e6418cbd1906)) (q (w 0x25f2667c5a70aa5 0xd7c548497d9906 0x1a144c884f91523 0x29a4310818702b6) (w 0x147c27280ed11a2 0x320e4be823d00c6 0xcba484c40f1211 0x8f464e86230cde)))))) (q (q (q (q (q (w 0x240c2c48a2499a3 0x2fcc1ad80c90846 0x320c6684c87990e 0x24c444384d29907) (w 0x2e4a443c4250f2a 0x2e4a668c46d08f6 0x32542a681f11212 0x32842ef8cd10b7e)) (q (w 0xff444385a5126e 0x147c66681c10aae 0x139464187910efa 0x3004269488792fa) (w 0x24de1858c649213 0x121424789331041 0x3b40e186bd09a6 0x254c2cb806307fa))) (q (q (w 0x124449a495392fe 0x2ab449ac485091e 0x254c4bec06307fa 0xa643e54953910e) (w 0x21f42d184410f6e 0x323465d4c018b62 0x1244662495392a6 0x121449989309907)) (q (w 0x17c634870a991b 0x32346418aad0e86 0x11043c383fd084a 0x1df43bf82990bda) (w 0x121424787e8991b 0x30041fe8c83155a 0x123c55647e98a3e 0x18c1fe87e91102)))) (q (q (q (w 0x147c6008c8d0b62 0x1f145038b3c8fd3 0x320c5568485091e 0x168c14c806307fa) (w 0x147c60087e90bda 0x1fa64438c8d12a6 0x267a30ac6150c71 0x109422149538292)) (q (w 0x1fa4646c4c9133f 0x69454689ac999b 0x21d43ae89b50672 0x14f44f849ad8c36) (w 0x29a42be834d02b6 0x18c11f84011386 0x2d44057858a9387 0x4e409b80d104fa))) (q (q (w 0xb044da8485010a 0x1d5c18489ad05a6 0x1d7463a883b0c4e 0x1c6c4f487d51022) (w 0x215463a883b1386 0x188436c86850c36 0x1f542f78cb309ca 0x1eac64e881108ea)) (q (w 0x1fa43e08ccd0f22 0x292407640af910e 0x16443cb427d80c6 0x221e10588728fd3) (w 0x2be057827d15f1 0x1eba13ec5970d4d 0x6940f849ad8b22 0x2926043813893e3))))) (q (q (q (q (w 0xd5427d4af9895e 0x148c3b44b518a9a 0xa6c6228c06993b 0x327462d4ccd833e) (w 0x30f4026889499a7 0x334c65a4c3d8a46 0x2a162368a8499a7 0xab466ac21d03e1)) (q (w 0x30f40fe8587050e 0x148c14d8ccd03a6 0x13945e34cd7833e 0x16ec66b8597103a) (w 0x1094133815b19a6 0x188c0734bc7815e 0x2f1c66cc65719a7 0x1b845c38312978f))) (q (q (w 0x263c0c28cd6970f 0x30b43898b871326 0x161c272828705ca 0x327445d8c07187a) (w 0x20443e585230536 0x2bc0cf8425178e 0xff42478cc4970f 0xa6c45d87af178f)) (q (w 0x2e1c3d587a10a46 0x11ec4574b87815e 0x249c2b28a5108da 0x1f142d285b1174e) (w 0x2e9e2428916915f 0x317c3a348af915e 0x22bc0cd8c591146 0x215435e8b8f0f8a)))) (q (q (q (w 0x148c073861b0386 0x177c5e387c4915f 0x2e1c3e087b7115e 0x17ac64e48af815e) (w 0x13942038552970f 0x1ecc59484e30afe 0x14846594c07828a 0x335e2428cb498bf)) (q (w 0x11d40f7871b180e 0x67c3b14c07970e 0x32d45f085368ec7 0x22cc36c8163079a) (w 0x20b4073861d0c42 0x207429e83a30fda 0x15fc27285bf0aa6 0x20ec60380d70ec6))) (q (q (w 0x1f543d584250f66 0x17620b1cb8708ea 0x20ec17285a519ae 0x188c337863d079a) (w 0xfe42b9453781ce 0x2d4c36c80ab0f67 0x8ec24c849d0b86 0x32d431082f505d6)) (q (w 0x20b407383cd130a 0x317c0b142eb8fda 0x1eac3ea85370eae 0x2fc43b14163970e) (w 0x324a17ac19f000e 0x2be426d858702ae 0x19418989c9051e 0x259c17a87ef1236))))))) (q (q (q (q (q (q (w 0xbd60a285e1033e 0xbd44cd8bd71965 0x17840f7871b084a 0xbd65c387d50f56) (w 0x1d8c27282eb1039 0x1f5421282f501ae 0xbae5c385e11076 0x1eac1758b8718bd)) (q (w 0x128465a42eb970e 0x178441d82eb0eae 0x1f020b1cb8702c6 0x2bc45781630882) (w 0xbae2f68c9c82c7 0x231a17ac4250886 0x21a407244db87fa 0x1c6c62e805f0a6f))) (q (q (w 0xbd4515875d0eae 0x3022175c29705d6 0x1f0417ac2a30bda 0x58e057816305d6) (w 0xbae236847b0025 0xcbc076822f15bd 0x22be11d84d690d3 0x1a7a093c067024d)) (q (w 0x225248dc4e502ea 0x2d924b3c34b068e 0x259c140831302da 0x2e8a140c0d701a2) (w 0x44c2114adf9962 0x8ac43881310772 0x16244328baf112a 0x240c1898aff0b0e)))) (q (q (q (w 0x11d40cf814105b6 0x21543b88b7c8227 0x39c2c7861b0f46 0x221c63f48718b22) (w 0x11d42f08af99206 0x2bc4388162970f 0xca4457832e815f 0xe342a087b290e3)) (q (w 0x12844604541964e 0x178425889fc8f67 0x180c43848af8b4a 0x58c05787e893fb) (w 0x58e30d80e6815f 0x1bba3f4c475115d 0x11043ea4baf8186 0x186c42d8a9717c3))) (q (q (w 0x2fc653380af01ce 0x215454b8b8f0f95 0x2fc4073861b10b6 0x22bc41d4bf1815e) (w 0x11d42208c078eae 0x39c30d885b0dee 0x2ac40e4c5f97c2 0x74a63fc5210ae6)) (q (w 0x31fc197822f0be2 0x121424685dd0aae 0xff448e84d3088e 0xa94408883b0b4a) (w 0x187445982731656 0x188c33786210db2 0xb9c17281c30d7a 0x9e40c3827705da))))) (q (q (q (q (w 0x317c073861b10b6 0x17c60578a6717e2 0x20543eec7dd1679 0xd9c1d5838098ff) (w 0x18dc1fb819509aa 0x121c246864b1156 0x99c0f9832e8703 0x14d41c084289927)) (q (w 0x2cac3258637032a 0x20d45d38b3c832b 0x9e427f8c93032a 0x9dc17682e705ca) (w 0xe0613b82e518fe 0x1a1433786bd0be2 0x70c459885b10aa 0x187430d86210c46))) (q (q (w 0x2fc462f81b301ce 0x17622f8c0af14ce 0x1af413b82e5174e 0x39c30d81c310b6) (w 0x222c3e587d90b4a 0x16c45f88c5f0be2 0x10aa2f8c0af14ce 0x14840ea403f807e)) (q (w 0x942cb815b103a 0x2fc616882c104ce 0x4da62fc2a31811 0x1394480801101f6) (w 0x10a440e8569090a 0x19c2cb822d0fde 0x2140e781c700ca 0x28ac12789b517e2)))) (q (q (q (w 0x102a07dc5ef18be 0x2404271851b07ba 0x2074242835f09ca 0x71c2cb886d0856) (w 0x1c6c19c8bf1039e 0x1d5c3138a2b01f6 0x9e44f482e5030e 0x22cc42d885504ee)) (q (w 0xc94073861d0c36 0x17bc62f84750992 0x8b45e4813681f7 0x20420e3c3dd07b6) (w 0x20ea07dc0fb178e 0x17c417a80fb18ea 0x249a07dc0af14ce 0x177c43082e5174e))) (q (q (w 0x70c65586bd0f5e 0x11043d080e70c36 0x299c05780fb0f56 0x19843118a4481f7) (w 0x1bdc60345f18f22 0x21b62f88475152e 0xf3c2438341070d 0x18c4af8c9107fa)) (q (w 0xb9c176864f047a 0x1a1436c815d04ee 0x186c31088b310b6 0x21b440880e70c3a) (w 0x57641687910faa 0x9dc54b82e518fd 0xd0630d885b10aa 0x18744598c9b0701)))))) (q (q (q (q (q (w 0x19bc310868510aa 0x2a5c0e186bd0c46 0x1104073861b10b6 0x299c07d80af02ba) (w 0xd7c4c8897e8703 0x1a1413c893f030e 0x291430d862110b6 0x11041c0877f0f96)) (q (w 0x3ec53380af02ba 0x1a1436c89c282bb 0x17407486211966 0x189c19f82c113fe) (w 0x17c413b82e505fe 0x17bc2648791064a 0x17623a8c751076 0xb945c78c711075))) (q (q (w 0x186c42d885504ee 0xa9c02e881101ce 0x2bc07d8a6704e6 0x3a6220805d82ba) (w 0x39c153c8451239 0x2f1c63a87948703 0x1c64c45f18f0e 0xd7c1f1897b0706)) (q (w 0x139428f89910a2e 0x2fac4c848459012 0x21145c787dd1042 0x9dc13c82e5030e) (w 0x216c42a86850b2e 0x2914031861b0c42 0x2bc07d84250be2 0x176074805d02ba)))) (q (q (q (w 0x1743bd8c9b0f31 0x25f43d040af81f6 0x1dec05783250882 0x299c07d805d0f56) (w 0x180c31b800080bb 0x325464540af8c96 0x102c549835c81d3 0x147207dc3b107b2)) (q (w 0x3ec01289e507ba 0x3ee27182db0762 0x108a0a6c14d0e55 0x15fc2c085a701f6) (w 0x11d42718c8f058e 0x576007897a81f7 0x17c6394899b17ad 0x148448d8bf30225))) (q (q (w 0x2ca2089c7c10eae 0x13945be8763009a 0x164408947dd8a42 0x145c1f1815c8227) (w 0x108c01283550a32 0x13942c085a90b4e 0x1644408415d8a42 0x15fc5468be690db)) (q (w 0x2072480c85510ea 0x44c2f8497d8b22 0x170405d859712fa 0x11d40ae411380ba) (w 0x7542078aea9387 0xf8c10f89b9001e 0x2df45d18bd70ec6 0x1ec24ffc52109ca))))) (q (q (q (q (w 0x9408989ff11b2 0x270c2df8c89058e 0x13942908c950be2 0x2cc212859712fa) (w 0x11d402e80bb0b82 0x17c62c8873a8227 0x17c2089c11310d9 0x8f43a1497d8176)) (q (w 0x138c0a68141065e 0x2894481414d991e 0x160c2cb87b90e9e 0x166c3768671029a) (w 0x160c512414d88ea 0x5042718903191e 0x11d40a687c10eae 0x240c0f28c86829b))) (q (q (w 0x5342c887c10eae 0x121423a80bb12fa 0x536154805d0942 0xd5400780110689) (w 0x18c435497d86b6 0x108a4e1c5910f22 0x2c4f280110692 0x5344e149e5801e)) (q (w 0x2f402a89fc829b 0x5342214055816e 0x44e64684250226 0x199c30d805501d5) (w 0x5362cb873280ab 0xe1c1c2834f1875 0x27f601d842c9387 0xf1a4ffc04d0519)))) (q (q (q (w 0x272409b8bf301ea 0x7940a08085048a 0x248c4e143c78632 0xf1c38d840100be) (w 0x5043ee881d1206 0x1264250849d0eae 0x2f42e08425090a 0x1cec3f6882d016e)) (q (w 0x13643ee43c78176 0x170421281411966 0x213a4e1c0bb0e76 0x21c2515c05706ce) (w 0x1d5c5158603172e 0x1fb43ea83c71386 0x2f42c887c1105a 0x17042fb805d016e))) (q (q (w 0x32a428c43c78226 0x27742c3886501ae 0xd124e1c1a5144a 0x97c06b842306b6) (w 0x240c51289dd0b12 0x14b44e18902951b 0x13644e1c141151a 0x12844608054951b)) (q (w 0x2cc2128a8d0eae 0x1cec3f6882d08ea 0x1f043ea87910176 0x17dc1e382a90b22) (w 0x15602e81130b82 0x1cea089c4c90885 0x2ec1e3c59105a6 0xd4a02ac05500ba)))))))))) (q (q (q (q (q (w 0x1d7c4384a938cea 0x1e6c3d38aeb80ae 0x1bb433881c301d6 0x1c9c3cc8b298b36) (w 0x2e8e507877a972f 0x1543d58b9700b9 0x5043ee80fa972f 0x4a42c48afe81f7)) (q (w 0x16fc1dc83c10846 0x12145ec89011206 0x67c2cd86e301f6 0x3ee23a85c1084a) (w 0x270c37184851181 0x109407d82a90b36 0x1d143cb805d0166 0x11d43d5879911b2))) (q (q (w 0x1e8207dcb9700aa 0x15407d87dd991a 0x206e11e881a81f7 0x17c38684df02ad) (w 0x240c075814100a6 0x1d142cd86ed0386 0x2406594872711b2 0x1c9c48082a91519)) (q (w 0x10942fb84751652 0x1e5c2e0805d0166 0x1eac3cc88d90e8a 0x1e8207dc0fb00aa) (w 0xc9449a84a10a5e 0x14443bd452f904a 0x1e5c2978ba28bef 0x15602a80fb0f56)))) (q (q (q (w 0x11fc2d3840f1299 0x15a45f1842a81f7 0x21404c80750de2 0x32cc2908903048a) (w 0x121407d8c0d0282 0x198448683790eae 0x1cec54b86630e06 0x20441788c2d0e36)) (q (w 0x10a439d89030336 0x2e3c54b8661121a 0x1f5454b8661121a 0x8f455f40fb8b22) (w 0x16443ea87910a5f 0x1b8a07dc0bb01f6 0x1e64480c59b1576 0x15402e80fb0f56))) (q (q (w 0x17405d83c701f7 0x24d61728a80878f 0x1e8a4e1ca810dc5 0x14f405585bf02ba) (w 0x170c27183ef0ae6 0x11d421284850932 0x26d410789c305f6 0x23040a3849d05a2)) (q (w 0x215436c89e90e8a 0x17bc2cd86e30dd2 0x1b8a055cb2b0166 0x2ac3d0859b1956) (w 0x3ec1e387ab1746 0x1cc202ac05d00aa 0xa414040ab9956 0xcec2c38b95050e))))) (q (w 0x67c3a686e101ae 0xde43b48ccd0536 0x11042128c010f6e 0x21545c788750a46) (w 0x148c666876881f7 0x3ee05980fa82bb 0x57461e84e5198d 0xa0622085990f6e))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,11438305440069153259539),(1,2576128490155799620174094440783916),(2,19949194611137382822494212),(5,119860593524869),(7,119860593524871),(8,119860593524883),(9,981897982155915292),(14,3578974621465344909317),(17,515044718053547161499015979150),(18,1040433780048076967),(31,188022327140359),(39,126457663250599),(42,9335169521010294644823),(46,1139537711398051860),(69,8523413693229088104591),(71,16913375373),(85,15238019496971051130908),(87,4516322870451773063211001960486841058456551428),(95,1612482187558133839),(96,968373436358566035),(116,5192923327529889708911492072898728),(123,9224371956933029240979),(125,68626527348589968958806990470206898197),(130,981886983952621719),(137,16644751457),(147,5131994374424140835061297017135237),(148,67405731727066671241920652),(166,125354794983452),(171,62870599741582824055120008),(172,1148554809747972277),(174,1121523313090568342),(177,3375124),(178,14315123785353289572356),(179,10773348927599102173188),(180,10773389486384832880644),(188,8707908163811694452869),(201,10846928735012546469894),(202,263428914341566775888561648077682767080676116606025767),(218,1585335794821365789),(223,591805464999363113123472277638),(224,9187550532977523703905),(225,3547417),(227,34730280319139297086324911542025560206),(240,463924093771915295),(241,1769972931565568044),(244,28790497372),(246,180326282944580),(247,4362240017),(248,12483674284),(251,911234490275600572310266429481),(252,15385070972624821321740),(262,1121500773102297223),(266,210015244132399),(280,14906410421716555063337),(283,981902380337037398),(294,106115355779217),(297,105564995911824),(298,77380661335251488196714671),(308,53332488126472),(318,1026900988382969909),(319,1121523314164293758),(320,75264155630635955371032629),(339,18858385500),(344,1135012671294636187),(346,9445602261634255151261),(349,124258908332187),(351,9445602261633114284177),(373,1139532215585308700),(378,1139547610426122409),(380,144295676237479092629783422816950273032236),(384,106115691372716),(385,106115691282591),(386,140200686117036),(390,3416349),(393,105015642783903),(394,140200551833772),(400,633902378470167539338148495518),(401,76773873924016205959708820),(405,572010484829003831),(408,69825901371479),(409,1148557006153908384),(413,75264155684703894810968198),(414,27716673606),(416,695798775823961747594892812343),(417,262474421489161483201370275844),(418,108311694327940),(419,109411205955716),(420,116008275722372),(421,124804368744580),(424,1477236207812411397),(425,1459221259950268420),(430,125358017388676),(437,33551491928950896100589612),(438,56630687752199),(439,99143944944950097314693188),(441,8191322758109539254407),(444,1720444882482896927),(445,126457663250566),(448,6510313492),(454,15053020595190753755202),(456,112709740839044),(458,69825297129527),(459,113809252466820),(461,69825901346903),(462,120406322233476),(463,180333128179791),(464,8523251547150365327510),(467,1477231810236170308),(470,1657385141381210181),(477,108313439338637),(484,202316515500080),(485,1585320400517718047),(486,4362584084),(488,227057674674255),(491,495452590168531014),(496,14966907031),(514,77379554490089513927573649),(521,1139531116677685405),(523,572013781887467568),(531,23624130657),(535,170980367065158),(539,6198817630840223883304),(552,5152286701149998147341654684778638),(562,262472305979671133941301526556),(572,8301958157414907936913),(589,188022595969055),(591,122407650373614628820762655),(593,1008874492694888500),(594,105785658223679725256687646),(598,9408956494009484279928),(608,572013784035098655),(614,126457663250575),(619,14905541226988472623148),(621,8523620439),(627,15436906723),(643,207264854622246),(644,886420685468218481171663208511),(648,2293801),(663,69823350890537),(666,170427993366535),(667,51682885140488),(668,227057674805342),(669,1657385142253649997),(672,67798376576661560823769888034120122434),(677,13429788191944442740780),(681,9445872513899271258316),(682,138554371571884),(686,69824827482120),(689,13503584176538181550126),(694,131407076245678),(695,139654017433774),(727,1144052860663316666),(740,53332488536072),(741,4685968444013859700798),(742,9482775003198496850098),(754,1328598175166021636),(760,136349911261212),(763,153943708860468),(765,1769950938648330244),(766,1787965337157812228),(767,77077212197062438848536726),(768,1751958533056086060),(769,1823994134176776196),(770,1842008532686258180),(771,99516138307731),(772,23690649608),(773,138004615659676),(774,56630687875110),(775,226505905651804),(776,3547445),(777,2629640),(778,2416911),(779,202326179414096),(780,2891817),(783,3449113),(785,3514649),(786,125356406186036),(787,9150310206077084893214),(788,3547421),(789,2547999),(790,3547423),(791,631417430230410524706970222739),(792,2150183025642303197664776273780740),(795,3252519),(797,3350823),(798,175930383802399),(799,3449129),(800,3481897),(802,3547433),(803,14352044320389790793794),(804,14499618272979467206722),(805,1783483730447679532),(806,1819512527466643500),(807,1842030525603495980),(808,12876304794493026664514),(810,154484940767252),(812,1121496924677243028),(813,2548009),(814,3449143),(817,3547447),(818,175926223028269),(824,3547457),(825,3187055),(827,3252549),(828,3318085),(829,3252551),(830,3318087),(833,3023177),(834,3481929),(835,3514697),(837,14942340130748496445506),(838,3285359),(839,14610298737421724516418),(840,3318109),(841,3318111),(842,153934379515921),(843,756685010740740136),(844,3375145),(845,4362469384),(847,1044961022799282309),(850,10551960982613777358867),(851,1026900988382969956),(852,13503584176538181550119),(854,864771401797632064),(855,1134987379439861884),(860,3514721),(861,1143994578694602878),(863,3383655),(864,3481959),(867,307042076661112988414421516332),(869,963850593599782998),(871,819735405523927094),(872,1035908187637710950),(876,3481969),(877,1071983720074371111),(880,8264965591174996852832),(882,3088705),(883,180876911181872),(887,810728206269186100),(888,1117012568181407864),(890,3416445),(891,170428664832031),(892,210563859578960),(893,56630687809591),(896,20805312567),(898,725166955476254736),(900,60480052191270),(913,1148557009173881015),(918,100615985537171),(924,1585447395251560456),(928,77078282130749907755303060),(938,193528878342224),(942,9335065917328413089937),(943,1823994134915096582),(944,9408979015306290380975),(945,70126220951341721758015622),(946,828761849185247365),(947,69824827285535),(948,1153058409375260841),(949,136902083264576),(950,1139532215585603648),(951,22952075351),(952,22952861783),(953,196819964190807),(954,8120967262),(955,1026940575633997924),(956,1148557008368713906),(961,139654620758117),(967,202317522141229),(974,9408668240540568223894),(980,8120705086),(985,227057674674207),(991,1333091880732491793),(995,1035926876180766772),(1001,623980117149097099099533393950),(1006,1117015864970502196),(1007,991299),(1008,8781695141208258961583),(1009,16913301625),(1011,15302295673),(1012,1148557008704381087),(1013,486442088821719057),(1015,1116972980930379896),(1017,9445872482560169549984),(1019,1720444884026400827),(1024,202317320691753),(1031,8560329705973257527431),(1037,25300574249),(1042,8120942679),(1047,7121271975400583823510),(1049,59847953106111429574983815),(1051,9445881522748464226476),(1055,175926222970911),(1056,463924094242095191),(1057,140204578291884),(1058,3657666619691253345022654584600287157351612424),(1059,855785096552554646),(1060,120960373129285),(1061,67707446749699107198189704),(1062,436900846740570182),(1063,51682885550088),(1064,1720444884026662999),(1065,1540284404713701407),(1066,3383639),(1067,56631157776422),(1068,463922444504588329),(1069,3383607),(1070,34088551759880),(1071,4161200136),(1072,4161200148),(1073,1720444883153903647),(1074,1071984270166614182),(1075,210015244574782),(1076,792366258510066849786397990932),(1077,6308945928),(1078,136354475016245),(1079,1144031963700273247),(1080,1819630179841818689),(1081,1153061709319864540),(1082,3383679),(1083,1148557009912430812),(1084,71334740735372763992096820),(1085,1157564209166024768),(1086,1157562001754161216),(1087,1157565308677881920),(1088,1157562001888608320),(1089,2555846082063747991168796903096350),(1090,20871651420),(1091,1153061709319733421),(1092,572013784035213392),(1093,1157494381789249600),(1094,60480052510807),(1095,9408668240539762811030),(1096,9408668240540568117398),(1097,2892119),(1098,8560329705973257527465),(1099,23689961520),(1100,436900846270685232),(1101,14610298723676822274079),(1102,1720444882952658999),(1103,4685968442362645954608),(1104,4362526751),(1105,9408884439712303276198),(1106,106115355779241),(1107,70126220762169645747732615),(1108,226505905651792),(1109,262470492037476332793191841836),(1110,109413554888838),(1111,9408979015306290364575),(1112,105015844151461),(1113,3416373),(1114,8781695141206178586793),(1115,6789226074075533926550),(1116,210560839303216),(1117,1148557009912398008),(1118,1153058409375244457),(1119,9335052421375286984858),(1121,53332622934103),(1122,53332622893136),(1123,69825498636368),(1124,18790817809),(1125,27716411430),(1126,21476286529),(1127,139654687866966),(1128,26391030841364),(1129,19931865136),(1130,180326417072136),(1131,3449175),(1132,69824827367455),(1133,123323420671528301392281666),(1134,3449161),(1135,68176902094900),(1136,436899746759098376),(1137,436900846270726152),(1138,1153061709319880926),(1139,77077802650529023699435670),(1140,4362469417),(1141,27649646686),(1142,9298203974172413624516),(1143,16980025518),(1144,77682818845547915690410132),(1145,436899746759081992),(1146,115461875466333),(1147,9298203974172413624453),(1148,828762948898160788),(1149,9408965508355497320607),(1150,3023129),(1151,138550679355445),(1152,69827109068855),(1153,16979968157),(1154,194072325898302),(1155,9445881522744840347829),(1156,495449291633590320),(1157,62870636653085369849487502),(1158,3514711),(1159,47833453879334),(1160,180325276221481),(1161,9187334333253415149718),(1162,111230362923552006816268357),(1163,23623114846),(1164,23689961534),(1165,1044962122512277637),(1166,23623114844),(1167,1153061709319880894),(1168,1153058409375260853),(1169,2695176),(1170,12953493678),(1171,1153061709319749822),(1172,53332622893126),(1173,950360688592978068),(1174,138553766936629),(1175,69825498456095),(1176,9371909852130196578344),(1177,1148557008100139191),(1178,27717525559),(1179,9445881522746383933623),(1180,3578983638010448625672),(1181,139654889193525),(1182,180326417088520),(1183,180326417088553),(1184,1612349146650828841),(1185,9482770505089715798069),(1186,180326417088580),(1187,162730942472230),(1188,12148129949),(1189,495455339148984400),(1190,75566055071195379098968221),(1191,9408830389920510238877),(1192,92370050818182),(1193,77378373727311667630678161),(1194,137454121574547),(1195,100067639189659),(1196,43985162895368),(1197,9445881521098123124919),(1198,11275468809),(1199,53331011903508),(1200,1121500773102297238),(1201,9335097462319832473764),(1202,2433032),(1203,70126220757662196286144644),(1204,8560320698774472663204),(1205,35738288816136),(1206,2629652),(1207,1148554809748234424),(1208,1396151622304055327),(1209,138555176681568),(1210,1153058409173942441),(1211,9187442420738211446838),(1212,138555176222816),(1213,117661570228358),(1214,125908712800453),(1215,125357210992693),(1216,77378373754333815486283921),(1217,180324604715016),(1218,4362469396),(1219,18790645765),(1220,62870636662092569238446216),(1221,53332622753800),(1222,626467786025566774630070681732),(1223,1144019871287582878),(1224,1121523316177813670),(1225,117658348609669),(1226,77077544414117043620905126),(1227,633897540553135672388972970128),(1228,9150553435095270719608),(1229,105565197295772),(1230,12953436317),(1231,16644833367),(1232,9445881521098324426911),(1233,139654017376430),(1234,9408965504507206557855),(1235,77379554359465331444252831),(1236,77378373727311667765043360),(1237,9445602261634590695569),(1238,139650057355385),(1239,1044962122310148135),(1240,8523251547150365376687),(1241,8120885318),(1242,16980123822),(1243,9408708773487305965734),(1244,1044962122310688903),(1245,8560320698771720708229),(1246,1153061708313157822),(1247,77380661366797577248817318),(1248,180333128056840),(1249,25300549687),(1250,1022418282630906004),(1251,1477224662806372369),(1252,549700692145356836058130727057),(1253,1135012670959091868),(1254,8449437547608159715461),(1255,1076461478293684399),(1256,1134986279256465449),(1257,828762948898250902),(1258,4685936913315822444552),(1259,828761849185280148),(1260,1148555358832672879),(1261,828762948696850495),(1262,67102172214685994126139542),(1263,3691323430),(1264,9445881505701738938527),(1265,125359358943328),(1266,8412706209390170570900),(1267,1612358492499664937),(1268,188025011888159),(1269,1148557009911996597),(1270,495449289687285808),(1271,572004985794330655),(1272,1040433780786299047),(1273,77380661294714143680905388),(1274,1720444882482872351),(1275,15053020599039849799746),(1276,77380661294719091550183581),(1277,21475369001),(1278,1540282755445760007),(1279,7342659926432953974919),(1280,3547144),(1281,7121271975400583717014),(1282,1585336894333083677),(1283,869299739899117598),(1284,77078171589914098054824056),(1285,1026920227353051177),(1286,5192866369290580291373765932417184),(1287,991273),(1288,139653278580857),(1289,2293909),(1290,9445881489759290073248),(1291,125357211459648),(1292,125358687854678),(1293,9150589481488032718968),(1294,136354744500320),(1295,196821105041495),(1296,981897982156210240),(1297,53198639737299335484866695),(1298,8523224525002509770911),(1299,62870636594536924620849285),(1300,1148557008100139198),(1301,6308945927),(1302,869299193969549462),(1303,24696938576),(1304,118205620953129),(1305,1126024165750907027),(1306,9150553421901131186296),(1307,136354743689336),(1308,138555109965944),(1309,8117535719684710203400),(1310,9445881522747390484639),(1311,139104261415079),(1312,9298127387684947132540),(1313,233653603672112),(1314,18790817812),(1315,106115019800604),(1316,67103020796430335752716433),(1317,138553498476640),(1318,119687567288490562035482690),(1319,20605184100368234123130393486312914948),(1320,9445872513898734149806),(1321,991240),(1322,544958097450631176),(1323,120960709066900),(1324,180325276237865),(1325,175930383802427),(1326,175926223003679),(1327,18790817799),(1328,1148557009912447198),(1329,120960708026389),(1330,9297974246605583335548),(1331,991252),(1332,216195324518236168),(1333,207262640013320),(1334,990910128676315293),(1335,8120705072),(1336,138551350992960),(1337,6510313513),(1338,238052790771771),(1339,29058670654),(1340,122060220711062),(1341,1333157301674344456),(1342,8120705041),(1343,9335169515514481582200),(1344,27716468791),(1345,5369266184),(1346,1139547059999326328),(1347,138555109081189),(1348,1914056232663285768),(1349,18858041382),(1351,1585447395251576900),(1352,180333263233032),(1353,1747451636101980164),(1354,9408965508355497320620),(1355,170432825663543),(1356,2941239),(1357,122408425186410819356295234),(1358,119688342092277903713206338),(1359,26391030841352),(1360,35738289045512),(1361,53332622835720),(1362,1585335794821480477),(1363,71939646596761015184359593),(1364,1130504673687797908),(1365,999917328870326343),(1366,436900846270316552),(1367,99515802632220),(1368,21542453303),(1369,138551350829120),(1370,138553767493696),(1371,1026900988382969981),(1372,1134987379439861861),(1373,227057674494007),(1374,70126220951332925597876358),(1376,9445881521098660233422),(1377,9445881522747927675086),(1378,1144052860663341242),(1379,139654889193573),(1380,139654890029182),(1381,138553767673942),(1382,125358687887446),(1383,2293767),(1384,4685909887870774411272),(1385,633902377621486702610177392800),(1386,1400642026651025416),(1387,139654017458350),(1388,130307430326404),(1389,70126220726137000102527111),(1390,10551960984264655495182),(1391,9371986446865275478185),(1392,7464233776522707283905759834374210),(1393,981897982156111924),(1394,75264413966151874183225470),(1395,9408961004756541432034),(1396,3088737),(1397,792320012448423157349642051593),(1398,188031454339142),(1399,1148557009173881022),(1400,24025817167),(1401,495449291499372592),(1402,68915560935102388437680260),(1403,120960977502356),(1404,77380661434351573135712413),(1405,1585320400987488287),(1406,1121526065091354820),(1407,8523220018653901873302),(1408,6752265023136403062824),(1409,815243901531111464),(1410,9187519006128649724039),(1411,136900472651816),(1412,69520245219352135872135336),(1413,1121527164602982497),(1414,1153058409308528824),(1415,35738289102896),(1416,7010591510957722427527),(1417,1657384041869484073),(1418,9408965514402811355326),(1419,572013783363747857),(1420,22012264465),(1421,1035925232349929606),(1422,56630687957000),(1423,68725987041367),(1424,1126026915805282482),(1425,554659404806624811889342906504),(1426,18790916125),(1427,1720444884026613847),(1429,67),(1430,193529012559952),(1431,1148557009174118590),(1432,21475369005),(1433,9445881514501254799550),(1434,70126147096801536703266948),(1435,9445881514501254660255),(1436,25300754502),(1437,1585320401323089951),(1438,1148557009912316094),(1439,4362584119),(1440,196828621234246),(1441,1657385141381111849),(1442,423374102791970842),(1443,8523395679382683246727),(1444,71637304344289428509073540),(1445,9408970018003512787175),(1446,2293777),(1447,1720444884026400823),(1448,1139536614974398628),(1449,2576128491667288936085707345477676),(1450,238048629940255),(1451,9445746397715199426717),(1452,1040457421158785193),(1453,9408852908469007302810),(1454,202317522018321),(1455,16913375436),(1456,2695489),(1457,1153058409375342773),(1458,70126220762173494038659208),(1459,29058670640),(1460,9445746397716004733009),(1461,9445746396612466040913),(1462,1148557009039925468),(1463,14905446628856175190060),(1464,8523224525002509721750),(1465,9408663734191356371094),(1466,1031424932129874068),(1467,139654017433777),(1468,8265145769249180598430),(1469,887308094182588581),(1470,1040457421293019305),(1471,1121496924677243037),(1472,9408979025751650582687),(1473,1135026966690889852),(1474,1035947774888738918),(1475,9408979015306290061469),(1476,8449626711987856973988),(1477,16040902799),(1478,77380513590157164810723488),(1480,633902378470176560832933511326),(1481,981897982156013608),(1482,124809335308436),(1484,8523251547150365376681),(1485,193520556818509),(1486,2150175605558518084890695901233196),(1487,252559716987521837668862312452),(1488,71939646596753318401589398),(1490,25703227454),(1491,23624147041),(1492,1008926177124515936),(1493,233653469315120),(1494,8560118009301034123397),(1495,6641535013599545688116),(1496,9408978994412817555616),(1497,119687567288493311217205314),(1498,140200551743647),(1499,633902378470167539337812926622),(1500,990907379897245829),(1501,9187482971285390737566),(1502,27716804695),(1503,22951944199),(1504,1157564759124418752),(1505,53199193144132843315757192),(1506,117661570228361),(1509,1071984270166999175),(1510,9445881522747994521775),(1511,180333933264904),(1512,11438305440069153259526),(1513,37782953658532082238308398),(1514,631425893781113018884086481077),(1517,9408965514403885097150),(1518,9445881522747994464437),(1519,1477237308465479748),(1520,123707944009792),(1522,188029843783767),(1524,75868803088981791333515432),(1526,69217054412140212074381445),(1527,1062975421308764293),(1529,9150409306713055330424),(1530,9371990951566763212966),(1531,24092926039),(1532,855785096552554662),(1533,227056064118871),(1534,162730942472228),(1535,1035926877724401716),(1537,9371774752393350267028),(1538,574468863360720706075104714918),(1540,1153058409308160169),(1541,9335097462319832473769),(1542,9150598490336890331256),(1543,9150598493085333971064),(1544,77078356079878331784495263),(1545,77078171661973341225738360),(1546,23690272855),(1547,9408961000907847622825),(1548,633901469562022396683805245456),(1549,76170886956420411942076580),(1550,3023169),(1551,56631359144023),(1552,9408979025202364457129),(1553,56631359103055),(1554,9482747976646218530880),(1555,1139547610493231285),(1556,616564265785070718620582330505),(1557,9408965514402811355295),(1558,4362584081),(1559,1148555357825917087),(1560,18858434647),(1561,99517816225964),(1562,77078356174452266839498807),(1563,18790645767),(1564,631424986385772032009985843350),(1566,75264155684703895750516887),(1567,9187302802008508194966),(1568,636378257774015576790543966358),(1569,436899746759057456),(1570,77682892871240829436764310),(1571,20805115959),(1572,9297983259302731743356),(1573,69823915520293541906776200),(1574,1153058409173934249),(1575,66499000473372251483439244),(1576,89162190343223924555874370),(1577,102266461036689),(1578,77682819079699906169593920),(1579,9408961001455388909737),(1580,9445881522747994398879),(1581,633901773822614611312606175319),(1582,626472620400485963268558086175),(1583,1153058409308233897),(1584,140204712665279),(1585,9445881522749269852353),(1586,1153061709319626942),(1587,1121523316177813543),(1588,77380587377133459648798865),(1589,1121502422502916148),(1590,1130507972356915350),(1591,168797668231353643618488548762674710757380),(1593,70124818818631641123307656),(1594,140204712976577),(1595,77077581330138582339649705),(1596,8560329707621518287023),(1597,7121271975400583823526),(1598,810742502202318983),(1600,9445881522747927412910),(1601,436896997979709460),(1602,5192928284426173528085037966876712),(1604,9445872513899338244253),(1606,16643792983),(1608,53332622516244),(1609,11807303351597028188180),(1610,1139538264443338925),(1611,13577375647635077586992),(1613,4362412052),(1614,1153058409308151977),(1615,67103463518288104782012566),(1616,1148554809681158351),(1617,170443093237767),(1618,21542395911),(1619,1842030526073356337),(1621,227057674756183),(1622,76773541770015293968515198),(1623,77077581330115492394139817),(1625,136354743648309),(1626,6308945940),(1627,139653077254264),(1628,125359358738485),(1629,136901278040116),(1630,98964100350004),(1631,139653278580789),(1632,125355600289832),(1633,2891796),(1634,53332622835732),(1636,1153061709319733357),(1637,136900472733736),(1639,9445872501804106473676),(1640,1139532215585407016),(1641,3514388),(1642,105015844151468),(1644,2531348)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2743080,get4 s2743080 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2743080 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ac4140848f122d 0x15402e842501f6 0x2ac247860e81f7 0x3ec22b847f0e62) (w 0x15402e80bb0882 0x3ee11e88e88157 0x6ec0c381611089 0x1e1a140c787128e)) (q (w 0x11043e583c781f6 0x2ae05580550c1f 0x2aa422c48f11d5 0xb4c39840ab89b6) (w 0x2ec65588c18882 0x2ac05d88c1108a 0x2cfa055c05d00aa 0xbd43e5884585e2))) (q (q (w 0x190434282809183 0x18c54b823d0cbe 0xb4c3e542818f0e 0x2ec39884250502) (w 0x17402a80ab1182 0x22a2055c0550882 0x136c05542819956 0x110426d87a08157)) (q (w 0x15605580551153 0x110c2c88b871075 0x2ec02a84250be2 0xb943d440ab80ba) (w 0x23a62b385d71183 0x1edc2d289030bc2 0x2ac3e087290f8a 0x2ae02e80bb00aa)))) (q (q (q (w 0x1f2c3958b870fb1 0x2ec02a80ab0f62 0x31d439f40ab80ba 0x15405588eb85a6) (w 0x1c82055c05d0176 0x164441d48af915e 0x198c38085d6951b 0x166c48186ed0ace)) (q (w 0x2afe2f085a50faa 0x247c594c5671205 0x178455f8b3f05ca 0x1542f8886d151a) (w 0x2ac475805d0176 0x2ae02e80bb00aa 0x2be22f8cc591205 0x15944be486d88fe))) (q (q (w 0x2ae64680aa91d7 0x134c5cd803b18dd 0x214c24d8b3b01d6 0x20d43fa886f0eb6) (w 0x199c41f449b884a 0xc40148b64951b 0x30f406b86bb172a 0x148c14d815d01a2)) (q (w 0x2afe16987d88063 0xc457cc79501f6 0x2ec39f847f084a 0x264c0c240318166) (w 0x2df40ec8b650496 0x148c14d815d033e 0x18c02f87950e3e 0xc40554b3b80a6))))) (q (q (q (q (w 0x3aa018c05500ba 0x1af41af81c31676 0x109443784d3109a 0x110440a803107fa) (w 0x1022018c0550156 0x2cfc03a82e5038e 0x9140ab819b0126 0x4f4481808503ca)) (q (w 0x55e029805f0e3e 0xb9c1768b310329 0x19bc35e827704f2 0x70c42d88550d0a) (w 0x3ac30d86210c46 0x6cc41a84ff02ae 0x110417a87d9102a 0x2ec39f80ab15f2))) (q (q (w 0x15401887c500ba 0x243435c849a82af 0x1bdc55f41958c46 0x55c3ad81950cc2) (w 0x205439f80310f8a 0x2f405d80550b62 0xc602e80ab0882 0x1c9407d8c750e55)) (q (w 0x177c64e886d0176 0x18c1fe8aa282af 0x1c8439281958922 0x24362f887308937) (w 0xbb43588b9f1195 0x121459f8a2b09a6 0x2982515c88713c2 0x28aa55fc565097e)))) (q (q (q (w 0xbac63a872b01f6 0x2ec27f872907fa 0x316459580b7017a 0x11042ef890d0be2) (w 0x17c60ab8abf0176 0x1cac486cb550d79 0x126c1fe82f509a6 0x1cc439487210922)) (q (w 0x1edc45087ca8937 0xe4c2614a2b8e9a 0x2ca45854af9871e 0xc845158af90aa6) (w 0x126c23f82d3058e 0x16942ef81570be2 0x2ec21284410062 0x1f72018c0ab00ba))) (q (q (w 0xc402a87af0fd2 0x166c574891c8157 0xb1e23d8ae282af 0x1c9c24289fd0ebd) (w 0x8ec5c385d90c9a 0x1e5c17282e905e6 0x20fc194832f01d6 0x1b8c33881c310aa)) (q (w 0x1e6c3d3859b0dda 0x31d43cc85e10b4a 0x1eac02a87af00ba 0x17601880ab0e8a) (w 0x1e8424887750f55 0xc4055874500ba 0x2ae2ab894a80bb 0x14f44f0891f090a)))))) (q (q (q (q (q (w 0x16c443c888714a2 0x126e1fe87af0b4a 0x126c163c46d058d 0x177c2cc8abf18b2) (w 0x32742fb449b8f5e 0x31d43cc883f0f2e 0x1af40e186710bbe 0x12443d783fd09a6)) (q (w 0x1e8402a849b0e8a 0x156018805d0882 0x293202ec4990851 0x126e5cd84d3140a) (w 0x226200ec01f0039 0xc8200fc3fd047a 0x1ecc33345f195f2 0x8f4120870a8f67))) (q (q (w 0x21e611f81b88fbb 0x32d244cca8b01cd 0x2fec34049fd8176 0x29362c482869457) (w 0x1bda594c58f102d 0x17c38d4b3b90b6 0x1a66540869896ab 0x2d125c3c40f0b15)) (q (w 0x27f439240a18142 0x21644fe8734968b 0x27f43944859968a 0x1ec04b485990b2) (w 0x97c4c980e10086 0xccc4db828d02a2 0x2d1659e8af90532 0x2d1442c82a312e9)))) (q (q (q (w 0x2e2c112821f0812 0x31d444385531902 0x31942428af908da 0x109459e8bdb1722) (w 0x318416985a50992 0x224e449885290b3 0x2d1618b831d04c5 0x121416989fd0299)) (q (w 0x33c211414d967a 0x44005800f0692 0x98a5c7c54d12fa 0x2962c58423014a) (w 0xb4c4398b8f0299 0xc4459e84b718ca 0x2e465228cd0829b 0x2e4417a87731709))) (q (q (w 0x1af435881c30d7e 0xbac05d83fd099e 0xb4c0a6845708f6 0x2cf425b848518ca) (w 0x16941888bdb0aae 0xccc092888e829b 0xbae1888b3d0532 0x155c0a68c7517fd)) (q (w 0x5362d2831117b6 0xcce2d2831f14a1 0x133e143818710ad 0x1d6a5c2c597102d) (w 0x19540764b9183c2 0xe125cbc0bb0cab 0x311c28c49239246 0x2f1e127871e9747))))) (q (q (q (q (w 0xd94487c18b121d 0x9ec54c89409793 0x2cf453082e50aae 0x2be42a949418316) (w 0x11b423d8ba89533 0x27ac2cb87a097af 0x2ec1a080e697b3 0x2e5e0b08b968683)) (q (w 0x1e844f5885f0f6d 0x20243c38063172e 0x9dc242842e972f 0xd942c58c2f176e) (w 0x106440584e711de 0xd043d082a11812 0x31941728b970b4a 0x2f5c23f87310f96))) (q (q (w 0x106617788608683 0x186c28d88550ee1 0x10be42e80eb030e 0x248a3b8c4a1109d) (w 0xf5a42ec84f16d6 0x13525b5c557090a 0x8a5cbc3f708c2 0x293a5dbc0990412)) (q (w 0xc443a14bd78172 0x2f9e2cc899e97c7 0x27025f5cc6118c9 0x166422149c187fa) (w 0xca411d8b6e97e3 0x5c0854bff865e 0x18a40e180b901da 0x42e3288466802f)))) (q (q (q (w 0xd4a314c4c917cd 0xff449e837f00b6 0x158c0ee86c680b7 0x1b3402d836503ee) (w 0x14cc32386490cea 0x14aa02dc3fd15c2 0x56c27d84fd09ca 0x15f40dd834d0a7a)) (q (w 0x18611f8061138e 0x1de20eec5910f49 0x1184527453384ae 0x194600783488c93) (w 0xd4a363c68b17fd 0x6e1c2837f0036 0x1d22366cae90b35 0x221a499c7471266))) (q (q (w 0x23944f085650eda 0x2e8a3b6c5a5134a 0x2e5c36349c786be 0x15cc1d7810a93c3) (w 0x27664ec857295d3 0x1bac35c8ae909a9 0x1f12574c6e90db2 0x3446564ba38662)) (q (w 0xed41d884f49803 0xb1463b4c078812 0x31be31489e29877 0x2ce62cd83651671) (w 0x283c3c54b299652 0x103c4a74c719672 0x31fe06b828e929f 0x2ffa1a8c05906a1))))))) (q (q (q (q (q (q (w 0x322e0738c878ebe 0x18e42fd875f130d 0x2bac07545fb8c6a 0x7724c3c0e70c73) (w 0x322a0eecb39059a 0x322c3dd4aeb9946 0x3ac059805716ea 0x323e41187e501ce)) (q (w 0x1e9464782d90e69 0x1bb433881c30b22 0x2ca40ee87cf0b36 0x1efa0eecb3918e2) (w 0x2c0457f47bf847e 0x14443bf4aff8e86 0x1bb40e187e7059a 0x2cc5334b298b36))) (q (q (w 0x323e507877e98e3 0x1fa63a187e90f29 0x8c2457c8af0e7d 0x2d405c8a5f0c06) (w 0x1fa440088af01ce 0x2ff2118c475107e 0x19c411847e9847a 0x1ba436c86ed0386)) (q (w 0x2aec118c2d90b36 0x166c37187e703ba 0x200659487df18de 0x1df43ca85e117b9) (w 0x1f9c0ee89fb115f 0x31bc2cd86ed0ce2 0x1c92400c8011652 0x297e3c682d9130e)))) (q (q (q (w 0x297a5eeca010dd9 0x19c43f38801141e 0x1f7c2cd86ed0386 0x6a463f48019652) (w 0x285c16687e694bf 0x75413581d8942f 0x178447488ee9653 0x1cfa474c75b0b4a)) (q (w 0x2bae595883515d6 0xb9457585a51701 0xb6441f88e90f52 0x1bb40e186630ce2) (w 0x1f9c63781dd0b36 0x166c3718abb142e 0xa4c5fc48e9942e 0x1f142f08bcc9577))) (q (q (w 0xb1401288ef1576 0x1ca25c0c8c105ae 0x261e59587bd130e 0x944c388c11575) (w 0x19c416b82c505b2 0x2e042cd86ed0386 0x1f9c63781dd11d2 0x772400ca171002)) (q (w 0xb3464748e980aa 0x2404118498791d2 0x261c47481dd1656 0xd9c42e423197ce) (w 0x1f743af814500ae 0xcbc438874301ce 0x1e0439288af11b2 0x1bb40e186710f1a))))) (q (q (q (q (w 0x166c474881b0b36 0x261c0ee8be708ea 0x206e47482d90462 0x2bfa42ec17b17dd) (w 0x22bc3be88d904ae 0x1bb4338885d13f6 0x23bc40d85bb0b36 0x2f9c4c388e909ca)) (q (w 0x8c611881dd1002 0x2ca404c8053179d 0x1c3c1228145010a 0x23bc01283bb169a) (w 0x16ee1a682c505b2 0x219440dc21f03a9 0x22be01281f11372 0x1a1c4f485bb0e91))) (q (q (w 0x1b8c37581c310aa 0x1484605859b0dda 0x1f641668b5909ca 0x13941668c0b1876) (w 0x2f9c11888e90a42 0x2baa2ddc1dd1002 0x1bb433886630386 0x261e16c88450b36)) (q (w 0x19c40e1863910d1 0x1ef43e2859b0dda 0xb6401289870e52 0x13942908c0b058a) (w 0xd1231ccb2b02e6 0x21a612d8259115e 0x30ec2dd8b750c71 0x8c42908c0b11d2)))) (q (q (q (w 0x31c40ee880109ca 0x8c6117898483bb 0x222c4138c550735 0xe6c3e745bb8b62) (w 0x21ec2f68639891e 0x16ee2d8888b0b76 0x1e2c498839b0f29 0x2e12400c4250f0e)) (q (w 0x1dea43dccc11792 0x21ee43d87a51792 0xa64457c5290b45 0x25fc0a6885891d3) (w 0x5360ee85bb133e 0x20443e588e90f6d 0x21ec0ee85bb029a 0x21660ee8cb2829b))) (q (q (w 0x168c14c83310fb1 0x16ec42c85291746 0x32e40a6887b03ba 0x1f3c47487ba829b) (w 0x7742dd814d104e 0x31ac457414d90f6 0x21ec0a687ab0f32 0x134a0a6c1dd0b76)) (q (w 0xff46428859982a 0x1e2a457c0fb0efa 0x21ec0a688af01f6 0x20445ec87b6915f) (w 0x21ec0ee88af1012 0x22be07d880090f7 0x1e4243dc14d10f6 0x177c45748e981f6)))))) (q (q (q (q (q (w 0x21ec0a681dd11d2 0x21ee2208cb2829b 0x1eaa457c14d03ba 0x53445789878882) (w 0x316c3e0414d83ba 0xff4031890f11c6 0xd940ee88110f22 0x21342428c34915f)) (q (w 0x1e1c400877d07fa 0x121c3244a1786ca 0x238c470801d091a 0x24e41fe895f031a) (w 0x1edc3de8729047a 0x285c031890f0f62 0x22bc16689211656 0x5342d882d90a52))) (q (q (w 0x18c49148af86ca 0x20443c888e387fa 0x192250bc1dd06ca 0x24e405c88e1031a) (w 0x20d439f83fd12be 0x123c24684870fea 0x262c1b280630b62 0x6361b2806305b2)) (q (w 0x205450f8a010d89 0x177c4008063031a 0x77445785bb142e 0x19bc363418d829a) (w 0x121c311834f0c93 0x2a8c0758a83091a 0x24841fe87cf0f76 0x5340318529059a)))) (q (q (q (w 0x208c3f281dd104e 0x6343c588171016 0x2006247801e8fcb 0x1f942dd85df1056) (w 0x634413880b0f16 0x123c435418d83ba 0x199c30d8c8a8b77 0xcb42e187728fcb)) (q (w 0x1a2434086710d7e 0x155c242888c9047 0xb5c18a8837124e 0x29640a28b6890d7) (w 0x121441187570e36 0x20ec1cd8771162e 0xb343ea823d10d6 0xd940318bc90f82))) (q (q (w 0x11d40ee8791104e 0x634220814d031a 0x1a2c26b85c6829b 0x2c9c1fc83f30a86) (w 0x1b5437f8b430aea 0x156450f86bf0d82 0x209c3ea883b047a 0x1fb4416881d0f22)) (q (w 0x5342f585ef0bc2 0x2bea0a6c1dd031a 0x18c2dd418d921a 0x2c4c27581ba89af) (w 0x16ee1fe823d11aa 0x1b6434286411042 0x1a1432085ba8bd7 0x121c02d45bb8db2))))) (q (q (q (q (w 0x24fc2dd84d3079e 0x1b6435e873907fa 0x3ac31081c30d0a 0x16e59580630b62) (w 0x2afc3588b3b0e85 0x208e22b8cd1123a 0xb142f88c5911dd 0x1df441185f18aa6)) (q (w 0x16c3ca89eb0b4a 0x16e02a8325084a 0x267a2f8c5a50be1 0x1eda02dc14d00b6) (w 0x20544f585f10682 0x267c212805500b6 0x53202dc325029a 0xff4462434180aa))) (q (q (w 0x208e26d805a8be3 0x1d32435c2f11541 0x23bc1978a250f66 0x21ac3db829504ae) (w 0x1e1c11e805500c6 0x5344cf805b1046 0x1ece297878680b7 0x208e14381a511dd)) (q (w 0xa5412b8aa105ca 0x15403187b30f6e 0x5343c38815047a 0x1ece4cf805b0bbe) (w 0x15414a82571045 0x17ac31080ea9047 0xbc43be45eb9002 0x18c2f548018f2a)))) (q (q (q (w 0x53417288231002 0x1e5449882808bd7 0x8f4550428187fa 0x17ac212828100c6) (w 0x267c02d87b30bbe 0x16c426d888080b7 0x1d22140c05b133e 0x121424887d90eda)) (q (w 0x186c42a84291956 0xb343bf806301d6 0x534140805b00aa 0x17ae16680548503) (w 0x53402d82810f96 0x1a6a140c44100b7 0x1ece3ea876d847a 0x1543c88063059a))) (q (q (w 0x53614081dd029a 0x1e44140c0fb0fa9 0x144c1f1856c9003 0x16046368439044a) (w 0x28ba289c5d90bb6 0x31142d1482387fa 0x1ffa435c5230536 0x3344e648af887a)) (q (w 0x243621d87fe91c3 0x166c37486d91045 0x243440688af105a 0x243614c8a02915f) (w 0x2012490c43d0f3d 0xbbc5504939887a 0x273660e85789317 0x1e7a500c1dd0f91)))))))) (q (q (q (q (q (q (q (w 0x77421d8a038b22 0x7745014a1785b2 0xe4c1cc840a9407 0x65c64587b48817) (w 0x1e14075822d00ae 0x15cc589822f0aae 0x19c40e186d9065e 0x1ea437686e905ca)) (q (w 0xfbc20580850b36 0x1f6c2df853d09c6 0x102e2d3846b0ffe 0x1c42512c241065d) (w 0x23bc205814514fa 0xbdc3bc88068817 0x108c56c84ed0f52 0x3fc00480c5015a))) (q (q (w 0x103c22a840b0e96 0x16fc16281dd0e5e 0x169c50182cd1402 0x3fe21d8a1708d6) (w 0x7640e884ef0309 0x13b6253895a8817 0x1644277c4411005 0x1de621d82cd0f3e)) (q (w 0x1d5a501c4410e75 0x27f465e4a178882 0x13245018a170942 0x32dc3bc8147059a) (w 0x169c276877903ba 0x8bc4ea41478bde 0xc043ae833f0e36 0x1104413883b00c6)))) (q (q (q (w 0xfbc58e475d8bde 0x18c1cd848509c6 0xa644eac8271076 0xb440a384ed0eba) (w 0x169c23582cd00aa 0x1e42235c7790bde 0x13b62f784410fe6 0x1de40ee814708d6)) (q (w 0xb341a0414785a6 0x11ae2f787f30683 0x2e3c49b844113a9 0x11d416984ed0b7e) (w 0x11ac166805503ba 0x14aa0a3c5ef028e 0x16dc4d480e90532 0x160c2bf87f3136a))) (q (q (w 0x15423a85ef059a 0x1fcc1a08147059a 0x17ac41340e98bde 0x1c6c02f884f06ca) (w 0xc943138c5d029e 0x3a422081dd0992 0x51e2cb87fa81d3 0x200a074c0e90ef1)) (q (w 0x1fec22083418b1e 0x2eb403481d888d7 0x13944f8851c89db 0x1d76237894e8bd7) (w 0x1fbc20785ab1465 0x14642b281a112fa 0x148448d84e50a2a 0x162c10588428ef3))))) (q (q (q (q (w 0x1fbc0cd841104b6 0x1fce1f183750a2e 0x1fbc100804715b5 0x16ac2c5825b10d2) (w 0x13dc3f9897d081e 0x246c27281730ef2 0xabc63b47798a42 0x11c27981d50402)) (q (w 0x25f420785ab0b16 0x13ce27285210342 0x2d6c24289291021 0x103c20f85ab08aa) (w 0x13dc0b78c770572 0x14841bb880309e6 0x13942d5858b06be 0x115215cc97d081e))) (q (q (w 0x25ec05684b3083e 0x16ac2c582b90fde 0x246c272897d081e 0xdc428a40ad8a42) (w 0x3541a242b98aca 0x6407344f381ba 0x2fcc14747f381d6 0x18ac4b8486984ae)) (q (w 0x1401b803915ba 0x186c05087f301d6 0xde2488b3b0832 0x145201cc14f0135) (w 0x1a7a050c4e50a3e 0x1aba20cc17b138a 0x1004030462b8b1a 0x3fe25480fe80c3)))) (q (q (q (w 0x152e32786c90a95 0x2e82364c51f09f1 0x7940d283a10452 0x253e61880ea8743) (w 0x2d924eac0a301c1 0x39a4f8c29b0a46 0x280e05d89fd9862 0x1e7a50bca0b0f09)) (q (w 0x16543774a2f83ba 0x2a862cb86ee9467 0x24a255dc5df1901 0xeac1d34abf86ca) (w 0x2b662a684fa874f 0x4e41f283eb11cd 0x2b6e1fe81b491cf 0xdea56ec37b0871))) (q (q (w 0x2cbc2fc4aeb87b2 0xbec2e34afb8bb6 0x2c7606d89c89627 0xd14593cc7114ad) (w 0x166c37586b9084e 0xe441cb843b1752 0x10f43784b2f873a 0xe741c88397165e)) (q (w 0x2cee2918966965f 0x15ba5adc525156d 0x2d9628c8515044a 0x108a346c68d0d55) (w 0x1aae22b8463155e 0x18ae3f781dd0c55 0x2ea4355888504f1 0x61c45d896f0d5e)))))) (q (q (q (q (q (w 0xcec2918b650d9e 0xd1c1a2834b1676 0xe5c59782a10692 0x2ada442c39d0722) (w 0xe441a2834b11da 0x25be3578b5b0d5e 0x2b0255bc52511d9 0x2afc2d285df090a)) (q (w 0x11045d483310d76 0x8dc44286d112de 0xe741c88397165e 0x1a9c0a68ab8910b) (w 0xd1c1a58abd0a3e 0xe5c5978237110a 0x6024b7c39d0722 0x275c0f589cf0bd6))) (q (q (w 0x4c5578b7f1292 0x108a0c0c257052a 0x1aac241891d0c12 0x2d92304c1070b62) (w 0x14ce0a685330a3e 0x60429986090d5d 0x18c1a3834b12de 0xd141a488850d2e)) (q (w 0x11045d48b2f046e 0x6061ce8391072e 0x1adc35786ab1239 0x1aec367868513d6) (w 0xd94198890f070a 0x2ea41fe81810da2 0xd241a280630882 0xe441cb8b2f046e)))) (q (q (q (w 0x6064428697073a 0x60455045339466 0xe442d88ab70d4e 0x2102304c34b068a) (w 0x25d4242855308ae 0x1aec2d285df1582 0x1b442208ba90662 0x2cbc11b818100aa)) (q (w 0x1aae1ce8391072e 0x2aec2d281eb0149 0x2a5c23f82e50d76 0x280c331801304ee) (w 0x1ab4367842b0d42 0xd2c35582a30536 0xd943778349068a 0x182435780550da2))) (q (q (w 0xe5c59782370302 0x9f2009c39d0722 0xcc43688b650a3e 0x1bbc1a3834b0d76) (w 0x2ea459782370302 0xe741c883970882 0xbac07d86ac814b 0x247c0f5822504c6)) (q (w 0x2b042618b451576 0x177c4c6858b0a3e 0x14cc357814d0b4a 0x4c34b8441014a) (w 0xd241a2834b0302 0xe441cb8b2f046e 0x11dc2114013873a 0x8dc009862a814b))))) (q (q (q (q (w 0xe741cb8391165e 0x162c22980108027 0x21720c0c4e506e2 0x13ea13ec4e516be) (w 0xaea1a5c26b0c16 0x21a215dc6070822 0x8f4544439d8626 0x11de28880630c42)) (q (w 0x13e2299c5ab170d 0x8bc4f7883b015a 0x67c023837503aa 0x1f5427282a50ec6) (w 0x1de45ac40ad9006 0xdd43b3883a86eb 0x200c05682930f82 0x18843428382815b))) (q (q (w 0x13e4288834d00c6 0xd7c27280ad0f22 0x1aa40b48574815b 0xe0c31986d30042) (w 0x1a1436c849f128e 0x213c3b883f30c82 0x248c310823d07f2 0x144423b826500c6)) (q (w 0x2b429087910552 0x13a43f6882d0faa 0x2b61af880309fe 0x5a60008c510851) (w 0xaa62fe8bb30851 0x2b1a1bacbbd100d 0x58a24fc821059a 0x1f620b1c43d06ea)))) (q (q (q (w 0x248a1bac7af093e 0x42a24fc36507fa 0xdfc48e834f0b26 0x199c34086b113c2) (w 0x2afc6118487177a 0x1fd441a837507fa 0xd944108441102a 0x30fa1a7c43d100e)) (q (w 0x185403e43759802 0x1f602b805f0326 0xd440c986a50bc9 0x70c342803d01ca) (w 0x18b409083d500fa 0x1a8434e82e50432 0x214c267885707ae 0x95c1ba875b10de))) (q (q (w 0x1fd41b2834f0f8a 0x20843d782a10366 0x10f44038441102a 0x1f647785f4807b) (w 0xa840ec8245049e 0x249403e40e58882 0x486231873e80fb 0x21220c9c5931115)) (q (w 0xc942fa8a830b7a 0x302440a83fd0326 0x229a1a7c83b0542 0x16141a7435180ca) (w 0xd44072833b00a6 0x9bc03e82450336 0x10f422081731042 0x20ec29182a11812))))))) (q (q (q (q (q (q (w 0x90434d407d8e3e 0x302403e805f0326 0x5ac410803d1056 0x1ebc150817302e2) (w 0xb2c090403d9076 0x13544fd87d91116 0x70c35e86230cde 0x205403183fd01d6)) (q (w 0x1f641d8b0d0882 0x1104403805b158d 0x1f402dc821087a 0x1f641d826b0f2a) (w 0x20ac072c063093d 0x110440a843d100e 0x1f63ca883b00fa 0x213a090c9650375))) (q (q (w 0x13520c9c48d06c2 0xd3e1fb81bb88be 0x4821eac0631545 0xf403e449f80c6) (w 0x11fc49d403d8f5e 0x16f62ca888a80fb 0x9e203ec07d0e7d 0x15449d45e595aa)) (q (w 0x257a305c82b0c13 0x81c57e882b06ca 0xbc210818302fa 0x110440a82650166) (w 0xbe3ca843d100e 0x60e3ca80fb0fb1 0x185604e83df0125 0x2ec134462b8292)))) (q (q (q (w 0x1394476469780c6 0x1a5c03e46a98a3e 0x1e54220881508ae 0x26a42ce88f680fb) (w 0x243414c8b091802 0x2e443e28a07027e 0x1aa44158bc903c2 0x1e542118b950b12)) (q (w 0x2dea354c43d100e 0x1aa640a86a90406 0x52404e82471339 0xac29e87eb0e3e) (w 0x2cd427a8c07004e 0x9e3ca881502b6 0x1f14503813f1419 0x20ac5e481e11722))) (q (q (w 0x9c2ce85a10a3e 0xd542118b950b12 0x20543ca86a9071e 0x1a5a013c43d100e) (w 0x80c0bf402b88c6 0x20f4015873f004e 0x110440a879504ca 0x9e03e8183005e)) (q (w 0x31a432287bf0e3d 0x1f1449e82990d12 0x20ac5e483651722 0x60c01385ed00aa) (w 0x205421e880700c6 0x99441d815b0882 0x8f44f640278f2a 0xbe2928cbe8057))))) (q (q (q (q (w 0x201a03ec491157d 0x58c415843d0c12 0x313465f413f84ca 0x15245d541638f8a) (w 0x2ffc11d8bb30cda 0x21320bfc3fd157e 0x3aa0c1c48d07e2 0x182602b81911516)) (q (w 0x17f459f817f16dd 0x1fd441a86090c06 0xa8c40387d90c16 0x11042d1843d102a) (w 0x4fc05b80bd005e 0x16f4017c26502c6 0xba09fc83b004e 0x32fc01e402f9286))) (q (q (w 0xfec2a4857882c7 0x9e421582a90a02 0x19b442d88550db2 0x2dbc5ff823b0cce) (w 0x154415836d0c06 0x165405b80bd107a 0x9943fa883504ce 0x180c5ff417f967e)) (q (w 0x3ac3f980b70a6a 0x216c311866901ce 0x5fc32986571166 0x56c46787f5106a) (w 0xdd43e2813f005e 0x9c0b1817502de 0x2052013c83b007a 0x154415844100fa)))) (q (q (q (w 0x20ec132843d100e 0xf4013893b0eb6 0x1e540b989ac804f 0x1bac2cd8026805f) (w 0xbc03180eb0c46 0x11bc005402f804e 0xbc508403d88fa 0x11a457b4027804e)) (q (w 0x4fe2a385b2805f 0xd4a0b1c2b10235 0x1394364417f874a 0xac625a897c8553) (w 0x2862728ae50141 0x1ac41af8c671195 0x31343cb84d3109a 0xe9611e890886eb))) (q (q (w 0x215446589af0859 0x1b5448a891088d3 0x1e6463584690d02 0x168c1ba877b074a) (w 0x155c1fe851f09ca 0x8ac04643759616 0x11a64cb85d6874b 0xf5a25ac0550f49)) (q (w 0x155c02a87a50f8e 0x177c59e891f090a 0xf5e21e879f0f5a 0x1e5c3cc833d1519) (w 0xccc18a83050e8a 0x224c3a24333910e 0x152624284bf09a2 0x155c3b981e90d85)))))) (q (q (q (q (q (w 0x115c163854914c2 0x1543d287c70666 0x1e7c2ef84410f42 0x7a61eb87ad087a) (w 0x7a43d783310969 0x2e820f4c9210f5a 0xcce21a83a11346 0x32ea067c007019d)) (q (w 0x90458b41e983d2 0xf5e31281e88743 0x1e7a25ac58d0f59 0x15261fe843d118a) (w 0x1dea2deca810d61 0x1f41ea87a51812 0x1eac2f3849107fa 0xf52305c9870f42))) (q (q (w 0x12143bd86538806 0xad44fc870d0486 0x1e843058745057e 0x1eac2f3899d130e) (w 0xdd431242bf8f3e 0x179c0f48bc90f4a 0x31ac151877b0f56 0x159c4ce43758f56)) (q (w 0xc442ed8bc90f4a 0xdd424284910e8a 0x1e7c151877b0bce 0xafe3d582bf18d6) (w 0x32f21bac9bd0381 0xafe3d5843d057e 0x1892305c43d0f55 0x1f1c52c877b12ea)))) (q (q (q (w 0x247435a88dd07fa 0x2c34312465783d2 0x1e84231879f0cae 0xa8c2fb462583d2) (w 0x247435e81c30c4a 0x7a4231860b0bce 0xafc39384410f42 0x3d457142bf8f56)) (q (w 0x189611c857c8c17 0x10f43cf848f0a91 0x32ec15f87af0f56 0x28bc25a42bf8f56) (w 0x195e66184d48a93 0x1dd234bc43b0f41 0x125c3ba46a9890a 0x1ab606d84388d57))) (q (q (w 0x17f21d2c3eb0749 0x1b2602c86af80ae 0x1b3426a46cf97ba 0x1d6e60a84d48da3) (w 0x10223b1c58d0f55 0x11043bcc3930732 0x21d443347638ec6 0x28bc21d87788feb)) (q (w 0x1d8c3d681e90f56 0x1de606986ee8ec7 0x91c0a18085176d 0x21262f18c629083) (w 0x134a429c5e317d5 0x4f458e4857892e 0x22160338a2690d3 0xa2a449c3fd10ad))))) (q (q (q (q (w 0x2eba453c25f01aa 0x3643bc48c58192 0x23b61aa87e68ef3 0x33a486c46f1299) (w 0x299c3d540cf801a 0x11bc627493d887a 0x224e449874488df 0x281407586af0d1d)) (q (w 0xfc44428727016a 0x1e9c3cd83ef07ee 0x1b3c54e4015802a 0x1ae405a8b9709a6) (w 0x18ac57143f78dd6 0xfdc393806d08de 0x1e6c1278143002a 0x1bb40e180b30f4e))) (q (q (w 0x19c2cd86eb0d72 0x24f435587450ef2 0x10f43d5843b0f42 0x1e645a6870d0bee) (w 0x1d1435687971202 0x70c20684350d56 0x10ec3d0859b0dda 0x182a00ac43d0f56)) (q (w 0xfde09c8135010e 0x1e5c18487a90f31 0x198c1fb82e504ee 0x545a6870d0e4e) (w 0x1eac2cd86ed0386 0x1bac35c8893087a 0x1eac21d87a10b36 0xbdc3524015887a)))) (q (q (q (w 0x5243a28799092e 0x1c9c0028015027a 0x15c3f9862d0f36 0x70c5a6870d01d6) (w 0x1e8449e859b0dda 0x5621e87ab0876 0x17f40a4ca9d0935 0x15c00a80b5172e)) (q (w 0x1e9c3cd87f301d6 0x1bac35c86ed0386 0x10ec3d0893d0b36 0x295a00ac43d0f56) (w 0x10f43d580b311da 0xfde00a872708fa 0x2e40a48acf0bf9 0x70c35c83f7016a))) (q (q (w 0x1e6c2cd86ed0dd6 0x1eac21d87a10f4e 0x5600a83a3087a 0xfde21e86cd0f55) (w 0x1e8200ac0151279 0xfdc269843b07fa 0x1e8400a83f7890a 0x163415f40158876)) (q (w 0x12cc5c787e68937 0xb44182892718ca 0x1eb42d285e30b7e 0xafc00a87af08c6) (w 0x248a2fbc72708ae 0x16ac560460b80be 0x1a961ad8a568c57 0x1e842fb82d30969))))))))) (q (q (q (q (q (q (q (q (w 0x166a2fbc2bf0876 0xfdc3d046ab9386 0xfde00a87af0956 0x1764528822911c9) (w 0x293c07346af8b4a 0xd3459346cd888e 0x16402b86cd03da 0x1e9c3cd877517ba)) (q (w 0x1bb40e183a308ae 0x1eac2cd86eb0d0e 0x1abc2f087a103d2 0x115c00a87af0f5a) (w 0x284c52b46cd87ee 0x15cc29f87a312fa 0xe4c1c785db0aae 0x1ba436c86ed0386))) (q (q (w 0x1ebc2cd83f707fa 0x23043668457002a 0x1b342d887a10bf2 0x10ec2fb87ab0f32) (w 0xbbc35546cd887a 0x3743a287970d9f 0x185c2ea477981b2 0x14fc3d085f907fa)) (q (w 0xfc41e546178b62 0x1eac3bc87988797 0x2323bcc5f7087a 0xb42ee8097044e) (w 0x185c5748a570aae 0x231459786a50f46 0x1b6408387a70f36 0x1d8c22283990dd2)))) (q (q (q (w 0x14c3ba849501ee 0x1c34031877b18a6 0x1e841fe8bdd00be 0x10f43d5859b0876) (w 0x1ebc2fb875d0e8a 0xfdc22a80f9002a 0x26a016c40d08ae 0x10e402480970222)) (q (w 0x1dec629802d0ef2 0x14c02f80630e1a 0x11543b180f917ba 0x10f43d5859b081a) (w 0xdca016c45707ee 0x1261fb840d0ef2 0x27c59786a50fcd 0x41c3cd8a67000a))) (q (q (w 0x166c5ee805700b2 0xb45718049118a 0x115c21e87ab0d9a 0xb42d284b4805b) (w 0x10f43d580150f5e 0x1645278a66805b 0x1262cd8bdd00ae 0x82404b81230139)) (q (w 0x8bc22a80fd05ba 0xf2457184090e8a 0x14c02483c5092a 0x1dd453e8bdd0e1a) (w 0x1eb437485a50db2 0x118c22d84610b36 0x10343d3879b0f42 0x10f43d580150f5e))))) (q (q (q (q (w 0x1c9c366845707ee 0x10ec2fb8799005a 0x12621885dc805b 0x302a046c2290add) (w 0x335207bc4e50a42 0x1cba07cc2ad03fa 0x4463cf80fd8176 0x1c61ab80710785)) (q (w 0x48e17982e90c01 0x1f84113c229051d 0x3544bd43c9834a 0x1044159858a87ef) (w 0x13da22ac25709ca 0x7c42fbc1770416 0x185e22a84e5034a 0x17dc0f883f70791))) (q (q (w 0x185c28c851707c6 0x95c272800d08aa 0x13e434f834487ef 0x6a41a3817b08ab) (w 0xfdc27285170a2a 0x11540bd80128a2b 0x268c2fb831488ab 0x146402683c9051e)) (q (w 0x95c27284550352 0x166a1e4c51507ee 0x203a1fbc06314d6 0xc542d7451586ee) (w 0xe4c15b85510a9a 0x2c1ac8ad8856f 0x31c019435982f6 0x17de5af84fa818f)))) (q (q (q (w 0x17da30bc95d01d5 0x200a2fbc26b05b2 0x1d5a1fbc78507ee 0x3441a340ad815a) (w 0x5dc189828f009a 0x2492366c25702f6 0xa44143870d860e 0x18c3b8476384ae)) (q (w 0x1dc63c887571076 0x8f43a189f50f29 0x1b8c3388875064e 0xc643b8859b0dda) (w 0x1dc60f282e5062a 0xd7c28f89b30159 0xf2428782870ec6 0x51422140ad84ae))) (q (q (w 0xd6c2fb8103026e 0x94c05680d1068e 0xe3c1cc83e5045a 0x9ac1f0804d12f6) (w 0x7ac3b88287051e 0x148428f825709ca 0x143c3b1850b06be 0x34405641038792)) (q (w 0x25ec1c7827d068e 0xa1c147826b009a 0x40c477850f04ae 0x1b9419340ad8792) (w 0x2d841c142538b36 0x94c3c88063064e 0x8f43d4879084a7 0x82c27d834d04a6)))))) (q (q (q (q (q (w 0xb9415681f102ee 0x147c2728103015a 0x2b61e4835f0a42 0x40e0ee858d0f25) (w 0x15d410c88710ac5 0x19d433c853d0ce6 0x841f9817f09f6 0x251c5fe8a5902b6)) (q (w 0x19c432286870db2 0x166c37686eb0dd2 0x200c1fb823d069a 0x13a405687850ffe) (w 0x148428f84e509fe 0x29c2056c3c906be 0x94e3ea817f9402 0x143c28f8763015a))) (q (q (w 0xef400540ad8792 0xc9e352885d089a 0x13ec23e86cd0201 0x114c1aa82b70846) (w 0x181c15d828f0302 0x162c193834701aa 0xddc1b8840d115a 0x95c272850f015a)) (q (w 0x12f408040ad8792 0x108c23d847d0b5e 0x606229840d06aa 0x17ac2d782db0201) (w 0x441f384b90976 0xaec21c84530302 0x162c05680d50c0e 0x6062728257081a)))) (q (q (q (w 0x21742da83bd16bd 0x174c04642b78d4a 0x10e428e828f07ce 0xada16dc0dd0352) (w 0x3140c042b7819a 0x162c16d82b7165e 0x2b412b84e5081a 0x17ac0d282268303)) (q (w 0x89e056825703e2 0x251a15bc7dd14dd 0x1f7415b879111a6 0xadc58c870e856f) (w 0x1f5216dc6eb0d0e 0x27416d859b056e 0x61c2fc84df09c2 0x2dcc2b284bf0bb6))) (q (q (w 0x4041a6897d063a 0x7f4104806b09f6 0xa442d7820b05aa 0x89c0bb89d705ae) (w 0x95c30382bb08a6 0x241e485210a3e 0x13944aa80c5001a 0xade0e186168203)) (q (w 0xadc376859b1001 0xaee4e785ea856f 0xa444eb82bd124a 0x7c216dc0ad04ae) (w 0xaee4eb82b30576 0x255406280ad04ae 0xfbc488432789ca 0xd34221814b16ae))))) (q (q (q (q (w 0x2b142f9844f0846 0x31420882e10b5e 0xe0e37586870566 0xef62d38b510021) (w 0x1e1457f83790f29 0x2412b838306f3 0x1b8c43a82b303e2 0x1d244f487d88707)) (q (w 0x1b8c42a83830f92 0x1e440318a828707 0x2d5c1f783830b36 0x108c1a684430296) (w 0x16bc56285f3089e 0x26542b483bd05c2 0xa0c28e841103e2 0x31416d82b7015a))) (q (q (w 0x14840c0810101a2 0x255415983c90a3e 0x52e193826b09ca 0xf740a984dd0c5d) (w 0x25c049835515ae 0xb540fe82090696 0x2554208814b03ca 0xe94004806b014e)) (q (w 0x139419382830a3a 0xb6c15b800d015a 0x148408080d1018a 0x2652004c3c90a3e) (w 0xe642b740a78b5a 0x16ac47541018b5e 0xd140d4851d0202 0xb54105834b10ba)))) (q (q (q (w 0x2b427281e503ce 0x18c1bc414b8012 0x1b8c0e1887501d6 0xe4c13e859b0dda) (w 0x60429081f10b5e 0x29c427282570b16 0x2b405382b30792 0x29e27282570b16)) (q (w 0x29c28682b30bd5 0x162c05683c90296 0x108a053c4e504ae 0x15a44be823708f6) (w 0xb5c0ee85eb03e2 0x2b405385a70b52 0x139412b858b0302 0x2d442b486f0814f))) (q (q (w 0xb5c13585eb03e2 0x2b427285a70b52 0xe72104c3c90a3e 0x27bc1c9875704fa) (w 0x14342b3883b0b5e 0x200c05685eb03e2 0x14843c8823d0302 0x52c15983c90a3e)) (q (w 0x147c05387d50412 0x139412b858b0792 0x95c272858b0576 0x5045ab40a7815a) (w 0x11e415b41298252 0xed42218129020a 0x17cc5af808f08fa 0x2d44328410585c2))))))) (q (q (q (q (q (q (w 0x9ac27d810506b2 0x2012082c40f12fa 0x1f22094c58d11b2 0x1b8c42a812913d2) (w 0x15a408241298b36 0x89c0f88567139e 0x147c12b84e50bd6 0x60405683c90a42)) (q (w 0x1d62082c0a70012 0x5063a581dd0b1a 0x2efc326875f01cd 0x8f43c687850e4a) (w 0xcbc17981f3065e 0x1bb40e186710f52 0x1f7c2cd86e310aa 0x1e120a5c2ab0586))) (q (q (w 0x19143f481f38206 0x14840a5859b0dda 0x5fc08281810792 0x147c40081810282) (w 0x23a20a5c3c90a42 0x1f541e4851f0a42 0x2e220bfc3c90a3e 0x297c0a5417782ee)) (q (w 0x6a428e856f062a 0x7ac1c780ad04ae 0x13941aa8177020a 0x14c529414b85b6) (w 0x21741e0817f0066 0x29c0a5834902f6 0x13941aa800905b6 0xc541368286814f)))) (q (q (q (w 0x6a412b81eb0ade 0x1d5c46c883a8297 0xa4453388030faa 0x89c0f880d7139e) (w 0x6a428e814b132a 0x29c05980cd0722 0x2b41e4851f04ae 0x5dc1c780090302)) (q (w 0x232053c4e506aa 0x1e520a5c00f0a66 0x166c37681c30a22 0x1b8c43a85c702f7) (w 0x22e42e3417f8b36 0x5fc3c8883b047a 0x2494129814b0aca 0x148412b82e50452))) (q (q (w 0x6a428e8557014e 0x147c0c080ad09ca 0x128444f414b8792 0x20ec3ab823d05ee) (w 0x502104c8030f22 0x8240bd817f05ee 0x139428e85210aae 0xf2428f8181015a)) (q (w 0x95c0d4814b14be 0x1d2409487d88283 0x6040a087d51402 0xa4452f83c90a3e) (w 0x6a412b814b050e 0x1594299800e8253 0x6a428e81290283 0x139412b80a7015a))))) (q (q (q (q (w 0x153c1628104815b 0x33442e827d05b6 0x139405380ad0026 0x1e7419140098012) (w 0x20e2053c25713ae 0x25f427a40ad8b2a 0xaa2094c551020b 0x13944be81051692)) (q (w 0x16b463b414b8a3e 0x147c050417b8afe 0x134c22c8b9c8143 0x1aba0bfcb9b09a2) (w 0x3cc09b41818bc2 0x8262f1893681e7 0x2312113c5211235 0x33420c42538196))) (q (q (w 0x9f6207890c84d7 0x239a141c5df120d 0x14c42a542b7897e 0xb160648bec8577) (w 0x60a16dc13d1391 0xf7c0e3418386c2 0x1860d98060838f 0xbce047820b02c5)) (q (w 0xc8e18082971731 0x272a005c00b0025 0x1654414432783ca 0x3406a8adc8697) (w 0xd861488c7a86b3 0xde61788ba5169d 0x15ca1c1c5930f71 0x2e5427c42bb8576)))) (q (q (q (w 0x4da1c8c17506b6 0x1bea1cec0f101f2 0x196c13d43a585e2 0x22940e9427b928e) (w 0xef614e8173057a 0xf2629084e5138d 0x31cc1f183331789 0x161c12e8865112a)) (q (w 0xf7e0cf8c570536 0x8a44bd804d08a1 0x22e4d183e30116 0x9421fbc97b1579) (w 0xcfc0fe8469171a 0x12dc2ec42518616 0x21fc4ba44198b56 0xa2a226c2a3064a))) (q (q (w 0x27dc0dd444f84ae 0x236c2468487071a 0xb1c5c785be8377 0xb4c4248beb0966) (w 0x543d785e30b4a 0xafc24d87ad0fce 0x11462128548858f 0x7a43d582c7145d)) (q (w 0x18c2dd42c78f5a 0x7a43d5859b0dd2 0x28bc16387990d2e 0x164c3d681e90f56) (w 0xafc3b68798858f 0x1e8a229c0630b32 0x8d458742c7858e 0x1e6459f879688d3)))))) (q (q (q (q (q (w 0xaa223cc599057e 0x61c0ad89911522 0x237431f81b917fa 0x273c584449b80c6) (w 0x1acc37a85b289a3 0xb9c5e984dd923a 0x5a400244df85da 0x15c26f845f08c6)) (q (w 0x197407380eb0fe6 0x1e6c3d388d70c3e 0x1e840f48b1f0306 0x166415f87990882) (w 0x247422f868a89bf 0x13d633586b517fe 0xca2285c4631885 0x30f4435450d85e2))) (q (q (w 0x13d2287c7af0f2e 0x11e40c18b1f09be 0x1e6c3d3827308a6 0x1e6422087a103d2) (w 0x1b5a229c599057e 0x2c2c2ab8b430936 0xb1c23cc23d07fa 0x1704229850f0ef6)) (q (w 0x166415f87990f42 0xb1e220879f09fe 0x1eba0aecc3d02b9 0x1e7c16384539152) (w 0x21ac21a8b7c858f 0xb1e21e82c68937 0xb1e16384e507ad 0x1cb412983910ddd)))) (q (q (q (w 0x2c4422b84630e4e 0x7a43bd875b0a4a 0x1e5c22087a107fa 0x12443a28797063a) (w 0x11043d088e31252 0xe4646b876e84a7 0x12343d3825309ea 0x11043d08929090e)) (q (w 0x7a42cc82bf0f32 0x235c21542538f36 0x94c14d879709ea 0x123424388e30ef6) (w 0x7a43cd87a71252 0xafc3cc84410f42 0x1e943e384530b32 0x17720f4c3d7058e))) (q (q (w 0x2482129c56d1086 0xa40bc41e983d2 0x312c125820100d2 0x134657816f03a6) (w 0x5e60cf8b7d0a42 0x8060f485490f55 0xafe2c08aed0bb9 0x802163c3f109a5)) (q (w 0xb40ab4015802a 0x1e840f487ab0f3e 0xb60f487ab08a2 0x12ac25a84750301) (w 0x1eac01680150f5e 0x7a43d5854903d2 0xb61768600802b 0x5a20c0c5470c49))))) (q (q (q (q (w 0x6c20f4c6050ede 0xe643154201808a 0xf5e1f284cc8733 0x521f8c9250029) (w 0x165400a42cd859a 0x114e2cb801488a3 0x12d60ee8b391051 0xef625a85210779)) (q (w 0x1f8a266c19b1249 0xef43f144df83ba 0xef625a81dd099a 0x1f0c3ac8c490fa5) (w 0x12d42508824896b 0x26dc41e87e311c2 0x12d63e182570522 0x2952266c0630f25))) (q (q (w 0x1e4c0ad84cd030e 0x143e0628a64899b 0x68c28784cd04e1 0x249425a829104ae) (w 0x2be424144b58f86 0x13c42d589f30846 0xc940ac8bdb10fe 0x95c13884410596)) (q (w 0xcc441e44cd8522 0x2bd420884cd09e3 0x95c148899301c2 0x143c2208813084a) (w 0xa4424784ce899b 0x133e220881304ae 0x222c4f98125067d 0x13342678325107a)))) (q (q (q (w 0x273c0d1821b1052 0x79418389b113a6 0x249441c82570522 0x2cc03185368347) (w 0xd8441e89d7091e 0x110440981a3136e 0xa443c984b51072 0x204a0d1c7c304ae)) (q (w 0x238450584b58876 0x133640282571482 0x68c266870d1459 0x68e3c987c30522) (w 0x2012266ca0f0f25 0x62c4ef44cf8876 0x14de2d585d88a67 0x1a0436a8915070d))) (q (q (w 0x222c2a4ccab07fa 0xc945858b0d0aae 0x152e41c84411026 0x204c19284d71115) (w 0x1e4c26688390882 0x194c3b38c188aeb 0x12441ea45af891e 0x15dc2ab89be8b6b)) (q (w 0x13ac0c3835f0db2 0x2a7c54189230c42 0x1c744e888c90242 0x20a403189ab0622) (w 0x16bc41e83fd1792 0xc440ca87588623 0x20a42a5881f0aea 0xa7c3c980631792)))))))) (q (q (q (q (q (q (w 0x133441c84411026 0x133441c89390346 0x103c15780b0832b 0x1fc3bb81f10d4e) (w 0x2c60988087010a 0x1ddc13e82b303e1 0x1cc043812d010a 0x35c353412d80ea)) (q (w 0x165440f41a38e5a 0xb4c159c01504fb 0xcac3e643118596 0x12fc3bb43118622) (w 0x1ee22a5c75d09d7 0x152c41081a30622 0x464058812d026e 0x45409e807300da))) (q (q (w 0x12bc3bb41a380ea 0x34c35343118952 0x20240d187fb01b2 0x2c409681370622) (w 0x1b403a8073027a 0x1f32058c1150232 0xc0c18987b9167e 0x2c603980b105ca)) (q (w 0xaca08ac75d0eed 0x46604289491206 0x2641d983db0eed 0x30c08d80f90896) (w 0x2c409e81190266 0x246448e411981e2 0x24c029885e825b 0x4bc068839d0f72)))) (q (q (q (w 0x4f417281190256 0x112c27541198162 0x4dc04381148257 0x208423e813d0256) (w 0x1ee408d8b3f05e2 0x2c409e80d10146 0x1dda08ac11901e2 0x21c09a844b08fa)) (q (w 0x4ae09e80f10262 0x45409580c30235 0x46407880b1027a 0x112c1d98776822b) (w 0x26405183db0236 0x21412381370262 0x4f408a87cd133a 0x2c608c80f10162))) (q (q (w 0x2b7a08ac4b91411 0x67c1438b7102f2 0x46e3a080148233 0xb8a095c5930f99) (w 0x2bbc0f281eb12a6 0xa1c2688b090436 0x10c591412f8616 0x264c0708af900f6)) (q (w 0x8940a1828d0866 0x15b419f895303ca 0x2f6c12683e71716 0x160c12f825d162a) (w 0x3862f3830b025e 0x45c34289c10845 0x3ac5bc81510c42 0x8941468433024a))))) (q (q (q (q (w 0x2c545ed83e70ada 0x132418585830b12 0x21e4388412589fe 0x10cc5fd86410f0a) (w 0x3ac242861b0c42 0xa2426881870bb6 0x25741288125050e 0x179c18584ff01c2)) (q (w 0x12cc1cc40e18992 0x3240618012824b 0x4c62c88014825f 0x4ce0d68b1b1785) (w 0x4a09ac2910029 0xa320a8c0dd01aa 0x520bcc0450086 0xef426641a38596))) (q (q (w 0x7743fe421b900a 0x9460ee87f8848f 0x5212ec1dd0ff5 0x179c2b7428991fe) (w 0x139460d82a88523 0xb8e0be82b38a3e 0xc2e15084790ef9 0x134c358887510a1)) (q (w 0xc2c45d87c5091e 0x1541fe81c10aae 0x139428f843d0f6a 0xc2c61387b08617) (w 0x147c21e87b500aa 0xc4623c87b08617 0xc2c1ccc4410f6d 0xe764e6832e8617)))) (q (q (q (w 0xaca144c30b0511 0x5cc105c4f70416 0xc2c28f84e50512 0xc2e21e87b48567) (w 0xe6428f81590621 0xa2614482b30efa 0x155c1fe891511a9 0xc4628f84e50382)) (q (w 0x1bfc46e83bd8db2 0x15243e243db8dfa 0x10f43da80630512 0x13941cc81c10aae) (w 0xa26159877d0a3e 0x6a60d489ff1609 0x1e4a159c4790f09 0x52c00843e781f6))) (q (q (w 0x255408085ab1942 0xb8c0f381e509ca 0x16541f341018012 0x1394004801502ba) (w 0xf7420443e7887a 0x57424d83328867 0x139414d819f16fa 0xf9c02a82b30a3e)) (q (w 0xcce144843d0012 0x2402a84510fad 0x16ac0948a2087cf 0x1a141de41299086) (w 0x112e25b8c9e877b 0xccc14483e70ed5 0x23dc08083968667 0xa444d1838f160a)))))) (q (q (q (q (w 0x179c2f6851f09ca 0x25ea080c299161a 0x15a411489910352 0xa6421e8101034a) (w 0x147c1ef81188203 0x70419981010532 0x406144851f09ca 0x25ca08cc0550be9)) (q (w 0x129c29b41a58012 0xa2408081a48353 0xa4622087f8834b 0x2421e81a500aa) (w 0x25e2080c2890202 0x10d40ae41a58b2a 0xa1c0aec587112a 0x67c14d8c410ba2))) (q (q (w 0xa32144c5230ed2 0x67c14d828702ba 0xcce07c815d8a46 0x263c10283370131) (w 0x81415681f0840b 0x10c034896701a2 0xccc5d681d303b2 0xfac56b8769033e)) (q (w 0x22542c38b71011a 0xa240ae82291346 0x2f02046c29b0a46 0x17d2011c02305b2) (w 0x13840a9828985b2 0x81419181850046 0x74c276834701a2 0x67c14d8333175a)))) (q (q (q (w 0xf641c7815d0ed2 0x148c21a897b07ca 0x80c0e94023809a 0x92c034418583fa) (w 0xa6c29189f103a6 0x17240d24069833e 0x1a40fd81d900a6 0xa6c1ae842308ae)) (q (w 0xe3c1af8523033e 0x28c4eb801512f6 0x22ec18e8993068e 0x15fc2c28023152a) (w 0x21941f0804d086a 0x23445a85171742 0x40414d819f02ba 0x66c45140238a46))) (q (q (w 0x236080838280d3 0x317a051c0230f86 0x66c477415d8bce 0x15cc0fdc5570a36) (w 0x15043fb864e840b 0xab62a182350ae2 0x81415681fb1211 0xf4443a87bd1656)) (q (w 0x134c35b86d90d62 0x21545f283fd091e 0x1f1424784d30d62 0x1ee429180551842) (w 0xbd43d883fd0202 0x1fb8046 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,11438305440069153259539),(1,2576128490155799620174094440783916),(2,19949194611137382822494212),(4,127008962437301),(5,981897982155833478),(7,119860593524871),(8,119860593524883),(9,9798992004),(10,1474612),(11,238046213783557),(13,12102523333613684621382),(14,436875554885640197),(15,53332622712873),(17,1121523313090568246),(18,1040433780048076967),(19,17047003262),(21,495449289687285801),(22,117571946960034927953240108),(23,123709756571796),(24,1139537711398051893),(27,240186664193203373460479533084),(28,68009752068149049088393352),(30,121509860581509),(31,188022327140359),(36,9408965508355027689662),(39,126457663250599),(42,139103724535895),(45,1144051209851961470),(46,188025011920983),(48,111233277801860082050605073),(52,9408884439712303276201),(56,8707854109071897665669),(62,56631359103007),(69,5152323844490107719444132795777183),(70,1121523313023098934),(71,16913375373),(80,1121527164602982526),(81,1135044010798555190),(82,1013425378033901716),(83,7084378487253365866644),(85,1076419691079778384),(86,138555109081141),(87,4516322870451773063211001960486841058456551428),(88,8412431456273836417124),(95,1612482187558133839),(96,968373436358566035),(99,59244043621148172366184581),(103,98966516703367),(112,5172631001408200099966130766798945),(114,56631359103017),(116,139103321989303),(121,67102393593621030745907342),(123,1139537714687090857),(124,1564849),(125,532521),(126,963856087936049173),(127,9445872500154771431545),(128,136904701681718),(129,92367097618472),(130,8707908163813708087502),(133,307041169708493860410606764060),(136,963869286773473301),(137,16644751457),(138,9408956492909435781240),(140,77682855896684041038364759),(141,77078282130749906077515828),(144,26391030824968),(145,14352044306644888551455),(146,1153061707776221399),(147,5131994374424140835061297017135237),(148,5172635964957044383365577915613248),(149,125357211492416),(150,53332488495166),(151,10537312390),(152,1474681),(153,4665370207171640728446653743300742),(154,106115288719412),(159,208915598639149),(160,77077839584555615481380999),(163,125358687567925),(164,980554901272097694701622673437),(165,5050891988826462662457761843183748),(166,139103523110999),(168,118209782145156),(171,8120967260),(172,1148554809747972277),(174,1148554809680863401),(177,5111711971772587458231506138464396),(178,14315123785353289572356),(179,10773348927599102173188),(180,465557787682868470582723969438175038078995),(187,8449626711987857039533),(188,855785096552194183),(189,9408970008657193697449),(191,7139717697535322645810782765695020),(192,1657393387718156329),(193,6510272591),(194,1044936280230928550),(198,3579060207452061884447),(201,53332153065480),(202,1135013221117526140),(209,12953296948),(210,138555175993397),(212,1153061707440677054),(218,1585335794821365789),(221,123323420671528301392224322),(223,591805464999363113123472277638),(224,9187550532977523703905),(225,3547417),(227,4239536171769933726358021428469917),(238,16979533911),(240,463924093771915295),(241,1769972931565568044),(244,4560967950887195288532213997449777114878361604),(246,180326282944580),(247,4362240017),(248,12483674284),(249,117659019452456),(251,911234490275600572310266429481),(252,15385070972624821321740),(253,76473745609598431822274614),(256,1035927981531652233),(260,1148557007093506231),(261,76171514159232467875938468),(262,1121500773102297223),(266,210015244132399),(269,9298122889584891101305),(275,127008962322565),(280,11878801428),(283,981902380337037398),(291,1139537163924217958),(294,106115355779217),(296,1139533865389334624),(297,77077507502618896007282860),(298,77380661335251488196714671),(302,1139536064412590180),(308,53332488126472),(309,1044961019980849285),(317,279253416688295974),(318,138553766740021),(319,1121523314164293758),(320,136352327729193),(321,9408979025199143248053),(324,9482770491350250332317),(328,136903559741526),(339,18858385500),(340,1121523316177797284),(344,8449613206687204286623),(345,616563963479774770179322069057),(346,9445602261634255151261),(347,77076954032733892203765910),(348,9408884439714182652111),(349,7464233776522707238867563194990636),(351,103372566488501108851007558),(354,8449347462419258081413),(355,193520556818511),(358,16980123700),(365,67102135271649454511538321),(369,623997043955529854551355359364),(373,77078356174436329290252447),(377,623993416772076007855203000468),(378,1139547610426122409),(380,144295676237479092629783422816950273032236),(384,106115691372716),(385,106115691282591),(386,140200686117036),(389,136901412175926),(390,3416349),(392,111233277590181553715814408),(393,105015642783903),(394,140200551833772),(400,633902378470167539338148495518),(403,138551351435420),(405,572010484829003831),(408,69825901371479),(413,75264155684703894810968198),(414,27716673606),(416,136353803968598),(417,262474421489161483201370275844),(418,108311694327940),(420,116008275722372),(421,138553900974133),(423,193522435891277),(424,70126220762169645747806343),(425,1459221259950268420),(428,69521425950599287018021011),(432,7121267470701444825254),(437,33551491928950896100589612),(438,56630687752199),(439,99143944944950097314693188),(441,8191322758109539254407),(442,633902378322665666335762530401),(444,69826370871351),(445,126457663250566),(448,6510313492),(449,125356540403766),(454,15053020595190753755202),(456,28253675607),(458,69825297129527),(459,113809252466820),(460,136901412257846),(461,69825901346903),(462,495455338007896112),(463,180333128179791),(464,572013783363887121),(466,572013783363887159),(467,180326148710470),(470,1657385141381210181),(477,108313439338637),(478,15680853985969295859720),(483,123156577386561),(484,11438021783119267946551),(485,193520556695583),(486,4362584084),(490,53332622835753),(491,15436669071),(493,14131327483777693523976),(504,12953436212),(507,574474002033391397286920388742),(514,77379554490089513927573649),(517,4807386692408058821700975837905028),(521,1139531116677685405),(523,572013781887467568),(524,1153061707037786271),(531,23624130657),(535,71939646596699983966560264),(537,131406673617100),(539,6198817630840223883304),(549,77077101530108795473338518),(550,9408960999806121353340),(551,828762948898177174),(552,1474685),(553,1474661),(554,8560320698772861632646),(562,262472305979671133941301526556),(564,35738289102895),(565,125359426814038),(567,8080394567646874599564),(571,4362412068),(572,9187519006121870762025),(591,3221561380),(593,1008874492694888500),(594,105785658223679725256687646),(598,9408956494009484279928),(602,138552894521440),(608,572013784035098655),(615,138553565610070),(619,69825498636329),(621,8523620439),(622,68726725288028),(623,15301812311),(627,15436906723),(631,123709420404822),(632,9372080964727183515735),(633,968382234062151812),(634,8518921550583636216631394950455351),(643,207264854622246),(644,886420685468218481171663208511),(645,4612122911576070422557),(646,175930383802423),(647,1135006621899997308),(648,2293801),(649,77380661294731186580938902),(650,8560329705974398378119),(663,69823350890537),(665,6912663593),(666,170427993366535),(668,227057674805342),(669,1657385142253649997),(681,9445872513899271258316),(682,138554371571884),(686,69824827482120),(689,13503584176538181550126),(694,131407076245678),(695,139654017433774),(730,436896997979791391),(733,15680187379546159652872),(734,23689936951),(740,53332488536072),(741,4685968444013859700798),(742,9482775003198496850098),(754,247720522044178440),(760,6510329943),(765,10884840047670129213446),(766,1787965337157812228),(767,77077212197062438848536726),(769,1823994134176776196),(770,1842008532686258180),(772,6912663559),(773,5369282577),(774,56630687875110),(775,136902083936352),(776,3547445),(777,2629640),(778,7637744768020833730696),(780,2891817),(783,3449113),(785,3514649),(787,9150310206077084893214),(788,8120967255),(790,3547423),(792,2150183025642303197664776273780740),(795,3252519),(796,8486367034860347514944),(797,3350823),(798,175930383802399),(800,3481897),(802,3547433),(803,14352044320389790793794),(804,1059708713483270558811305812023),(805,1783483730447679532),(806,1819512527466643500),(807,1842030525603495980),(810,29139474219016),(811,53332488618004),(812,1121496924677243028),(817,3547447),(818,175926223028269),(824,3547457),(827,3252549),(828,3318085),(829,3252551),(830,3318087),(833,3023177),(834,3481929),(835,3514697),(837,14942340130748496445506),(838,3006815),(839,14610298737421724516418),(840,3318109),(841,3318111),(842,153934379515921),(844,4161200169),(845,4362469384),(847,1044961022799282309),(850,1031445275376517253),(852,14966268001),(853,8120680503),(854,8191322758108935544991),(855,1153061709319749852),(860,3514721),(861,1143994578694602878),(863,3383655),(864,3481959),(867,792313664997628419433094979639),(868,218257487446025),(869,963850593599782998),(871,66524816007199),(872,66526963794000),(876,3481969),(877,1071983720074371111),(880,8264965591174996852832),(883,180876911181872),(890,3416445),(891,170428664832031),(892,210563859578960),(893,56630687809591),(896,20805312567),(898,725166955476254736),(900,60480052191270),(902,106115691372725),(913,1148557009173881015),(918,100615985537171),(924,1585447395251560456),(928,77078282130749907755303060),(938,193528878342224),(941,463924094107836496),(942,140202430685341),(943,1823994134915096582),(944,9408979015306290380975),(946,828761849185247365),(947,69824827285535),(949,136902083264576),(951,22952075351),(953,196819964190807),(954,8120967262),(961,139654620758117),(967,202317522141229),(980,8120705086),(985,1116998268757549064),(991,162730472669201),(1010,124523270427323744645259270),(1013,486442088821719057),(1015,1116972980930379896),(1017,2293765),(1018,227057674805310),(1037,72241877799447149084442760),(1041,24696938593),(1047,7121271975400583823510),(1049,59847953106111429574983815),(1051,9445881522748464226476),(1055,175926222970911),(1056,62871669760833736603304081),(1058,8523358263),(1059,855785096552554646),(1061,67707446749699107198189704),(1062,436900846740570182),(1063,51682885550088),(1065,140204712779969),(1066,3383639),(1067,1585336894332993567),(1068,463924094242054224),(1069,3383607),(1071,4161200136),(1072,4161200148),(1073,1720444883153903647),(1075,210015244574782),(1076,67103315912816914783772817),(1078,9445881522747994464413),(1079,1144031963700273247),(1080,1819630179841818689),(1081,1153061709319864540),(1082,3383679),(1083,1148557009912430812),(1085,125359426043957),(1086,1157562001754161216),(1087,1157565308677881920),(1088,1157562001888608320),(1089,2555846082063747991168796903096350),(1091,1153061709319733421),(1092,572013784035213392),(1093,1157494381789249600),(1094,60480052510807),(1095,9408668240539762811030),(1096,9408668240540568117398),(1099,23689961520),(1100,3691298836),(1101,14610298723676822274079),(1102,1720444882952658999),(1104,4362526751),(1107,968375087236694163),(1109,262470492037476332793191841836),(1110,109413554888838),(1111,876630),(1112,105015844151461),(1113,3416373),(1115,6789226074075533926550),(1117,1148557009912398008),(1118,1153058409375244457),(1119,9335052421375286984858),(1121,53332622934103),(1123,69825498636368),(1125,27716411430),(1126,21476286529),(1127,139654687866966),(1128,26391030841364),(1130,180326417072136),(1132,69824827367455),(1134,3449161),(1135,68176902094900),(1136,1031425481885761669),(1137,6510133289),(1143,16980025518),(1144,77682818845547915690410132),(1145,436899746759081992),(1146,115461875466333),(1148,828762948898160788),(1149,9408965508355497320607),(1150,3023129),(1152,69827109068855),(1153,16979968157),(1154,194072325898302),(1155,9445881522744840347829),(1156,495449291633590320),(1157,62870636653085369849487502),(1159,463918595073040425),(1160,180325276221481),(1161,9187334333253415149718),(1163,23623114846),(1164,23689961534),(1166,23623114844),(1167,1153061709319880894),(1169,5369282568),(1170,12953493678),(1173,950360688592978068),(1174,138553766936629),(1175,69825498456095),(1176,9371909852130196578344),(1177,77078356052819889910890526),(1178,27717525559),(1181,139654889193525),(1183,180326417088553),(1184,77078356174452266839236649),(1186,180326417088580),(1187,162730942472230),(1188,12148129949),(1189,495455339148984400),(1191,6912925704),(1192,92370050818182),(1194,137454121574547),(1195,100067639189659),(1196,43985162895368),(1197,9445881521098123124919),(1198,11275468809),(1199,53331011903508),(1200,1121500773102297238),(1201,9335097462319832473764),(1204,8560320698774472663204),(1205,35738288816136),(1206,2629652),(1208,1396151622304055327),(1210,1153058409173942441),(1211,9187442420738211446838),(1212,138555176222816),(1213,117661570228358),(1214,125908712800453),(1215,125357210992693),(1216,77378373754333815486283921),(1217,180324604715016),(1218,4362469396),(1220,62870636662092569238446216),(1221,292764215570325512),(1224,1121523316177813670),(1225,117658348609669),(1226,77077544414117043620905126),(1228,9150553435095270719608),(1229,105565197295772),(1230,12953436317),(1231,16644833367),(1232,9445881521098324426911),(1234,9408965504507206557855),(1235,77379554359465331444252831),(1237,9445602261634590695569),(1240,8523251547150365376687),(1242,16980123822),(1244,1044962122310688903),(1245,8560320698771720708229),(1250,1022418282630906004),(1255,1076461478293684399),(1257,828762948898250902),(1258,963857191810539654),(1259,828761849185280148),(1260,111230584370045441329168464),(1261,828762948696850495),(1262,67102172214685994126139542),(1264,58492522448082075042694697135748079645),(1265,125359358943328),(1266,8412706209390170570900),(1267,1612358492499664937),(1269,1148557009911996597),(1270,495449289687285808),(1273,77380661294714143680905388),(1276,77380661294719091550183581),(1277,21475369001),(1278,6912925716),(1280,1139528366354800704),(1281,56630687735837),(1282,1585336894333083677),(1285,1026920227353051177),(1287,991273),(1288,139653278580857),(1289,2293909),(1290,9445881489759290073248),(1291,8412679167448890220630),(1292,125358687854678),(1293,9150589481488032718968),(1294,136354744500320),(1295,196821105041495),(1296,981897982156210240),(1297,53198639737299335484866695),(1298,21475368977),(1300,1148557008100139198),(1301,180876575752279),(1302,869299193969549462),(1304,118205620953129),(1306,9150553421901131186296),(1307,136354743689336),(1308,138555109965944),(1309,8117535719684710203400),(1310,9445881522747390484639),(1311,139104261415079),(1312,9298127387684947132540),(1313,233653603672112),(1314,18790817812),(1315,106115019800604),(1316,67103020796430335752716433),(1317,138553498476640),(1318,950363987329343654),(1319,20605184100368234123130393486312914948),(1320,9445872513898734149806),(1323,120960709066900),(1324,180325276237865),(1325,175930383802427),(1326,175926223003679),(1328,1148557009912447198),(1329,120960708026389),(1331,991252),(1332,216195324518236168),(1334,990910128676315293),(1335,8120705072),(1336,138551350992960),(1337,6510313513),(1338,238052790771771),(1339,29058670654),(1340,122060220711062),(1341,1333157301674344456),(1343,9335169515514481582200),(1344,27716468791),(1345,5369266184),(1346,1139547059999326328),(1347,138555109081189),(1349,18858041382),(1351,1585447395251576900),(1353,1747451636101980164),(1355,170432825663543),(1356,5192923331760982481090457103941790),(1357,122408425186410819356295234),(1358,119688342092277903713206338),(1359,26391030841352),(1362,1585335794821480477),(1363,71939646596761015184359593),(1364,1130504673687797908),(1365,999917328870326343),(1366,436900846270316552),(1368,21542453303),(1369,138551350829120),(1370,138553767493696),(1373,9408979025202230313134),(1375,56631359160407),(1376,9445881521098660233422),(1377,9445881522747927675086),(1379,139654889193573),(1380,139654890029182),(1381,138553767673942),(1382,125358687887446),(1383,2293767),(1384,4685909887870774411272),(1385,633902377621486702610177392800),(1389,193522435891229),(1392,7464233776522707283905759834374210),(1395,9408961004756541432034),(1397,126457864577158),(1400,24025817167),(1401,495449291499372592),(1404,1008928926440464542),(1405,77078171657473041341350078),(1406,1121526065091354820),(1408,6752265023136403062824),(1409,815243901531111464),(1411,136900472651816),(1413,1121527164602982497),(1414,1153058409308528824),(1417,1720444884026351671),(1418,9408965514402811355326),(1423,68725987041367),(1424,1126026915805282482),(1426,18790916125),(1428,8560104498502152011912),(1429,67),(1430,193529012559952),(1432,21475369005),(1433,9445881514501254799550),(1435,9445881514501254660255),(1436,8121016407),(1438,1148557009912316094),(1439,4362584119),(1440,196828621234246),(1443,8523395679382683246727),(1445,9408970018003512787175),(1446,2293777),(1449,2576128491667288936085707345477676),(1450,136349106503689),(1452,1040457421158785193),(1454,202317522018321),(1455,16913375436),(1456,2695489),(1457,1153058409375342773),(1458,9371990951566763475142),(1459,29058670640),(1461,1076482913400971334),(1462,1148557009039925468),(1463,14905446628856175190060),(1467,139654017433777),(1471,1121496924677243037),(1473,1135026966690889852),(1477,16040902799),(1481,981897982156013608),(1482,124809335308436),(1483,193520556679197),(1485,193520556818509),(1487,252559716987521837668862312452),(1491,23624147041),(1496,9408978994412817555616),(1498,140200551743647),(1500,990907379897245829),(1501,9187482971285390737566),(1502,27716804695),(1505,53199193144132843315757192),(1506,117661570228361),(1507,9371815281490656215056),(1508,56630687752233),(1509,1071984270166999175),(1512,11438305440069153259526),(1513,37782953658532082238308398),(1514,631425893781113018884086481077),(1515,20605184100368234123130393486849908742),(1517,9408965514403885097150),(1518,3088392),(1519,1477237308465479748),(1520,123707944009792),(1521,9408708777334588899358),(1524,75868803088981791333515432),(1528,15034138745),(1529,9150409306713055330424),(1530,9371990951566763212966),(1531,24092926039),(1535,1819630178432196663),(1537,9371774752393350267028),(1538,574468863360720706075104714918),(1542,9150598490336890331256),(1543,9150598493085333971064),(1544,77078356079878331784495263),(1545,77078171661973341225738360),(1547,9408961000907847622825),(1551,56631359144023),(1552,9408979025202364457129),(1554,9482747976646218530880),(1556,616564265785070718620582330505),(1557,9408965514402811355295),(1558,4362584081),(1559,1148555357825917087),(1561,99517816225964),(1563,18790645767),(1564,631424986385772032009985843350),(1571,20805115959),(1572,9297983259302731743356),(1584,140204712665279),(1586,1153061709319626942),(1592,1220729),(1594,140204712976577),(1596,8560329707621518287023),(1598,810742502202318983),(1600,9445881522747927412910),(1601,436896997979709460),(1603,792313664112126145552525205510),(1604,9445872513899338244253),(1605,792366253861023416917319458822),(1606,16643792983),(1608,53332622516244),(1609,11807303351597028188180),(1610,1139538264443338925),(1611,13577375647635077586992),(1613,4362412052),(1616,1148554809681158351),(1618,21542395911),(1619,1842030526073356337),(1621,227057674756183),(1625,136354743648309),(1626,6308945940),(1632,125355600289832),(1634,53332622835732),(1636,1153061709319733357),(1637,136900472733736),(1639,9445872501804106473676),(1641,3514388),(1644,2531348)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2743080 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc2a102ca9b10e1 0x8c3db80a303f6 0x9041ce40238882 0x7ee1db84328147) (w 0x1f0c21e814d0f69 0x2360118101011a 0x1d1a156c34d11e9 0x123c24887c51856)) (q (w 0x954492430b890a 0x26c212ac2950bce 0xc1c4d843238636 0x207c0b0849e8667) (w 0x27ea19bc595047a 0xd1e03185bb0cda 0x5419b80550ff6 0xa5400a829912fe))) (q (q (w 0x4046608101011a 0x23414a80150046 0x164c3c94299887a 0x521aec789066f) (w 0xccc492439d9416 0xb4c088433384ae 0x2012088c7c9100a 0x53413e43d18b2a)) (q (w 0x8c08085970ff6 0x53419b427d887a 0x2b221ecc7850f12 0xccc55a801f091e) (w 0xf6450583d9029a 0xff42854333802a 0x164c3e68733047a 0x95c191894907bf)))) (q (q (q (w 0x1f5a191c3d904aa 0xf64191881f068e 0x5419989eb04aa 0x40414c843d04fa) (w 0x2022046c08d0046 0x53440942558b26 0x8c21e87f904aa 0x8e04684410202)) (q (w 0x20f2046c9b90d75 0x2352080c05508a2 0x46213ec81500c6 0xa4046411984ca) (w 0x76c0fe80248053 0x96412d802903ae 0x46400a89c504e2 0xa629180270b3e))) (q (q (w 0x148c01488bd0201 0x108421e88070f2a 0x1884342827c8053 0xa4046c06301d6) (w 0x232014c441069a 0x76a046c34d0882 0x406029805f178e 0x9f601482f51275)) (q (w 0x24940cd824303a5 0x148c151827d002a 0xa4013808d0f2a 0x6cc0a68ac68053) (w 0x154563408d9042 0x2343ca8523117a 0x9c01482a91042 0xaa402d408d919e))))) (q (q (q (q (w 0x278202dc0270052 0x19bc35e891d08b6 0x2cc07386230386 0x17d416c88f10e7e) (w 0xc9408c8183002a 0x9c01488351656 0x110440a808d0b3e 0x466011843d100e)) (q (w 0x9f60758463054d 0x40422982cb0e7e 0x205402d859f0b3a 0x46444587d90882) (w 0xaa4410808d0b32 0x305a014c0270052 0x16e0658949138a 0x3012046c4e50415))) (q (q (w 0x66c0348c2f048a 0x16c0b5894902f6 0x2d2c2ee41018a46 0x1074157858a8233) (w 0x11f410382f303e2 0x288408282a916b2 0x328460b812912fa 0xa43ae852309ca)) (q (w 0x4061508100840f 0x198c42a83c90855 0x81a105c6bd0d62 0x1354231872b0e0a) (w 0x1f5c2c987cd0416 0xff401182650062 0x15c2fd8bd0840f 0x70c07380eb016a)))) (q (q (q (w 0x1354105c6bd0cc6 0x4043eb872b08c6 0xff410380151842 0x148c0d98b2b09fe) (w 0x1c3c21280290046 0x1d2424885f0840f 0x305c0944207840e 0xb942728ca10bb2)) (q (w 0x1f5c2c982770f9a 0x4a629180230d5e 0x61c01a84e50675 0x164c13c8bd10f9a) (w 0x8c21281b309fe 0x4a443f81bb0c76 0x134c26a848508ae 0x186c0e1885b0d7a))) (q (q (w 0x2cac1038b4d07fe 0x28a01ac7d10052 0x58c09e871d07fa 0x14f42a8808f08fa) (w 0x328408285571706 0x165c40f84e50142 0x148c45087590eba 0xd42ca873d0166)) (q (w 0xc405d80230052 0x12fc08c40a184ca 0xfc5e840a38aca 0x13fc41881e30c6a) (w 0x215413280310366 0x9dc17382ed04f2 0x8c073861b10b6 0x22cc3378c930b2a)))))) (q (q (q (q (q (w 0x284073861d0c46 0x193c0dd403f806a 0xbb40e186bd1656 0x188c337832905ce) (w 0x4660b9808c8143 0x8c05085931032 0x4a607380a18a46 0x6ec32782ed08d1)) (q (w 0x308409441e39656 0x8ec4c241298a46 0x7d419741298252 0x188c37a866f0b66) (w 0x5a430241f58c3a 0x1ae42d981bb08be 0x6442d88550dea 0x199c334866f194a))) (q (q (w 0x8ec2a3832f0d36 0x6cc59584ff03be 0xb9c59f41698046 0x77c2de81e283bf) (w 0xbb40578b6e840f 0x3ac3f98535040e 0x78c35e86630386 0x2132057c1df1656)) (q (w 0x17741af83fd090a 0x5ac2b3806902f6 0x2d439b805b1292 0x1fca103c2a10a46) (w 0x308459580050142 0x28600a81690a46 0x14c4050846309b9 0x8c0d98169015e)))) (q (q (q (w 0xd9c49140a189fe 0x81c1fe80a100ae 0x540b480af05ca 0x28627f80230366) (w 0x1d4a103c4630259 0x81c01b87370202 0x10945958c2d0e32 0x2bc05080150046)) (q (w 0x5a401181b309fe 0x1d62050c0150252 0x21342428491134a 0x5ac034817b06be) (w 0xa841fe805b1292 0x321a02dc5231842 0x1a607380eb00ae 0x2cac080c6710386))) (q (q (w 0x1fcc0f441298046 0x19ac652885b0c3e 0x116c363838d0cce 0x1a8435e891d172e) (w 0x60c02d873d0252 0x5461080a11062 0x6cc5958035007e 0x57401480230a46)) (q (w 0x98459040358052 0x206c28b403f8b52 0x2cca02dc02503e2 0x164c4bc40a18aca) (w 0x147c0a641299012 0x5a621e87f882bb 0x5ee24786a10851 0x52e0a083930295))))) (q (q (q (q (w 0x1562f68b6300a9 0x9862b38c330b99 0x63214cc9690551 0x1534082418d87fa) (w 0x69e0d3899485e7 0x4da191c5df0d5d 0x252409bc085063e 0x1e345ff40f181e2)) (q (w 0xf7c3eb433393f6 0xb0c0d343478efe 0x1e4a0d3c94905aa 0x2be3c68785015e) (w 0x1e243fd8063085d 0x2540ff807a86cf 0x3c005407b8136 0x3e50b87f88017))) (q (q (w 0x1f22008c0110015 0x172a007c00f08f2 0x139414c40958abe 0x16c409441ff8a3e) (w 0x211401441298882 0x5430785231842 0xa6601184410f96 0x9521e4c99104a9)) (q (w 0x14c0ed83d982e6 0xf240c38a8b01d6 0x11042918023002a 0x1a21e4c29912f2) (w 0x1a659586690c3a 0x6140fe827f0791 0x27144958ae704c2 0x22f42fa85c107b2)))) (q (q (q (w 0x110414c89790a46 0x8c41a84185802a 0x3140f780130e26 0x148c0c280b3019a) (w 0x61622087cb002a 0x24ac16a826115cd 0x952118c5a3138a 0x6141e342618a3e)) (q (w 0x4820c2c4410f96 0xa841e3427f82b6 0x5422087cb030a 0xa660c385e4830b) (w 0x65216ac23f0241 0x54291815d04c2 0x23412a4261830a 0xc9443e805502b6))) (q (q (w 0x540c2826116c6 0x1464045851686a3 0x18c21282990117 0xa6427282548533) (w 0xd4416a87130286 0x1d34192887d00c6 0x5640148b630ece 0x8c00a818504c2)) (q (w 0x2d8c2c9887c84ab 0x540c28261064a 0xa6408c88088533 0x15400a82550f0e) (w 0x520c2c18504c2 0x6140b441198232 0x29ec04541698882 0x1c4436f81430c8a))))))) (q (q (q (q (q (q (w 0x12245e987eb0ae6 0x171417e874b0926 0xff42e388631626 0x654046815b07b6) (w 0x17b42ab8029087a 0x147c5868b0b02b2 0x6cc505806309ca 0x5a426480231656)) (q (w 0x22e5838015053e 0xbd421e81191595 0xd2045c08b0a46 0x2360b4808b09b6) (w 0x2a9428882cb0e49 0x123c655861b0d62 0x56402a8029032a 0x2340b4808b002a))) (q (q (w 0x5a41538b4c80ab 0x10a44d58436830b 0x70c42a85110e16 0x61448e86bd0d62) (w 0x22c02a859d053e 0x61600a808d02d2 0x1a2c36c86d303ed 0x64c31081c302f6)) (q (w 0x18c28883fd0a7e 0x118c39287370e66 0x13fc0c2845f08b2 0x5740ca851f1656) (w 0x2340b4808b00aa 0x15600a82cb002a 0x121424785d90051 0x22e0b485810852)))) (q (q (q (w 0x22c48e82ad11a9 0x70c42a86850d7a 0x5a4075861b0c42 0x6ec22f81e88117) (w 0x215442d8b2b09aa 0x5763458332811b 0x2c34045806306b9 0x8ec2a385788117)) (q (w 0xdd41fe80af0aae 0x1dfc3c9832b0052 0x13fc30d86d50a22 0x8c212805502d2) (w 0x6164a4801482f7 0x32ac01483750ace 0x32c04585a102f6 0x22e00a816905b2))) (q (q (w 0x1a1436c83110255 0x1dfc03185110c42 0x13d2095c16900aa 0x1b64411861f1656) (w 0x225c046417b8c42 0x2bc3c680570476 0x5ec28880eb0fe6 0x2c7c0c1842507fa)) (q (w 0xb6427f812b011b 0x2be00a81690046 0x2bc3c984770fad 0x32ac014823102b6) (w 0xb642ce80cb00aa 0x5a400a808b0b3e 0x2c1d1815c815f 0xa404f80a30eba))))) (q (q (q (q (w 0x2c7c19580050e86 0x1e343c98057006e 0x144407587f30efe 0x2bc333861b01ce) (w 0x22c2ce818305b2 0x41c02a80151656 0x17d2005c1690046 0x148c45e80350b82)) (q (w 0x5a426482d900aa 0x2e0058037802a 0x1daa045c2d90029 0x10f400740a380aa) (w 0x5a402a84c9002a 0xa22007c00b160e 0x1324057c9490ace 0x148c00a88bd00aa))) (q (q (w 0x52095c169001e 0x124565417b8196 0x7ac55382d90bea 0x161c0bd894913ae) (w 0x132409581c10afe 0xa84005805502d2 0x3c2918015117a 0x13240578b0a8017)) (q (w 0x5445e805502d2 0x2e005800f0a46 0x2522007c0370145 0x14c30940378452) (w 0x66c10e8b290652 0x54291800f1292 0xcda007c00b05ca 0x285c1b3842f00c6)))) (q (q (q (w 0x54585843d05b2 0x3c00582e502d2 0xdc00540498046 0x78a01bc049002a) (w 0x77c55886b10cca 0x1dfc3c68793011a 0x10f416c8a170d32 0x5427f80370a3e)) (q (w 0x3c00582e502d2 0xd1a005c02300aa 0x121c363400f829a 0xf544118739001e) (w 0x64c59583fd0622 0x188436c868500c6 0x70c35e86230cde 0x154011800b0a22))) (q (q (w 0x2cac4f0400f82d2 0x188c337878d0efe 0x1b2407581c30d7a 0x2cac27f885b0002) (w 0x1c9402a802302d2 0x1b22000c6370016 0x186c07380eb016a 0x1e34595868f0002)) (q (w 0x230a000c00b0e4a 0x2e5a01bc48708b6 0x60c01b80010416 0x2cac27f800f0e4a) (w 0x60b4800b0046 0x450b82b30f91 0x10f402a8169002a 0x3e26d87c88003)))))) (q (q (q (q (q (w 0x134c50284930d8d 0x2cac33386b1172e 0x12617883fd1502 0x122046c6c901d5) (w 0x1cba024c32b0ffe 0x10f4007804909b6 0x2c02a81690046 0x148c08c400b8052)) (q (w 0x3c21e8aca801f 0x2c2e08c21006a 0x5a400a80010a46 0x84410c89ec8003) (w 0x99401881468017 0x31f40d5400f8002 0x2c34014c991037a 0x153c2dc83e30ad2))) (q (q (w 0x11ec57e82a9046e 0x8c139841f08da 0xc422087f91616 0x126007800104ca) (w 0x9cc1f185690051 0xa600082650046 0x1394003822707ed 0x1534157814080ab)) (q (w 0x32540f8856f10ee 0x2c82051c51f09ca 0x8da057c40f0b4e 0x98c05781050a9a) (w 0xcec00680a303d6 0xa402a817d037a 0x8c1398b0d192a 0x139400082650062)))) (q (q (q (w 0x89460240298a3e 0x1562b78b7716ca 0x6841cb8411007d 0xf8c2b4899103e2) (w 0x1e1407b817500aa 0x17b42ef87c908f2 0x147c27280290b3e 0x3c22087f91616)) (q (w 0x12400082650062 0x1a1448887848053 0x9e41a2865f0342 0x26440f88187007e) (w 0x2c2c01183e30ad2 0xc422087f907fa 0x258c34f800104ca 0x106c1a684e50a3e))) (q (q (w 0xfe00780290552 0x343e482c104c5 0x9cc3c283f708f2 0x413280310046) (w 0x16a024c51f09ca 0x12415780251852 0x258c01f8237015e 0x11043fc802903fe)) (q (w 0xc400784e50a3e 0x42007c00104ca 0x3a012c4710902 0x11ec008400f887a) (w 0x241442b402988da 0x201fc49705fe 0x3c40280498b2a 0xf8c0a54055887a))))) (q (q (q (q (w 0x98c0f2899117ea 0x3c00382e303ce 0x6fc006800104ca 0x139402a84250a3e) (w 0xd202dc02304e6 0x2a4a01ac055118e 0xef432f40558c8e 0x18c02d818704f2)) (q (w 0x25e458580230366 0x1e4a011c00f0092 0x25e41fe8023006a 0x124496800f0092) (w 0x52000c00f0002 0x1514001400f8542 0x8e173802c8007 0x25440368133050d))) (q (q (w 0x275c06b8b010626 0xb60008659014e 0xd609e82cb04ae 0x6ba024c29f0029) (w 0xe4c667405b8096 0x1e2c1988b068147 0x2be22087870002 0x155c0148cc91295)) (q (w 0x2c542eb8c65090a 0x1e542f385a518c2 0x11043c383fd015e 0xff4231875a81ef) (w 0x10f41c887848233 0x176a095c0010f16 0x134c242849117c6 0x1e542f385730aae)))) (q (q (q (w 0x10f43c283fd015e 0x1b5c35a84410f0e 0x1ad448b41338256 0x4ae09584410f0e) (w 0xa7c2d082cf17d1 0x12443a189f91856 0x14fc3c4812b090a 0x46439281330a7a)) (q (w 0x10f43c280f70f26 0x11043c380010f16 0x2be05787950bce 0x295a07bc46d0145) (w 0x2922095c0c906ae 0x10ec0f94133897e 0x4c616c81308283 0x242c049804715d5))) (q (q (w 0x25120a3c3d700e6 0x27920a5ca57069a 0x295c352835708de 0xf609e803d00da) (w 0x22ac35e848d1549 0x284c01b81c303ea 0x84c106877d05ce 0x25b4194832f05ca)) (q (w 0x32c581872508c6 0x1dfc3c687810166 0x53600a8785015e 0x1e2a0b4c5f10f09) (w 0x15b20c9c00106ca 0xca417285dd064e 0x2bc3bf80010e82 0xd45ff877c832b)))))))) (q (q (q (q (q (q (q (w 0x1e341fe892312ba 0xe3c0ca80af0efe 0x1e343c0848d0d16 0x64c2488743163e) (w 0x5340b484851262 0x1e1400a87930746 0x12340ae4035887a 0x5a458f878d0f02)) (q (w 0x1dfc01a82950efa 0x543c983a3015e 0x199a01ac43d0f0a 0x1e1401a815d977a) (w 0x1654000878b087a 0x258400a40358f26 0x4ec087813882d3 0x13541d4814c821f))) (q (q (w 0x2cc2318595021a 0x70c35e861d061a 0x165400a80cb0e4a 0x1e4c21e80b301ce) (w 0x43612d80148197 0x12440008abf0f15 0x4f4016413b8e86 0x1df44ae829504ae)) (q (w 0x1e544988395109e 0x1e2c1b280af0efe 0x16a016c7850002 0x1b403981c71602) (w 0x8bc09980930136 0x19c4194832f05ca 0x1e2c029876f0d42 0x21c057877f0002)))) (q (q (q (w 0x43c583651246 0xd944ae892280b7 0x10f43c280010f16 0x24c09e805a8127) (w 0x1d745c98abf0996 0x1e2c2ca8015005a 0x1e1409d80350002 0x118c39280cb087a)) (q (w 0x307c3c5402d8f26 0x10f43c2802d0002 0x158410a857a805b 0x19c464b832c806b) (w 0x16e37486d90dda 0x52049c1dd1061 0x9c400a40cb82d6 0x4ee42380148267))) (q (q (w 0x520a6c2950029 0xb2400a416b857a 0x31606280148327 0x520cac26d0029) (w 0xa7400a40cd819a 0x5c60b880148357 0x520d7c2930029 0x99416e41bb84ae)) (q (w 0x6fe12c8014837b 0x520e0c2c30029 0x994152417382e6 0x5f6132817c838f) (w 0x520f1c26505bd 0xb5c00a41e784de 0x7ce32c801483d3 0x520fac26512ad))))) (q (q (q (q (w 0x23bc00a41f793ae 0x82e483801483ff 0x52108c9d30029 0x271400a42139302) (w 0x3060608014842b 0x5210cca2d0029 0x291c00a421d94da 0x8a651f8014844f)) (q (w 0x52118c9ab0029 0x1d9400a420d841a 0x95647c8014846f 0x5212bcb7f0029) (w 0x56400a4259915a 0x96e5dc801482b3 0x52130c2651335 0x2b4c00a42639806))) (q (q (w 0x9be50a801484db 0xc2138cbd50029 0x9ac00a403184ca 0xa0e141801484d7) (w 0x58a144c2650815 0x2400a416384ca 0xa4e38680148013 0x52053c0a70029)) (q (w 0x115400a40c7818e 0x5de0bb8014852b 0x52067c265019d 0xd8400a429991c2) (w 0xa7e2278014853b 0x52150caa90029 0x99408842a59256 0x86e10d80148223)))) (q (q (q (w 0x382153c50f0029 0x3c400a40e184ca 0x560d3801481e3 0x69e0dc86db0709) (w 0x35e06b80d10d95 0x25da0dcc06304d1 0xa8c3c2832513ce 0x197c36080010ffa)) (q (w 0x25dc0c5827884cb 0x1ff41518785064a 0x155c28242698002 0x197c3608c61123e) (w 0x25dc0c5880704d2 0x1ff41518785064a 0x9e413285ed0002 0x1e1419289770316))) (q (q (w 0xf4400087fd0546 0x14cc3fe40498092 0x17b41e842658002 0x446192811084d3) (w 0x9943c2826912e9 0x9a62cb80490ff6 0xaa62d681bf0b15 0x13e2156c84107e1)) (q (w 0x4dc0c242af842a 0x40608086bc826f 0x2d465a42b3923a 0xb0e2c682a6857b) (w 0x5fa164c4cf1025 0x8c0b2417f9536 0x59661789028047 0xb2e2d285bf004a)))))) (q (q (q (q (q (w 0x7a167c24113d9 0xb5e53082d5890a 0x120a16cca191005 0x11d412842dd8766) (w 0xb7e2c6882884a3 0x100c2be88fd0d29 0x318451442e3847e 0xa4c09a828c85eb)) (q (w 0xc462a680ac861b 0xca2195c14d0505 0x1e52199cb3d05ca 0x2bc3bf83330c7a) (w 0xcce3a181dd0f22 0x1e4a01dc03b0c09 0x108a098c58d0262 0x39c0598a4f073e))) (q (q (w 0x1a1c5ee805900ae 0x115c230845b0386 0x55c3ba86ed0dd6 0x10343c0878d0b36) (w 0x1c942c681030f0a 0x40e0a087870262 0x1e42098c3fd0b95 0x1e420a0c103087a)) (q (w 0xcca19bc1030882 0x1af43be8671147a 0x1abc22b891d0566 0x1dfc3c0878d0bbe) (w 0xb40a08785015e 0x40c3c883370f0e 0x4198878a815f 0x40c3c887850667)))) (q (q (q (w 0x1e1c0a080af0f2a 0xccc3ca40af866e 0x2bc392847f0646 0x1e140818791005a) (w 0xb619b87870282 0xb42428abf1995 0x40c3c880010f16 0x7fa016c1410f0a)) (q (w 0x40e0a680af8422 0xd20a0c3f30ae5 0x1ba436c86e310ea 0x8462578404806b) (w 0xc439d8a03104d 0x1104169859109de 0x217a199c2cd0876 0x1534008433785fe))) (q (q (w 0x1f54422883a8677 0x10a42428760868b 0x199c42a8bbd104e 0x1c6c0a28c10868f) (w 0xd1c41f8a250eae 0xccc23a8441068a 0x7745f081dd03fe 0x21ec1a2c46b0666)) (q (w 0x32021a2c3450b22 0xbfc430434784c2 0xf6064803c85ff 0xe1c1bf80190075) (w 0x8dc14c852c8077 0x41ab825b0b12 0x8dc4bd8b64846f 0x161452b838f000e))))) (q (q (q (q (w 0x1e066835704b6 0x8de1268143067d 0x100c34a88fd0af5 0xc0c11b8711047e) (w 0x201c2ac8c9110de 0x17b400087fd0b4a 0x21bc64843038092 0xc041718711046e)) (q (w 0x1242f682690f6a 0x99407087b4846f 0x12401680010ffa 0x99617587b481c3) (w 0x16fc29e80e1046d 0xb3416080fd0606 0x17b401687f905a2 0x3f40dc40e185a6))) (q (q (w 0xb4c3fc802d059a 0x38619980e108ae 0x2bcc24284570645 0xb5c1fe85571212) (w 0x3843e4802d047a 0x18c568802a846f 0x201c2ac823d07fa 0xb400087fd046e)) (q (w 0x1882015c0e10f92 0x234407685011486 0x38611e806312be 0x6f2015c02b0521) (w 0x7940f580111912 0x455d8c650832 0xb2a11bc5df0b4a 0xc940de894b0a7a)))) (q (q (q (w 0x1f2413482648583 0x26843fc83fd0582 0x8942ab81eb03ca 0x455d85a50bae) (w 0x9962ef8b3d090a 0xccc22680f70985 0x3de2ef802b0b62 0x2a400981790511)) (q (w 0x244c14d89cf1326 0xbbc01287b510ee 0x1d2c07b87c9037a 0x7ac10f822504ca) (w 0x31942eb8b3d03ca 0xac00082e51576 0x2eea054c5df0b4a 0x319401589750146))) (q (q (w 0x1ed2051c5df167a 0x94051829b167e 0x31940f281eb037a 0x177c01580011576) (w 0x2cfa012c3250152 0x1fe2051c7b50152 0x110422b81bd825a 0x94051831b14a2)) (q (w 0x9605485df0b4a 0x177c18f847514a1 0x6f42d2802504ca 0x99418f8a5108ae) (w 0x2a42ef85a5004a 0x82443087b4804b 0x943e481110152 0xcd413240a38b62))))))) (q (q (q (q (q (q (w 0x2ec40518ac101ee 0x401287c90092 0x962ef85a50056 0x121443b853d1295) (w 0x2cf4024c0290aae 0x169463280a38bae 0x25d41a287f907fa 0x3c14187b50bbe)) (q (w 0x4b2054c02b004a 0x1f2457c855308ae 0x7ac187831f0642 0x1fe405482e503fe) (w 0xa0c4ba87b5068a 0x16942ef8025001e 0xca43e440258056 0x171c3818671059a))) (q (q (w 0x1ff401288070ab2 0x7fa054c2e50002 0x3c0dd8287032e 0xb341bc87c881ef) (w 0x2a407b87b50ab2 0x43fe8025100e 0x1be42e340a98056 0x4c06889d481ef)) (q (w 0x812088c20d02d2 0x14e433786bd172e 0x39c30d86230386 0x1ff43ed87ff0176) (w 0x2114403412d8002 0x17c5414169804a 0x108c093834d0e22 0x35c1fe847f0192)))) (q (q (q (w 0x65c18c88b7149a 0x240c0b487b50536 0x24bc3a5812d0e5e 0x2a401288070056) (w 0x124c2cb8ae08057 0x1af42698a05172e 0x16c431081c30db2 0x9440385590fb6)) (q (w 0x1f24169872f0152 0xff400087fd0056 0xb4c05480fd01ce 0x96148802b0f92) (w 0xb2015c1db0059 0xc0410c40a982e6 0x3f6149821881af 0x9b2093c58d1075))) (q (q (w 0xb2096c5e904de 0xdc4008416983ae 0x6f60ee87b482e7 0x8420ebc0011849) (w 0x456041db828a 0x7ae0dd829c83cb 0x2bea108c41506b1 0x68c15642198002)) (q (w 0x9961958270844b 0x4da005c2170015 0x9240164137827a 0x926125802c842f) (w 0xb20b6c16d0059 0x90c01640cb8196 0x92e127802c8487 0xb2127c5250059))))) (q (q (q (q (w 0xa6c01642698a42 0x9be151802c84db 0xb2138c2970059 0x91401641ab8356) (w 0x7360e6802c848b 0xb20e2c1c50059 0x194016406780ce 0x5c60b8802c80cb)) (q (w 0xb20d7c1af0059 0x72401641cf839e 0x65e0cb802c8393 0xb20ccc1990059) (w 0x684016419b8336 0x67e0cf802c8343 0xb20b7c16f0059 0x72c016417582ea))) (q (q (w 0x6760ce802c8397 0xb2007c00f0059 0x74401641d383a6 0x7660ec802c83a3) (w 0x6b2016c1d50059 0x6cc0be41ad8366 0x7560d9852a82fb 0x1aa141c1b30a51)) (q (w 0x12f453c406b8366 0xa2605484f88367 0x1ccc3a780b10e29 0x29620880a48163) (w 0x27214bcb9b0685 0xa6e037824900ce 0xa7618f85670431 0x4ae1c78a7f0255)))) (q (q (q (w 0xa8e2bf85bf0159 0x260a156c5ef0159 0xa8a160c71b16aa 0xe4c1c78105055a) (w 0xb2e22083c108e6 0x11041e084730545 0x2d5420089228547 0xc1426342d18e36)) (q (w 0xb440a784e3067e 0x7240e2816f134e 0xe4c1c782a309f6 0x10ec401882706ca) (w 0xf041db847306aa 0x110415682cb0882 0x101c18883c282df 0x716220847306aa))) (q (q (w 0xb043408bbd104d 0xe20e4c82706ca 0x1e4009808100ca 0xfc40d180c50486) (w 0x161c10a81930532 0x5bc05481ab09f6 0xe61aa84730786 0xe4c01c8c0d0391)) (q (w 0xe6220843b1006 0x4c20880c50845 0x71404e806700ca 0x23c0e4814f0496) (w 0x200c01c83b50a9a 0x110423983550876 0xc3403f81ac8073 0x1d5c5f989dd0272)))))) (q (q (q (q (q (w 0x136441d839b0942 0x4d4109812d0532 0x209c5e487c10376 0x165403cc14f0882) (w 0x1f0418080e91072 0x10ec40188271792 0xc440f540e98882 0x1a243228947030e)) (q (w 0x3a438d82c1047e 0x2f243e083650aa2 0x10ec40188270072 0x56c3df40e98882) (w 0x75434484fd0c8a 0xe41b2871b0582 0xd5421d8803104e 0x13f2096c0e90882))) (q (q (w 0x1e20b7c44103aa 0x1dc180816f02fa 0x4b420380710786 0xe45e487c101d2) (w 0x11cc1aa843b1006 0x1ecc01cc441104e 0x99a038c44100c6 0x2d84512407799b2)) (q (w 0x1d403cc71b0582 0x2a403b80bb0e76 0x27f203bc36502b6 0x1dc27d8b950166) (w 0x1c43ea8803104e 0xe423983550876 0x2d5449140778882 0xf0a074c3ef181a)))) (q (q (q (w 0x209c1b280e900ee 0x11cc1aa843b1006 0x1bca03bc3930882 0xaac170412d977a) (w 0x15cc341801a82df 0x19341b583f30cf2 0x8ec11a816f1156 0x1fb441684e9065e)) (q (w 0x156c0a0416f8faa 0xd940ae816e8283 0x1cec09685b308ba 0x25c5aa415d9072) (w 0x111c3ab8089109e 0x16cc59f82ef0692 0x73c0e687c1018e 0x7c414482a5035e))) (q (q (w 0x7045ca8423014a 0x200c2ca80a902f6 0xd9409684410876 0x226220843b1006) (w 0x13240a084650b65 0x29608387ed105a 0x4b40528bbd0da9 0x10ec401815d0112)) (q (w 0x154422088390faa 0x1dc29e854d011e 0xd941c983a301d2 0x11040388803104e) (w 0xe423983550876 0x1c60ce82868073 0x9a408283110511 0xe4c272838f00ef))))) (q (q (q (q (w 0x2261aa84410072 0x222052c0310159 0x2c4c5a9408981f6 0x26542ab80c79076) (w 0x10ac214835f0a3a 0x4840db8239030e 0x21543f6882d02b6 0x1884320861b10ea)) (q (w 0x1c03540e981d6 0x2f140408223132a 0x13ec047809d0132 0xfc4126820f01d2) (w 0x5dc1d1838f02d6 0x1f540a7833309ca 0x18438d84070112 0x188434286410db2))) (q (q (w 0xe400487c101d6 0x11cc1aa843b1006 0x1472003c44100c6 0x2645e2822b0446) (w 0x1ae1f88339013a 0x10604e80410131 0xe3c27d808f00d5 0x1f540a7833309ca)) (q (w 0x18438d84070112 0x188434286410db2 0xd5421d803901d6 0x1e003844100c6) (w 0x138c2ab85e9018d 0x10a41af84850a3a 0x8e411981870856 0x1c0ad8121036e)))) (q (q (q (w 0x18438d814f080e 0x13943f6882d0746 0x21d442a80890faa 0x1b6434286410c36) (w 0x243e080eb0c42 0x11cc21d88030072 0x200a003c44100c6 0xe421d806b814a)) (q (w 0xe3c03b80070882 0x13941c9844106aa 0x8bc0e840078072 0x13940ba869e8073) (w 0x674009407784d2 0x226448888f04be 0x156435f85090fe9 0x2660548254811f))) (q (q (w 0x32c37083130275 0x31400940a582e2 0x2be37080ae818f 0x29405780cd03e5) (w 0x20541cd84a10e9a 0x296000880b0656 0x324057ca030e61 0x3a605280011016)) (q (w 0x168c27e85b91729 0x5d4127869f06b6 0x29407485971012 0x4f44ee890281d3) (w 0x1b545ae8713015e 0x12843a686e1011e 0xd942ac839b090a 0x2263708088811f))))))))) (q (q (q (q (q (q (q (q (w 0x1cc423f8a990645 0x177c12780891406 0x440588bb0b4a 0x22607480a5084a) (w 0x1cc057c0651445 0xb6c00981058492 0x2052090c13d0e5a 0x2940748089011e)) (q (w 0x74a044c0011016 0x222047c28701f2 0x65c0f5408984da 0x29e2052c19307e2) (w 0x32c01540e986f6 0x1160cc804503e2 0xa4259833b10e5 0x1f0a096c85305ea))) (q (q (w 0x4209dc8291792 0x74a050c0a10352 0x18c41944045808a 0x5c409941419926) (w 0x67403281d0829f 0x67406e829e82bb 0x36c289416f835e 0x82a0bbc4bd063a)) (q (w 0x329c1c6417d835e 0x149a0d6c32f0353 0x7060e881d90152 0xebc45583cf0a05) (w 0x17742ab85730f1e 0x2cac17282e705da 0x420e2c447090a 0x420e4c2b70896)))) (q (q (q (w 0x10404d80750106 0xda40c885068083 0x9240c381d08107 0x6461728bb504ea) (w 0xc54143819703fd 0x7360dd81af03d2 0x73e14280f903a1 0x2f2a01cc1870071)) (q (w 0x92404e41d58ace 0x20ca04ec13d00e6 0xddc0d0806501b2 0x125422f81a88343) (w 0x1b4453782e9088e 0x7ae1fe87a90eea 0xf4c2b1868d0949 0x214122822c8417))) (q (q (w 0x66e2b3819b063e 0xaea107c3b916bd 0x15345b6421386d6 0x12dc07a81368447) (w 0xc545da874681eb 0x36606c8372826f 0x14ea0b2c5a502c9 0x39c2ee8a4f0aae)) (q (w 0x111c2d285b105ca 0xf2c3d4822b890a 0x10944578b2b0e8e 0x1bac35c86ed0386) (w 0x16402b86e90db2 0x1ec42cd877517ba 0x220a11fc7b707fa 0x155c2b983af15e2))))) (q (q (q (q (w 0x111c1fe8b2b049b 0x17740f4813684ab 0x1b6411f811d04aa 0x1b8c37484850d7e) (w 0x1eec2cd81570eea 0x10942e087b7115e 0x1ea209bc5910b4a 0x16943ba86d1038a)) (q (w 0x1ba436c86e30d7e 0x2f420e2c3fd0b36 0x155c3c7864b0c6e 0xb9417382ed0bba) (w 0x7145ee805704ee 0x1bb433185a507fa 0x7162cd86e90db2 0x208c2cc85f9026e))) (q (q (w 0x2e9c2cd86e90db2 0x9b62cd86eb0d72 0x20340458c8b0e61 0x70c3388bdd00ae) (w 0x9b413ac59b0dda 0x17e409b85911656 0x8ac13b426d8b32 0x8ae48e83fd0796)) (q (w 0x8ac12a87010bb9 0x12145ee805700b2 0x10942e08775123a 0x17e409b85a51656) (w 0x1f2c3e787d10b32 0x1afc37681c30cc6 0x1b6437586b90dc6 0x956136859b0dd2)))) (q (q (q (w 0x9b6547834d0439 0xf745da82491215 0x2b042ec85d5010e 0x1940338012850b) (w 0x2a3c0f5888280cf 0x1ca42c8821d069a 0x4dc3e1834f08c6 0x1a1c59584250b82)) (q (w 0x1b6441186eb0d72 0x55c22384570dd2 0x1c8209bc59b0eea 0xd3c231888304da) (w 0x1ae434384250eb2 0x176a0f5c44708ae 0x111c2e082e5049a 0x71435582df090a))) (q (q (w 0x1dd424281370dee 0x2cac212815707fa 0x1afc376866304aa 0x1ba436c88230dc6) (w 0x9d452541378b36 0x4dc3db8b2b0b22 0x93618f8184826f 0x121422b86af14e1)) (q (w 0x1f2c12a8775123a 0x4dc2cd86eb0d72 0x54455583a6826f 0x103408380c90216) (w 0x73212ac425115e 0x15ac481426d8b22 0x1d410f809684eb 0x844008856d00ce)))))) (q (q (q (q (q (w 0x4da108cb8b04ea 0xb0c0fb427584da 0x6ec0d7816f13e6 0x166413a85f90b22) (w 0x29740d641f7826e 0x7de35481f6835b 0x7dc09b826d1495 0x4c03a80ae826f)) (q (w 0x10e20fbc03d0022 0x7da025c04f0096 0x6bc0a741f7827a 0x4da0a7c1510376) (w 0x178c56141378876 0x90c182825284db 0x11c0e04253842e 0x702027c37b009e))) (q (q (w 0x13c21c804b0086 0x9d60ba82c48097 0x1435c8b97149d 0x20c22384950032) (w 0x299c04f86eb17ba 0x37c2cd87750da2 0x1f0c41488310872 0x9b4129804f0096)) (q (w 0x16440d5840d0b32 0x13e1fe8b2b026e 0x20e5278b97044d 0x6435c805711be) (w 0x299c3758bdd088e 0xf142cd87750da2 0x4dc2c88325009e 0x204c3ac83fd1656)))) (q (q (q (w 0x4dc2c882cd0876 0x2140d840198b1a 0x50c025884b0382 0x220c38e83c50496) (w 0x111c230805300be 0x166c3ba86d117ba 0x204c418873d07fa 0x10342e084250b32)) (q (w 0x2cac0d582cd0876 0x164400c81a3023a 0x9640a54019826e 0x163400c404b86be) (w 0x6609b8591014a 0x7d445f82f30021 0x13942d280291642 0xd340618a568053))) (q (q (w 0xd7c1bb89450026 0x13e20681510872 0xa3c1bb825f0025 0x30e0cf81510872) (w 0x8fa06fc05303a1 0x1ae448e8823038a 0x166c37486d90dd6 0x1edc37b874c826f)) (q (w 0x1bb409b81438cc6 0x8d410541378b36 0x1dd41fe857d0ae6 0xa740ff414b923a) (w 0x164400c81370363 0x1dd402b822a826f 0x70c33187f301d6 0x1b6437586b90dda))))) (q (q (q (q (w 0x1d220e0c59b0dd2 0x1f443e581c10362 0x164400c81370f62 0xd3c0d641379656) (w 0x7ac37b83cb0f86 0x170448e8775088e 0x1bb433186711656 0x208c2cd86eb0d72)) (q (w 0x1ba436c86ed0286 0x96c00941438b36 0x10e40f680d3069a 0x111c1d7804b1106) (w 0x24743ba814b08ae 0x164427f85c1084a 0x47437586b90d0e 0x1b64411840d168e))) (q (q (w 0x292c00c859b0dd2 0x29c42c881431656 0x15c041404b826e 0x2f7407387f3088e) (w 0x16341e587750da2 0x1ae437681c30b22 0x1ba436c88230dd6 0x68a041c3fd0b36)) (q (w 0x6d439041378b22 0x31d41fe80830eb2 0x1bac35c81370032 0x31d45958a4b0b36) (w 0x220a041c04b0032 0x11843438a57073e 0x1b44375844708ae 0x1cf4153859b0eea)))) (q (q (q (w 0x2cac2e084251062 0x31d42c8858d07fa 0x645a3811d026e 0x20c63a8a4b081a) (w 0x53a025c0190096 0x229c14f8013019a 0x20e0cf81af02de 0x1644041843b0095)) (q (w 0x5c452040198032 0x6ec15380a70266 0x1ab2025c16f035e 0x20e434813d028e) (w 0x1cf200cca0f0031 0x1dd43db41378b2a 0x50e00c84ab090a 0x1d320a3c97d14ad))) (q (q (w 0x12ac24286cf0eea 0x128a0a5c019097a 0x12140a1814b0eea 0x662c880190956) (w 0x640e680a50095 0x66507858d0b22 0x50e249855f0261 0x84a04ac4930129)) (q (w 0x1844649414b8f1e 0x1b1405f414f8ce2 0x246426940bf8d7a 0x2d541ff8a3a835b) (w 0x8bc0fb41b18e36 0x70616789ed0e36 0x43c2cb81471039 0xf5c00681c105ca))))))) (q (q (q (q (q (q (w 0x4ac51a8a7901d2 0x1d5c25e875d0022 0xf14413855b1142 0xbbc48c83ca801b) (w 0x12f414e8902821f 0xc94006810f0eae 0x2cc4091400d8992 0xf2c35e86710652)) (q (w 0xb043418b5c821f 0x155c1af81210e36 0x1f0447d80db0d5a 0x12f42d2840d001a) (w 0x1d5c3ae80110256 0xf1441686a3021e 0x16c422b810b08ce 0x363f6882d020e))) (q (q (w 0x9a427282b90051 0x1d740b280108053 0x29e2087c8a10eae 0xd7c52b86a509e6) (w 0xe2422b83a704aa 0x48c53b86888247 0xe8c08a87ed0b62 0xb9436e89d88383)) (q (w 0x16c409181c10d0e 0x4541d785a50fda 0x43c3e08cb30746 0x20ec1fe800d0746) (w 0x2bc4588190801b 0x3a461c85ff00ca 0xf40088a3500ea 0x1d5c25e8165027a)))) (q (q (q (w 0xc943e081c70dee 0x194425403d8b4a 0x4bc08b82450102 0xe3c65981471206) (w 0xf7410840758992 0x1774172811e8103 0x440b287570102 0x169401e8075022a)) (q (w 0x134c35e862d0cc6 0x240a03ac1b107fa 0x10c428e40818336 0x5442e7828f0b0e) (w 0x862061c19f0186 0x4ac08a80110aca 0xbbc3e0886d0186 0x6b417280810eae))) (q (q (w 0x132419281b100ea 0x112441d83fd081a 0x115c0068445088e 0x1c6c0418756801b) (w 0xb3c2428497045e 0x209c2ac813113da 0x20e338887080eb 0x42c23380bf0d22)) (q (w 0xd7c46e83a6817f 0x286c2b986ad0dae 0x1d5c05f83a3075e 0x15643e0807505ee) (w 0x20b40838827108a 0x1d61fe840d0fda 0x1d5a05fc8450019 0x43e1d18a1b125e))))) (q (q (q (q (w 0x104c08ac1730d59 0xe8c087892f0eae 0x20b408381430216 0x16c403a840d0fda) (w 0x124c0d081b0821f 0xe8c095810b0026 0x20b408385b108ae 0x286c08a41178fda)) (q (w 0x1d5c209872d022e 0x2fc3e0810f05ee 0x3420685b100ea 0x1441f484c480eb) (w 0xddc0d08065009e 0x295c09780c901ba 0x1f041b7819f069a 0x2374438889d0cfa))) (q (q (w 0x1ad4413867110ea 0x6c444486bd0d62 0xe2c222848909a6 0x115c21283fd00ea) (w 0x342e0882d0992 0x25b4286400d887a 0x2ec2428cc4809f 0x18440a0826680a3)) (q (w 0x2ab435e80590ce2 0x6a202cc0bb09a6 0x12541e6898505d2 0x20b465984e900b2) (w 0x16605d83fd0fda 0xe203ac0bb1989 0x2614384806702ea 0xe605d80d3146a)))) (q (q (q (w 0x5c194802304cd 0x1a243388611029e 0xd3445f894501de 0x3a40678a57028e) (w 0xf3c1e983c50072 0x20b441380751106 0x2ec0f7871b0fda 0x32cc27483fd00a2)) (q (w 0x109439d80590eae 0xc940e387c1081a 0x32cc1fe80510052 0x5e206883b0e76) (w 0x23ec1f182610ad9 0x1dc06140238b4a 0x5c356831d0046 0x1abc02c87571966))) (q (q (w 0x103439d832500a2 0x1d200bc83b07fa 0x165c00d402387fa 0x19dc335835f11ba) (w 0x121454e82050d5a 0x13c1fe87c10046 0x10343f6882d0176 0x1cec00b892f0eae)) (q (w 0x115c39d846108b6 0x13da006c43d001a 0x34056401784d2 0x8e12785a2801b) (w 0xac2006c43d0019 0xb5400640298976 0xebc37389108073 0x125411e810b0756)))))) (q (q (q (q (q (w 0x3400f84cb0916 0x13e2ca87ed105a 0xd344888b670d11 0x8f41fe805194ae) (w 0x13c3ab8b47025e 0x3422b88270072 0x14201cc73b081a 0x132c11e80e10166)) (q (w 0xe40068457003e 0x7c05d8c9a803f 0x12f414e400d801a 0x3621e800c803f) (w 0x31e40ba89bb0059 0x139428a8bf50026 0x204201cc19f04d2 0x10f4006804f8876))) (q (q (w 0x14624b8c90801b 0x3da02cc2451785 0x2e2c2ed40bf8ab2 0x33e06c80128187) (w 0x34e00682d30fa9 0xd7c00d40d9887a 0x188435686770d0a 0x3b43ab8485153a)) (q (w 0x18c1fe80511922 0x10343f6882d09d2 0x2ec031865480a3 0x14440e816101df) (w 0xdba028c73b0176 0x19ec0c5868506a6 0x57c13c86210cee 0x3b43308493153a)))) (q (q (q (w 0xff46698c9101de 0x1fb441684e900c6 0x1443e08cb30176 0x109406c873b08c2) (w 0x229a028c43d1022 0x9da01cc039033e 0x33142498ae10b86 0x334c33086dd07fa)) (q (w 0x13a405d85b10fda 0x65c4da40d99022 0x9c418480db051a 0x3b406c87c081db) (w 0x34c39d845b08c2 0x36600687d51022 0x9c401c84c1104d 0x3643ab82ff0f82))) (q (q (w 0x170400687d507fa 0x34c39d80bb1022 0xe621e80511966 0x20ec445812d1965) (w 0x10f400687d50072 0xe621e80ad0b62 0x343ea83330159 0x1a140d3400d8072)) (q (w 0x32028c6210c82 0xe04006c039087e 0x204439d80398176 0x36605682d301a7) (w 0x70c076cb4d0e35 0xf2077c91d0d7a 0x9cc07784130102 0x1bdc3ab8a971076))))) (q (q (q (q (w 0x1f5448e86bd0cc6 0x1cec056800d1022 0xe640880d90072 0x240a01ec0bb0cad) (w 0x4ac2fc4081848a 0x4f40bb81c90242 0x2042077c31d097a 0x3b207bc00d0702)) (q (w 0x36e3e080db01de 0x36c3ab8b311135 0x17f443883291076 0x2f405b8acf0c06) (w 0x70c01e873b01ee 0xff448e86bd0ce2 0x20b43f688110faa 0xe606c8039001a))) (q (q (w 0x18c0dc8a6311e5 0x2044006847f07fa 0x10ec06980ad0072 0xe612581d0801b) (w 0xf613785e70045 0xaa006c43d0019 0x204205bc1d30402 0xc419988270662)) (q (w 0x20e43ea800d1006 0x20c36240bd9076 0x34401882d143e 0xe6c24e868b017a) (w 0x200c41c8031104e 0x1fb4416883b001a 0x1b541d68bde8107 0xfe436186bf0d0e)))) (q (q (q (w 0xd942ac80830a06 0x20ec41c8031104e 0xe6a041c00d1006 0xc441380830932) (w 0x34401883b1072 0xbf40c4827a8107 0x165404140bd8466 0x1cec50188028107)) (q (w 0xc4413800d05a6 0x343ea88031072 0x3403540d38b2a 0x34089406b904e) (w 0x5e272801681b3 0x240c111875d1825 0x200c50183450e76 0x221c5da8b37001a))) (q (q (w 0x22843ab85e108ea 0x34c3e0806b015a 0x1ae06c88110106 0x1214006888d1005) (w 0x221c41b86af0aae 0xc42f08475104e 0x364408800d1006 0xc6056808300d6)) (q (w 0x1f02035c3330885 0x90c4ce4083868a 0xd5c20440ad856a 0x1bc0b686150066) (w 0x1f52019c2490536 0x20a2037c8390666 0x34e000880509e2 0xac27b82170aa9)))))))) (q (q (q (q (q (q (w 0x342ca80d28057 0x123c03a40d98062 0x1d4501882a80eb 0xc400680250002) (w 0xcc439f407587fa 0x9403a80db8e6a 0x1d60188001001a 0x1c5c38f83310e25)) (q (w 0x280c3dd40ed8e22 0x3de1d287b681df 0x202a085c86f157d 0x94087c0011406) (w 0x1d43988031001a 0x1d40d280d900eb 0x18e43ec40758062 0x1af45968b1481b3))) (q (q (w 0x2ec43081c305ca 0x4561fe85a5164a 0x4543dd830b10b1 0x4561fe85a50002) (w 0x205c17282370ea1 0x2ec2cb88611142 0x280c08a80010f9e 0xc4012800101de)) (q (w 0x12439140ef801a 0x16942ef895b0412 0x1d4418e83468093 0x9400080bb1906) (w 0x2ee01885df001a 0x12142488a3d1265 0x4562ef885904e6 0x904029809b0e0d)))) (q (q (q (w 0xf7457985c9045e 0x155c1f5845702a6 0x29841918a3d03ca 0x16942ef84850922) (w 0xd9408a885907fa 0x941fe80490176 0x1d4077800d0062 0x1ac421383228093)) (q (w 0xd9455f833d090a 0x9400087350137 0x1d40248031001a 0x12408787308093) (w 0x126018800d004a 0xd2a03ac00d07a1 0x1d401880011406 0x110402481370092))) (q (q (w 0x9440240498062 0x20a416987ce80eb 0xb4c4bc40bb8002 0x42a077c0750662) (w 0x3bc40a8881015a 0x3be05d807504de 0x407780d90f95 0x1f43ac40ef80ea)) (q (w 0xb4c13780ad12f2 0x26c3eb40ad90fe 0x2ec07780ad0f96 0x3401880750092) (w 0x41698828815b 0x25e205dc0310092 0x1d402482d301ca 0x2ec01880ad001a))))) (q (q (q (q (w 0xd945158a588177 0xff423f8323090a 0x1f2c3e787d701b2 0x1d402480010176) (w 0x2b6056800d0062 0xca417280ab123d 0x14f426986bd0ce2 0x177c1918877090a)) (q (w 0x41fe84db1056 0x4405882908fe 0xcc404480f68157 0x168401640bb8156) (w 0x17c076808103a2 0x248c0c3802700a6 0x2ec000860d0136 0x1d405680ab06ca))) (q (q (w 0xff40188049001a 0x1b045a0891e805b 0x10b43a6869d176a 0x221c3db84851142) (w 0x2241b285df0646 0x11fc05d802d102a 0x1d402480ad0156 0x108a016c00d0062)) (q (w 0x2bc008812f0762 0x1cc04e82490c2a 0xa142c085ad03c6 0x8b2039c13d0eba) (w 0x91402c804103f6 0x4f45da80f303e2 0x10609e810500fe 0x58c0f1809101e5)))) (q (q (q (w 0xb940b481d90406 0x4bc59f859d0b3e 0x1c7409e80730082 0x1214029805f0eba) (w 0x2afc4918759030e 0x43e1818d0c1a 0x20f41fe8365064a 0x1d405680ab0662)) (q (w 0xb44bc8049001a 0x312409040598062 0x1b4019816280e7 0x1c7409e80730192) (w 0x1d64242805300be 0xc9403e8abf1246 0x1d405680ab06ca 0x25e41fe8049001a))) (q (q (w 0xce02c8031005a 0x25e40198457183d 0x1d402480ab005a 0x3ec056800d0062) (w 0x16540188441015a 0xb65e4882a801b 0x1f2a018c4411015 0x401840338882)) (q (w 0xdbc01d867e8093 0x16612388288077 0x4a02fc197050d 0x643e2406d968e) (w 0x6440240738f6a 0x643e4407d907a 0x6440a40818fb2 0x6441a40898ff2)))))) (q (q (q (q (w 0x77440940918ffe 0x2ae0de87c2813b 0x281454d82c70d15 0x97c41740ad972e) (w 0x643fd40af81aa 0x24c45740bb9042 0x1a9401480ce8127 0x2622064c40d12fa)) (q (w 0x6439740cf848a 0x164400640e58e7e 0x1f0a076c08b001b 0x16c11e89010096) (w 0x1f42cd83fd0eea 0x12e0068325100a 0x6ec44882991891 0x13245f840ef801a))) (q (q (w 0xb24314804a81e7 0x5c10782888097 0x16407bc4e504d2 0x12c21280a91672) (w 0x262025ca0f001a 0x16605581af18e2 0x28145cb80350295 0x1b6437586b907fa)) (q (w 0x2c4c25a85590dd2 0x1f43f884e90ab2 0x166c37188750e7a 0x12c3eb88050346) (w 0x2a407b407d801a 0x2943e140ab801a 0x1f5c055882900fa 0x12d203ec00d0096)))) (w 0x1f603e88051462 0x1f5c03e84250435 0x25c00d0096 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2040039),(1,21104030004188964360348868416266231852),(2,19949194611137382822494212),(3,125909182554232),(4,127008962437172),(5,53330676408359),(6,53),(7,136901613223976),(8,14631420108),(9,9798992004),(10,77077544414117041674444852),(11,1062976521021718568),(12,17114521721),(13,12102523333613684621382),(14,436875554885640197),(15,77077544405119190617677983),(17,1153058409173942312),(18,139104932773974),(19,17047003262),(20,1031446924644360351),(21,41875387953297747012661548580955291688),(22,9371981886633818906665),(23,123709756571796),(24,136904633532512),(25,136902083346496),(26,207266465316911),(27,53332421566493),(28,58337459945912690623447080),(29,6652882915760619068715257387196434),(30,1148554809546645544),(31,572010484359159839),(32,347125237146473934421170951861652834803752),(34,574460400068223070638363279400),(36,16710942816),(37,138553834045561),(39,136353871233120),(40,695794241688064404482488082440),(42,262473514794756239832709087236),(44,69218898937913945811746856),(45,13909417040961849532464),(46,188025011920983),(47,7010591510958326538280),(48,111233277801860082050605073),(50,79723788034088),(51,80274080735272),(52,1873555723464925213),(53,139104865665217),(54,69823657405502941157277828),(55,1117016410968490048),(56,7010591510958326210600),(57,819724409534857270),(58,136903559970902),(59,127008962027560),(60,1116971880478720065),(61,515044717463179285298995593348),(64,864760405808562240),(65,76473708702630279699153016),(68,1008875593884500054),(69,16979828788),(70,218271849136146),(71,70124486763724216733040680),(72,69277353599062),(73,8322490475),(74,572010484359356478),(76,8449437548705657290792),(77,9408979025193706725463),(78,1008874494372872279),(80,9445881510652964077758),(81,5192928284428645756642414622941264),(83,7084378487251285475380),(84,125905154768936),(86,122416726315824528765763613),(87,7932969247590541787283),(88,8412377381734373883920),(91,574473698252265859756737200168),(93,1026889992394014806),(94,69822679736361),(95,572016533216821310),(96,968361341596360756),(97,9445881510103006822543),(98,10000425012),(99,81922609938484),(100,567043036956531768878223753362),(101,95118829191208),(102,10000310324),(103,62870599701049876713373736),(105,9372081033454109556833),(107,869295344940400692),(108,9371981922918373974080),(109,9371981903127164674076),(111,6789194543930003488777),(112,463924092295520276),(114,702630819223224348),(116,8486502191234995634310),(118,2072733),(119,77078319190871241521356924),(120,631416521322206814367086944308),(121,14362288225),(122,9408825853331977150516),(124,1564849),(125,532521),(126,106115154231348),(127,9445872500154771431545),(128,13023878733887690956829),(129,1139547607204544564),(134,12013690932),(136,75263528333258758328188980),(137,16644751457),(140,563006584780415005),(141,77078282130749906077515828),(146,1153061707776221399),(147,139654620758141),(148,136904499503200),(153,828760198978109492),(154,106115288719412),(157,9298194941127789568041),(159,208915598639149),(163,8449599697538193670292),(164,980554901272097694701622673437),(166,136901614297140),(171,8120967260),(172,1148554809747972148),(174,55617340003327623834951720),(179,10773348927599102173188),(180,8560118003803140194344),(181,12953542708),(183,968374534258720808),(184,90718635196456),(188,855785096552194183),(189,10537312308),(190,9445881522744772165672),(191,551315923019910383822771350907974771392556),(192,1657393387718156329),(193,6510272591),(194,11678228532),(198,436896996973273119),(201,12953428020),(202,12416360500),(203,100617059360808),(204,96218475716648),(206,100616522227752),(207,127005875298344),(209,12953296948),(212,262470492037476332793661702193),(213,106115287646248),(215,101717106917416),(217,1148536115768320150),(218,1585335794821365789),(221,12282388532),(223,12550823988),(225,3547417),(229,128104178720808),(231,57732997112666570104045608),(232,6789194543930004275240),(233,8560118009300832780328),(234,9408884439714182324359),(235,1157562001888428096),(237,9445746396615620681873),(238,16979533911),(239,4362559543),(240,463924093771915295),(243,11074183220),(244,16979959860),(247,4362240017),(248,12483674284),(249,1121496923536261172),(252,15385070972624821321740),(255,16979968052),(259,563003284097843229),(262,1121500773101920308),(263,16913375429),(266,1022418281489924148),(270,990910128676118580),(273,9408979014206778736845),(274,7674764375100700631092),(275,106111194005532),(276,139104261300276),(280,9445602261633114185780),(289,106114751782952),(290,97318524297256),(293,106114751537192),(294,1148522919011524660),(295,136904835899432),(296,1139532216121892960),(299,1121496923536334900),(302,1139536064412590180),(305,9371774752391269875764),(306,77078356174452272812998708),(308,128108608659496),(309,1044961019980455988),(314,8449315930624192716840),(318,68725986533384),(319,90712930852872),(320,136352327729193),(321,128108541542441),(324,8560320698773867495464),(328,136903559741526),(329,106115691372596),(330,8560320698770512724020),(331,58488182004999253497139698105057427460),(332,1031425481684066356),(336,1130504672546816052),(340,1148542163887808564),(343,70126147029240944149037108),(345,32040113302505426747056157),(350,51682885214227),(351,103372566488501108851007558),(352,1477317026884026438),(358,16980123700),(364,136354744418390),(366,9298167940976811319452),(380,144295676237479092629783422816950273032236),(393,105015642783903),(394,140200551833772),(403,138551351435420),(405,1148557009911996468),(408,69825901371479),(411,69822679605256),(414,27716673606),(416,136353803968598),(418,1139536065151549495),(423,193522435891277),(438,56630687752199),(449,125356540403766),(460,136901412257846),(461,69825901346903),(462,1026874047126208553),(464,572013783363887121),(466,572013783363887159),(477,108313439338637),(490,53332622835753),(504,12953436212),(523,572013781887467568),(594,105785658223679725256687646),(598,9408956494009484279928),(619,69825498636329),(621,8523620439),(623,15301812311),(627,15436906723),(645,4612122911576070422557),(663,69823350890537),(686,69824827482120),(730,436896997979791391),(734,23689936951),(772,6912663559),(773,5369282577),(774,56630687875110),(780,2891817),(783,3449113),(785,3514649),(787,9150310206077084893214),(800,3481897),(804,1059708713483270558811305812023),(806,1819512527466643500),(811,53332488618004),(817,3547447),(824,3547457),(828,3318085),(834,3481929),(835,3514697),(841,3318111),(850,1031445275376517253),(860,3514721),(863,3383655),(867,792313664997628419433094979639),(876,3481969),(880,8264965591174996852832),(890,3416445),(891,170428664832031),(893,56630687809591),(896,20805312567),(938,193528878342224),(942,140202430685341),(943,1823994134915096582),(944,9408979015306290380975),(949,136902083264576),(953,196819964190807),(954,8120967262),(961,139654620758117),(967,202317522141229),(1010,124523270427323744645259270),(1015,1116972980930379896),(1017,2293765),(1041,24696938593),(1047,7121271975400583823510),(1055,175926222970911),(1058,8523358263),(1063,51682885550088),(1066,3383639),(1069,3383607),(1075,210015244574782),(1080,1819630179841818689),(1082,3383679),(1089,2555846082063747991168796903096350),(1092,572013784035213392),(1096,9408668240540568117398),(1100,3691298836),(1104,4362526751),(1111,876630),(1117,1148557009912398008),(1125,27716411430),(1126,21476286529),(1132,69824827367455),(1134,3449161),(1137,6510133289),(1152,69827109068855),(1159,463918595073040425),(1166,23623114844),(1169,5369282568),(1178,27717525559),(1183,180326417088553),(1184,77078356174452266839236649),(1186,180326417088580),(1187,162730942472230),(1191,6912925704),(1194,137454121574547),(1196,43985162895368),(1201,9335097462319832473764),(1205,35738288816136),(1208,1396151622304055327),(1212,138555176222816),(1218,4362469396),(1221,292764215570325512),(1225,117658348609669),(1228,9150553435095270719608),(1231,16644833367),(1244,1044962122310688903),(1261,828762948696850495),(1262,67102172214685994126139542),(1265,125359358943328),(1273,77380661294714143680905388),(1278,6912925716),(1280,1139528366354800704),(1282,1585336894333083677),(1287,991273),(1288,139653278580857),(1294,136354744500320),(1295,196821105041495),(1298,21475368977),(1306,9150553421901131186296),(1307,136354743689336),(1308,138555109965944),(1314,18790817812),(1323,120960709066900),(1325,175930383802427),(1332,216195324518236168),(1337,6510313513),(1338,238052790771771),(1345,5369266184),(1346,1139547059999326328),(1347,138555109081189),(1359,26391030841352),(1368,21542453303),(1369,138551350829120),(1375,56631359160407),(1382,125358687887446),(1383,2293767),(1389,193522435891229),(1400,24025817167),(1404,1008928926440464542),(1417,1720444884026351671),(1418,9408965514402811355326),(1424,1126026915805282482),(1429,67),(1438,1148557009912316094),(1439,4362584119),(1446,2293777),(1450,136349106503689),(1455,16913375436),(1461,1076482913400971334),(1477,16040902799),(1483,193520556679197),(1487,252559716987521837668862312452),(1498,140200551743647),(1502,27716804695),(1508,56630687752233),(1513,37782953658532082238308398),(1515,20605184100368234123130393486849908742),(1517,9408965514403885097150),(1519,1477237308465479748),(1529,9150409306713055330424),(1531,24092926039),(1535,1819630178432196663),(1542,9150598490336890331256),(1543,9150598493085333971064),(1557,9408965514402811355295),(1559,1148555357825917087),(1563,18790645767),(1564,631424986385772032009985843350),(1571,20805115959),(1605,792366253861023416917319458822),(1606,16643792983),(1618,21542395911),(1641,3514388)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2743080 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x2c4c3c780ad0c99 0x1b8c43a8559006a 0x1ba436c86eb0d72 0x16dc590403587fa) (w 0x66406f407d821a 0x1f6006807c814b 0xf3c00d867917fd 0x22c0728b970d8e)) (q (w 0x55c1fe8775088e 0x1a1c37686711656 0x2442cd86eb0d72 0x205200dc00d03ba) (w 0x13a4480801b0876 0xea00cc04b0032 0x2e405a849300aa 0x334c01a8a050eea))) (q (q (w 0xff4045872b172e 0x1ae43438b2b03ba 0xb34006859b0dd6 0x1ba436c84e91046) (w 0x1f2a00dc00d0b36 0x10ec0068035859a 0x6e00c804b0036 0x6400d82cd0101)) (q (w 0x66006804b03ba 0x5bc04c8299018d 0x6e00681bb035e 0x22c39480ad10e1) (w 0x1ae437686711656 0x1eda01dc00d0dd6 0x774039803b0876 0xb343d840738b36)))) (q (q (q (w 0x64049801b00e6 0x1c4200cc00d0096 0x3fc512801103b6 0x240440385e10446) (w 0x1d2c07987f904a2 0x1bb433186710dee 0x2802039c1dd0b36 0x640258073059a)) (q (w 0x3400c8059001a 0xd6c014806c8033 0x25c0aa4029881a 0x6650780188097) (w 0x16600c843d1071 0x10f43e088450fa9 0x12a036c0190036 0x6cc61c80e9008e))) (q (q (w 0xe4c1dd8a350812 0x640a38a570d4a 0x2ed42ee8b8b087a 0x19438d4047897a) (w 0x6540f787ef03a2 0x11c05980c5019a 0x17745428229043e 0x1d5c25e8bb5185e)) (q (w 0x22c0f481ff1142 0x132400d87c10152 0x1b441d85a50faa 0x3402c843d0032) (w 0x7c40ea87ee808f 0x1dc154896300fa 0x11c2728269002e 0x103400c806d1076))))) (q (q (q (q (w 0x3421e80a900b2 0x13c0068059059a 0x2a7a023c019087a 0x12e11e80630316) (w 0x10f402380190501 0x11e0068059059a 0x277202cc00d0599 0x51414c81ff17e6)) (q (w 0x1f043ab81bb035e 0xe9438d84850942 0x3441383a10736 0x2442287c080cb) (w 0x136c4088065001a 0x6441c80471006 0x188c230864880cb 0x44a036c0e70cae))) (q (q (w 0xcf43f24073808e 0x209c03bc36506da 0x1cec25687c10ec2 0x22c11181ff02fa) (w 0x1cc40884750bc2 0x1fb441680651076 0x1f5441c80471006 0x1f5407d800d0032)) (q (w 0x6441c806b0032 0x14c0b44019808e 0x18344918065830e 0x20a41fe836500d7) (w 0x3c05489790002 0x11c03a800d049e 0x170406940738032 0x1f600c8979008e)))) (q (q (q (w 0x7840a680ef0eb1 0x25e402380750276 0x1cc00c80011052 0x1f441e4073801a) (w 0x884047407380e6 0x6ec04c811103fe 0x34127800f0152 0x1edc1d2803480fb)) (q (w 0x9ac03e84db1016 0x1d4000800f049e 0x1cc00c8441008e 0x1b840814035801a) (w 0x1d340dd814d0532 0xe6c5e484a10f6e 0x401a84d71016 0x64220804700ea))) (q (q (w 0x1aa01ac00d00e6 0x2a4007824f07fa 0x1ae00683651792 0x9ac45d807d0f89) (w 0x238c006800f049e 0x1cc01a836500d6 0x1ae00c804700ea 0x2f24011c00f0045)) (q (w 0x20542ef832b0f6e 0x1cc01a844100d6 0x3400c804700ea 0x8e006802280d7) (w 0x2cf4615831704c9 0x16d41ea8751090a 0x177c2d283fd0046 0xd4035882b1016)))))) (q (q (q (q (q (w 0x403a80730882 0x6600680470032 0x83c27c40358b1a 0x642d88269002e) (w 0x33a023c00d0152 0x12c4078818500ce 0x52033c00d028a 0x21409c80e3009a)) (q (w 0x12c40788185063e 0x68a00ac00d028a 0x314099404d801a 0x29d40d4406b821a) (w 0x219c2a284890e06 0x209c05f84171112 0x1ce1fe8095105a 0x139413480290511))) (q (q (w 0x81c39d80c100e6 0x2cac01f82f10eae 0xd440883fd0032 0x93409c4029801a) (w 0x12f409e8a3500fe 0x27c3f788a10eae 0x15c5aa800504ea 0x3ac07387f300a6)) (q (w 0x1cec014883b1656 0x322002c00d006a 0x115c3ab821d0182 0x19bc35e891d107e) (w 0x49400286230386 0x16c419285f91022 0x5ec014883b0032 0x1600680350e76)))) (q (q (q (w 0x322a014c4e5008d 0x1af433881c30c12 0xa44138005036a 0xff400c882d1656) (w 0x742002c0351022 0x14c5aa824b188e 0x1af433181c301d6 0x6ac026873b036a)) (q (w 0x20441fe80050faa 0x3401a80a90032 0x1601a88030876 0x34035403f933e) (w 0x1e46068066808f 0x1bec17787570eba 0xe9441d803f0e76 0xd4413800506ca))) (q (q (w 0x151c08481f8807f 0x19340b3823b027e 0x27f405c875f0c66 0x63c01f80690dea) (w 0x209c1b683650c1a 0x77c4168b2b09d2 0x340028019006a 0x14c01c40298052)) (q (w 0x186c34080eb0582 0x61c19e800d0356 0xe641383650c1a 0xa541dc89b90055) (w 0x139413480170512 0x6ac02380190b62 0x1f5401c800d0152 0x2a401a80050052))))) (q (q (q (q (w 0x1d5410e4005801a 0x2a0c0e1834d0d7a 0x20441fe800d01d6 0xd4031873b0876) (w 0x9f400c4017800a 0x200c00b800500c6 0xd4401804f006a 0x142014cc8d002f)) (q (w 0x442008b4d0aca 0x20ec00a875d0e36 0x8f44c587570a5e 0x209c212806304e6) (w 0x68c3ea40159792 0xa44088007002a 0x5c5e4882709ca 0x560068035000a))) (q (q (w 0xa659582f904ed 0x1f5454183ef0449 0x1c07d83370eae 0x18438d84d71022) (w 0x188432086850db2 0x5c002806301d6 0x15ca015c00d006a 0xfb42ab85c70006)) (q (w 0x2cac491818106be 0x188436c861b10ea 0x29a2001c06301d6 0x2e401080290472) (w 0xfe41be8055085a 0x303400880870006 0x1c6c015834d005e 0x1a1436c805d00c2)))) (q (q (q (w 0x188442d88550c82 0x2cac27480eb0c36 0x303c2ae80bd105a 0x18c19b8757000e) (w 0x1cec00c84d71022 0xd40028017002a 0x15cc2e184288007 0x2cac13b82fb17a6)) (q (w 0x174031855d017a 0x10c38081388023 0x303c00883ef00f6 0x18438d807f000e) (w 0x215432086850db2 0x1fbc30d862110b6 0x2cc06280cd148a 0x135c40886270006))) (q (q (w 0x3ec03183370eae 0x5c00a80050032 0x282001c00d006a 0x20442f48935000e) (w 0x186c0e186bd15b6 0x2f24413806301d6 0x1400c80fb0faa 0x20ec00b80150e76)) (q (w 0x5e2001c0350006 0x6bc0e9816901f2 0x4a002c00d033a 0x35c057829901ba) (w 0x1cbc39581350326 0x742003c00d0376 0xa4c1f881790486 0x46006819d0152))))))) (q (q (q (q (q (q (w 0x1e403880f902b9 0x1fbc1b280110faa 0x6c02382991006 0x209c0dd80a9035e) (w 0xd400187c10012 0xd8c02a4011801a 0x248c541845f08b2 0x3841fe801d14e6)) (q (w 0x20b400c84e9047a 0x209c00880630fda 0x200c21d88110012 0x3401a80030f82) (w 0x20bc14c8998802b 0x543ea81350326 0xd43e081bb1006 0x209a00ac00d0006))) (q (q (w 0x440318009129e 0xd400187c1002a 0x2621e8003801a 0x8541aa8b5f09ed) (w 0x3400c85b1055e 0x142c11780b68023 0x440bd872f064e 0x2a4007824f07fa)) (q (w 0xc9400080190b62 0x2400184410ff2 0x1ed43fe804b001a 0x5600180010012) (w 0x5ac1f882430089 0x1f241358013002f 0x10f4007824f008e 0x6e00680030152)))) (q (q (q (w 0x1cbc00ec61915b5 0x1f2422087f9009a 0x6400a801b0012 0x19bc46640098006) (w 0x39c1938623016e 0x16c400880b302f6 0xc9405480010032 0x34001800f049e)) (q (w 0x1944ac401581f6 0x241b283fd0c1a 0x93c00780110166 0x4600680030152) (w 0x8c00884db03ad 0x4600480150006 0x4400dcbc90011 0x13400e87348043))) (q (q (w 0x6400880210f9e 0x4600a80030002 0x110400980170f95 0x3c127804704d6) (w 0x6c00680030152 0x4401880150022 0x2b6a008c0030002 0x24fc39486850d6e)) (q (w 0xcc43e2803d009a 0x1eec004801906ca 0x5400887b10002 0xc00883990006) (w 0x11c00280128013 0x5340dd82990152 0xc127800d0006 0x461068012800b))))) (q (q (q (q (w 0x384059827f03e5 0x421e87fd047a 0x24002800300c6 0x740034015801a) (w 0x5421e87c90346 0xc00480050032 0x3440084007801a 0x5340dd831d1122)) (q (w 0x9fc12b4011801a 0x443904015801a 0x16d4285801501b6 0x64031823d07fa) (w 0x400281bb0532 0xc004814d000e 0x443a44015801a 0x43e780d903c2))) (q (q (w 0x16d456d87208023 0x6dc32183fd0d72 0x7cc0c380d102b6 0x83408882870026) (w 0x440d1829301fa 0x1c212801500c6 0x5340dd82990032 0x3400480050006)) (q (w 0xc21e8291000f 0xcb40c389da8023 0x188c320866f128e 0x8f403180eb0c42) (w 0x14001814d0376 0xcc00ac00d0012 0x1d3200bc003000e 0x2054370839b0942)))) (q (q (q (w 0x4400b844101fa 0x5340dd82990092 0x340018009000e 0x27cc242884e802f) (w 0x64c2f3836500c6 0x12400b84410f96 0x140038011002a 0xc00481bb029a)) (q (w 0x340994003801a 0x1e0068134800b 0x312004c00d02f5 0x340664011801a) (w 0x5e00681ba802b 0x79a00cc00d037d 0x340c2401b801a 0x8600681f2803b))) (q (q (w 0x7fa011c00d07e1 0x3408d4029801a 0xbe00682268057 0x832018c00d0739) (w 0x340ac4033801a 0xe60068262806b 0x29a01ec00d0655 0x34150403f801a)) (q (w 0x1260068230808b 0x3a025c00d01e1 0x340b8400f801a 0x14600681ae809f) (w 0x7a202ac00d0195 0x340b74057801a 0x3600680f480bb 0x2042030c9791071)))))) (q (q (q (q (q (w 0xb9401940658112 0x1f342c787d480cf 0x5fc32640698006 0xc51b406b869e) (w 0x2e5c046814880e3 0x1ce66980b50d72 0x1e600880150025 0x5600a804f0009)) (q (w 0xc4c14681970051 0xfa02bc05100ae 0x54009801101aa 0x4600b805100ba) (w 0xec3e18a5b00d5 0x8ec11a88af1202 0x1bac02d86710d72 0x166c1fe87750dda))) (q (q (w 0x16f4056403b9656 0xfe1788ab117fe 0x1cec02dc0ed150d 0x1f04416881d007e) (w 0x28740018b2b0076 0x4201dc0690006 0xc4f180030062 0xfc0188810807f)) (q (w 0xb64001803b0022 0x208c039403b8006 0x1bac37481c30db2 0x2cac017859b0dda) (w 0x13c009402f8076 0x278c2c6802e807f 0xc51c402f8006 0xbe01d8059005e)))) (q (q (q (w 0x164c03a403b887a 0xbc01d80030ff6 0xa2c0ce8078805f 0x226405c82968077) (w 0x17635882bd006e 0xc40e825d103d 0x1ae26d802e80d3 0x287a039c03300f1)) (q (w 0x2044000880b17ee 0xbe035802f013a 0xe600b803b0071 0x1ac4048593005d) (w 0xee21d802f8006 0x1a2035c0030ff6 0xbc03584250882 0x1104017406b8b1a))) (q (q (w 0xc035881d00f7 0x1aa03ec58f00d7 0x94401406b8b26 0x15e5f9805680ff) (w 0xd02040cc371915 0xc01d87fb00ea 0xc01d87fb0b26 0x1a62c780688077)) (q (w 0x109401784410105 0x20e001807d0076 0x1324041806b00c1 0x182035c07d005e) (w 0x1f451b40838b26 0x1d5c46c803a810b 0x5c028801500ae 0x1324030806f00d6))))) (q (q (q (q (w 0x1bc07d807d005e 0xc042807d005e 0x137c05d402f80f6 0xee0178003103a) (w 0xafc21140578b1e 0x13542ab834d08ae 0x237435c877317be 0x19ac33788550d7e)) (q (w 0x1861b283fd0cce 0x1ae3e088a10ead 0x1af448e84a509a5 0xff45788c8b0386) (w 0x1ee0178bff0d26 0x1ec36281c30101 0x1ee3048bff0ebe 0x134c5cb845b1105))) (q (q (w 0x1afc35c8af1123a 0x1cec03d86670cde 0xff4035811d01da 0x20b4595843b00ca) (w 0x15c40187c11072 0xfec036406b805e 0x1ee5ff86c70ebe 0x1b417280b300c1)) (q (w 0x3b439d8b3f00f6 0x60c55f83fd090e 0x10941a2836d1022 0x20ec3e0883900d6) (w 0xc5958057105a 0xee01d8593005e 0xae009802b12a9 0xec192801100d1)))) (q (q (q (w 0x5c18d805e80d3 0x1e4015405f80a2 0x1a62c680688057 0x10c18a8055039d) (w 0xac0ce828b050e 0x14400b8015003a 0x1a441d801d80be 0xc9427f84e70076)) (q (w 0x2842015c003005e 0x2ea01dc003005e 0x137c001802f0b1e 0x16c40e405f8006) (w 0x2e7a02dc00300be 0x1fcc567800b016a 0x216c30f897101ce 0x2e41f86670cd6))) (q (q (w 0x1d5c192801f0051 0x20e421d80650016 0x2cac3e0805b0e76 0x200c01588271076) (w 0x17c038802f00be 0x7e6528bd68017 0xfd40d486c7130a 0x2cfc173810109a6)) (q (w 0x1b202dc461006e 0x132c24686c7003e 0x7e01b846100b6 0xde264899f0015) (w 0x2c2128345150d 0x20743e080371022 0x20aa005c00300be 0xc01784e7003a)))))))) (q (q (q (q (q (w 0x73c0218078806f 0xec18a8055000a 0xdc0cf828b050e 0x14400b802b064a) (w 0x10c0e740378016 0x10e02880470026 0xc7402a80111326 0x67c1458287062a)) (q (w 0x14401b883b104e 0xc94015800b002e 0x30bc051400b805e 0xa42ef85a5063e) (w 0x201c00f82b28023 0x3b439f8835087a 0xbc41e8441102a 0x7e00f86568053))) (q (q (w 0x1f1459580290015 0xbc4108593005e 0x9140f840298006 0x140e8801903fa) (w 0x12c0094019801e 0x1cf4006813d0082 0x13c5da806100f6 0x20c4264801900aa)) (q (w 0x6343ac818306da 0x2cac55f8487090a 0x18340c3892300a6 0x20a41b2860b0e3a) (w 0x1f0c21e80750002 0x1cf2006c00b07fa 0x340598009003e 0x1f0c418843d00ea)))) (q (q (q (w 0x3600583fd1656 0x26c3dd88a10ea1 0x10f401280110002 0x2c01483fd001a) (w 0x203403b8730801b 0x3b43fc87b71016 0x344bc843d0882 0x360058b2b0002)) (q (w 0x32008c43d0015 0x460018011159a 0x14c00c8041007d 0x12140c380b10e2a) (w 0x1d74306860b1246 0x205c3a78365157e 0x41c1fe80010992 0x164c00640138006))) (q (q (w 0xa42c980128033 0x3400888a10016 0x205c08c87328027 0x400c8003003f) (w 0x4a00cc00d0016 0xe0c00880190012 0x2c0948003001a 0x1ca004c003001a)) (q (w 0xe400a80210086 0x2400b800f004e 0xc9400e802f0016 0x24005800109ce) (w 0x16441c40098006 0x2e40e85930faa 0x3602f80030012 0x1f5c21e809b00fd))))) (q (q (q (q (w 0x1f6400087cf0b32 0x164c0178009001a 0xc00487cb0f9a 0x20f2004c00d0882) (w 0x164c017800900b2 0x46001802f1042 0x22009c0590011 0x2dac5ed4015809a)) (q (w 0x66004800d162a 0x207c404801f0ff5 0x4c006843d0002 0x1a0200ec003002a) (w 0x108c1a68945177a 0x256200fc58106ca 0x2cc03c801b014a 0x8c121800d001e))) (q (q (w 0xff4305401b8012 0x2be4061402586ca 0x9438e8049012e 0x72c24182dd077e) (w 0x16ac00d8045003e 0x8c18782430032 0x4402882906ca 0x2421e80350bce)) (q (w 0x54009800d001e 0x742c9801107fa 0x1664009801d0106 0x260068441001a) (w 0xc401680010f05 0xbc3e288151042 0x25aa006c0030012 0x84059807900ce)))) (q (q (q (w 0xbc031803b1076 0xcc093400f8012 0x20f40118079060e 0x1f640038059000a) (w 0x9c0068017001e 0x3ec0044005805e 0xbc0188064800f 0xc26f80090006)) (q (w 0x2e00180070016 0x2c0038a3700dd 0x1daa005c00300ae 0xd2006c00b000e) (w 0x10f4403800f8506 0xc006800b0002 0x2aca006c02f0012 0x1c3e6872b01da))) (q (q (w 0x232c02e40118006 0x2aca009c0090316 0x4400984851282 0x1f343ec87b1121e) (w 0x1f2c00087cf0fa2 0x24006800b000e 0x2aca006c02f0006 0x1f343ec800d007a)) (q (w 0xbc00180070016 0x1c220800a800f 0x1c000800e800f 0x600480030016) (w 0x2c00084410009 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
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
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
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
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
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
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u30 := (R u94 Z1500 94)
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
  have good : Claims4 f s2743080 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4128,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1106 85),(R u56 (R u36 Z2030 36) 56),Z3323⟩,⟨Z332,Z1373,Z2375,Z3652⟩,⟨(R Z668 u69 69),Z1580,Z2613,Z3885⟩,⟨(R Z932 u81 81),(R (R u36 Z1840 36) u44 44),(R u121 Z2940 121),Z4020⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4147,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1166 85),(R u108 (R u106 Z2158 106) 108),Z3436⟩,⟨(R u1 Z411 1),Z1435,Z2401,Z3724⟩,⟨(R (R Z749 u11 11) u16 16),Z1600,Z2677,Z3940⟩,⟨Z972,(R u101 (R Z1904 u69 69) 101),(R u108 Z3098 108),Z4041⟩⟩,⟨⟨(R u65 Z115 65),(R u56 Z1202 56),(R u108 (R u106 Z2261 106) 108),Z3512⟩,⟨Z491,(R u94 Z1530 94),Z2429,Z3789⟩,⟨Z807,(R u37 (R u1 Z1666 1) 37),(R u56 Z2765 56),Z3961⟩,⟨Z1020,(R u101 Z1941 101),Z3211,Z4062⟩⟩,⟨⟨(R u36 Z160 36),(R u121 Z1280 121),Z2344,Z3578⟩,⟨(R Z560 u76 76),(R u94 Z1550 94),(R u108 Z2480 108),Z3854⟩,⟨Z898,(R u36 Z1770 36),(R u56 Z2815 56),Z3985⟩,⟨(R u21 Z1049 21),(R u101 Z1995 101),Z3293,Z4086⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4133,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u94 (R u85 Z1110 85) 94),(R (R Z2058 u100 100) u120 120),Z3331⟩,⟨Z343,(R Z1390 u123 123),Z2385,Z3660⟩,⟨Z689,Z1585,(R (R Z2619 u52 52) u59 59),Z3898⟩,⟨Z941,(R u37 Z1873 37),(R u121 Z2944 121),Z4026⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4152,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1170 85),(R (R (R (R Z2193 u11 11) u41 41) u44 44) u59 59),Z3458⟩,⟨(R u65 Z446 65),(R Z1446 u76 76),Z2412,Z3752⟩,⟨Z763,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R Z2696 u100 100) u120 120),Z3945⟩,⟨Z982,(R u37 Z1909 37),(R u121 Z3138 121),Z4045⟩⟩,⟨⟨(R u65 Z127 65),Z1219,(R u37 Z2285 37),Z3519⟩,⟨(R u106 Z503 106),(R u94 Z1537 94),Z2435,Z3817⟩,⟨Z817,(R u101 (R u65 Z1703 65) 101),(R u56 Z2769 56),Z3966⟩,⟨Z1030,(R u37 Z1960 37),(R (R (R Z3234 u59 59) u61 61) u64 64),Z4069⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R u94 Z1319 94),(R u106 Z2356 106),Z3615⟩,⟨(R (R (R u12 (R Z589 u11 11) 12) u28 28) u44 44),Z1556,Z2541,Z3862⟩,⟨Z908,(R u36 Z1775 36),Z2851,Z3997⟩,⟨(R u85 Z1064 85),(R u101 Z1999 101),Z3300,Z4092⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4138,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1130 21),(R u121 (R u106 Z2100 106) 121),Z3339⟩,⟨Z382,Z1421,Z2389,Z3666⟩,⟨Z699,Z1589,Z2636,Z3908⟩,⟨Z956,(R u101 Z1890 101),(R u58 (R u57 Z2950 57) 58),Z4031⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4158,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1187,(R u108 Z2201 108),Z3491⟩,⟨Z455,(R u94 (R u85 Z1481 85) 94),Z2418,Z3758⟩,⟨Z771,(R u94 Z1633 94),(R u37 (R u21 Z2710 21) 37),Z3952⟩,⟨(R Z988 u81 81),(R u101 Z1932 101),Z3158,Z4050⟩⟩,⟨⟨Z139,(R Z1231 u120 120),(R u101 Z2317 101),Z3528⟩,⟨Z550,(R u94 Z1541 94),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3823⟩,⟨(R Z825 u76 76),(R u36 Z1728 36),Z2798,Z3974⟩,⟨Z1036,(R u37 Z1971 37),Z3246,Z4073⟩⟩,⟨⟨Z286,(R Z1338 u122 122),Z2365,Z3619⟩,⟨Z645,Z1560,Z2583,Z3868⟩,⟨Z923,Z1808,(R u56 Z2863 56),Z4005⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u36 Z2016 36),Z3309,Z4099⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4142,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1142 21),(R u108 (R u106 Z2144 106) 108),Z3417⟩,⟨Z403,Z1427,Z2394,Z3716⟩,⟨(R u94 Z714 94),Z1596,(R Z2644 u123 123),Z3912⟩,⟨Z968,(R u101 Z1895 101),Z3052,Z4035⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4165,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u56 Z1195 56),(R Z2222 u123 123),Z3505⟩,⟨(R u12 Z470 12),(R u85 Z1490 85),Z2425,Z3762⟩,⟨Z775,(R u94 Z1643 94),(R u101 (R u85 Z2745 85) 101),Z3956⟩,⟨(R (R Z1014 u28 28) u52 52),(R u101 Z1937 101),Z3198,Z4057⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),(R u121 Z1268 121),Z2332,Z3570⟩,⟨Z556,(R u94 Z1545 94),(R u108 Z2467 108),Z3829⟩,⟨(R u21 (R u1 Z842 1) 21),Z1757,(R u56 Z2811 56),Z3979⟩,⟨Z1040,(R u101 Z1985 101),(R Z3260 u123 123),Z4078⟩⟩,⟨⟨(R Z294 u69 69),(R (R (R (R Z1365 u11 11) u25 25) u28 28) u59 59),Z2370,Z3639⟩,⟨Z654,Z1565,(R Z2591 u122 122),Z3880⟩,⟨Z928,(R Z1813 u100 100),(R (R u56 Z2883 56) u64 64),Z4015⟩,⟨(R Z1102 u30 30),(R u56 (R u36 Z2023 36) 56),(R Z3316 u120 120),Z4124⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4130,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u94 (R u85 Z1107 85) 94),(R u56 Z2031 56),Z3325⟩,⟨Z333,Z1375,Z2379,Z3654⟩,⟨(R Z669 u69 69),Z1582,(R (R (R Z2615 u49 49) u52 52) u59 59),Z3886⟩,⟨(R Z933 u81 81),(R (R (R u36 Z1842 36) u44 44) u52 52),(R u121 Z2941 121),Z4021⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4148,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1167 85),(R (R u106 Z2168 106) u122 122),Z3437⟩,⟨(R u65 Z434 65),Z1438,Z2406,Z3742⟩,⟨Z752,Z1603,Z2682,Z3941⟩,⟨Z979,Z1905,(R (R Z3100 u122 122) u123 123),Z4042⟩⟩,⟨⟨(R u65 Z116 65),Z1213,(R u108 (R (R Z2274 u76 76) u100 100) 108),Z3514⟩,⟨(R u106 Z492 106),(R u94 Z1532 94),Z2430,Z3791⟩,⟨Z811,(R u37 (R u1 Z1672 1) 37),(R u56 Z2766 56),Z3963⟩,⟨Z1023,Z1957,Z3231,Z4063⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),(R Z1282 u81 81),Z2345,Z3579⟩,⟨(R Z562 u76 76),(R u94 Z1551 94),Z2485,Z3858⟩,⟨Z901,(R u36 Z1771 36),Z2832,Z3987⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1996 101),Z3294,Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4134,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u94 (R u85 Z1111 85) 94),(R (R Z2060 u100 100) u120 120),Z3333⟩,⟨Z346,(R Z1391 u123 123),Z2386,Z3661⟩,⟨(R (R Z692 u16 16) u30 30),Z1586,Z2626,Z3900⟩,⟨Z945,(R u37 Z1879 37),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4027⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4153,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1171 85),(R (R (R (R Z2194 u11 11) u41 41) u44 44) u59 59),Z3465⟩,⟨(R u65 Z447 65),Z1447,Z2414,Z3754⟩,⟨Z767,(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R Z2698 u100 100) u120 120),Z3946⟩,⟨(R Z983 u81 81),(R u37 Z1910 37),(R u121 Z3143 121),Z4047⟩⟩,⟨⟨(R u65 Z128 65),Z1220,(R u101 Z2304 101),Z3521⟩,⟨(R u106 Z504 106),(R u94 Z1538 94),Z2437,Z3818⟩,⟨Z818,(R u101 (R u65 Z1704 65) 101),Z2778,Z3971⟩,⟨Z1031,(R u37 Z1961 37),(R (R Z3236 u59 59) u64 64),Z4070⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R u94 Z1325 94),Z2358,Z3616⟩,⟨(R (R (R (R u12 (R Z590 u11 11) 12) u16 16) u28 28) u44 44),Z1557,Z2560,Z3863⟩,⟨Z920,Z1782,Z2852,Z3999⟩,⟨(R u85 Z1066 85),(R u101 Z2000 101),Z3302,Z4094⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4139,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u21 Z1131 21),(R u121 Z2102 121),Z3341⟩,⟨Z400,Z1422,Z2390,Z3668⟩,⟨(R u94 Z703 94),Z1591,Z2639,Z3909⟩,⟨Z957,(R u101 Z1891 101),(R u58 (R u57 Z2951 57) 58),Z4032⟩⟩,⟨⟨⟨Z87,Z4159,Z87,Z87⟩,(R u56 Z1189 56),(R u108 Z2203 108),Z3495⟩,⟨Z459,(R u94 (R u85 Z1482 85) 94),Z2420,Z3759⟩,⟨Z772,(R u94 Z1634 94),(R u37 (R u21 Z2716 21) 37),Z3953⟩,⟨Z989,(R u101 Z1933 101),(R (R (R Z3182 u30 30) u61 61) u64 64),Z4052⟩⟩,⟨⟨Z141,(R Z1233 u120 120),(R u101 Z2322 101),Z3563⟩,⟨Z551,(R u94 Z1542 94),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3824⟩,⟨(R Z826 u76 76),(R Z1737 u42 42),(R Z2802 u120 120),Z3975⟩,⟨Z1037,(R u37 Z1972 37),Z3251,Z4074⟩⟩,⟨⟨Z287,Z1341,(R u106 Z2366 106),Z3620⟩,⟨Z647,Z1561,Z2586,Z3873⟩,⟨Z924,Z1809,(R (R u56 (R Z2880 u52 52) 56) u64 64),Z4006⟩,⟨(R u21 Z1077 21),(R u56 (R u36 Z2017 36) 56),(R Z3312 u120 120),Z4100⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4143,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1156 85),(R u108 (R u106 Z2145 106) 108),Z3432⟩,⟨Z404,Z1429,Z2395,Z3719⟩,⟨Z719,Z1597,(R Z2645 u123 123),Z3915⟩,⟨Z969,(R u101 Z1896 101),(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64),Z4036⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4166,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u56 Z1197 56),(R u108 (R u106 Z2250 106) 108),Z3506⟩,⟨(R u12 Z471 12),(R u85 Z1493 85),Z2426,Z3763⟩,⟨Z776,(R u94 Z1647 94),(R u101 (R u85 Z2746 85) 101),Z3958⟩,⟨(R (R Z1015 u28 28) u52 52),(R u101 Z1938 101),(R u94 Z3199 94),Z4058⟩⟩,⟨⟨(R u36 Z157 36),(R u121 Z1271 121),Z2333,Z3572⟩,⟨Z557,(R u94 Z1546 94),Z2469,Z3830⟩,⟨Z883,(R u106 Z1758 106),(R u56 Z2812 56),Z3980⟩,⟨Z1041,(R u101 Z1986 101),(R Z3262 u123 123),Z4083⟩⟩,⟨⟨(R Z298 u69 69),(R (R (R Z1366 u11 11) u28 28) u59 59),(R u106 Z2372 106),Z3645⟩,⟨Z657,Z1566,(R Z2592 u122 122),Z3881⟩,⟨Z929,(R Z1814 u100 100),(R (R u56 (R Z2884 u52 52) 56) u64 64),Z4017⟩,⟨(R u85 Z1103 85),(R u56 Z2025 56),Z3319,Z4125⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4131,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1108 85),Z2046,Z3327⟩,⟨Z334,Z1384,Z2382,Z3656⟩,⟨(R Z670 u69 69),Z1583,(R (R (R Z2616 u49 49) u52 52) u59 59),Z3896⟩,⟨(R Z934 u81 81),(R (R (R u36 Z1843 36) u44 44) u52 52),(R u121 Z2942 121),Z4024⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4149,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1168 85),Z2170,Z3439⟩,⟨(R u65 Z440 65),(R Z1443 u76 76),Z2408,Z3746⟩,⟨Z757,Z1606,Z2688,Z3943⟩,⟨Z980,(R u37 Z1906 37),(R u121 Z3132 121),Z4043⟩⟩,⟨⟨(R u65 Z117 65),Z1214,Z2276,Z3515⟩,⟨(R u106 Z495 106),(R u94 Z1533 94),Z2432,Z3792⟩,⟨Z812,(R u101 (R u65 Z1692 65) 101),(R u56 Z2767 56),Z3964⟩,⟨Z1028,Z1958,(R (R (R Z3232 u59 59) u61 61) u64 64),Z4064⟩⟩,⟨⟨Z173,Z1288,(R Z2351 u42 42),Z3613⟩,⟨(R (R (R u12 (R Z587 u11 11) 12) u16 16) u44 44),Z1553,(R u121 Z2516 121),Z3860⟩,⟨Z906,(R u36 Z1773 36),Z2849,Z3989⟩,⟨(R u85 Z1060 85),(R u101 Z1997 101),Z3296,Z4089⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4135,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1112 85),(R u121 (R u106 Z2093 106) 121),Z3335⟩,⟨(R Z352 u69 69),(R Z1392 u123 123),Z2387,Z3663⟩,⟨(R (R Z697 u16 16) u30 30),Z1587,Z2627,Z3901⟩,⟨Z946,(R u37 (R Z1888 u5 5) 37),(R u58 (R u57 Z2947 57) 58),Z4028⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4156,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1180,(R (R (R Z2195 u11 11) u44 44) u59 59),Z3467⟩,⟨(R u65 Z449 65),(R u94 (R u85 Z1475 85) 94),Z2416,Z3755⟩,⟨Z768,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R Z2699 u100 100) u120 120),Z3948⟩,⟨(R Z985 u81 81),(R u37 Z1911 37),(R u121 Z3144 121),Z4048⟩⟩,⟨⟨(R u65 Z129 65),Z1222,(R u101 Z2310 101),Z3524⟩,⟨(R u106 Z505 106),(R u94 Z1539 94),(R (R Z2456 u44 44) u64 64),Z3820⟩,⟨Z819,Z1712,Z2796,Z3972⟩,⟨Z1033,(R u37 Z1962 37),Z3239,Z4071⟩⟩,⟨⟨Z284,(R u94 Z1326 94),(R u106 Z2361 106),Z3617⟩,⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),Z1558,Z2573,Z3864⟩,⟨Z921,Z1785,(R Z2855 u120 120),Z4001⟩,⟨(R u85 Z1068 85),Z2009,Z3303,Z4097⟩⟩⟩,⟨⟨⟨⟨Z35,Z4140,Z35,Z35⟩,(R u21 Z1133 21),(R u121 Z2106 121),Z3388⟩,⟨Z401,Z1424,Z2391,Z3670⟩,⟨(R u94 Z705 94),Z1592,(R Z2641 u123 123),Z3910⟩,⟨Z959,(R u101 Z1892 101),(R u58 (R u57 Z2953 57) 58),Z4033⟩⟩,⟨⟨⟨Z88,Z4160,Z88,Z88⟩,(R u56 Z1191 56),(R u108 Z2205 108),Z3500⟩,⟨(R u12 Z460 12),(R u85 Z1484 85),Z2421,Z3760⟩,⟨Z773,(R u94 Z1635 94),(R u101 (R u85 Z2736 85) 101),Z3954⟩,⟨(R (R Z1011 u28 28) u52 52),(R u101 Z1934 101),Z3192,Z4055⟩⟩,⟨⟨(R u12 Z149 12),(R Z1234 u120 120),Z2325,Z3564⟩,⟨Z554,(R u94 Z1543 94),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3826⟩,⟨(R Z829 u76 76),(R u106 Z1755 106),(R Z2803 u120 120),Z3976⟩,⟨Z1038,(R u37 Z1974 37),(R Z3258 u123 123),Z4076⟩⟩,⟨⟨Z288,(R (R (R Z1363 u25 25) u28 28) u59 59),(R u106 Z2367 106),Z3632⟩,⟨Z648,Z1562,(R Z2588 u122 122),Z3874⟩,⟨Z925,Z1810,(R (R u56 (R Z2881 u52 52) 56) u64 64),Z4011⟩,⟨(R u21 Z1080 21),(R u56 Z2019 56),(R Z3314 u120 120),Z4101⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4145,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1157 85),(R u108 (R u106 Z2147 106) 108),Z3433⟩,⟨Z405,Z1431,Z2399,Z3721⟩,⟨Z724,Z1598,(R Z2646 u123 123),Z3916⟩,⟨Z970,(R u101 Z1898 101),(R u108 Z3095 108),Z4037⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4167,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u56 Z1200 56),(R u108 (R u106 Z2252 106) 108),Z3508⟩,⟨(R u12 Z473 12),(R u94 Z1527 94),Z2427,Z3764⟩,⟨Z805,(R u94 Z1648 94),Z2753,Z3959⟩,⟨Z1017,(R u101 Z1939 101),(R u94 Z3200 94),Z4059⟩⟩,⟨⟨(R u12 Z158 12),(R u121 Z1274 121),Z2339,Z3575⟩,⟨Z558,(R u94 Z1547 94),Z2476,Z3831⟩,⟨Z894,(R Z1761 u100 100),(R u56 Z2813 56),Z3981⟩,⟨(R u21 Z1044 21),(R u101 Z1987 101),(R Z3263 u123 123),Z4084⟩⟩,⟨⟨(R Z323 u5 5),Z1370,(R u106 Z2373 106),Z3649⟩,⟨Z660,Z1571,(R Z2593 u122 122),Z3883⟩,⟨(R Z930 u81 81),(R u36 Z1819 36),(R (R u56 (R Z2885 u52 52) 56) u64 64),Z4018⟩,⟨(R u94 (R u85 Z1104 85) 94),(R u56 (R u36 Z2028 36) 56),Z3321,Z4126⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4132,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1109 85),Z2052,Z3328⟩,⟨Z335,(R Z1389 u123 123),Z2383,Z3658⟩,⟨Z671,Z1584,(R (R (R Z2618 u49 49) u52 52) u59 59),Z3897⟩,⟨Z936,(R (R (R u36 Z1844 36) u44 44) u52 52),(R u121 Z2943 121),Z4025⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4151,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1169 85),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3452⟩,⟨(R u65 Z443 65),(R Z1444 u76 76),Z2411,Z3747⟩,⟨Z761,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z2694 u100 100) u120 120),Z3944⟩,⟨Z981,(R u37 Z1907 37),(R u121 Z3137 121),Z4044⟩⟩,⟨⟨(R u65 Z118 65),Z1216,(R u37 Z2278 37),Z3517⟩,⟨Z502,(R u94 Z1536 94),Z2434,Z3816⟩,⟨Z813,(R u101 (R u65 Z1698 65) 101),(R u56 Z2768 56),Z3965⟩,⟨Z1029,(R u37 Z1959 37),(R (R (R Z3233 u59 59) u61 61) u64 64),Z4066⟩⟩,⟨⟨Z179,(R (R (R Z1309 u25 25) u28 28) u30 30),(R Z2354 u42 42),Z3614⟩,⟨(R (R (R (R u12 (R Z588 u11 11) 12) u16 16) u28 28) u44 44),Z1554,(R Z2537 u81 81),Z3861⟩,⟨Z907,(R u36 Z1774 36),Z2850,Z3990⟩,⟨(R u85 Z1062 85),(R u101 Z1998 101),Z3297,Z4090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4136,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1129,(R u121 (R u106 Z2096 106) 121),Z3337⟩,⟨Z363,(R Z1393 u123 123),Z2388,Z3665⟩,⟨Z698,Z1588,Z2630,Z3903⟩,⟨Z954,(R u101 Z1889 101),(R u58 (R u57 Z2948 57) 58),Z4029⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4157,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1182,(R (R (R Z2196 u11 11) u41 41) u59 59),Z3488⟩,⟨(R u65 Z450 65),(R u94 (R u85 Z1478 85) 94),Z2417,Z3756⟩,⟨Z769,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z2700,Z3951⟩,⟨(R Z986 u81 81),(R u37 Z1913 37),Z3155,Z4049⟩⟩,⟨⟨(R u65 Z130 65),Z1225,(R u101 Z2316 101),Z3525⟩,⟨(R Z506 u76 76),(R u94 Z1540 94),(R (R Z2457 u16 16) u44 44),Z3822⟩,⟨Z823,(R u36 Z1724 36),Z2797,Z3973⟩,⟨Z1035,(R u37 Z1969 37),Z3245,Z4072⟩⟩,⟨⟨Z285,(R u94 Z1331 94),(R u106 Z2362 106),Z3618⟩,⟨Z618,Z1559,Z2580,Z3866⟩,⟨Z922,Z1791,(R Z2856 u120 120),Z4003⟩,⟨(R u85 Z1073 85),Z2011,Z3306,Z4098⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4141,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u21 Z1140 21),(R u121 Z2109 121),Z3390⟩,⟨Z402,Z1425,Z2392,Z3680⟩,⟨(R u94 Z709 94),Z1595,(R Z2642 u123 123),Z3911⟩,⟨Z967,(R u101 Z1894 101),(R u58 (R u57 Z2955 57) 58),Z4034⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4161,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1193,Z2214,Z3501⟩,⟨(R u12 Z462 12),(R u85 Z1488 85),Z2424,Z3761⟩,⟨Z774,Z1642,(R u101 (R u85 Z2742 85) 101),Z3955⟩,⟨(R (R Z1013 u28 28) u52 52),(R u101 Z1935 101),(R u94 Z3193 94),Z4056⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),(R u121 Z1265 121),Z2329,Z3569⟩,⟨Z555,(R u94 Z1544 94),(R u108 Z2462 108),Z3828⟩,⟨(R u21 (R u1 Z836 1) 21),(R u106 Z1756 106),Z2806,Z3978⟩,⟨Z1039,Z1983,(R Z3259 u123 123),Z4077⟩⟩,⟨⟨Z289,(R (R (R (R Z1364 u11 11) u25 25) u28 28) u59 59),(R u106 Z2368 106),Z3635⟩,⟨Z651,Z1563,(R Z2589 u122 122),Z3875⟩,⟨Z927,Z1811,(R u56 (R Z2882 u52 52) 56),Z4013⟩,⟨(R u21 Z1083 21),(R u36 Z2022 36),(R Z3315 u120 120),Z4102⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4146,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1159 85),(R u108 (R u106 Z2154 106) 108),Z3434⟩,⟨Z406,Z1433,Z2400,Z3722⟩,⟨(R (R Z747 u11 11) u16 16),Z1599,Z2675,Z3917⟩,⟨Z971,(R u101 Z1901 101),(R u108 Z3097 108),Z4040⟩⟩,⟨⟨(R u1 Z104 1),(R u56 Z1201 56),(R u108 Z2255 108),Z3510⟩,⟨(R Z484 u42 42),(R u94 Z1529 94),Z2428,Z3784⟩,⟨Z806,Z1657,(R u56 Z2764 56),Z3960⟩,⟨Z1019,(R u101 Z1940 101),(R Z3205 u122 122),Z4060⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),(R u121 Z1277 121),Z2343,Z3577⟩,⟨(R Z559 u76 76),(R u94 Z1548 94),(R u108 Z2478 108),Z3832⟩,⟨Z897,Z1765,(R u56 Z2814 56),Z3983⟩,⟨(R u21 Z1048 21),(R u101 Z1988 101),Z3291,Z4085⟩⟩,⟨⟨Z331,Z1372,(R u106 Z2374 106),Z3651⟩,⟨(R Z665 u69 69),Z1572,Z2594,Z3884⟩,⟨(R Z931 u81 81),(R (R (R u36 Z1839 36) u44 44) u52 52),(R u121 Z2939 121),Z4019⟩,⟨(R u85 Z1105 85),(R u36 Z2029 36),Z3322,Z4127⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
