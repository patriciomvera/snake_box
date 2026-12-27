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
private def s2743080 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 548899) (lf 57349) (lf 57349)) (lf 10994736881380318609442) (lf 1794243) (lf 141303956185273)) (node (node (lf 95118293049477) (lf 15033983072) (lf 95118293049477) (lf 95118293049477)) (lf 106114751766673) (lf 1810581) (lf 3416479)) (node (lf 5838921735) (lf 68723839311925) (lf 123710025097375) (lf 3547567)) (node (lf 55528357437477) (lf 106115691421881) (lf 136904835899561) (lf 3252619))) (node (node (node (lf 4630814725) (lf 117659019165736) (lf 4630814725) (lf 4630814725)) (lf 12685025453) (lf 15906611405) (lf 141304224653533)) (node (node (lf 113811198697607) (lf 15772336214) (lf 113811198697607) (lf 113811198697607)) (lf 103916265447589) (lf 1558297154291458074) (lf 3490073)) (node (lf 981886983818403986) (lf 139101174472885) (lf 193520556818524) (lf 3195211)) (node (lf 810742502202318980) (lf 1614019) (lf 8389500973) (lf 3506559))) (node (node (node (lf 581639) (lf 126455917625396) (lf 581639) (lf 581639)) (lf 7449468967) (lf 14027448463) (lf 141304358887615)) (node (node (lf 12013707411) (lf 15435915366) (lf 12013707411) (lf 12013707411)) (lf 104465887019174) (lf 16980353243) (lf 3457321)) (node (lf 8117414157133615939732) (lf 69823350956087) (lf 1603340847750348836) (lf 3342685)) (node (lf 96218610196615) (lf 6912860231) (lf 69826438094895) (lf 10469269532))) (node (node (node (lf 139273) (lf 138550679928886) (lf 139273) (lf 139273)) (lf 35737416622121) (lf 663569) (lf 141304224751809)) (node (lf 99516339626117) (lf 4228341787) (lf 53332690034719) (lf 3506485)) (node (lf 106113677910173) (lf 140200686117023) (lf 196819494158374) (lf 3457383)) (node (lf 1333091880732508168) (lf 5436383241) (lf 2056419) (lf 98966650126366)))) (node (node (node (node (lf 1597573) (lf 15301640227) (lf 1597573) (lf 1597573)) (lf 1532079) (lf 5436448837) (lf 17114833147)) (node (node (lf 918828892453707908) (lf 15436636262) (lf 918828892453707908) (lf 918828892453707908)) (lf 12550840499) (lf 6376054855) (lf 3383707)) (node (lf 1269787) (lf 33538661785629) (lf 140202699612319) (lf 3342661)) (node (lf 55528894341157) (lf 106115557171377) (lf 136355080077480) (lf 3473785))) (node (node (node (lf 10000375941) (lf 11275165736) (lf 10000375941) (lf 10000375941)) (lf 11611185293) (lf 1695823) (lf 1153060609606779068)) (node (node (lf 44533509398537) (lf 125359358771296) (lf 44533509398537) (lf 44533509398537)) (lf 846777897163571348) (lf 16846119067) (lf 3522845)) (node (lf 51131384569877) (lf 103915996946589) (lf 15101321425) (lf 3342667)) (node (lf 1368103) (lf 1613893) (lf 130307497500845) (lf 9663963152))) (node (node (node (lf 11208351879) (lf 138550545711156) (lf 11208351879) (lf 11208351879)) (lf 11879702695) (lf 16040845519) (lf 1153061709118554334)) (node (node (lf 945853788618653843) (lf 139653412798566) (lf 945853788618653843) (lf 945853788618653843)) (lf 106115288719529) (lf 16980386013) (lf 3244331)) (node (lf 1302559) (lf 69823216705591) (lf 130307766132901) (lf 3293535)) (node (lf 127004935774343) (lf 56630687948871) (lf 131407143362735) (lf 105563585773596))) (node (node (node (lf 92918464454789) (lf 117660629778496) (lf 92918464454789) (lf 92918464454789)) (lf 3288703017) (lf 123159329751244) (lf 1157564759124213952)) (node (lf 810733704834072708) (lf 12819325083) (lf 69825498701903) (lf 3473719)) (node (lf 123708011454623) (lf 105015642808479) (lf 128108608413863) (lf 3342701)) (node (lf 101716705222823) (lf 180325276237832) (lf 1859763) (lf 117658348077086)))) (node (node (node (node (lf 106662426886276) (lf 16643981347) (lf 106662426886276) (lf 106662426886276)) (lf 1417261) (lf 7315628109) (lf 17114816699)) (node (node (lf 9961593105864873598982) (lf 16912449603) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 12550824083) (lf 1843415) (lf 3522833)) (node (lf 120407194837147) (lf 106115557187765) (lf 140202699514015) (lf 3342663)) (node (lf 99517413531813) (lf 7121298999747529801888) (lf 1958123) (lf 3219847))) (node (node (node (lf 13221798021) (lf 139649252048936) (lf 13221798021) (lf 13221798021)) (lf 15906218125) (lf 6375989319) (lf 69826438225983)) (node (node (lf 7674638247921714299016) (lf 136354475212896) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1499191) (lf 53332555816989) (lf 3309861)) (node (lf 88521223397525) (lf 7084401006900703232156) (lf 17248821457) (lf 3424599)) (node (lf 56628540153895) (lf 11953940561512599404548) (lf 1957999) (lf 105562780467216))) (node (node (node (lf 1122313) (lf 13087719478) (lf 1122313) (lf 1122313)) (lf 12819226791) (lf 6510223439) (lf 1148555359906676926)) (node (node (lf 1946329093) (lf 16913358972) (lf 1946329093) (lf 1946329093)) (lf 136902151184565) (lf 16980353229) (lf 3440943)) (node (lf 88521357615247) (lf 106115691405495) (lf 1062977070778040484) (lf 3440993)) (node (lf 819750800968704134) (lf 118211393151111) (lf 7449976881) (lf 125354795368476))) (node (node (node (lf 1155085) (lf 12885778496) (lf 1155085) (lf 1155085)) (lf 3288670225) (lf 1728659) (lf 3187075)) (node (lf 253959) (lf 9224227824150620029082) (lf 69825364418639) (lf 3277119)) (node (lf 123708011454609) (lf 7084410014100092207262) (lf 1071984270166999238) (lf 3342703)) (node (lf 128105521160357) (lf 12175328519692063703106) (lf 991333) (lf 15771877406)))) (node (node (node (node (lf 4630585349) (lf 100066832859176) (lf 4630585349) (lf 4630585349)) (lf 4094009381) (lf 14027432077) (lf 68726792364093)) (node (node (lf 96217938927759) (lf 123159664394326) (lf 96217938927759) (lf 96217938927759)) (lf 1387141674136010772) (lf 16644833494) (lf 3375385)) (node (lf 120407194820755) (lf 139100906021045) (lf 1843297) (lf 3457353)) (node (lf 125906229469349) (lf 9445602264933327044768) (lf 8389501029) (lf 3359103))) (node (node (node (lf 4764803079) (lf 13087703092) (lf 4764803079) (lf 4764803079)) (lf 4228259887) (lf 100949364644900102929432590) (lf 1720444884026638398)) (node (node (lf 1204243) (lf 15772450916) (lf 1204243) (lf 1204243)) (lf 855785096552530086) (lf 68725987057693) (lf 3309863)) (node (lf 121506572230797) (lf 35738356244511) (lf 15504023779) (lf 3178845)) (node (lf 88859811084653856798556166) (lf 15369543813) (lf 8523735119) (lf 136349106503696))) (node (node (node (lf 2751537157) (lf 126456051843126) (lf 2751537157) (lf 2751537157)) (lf 16040583343) (lf 663629) (lf 141304358969569)) (node (node (lf 10182836931262867980292) (lf 139654620758136) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 1116998273120780456) (lf 9298167940976811278492) (lf 3375413)) (node (lf 8191210140627843104910) (lf 106115691372703) (lf 1892455) (lf 3539297)) (node (lf 26940786663433) (lf 963883583311200390) (lf 202317522370608) (lf 138548935098396))) (node (node (node (lf 112709673787525) (lf 139650862661696) (lf 112709673787525) (lf 112709673787525)) (lf 97318524493969) (lf 1728709) (lf 3260675)) (node (lf 712711) (lf 68723839311931) (lf 123710025195679) (lf 3440961)) (node (lf 303139) (lf 1441187619047702576) (lf 1071983720075411622) (lf 3457393)) (node (lf 8560118005452542083208) (lf 1925325) (lf 827445) (lf 11274616867))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 1597475) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1433773) (lf 1925339) (lf 17249018041)) (node (node (lf 112711552966797) (lf 15301640259) (lf 112711552966797) (lf 112711552966797)) (lf 106114751733905) (lf 1613973) (lf 3449251)) (node (lf 10256777044239291924486) (lf 35738221912093) (lf 140202833862815) (lf 3178821)) (node (lf 29139809902597) (lf 106115691421857) (lf 136355080093924) (lf 3375481))) (node (node (node (lf 10000343173) (lf 123156577386536) (lf 10000343173) (lf 10000343173)) (lf 11879686285) (lf 14832738445) (lf 141304224653501)) (node (node (lf 113811198828687) (lf 136353804124246) (lf 113811198828687) (lf 113811198828687)) (lf 103916265447573) (lf 14967087323) (lf 3522841)) (node (lf 981886983952621714) (lf 106115557073053) (lf 193520556818512) (lf 3244363)) (node (lf 1026915284316102788) (lf 1630403) (lf 110016824868412175078228012) (lf 3539327))) (node (node (node (lf 9597689991) (lf 12080472116) (lf 9597689991) (lf 9597689991)) (lf 4228243471) (lf 14966972615) (lf 140204578824415)) (node (node (lf 14161191059) (lf 15772467302) (lf 14161191059) (lf 14161191059)) (lf 106115288719541) (lf 14832853149) (lf 3506473)) (node (lf 8117414157133615939724) (lf 35738356146207) (lf 130307497681093) (lf 3211615)) (node (lf 127005338443943) (lf 6912925767) (lf 110621361574202983892762670) (lf 92369446043676))) (node (node (node (lf 2751602697) (lf 139650191573046) (lf 2751602697) (lf 2751602697)) (lf 3288719401) (lf 6510223377) (lf 141304224555201)) (node (lf 10537312389) (lf 12819341499) (lf 53332690001999) (lf 3522869)) (node (lf 123705863954589) (lf 105015911309471) (lf 1612349146650951718) (lf 3506535)) (node (lf 1333091880732491784) (lf 180325276237892) (lf 2056403) (lf 100066161770526)))) (node (node (node (node (lf 1204359) (lf 15435874339) (lf 1204359) (lf 1204359)) (lf 1925295) (lf 6241787981) (lf 16980599003)) (node (node (lf 1171471) (lf 1925187) (lf 1171471) (lf 1171471)) (lf 12148170899) (lf 188022797295686) (lf 3293453)) (node (lf 50029725442067) (lf 68723570810909) (lf 140202699579599) (lf 3211591)) (node (lf 88253503491431971867082756) (lf 106115557171361) (lf 893035) (lf 3506553))) (node (node (node (lf 11074117765) (lf 15771959336) (lf 11074117765) (lf 11074117765)) (lf 15906218149) (lf 5436465223) (lf 1139548160517701820)) (node (node (lf 10035389090457605750792) (lf 126458870415456) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 828761849185206420) (lf 9224371956933029675162) (lf 3522847)) (node (lf 10478020865789331144716) (lf 139100905971885) (lf 17248821471) (lf 3490125)) (node (lf 30239724216359) (lf 6778626117) (lf 139104127393965) (lf 92368640737296))) (node (node (node (lf 13355835527) (lf 139650057355316) (lf 13355835527) (lf 13355835527)) (lf 12819243183) (lf 14966972559) (lf 1153061709118554302)) (node (node (lf 1220629) (lf 16643981419) (lf 1220629) (lf 1220629)) (lf 136902151184567) (lf 15101304989) (lf 3260715)) (node (lf 6375596059) (lf 69823216672815) (lf 128108474179749) (lf 3318163)) (node (lf 100617059360903) (lf 56630687883271) (lf 140203773255855) (lf 13087506460))) (node (node (node (lf 92368171745412) (lf 123158187999296) (lf 92368171745412) (lf 92368171745412)) (lf 4362477613) (lf 114912791199888) (lf 1157564758855778496)) (node (lf 253971) (lf 16845889723) (lf 53332689936415) (lf 3506487)) (node (lf 106113677893777) (lf 140200551833775) (lf 131407143526599) (lf 3162479)) (node (lf 128104984289447) (lf 180325276221448) (lf 1728691) (lf 123155906297886)))) (node (node (node (node (lf 1089541) (lf 16912449571) (lf 1089541) (lf 1089541)) (lf 3288703013) (lf 100344827939109294114897932) (lf 16846119099)) (node (node (lf 87420906365063) (lf 16913031292) (lf 87420906365063) (lf 87420906365063)) (lf 837769598330101906) (lf 2040023) (lf 3227925)) (node (lf 120407060603027) (lf 106115557187741) (lf 9371954918371161194702) (lf 3375433)) (node (lf 95119098552453) (lf 9445602264933595545776) (lf 1925347) (lf 3391869))) (node (node (node (lf 7231862348606289805445) (lf 100067638165556) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8707709976289488437388) (lf 7449731143) (lf 210015244632158)) (node (node (lf 7674638256168252850316) (lf 138553498501216) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 4228309031) (lf 68725718605853) (lf 3326245)) (node (lf 88521223397517) (lf 9298023808194401632412) (lf 15101206689) (lf 3473751)) (node (lf 56627600613383) (lf 15369609413) (lf 8523735143) (lf 117657408552976))) (node (node (node (lf 2751537159) (lf 117659958689846) (lf 2751537159) (lf 2751537159)) (lf 11745419407) (lf 663631) (lf 141304359002361)) (node (node (lf 3557007381) (lf 17046683755) (lf 3557007381) (lf 3557007381)) (lf 136901614280873) (lf 14832738461) (lf 3457327)) (node (lf 855771900802187406) (lf 106115691405471) (lf 1044961022799544484) (lf 3473761)) (node (lf 1035923583082487942) (lf 127007486173319) (lf 7449747505) (lf 126454307012636))) (node (node (node (lf 9887797121270329483268) (lf 15772155968) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 4362477585) (lf 14698602707) (lf 3195139)) (node (lf 450591) (lf 1548349) (lf 69825364418591) (lf 3350935)) (node (lf 1008894837821505680) (lf 9371810785588751548590) (lf 1071984270166999206) (lf 3375473)) (node (lf 6789194545579406164104) (lf 1695949) (lf 991285) (lf 136350046027806)))) (node (node (node (node (lf 2483134469) (lf 105564391079976) (lf 2483134469) (lf 2483134469)) (lf 7315234853) (lf 14832738501) (lf 1711436585126035516)) (node (node (lf 113810124972175) (lf 125358687682646) (lf 113810124972175) (lf 113810124972175)) (lf 101716973740197) (lf 1794139) (lf 3408153)) (node (lf 120409073901723) (lf 139100906021021) (lf 53332690051153) (lf 3490121)) (node (lf 125905424130181) (lf 9445602263833815416992) (lf 7315693645) (lf 3383707))) (node (node (node (lf 122887) (lf 117659824472116) (lf 122887) (lf 122887)) (lf 7449485359) (lf 14027448519) (lf 1720444884026638398)) (node (node (lf 172051) (lf 136354743648356) (lf 172051) (lf 172051)) (lf 104465954169010) (lf 12839492374438441861196) (lf 3326247)) (node (lf 103914654638229) (lf 69823350956091) (lf 1053968771944571074) (lf 3244381)) (node (lf 88859811120682653817520134) (lf 1026932878448541828) (lf 8523735087) (lf 138548129792016))) (node (node (node (lf 73733) (lf 12214689846) (lf 73733) (lf 73733)) (lf 16040452239) (lf 6510223437) (lf 141304358969537)) (node (node (lf 99516339626131) (lf 139654889193596) (lf 99516339626131) (lf 99516339626131)) (lf 1116998273120764072) (lf 1826911) (lf 3391797)) (node (lf 999903581619609742) (lf 140200686117047) (lf 61029808136231) (lf 3391845)) (node (lf 10920688686960707141640) (lf 1035941177349128326) (lf 1657385143260282928) (lf 139648446742556))) (node (node (node (lf 95118293082253) (lf 14362001475) (lf 95118293082253) (lf 95118293082253)) (lf 106114751783057) (lf 1728661) (lf 3293443)) (node (lf 712759) (lf 33539064504349) (lf 140202833862871) (lf 3473729)) (node (lf 319523) (lf 175926223028284) (lf 136904835916005) (lf 3482023)) (node (lf 8560118009301034123400) (lf 1695939) (lf 2039929) (lf 12080021539))))) (node (node (node (node (node (lf 1106053) (lf 14362001443) (lf 1106053) (lf 1106053)) (lf 1532077) (lf 1053962173398220994) (lf 16712016057)) (node (node (lf 774704907479523460) (lf 15302418532) (lf 774704907479523460) (lf 774704907479523460)) (lf 797232803100295312) (lf 120960373522580) (lf 3514795)) (node (lf 172041) (lf 68723839311917) (lf 140202699612375) (lf 3227973)) (node (lf 55528894308389) (lf 141300197744825) (lf 128108541542568) (lf 3424633))) (node (node (node (lf 11074084997) (lf 125355600674856) (lf 11074084997) (lf 11074084997)) (lf 15906250925) (lf 15906480269) (lf 1153060609606910172)) (node (node (lf 927837191354310790) (lf 138552827412566) (lf 927837191354310790) (lf 927837191354310790)) (lf 101716973625493) (lf 16846135515) (lf 3391773)) (node (lf 1286173) (lf 139101174472877) (lf 193520556802128) (lf 3260747)) (node (lf 1026919682362613892) (lf 1728707) (lf 139104127590605) (lf 85771570872336))) (node (node (node (lf 11208302727) (lf 15772057652) (lf 11208302727) (lf 11208302727)) (lf 7449600047) (lf 16040714439) (lf 140204578824383)) (node (node (lf 12013756563) (lf 136354877866086) (lf 12013756563) (lf 12013756563)) (lf 101717107974313) (lf 139103053766813) (lf 3522857)) (node (lf 8117414155484147122316) (lf 69823350956079) (lf 125909316706469) (lf 3244383)) (node (lf 100616656707719) (lf 5839052807) (lf 140203773452495) (lf 98966515908636))) (node (node (node (lf 335881) (lf 12885450816) (lf 335881) (lf 335881)) (lf 4362477615) (lf 123709085573265) (lf 141303956119745)) (node (lf 12147990677) (lf 12685107379) (lf 69825498701911) (lf 3359031)) (node (lf 106113677910161) (lf 140200551866551) (lf 131407277777095) (lf 3539303)) (node (lf 101716168335525) (lf 1477224662940811272) (lf 2056371) (lf 105563719991326)))) (node (node (node (node (lf 1597575) (lf 876579) (lf 1597575) (lf 1597575)) (lf 1925307) (lf 6241755205) (lf 16980598971)) (node (node (lf 9961593097067841052678) (lf 16643981379) (lf 9961593097067841052678) (lf 9961593097067841052678)) (lf 12550856883) (lf 14967038151) (lf 3211535)) (node (lf 87421711769747) (lf 68723570745373) (lf 122609976598687) (lf 3227975)) (node (lf 88255274378863047984037892) (lf 141300197728417) (lf 909419) (lf 3539321))) (node (node (node (lf 13221601413) (lf 136350717116456) (lf 13221601413) (lf 13221601413)) (lf 12684992653) (lf 6376005711) (lf 1153060608667254972)) (node (node (lf 6493974569610265067656) (lf 15033262176) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 846776247694688404) (lf 1810525) (lf 3178789)) (node (lf 10478164980977407000588) (lf 139100905971869) (lf 15101321377) (lf 3359055)) (node (lf 56628003282983) (lf 5167947781) (lf 1067481769849749676) (lf 98965710602256))) (node (node (node (lf 13356032135) (lf 105565330604086) (lf 13356032135) (lf 13356032135)) (lf 11879702671) (lf 16040714383) (lf 1153061709118423230)) (node (node (lf 1946329107) (lf 16644923512) (lf 1946329107) (lf 1946329107)) (lf 136901614297257) (lf 139103322218701) (lf 3309867)) (node (lf 6375858207) (lf 69823216672799) (lf 130307497435301) (lf 3375457)) (node (lf 127005875364007) (lf 98531217821735768159698950) (lf 1076488969238724782) (lf 117658213859356))) (node (node (node (lf 92368641532038) (lf 125357211287616) (lf 92368641532038) (lf 92368641532038)) (lf 35737416572945) (lf 1761491) (lf 1157563659344150720)) (node (lf 450579) (lf 12550824091) (lf 69825498701855) (lf 3522871)) (node (lf 123705863938193) (lf 140200551833759) (lf 127008828350631) (lf 3260783)) (node (lf 101716168335497) (lf 647245) (lf 137454121795762) (lf 125354929586206)))) (node (node (node (node (lf 872488965) (lf 17046683683) (lf 872488965) (lf 872488965)) (lf 4094042157) (lf 14027432133) (lf 9372081034554964132026)) (node (node (lf 96216999387271) (lf 17046683715) (lf 96216999387271) (lf 96216999387271)) (lf 1482805) (lf 16711950551) (lf 3277077)) (node (lf 120409073885339) (lf 139101174472891) (lf 8265145767599913156766) (lf 3408201)) (node (lf 125905692598437) (lf 9445602264933595545760) (lf 2056427) (lf 3416479))) (node (node (node (lf 1105927) (lf 105565196386356) (lf 1105927) (lf 1105927)) (lf 1433647) (lf 5302181903) (lf 210015244632126)) (node (node (lf 7674638256168252850312) (lf 139653010145376) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 170428463505446) (lf 68725987057741) (lf 3211559)) (node (lf 103914386186389) (lf 1564735) (lf 17248821409) (lf 3490135)) (node (lf 56628540203047) (lf 13758931077) (lf 7449927759) (lf 123154966773776))) (node (node (node (lf 73735) (lf 123157516910646) (lf 73735) (lf 73735)) (lf 16040452263) (lf 6510223439) (lf 141304359002337)) (node (node (lf 3556941829) (lf 17047576702) (lf 3556941829) (lf 3556941829)) (lf 136902151184553) (lf 16980353181) (lf 3178801)) (node (lf 999887088878043278) (lf 140200686117051) (lf 1062975421309026468) (lf 3490145)) (node (lf 1035927981531652230) (lf 127008023044231) (lf 7315529777) (lf 15771861020))) (node (node (node (lf 86321394720901) (lf 136352327729216) (lf 86321394720901) (lf 86321394720901)) (lf 91880723694654925561987088) (lf 14430134419) (lf 3227907)) (node (lf 712735) (lf 35738222026805) (lf 105785658223678075989245982) (lf 3375425)) (node (lf 1008911880453079196) (lf 9371810785588751483038) (lf 1044962122311188646) (lf 3408241)) (node (lf 8560118009301034123428) (lf 1679555) (lf 1024101) (lf 138549069316126)))) (node (node (node (node (lf 2483200005) (lf 11274838056) (lf 2483200005) (lf 2483200005)) (lf 7315365933) (lf 15906480325) (lf 139105067180253)) (node (node (lf 96217938911367) (lf 126458199326806) (lf 96217938911367) (lf 96217938911367)) (lf 101716973740181) (lf 6376104027) (lf 3424537)) (node (lf 837756402579759250) (lf 106115557138605) (lf 1585320401457348688) (lf 3539273)) (node (lf 125906229502117) (lf 565315) (lf 7315693613) (lf 3441023))) (node (node (node (lf 4764852231) (lf 123157382692916) (lf 4764852231) (lf 4764852231)) (lf 4228243495) (lf 14966989007) (lf 141304358985919)) (node (node (lf 221203) (lf 138553766936676) (lf 221203) (lf 221203)) (lf 101167352135846) (lf 12839492372788972978204) (lf 3375401)) (node (lf 6936696433977169445004) (lf 35738356211759) (lf 1876069) (lf 3277149)) (node (lf 88859811120685952352403462) (lf 1630279) (lf 69826438291535) (lf 139647641436176))) (node (node (node (lf 2751537157) (lf 15772074038) (lf 2751537157) (lf 2751537157)) (lf 8781505959783715618958) (lf 794705) (lf 141304358772929)) (node (lf 10537312403) (lf 1531963) (lf 53332690034775) (lf 3424565)) (node (lf 999903581552459918) (lf 106115691307167) (lf 196819964190790) (lf 3359079)) (node (lf 1333091880732508196) (lf 5436399685) (lf 202317522141232) (lf 10603487262))) (node (node (node (lf 112710479126669) (lf 14362894422) (lf 112710479126669) (lf 112710479126669)) (lf 106114751766697) (lf 14161584277) (lf 3326211)) (node (lf 5838921747) (lf 35738221977645) (lf 123710025162911) (lf 3506497)) (node (lf 1351717) (lf 175926223028272) (lf 128108608659625) (lf 3506545)) (node (lf 8560118009301034107016) (lf 1794255) (lf 3080313) (lf 12214255651))))) (node (node (node (node (node (lf 1204357) (lf 15033172003) (lf 1204357) (lf 1204357)) (lf 1925293) (lf 1679437) (lf 140754200363192)) (node (node (lf 918828891648401540) (lf 15435874371) (lf 918828891648401540) (lf 918828891648401540)) (lf 12282405043) (lf 1761367) (lf 3547567)) (node (lf 18790645768) (lf 68723839311901) (lf 122610245099679) (lf 3293509)) (node (lf 55528088969221) (lf 141300197744801) (lf 136355080093864) (lf 3449251))) (node (node (node (lf 13221568645) (lf 126455112319016) (lf 13221568645) (lf 13221568645)) (lf 12684992677) (lf 8707854109071898083468) (lf 1153060609606910140)) (node (node (lf 1187857) (lf 139652339056726) (lf 1187857) (lf 1187857)) (lf 846777897163571364) (lf 14967070875) (lf 3490077)) (node (lf 33537050976269) (lf 139101174472861) (lf 15101321437) (lf 3293515)) (node (lf 1026919682631049348) (lf 1859779) (lf 139104127590573) (lf 86871082516496))) (node (node (node (lf 13355786375) (lf 136351522422836) (lf 13355786375) (lf 13355786375)) (lf 91277957943850287122137102) (lf 13893165199) (lf 140203773386943)) (node (node (lf 14161240211) (lf 138553901154406) (lf 14161240211) (lf 14161240211)) (lf 136901614297269) (lf 15101305037) (lf 3162411)) (node (lf 8117414157133615890572) (lf 69823350956063) (lf 130307766132933) (lf 3277151)) (node (lf 127005875314855) (lf 6912794631) (lf 140203773452463) (lf 100066027552796))) (node (node (node (lf 92918464454791) (lf 13087801408) (lf 92918464454791) (lf 92918464454791)) (lf 35737416605737) (lf 123709085556881) (lf 1157564759124410592)) (node (lf 12147925125) (lf 16845873339) (lf 53332690001951) (lf 3424567)) (node (lf 123705863954577) (lf 140200551866527) (lf 131407277777063) (lf 3309933)) (node (lf 128104447402149) (lf 180324605132808) (lf 1859795) (lf 10603749406)))) (node (node (node (node (lf 1597587) (lf 1925155) (lf 1597587) (lf 1597587)) (lf 128655344124076) (lf 7315497029) (lf 17114816731)) (node (node (lf 9961593105863934074886) (lf 16644595832) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 12282388627) (lf 122060220809414) (lf 3293455)) (node (lf 102815008792731) (lf 95509714816837451367415836) (lf 140202699579551) (lf 3293511)) (node (lf 88255274414894044026257412) (lf 141300197695649) (lf 1941739) (lf 3187075))) (node (node (node (lf 11074183301) (lf 138549740404776) (lf 11074183301) (lf 11074183301)) (lf 15906349229) (lf 7449747535) (lf 2089087)) (node (node (lf 7674566190327676371080) (lf 15772418144) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 846777897163456660) (lf 68725987057755) (lf 3227941)) (node (lf 10478164998020038606868) (lf 139100905906333) (lf 141302345490641) (lf 3359063)) (node (lf 30239321546759) (lf 6778560517) (lf 1135037413930401964) (lf 100065222246416))) (node (node (node (lf 891803995215036551) (lf 12214362166) (lf 891803995215036551) (lf 891803995215036551)) (lf 16040468655) (lf 1712209) (lf 1153061708313116862)) (node (node (lf 3556941843) (lf 16912449643) (lf 3556941843) (lf 3556941843)) (lf 106115288703145) (lf 139103322218653) (lf 3326251)) (node (lf 10551960982613777399822) (lf 96114251522628260181950494) (lf 1062977070778040516) (lf 3408225)) (node (lf 127005875298439) (lf 127008023109831) (lf 1144045712696787118) (lf 123155772080156))) (node (node (node (lf 92368641532036) (lf 126456722931776) (lf 92368641532036) (lf 92368641532036)) (lf 4362477609) (lf 1794259) (lf 3162371)) (node (lf 712723) (lf 16845856923) (lf 69825364451415) (lf 3277117)) (node (lf 123708011454621) (lf 140200551768223) (lf 131407143297191) (lf 3285391)) (node (lf 128104984289445) (lf 745551) (lf 1024121) (lf 126454441230366)))) (node (node (node (node (lf 1409359877) (lf 98967321215016) (lf 1409359877) (lf 1409359877)) (lf 7315267629) (lf 15906513101) (lf 2072701)) (node (node (lf 113809185431687) (lf 17047249022) (lf 113809185431687) (lf 113809185431687)) (lf 33538661720085) (lf 2040033) (lf 3277079)) (node (lf 102815008776339) (lf 103916399665309) (lf 9371954918371161129118) (lf 3424585)) (node (lf 99517145063557) (lf 9445602264933595480224) (lf 1941613) (lf 3539325))) (node (node (node (lf 73735) (lf 12080144436) (lf 73735) (lf 73735)) (lf 3288719399) (lf 7449862223) (lf 210015244501054)) (node (node (lf 7674638256168252833928) (lf 126459138850916) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 105015777091751) (lf 53332555702301) (lf 3227943)) (node (lf 103914386186381) (lf 35738356244535) (lf 9445746397716005126304) (lf 3359067)) (node (lf 88858040197222780681601030) (lf 125907840311429) (lf 7449927727) (lf 126453501706256))) (node (node (node (lf 2751537159) (lf 125356540198966) (lf 2751537159) (lf 2751537159)) (lf 12819226767) (lf 6510223437) (lf 141304359002305)) (node (node (lf 29139004465157) (lf 138555109113976) (lf 29139004465157) (lf 29139004465157)) (lf 1116998273120780468) (lf 139103053652125) (lf 3244337)) (node (lf 999903581619609754) (lf 106115691372719) (lf 1062977070777794724) (lf 3514795)) (node (lf 1384489) (lf 1035945575865442498) (lf 202317522370640) (lf 136349911810076))) (node (node (node (lf 95117487743109) (lf 138551351017536) (lf 95117487743109) (lf 95117487743109)) (lf 106114751783081) (lf 14698569875) (lf 3252619)) (node (lf 450567) (lf 35738222026781) (lf 140202833862875) (lf 3408193)) (node (lf 1008911880453062800) (lf 1581121) (lf 1071984270166769830) (lf 3441009)) (node (lf 8560081976655523119240) (lf 1794253) (lf 1024053) (lf 139648580960286)))) (node (node (node (node (lf 4630683653) (lf 13087604776) (lf 4630683653) (lf 4630683653)) (lf 11879686309) (lf 13758931085) (lf 139105067180221)) (node (node (lf 113810124955783) (lf 14362173526) (lf 113810124955783) (lf 113810124955783)) (lf 103915996995749) (lf 6241869851) (lf 3473689)) (node (lf 981886983952629915) (lf 106115557138589) (lf 1585320401457348688) (lf 3162443)) (node (lf 125906229436549) (lf 581699) (lf 8389501005) (lf 3473791))) (node (node (node (lf 319495) (lf 125356405981236) (lf 319495) (lf 319495)) (lf 3154436111) (lf 16040730831) (lf 141304358887647)) (node (node (lf 10403094675) (lf 139653278580836) (lf 10403094675) (lf 10403094675)) (lf 104465954168998) (lf 139103322218715) (lf 3424553)) (node (lf 8117288054694580748428) (lf 35738356211743) (lf 59930162274341) (lf 3293533)) (node (lf 100617059377319) (lf 5839118407) (lf 69826438291503) (lf 86871887822876))) (node (node (node (lf 2751602697) (lf 136351656640566) (lf 2751602697) (lf 2751602697)) (lf 1450033) (lf 6510223377) (lf 141304224751841)) (node (lf 12147925139) (lf 4228358203) (lf 69825498701915) (lf 3473717)) (node (lf 88521357631633) (lf 140200686117039) (lf 196819964190758) (lf 3424615)) (node (lf 1333088032240467976) (lf 4765294601) (lf 202317387923504) (lf 92369580261406))) (node (node (node (lf 112711552868493) (lf 15033172035) (lf 112711552868493) (lf 112711552868493)) (lf 97318390276241) (lf 1810629) (lf 3350935)) (node (lf 5838921759) (lf 35738221977629) (lf 140202833862863) (lf 3522881)) (node (lf 29140078370853) (lf 175926223011888) (lf 136904835915945) (lf 3539313)) (node (lf 385069) (lf 1925327) (lf 17249018089) (lf 12885426211))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x122a46ec33f06f5 0x13543eb48df8786 0x238617982ff0c56 0x238e34e87870ea1) (w 0xaba472c2870575 0x18da473c0e1032e 0xd7c10748e9869a 0x1e543ad435586aa)) (q (w 0x23ae20f80868eb7 0x1b92476c79b0e5d 0x13b447448ef8f36 0x23c63ca879291d3) (w 0x23ce02980590005 0x23d61a581ab0569 0x1ab4364818d0402 0x19bc33a86710cee))) (q (q (w 0x17a42b948f78006 0x23ee2d9863491f3 0xab40cc81910b59 0x23f62f5847d083a) (w 0x23fe28084f90809 0x1e62480c6090c49 0xa3409049038f36 0x194c4804905851e)) (q (w 0x211c424884b120f 0x198432f886a9213 0x22cc33288769217 0xd74107490d9216) (w 0x1e54352490f86a6 0x182432b86288d4b 0x1fcc0b488749223 0x1e5437b49139162)))) (q (q (q (w 0x196c3298876922b 0x236c3308878922f 0x1e443904919922e 0x247630486289237) (w 0x1d3248fc3211221 0x248e3cc89218f36 0xcac31449258a46 0x1b72493c6550c12)) (q (w 0x195c43a46dd8f0e 0x24a648c88d711b2 0x1cce3b0877b0e65 0xaea495c36d057d) (w 0x2484397492d86da 0x15d2497c48b1243 0x1d5c3aa4931838e 0x148c499c6fd0eab))) (q (q (w 0x21e4496884c926b 0x24e634287a0926f 0x24b249dc6090c4d 0x22e4107493d850e) (w 0x18da49fc1910332 0x1e6c37a49418682 0x251632a891c9287 0xad44a3c8ef0de9)) (q (w 0x644107494986fa 0x253613e820e9297 0x8fe121823f0569 0x253e25685970c55) (w 0x1d744a8c79b0ee5 0x25562f2862692a7 0xa9a353c6850d4d 0x1d3429149578332))))) (q (q (q (q (w 0x1b343a5872692b3 0xaa24adc20107e2 0x257e06f895d8516 0x122a4b0c0df0021) (w 0xc843144435886a 0x80433f86ce92c7 0x25960e282be8d9f 0xa3c15d496786b2)) (q (w 0x25ae196862892d3 0xdf24b6c60d041d 0x24cc1be496f866a 0x87c10749718a46) (w 0x25d63ca86da92e7 0xaa2447c88f0021 0x6fc15f4977865a 0x394143897692f3))) (q (q (w 0xd961b2820e92ef 0xdf44a1c9430f31 0x25f6329860692f7 0x18b24bfc2d30c0d) (w 0x1e1c3c249818b2e 0x1d724c1c6f90f0b 0x182c25549858f36 0x1b363668200930f)) (q (w 0x1e624c4c4c91289 0x7240fd479992a2 0x262e267896a92a3 0x44e23b81130955) (w 0x11de344875d0ab9 0xdea4c6c94311f5 0x39c4b0498f928e 0x2294330886892c3)))) (q (q (q (w 0x2522185c30b05fe 0xd0415a49498682 0x94412483909323 0xd044c782b49327) (w 0x1e4e48a8792931f 0x245635f87870df1 0x10742d7499586fe 0x110c2538512932f)) (q (w 0x17b2289c15b02a6 0x1b6c14c46138c26 0x122a340c68102fa 0xad437586850e6a) (w 0x1cc24ccc34109ca 0x1cc6245879d0f0e 0x122a4cdc34706f9 0x2676344872f8e5e))) (q (q (w 0x1d444cfc7870e2d 0x148c4d1c3e91343 0x269e3048648934b 0xad43ce87870dcd) (w 0x1e0433a46e78c6e 0x25624d4c0030d92 0x13941de899d933a 0x256622e89589357)) (q (w 0x1cba4d5c45d1355 0x8ac2d7472f89ca 0xaba4d6c54f0aa6 0x15442a986230906) (w 0xcac10749af8332 0x26ce3c386be9363 0x12b424249b58eee 0x26c618c89b0936f)))))) (q (q (q (q (q (w 0x26b24a5c94b0555 0xa1c15549b98772 0x26f6272848a9377 0x12aa4dfc06903f9) (w 0x83a4e0c111098a 0xd041be49c38512 0x271e17982a8938b 0x272618d832f041d)) (q (w 0x148c4e5c9230c6d 0x273e1a389cd89da 0x56c0aa82e906e5 0xdce33f867c85d3) (w 0x265a33ec28b0191 0x15440fe8553044a 0x83a33fc2d30332 0xaac1548363044e))) (q (q (w 0x424cbc28711ca 0xa342f649d181b6 0x1e843aa851c93a7 0x25724eac8e909da) (w 0xcd431b495d81b6 0x2766146820e93af 0x276e276834d0dcd 0xdea4eec45d0a45)) (q (w 0x278629089df9266 0x1492497c92f0a41 0x248429049e388ba 0x279e246864e93cb) (w 0x74416985f71075 0x110c3278251056e 0xe8c249860707b2 0x3ec41949e9809a)))) (q (q (q (w 0x74416985f713d7 0x110c3278251056e 0x121c02683a307b2 0x2d24f4c60713d2) (w 0x15bc4f449ed82be 0x184410749e98ad2 0x21a4180898e93df 0x74416982d51076)) (q (w 0x7824f8c1a910a6 0x1941378301132a 0xb1c41088691076 0x6a44f881c70596) (w 0x226c0c2883a932b 0x5f4434855105a2 0x1b0c0f081df04de 0x11741f4871b0d0a))) (q (q (w 0x70c41085af00ca 0xf641f989950406 0xef41d188a71142 0x185c2b6804d0352) (w 0x1944d249958ad2 0x27ce1de845d13e3 0x139407d89f59032 0x27e607d886293ef)) (q (w 0x13944f949f793ee 0x27f616589f693f7 0x27d24f9c9f31035 0x6a41de89f31332) (w 0x11744ce49f389ca 0x27d64d58994933b 0x1b0c4ffc7570e35 0x11740f083e91403))))) (q (q (q (q (w 0x28160328a0384de 0x27f44fa883110f2 0x27d64ca81a9077a 0x27f64cc85f71065) (w 0x27f4503c0fb1099 0x71c16982d513f2 0x6a41de899513ea 0x1a8e34386a2932b)) (q (w 0x124c4ca49f5820e 0xc8c487499593d2 0x27a60b0839b0732 0x181a4fec4630a45) (w 0xa4cac569132a 0xe4a504c6770cea 0x55a505c2510492 0x11cc3094a0d821e))) (q (q (w 0x136c3a885208c27 0x32c4e346838d06 0x7344ec82ba941f 0x284e14382a69423) (w 0x1b1250ac2871089 0x1a1c37646c58d0e 0x285e14580108ddb 0x83a473c2a911ce)) (q (w 0x11741f44a198386 0x50a50ec0651437 0x1a1c3714a1f821e 0x26a64d482008dc7) (w 0x1492510c2c71375 0x280c41a4a239342 0xa442f64a2580ca 0x11741f14a278c22)))) (q (q (q (w 0x1b2636482009453 0xf9a515c3350ca1 0x1c8c1f84a2d80ca 0x28be188820e8e47) (w 0x28c61948317041d 0x285a473c2d311ce 0x285e15782a9032e 0x16542f282e71295)) (q (w 0x1de63bd87789297 0x14942ef8a338ea6 0x22f432988be946b 0x142408884aa946f) (w 0x1e5434d4a398c1e 0x1a1c3bf46db8db6 0xaa2343c6ff0bbe 0x940354795805e))) (q (q (w 0x28f611382a89477 0x28fe33082d50c0d 0x1a7c38cc77b0e31 0x290e06282929483) (w 0x2642520ca41020d 0x148c3a686890dca 0x21345028818948b 0x29261638a12948f)) (q (w 0x292e03280610f55 0x29060328a411435 0x293608388e30a49 0x19d633b867511e5) (w 0x154233bc2c711c9 0x60c47b48f38b4e 0x19c43378002949f 0x19c608681568cdf))))))) (q (q (q (q (q (q (w 0x2742527c185149d 0x28c452482a9005e 0x1b024e8c287058e 0x294634f86c18ef6) (w 0x1cd639a89390c65 0x274249cc59513dd 0x239c0e849d1839a 0x1afc341865091cf)) (q (w 0x9b44a481db114e 0x276c3f441db80be 0x196c4c988a702c2 0x2c43d981db10d2) (w 0xa2c0be80110056 0x6a415482af0bca 0x76e124825104a6 0x21b2341c1650721))) (q (q (w 0x264e0be81850aa6 0x1a724f7c1110809 0x294e37c869d8f0e 0x279627289e51379) (w 0x1fda52ac6090c95 0x29664538a5781ea 0x296e43482cb10a5 0x21a252ec0f50fc5)) (q (w 0x297e43c849313e6 0x2082530c3a307b1 0xef41e78a63940a 0x299e2498a6094cb) (w 0x29a602681a914ca 0x27cc535ca051061 0x29a44f9c1a9077a 0x70c0e68a5514be)))) (q (q (q (w 0x41a534c56f04a2 0x29be06a8a6d80b6 0x29aa538c4e51339 0x29540d483bd1356) (w 0x13453481d1056e 0x26ae2b785690c0e 0x1394539c45d1349 0x206c43c8a7580ca)) (q (w 0xadc52a83bd1356 0x181c0268a6903a2 0x1fb24d5c56f0ad2 0x29c44fc4a698bf2) (w 0xe8c1ec8443134e 0x26ac0e38487077a 0x1fa24d5c56f009a 0x13b43d987cd13da))) (q (q (w 0x263c522827305fe 0x11744d388a71292 0x20ec223843b0886 0x124c4348a6110a6) (w 0x26ac2b7804d0352 0x7b40f482d3038e 0x29820f4c5690c0e 0x7a4249886914ca)) (q (w 0x7a602681a91356 0x3dc1a48269149d 0xad40f081df01da 0x1a2434286e50d86) (w 0x19450d87130e36 0x2084429883b114e 0x7b643d8805113e 0x29541de849313ee))))) (q (q (q (q (w 0xb4416581d104a2 0x6a430381e9147e 0x7a62b78569009a 0x1f343d9815f05d1) (w 0x25240e1830b04e6 0x1fa422381ed131e 0x21a41ec883b10a6 0x1340d483bd0746)) (q (w 0x124c27684e509b6 0x21a20f6c6530cc2 0x71c24982e994c6 0x6a41de84e503da) (w 0x1a2439741ed8cc2 0x1174185c5230e9a 0x124c17483bd0d0b 0x7b433081a9077a))) (q (q (w 0x2282344c1c703d2 0x1b9642e88731332 0x20cc397c5f910ad 0x26ae2fc886c9333) (w 0x1a161de868510a5 0x1a16342845d1489 0x21344f6c0fb10d1 0x7b434484930d0a)) (q (w 0x7b60f486610352 0x229a342c493114d 0x218c344c49301f6 0x7a40f6865313ef) (w 0x28fc0e38a6a947f 0x6a41de81ed1232 0x7b60f486530c2e 0x70c16989b1142d)))) (q (q (q (w 0x246446a8a6b147f 0x194c30b81a9077a 0x29161d1804d12c2 0xf3c17484e50615) (w 0x6a41de8a6708ba 0x124c372430b809a 0x291418581c7147e 0x7a433081ed12c2)) (q (w 0x1340d483bd0746 0x1214013801083d3 0xaac0fe85eb0516 0x258450b81910442) (w 0x65c238801083db 0x270c4b082ab0bda 0xffc47384d903da 0x124c1ec83f307fa))) (q (q (w 0x70c1698a171296 0x25842b68569038e 0x20c20f6c3a3009a 0xb9c171865113ca) (w 0x1f0c11384b9041e 0xa1c4e88a210552 0x1341de83a303a2 0x2062185c82b0ade)) (q (w 0xc2c0e686e581f6 0x124c41083d90886 0x20bc1d1804d12c2 0x180c0f4851903da) (w 0x7a40f6882f132a 0x180c327430b8a32 0xff40f4856f0c2a 0x1341d183d90886)))))) (q (q (q (q (q (w 0x252e1dc855291cf 0x194417489f314bd 0x6a41de82d111ce 0x14640f481ed0ade) (w 0x110c0e682510412 0x13410583a307b2 0x276c4fd87e891cf 0x27ec48c49c394b2)) (q (w 0x5644e149d1914a 0x19a418f838d0242 0xaac2f2828b0ca2 0x110c1fe89610a32) (w 0x270e30383a307b2 0x1464334837713a1 0x117425c89d493a3 0x29644fd87cd0fd2))) (q (q (w 0xe34090815913a2 0x19442388669063e 0xf6422183fd0bda 0x270c14f86070746) (w 0x824129825111ce 0x15b40f485190616 0x6a402685690ade 0x196c07d82e8853f)) (q (w 0x239c303829f0c2a 0x7b42b481a9077a 0xff4104851903d2 0x13410583a307b2) (w 0x196c4fd8862853f 0x265442983bd148e 0x7b40d4829f10c2 0x734185851903d2)))) (q (q (q (w 0x27cc532429f8926 0x6a4301864f14be 0xe8c1ec84430ade 0x194433442e9809a) (w 0x181c15485e5071b 0x25842b7856905d2 0x94428c81e903da 0xf64221829f039a)) (q (w 0xba602683a30926 0x15b607a89fb0fed 0x5842b681db10a5 0xc424284ad09b2) (w 0x17ac1458a3b0022 0x282c15482af0cb6 0x10ec17482d10722 0x124c1ec83f307fa))) (q (q (w 0x94412481cd053e 0xe8c02689610ade 0xc2c28c81e903da 0xb9c171838c83b7) (w 0xffc221820f0622 0xaa4113849307b2 0xb1c1438a210c0e 0x25840f681db03a2)) (q (w 0x15a402685190746 0xcca0edc1e90ade 0x194214fc22f05ce 0x35408342e986da) (w 0xe360c281de8617 0x5022b6c5f710c1 0x1ec05948e7821a 0x27460f4856c9387))))) (q (q (q (q (w 0x124c4eac0fb1149 0x27464e881e90bee 0x22924f9c5f710ed 0x2464417849314ea) (w 0x71c0f483bd0bee 0xef450249fb93a2 0x71c41789fb0352 0x22f250bc1e913a2)) (q (w 0x17dc50b4a3f8bf2 0x29162768636942f 0x20c21c6c0650719 0x17b2523c82109ca) (w 0x322527c471051e 0x11c414780dd021a 0x285c512881694bf 0x76c1de81a906ee))) (q (q (w 0x196c53a884a942f 0x27ec41d8835102e 0xf3c0ed83bd142e 0x27444f5883a93f7) (w 0xf3c0ed89fb038e 0x20bc502887683b7 0x21824e8c2cd0596 0x274445289fb81f6)) (q (w 0xf3c0ed89950c0e 0x7a42b483bd0352 0x7a64fa875883b7 0x76c53349958196) (w 0x17d441f41db809a 0x27d6499852493a3 0x10642344a0586fa 0x1af250bc0b5015a)))) (q (q (q (w 0x4440a04a258f36 0xbbc17685ec94c7 0x2486490851c85df 0x13d41f8891b0e85) (w 0x246e18e8a2e8e87 0x299a517c2270665 0x9443278a658886 0x20f2535c04d03a2)) (q (w 0x29d624b8a718bee 0x29d453bc4971165 0x192253cc60914eb 0x25fc0268a7914ca) (w 0x15a42b781db14d6 0x193c22183d894cb 0xe8c53282b713ce 0x15a4303856f009a))) (q (q (w 0xf6624b88b4856f 0x181a15bc1db056e 0x111c4f74443858e 0xe8c47f815b02ae) (w 0x279e2fb88da91ff 0x17624f7c41d0aa1 0x76c1ec4a658b2e 0x29ae4da81e087b3)) (q (w 0x19dc41e830106fd 0x215407a87eb06da 0x1afc3c386f901f6 0xf3c44c806503c2) (w 0x9bc32988b30352 0xf6432c865b10d6 0x13453381db056e 0x299e183837e8d7f)))))))) (q (q (q (q (q (q (q (w 0x194c45981ed14e1 0xf6432c86bf1046 0x18da0f6c1db056e 0x41a15bc4f3068e) (w 0x1940f083d994a2 0x29c603281e08d7f 0xe641ca827b1235 0x179410f82a694f3)) (q (w 0xfa210fc2250c4e 0x26405a4a7b88c2 0x29fe2d9863294fb 0x15d2540c7870f39) (w 0x83a541c57b0a72 0x8841424a858b8e 0x2a1e1cc8395049e 0x1e5614387951491))) (q (q (w 0x246a544c46f0241 0x1d8a545c32111a2 0xc8c1074a8d8eae 0x140c3264a8f8626) (w 0x24de49b87e49523 0x24da38dca8d0e35 0x68c153493781ea 0x173a546c2050512)) (q (w 0xe8c4b04a93888a 0x17644a9855c92c3 0x2a5e29c8572952b 0x177254cc7870eed) (w 0x1e7431d4a9b8ee6 0x158a31dc75f0f0e 0x18ec2af4a9d8b62 0x2a06540875e8c77)))) (q (q (q (w 0x1d723b0c77b0ec1 0xef42bc475d944a 0x2a7e0d482bc944b 0xaac15482e3145d) (w 0x1c5e54c8716945f 0x118454cc3eb0bbe 0x9241cc4aa180c6 0xc7448d890f1547)) (q (w 0xe6c140890e954b 0x26412e4aa7872a 0x2a94487827b1553 0x2a96553831d1236) (w 0x83a555c1cd0571 0x43c1784aad86a2 0x2ac6264862c955f 0x502559c35b0571))) (q (q (w 0x92c4b94ab5821e 0x2ade023857492e7 0xaa4157828912e5 0x9c2a94ab98736) (w 0x2af62f482a69577 0xfaa55fc3a907d5 0x17a41554ac188c2 0x2b16127864a9587)) (q (w 0xa563c4250111 0x18c1f5437386e6 0xd5c55182b89593 0x2b2e0e782bc9547) (w 0x56a566c3c30ac5 0xb8c1ba4acf8132 0xd961b5836486eb 0xaaa568c2090665))))) (q (q (q (q (w 0x95415c4ad3833e 0x18241b5864b15ab 0x239412882bc95af 0x250c31c4ad9850e) (w 0x177438b83e89287 0xdd256dc4610b66 0xaaa1bac8e515b2 0xcd415f4a3d947a)) (q (w 0x176256fc1a915bb 0x16c43284ae18b66 0x1bfe38086fe95c7 0x56a572c3350571) (w 0x2b9e1b482bf04a6 0x51a574c249057d 0xf0c2b04aeb8056 0x2b644cb837495db))) (q (q (w 0x18b21bac2870552 0xd6c4724aef8456 0xa1c56b89b095e3 0x11402480ac95af) (w 0x2bce06185ec8093 0x2bd60b4890f0731 0x83a3afc7870ebd 0x1f823c3c325062a)) (q (w 0x17943254af789e6 0xd5c574839895f3 0x2bee1ac82be95d3 0xdf2355c7010d55) (w 0xd1c4bd4afd8dfe 0x17842aa42b7856e 0x1932580c62515ff 0x2c0e49c820f06ce)))) (q (q (q (w 0x2ae42f2858f0c4d 0x2ae619083950552 0x68a582c4f30c6d 0x23aa015c02b0452) (w 0x165430a48eb805a 0x17362c885cc8c2b 0xf6a1ebc3a307ad 0xe9c29d43db8746)) (q (w 0xeee1d083ba8a77 0x16b22e7c5910b9d 0x163c2d745ad8b1e 0xbb61768a428b5f) (w 0x2bc214fc61f053d 0x16445494a438586 0x168e2c585a29527 0x6da0ddc17b0375))) (q (q (w 0x5ec0de41b782f6 0x6e60bd81b8837b 0xf321d8c39d0761 0x5e40c543cd873e) (w 0x170e2c685c28317 0x63a0c6c1790319 0xb1c3ca418f82f2 0x87e195821e8f2b)) (q (w 0x23fa49bc0fb126d 0x59455348ff82c6 0x23f62c788fc954f 0x2a8221ac4f10869) (w 0x5945524aa184e2 0x265e56c8996954b 0xa47bc17911ed 0x19cc001467b8cf6)))))) (q (q (q (q (q (w 0xe33c80028ce7 0x80233cc6c70401 0x1b4c12342018d96 0x91e36882468d8f) (w 0xfc2365c71f07e1 0x1c941f846d18e42 0x1c7e39383f08da7 0x104a1f8c72907e1)) (q (w 0x1cb421c44138e56 0x128639b84a08873 0x128221cc79b0871 0x1dec36344a18f36) (w 0x1a863ab86a08d8f 0x1aa2209c7570825 0x1c0434846a98e02 0x1c063c7876a8d23))) (q (q (w 0x1b2a33cc78f0cf1 0x1e4433946cb8f1e 0x1b463c886d08ce7 0x1aba349c7810d25) (w 0x1e0435b46af8f02 0x1c163c087048d6f 0x1db2386c7810e19 0x1dbc00147218ede)) (q (w 0x8063b782008007 0x1a2a369c76f0da5 0x1d2c347468b8e96 0x1c1e3a587068d1f) (w 0x1cfa387c74b0e1d 0x1d2c3a447258e96 0x19ee3a5867a8e4f 0x1aca38fc74b0e3d)))) (q (q (q (w 0x1bcc35d46b38de6 0xfee1fd80108d77 0x421d2c3a50021 0x200c00843a18742) (w 0xe8e1d180108de7 0x421d3c3a70021 0x100400843f587ea 0x1ca640f80108803)) (q (w 0x42395c8850021 0x224c008472d90ce 0x1cfe44b80108e6f 0x423a4c87d0021) (w 0x2224008474b90a2 0x1dae44080108eaf 0x423b6c8390021 0x3c20240118f96))) (q (q (w 0x260048404801f 0x259a006c00d0809 0x284415f44058592 0x19fe2c0867e8edf) (w 0x24006800f111d 0x8bc314477b919a 0xaa23c7c5ad0f03 0x17943088a3d0666)) (q (w 0x1e6e1b282ba8f23 0x21023e5c98306f5 0x9641b848038786 0x207e30489a70c9a) (w 0xaaa41cc5b31081 0x1e3c3124851832e 0x17bc2f888bc8f1f 0x17c42f9883e90cf))))) (q (q (q (q (w 0x22064da85de90fb 0x9c402f846303c6 0x222607987f2910b 0xe5413d82811559) (w 0xd5c1cc48938736 0x224c3c3827b112f 0x12602482bc92cf 0xdfa508c3bd1439)) (q (w 0xbc1534aad85e6 0x83c546828915e3 0xe6c1ca821f0496 0xac0a34a8d9572) (w 0x2c1e22e83ea9573 0x78a511ca2307d5 0x28d43ac853f0d8a 0x19413789e31446))) (q (q (w 0x8ac2d64a3588ba 0x123a585c4211613 0x8944b64b0d89b6 0x26a24b6c62d0c52) (w 0x19324d4c1ad0366 0xc845464b0f8c12 0xbc11581a2951b 0x18a42f282a70552)) (q (w 0x9ec1074b118c5a 0x3b450442818502 0x16cc0d8855e9627 0x2c5e26f8636962b) (w 0x115622a845b07e1 0x16b458cc5e50c55 0xac03d807d055a 0x137c3194b1b828e)))) (q (q (q (w 0x18d258ec5d308aa 0x3440834b1f8ba6 0x14944a785de9643 0x2c961448aae9647) (w 0x148a593c2b303c1 0xdfa594c5dd0c62 0x16342ec4b2b84de 0x5e40ee4b2d8b16)) (q (w 0x11cc4e04b2f82f6 0x1dfa239c60b0a0e 0x11d406449c18d46 0x36c086828b1663) (w 0x2c9e3628b2681b7 0x2ca63ac877f1651 0x40e08180030d2d 0x5ac3e34697807e))) (q (q (w 0x1d9c2d14b338f5e 0x3dc1b947678e3e 0x1640298372966b 0x6bc076837280a7) (w 0x14c0f181e1030e 0xd6415d405381da 0x2ce614382c3166f 0x1e2259dc85f0fe6)) (q (w 0x137c2904b3d8d82 0x2d0654f81dc967f 0x26025a1c50f161d 0x14942ef8981895a) (w 0x218c1b087e2968b 0xd641ad87f6968f 0xb0c5094b47968e 0x2d2e21085ac9693))))))) (q (q (q (q (q (q (w 0x1dea5a6c3610fe5 0x2c3c2248b4f8a0a 0x16c42ee4b5194aa 0x32c0be82ac96a7) (w 0x2d5e306862896ab 0xc3e18782010ddd 0x1a740838b5503c5 0x8c447546ef9366)) (q (w 0x18ac0a384851636 0xab258dc4d501ca 0x135407281470056 0x2d661b08b0e96ab) (w 0x2c6a5adc6570a1e 0x1a5258dcb550bca 0x36407b80038006 0x41c0f180ed003a))) (q (q (w 0x19434ac6c50d46 0x12c459f4b55852a 0x2d7620f8088967f 0x78c0d7805906e5) (w 0x14c3b3821b03ba 0x12c425b843707e2 0x177c2ee85250a46 0x1b1430b80ed08ba)) (q (w 0x1d543c4877916aa 0x22fa5aac78d0f16 0x2d542fe4b5f8be2 0x334068869696ab) (w 0x1b14351810703c2 0x2d862f888568d2f 0xb0c509817d1681 0x2d545b04b41850e)))) (q (q (q (w 0x1e243bc8b2d165e 0x17f43c686c51682 0x2d8e0af87c896ab 0x1ec25b2c5f110d9) (w 0x16cc2af4b6396c6 0x2da601883ba96cf 0x12142f2841d055a 0x135407286290c5a)) (q (w 0x11745a24b6b88da 0x1e2c3aa85190cd6 0x2d542fe87890ef2 0x2c9c33a86c896ab) (w 0xdf419b833d0ceb 0x2cbc37f837f0606 0x2da25b6c0ed0d8a 0x11745914b69883a))) (q (q (w 0x1d545aa860916df 0x17f43c487790f16 0x2d542f8888296ab 0x2dc62f8889a96ab) (w 0x15c2029c6c500a5 0x14c38e8a110b12 0x2cfc59183f10bc2 0x2234465881103ae)) (q (w 0x16c445d85df0b36 0x17742d988c50b72 0x19d61a4867496e7 0x2c5c029c05307e1) (w 0x1d3448180ed0cea 0x16ec2dc8b730eb2 0x177c2ee859d0b36 0x22ec44688cb1022))))) (q (q (q (q (w 0x12dc27480528ceb 0x1d5459f85250a46 0x117433a877f0efa 0x22ec44688cb1022) (w 0x19d623183ea80a7 0x1a540b5871d0f72 0x2234408829500ca 0x12141d481d71636)) (q (w 0x11b43eb84d501ca 0x14c3eb8b6b0cd6 0x18a2029c51911b2 0x24ec5a886958842) (w 0x13043bd4b518c12 0x182449d86290842 0x165c1d48a9896e7 0x1354072862b090a))) (q (q (w 0x3cc5a68b509533 0x185c5b688751252 0x2d36317888d1196 0x2d343ac877f1645) (w 0x19422e8a990fae 0x14e23680530c12 0x25dc58d838f0cd5 0x1dea4bbc46d16d6)) (q (w 0x21d254cc50d0a0e 0x1bfc3628b411336 0x266e27685230eb2 0x1a5c3ac877f1689) (w 0x266c59d866b00ca 0x236422e89770fae 0x75c44688110a32 0x2d54451805310be)))) (q (q (q (w 0x1d443bb8b2292ef 0x1824032845d0dde 0x14c42f828712ee 0x19ea029cb551146) (w 0x16cc2ae46ef819a 0x34007872c92ef 0x14fc2ef499b8012 0x19422e83eb03c6)) (q (w 0x1de41bf886d1683 0x1e2437f86c513fe 0xbcc2fe878d0f16 0x22ea5a2c0530642) (w 0x26cc4cf87791682 0x21d41bf86f90df6 0x14c1798321168a 0x2d1632b8b0e80a7))) (q (q (w 0xe5a5a6c5970bad 0x1ec0564b5186c2 0xb0c15d4b558126 0x162c2c685d696d7) (w 0x2dd621b85d696db 0x26da589c0f71625 0x41c29283a90196 0x26de032845d07d6)) (q (w 0x2c7458f83490d9d 0x2c7e32b8b58963b 0x27fc3aa846d136d 0x17f43c686a30f16) (w 0x5ac0b087a6936f 0x2dde4db8b7096b3 0xaec1c384810c59 0x68c447822b0092)))))) (q (q (q (q (q (w 0x284c06f80e70056 0xc8414382c30552 0x3b40688b348093 0x6bc1e64b35820e) (w 0x1c6415a8b15143a 0x1a6434f88ef130a 0x1b341a48065166a 0x1c8c38f83f10e1a)) (q (w 0x149429184b709d2 0x2cfc44688cb1022 0xad40ec8b3496f3 0x1b3c37686a30692) (w 0x98c58e84550f46 0x98c59f8b7904d2 0x2234465881104d2 0x123c2688a9883b3))) (q (q (w 0x41c1d480cb090a 0x2224236806507d6 0x240c4cf8b1d1422 0x1d643a687510d46) (w 0x232c408826904c6 0x5ac58d4a11911a 0x28440ec4b1b8642 0x240c31b41d99146)) (q (w 0x1240ec885e9423 0x11b458d87d704be 0x21d413887b91146 0x2ddc0eb805304de) (w 0x766222848e8093 0x2dcc2858b1b934e 0x11b402488d91252 0x2ddc45188750642)))) (q (q (q (w 0x12630b805304de 0xeea029c335072d 0x51c242841f005a 0x124433441f81ca) (w 0x2dde2fa88ba963b 0x12458e8b7991ae 0x8e411d86348093 0x2dee32b893a963b)) (q (w 0xb625bec0cb020d 0x2dfe15782ad050e 0xaa25a8c16116a1 0x2aa25c0c2870586) (w 0xdb45874aa986d2 0x164412a89b09707 0x5ec0bc81de970b 0xe00180d8970f))) (q (q (w 0x15825c4c17d16fd 0x10dc2ae4b8b8082 0x1940834b8d8862 0xc8418f87d8971f) (w 0x2e4e1908b809723 0x1e325c5c03f1715 0x143c3fa4b958d46 0x1940ef4b9791b6)) (q (w 0x2e6e4d882ac9733 0x284a5cec4510e45 0x12f25cfc2c30642 0x1b4c504873d019a) (w 0x17943144ba18e46 0x2e961908ba3855a 0x18da5d3c58d0c65 0x2e542fe4ba98676))))) (q (q (q (q (w 0x1b043c485fc972b 0x12125d6c1df1757 0x1941f44baf88da 0x148c21786329763) (w 0xcec1bd4bb389d2 0x2dae1438b6a976b 0xe825dbc0bb0005 0xce41bd4bb98062)) (q (w 0x37c3954bbb85f2 0x2efe00e81de977b 0x24007800d0e55 0x2f0e1d48bae9783) (w 0x2f160c3805903c5 0x784083803f176d 0x39c39b4bc7965e 0x41c52881e29793))) (q (q (w 0x2f2e4ff878a94a3 0xb025e6c0cb1785 0x3942424bcf839e 0x2ae45bf4bd188da) (w 0xdfc4c185fc9573 0x2f165e28bc697a7 0x266a5e3c04d091d 0x13a431b499b90e6)) (q (w 0x2f5e2f7887697ab 0x2ed25ecc1a90581 0x99c3664bb585f2 0xcb45bf4bdb84c2) (w 0x343a44bdd81ca 0x1d26450800f0012 0xb0c5efc3570725 0x148c4d083ea97c3)))) (q (q (q (w 0x2f8e37f8bb49343 0xd3a508ca110de9 0x24540f0434f8de2 0x1bfc1bd46f186fa) (w 0x2f9e236848e97cb 0x268c2924be9877a 0xbdc508837a9347 0x2fae0d481de9423)) (q (w 0xea43518b7d175d 0x148c4d08bed8eb2 0x2fc65d4895a97df 0x41a5f9c9031281) (w 0x240c31c4a5394a6 0x250e4a1837c97eb 0x2fde26b84c50ef5 0x15e25fcc7550a49))) (q (q (w 0xebc1f34bfb879e 0xc7c0728b8097fb 0x30060be8bea97ff 0x1dea601c75d03bd) (w 0xeac1f84c0589a2 0x30260d881de980f 0x235a605c4070ef5 0x300c2b04c0d8bea)) (q (w 0x303e0b283969807 0x122608c5b10c65 0x1e540d14c138926 0xf9a60ac2c71426) (w 0x241dd4c178752 0x13a426f871e9833 0x13a426f87229837 0x307e37682b4983b))))))))) (q (q (q (q (q (q (q (q (w 0x13d2610c9030c69 0x2fd43a644f5893a 0x308e499852097eb 0x1bc2612c6531275) (w 0x1de45a04c27953e 0x1be437d89b3133e 0x1bfc593837c9683 0x30a613785230eb2)) (q (w 0x246a615c43b08d1 0x2a9c5528a7904b2 0x12e42904aa582ca 0x165432488d4985b) (w 0x1c2c1e64c2f8b22 0x30c61de848e8e17 0x30ce08388e30a45 0x30d607280e70021))) (q (q (w 0x1fd261bc31f055d 0x17d443b4c398bea 0x30d261ec86d1877 0x17d439b4c3581be) (w 0x15c412a81d0987f 0x164c29d4c418aea 0x2bc657882a88a77 0x269c621c2590b99)) (q (w 0x1a546124c45961e 0x26364c6837c988f 0x236a491c9230c65 0x1fb2624c8bf0bea) (w 0x1f40a34c399872 0x226c2fa88a49897 0x177c593877e989b 0x2294472859910a6)))) (q (q (q (w 0x313e19a86530c06 0x136c3bf8b530c9d 0x110c4298c29164e 0x2d041be8335189e) (w 0x21a4024845d04de 0x2d4e609889b00ca 0x1dfc4728b2710a5 0x16641be85df066a)) (q (w 0x229422e826f1682 0x180603286530c02 0x2c9e1638ad71829 0xbcc2fa891d1149) (w 0x28d45a084ad06fe 0x1245a9860104de 0x1806609889b10d2 0xaa251ac3691555))) (q (q (w 0x226a5a9c0e51462 0x313e6098c158bea 0x1a8c36286971789 0xdf41a083471652) (w 0x229c22e826f1682 0x201414a80650c02 0x304c434889b10f6 0x1a5e04980ac8c03)) (q (w 0x2c9c313822b1491 0xb1c329860915ae 0x13b41a38942964f 0x2f1607987e89683) (w 0xc845c984811621 0x75c62788a50cc2 0x304c024860105a2 0x314e21f85ce98a3))))) (q (q (q (q (w 0x10a407b87110799 0x1f343a486a3166a 0x134426089a30eb2 0x11744f1855909aa) (w 0x20140eb858500ca 0x2c4430384ad10f6 0x313c45286610642 0x18041688c5110a6)) (q (w 0x1260eb80491826 0x148a300c0610ce9 0x215a33ac3e30862 0x19d259ac825058a) (w 0x10741dd467588a2 0xf8c02a83cc9827 0x2e342914c4f87d6 0x314602881f6971b))) (q (q (w 0x315619e81b50569 0x157262bcb130d91 0x2e34217c42f0856 0x31662758522971b) (w 0x17b262dc1bf0571 0x7b42b94c5d88da 0xf6a0f6c62f0ae2 0x1e2a2b2c565088a)) (q (w 0x15342424c5f8eaa 0x318e3bc85d698c3 0x155a56dc3c315b5 0x11455b4c658b2e) (w 0x319e32b8a54956f 0x177a634c09902a5 0xf042ae4c6b88c6 0x16cc31c4c6d8b6a)))) (q (q (q (w 0x1774519852498df 0x318e631875298e3 0x31ce1558a3d0345 0x205a63ac5a70c55) (w 0x76c2b94c778be6 0x139c29141db8ae2 0x15ec29c854e98f3 0x2b5263ec59718f7)) (q (w 0x37c3944ad584b2 0x73c5414c7f81ce 0x320e540855e9903 0x18243298ad70c51) (w 0x321e2498820990b 0x7342e38af91565 0xc4c14089e895f3 0xc9c26a89108627))) (q (q (w 0x15ec29c81da9913 0x32362bd86069917 0xfc407780f906e5 0x32461128392991f) (w 0x16e41df84350871 0x1e642eb443591da 0xc4e1898aa68873 0xe54327824f151d)) (q (w 0x1e664f4816106c2 0x193c3268ad51271 0x196c3264c9386ca 0x56c0b08120992b) (w 0x18456d4c9782ba 0x326e0308ac09933 0x18d264ec71307d1 0x5c44b34c9f9502)))))) (q (q (q (q (q (w 0x32860bd82b492cf 0x2ee2651c5390bd9 0x121415782a90516 0x3296072831f1773) (w 0x56a653c5b11915 0x32ae3278ca984b6 0x27fc1ce839f1451 0x1942656c5fd0f16)) (q (w 0x28c0ad4caf8c12 0x32ce5e583e69963 0xf9a65ac4ff0c9d 0x18b265bc39d073e) (w 0xc9c3144cb9864e 0x32dc5e585fc9977 0x14046584cb780ca 0x32f61e78c409963))) (q (q (w 0x189a65fc4d50c55 0x33062d38609064a 0xaa2357c6af0319 0x194c5874cc385a2) (w 0x331e20e85ac998b 0x1932664c5a90341 0x56a621c6491886 0x123a045c3350116)) (q (w 0x1e0c2fe4ccb87a2 0x333e2cb8cbe999b 0x21ea668c5030a6d 0x213c2488cd381f6) (w 0x335e11885ae99ab 0x258a66cc5390aa5 0x11842ee4cdb8cc6 0x8bc2d74cdd84e6)))) (q (q (q (w 0x33864cf86f899bf 0x213e427849319a5 0x1582669c26f0bb9 0xd0431a4ce3930a) (w 0x339e492863899cb 0x21fa674c2d10c0d 0x223466a8cad995a 0x136c291484f909e)) (q (w 0x33ae222864899ab 0x2512676c2ff06f5 0x1bfc1bf4cef8996 0x25bc1604cf184de) (w 0x33d6227853699e7 0x132467bc6551201 0x33ee0e382bc99f3 0x25da648cc911275))) (q (q (w 0x1adc0de4cfd873e 0x34061b682c099ff 0x1f9c6808cfd1129 0x26142b080f50352) (w 0x21ec1cf85fd0f06 0x213c2f98837050e 0xbc608b82f099fb 0x6645098a351361)) (q (w 0x220c65b881d058a 0x222c2f785f11122 0x221c2f98837050e 0xaa2441c84f19fa) (w 0x3d43f3488b858a 0x32b2441c87b1106 0x26ea441c8830922 0x154a656c2c50332))))) (q (q (q (q (w 0xd9c5924cfd8906 0x340e12785ce964b 0x34160cc8289054d 0xfc24a6c2771299) (w 0x256a683c411093a 0x682684c3490696 0x9040db40318062 0x24c2685c55d0ac2)) (q (w 0x3941554d0d8a72 0x19f2687c287058e 0x295233ec47101be 0xb8c1074d1186ca) (w 0x344e3148625045e 0x3456017802303e5 0x343268bc5a90aa9 0x11342e64d0d8afa))) (q (q (w 0x203c1ba4d1984b6 0x34762fb87fa9a37 0x83a68fc5f51011 0x7bc306822b17c2) (w 0x1204314862d1622 0x19841908ce9173e 0x2f86163880f1726 0xb1c08380cb1a35)) (q (w 0x1a7c3608b869a37 0xddc31780651a36 0x202c0e382b8970f 0x240c31b8a7f066a) (w 0x1fe422e85230e9a 0x13941638287170e 0x1be44d98b2e970f 0x12268dc26f06fa)))) (q (q (q (w 0xb1c56c4b87970e 0xd940c88b269a43 0x203c69089b1054e 0x2bca691c2c7050e) (w 0x83c379853b05d6 0x203c0c881c5038e 0x125c4034af3850e 0x2f843ff87f9170e)) (q (w 0xa9c40a82bd15e6 0x34844d882a90f2a 0x348c1638287101e 0x1be44d98a70970f) (w 0x346c3ff4be186fa 0x66410787f906a2 0x26c41538b87033a 0xa1c40783351a42))) (q (q (w 0x157a5c3c677058e 0x348e5388d218eba 0x1bd2692c45d1345 0x20141bd83c319c6) (w 0x73c405817b0926 0x28bc06f80e70de6 0xbcc48d8a310ffe 0xaf456c8b87101e)) (q (w 0x19dc19a82c7050e 0x2bce0cc8af299c7 0x346a693c4ed0a41 0xaf457987f9066a) (w 0x338c1548795054e 0x19dc1638ad9050e 0x83c0ce8d1e95e7 0x19dc57987ff06a2))))))) (q (q (q (q (q (q (w 0x338c153880f15b2 0x2e1c40982c7050e 0x2e1e249880495e7 0x202a671c17b15d9) (w 0x5ec5cc4b6796ce 0x15f45b34b9982f2 0x1b140bd8b990ff2 0x2d9e3c189850f1a)) (q (w 0x2042428c0e710a1 0x347e5798d1b8bde 0x664694c5f11011 0x204468f8813173e) (w 0x19c3d44d2b95e6 0x70412f827303e6 0xbcc4d886f317a6 0x66465682a701be))) (q (q (w 0x203c42885f11012 0x204c5798811050e 0x34ac3ff82c51a3e 0x1e343628b989a3f) (w 0x34b63fc8d2b8bfa 0x2142697c271165d 0x2a5a698c2c5050e 0x13943194a97839a)) (q (w 0x34d62af880a9a67 0x1fe45798d2b1021 0x17c0834af39a3e 0x34de1378b2e9a3f) (w 0x205419a84fb161d 0x34e60bd89911942 0x34ee37487610abd 0xaaa69ec4c90c49)))) (q (q (q (w 0x16b43134d3f8bd6 0x23bc66644cd899a 0x20540bd8991199b 0x198c32a88110ffe) (w 0x350657987fd0cbe 0x333469c80fb1009 0x34e657987fd1a82 0x34ac3fc82cf12ad)) (q (w 0x202426489630bca 0x1ffc1908d410be2 0x125c40849579a72 0x1604303495792ae) (w 0x2bcc07d87fc9a57 0x303c3d44d39970e 0x77c597805f04be 0x5ec2fe878d0d8a))) (q (q (w 0xc8416787f902f2 0x1ff419a83410ffe 0x5e669c881115e6 0x5e4607cccd1941) (w 0x34e44088af30ffa 0x5e44ed87dc82f3 0x201c57987fd02f6 0xcd45a1417992ae)) (q (w 0x276e0798ca10fba 0x20140bc8815199a 0x34e44088af30ffa 0x5e657987fd01f6) (w 0x25341c98335181d 0x2bcc3fe880f1a0a 0xc8469c881102f2 0x2d0e69c88111a52))))) (q (q (q (q (w 0x2cbc19a825f0725 0x1e3437686c51942 0xc845a187f90bfa 0x20440bc8af30ffa) (w 0x276c40241799a72 0x5ec4c8881501f6 0x1ff40bc87ff199a 0x5e669c881115e6)) (q (w 0x12b42cb82f30c55 0x118c29285df17a6 0x15ac247499184e6 0x34dc3fc456b8bda) (w 0x204433082d30ffe 0x23bc36087830bfa 0x1a0a4edc1790dd2 0x34bc59787a904be))) (q (q (w 0x2af45b389ae8d07 0x1f7434187f90332 0x1b146508335069a 0x20242fe878d0dda) (w 0x195c40888150be2 0x2bcc3fe83210cc2 0x1340f9468382f2 0x2014028850f091e)) (q (w 0x17ac07d81070de6 0xa9c06580e701be 0x1fe43ee8199055e 0x1b146508d37067e) (w 0x20243c686ed0d46 0x17ec2f885fd0cd6 0x5e44ab8af30ffa 0x2e1a379c6830ffe)))) (q (q (q (w 0x20541a086e709ca 0x5ec37988110ca6 0x255c4038af30ffa 0x1b9e34187ff02f2) (w 0x1bce47d85b31905 0x1ff41be89471941 0x2dba4a3c25f15e6 0x1e2c3c487550ef2)) (q (w 0x182432988110bfa 0x1ff44a38341102a 0x5e44ab880715e6 0x1b9c12f86830ffe) (w 0x16c42e38d348dcf 0x12dc3a1494782f6 0x148c2928489093a 0x157c2b08b8d0ba6))) (q (q (w 0x251c12e81c31016 0xdec3ee83350132 0x1d543fc87a911ba 0x9bc13986ff130a) (w 0x1e343c1878b04be 0x194c40885fd17a6 0x2034400817b0c5e 0x1ea44c788148f53)) (q (w 0xbcc4d8832d0f82 0x5ec34187ff0dce 0x201c57987fd101e 0x20420bdc17912ae) (w 0x1ffc16882cf1a5a 0x1a0e57987fd0682 0x278c2eb89b1129d 0x19442d8894708ba)))))) (q (q (q (q (q (w 0x1de407d88050a1e 0x1e2c3c489850eaa 0xcfc2fe87dd0f06 0x182432987ff1022) (w 0xcd434188150cae 0x203c0bd89db1942 0x255c4038af30ffa 0x178c247417982f2)) (q (w 0xef4586417b8ca2 0x29fc653880a8d07 0x196c67446e78c66 0x1ffe22e85dc8f53) (w 0x1492400c4b90a49 0xc44682480588be 0x34e468d480d859e 0x34740bcc1791026))) (q (q (w 0x15cc2228a6091bb 0x253e2d885d6928f 0x20424abc9471261 0x8c42d648118be6) (w 0xf0c50e498f884a 0x18a44e485c71016 0x1f041b684d50c96 0x41c07a80d30fba)) (q (w 0x1fec40786a113fe 0x204c304806502f2 0x1b0c5cc47c191ba 0x2e643fc47c18f82) (w 0x203e2fc88088fbb 0x1b0c4edc75513b9 0x1f0440a84e50fba 0x3ec3fe82cd0ff2)))) (q (q (q (w 0x1f0624b88070c0e 0x1fea3eec5e30909 0x20223fec1790bf2 0x205427287fd0dce) (w 0x237440987c10ca6 0x1d344818497100e 0x2054272845d0a46 0x237440987c10ca6)) (q (w 0x203a373c497100e 0x1b9c0bc87fb0b02 0x202c2bd880e8f83 0x2e6435e898519c6) (w 0x5e43fd87c10ff2 0x9e453e46e78dce 0x1fe61468aae8f83 0x5e43fd86e71021))) (q (q (w 0x1ff61ad8c668dcf 0xdf2373c6e7170d 0x2a0453f48079652 0x1fec37388109013) (w 0x109466b417982f2 0x1fee32b8cc08dcf 0x1e42405c58b1a0d 0x182462347918c12)) (q (w 0x1d9e2c58766901f 0x259a408c2c71909 0x13c421a48138cc6 0x1b4002806e886b) (w 0x1be329880e80db 0x10d2407c36b15f1 0x6445cf443588a6 0x5e406886ee902b))))) (q (q (q (q (w 0x2e8c2f18c608ddf 0x135446ec6290c5a 0x12124b3c0e5065a 0x29f631685e316d2) (w 0x394196896b1746 0x263c0a34a8189aa 0x269a57cc62d15e7 0xb343034b2f8caa)) (q (w 0x2d9e20e862c9687 0xaa25b4c49310d1 0xad25b7cb110902 0x8ec2af4b8785be) (w 0x303e1e1855c9733 0x17b25e0c8b91781 0x17c446c4c478c12 0x320e109818e98c3))) (q (q (w 0x2342642c86711ad 0x139c4534ca18bea 0x13943fb4cc189da 0x22a2660ccc10fd2) (w 0x335e4588ccd8be2 0x2a12671c5ef1165 0x269a542c5790b22 0x133c3154d058ca6)) (q (w 0xd6416482be9a0f 0x177410b87669a37 0x249453f4d1d8bae 0x222e143888a924b) (w 0x256a694c4ef0c65 0x34b60bc84ef09e2 0x34be23384650011 0x121269ac6551705)))) (q (q (q (w 0x102c2904d378bce 0x5e44d44d398a46 0x19be0bc866e9353 0xdca339c1790ce5) (w 0x5e4504437382f2 0x19ee0bc867a9413 0x1b3a366c1790d99 0x5e436446cf82f2)) (q (w 0x19e60bc86788d93 0x40a100c1790401 0x5e45f8410382f2 0x256e0bc895a97e3) (w 0xc3a5edc17917b5 0x5e45d0430f82f2 0xe0bc80029743 0x2c4a5dbc179176d))) (q (q (w 0x5e462b4b1382f2 0x323e0bc8c8e98af 0x256a0bcc1791a11 0xd1c5224d0988a2) (w 0x19ec35c81b8948b 0x1b4e369873c9a83 0x1b3201dc03b029d 0x23e415e473d8cf6)) (q (w 0x71c2be85729a87 0x6144104d458a72 0x2f943d14d479136 0x29161a38a4517cb) (w 0x218231dc5b30c75 0x1daa6a4c8631a0a 0x22bc0078009001a 0xdfc19b8bda9a97)))))))) (q (q (q (q (q (q (q (w 0xefc1f14d4d86f6 0x26142af4d4f88a2 0x35462fe81b10f06 0x7d220dc41b16cd) (w 0x1892012c1fb004a 0x8bc0a34b678bca 0x28642bb4d538462 0x31e0638a889aab)) (q (w 0x2a2610182090661 0x15d26abc2c51425 0x1c8a6acc1c907aa 0x27626adc4e309ba) (w 0xafc15d89d9837e 0x27643cd4d5d859a 0xd9432849d9857e 0x358607384849abf))) (q (q (w 0x14526b1c1a91449 0x71c2bc4d65892e 0x163c2ca86269acf 0x2ec46b18a709ad3) (w 0x78a6b5c5930b22 0x17cc4664d6d9402 0x35c60238a609adf 0x17b26b9c18503c5)) (q (w 0x15f42a8447b88f6 0x35de2f788d09aeb 0x35e62b9804d0ae1 0x123a6bdc5930b22) (w 0xd8428a4d7d87aa 0x100c1ff88d5185e 0x35fe2f98844985f 0x256a6c0c4930e91)))) (q (q (q (w 0x125c4574d838b42 0x16542c78d3c9b0b 0x362632588d49b0f 0x21126c5c65b0c95) (w 0x100c6c04d8d8bf2 0x35a21fcc3f907fe 0x100e10588d11516 0x35a26c0c4c9115d)) (q (w 0x82c4688a8b0cae 0x36461e183e29b1f 0xa1c2c9859518b9 0x1b144cf8d6a98bb) (w 0x364e2ef877f0eee 0x6a40c28a150571 0x2afa50ac1e103c6 0x1244224abf80ca))) (q (q (w 0x163c2ca86249b2b 0x1544018854e9b2f 0x164c2c782071b33 0x366e1dc8554840f) (w 0x139c328836d0fe1 0x36762c8859509b6 0x15426cfc2071171 0x83410588b9127e)) (q (w 0x359a106c5930b1e 0x194249fc5930b22 0xae26b3c8d50a1e 0x359c3f84da1850e) (w 0x165419a833f0682 0xbf436747f18b22 0x23b446f4d6785ea 0x369619a82c09b47))))) (q (q (q (q (w 0x2bf63ff8afd0efd 0x1dc26d3c06503c5 0x1341ed47718d9e 0x36ae2db895a9b53) (w 0x15426d6c29706fd 0x36326d7c5930b1e 0x110c1668d9f0886 0x22bc4f088729b3f)) (q (w 0x136c29383350702 0xbcc2c88d050c96 0x163c31284ad1ad2 0x35ec0e84db18b2a) (w 0x2c544618d7b8ae6 0x61414c86d9130a 0x20ac3ea88b901a6 0xb541938845040e))) (q (q (w 0x16442c9820b0806 0x35a41798d9f10ba 0x81e4688db111aa 0x1bf43aa89e31b01) (w 0x12b46b482f306f6 0xd042ca858f0c4a 0x367c42e820710e6 0x81e4688db111aa)) (q (w 0x164c10585911af5 0x1b662fb88448807 0xd046c44d7b85a2 0x36262c88595066a) (w 0x36c610382d30db1 0x230c0d8826f17c1 0x36246d8882b0806 0x21741038d7b10e6)))) (q (q (q (w 0x1e82103c6071b3e 0x13942d98d3313b6 0x230c32d88d50807 0x22bc2c9859103b6) (w 0x19961fc82070cca 0x16440ed84031185 0x22bc32988d50b26 0x35ee1fc82070cbe)) (q (w 0x35b45d84d899942 0x228422e83c300ca 0x1994439826f0926 0x8346d7882b02fa) (w 0x7b44618d891172 0x196445785930b22 0x35ec46886d9040e 0x342c33d86b8841b))) (q (q (w 0x81c24b86688cb3 0x81e1068d7b0cca 0x19846b483211b19 0x1a6c3408554841b) (w 0x164c2c7810708fe 0x22e42c0882b00ca 0xbcc10380d3041a 0x1f542ca858f0c4a)) (q (w 0x35a41908845064e 0x30bc6c5420d8cc2 0x19962c8859511aa 0x2872106c20d1941) (w 0x16cc699879d133e 0x20ac24383c30cca 0x14642bd88c30b02 0xfe4103820d1172)))))) (q (q (q (q (q (w 0x83610385ff1b0a 0x22ba332c4ed1249 0x136c19a852713c2 0xffc2c88c430c96) (w 0x81c2bf820d10e6 0x18942568d6905e6 0x14721ffc5950b1e 0x360428ec45d09ca)) (q (w 0x12b460787630eaa 0xffc46a83f90b66 0x230c2c785950c4a 0x22e465082070afe) (w 0x303a1fcc2070b02 0x17fc1fc43ff92a6 0xdfa1fcc2071056 0x17e46ca45279846))) (q (q (w 0x2ab431545ff9172 0x25c2340c521095a 0x2954682833509b6 0x16646c946d98ca6) (w 0x1f560eb853d0b0a 0x1554362817d03c5 0x268429183a90eb2 0x1ffa4a9c5930b1e)) (q (w 0x267c3bc8bb10ab6 0x2f841be86f90df6 0x254c26d8651066a 0x1f5445c857b1186) (w 0x16442ca86d911a2 0x19422e826f040e 0x1b66106887307f2 0xcd459486c51429)))) (q (q (q (w 0x3ec272885d12e2 0x1f56032845d04de 0x1b0436286fb100d 0x21143ea8048900f) (w 0x201c0f1853d030a 0x1f56137806508ba 0x16cc1f587170ffd 0x15ec2aa88c30752)) (q (w 0x78c0be87d51172 0x19436c88d5100e 0x9bc10385930b1e 0x1174106887307f2) (w 0x16742cd895a841b 0x1b66529837e87f3 0x29fa106c20d1b09 0x832398c3c30e62))) (q (q (w 0x278a103c2070c0a 0x7a44f1420d8eaa 0x263437f8b2883d3 0xf6a3eac45d06fe) (w 0x81c6b748078096 0x254e02d8b129173 0x16f627485bd0c65 0xec24b8c01f176d)) (q (w 0x78a50ac3730e12 0x1582611c18104ce 0x14921e5c1b30796 0x30be22b83eb081a) (w 0x18aa650c33b0c69 0xbcc2c785950992 0x1e3437f88af06fe 0x9bc10388cd0bfa))))) (q (q (q (q (w 0x81c4668d771056 0x16543318d3c9ad3 0x1941f54d3d8b1e 0x21cc69e8d769adb) (w 0x22bc10388cd1ad2 0x16cc6b588c29a7b 0x27fc3c686c50bba 0x17f43c487790f16)) (q (w 0x35a622e8207119a 0x2a2c6b5c8b91089 0x1494256862b1adf 0x35a413785d510e6) (w 0x1d542c7820b0b2a 0x20ac69e85fd0f16 0x17564688207119a 0xea42bc8c010aa9))) (q (q (w 0x1945d88d6d077a 0x16442eb85b31186 0x1e3436285930b1e 0x1e243bc878b13fe) (w 0x164e10388cd0bfa 0x365c3158d6f0cd5 0x82c2ca8521095a 0x1d5428c862f0b1e)) (q (w 0x81c46685fd0f16 0x164c2ff4c0191a2 0x175460084e508ba 0x23342f7882b1a7a) (w 0x163c67c4593840e 0x165434045d591aa 0x1d543c686ff0b1e 0x233469e85fd0f16)))) (q (q (q (w 0x319c43945ff840e 0x164c46a85910bfe 0x81c4668d77066a 0x148c25784548bff) (w 0x363c6b546818a42 0xdca600c59311aa 0x300269ec0ef01f2 0xdf4600c8730bde)) (q (w 0x17f43c686ff1ad3 0x17fe10388cd0bfe 0x23542c885951455 0x35a42ff84db0b26) (w 0x23342fe878d0dfe 0x9bc6004591840e 0x81c466882b0b22 0x230c1de893e8b23))) (q (q (w 0x122a2c9ca7f0916 0x23b42c945ff877a 0x1e0c07d885d1206 0x81c46685910bfa) (w 0x22822c9c8d10baa 0x22bc2c985d58922 0x164e10388cd0bde 0xc14415c26b06f1)) (q (w 0x177410b85d69187 0x17f44ed878a927f 0x81c46685931457 0x300616483988b27) (w 0x22e442282c511c9 0xf8a2c8c591066a 0x16441bd48458756 0x18ac33182f310e6))))))) (q (q (q (q (q (q (w 0x163c2ca84c91b0e 0x1e3437f88af11a2 0x164610388cd0bfa 0x164445cc0fb10b9) (w 0x35a613286cc8b23 0x164645785910ba9 0x22e42728d9d11a9 0x278a2c9c5910b26)) (q (w 0xbcc2eac62b095a 0x163c2ca87f106f6 0x21cc54585d48fe3 0x228462e885d0fe2) (w 0x163c10585950b26 0x1e2c3aa878d0dfe 0x234410388cd0bfa 0x81c4668d7f0b22))) (q (q (w 0x81e10388cd0bde 0x82e216843107c5 0xcec366458f8752 0xd646004591868a) (w 0x198c2678cb88b27 0x17560d485628b2b 0xb40a347f1857e 0x21ce4818a7e90bb)) (q (w 0x17f2450c4ad0a49 0x8742ef47cb8f96 0x22e6023848e915f 0x17720d3c1a703ed) (w 0x34d2216c437085a 0x13bc5d448cd8a06 0x133c55c48d187e2 0x233443c48d5865a)))) (q (q (q (w 0x3006435884d0fca 0x77c0f182370379 0x34d602f81e298bb 0x35ae19086631621) (w 0x2bea6b7c1ff0379 0x35de43087f50586 0x21343f28b8310f1 0x5840b787ea9af7)) (q (w 0x360613781e09aff 0x3616430891f10c5 0x320e0ef8c8303c1 0x212a6c3c2730bbd) (w 0x1f84424883d119a 0x62414c4d899066 0x63c0ee418985fa 0xc84331839a9b1b))) (q (q (w 0x364e1378b2c9b1f 0x15d26caccff0d91 0x275c15d4d97839e 0xd441ab820e9b3b) (w 0x2efa6cfc2070576 0x740f14bbf802e 0x19544c54daf802e 0x36c630488550f8e)) (q (w 0x10ae21584330bad 0x1552219c17f11ed 0x61421948f78b4e 0x36ce049804e8867) (w 0x22a445f88cd0fd9 0xc9c4264db590ae 0x81c6884db78f8e 0xd9610383649a23))))) (q (q (q (q (w 0x36e613482630d91 0x36ee19c83430d91 0x3342048c2430121 0x2e6c43b42438cba) (w 0x177a32ec207106a 0x2e6e22a83f1081e 0x22d2668c35b1689 0x19544354dbd8cc6)) (q (w 0x36f443c4dbf8cae 0xc2414c4dbd9b7e 0xd6c3264dbf82fe 0xf1402b83e69b83) (w 0x36166c288329b87 0x3702039c0730255 0x212c41988350c12 0x371642588350cae))) (q (q (w 0x682597c5c7165d 0x81c1aa4dc78b4e 0x83e103820e86ab 0x26e2487c207121d) (w 0x81c3b749b9840e 0x265e10389968edf 0x19fa4f4c20713d1 0x81c4e4467f840e)) (q (w 0x28c61038a309393 0x246a4d6c2071359 0x81c547491b840e 0x23fe10388fe951f) (w 0x2a9a4b9c20712e5 0x81c57a4aa7840e 0x1e1e103878695eb 0x2c0a4d8c2071361)))) (q (q (q (w 0x81c1ba4b03840e 0x2b5e1038ad686eb 0x1e6a53cc20714f1 0x81c004479b840e) (w 0x2a361038a8c8013 0x25b2449c2071125 0x81c140496d840e 0x36103800c8503)) (q (w 0x3062007c207001d 0x81c5a94c19840e 0x2a961038aa496a7 0x2042593c207164d) (w 0x81c6494811840e 0xc4e10383129927 0x204a3ccc2070f31 0x81c6894813840e))) (q (q (w 0x2536103894c9a27 0x3572697c2071a5d 0x81c6af4d5d840e 0x35561038d549abf) (w 0x276250cc2071431 0x2c7c4254207840e 0x1db24ecc7e1106a 0x9bc2ef4b1f8012)) (q (w 0x372e19e86cc9b93 0x18ac2128d530b59 0x3c3a54dcd828e 0x58c46a4dcf8012) (w 0xcb43048dcc91ab 0x3c00687569ba3 0x5843d24dd38012 0x2c7a5b1cb6302ca)))))) (q (q (q (q (q (w 0xd5258fc00f001a 0x37561ca839b04fa 0x375e487894d0721 0x1ca26ecc3151299) (w 0xe626edc009001e 0xc9418a8355129a 0x175a6eac6571baa 0x1834266440f881e)) (q (w 0x87c4a6896d101a 0x87e1908d8f04ee 0xe6c1ca83511299 0x1e1c4a68896899b) (w 0x83a406c4cd062a 0x2e2c685489786de 0x33662be8cd89b1f 0x377617a82fd0d99))) (q (q (w 0x32aa6efc3070f85 0x1f2a655cb0306de 0x66466c4de185f2 0x316e1b28c5a9bc7) (w 0x83a6f2c0990159 0x51c0a0807b021e 0x5bc3f24de79392 0x1ab40c64de982c6)) (q (w 0x37b60b487e29bd7 0x20bc40c88cd0fbd 0x37c60cc8d569bdf 0x37ce1b48363041d) (w 0x81a2c9cdd90b25 0x81e1ad839304fa 0x2c3c52a84490a29 0x37d66a9862a9bb3)))) (q (q (q (w 0x24007800d0021 0x37de113862c8023 0x18a26fcc5c714a9 0x14446a54dfb9362) (w 0x2d1c15d4dfd8a12 0x376a49bc0f5126e 0x346e74ddb801a 0x37fe1a8820e9b9f)) (q (w 0x33ea700c5b70bb9 0x2ad41074e03850e 0x43c6eb4ab59392 0x21a702c1411baf) (w 0x4f41c884230506 0x21e6eb890f1c0a 0x87a09ecded10a9 0x164c266421f8cc6))) (q (q (w 0x243a211c66302d2 0x253457a44cd84fa 0x37fa2c9c325062a 0x6446f94dd786ae) (w 0xda44bc4ded9aae 0x37b64d88dec9bff 0x3512702c9791361 0x2c7a703cd0d1526)) (q (w 0x83a704c4f90a02 0x1fc2705cdf3141a 0x27246fa47f1866a 0x17a416083691be6) (w 0xda46544df58bc2 0x32a649885731526 0x2a3a706c40b07c5 0x251c2ba4e0f84ee))))) (q (q (q (q (w 0x2a4c2b949478afe 0x384e51985dc9c23 0xdd270ac46318e1 0x385e1438a3d1b3e) (w 0x247270ccd1902b1 0x1e8453f491d8ca6 0x38766b881fa9c37 0x23e449882591525)) (q (w 0xaf42f482bf0afe 0x38862bf86069c3f 0x29fc3198ca71081 0x388e0ca88f2994f) (w 0x389623284670ef5 0x2c9610789391649 0x1dea713c5010ef5 0x19c5aa4e298a12))) (q (q (w 0x10d41df8c9c96ab 0x38ae2d3820e993b 0x7b2716c16b0721 0x16ba717c57f0b8e) (w 0x1dfa718c551083a 0x16b46124e338dfe 0x1ccc6074e3580de 0x38de329897e8e67)) (q (w 0xabc1448191041d 0x38ee5188e398552 0x181a5aac27f16a9 0x6d42af4e3d8cc2) (w 0x167c6c14e3f8b6e 0x390655b89469b07 0x1ddc030899f1581 0x39161b08c949c87)))) (q (q (q (w 0xdf2723c1110ef5 0x172c3284e4984ca 0x393638c83e89c97 0x13fe27b84ff0ef5) (w 0x25da714c5111c51 0xea46324e4f8786 0x56c68c865098cb 0x1b7636e87769ca3)) (q (w 0x23e2729cdf31ab9 0x71c67d82bf0c82 0x1494499837e8c83 0x327e64f855e9cab) (w 0x1902399c73311bd 0x248446f46418afe 0xea463e48df88ba 0x1abc6dd49218bae))) (q (q (w 0x28361b38a0c8d5f 0x1b6263eca091b75 0xb0272bc06104e6 0x294c1bd4e5986d2) (w 0x4fe088813e94a7 0x388a72dc1c70b05 0x9cc1be4e5d8bc2 0x18ac2d2877a9cbf)) (q (w 0x398e3bc85de9cc3 0x399613f8279041d 0x24a433184e51161 0x1642733c61710ea) (w 0x9ac1bf4e698cf6 0x39b64e48af89cd7 0x1cf619b833d0e79 0x31aa737ca610af1)))))))))) (q (q (q (q (q (q (w 0xcdc6e54e7184e6 0x171c1b78a549b97 0x133c4e489449ce7 0x31be1a38c6e9ceb) (w 0x136c2728b8311b1 0x13cc66888d89cef 0x39dc3f94e7989b6 0xb241034e7789ce)) (q (w 0x39ee22f83e8840f 0x278273ec27315b5 0x14446e74e7f85e6 0x27243144e818a12) (w 0x175c51985229d07 0x133626683949467 0x76a742c16113d2 0x13341cd4e879822))) (q (q (w 0x10ca266c1690b26 0x92c4b644338306 0x21642bd88568b27 0x2b060318ac09d13) (w 0x19343fdc7fb06a9 0x3a3619389109d17 0x18243258449161d 0x3a463bc87fe9d1f)) (q (w 0x3a4e4fe88e31a3d 0x31740f186b71b71 0xe6418a82809b73 0x224e1ac81651126) (w 0x3a5616882cb1065 0x83a74bc2550b99 0x2abc1074e998b92 0x3a6e0b487de955f)))) (q (q (q (w 0x154a74ec09d041d 0xe5a6e3c54f1b8e 0x171c6334e9f8f0e 0x3a8e2e385729d43) (w 0x15d2752c24f152d 0x375c15c4e119c22 0xa1c0e388151d4f 0x13e44824815859e)) (q (w 0x3a82754c15b02a6 0x3a863c3832506aa 0x2abe16081cd155d 0x4f2211c2c90845) (w 0xa6209ec0fb01ea 0x286475146db8db6 0x17242b94ea3841e 0x18344cd820f1432))) (q (q (w 0x37cc557499b8c16 0x1fe63fc820e955f 0x682714ce291705 0xd9c44b4eab800a) (w 0x3a1e2f08e86912f 0x2952756c5c71a21 0x2e0c3ef4eaf8b9a 0x3ace26d84e71d63)) (q (w 0x294275acdf30edd 0x18347154eb780be 0x37f66fe8b829d73 0x18ac2d38df30ff1) (w 0x169426b86248ff3 0x3af62848dda9d77 0x18946ccc5e11b31 0x3b060328c329d7f))))) (q (q (q (q (w 0x18b2761c4170f1d 0x3ae64e486291d72 0x1892757ce8f1d5d 0x11747604ec39d86) (w 0x39660e68e589d8b 0x298236cc0650db1 0x173c2b98571039e 0x169c6fb88f29d8f)) (q (w 0x2cb41ff88c09bef 0x18c42ee43ff8b1a 0x10d42dc8a9a9d93 0xea46e34a9b88a6) (w 0x3b361328ddc9d97 0x36bc500ca01160d 0x133c75c4ecf802e 0x3b4e2e38a969da3))) (q (q (w 0xcfc1a18cff1b75 0x36ae2da8daa99ff 0x3b0249ac93506fd 0x3b5622e8a410912) (w 0x782091c4a70245 0x96c73744a780ae 0x2d72737c0a3013a 0xb147014b5d805a)) (q (w 0x38f61688e3c9c07 0x87a592ca311649 0xb34320421f859e 0x3b5e32d8b428c83) (w 0x37f2406c2c91019 0x162c6c14dfd919a 0xfe62c583f89b07 0x39ba6d5c58d1b55)))) (q (q (q (w 0x6d45cc4e6f84a6 0x36762f28d9c9733 0x327249bc2b1126d 0x195c1034c9d88a6) (w 0x266e2f0899a840f 0x2e6a043c161010d 0xcb44ae4b9b873a 0x2ee40028c1292bb)) (q (w 0x18ac2f584850a9a 0xabc26a82a90bca 0x2a025dcc32d01ca 0x57c5aa496792ce) (w 0x133633184cc9503 0x1fe249bc62f126d 0x2cb45cd47f99392 0x2c3c5978d12965b))) (q (q (w 0xd942d38c2496ab 0x194c15d8b2715ae 0x83a5cdc287058e 0x1fe42f0860d1c46) (w 0x3b6e03081069db3 0x32a2637c4f318dd 0x17941604ca9838e 0x389e27c8e269dbb)) (q (w 0x56c0ab80a31c8d 0x3b7468385a51c4e 0x58c76c81bf06d2 0xbcc17f87d7099e) (w 0x391e5c7882c8147 0x382a76cc59106f9 0x33ca705cdf3159e 0x1a5449d4edf8352)))))) (q (q (q (w 0x3b863048e290d2b 0x25144938ead1361 0xf601e80909dc7 0x55a048c7710b85) (w 0x28040f147718222 0x118c4fa8e5e9403 0x14441b78e4a93eb 0x15ec2e281ec9c97)) (q (w 0x119429b41ed8a72 0x3b962dd894288cb 0x3b9e13582650d9d 0xaea774c9b11c71) (w 0xcd431c4eeb8bd2 0x15dc2f485b10582 0x240c4de83bd0aea 0x83a776c4e511da))) (q (q (w 0x18a25abc9b116ae 0xa347514eef8bc2 0x36966d2837a9de3 0x22a2779c5f91175) (w 0x125c41e4ef58bf2 0x22fa77cc8471def 0x3b943664efb8bf2 0xbd417e8ee58b22)) (w 0xefd9d9a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,19949194611137382822494212),(4,119860593524869),(6,119860593524871),(7,119860593524883),(8,981897982155915292),(18,8560118009301034123397),(21,125355601207437),(24,887308094182588581),(29,10551960982613777399815),(30,9961593119610983661583),(36,1026920227353051177),(41,9445602263833278414911),(54,11275468937),(55,1148557009912176828),(57,47193029724323313617874886896212115460),(67,3914970574576477838235238428475524),(69,999887088877297679),(72,311994441502579288907440308268),(81,2821381866274366505050152846222206932236083253),(99,116010960257179),(109,968373436358566035),(129,25994340335143130677428228),(137,9224371956933029240979),(145,1004404982089474194),(158,869294794445946967),(159,66499000473372251483439244),(188,2576128490155799620174094440783916),(189,9408911456363406213310),(196,11363649248705133256724),(197,10773132750418941878276),(198,10773348923201055662084),(199,10773348927599370608644),(211,4706083583113257583045430704406660),(219,10846928735012546469894),(220,10847144907794660253702),(221,10847144912192706764806),(222,10847144912193109417990),(236,1076482371162357967),(237,9187550532977523703905),(244,53332488126472),(246,1148554809681158351),(256,1806001728584532012),(259,9408978994413086105769),(261,180326282944580),(262,28790497372),(263,12483674284),(271,9335065917328211648672),(287,170427993677839),(289,77077323026172059369865375),(291,126941269622481847775969294),(320,106115355779217),(335,1130533811484336284),(347,572004985794330655),(372,9408965508355497320607),(374,100067639189659),(375,124258908332187),(376,75564874335441879278280851),(389,153935184723973),(391,307041168527758110209454997532),(393,9445602261633114284177),(423,120897230824728158263427102),(426,140200686117036),(434,140200551833772),(441,1842008532686258180),(442,9371810781740259516564),(454,1333121018595975206),(464,108311694327940),(465,109411205955716),(466,116008275722372),(467,124804368744580),(472,1459221259950268420),(477,125358017388676),(485,1612345297286275079),(486,12027736550504854511622),(491,126458200178887),(492,19931496456),(493,126457663250566),(504,15053020595190753755202),(506,112709740839044),(508,32946955232168386186657838),(509,113809252466820),(511,126451018555440),(512,120406322233476),(513,69825901371479),(514,869295344739147911),(519,1657385141381210181),(521,129661279064764051601522700),(525,1153060606586691772),(527,68916889231285583149793437),(529,9335065917328345866399),(533,202317387915335),(534,202316515500080),(535,196819494248527),(537,421971238626495623837783361260723659489286),(538,227057674674255),(540,210563859578960),(545,1153058409375260853),(554,15053020599039849799746),(562,77379554490089513927573649),(569,1139531116677685405),(571,227056533954630),(573,137454121533589),(592,1860038329325281306),(595,1333091880732508167),(614,9335065917328412975263),(634,105785658223679725256687646),(639,9408956494009484279928),(649,628941247698974383220416831630),(654,1585336894333091927),(659,3579091739246523285552),(669,15436906723),(690,131407277514886),(693,75566682310035130728202418),(694,138550679355445),(711,180333128179791),(712,14905541226988472623148),(713,9445872497404113551537),(714,1139540463197888669),(721,13429788191944442740780),(726,130307430383788),(727,138554371571884),(734,1720444883556900943),(737,13503584176538181550126),(742,131407076245678),(743,139654017433774),(746,1612380483202375750),(767,188029843783767),(768,180326417072145),(777,1017933926738911410),(778,1144052860663316666),(797,572013783833624614),(800,9482775008696390312105),(812,7261357674914027856799856716726276),(814,475422778704764485921533329460),(818,572013784035098655),(823,1751936540138848260),(824,8191210140627843129491),(825,1769950938648330244),(826,1585447395251576900),(827,136901949841589),(828,1751958533056086060),(829,1823994134176776196),(830,12147966099),(831,76171514145718916993065096),(832,123323420671528301392281666),(833,118211593625671),(834,139654687866966),(835,176478864670768),(836,139654687866935),(837,3318029),(839,3318031),(840,3547409),(841,3252501),(842,9445881522749269713084),(843,53198639737299335484866695),(846,3449113),(848,3514649),(849,3547417),(850,3416349),(851,3514653),(852,3547421),(853,3547423),(855,2150183025642303197664776273780740),(857,3350821),(859,3252519),(861,3350823),(863,26391030841364),(864,3481897),(866,3547433),(867,128452426897000134244352014),(868,1783483730447679532),(869,14352044320389790793794),(870,1819512527466643500),(871,1842030525603495980),(872,14499618272979467206722),(873,12876304794493026664514),(876,292766964349476884),(877,1265544484197007380),(878,3023157),(881,3547445),(882,100066833129512),(883,16913375373),(886,3547447),(887,1823994134915096582),(888,2398355979150169522184),(889,69825901084710),(895,3547457),(896,3187055),(898,3252549),(899,3318085),(901,14462706768234515324934),(902,3252551),(903,3318087),(907,3023177),(908,3481929),(909,2941257),(911,14942340130748496445506),(912,3285359),(913,14610298737421724516418),(914,3318109),(915,3318111),(916,756685010740740136),(917,1026900988382969956),(918,864771401797632064),(919,125356539822133),(920,69825901346903),(921,60480052510807),(922,188574767890526),(923,1134987379439861884),(926,2150098845719631841347876782391300),(927,1143994578694602878),(929,2555846082063747991168796903096350),(932,981902380337037398),(933,819735405523927094),(938,3514721),(939,1035908187637710950),(941,3416421),(942,2941225),(943,3449191),(944,3481959),(947,307042076661112988414421516332),(949,1008886589873487968),(950,810728206269186100),(951,1040435979876753580),(952,8191340761509778415773),(956,3481969),(957,1117012568181407864),(960,9445872513899875238061),(962,3449209),(963,139101174472878),(967,9445872513899271258316),(968,77078282130749907755303060),(969,3121473),(970,1121499673590669445),(972,77380661294719091550183581),(973,1148519072331612332),(980,1148554809747972277),(992,62870599741582824055120008),(997,66524816064572),(1002,4685936918814521786416),(1006,138003474841748),(1016,108205650081547648112312383),(1020,626473226191728011716364329117),(1021,1148557008569901247),(1022,1148557009173881015),(1023,202317522280496),(1024,1585335794821365789),(1025,1035926876180766772),(1026,193520556802065),(1027,126457663250575),(1028,197370860855390),(1029,15053034108739421585474),(1030,9445872482560169549984),(1031,77380661335251488196714671),(1032,9408979025201559167157),(1033,9335065917328413089937),(1034,9335092938926110187689),(1039,633902378470167539338148495518),(1045,1441187619047702573),(1052,1035926878865449012),(1058,1477236208484065350),(1063,1491011),(1064,828761849185247365),(1070,66498188942734347585355909),(1075,16913301625),(1081,227057674805342),(1086,15302295673),(1088,163284725137456),(1089,991299),(1090,486442088821719057),(1092,136350046027831),(1093,846777347407683732),(1095,1116972980930379896),(1097,77380587377133459648798865),(1099,140200551743647),(1104,193528878342224),(1111,1657368647431487533),(1116,999917328870219911),(1121,1441220604597878829),(1126,1148557008301383839),(1128,67798375979968114178987276804064550971),(1130,42041865968848337170699733651432906900),(1134,77380587539282837779161236),(1135,463924094242095191),(1136,626473226892776309469433274421),(1137,2892057),(1138,104465954169013),(1139,66497856775239681491239059),(1140,1720444883153903647),(1141,108313439240333),(1142,3383639),(1143,3383607),(1144,3416445),(1145,9335097462319832473764),(1146,1396185707164590121),(1147,9335083949869669654692),(1148,1071984270166614182),(1149,210015244574782),(1150,8744707058774215925929),(1151,8301953676907440758941),(1152,1153061709319864540),(1153,3383679),(1154,981885336094474395),(1155,1148557009912430812),(1156,71334740735372763992096820),(1157,1157564209166024768),(1158,1157562001754161216),(1159,106115691282591),(1160,1148557007965921468),(1161,9150310206077084893214),(1162,2629929),(1163,1157565308677881920),(1164,1157562001888608320),(1165,106115557138606),(1166,1148557009912299708),(1167,1148557007965921461),(1168,111230362923552006816268357),(1169,194072326029406),(1170,572013784035213392),(1171,9408979012007419617453),(1172,1157494381789249600),(1173,1148519072331514015),(1174,1148519072331612319),(1175,436900847076171846),(1176,8560329705973257527465),(1177,2892097),(1178,3579091732649453518896),(1179,9408668240540567527488),(1180,140204578291884),(1181,1153061709319864508),(1182,1148519072331636895),(1183,202317522141229),(1184,1720444882952658999),(1185,4685968442362645954608),(1186,1148557008301686972),(1187,75264155684703894810968198),(1188,571992890495336486),(1189,1044961022799282309),(1190,106115355779241),(1191,202326179414096),(1192,70126220762169645747732615),(1193,218257487749129),(1194,1153060608666992819),(1195,574474002033391384641664237702),(1196,27649646686),(1197,262470492037476332793191841836),(1198,1139511872942481555),(1199,103366442524819),(1200,109413554888838),(1201,9445872513898734166197),(1202,855785096552456327),(1203,140754468380829),(1204,104465954168979),(1205,9445872513898734067869),(1206,9445872497403912134830),(1207,175934678769712),(1208,2545947948336506118150),(1209,105015844151461),(1210,3416373),(1211,196821105041478),(1212,855785096552505513),(1213,210560839303216),(1214,1148557009912398008),(1215,1153058409375244457),(1216,1153060605445120093),(1217,3088705),(1218,3383655),(1219,9335052421375286984858),(1220,140204712927420),(1221,9445872513899069612189),(1222,572013781887467568),(1223,15906668685),(1224,911230263721344437423968886801),(1225,574472489769213077312093102117),(1226,23690649608),(1227,828762948898119828),(1228,125356540854326),(1229,5132071145749814730407088525484096),(1230,53332622893126),(1231,3449161),(1232,436900846270709768),(1233,436899746759098376),(1234,436900846270726152),(1235,1153061709319880926),(1236,2150190453584585897409895756611588),(1237,125357210992693),(1238,9298203974172413624516),(1239,636377653311096785366513262761),(1240,139100905971886),(1241,3449129),(1242,3023145),(1243,118205620953129),(1244,9298203974172413624453),(1245,828762948898160788),(1246,1540300898059345990),(1247,70124486732194071404748933),(1248,3023129),(1249,62870636653085369849487502),(1250,1441221704109449264),(1251,828761849185075261),(1252,139100905914525),(1253,194072325898302),(1254,572010484359217183),(1255,572010484359241759),(1256,125356406186036),(1257,1126024165750956215),(1258,138552827412535),(1259,210019539738718),(1260,76472749255711228795715614),(1261,28790497374),(1262,23623114846),(1263,194068164886588),(1264,3579091739246523301948),(1265,23623114844),(1266,572010485164728390),(1267,139654889193525),(1268,9445602261634255151261),(1269,100067638435892),(1270,117660629598263),(1271,8560320698774472663204),(1272,436900846270726185),(1273,138551350526005),(1274,436899745752399889),(1275,139654688325758),(1276,139650191573079),(1277,138550679928919),(1278,193520556818449),(1279,3514697),(1280,3578974621465345032200),(1281,3578983638010448625672),(1282,3579082725450198794288),(1283,105565330792512),(1284,1787965337157812228),(1285,9445602263833815408807),(1286,9408839379524223492253),(1287,828761849184362517),(1288,4685896368825488072733),(1289,846777897297813668),(1290,30225949706249592599789572),(1291,67707446749699107198189704),(1292,1040433780048076967),(1293,180326417088520),(1294,180326417088553),(1295,66497856896837421320347788),(1296,1121496924677243028),(1297,436899746759081992),(1298,1071983720075149383),(1299,1148542163887808659),(1300,180326417088580),(1301,8120967262),(1302,180324605132841),(1303,623979815286658158755778363540),(1304,103915996954781),(1305,495455339148984400),(1306,8523224525002509770911),(1307,9482747975546707083364),(1308,9408830389920510238877),(1309,92370050818182),(1310,828761849185280148),(1311,138553766936629),(1312,53331011903508),(1313,140200686051509),(1314,572010483352567839),(1315,9371909852130196578344),(1316,1121499673590669476),(1317,11275468809),(1318,436899746758688776),(1319,137454121574547),(1320,216195324518236168),(1321,292768064666238984),(1322,1153061709319880894),(1323,139648580960343),(1324,139652339318910),(1325,9187442420738211446838),(1326,100066162040886),(1327,100615985537171),(1328,117661570228358),(1329,66499000599473590939918484),(1330,202326045212720),(1331,1441220604597764125),(1332,125354929201182),(1333,1661854653530554376),(1334,18790645765),(1335,18790916101),(1336,162730942472230),(1337,53332622753800),(1338,138555176681568),(1339,138555176222816),(1340,77378373754333815486283921),(1341,180324604715016),(1342,633901773933497792719784026260),(1343,210015244574814),(1344,6383334645262242160775),(1345,1121523316177813670),(1346,77077544414117043620905126),(1347,633897540553135672388972970128),(1348,864795044384989340),(1349,869298644079460476),(1350,633901773084789919550507647136),(1351,106115557081245),(1352,9445881521098324426911),(1353,139654017376430),(1354,495455339551440944),(1355,8781695141208258961583),(1356,9150589481488032718968),(1357,69824827482160),(1358,1612420065150943270),(1359,101167352135719),(1360,59378191638545),(1361,77378373727311667765043360),(1362,9445602261634590695569),(1363,9445602263833815277713),(1364,71937838568131166416920721),(1365,8523251547150365376687),(1366,175934544551984),(1367,619039842045572910599080501405),(1368,1153060608667295932),(1369,9408708773487305965734),(1370,626464157218722868461999202452),(1371,1044962122310688903),(1372,41210692803473677302574517615045353620),(1373,8560320698771720708229),(1374,1022420481855627428),(1375,180333128056873),(1376,180324470693905),(1377,1022418282630906004),(1378,9445881521095975510191),(1379,1067447680156934276),(1380,1477224662806372369),(1381,1040432681274720391),(1382,1612349146651090982),(1383,8191210148874247463057),(1384,9298023808193663434908),(1385,8449437547608159715461),(1386,1076461478293684399),(1387,77380661434328480975610037),(1388,101167352160431),(1389,4685936913315822444552),(1390,101167352037439),(1391,101167351193639),(1392,1657394489109307440),(1393,1148555358832672879),(1394,828762948696850495),(1395,8191183131675536392351),(1396,9445602261634725044384),(1397,66497856797758229383905413),(1398,196819494297638),(1399,9445872497403912102053),(1400,846777897163571333),(1401,71637267518359673010102420),(1402,77379554359465331444252831),(1403,6641539505101927538740),(1404,633901773084911518938060529812),(1405,869295895434543263),(1406,495449289687285808),(1407,1130533264211607716),(1408,77380587570812985120686244),(1409,9445881505701738938527),(1410,1720444882482872351),(1411,180326417072136),(1412,130307430383781),(1413,130307430523045),(1414,118211594469471),(1415,1153061709319749822),(1416,633901773084911518939671339176),(1417,218257487749124),(1418,1612358492499664937),(1419,1720444883154198590),(1420,1139540462862303411),(1421,77380661434346624998064335),(1422,210015244132399),(1423,981897982156111924),(1424,153933574111237),(1425,911230263721344474257608540208),(1426,9408654724793481027741),(1427,77078356174455570743861416),(1428,15938558890169411821616),(1429,175926223011881),(1430,123324010841229073163264048),(1431,9408979015306290380975),(1432,968371786755506323),(1433,7121262956098378498064),(1434,8412548563055132721192),(1435,869295895434641567),(1436,106115154485407),(1437,9150454354801875927070),(1438,3088681),(1439,1585336894333083677),(1440,4685968444011913281567),(1441,1153058409375260841),(1442,1148557008100139198),(1443,869299739899117598),(1444,869298094457921700),(1445,130307430523052),(1446,202326045212752),(1447,77078171589914098054824056),(1448,77380661164111953040498845),(1449,828761849185288349),(1450,633902378470293661570809184476),(1451,9445872497403442348204),(1452,869283249304879120),(1453,1148557007630377119),(1454,108313439338637),(1455,139653278580857),(1456,125356540370998),(1457,725166955476254736),(1458,125357211459648),(1459,1153060608667254963),(1460,136902083264576),(1461,106115624263861),(1462,24696938576),(1463,633901773084767401552370876584),(1464,125358687854678),(1465,77380661434360918045065336),(1466,1657384042876239951),(1467,136354743689336),(1468,138555109965944),(1469,1148557009039663292),(1470,18791702536),(1471,74960485212607560323203220),(1472,869298094457921684),(1473,9445881522747390484639),(1474,1139542110049312935),(1475,1396149423549374502),(1476,74960485212607560323072037),(1477,24025817095),(1478,1612482187558133839),(1479,18790817812),(1480,869298644079050780),(1481,1139516820879220884),(1482,2302073),(1483,9298163434072474353694),(1484,1612345295138857007),(1485,9408979025199076122792),(1486,119687567288490562035482690),(1487,1139516820879220900),(1488,20605184100368234123130393486312914948),(1489,77380587498732848476881044),(1490,77380587498735597255950484),(1491,210015244607582),(1492,1720444882952659003),(1493,2433145),(1494,544958097450631176),(1495,120960709066900),(1496,180325276237865),(1497,1720568580225638479),(1498,1441221708136063035),(1499,2435204420304856203268),(1500,139100570427549),(1501,1441220604597854239),(1502,8412530531066719535204),(1503,1333088032240345093),(1504,1026940575633997924),(1505,120960708673605),(1506,117658348077111),(1507,999917328870465671),(1508,9297974246605583335548),(1509,3088713),(1510,120960708026389),(1511,1040435979809603719),(1512,990910128676315293),(1513,66524816048176),(1514,1720444883154100286),(1515,138551350992960),(1516,104465887019047),(1517,14905446628855839596585),(1518,76473708540476500770848925),(1519,77378373745326616365891759),(1520,292768063861104678),(1521,1950128466028929083),(1522,210560839303228),(1523,14899929286),(1524,14899929159),(1525,1333157301674344456),(1526,1589891629169811464),(1527,8117535719684710203400),(1528,519972560299795235629690440237428496515116),(1529,1860056471401144375),(1530,1589840494832894014),(1531,9335169515514481582200),(1532,235851754471504),(1533,8781690634858913194150),(1534,1477236207812411397),(1535,106115154485405),(1536,76471642207855933670211614),(1537,3800344553700622368776),(1538,9335169515515287289976),(1539,123314344765348847867699266),(1540,10920936392636995239944),(1541,1117012568180719693),(1542,138555109081189),(1543,196819964190807),(1544,210022760964190),(1545,130307430326404),(1546,125358687887446),(1547,180333127974920),(1548,1026940575633998021),(1549,122408425186410819356295234),(1550,119688342092277903713206338),(1551,238048428613670),(1552,227057674862654),(1553,10920927390935567114248),(1554,1148557009912430780),(1555,455617249380600968752082001928),(1556,29319919473864322891194376),(1557,123159329734855),(1558,1585335794821480477),(1559,1585447395251560456),(1560,122060220809287),(1561,436900846270316552),(1562,99515802632220),(1563,7121271974300132548756),(1564,138553767215134),(1565,138551350829120),(1566,138553767493696),(1567,1134987379439861861),(1568,70126220951332925597876358),(1569,9445881521098660233422),(1570,9445881522747927675086),(1571,1148557008368713906),(1572,139654890029182),(1573,66498484090639526938181777),(1574,138553767673942),(1575,99143944944950097314693188),(1576,8560081976655523119113),(1577,139654017458350),(1578,1396172513696210991),(1579,32038969451244420835147780),(1580,1585320400517718047),(1581,77075810226508335091646633),(1582,732949363068065805943653335046),(1583,3088737),(1584,139654620758117),(1585,194071185162320),(1586,1044961018638082117),(1587,1148557009173881022),(1588,7010550965916021244049),(1589,1657384043010195473),(1590,24025817167),(1591,14093884486097461321759),(1592,495449291499372592),(1593,68915560935102388437680260),(1594,9335178527112722612397),(1595,98967321780264),(1596,1585320400987488287),(1597,1121526065091354820),(1598,2150098845719631791801134055735300),(1599,815243901531111464),(1600,9187519006128649724039),(1601,732948758531360015135107252228),(1602,138555109965948),(1603,136900472651816),(1604,140204712665245),(1605,1121527164602982497),(1606,1153058409308528824),(1607,32039855025576994484535300),(1608,633902378470036933849577357485),(1609,77380661294714143680905388),(1610,9408965514402811355326),(1611,549711271021176837991572848782),(1612,572013783363747857),(1613,22012264465),(1614,69824827482120),(1615,572017632728301606),(1616,1720444884026400827),(1617,1126026915805282482),(1618,66498668580611457920770182),(1619,945861454095721044206456389684),(1620,5152306513329557715096040509800607),(1621,9445881505701604622495),(1622,1031424932129874068),(1623,1148557009174118590),(1624,8301967182757513920671),(1625,207262640013320),(1626,9445881514501254799550),(1627,8120721449),(1628,9445872506202152771741),(1629,9445872513898734166173),(1630,574474002033395901436303573126),(1631,1139548160517439645),(1632,1144031963700273247),(1633,9187347846801680384148),(1634,1148557009912316094),(1635,130307430326444),(1636,71637304344289428509073540),(1637,999917328870793351),(1638,125359358943328),(1639,1139548157295960173),(1640,1148557008100139191),(1641,1657385141381111849),(1642,193529012559952),(1643,136354744500320),(1644,1040457421158686884),(1645,9335178524913699397813),(1646,202317522018321),(1647,138554371571901),(1648,2695489),(1649,138553498476640),(1650,1720444884026400823),(1651,4685968444013859700798),(1652,1153058409375342773),(1653,9445881521098123239623),(1654,1441187619047645213),(1655,1148557008301424797),(1656,238048629981225),(1657,11806740463773597311024),(1658,9445746397716004733009),(1659,1148557009039925468),(1660,140204713017569),(1661,1040432681274720425),(1662,1044961022799282325),(1663,262474118335261271873208705030),(1664,1148518522240155807),(1665,139654017433777),(1666,1148557009912447198),(1667,9335178530961348853917),(1668,2150175605558518084890695901233196),(1669,108209708004933900502892550),(1670,1040457421293019305),(1671,1121496924677243037),(1672,9445881522748464226476),(1673,9445872513898734149806),(1674,6789194545579406041221),(1675,8449626711987856973988),(1676,16040902799),(1677,869295344739205279),(1678,7464233776522707283905759834374210),(1679,153934379515921),(1680,163284859543590),(1681,495452587081146406),(1682,53332488536072),(1683,1585336894333091871),(1684,1720444884026613847),(1685,1153058409173942441),(1686,2576128491667288936085707345477676),(1687,1013429776952729733),(1688,100617462030469),(1689,1720444884026662999),(1690,1333091880732491793),(1691,124809335308436),(1692,193520556818509),(1693,170981440938022),(1694,224855966892036),(1695,950360688592978068),(1696,252559716987521837668862312452),(1697,8781695141205239062694),(1698,1071983720276615337),(1699,8412679160296561352741),(1700,75264413921088933163139126),(1701,1008926177124515936),(1702,122113314174702019414515753),(1703,1477234009930588228),(1704,544996034964021289),(1705,8744747577974843482260),(1706,71939646596761015184359593),(1707,846777347407683748),(1708,8560329705974398263431),(1709,119687567288493311217205314),(1710,1121500773102223529),(1711,9408965508355497320620),(1712,990907379897245829),(1713,1071983720074371111),(1714,9187482971285390737566),(1715,15089914069593136472110),(1716,14905446628855839596588),(1717,626466576952146184164456439976),(1718,180325276221481),(1719,10847144912193042309126),(1720,117661570228361),(1721,10920927384338698674184),(1722,8707903660214080315556),(1723,76169447894176890234519582),(1724,1071984270166999175),(1725,633901772863424455172675780638),(1726,1040453574143393927),(1727,869283249305419806),(1728,1333101226581344264),(1729,37782953658532082238308398),(1730,66498041341741466231685172),(1731,1657384041869484049),(1732,54406311020664021645164574),(1733,9408965514403885097150),(1734,6004316229888901275515296751599620),(1735,13209192871696032776232),(1736,1477237308465479748),(1737,202317320691753),(1738,262474118076966323544475885574),(1739,8560329705973257527431),(1740,75868803088981791333515432),(1741,1062975421308764293),(1742,14094442976987919147102),(1743,869295895434641580),(1744,855785096552554662),(1745,227056064118871),(1746,11806740463773597311036),(1747,162730942472228),(1748,126457663250599),(1749,33551491928950896100589612),(1750,11806208970290171781141),(1751,1333091880732368901),(1752,77078355872688551347273756),(1753,7305658338148032249991),(1754,76472970373431441928667166),(1755,9334903781686459678748),(1756,6003855716798971411809181540352006),(1757,14610298723676822274079),(1758,1157564200911634496),(1759,11363433064927097757716),(1760,9445881521098123124919),(1761,1477228511097069575),(1762,76472749255711228795732020),(1763,626467786025566774630070681732),(1764,1657384041869484073),(1765,14905446628856175190060),(1766,626473226154834526316784754836),(1767,981897982156128310),(1768,631425893006340754539971584148),(1769,1035947774888738918),(1770,9408978994412817555616),(1771,106115691372716),(1772,633902378470176560832933511326),(1773,981897982156013608),(1774,14905446628856040955950),(1775,6198808639032118452264),(1776,563016478237376571),(1777,1040457421158785193),(1778,53199193144132843315757192),(1779,626464157218668824716580651153),(1780,1013398437381013534),(1781,14315123785353289572356),(1782,76471605571119701638324383),(1783,77077322791938689929117726),(1784,1031427681043259561),(1785,105015642783903),(1786,5132011720999380514724550827810964),(1787,77380587552798587014054061),(1788,9445881522747994521775),(1789,9445872513898734067886),(1790,77380661434336727245512800),(1791,828762948495548575),(1792,1657381293090275375),(1793,127005875413161),(1794,76471568704654801854963881),(1795,9371986446864738533545),(1796,8302039248048468779060),(1797,67102135271650004401627281),(1798,1477231810236170308),(1799,869298643810984093),(1800,9371990951566763212966),(1801,194071184932912),(1802,495449291499110417),(1803,1144015472704266388),(1804,72241804224151581202047130),(1805,235304012013662),(1806,574468863360720706075104714918),(1807,76775977064510341225193638),(1808,1153058409308160169),(1809,9335097462319832473769),(1810,9150598490336890331256),(1811,9150598493085333971064),(1812,633902378470284639525328380024),(1813,1139541013222080686),(1814,58337681405931764137042065),(1815,9408961000907847622825),(1816,76170886956420411942076580),(1817,3023169),(1818,9408979025202096079020),(1819,9408979025202364457129),(1820,6936804533563708219540),(1821,6789217066326523355284),(1822,1139547610493231285),(1823,196819494035503),(1824,616564265785070718620582330505),(1825,24763727889),(1826,9408965514402811355295),(1827,1261144246380855316),(1828,175926223028271),(1829,1148555357825917087),(1830,233651590184968),(1831,196821105041495),(1832,77078245408419437501218975),(1833,1121496924073304223),(1834,3579082725450198777904),(1835,35738154598417),(1836,1040432131183337631),(1837,9150634524629722800295),(1838,9335183032362221281449),(1839,175926223028241),(1840,5132068674705365723200650558799992),(1841,233653469315120),(1842,102266461036689),(1843,77682819079699906169593920),(1844,2576128482901765028581510140182532),(1845,175926223011885),(1846,633901773084911511241479135380),(1847,8523413693229088104591),(1848,1657384043010334737),(1849,9445881522747994398879),(1850,1148557008301310109),(1851,633901773822614611312606175319),(1852,626472620400485963268558086175),(1853,1477234008789229576),(1854,4685936913316963295240),(1855,6973306160709286502462),(1856,9408843892471176093750),(1857,9445872513898734010525),(1858,77378373745326615426228381),(1859,945862059296734858826667008094),(1860,9187527987482938081334),(1861,77380661434362019100475585),(1862,1148557007965921437),(1863,1153061709319626942),(1864,233653603672112),(1865,436900843653070865),(1866,1121502422502916148),(1867,131407076245671),(1868,1076487318427615404),(1869,8301904120267162320926),(1870,837764099362381959),(1871,77380587377136757714043040),(1872,1148557008704118973),(1873,77077581330138582339649705),(1874,8560329707621518287023),(1875,7121271975400583823526),(1876,557130448407167381873001463950),(1877,810742502202318983),(1878,77380661434351570652618924),(1879,9445881522747927412910),(1880,633902378470167534389137047582),(1881,5192928284426173528085037966876712),(1882,1040432681274671263),(1883,216195324518236177),(1884,9445872502353861918877),(1885,9445872513899338244253),(1886,77077249176143169047486504),(1887,5192923327529889708908190853595304),(1888,436900846270488596),(1889,9445872513899271258321),(1890,53332622516244),(1891,628943666177924521372056740014),(1892,13577375647635077586992),(1893,626467786025566765833172058181),(1894,14905446628856040955953),(1895,3578974621465344909317),(1896,9445872502354197463197),(1897,9408884439714383716527),(1898,53332152754196),(1899,9408961001455388909737),(1900,122113314269300151913152556),(1901,18790645777),(1902,138001461469350),(1903,11806740463766819176487),(1904,633902378470284630729235357816),(1905,633902378470208089879018397877),(1906,1000293939048493144324207673388),(1907,1842030526073356337),(1908,9334881263145949929620),(1909,124807321944247),(1910,1022608598670481767612419940439),(1911,1153060608063275196),(1912,631419546256495264877612728489),(1913,136354743648309),(1914,125359358738485),(1915,136901278040116),(1916,98964100350004),(1917,139653278580789),(1918,122106193731505510781788213)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2743080,get4 s2743080 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2743080 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x294277fc5f91049 0x9bc780c065030a 0x3b12782c8bf1e07 0x2e0c3f64f0789ca) (w 0x117476084db09ce 0x3c0445d4f039e06 0x3c141378f030ca6 0x16441bd4f019e0e)) (q (w 0x3e402d867b1dfa 0x1a8c37181070312 0x3bc29187590dfe 0x20742438831148e) (w 0x24020c4c45d1052 0x175c2688f058b2e 0x3a3c28485b11bb6 0x1f7c1b68b830c96))) (q (q (w 0x18243a9877901ea 0x31e426d8eb09e0f 0x6243298f070a46 0x3c04416882508ba) (w 0x31e624b88a88313 0x3c062fc8eb19176 0x20b4783c4971045 0x62476a88169e13)) (q (w 0x37f44e4806e8313 0x194c3f587cf1ce6 0x31e62fc8c789bfb 0x62477c81891e01) (w 0x3b56305878e8313 0x305a0c4c1891331 0x2a0c2a98999877a 0x1a7c0d4817d0e32)))) (q (q (q (w 0x14e408386bf14a2 0x62413780650af6 0x3c0623789d29df3 0x1bf4785cadd06f9) (w 0x391c35f86a10352 0x3be416d885f04de 0x248c2914ef986ee 0x248e2438831148e)) (q (w 0x3c3626084d11bb5 0x16941078f011bb5 0x194c78686251bee 0x248c3048ed303da) (w 0x3c240ed85b108ba 0x3be441688190af6 0x148a0c4c1890a72 0xd6c74749239c26))) (q (q (w 0x139466888be9c27 0x1a8c3ac852309b6 0x17e4032845d020e 0x2762769c9ab0e5e) (w 0x276626d84e509ce 0x3b4c032845d1866 0xb2c4354ed38312 0x2434303849710aa)) (q (w 0x31e477b4ef98c2e 0x33445234c799da6 0x224c3d54ed389b6 0x3d461987df00c2) (w 0x208c22e84871da6 0x206c1658661092e 0x13946bd4ed39032 0x117407a8c3309b6))))) (q (q (q (q (w 0x30ca6bdc57b1df2 0x11746bd891909ca 0x3be4769861700ca 0x2d1c6624d7b8af6) (w 0x30cc26d84e510c6 0xb2c032845d01ea 0x3be46bd86610c0e 0x6247698c790af6)) (q (w 0x32e626a8cb898f3 0x12626bdcea11221 0x3be628c8ed3890e 0x9ec4b64f0198f2) (w 0x30445544f09872e 0x3c243c38389039a 0x1a6448186631026 0x165c580438986b2))) (q (q (w 0x29442ef83a902fa 0x19413884611582 0x1e1c26d8ace9553 0x1fcc1ac8f090712) (w 0x35ec46c86631226 0x3d443a88b10992 0x1de438c8aa90f72 0x21d43318ef30d3e)) (q (w 0x211c72388b10992 0x31e442f8f01105a 0x13946ce41898312 0x2aa65ca81068713) (w 0x17cc4194ac180ca 0x18243c08900959f 0x6245608c768f03 0x2c062f988348313)))) (q (q (q (w 0x1caa608c5c50ca1 0x17cc4254c778bf2 0xe7e1cf89bc98f3 0xdf26cec1cd041d) (w 0x1644766c37b1d9a 0x1d407181469e03 0x3c4604d815a9e1f 0x10f405a4f138a02)) (q (w 0x155221ec09b02b6 0x3b7278ac5a50766 0xe5c314896d039a 0x17a47378ea89e2f) (w 0x3c5c19387871cb2 0x121c07a87e106b2 0xe6a78bc6630992 0x2d0a1cdc3950b26))) (q (q (w 0x190470f45938afe 0x39da78cc1c7059a 0x8041a74f1b8b26 0x122c39a88d88403) (w 0x1fcc1de85b11dc2 0x22ec07a8d0d1a8a 0x30121a7cf1b0b26 0x3bc43354c058982)) (q (w 0x3d43f98df30582 0x14e42be8e23038e 0x17e41a78f191176 0x340c0fb4ee18312) (w 0x3c542228d711c52 0x14e42be8d0d1a8a 0x17e407a88bb0fe6 0x5f40e384870b26)))))) (q (q (q (q (q (w 0x92c1074e298532 0x22ec29c8d748497 0x38a43118f190bf2 0x3b84179829902fa) (w 0x17e41a746238312 0xcc40af87c0869f 0xa345b3822f041e 0x2a419a87b90582)) (q (w 0xd3c179837f06f6 0x1fcc02884ad089e 0x3d408385210a46 0x71c78d859310ea) (w 0x2a478c84988153 0x25d435087550dee 0x62424386230dc2 0xb344be8e1e8153))) (q (q (w 0x2a4458834f8afe 0x211a054c189038e 0x6240e380a9069e 0x3c0477e8e6a8153) (w 0x1d6402d86ff0cf6 0xd3e22e85231866 0x17146e7462389ca 0x18a474084c11a92)) (q (w 0x218c304861700de 0x9ac2fc818c9aeb 0x1bfc33d837f0d62 0x148c619875900b6) (w 0x373a0c6c29908ba 0x171468984c109a2 0x182430b8d49161e 0x1b742eb4d4990c6)))) (q (q (q (w 0x29542d8845d031a 0x13443128d130b2e 0xbcc6a484db1d02 0x218c6ba86091ce6) (w 0x3e43f18623109e 0x213c0eb80f501de 0x636426885b1066 0xd3a311c4db13b9)) (q (w 0x3bc42d884f01f2 0x634329886309ca 0x217c4198855109a 0x164a054c1890152) (w 0x3964549418d8cbe 0x3bbc2f285731262 0x32a21a7c1c70c52 0x3ac429c8f151c4e))) (q (q (w 0x146414c85f902fa 0x63407a87f3119a 0x16c1358e688dbb 0x1bdc083837f06f6) (w 0x1b7437089750d42 0x3e4077888d1196 0x1ee40b388cd11b2 0x63407a87f31cae)) (q (w 0x13241a782f30dbb 0x1fcc466884710ea 0x3bca6a4c18d01ea 0x211c6a48d758afa) (w 0x71c4ab4d49831a 0x373e22c85d692af 0x140718df512ad 0x398c34f4e1f838e))))) (q (q (q (q (w 0x1ee476d827308c2 0x238455785971502 0xbfc3eb85e10bd2 0x340c10181a6955f) (w 0x24c455b83d31526 0x387c4478aaf0ae6 0x28c3eb816314be 0x132442381c705fe)) (q (w 0x1f0476340a3831a 0xb04789852f0bd2 0x2a040338df31c16 0x71c52f8e1f111e) (w 0x69e0b386550992 0x195424380a30db9 0x3bca051c18d108e 0x121c0d38a891c0e))) (q (q (w 0x211c32a8e570f72 0x63443a80a305e6 0x69e726869e8147 0x1b7676d806108c2) (w 0x1f72540c18d1ae9 0x2bcc0a3862b005a 0x2abe264816301c6 0x6344238a810145)) (q (w 0x2a0607a87f28147 0x28e0c68d490146 0x2a4051849710bd 0x19842c940a38312) (w 0x63624384990153 0x2a40c684cd1501 0x198471040a98592 0x2a442f818d85aa)))) (q (q (q (w 0x42051c1890146 0x1d32054c4c109a2 0x97c6284d499dda 0x20fa628c37f020e) (w 0x9ac2c84d758be2 0x13946a489dc9c3f 0x24042d28d749a93 0x14442848b1f09a2)) (q (w 0x1f846a4884b1706 0x71c2f9883d01ea 0x14e40cd894a9a93 0x3a8c711887c9c43) (w 0x1f8468085e9051a 0x17ec33585f301ea 0x6240518d49038e 0xe9c1d189309a93))) (q (q (w 0x107409a84849c53 0x24c412d88ff02a6 0x17a42f588f916ce 0xcbc4e48df31cb2) (w 0x23fe26481c702c6 0x31441468227041d 0xbcc47f8a891b4a 0x233426481c7069e)) (q (w 0xd3c2978ca8869f 0x1eb437f81670f82 0x35c42fe8edb0f1a 0x111429c88cd1c0e) (w 0x21f45ca8d451a1a 0x1f821a7c5f3090e 0x17cc1a7852f81ea 0x39d43c08eac869f))))))) (q (q (q (q (q (q (w 0x2c025b3c4c90caa 0x35240c480a3069e 0x9942dd8246869f 0xc0c6b4837c848f) (w 0xb046d2833505ee 0xc0c3664b018dfe 0x387c1bf4b9585ee 0x11642094d4986f6)) (q (w 0x373a209c59b0756 0x166e69483f10b36 0xc2617d83090d99 0x6241a7857d10f9) (w 0x17cc297434f8146 0x81a266c2c9099a 0x1cd44de42079d42 0x34346a283bd0b62))) (q (q (w 0x20f44ec884b10fa 0x81c26683770be6 0x6260518189069e 0x182432a850316a9) (w 0x35240ff8ddc840f 0xd3e33d81ff9e02 0x28e0518189159d 0x13bc38f84591089)) (q (w 0x19c6d941898912 0x16c4512848a899b 0x1324103448b8c72 0x28e07d80a2840f) (w 0x239a39ac0dd0ed9 0x84c1bf484581ba 0x35ea109c2fd0532 0x1476548e78992)))) (q (q (q (w 0xef42228a6107ce 0x14e42bd8a830ae6 0x37dc75f49bd9152 0x2b3e26a8e82944b) (w 0x10ec2358d2f0775 0x10fc2bc4b55882a 0x10545aa8a191832 0x105657c8537065e)) (q (w 0x12125aacde90f91 0x17842f1860b082a 0x14dc57c8ec30636 0x3453044158992) (w 0x1f1c5448e069a5f 0x1fcc2be88fe9a8b 0x14e465448ff90be 0x17cc47f4ca98afa))) (q (q (w 0x15cc2228d2e91ff 0x121450c83b30aea 0x14e42f1860d0c16 0x17cc4584d2f8afa) (w 0xcc414682c09ad3 0x3b743148625045e 0x240c4eb8edc9b9f 0x37a62f988ba93af)) (q (w 0x37dc6a28d2f0c51 0x35162be84c90a72 0x18a22ffc5ff1a19 0x14e46fb8d2f11fe) (w 0x37a46a2857d0992 0x32c31780d30bf2 0x23fe07a84870146 0x35a2686c5f30fad))))) (q (q (q (q (w 0x34c68648ff91fe 0xdfc13787de9a8b 0xbcc29b8b5502c6 0x39b25aac6291d86) (w 0x215c3f68a3502c6 0x1bfc5aa85e50bf2 0x2d5626485fd0f1a 0x272476185e51469)) (q (w 0x1fcc0b18af90a6e 0x28d62648b5510be 0x1fcc76882031d69 0x351451a85f310be) (w 0x13cc26d80d30196 0x78a5aac2db0146 0x1b140328d459b5a 0x17f4137878d0dfe))) (q (q (w 0x34c3e187d70f92 0xcbc75a88189ad3 0x2ea40c28db89b5b 0x213442b80f9020a) (w 0x2e9c2ac8dad1d6a 0x14b457c832f1206 0x369a296c0cb0992 0x1fb43f2826f030a)) (q (w 0x34c51a852d0fbe 0x1e3436287831ad2 0x3bcc07a80cb0bfa 0x3400783a08a5b) (w 0x2a0251ac3b90766 0x217c76882031d6a 0x14b66b4852d0be6 0x306400783a50909)))) (q (q (q (w 0x14b257cc00d0012 0x126405182db16aa 0x14b677c848711fe 0x275c314832f1d69) (w 0xef469b893091ff 0x2d561f583e90752 0x255c1f383a91a6d 0xfc41b98035078a)) (q (w 0x255e2438b5508b2 0x33c06a80f9069d 0x341c1dd87dc869f 0x2abc57981470106) (w 0x20e0b189c9156a 0xeee6fa8e6f02b5 0x32a2557c6ff069d 0x18bc0b18ef30a56))) (q (q (w 0x217c54080d30fae 0x18bc33580a30be6 0x73c0274af38a5a 0xe8403683d3013e) (w 0x1214040807b146a 0x178c3058147108a 0x2b9c3fc89c9156a 0x20457380828103)) (q (w 0x27e295808182c6 0x1f5c26480cb1502 0xb6c2f9885f01a6 0x14b4317866b15e6) (w 0x146424c452d8146 0x2ad60b7839a8ff3 0x354c4758dd71e11 0x1262475c327028e)))))) (q (q (q (q (q (w 0x178c24288eb02de 0xc9c26a8cb90c52 0x121c2f9885f0fae 0x14b405180d30196) (w 0x2d5638183b095e7 0x14b457986630931 0x104c41f452d890e 0x1c8c6548129024e)) (q (w 0x1bbc50481671a92 0x18bc03080550f5a 0x34406688371086 0x20fc60383e6824f) (w 0x255c2be84891a7a 0x32c26d84ef024e 0x34406688371086 0x16ac6f9412793fe))) (q (q (w 0x17fc3c786251b9e 0x23b421a812713ae 0x1e343c1878b0dfe 0x3d43f081c70bfa) (w 0x104e3e284c9106a 0x1b141be8adf14e1 0x17f4137878d0dfe 0x28c20982db102e)) (q (w 0x14b441a88471066 0x58c65484148827 0x12142f58e58882b 0x275c0418625083a) (w 0x105426d8e090bfe 0x71c2fe878311da 0x29c220ac4c90c5e 0x136c36288ff0352)))) (q (q (q (w 0x204137878d0f06 0x105416d88170bfa 0x1f8441980a30196 0x1324423883501ea) (w 0x20f2040c4130a5a 0x14b404084139df2 0x35242dd8b948103 0x34f437784158b36)) (q (w 0x49c2ff883f01f2 0x23b448184350ef2 0x1e0c3c587890dfe 0x20dc42185fd0f1a) (w 0x34426480f50fc2 0x17fe07c86ee824f 0xdfc1be83030b22 0x17f4137878d0dfe))) (q (q (w 0x20dc4218127102e 0x20c1b483ba824f 0x71c0b184c91952 0x18bc243852b0196) (w 0x49c3e280f50fc2 0x20c16d809e8107 0x19ac26481270f8a 0x20cc31780a30196)) (q (w 0x211c41a80f50fc2 0x3c5a040c0810a5a 0x20e07a87e102d2 0x20c41e89d91455) (w 0x2041bb88471066 0x23ac3ee40818a5a 0x198c0b785950c52 0x2ad2041c4d5064e))))) (q (q (q (q (w 0x20204fc3270cc6 0x3c645a1408181f6 0x276c37e41278afe 0x21541a784e502df) (w 0x49c427885b109a 0x2040518497031a 0x6a40c289bc8777 0x26cc4118a7103c6)) (q (w 0x4141a786f9133e 0x21fc04080a3090e 0x21ac411826f115a 0x14b61dd8081092e) (w 0x207440d816f069d 0x2abc3ac416f89ca 0x11744d08523073a 0x240c5d3810509ca))) (q (q (w 0x15ec436434f89ca 0x34dc62e81851326 0x26843ac83a90d8a 0x135422e86b50a46) (w 0xd3c43287c90ce6 0x34c065855902de 0x240c5d380cf01aa 0x5be08280f909ca)) (q (w 0x5bc1a7c4e512b1 0x14b41dd80810146 0x14b60c28c5c82df 0x12143da83a91541) (w 0xe6c2cb85e302d6 0xc9c26a8cb90c52 0x21543e788230596 0x367a2cac4970cc2)))) (q (q (q (w 0x121431485eb064a 0x1f0c29687d091d7 0x26841d488eb09aa 0xb2c30383890af6) (w 0x1d6436286610ab2 0x3a1a1c4c4e50a46 0x135429686291d12 0xe243e388191b6e)) (q (w 0x117429187590d8a 0x139433083770ab2 0x3e408286730d6a 0x3544768903073e) (w 0x32c0698595019e 0x34c0658595069e 0xeec051808102de 0x7c6b6416f81f6))) (q (q (w 0x3e40938bb7102e 0x11742918751133e 0x125c41e84e5106e 0xc0c17b8ee4869f) (w 0x29c21c4cd4904de 0xafc3d681a904e2 0x198416583591126 0x1bbc40b8389106a)) (q (w 0x3d407c81270fc2 0x148c3ac86ff0d8a 0x139441b884308ba 0x27ac24b883d069e) (w 0x2060b780810146 0x1efa0b7c33b17b5 0xd3e3ed87cf119a 0x12642f98b6711b1)))))))) (q (q (q (q (q (q (q (w 0x34c04084871a1a 0xcd43e5439f8146 0xbcc2e3864b0777 0x18246778e750caa) (w 0x217c3e3886310aa 0x28c0698081073e 0x1f245b38878873f 0x2041cf884d10d6)) (q (w 0x1f3a1cfc0a301a6 0x218a296c7db11ce 0x14b464488b50106 0xd3e1a787c68107) (w 0x2040658083073d 0x20e07d80a301a6 0xe7e3048e73159d 0x2b3a296c24514c9))) (q (q (w 0x182426a87811d5a 0x239e2e28a348b2b 0x78a041cef90105 0x3ec52e4297852e) (w 0x1bfc3628d4491d7 0x2874244852291ff 0x9bc47f871d0eb2 0xe6a4abc06508ba)) (q (w 0x21e419381610596 0x49c41889571232 0x135424b88b50c2e 0x28c04180d30fb6) (w 0x27e40408a570102 0x3a843e449938102 0x1f0c008895700de 0x3a3c284859501a6)))) (q (q (q (w 0x5241b68b831bfa 0x194c2c9849701a6 0x26f607a87be8b27 0x194c2c980d30b2a) (w 0x17142888d048b27 0x34c07d87c693af 0xe7e2c98653073e 0x14524ecc0fb10a9)) (q (w 0x2b3a4edc3f307ee 0x18243298c8b0b8e 0x207c4ec89db0f1e 0x135464486290636) (w 0x194c2c9839f137a 0x121c24b89930c12 0x20e04180a301a6 0x20442582070825))) (q (q (w 0x317c4f140a38106 0x134458f42078bfa 0x20c051852e8637 0xe7e2d88a328147) (w 0x165c5818a5509b6 0x185c48487811a26 0x104e22e884b0c12 0x104c18dc4c10635)) (q (w 0x194c2fd89d71ce6 0x20f4040852f1096 0x20604180a3092e 0x379a051c21b0ecd) (w 0x2cfc5ce421b82be 0x280a209cd390a46 0x15e1e28057007e 0x256a2c9c01f1d9d))))) (q (q (q (q (w 0x9bc49a4993896e 0x276c40f493588ba 0x9bc13987aa937b 0x15e4226804e94bb) (w 0xef426643d387a6 0x18ac7378e2a94cb 0xb0476e828d1d52 0x25e47574aaf8a72)) (q (w 0x1c4a55ac3610592 0x368c3a64adf9b46 0x2c0e6d1869895e7 0x22da5b3c5eb0571) (w 0x17c43f64b9d8be2 0x2ea603087b8974f 0xafa5edc46f0bd9 0xb546954c078596))) (q (q (w 0x95460388ea9833 0x37642608d7b1d5e 0x182428c84871b16 0x1fec07f8a68980f) (w 0xd6c3fd872f180e 0x8141b84a69980e 0xdb414943718406 0x3ec397436786ce)) (q (w 0x301e07d88588e5f 0xb2c4be8d7b0b09 0x3a4242472f8e5e 0x3c004800d074a) (w 0xa4a62ec5a5146a 0x32a62f684850182 0x63455a8733180d 0x32244808c5d0e5e)))) (q (q (q (w 0x331428484db1d1e 0x18241b08d8b0b62 0x1cce5c78f0c8e5f 0x1ccc0c68c0f1ba5) (w 0x1d643a686a3130a 0x2a4069845d0a3e 0x322439784ad09a2 0x331428484db1d1e)) (q (w 0x18241b08d8b0b62 0x147e165892a8153 0x1bc3c3825513d6 0x3a3c28480a9163e) (w 0x18241b08cc51b16 0x18241b78d128153 0x1cce2fc88b68e5f 0xf0c0d3c1a7020d))) (q (q (w 0x1b6e36d8106956b 0x32ea5c7c2ff01a6 0x11fc2ab4cb989aa 0x179458486269977) (w 0x12046618cef855e 0xc841688b1109a2 0x34360d88aec9a0f 0x32d26a2c5f11049)) (q (w 0x25943964cb586be 0x247c43e4d539be6 0x3ec6e24d698992 0x13dc1bb862f0be6) (w 0x322467c8dad98ba 0x32d26dbc4c9123e 0x13244a287870b96 0x247c6d68d688b97)))))) (q (q (q (q (q (w 0x32d62648cf91912 0x258c0cc85e5054d 0x300267cc321059e 0xb0c6b54c0181ea) (w 0x20442fc883c9ad3 0x2e3e0c28b8e9b5b 0x56a6dccb2713b1 0x2e546a64dc58096)) (q (w 0x115c25b85249a9b 0x986130837c9bb3 0x1f1a6a6cd4d067a 0x9826f3c7db1706) (w 0xd843ef4261868a 0x37d62fd8ed29bd3 0x12626fec7fb1d1d 0x9bc5e94e078bf6))) (q (q (w 0x9bc1798bd29c13 0xdec1358dca9c3f 0x540954e2b86fe 0x1aa435180d1020e) (w 0x1b4e36984bc802b 0x2c1a726c5191be9 0x373202ec05d075e 0x16469e4dcd89aa)) (q (w 0x2c8602c8b209cc7 0x2eca185c0590615 0xcb455c4bb39206 0x212a55cc4d501ca) (w 0x39a60be818517ba 0x39b6181826706fd 0x15542ab85390b0d 0x78c1d4859702fa)))) (q (q (q (w 0x9c40318ac90bbe 0x39d633787029593 0x311a740c5f31081 0x12dc5d04e83850e) (w 0x148425884549d0f 0xcf47244e898a46 0x1c7c750ce2b172a 0x163460788c09d53)) (q (w 0x38ae5ca8e2a9d5b 0xec2397c72f0c9d 0x661f483e30032 0x1f9262fcc5f0bf9) (w 0x3aa2758c7e319a2 0x10443694ebf9bb2 0x2b8c2eb4ec38bae 0x1d54761852495c7))) (q (q (w 0x3b0e3c487790f16 0xb141958c5b1361 0xb145dc4c5b850e 0x3b3e20188629d97) (w 0x2e7a768cdf312c9 0x39410d4ee18332 0x23f42f64ee589aa 0x182475183190512)) (q (w 0x7145de8ee891fb 0x2ef669882c5037e 0x3332776c3410f95 0x11f42f64ef19c9a) (w 0x28b61e18a2c9e03 0x5ba789c0cb1581 0x41c3e5837f0dde 0x17f43c686a30dfe))))) (q (q (q (q (w 0x3c5e33d8b9482df 0x10bc4d4837311a1 0x2bb47568c23075e 0x39d21e5c4090796) (w 0x1f4459083b101f2 0x28b45d884090796 0x32dc1e1806501de 0x26143c686c50d46)) (q (w 0x1e2c4ff87831206 0x3a6c40d43cb8bfa 0x23464c28c0e885f 0x36da576ce4f1061) (w 0x16cc4684db78b96 0x39d62fe878311a3 0x30026dbcdb718f2 0x39346db80fb1cea))) (q (q (w 0x30066fa887d1d02 0x198c6de8e7510dd 0x37d47268c011b6f 0xb0c07d8b609803) (w 0x37d426483211622 0x1f7c19a81589d03 0x28431a84db085e 0x2d5c2d9873101ea)) (q (w 0x13244188ddb18fe 0x169c06f81211e26 0x259c74088dd0b4a 0x2ac4305860d123e) (w 0x17f43c189030642 0x37d460084c919b6 0x21646eb8b6a8143 0x2845ce85a701f6)))) (q (q (q (w 0x30046fa83211562 0x16c44938d108143 0x34346078879109a 0x17f43c189851c9e) (w 0x1324050881b10de 0x39346db8c011bea 0x17c46da40a19bea 0xf2e1e580fb01ea)) (q (w 0x393443e89671a8a 0x3d46f7442f8142 0x2614576861701f6 0x60c50a49278f06) (w 0x29c40f18d890366 0x3d4204826f1cea 0x3ec0328a2d1762 0xf0c0778927196e))) (q (q (w 0x1b1429e8e4d0c2e 0x17f43c589ff0f1a 0x30066fa80a1085e 0x1c226a2caad1289) (w 0x2c841d88db59a7a 0x78c69480a29b6f 0x9bc22985b315c2 0x3d42048db7069e)) (q (w 0x3ec0328a2d1762 0x27fc3bc8927196e 0x1e2435186c51206 0x17f43c687830f16) (w 0x14f472686170786 0x37d42178c0112ce 0x25dc41840a38142 0xf2c73481e2885f))))))) (q (q (q (q (q (q (w 0x39342fd88bf00ca 0x9bc3c686c506ee 0x1e0c4c2842f0142 0x28c32a83c30bfa) (w 0x1e0c4c28e4f1bea 0x261457643cb8bfa 0x6cc0108a14885f 0x2ec453881e308b2)) (q (w 0x3bc0328a2d124f 0x1b1429e826f0786 0x17f43c589ff0f1a 0x17f43c1842f196e) (w 0x37d405183cb0caa 0x6245ca40a38142 0xf2e0518b9c8313 0x10be13784c91a89))) (q (q (w 0x28566e48c651ad9 0xb6c07d8f0b10b1 0xb6e413826f06ee 0x370c576c6ef1729) (w 0x36dc560837f04c2 0x116416d8bdd0fa6 0x78c0d4817d142a 0x10bc464806514e2)) (q (w 0x27fc3bc83cb0a7a 0x1e2437f86a30d8a 0x9bc2fe878d0f16 0x28c41388871182) (w 0x161c6fa80a106ee 0x11bc51c40a18bf6 0x25e406f8ee88147 0xb1469889650ed6)))) (q (q (q (w 0xf2e1b48dec85b7 0x16c5fe42db85b6 0xf0c0778658885f 0x2ef41e582be8cb3) (w 0x215c2f9883f166a 0x3d407d85f10fda 0x32d21e5c0a103ae 0x198c67c45cb8b96)) (q (w 0x1fb662d8df08ed7 0x3ec3f582db10a9 0x39342f9883d01ea 0x172c3b5884a85b7) (w 0x1fb450345cb8992 0x36f42e5883510f2 0xf2c2f982db1c9a 0x108c57b45cb8142))) (q (q (w 0x108e3b588330e62 0x37c1958d530fc9 0x34c46f882c509e6 0x20d44268731195a) (w 0xb6c26480fb0846 0x2841e585cb0be6 0x19cc3778a6c8847 0xdf22e5c6b50d72)) (q (w 0x172c0db8265047a 0x218a0dbc6a30dfe 0xd3e1a78ecb1b62 0xbcc1bd83351c09) (w 0x1cba3f6cdf1058a 0x6dc32a8503153a 0x1fb4427886311d6 0x3d46c480f9069e))))) (q (q (q (q (w 0x185c1e180ef01f6 0xb6c26481d71c9a 0x1e0c4c2878d0dfe 0x1e0c2f988d10bfa) (w 0x108c05083cb0bfa 0x6447688756836f 0x26c47748d5701be 0x216469882c51bfe)) (q (w 0x1fbc2f9884101f6 0x2860db80a101ea 0x1f2a0dbc2711a69 0x5ba16dc33b05ee) (w 0x39643ef416f81f2 0x16b420d8484869f 0x336a1e5c22b0bc6 0x198c1908ba514fa))) (q (q (w 0x2bbc5ab441b8992 0x39644d8865d0847 0x28430b80f50fca 0x16b614382950992) (w 0x19761438e591361 0x2dc05980431475 0x6dc0f187b104be 0x19745bf817d0056)) (q (w 0x14c429a80f50fca 0x206c42680650b5a 0x21f405085fb0836 0x3bc42fe878d0d8a) (w 0x2b0440c402b81f6 0x206a021cd6b0586 0x32c02180b39582 0x21f426480fb0056)))) (q (q (q (w 0x9bc6d3402b9de2 0x20c432a8ee28087 0x2e240f145ad9032 0x16b41378065155a) (w 0x21f426480a10bf6 0x17f43c686c50dfe 0x3ec01583771de2 0x108e4d884228b5b)) (q (w 0x19763778a6d0cf5 0x35245ca83451c91 0x1f0c07c80ef0cba 0x17ec41487df11aa) (w 0x1f42397c0f506ee 0x364c032816f0be2 0xbcc2fe87890ef2 0x1b14021416f865a))) (q (q (w 0x2dfc0be85fd0f1a 0x17ec2d6872f02de 0x1e3435186ff10fa 0xddc4418ef10bfa) (w 0x73c580416f8056 0x3bc40c865d050e 0x31fc3e1803501f6 0x16b607286a31052)) (q (w 0xac0b780cb1582 0x1e3443e80a11106 0x4f410f402b8bfa 0x3bc40508e4d102a) (w 0x5be5b2802b10fa 0x37e2397c2c51b41 0x26c439788630caa 0xeec19583191432)))))) (q (q (q (q (q (w 0x222c43147ed85e6 0x197240ac7ed128a 0x285607c88d581de 0x213c42d87c71a92) (w 0x28e41dd872e9473 0xcac18c832d1432 0x1e3435186ff05e6 0x222c5b043bb8bfa)) (q (w 0x28407d88150776 0xac43e8ef10992 0x380c43143bb82de 0x1cba3f6c7ed128a) (w 0x23545ca472f838e 0x1f1c51c8035102b 0x1cbc427885b0e96 0x1b32397c335068a))) (q (q (w 0x213c42d888b8cba 0x3bc18182651c06 0xb6c3e5837d01f2 0x17f43c686a30dfe) (w 0xb6c70187c685b7 0x39407d87ed0e5e 0x1a8c1dd80df01ce 0x2842fe878d0dfe)) (q (w 0xac43e8ef10992 0x204050402b82de 0x18ac2a682ac82df 0x3d472c87e48777) (w 0x26c442682870a9b 0xac26488dd0642 0x37d40b780fb0142 0x2842a689b08e5f)))) (q (q (q (w 0x59c557454d850e 0x49407a87e51be6 0x396477247ed890e 0x1fb43e480f50fca) (w 0x6dc0ef87b10352 0x1534156817d033a 0xa1c2fe878d0d8a 0x198c40d884d00ca)) (q (w 0x37d40b784c90e5e 0x153607d80a10056 0xb0c15d83570845 0x206c40c8287173e) (w 0x2ca211c0cb1582 0x153406584230cc6 0x3ec6fa816f0992 0xa1c0e68da48167))) (q (q (w 0x17f43c686ff1032 0x108c678878c8847 0x2cc05085fd02de 0x5bc4d882f301f6) (w 0x15360cf8d9a8847 0x206407a8287069d 0x293c5e783a4869f 0x1f7c306836313a6)) (q (w 0xd3c07a8287041e 0x28401585391032 0x17f43c686c50086 0x2dfc0be819d033e) (w 0x5bc2fd80fb0846 0xd3e01580b306ee 0x17f43c6881d0b59 0x5bc1a780cb1582))))) (q (q (q (q (w 0x7da059c0a10166 0x2adc47c834f849e 0x1cb4211ca19041e 0x281a2d6c28b0512) (w 0x16b4780876b195a 0x378c7118e211336 0x66478a84c90ed6 0x2cc0b7857d0a72)) (q (w 0x16b6050802b1bea 0x1a8c62885ff1a91 0x218c2fe878d0dfe 0x286407d87c710b6) (w 0x388c1798319065a 0x213c0cc85390afa 0xa2421183a08bff 0x17fc1dd44238516))) (q (q (w 0x13242438cad1a5e 0x37d42a888fd0b5a 0x5bc0cc8de30846 0x2cc2be8e211c46) (w 0xeee050802b0a72 0x108c2a8861f0bd9 0x15f471181991bc6 0x205462844238a72)) (q (w 0x1e341a286ff0d46 0x216c43185fd05b6 0x37c442780fb0f8e 0xe8401a81c90846) (w 0x32c06f80e508fa 0x388c71088fd0776 0x14e40cc85511bc6 0xac059816f0afa)))) (q (q (q (w 0x1cc2015c5ad0142 0x185c49488c51cce 0x1394398886e8143 0x28448586610167) (w 0x20c2050c6171252 0x208c4138a470e62 0x1614303416f890e 0x29a21ddc2cb05b7)) (q (w 0x28476989ab0152 0xeec42a40a98056 0x28405488b110d6 0x3bca054c0fb0056) (w 0x100c43c44238056 0x161476786070596 0x3ec01580a10846 0x2162054cef50152))) (q (q (w 0x2a4462886f0776 0x2a607d802b0142 0x211c41a8e9505b5 0xac05080fb0152) (w 0xb6e4c286588153 0x148c02a805b0e9a 0x3acc1ddc3c3134a 0x108e40e881908ba)) (q (w 0x108c2d6c9571481 0x255c78144238786 0x2a4211882710b2 0x13546d6442381f6) (w 0x21540328b8f0f9e 0x108c45488231162 0x108e07d80a90056 0x16b22ffc6790da9))))))))) (q (q (q (q (q (q (q (q (w 0x5bc39986598786 0x393c3ae81e28dab 0x1b5477a472f84de 0x20b2211c0a90846) (w 0x16b40b746d58b5a 0xac1e186d50ca6 0x1b5639984230152 0x194329872f1169)) (q (w 0x22a441188b1030a 0xac21186d51156 0x194c5c140a98152 0x100c4d2884b09b6) (w 0x19407a87e108ba 0x20f440b88031066 0x3ec05488471082 0x125c77940a98056))) (q (q (w 0x211a211c0a90056 0xac0548423092e 0x269473b885e8153 0x20b422e806501f6) (w 0x108e1e1802b1162 0x164c27184dd1d0d 0x29040d989a51346 0x1f1c1378a0308ba)) (q (w 0x3ec426885510b6 0x110c42786e500ca 0x259c2c284231a0e 0x108e1e180a90c2e) (w 0x7741f1853f1b91 0x261436289ff0ee6 0x6c468687650ec6 0x77642f826f0786)))) (q (q (q (w 0x1fcc501836d17b1 0x77414380f500ca 0x22ec416866b08ba 0xddc1e180a91162) (w 0x77601584230142 0x3444d181b31d0d 0x1f6c22e8a411406 0x138c26e889511a6)) (q (w 0xf0c032861709ca 0x3b3c1638bb914e6 0x1b561e180fb00ca 0x27fc130818906fd) (w 0x1d943b187cf0dfe 0x393c3988c9d1772 0x215445a82c704de 0x1b5443f88ad1152))) (q (q (w 0x194c0b7806501f6 0xac21180a103ba 0x110c603416f8152 0xac46280a90b0a) (w 0xa1c4e3418982de 0x216449a80cb058e 0x139422e80fb1d82 0x62405086531192)) (q (w 0x5bc46288ab104e 0x385a050c0a90056 0x256a0b7cc330196 0x18c460741898676) (w 0x1c4c37f898506fa 0x233454041dd8e3a 0x2ec40b38cf48847 0x136c0ee87f30f72))))) (q (q (q (q (w 0x236439880f51932 0x35a443a826f0846 0x23141e180fb10be 0x284264802b105a) (w 0x2a605084970152 0x167438f85910c69 0x1764694845908a6 0x1d843b9879f19a6)) (q (w 0x9bc2d98e4f130a 0x20b4462887511b2 0x195444688cb1176 0x284054865f0cc6) (w 0x12c425040a18056 0x372450483f90216 0x1de4364805700ba 0x16ec18182f7133e))) (q (q (w 0x24d43a687510ea6 0x139422e85231246 0x248a02bc26f1536 0x192c58785b109b6) (w 0x14fc0f140a98c12 0x11741378b071b92 0x1c6436088bf0217 0x1b0408541dd8ef2)) (q (w 0x25ba085c7790e32 0x9bc08580a90df6 0x3ec42b886308ba 0x12b458840a980ca) (w 0x1d4c1bf89e305e6 0x2c9c0ee44a18df6 0x2a4163826f0942 0x1f7a054c08100ca)))) (q (q (q (w 0x77678689d701fe 0xc644de8e7316ad 0x7743c0878f0c52 0x20c459386091032) (w 0x2041bb84870152 0x22d2054c0a11da6 0x3b4c04080a91b72 0x259c04040a98142)) (q (w 0x128604080a083bb 0x16c33d83730829 0x2064163816f00aa 0x10d43bc80ef01f6) (w 0x1d343a986ff1206 0x1f0c22e85230eb2 0x18bc4148825103a 0x139449a441589ca))) (q (q (w 0x1204677453f882a 0x1b565888b6f09a2 0x77436a82f30a7d 0x15c3e3453f8142) (w 0x213c07d885710b6 0x14fc163841500af 0x3b4c0ee80a90942 0x2b644d840a98142)) (q (w 0x21540eec2c70daa 0x3b4c054808101f6 0xcd415d40a98142 0x21541638287184e) (w 0x9bc040806501f6 0x105676980a11046 0x27e229fc6770101 0xd0440c405780ae)))))) (q (q (q (q (q (w 0x180c5dc46d59062 0x14fc02b86d48e5f 0x1b9229fc0a1066a 0x9bc613405780ae) (w 0x99478b46d580ca 0x1bfc1be837b01de 0x148c02a805b0eb2 0x1f0c523845d02de)) (q (w 0x121c36a8829103a 0x14fc02b8287058e 0x194c05080810e5e 0x15e76980a9082a) (w 0x3ec19a86771099 0xebc4818c8f162e 0x32744d0874d0756 0x117404080650a46))) (q (q (w 0x2194436887109ca 0x185c33089191036 0x2a602b8ed30142 0x20468381dd140d) (w 0x28476980a900ae 0x21ac68380808153 0x3b4c02b80a91216 0x2a624b80578142)) (q (w 0xb0c0b7c0fb10bd 0x776015808110ea 0x73c72c83d31d8d 0xddc07a82d90fe6) (w 0x25147778ab703ba 0x39c151829d111e 0x204264848701be 0xf2c5bf41dd8056)))) (q (q (q (w 0x106c2648ab10c52 0x3e42e581bc853b 0x1be44d9869d14e2 0x1b641bf8235019a) (w 0xac414e82f31362 0x106c43a82d904de 0x223402b855903ba 0x259c3eb882d0b12)) (q (w 0x2a401580a10102 0x3ec75a885e837b 0x2c4419580f50fe6 0x13240508081037a) (w 0x6f6054802b00ae 0x1fca0eec02b02dd 0xa1c4d880f51cb2 0x1bf476f8a70853b))) (q (q (w 0x9bc34f86a10d82 0xdf431883888797 0x240c37d877f0b36 0x78c35e86c10d8a) (w 0x34f45bf86ef02fa 0x391c59080cb01f2 0x232c446829d0796 0x1940ee8287193a)) (q (w 0xac416887504de 0x58c54041dd8102 0x22ec0ee87d71572 0x198c015865511b2) (w 0x20402b80a9037a 0xd2431b40a18142 0x15bc22285cc837b 0x178c76e848f04aa))))) (q (q (q (q (w 0x2db20eec64d0c9e 0x1904303429d88ba 0x227a1c4c57f059a 0x39c56943d38926) (w 0x106e248889e882b 0x309403785491611 0x14fe2218ad71492 0x18de35188ff020d)) (q (w 0x17f43c487790539 0x106c45683d31196 0x106e1658b3687a7 0x20ea320c26f1529) (w 0x124c45246d58926 0x1d762cc85d88e67 0x1dae1a581b5193d 0x21a23f6ce330bb5))) (q (q (w 0x30c41f448158056 0x23763c589ff11ab 0x124447cc5f31075 0x12fc305896b0056) (w 0x242e164897891fb 0x11aa4a2c02b11f1 0x56a4b5c3f707fa 0x25ac04c87cb066a)) (q (w 0x12fc31482f30a6e 0x9cc1bf496b8c16 0x17f43c686ff12df 0xbcc4b581670f66) (w 0x182c25f86291362 0xd1c62388a692d7 0x121460985430f96 0x47400380df018a)))) (q (q (q (w 0x11bc255896b0fd2 0x189417983190056 0x251466d88150c52 0x124447e84bf0c16) (w 0x13602682c0818b 0x3a7a08ec3250c59 0x370247ec0990502 0x9c435f44f789ee)) (q (w 0x17cc24b88a2928b 0x12fc4b1896b9076 0x25e6331860b0922 0x5a407a84970fe5) (w 0x266e4bc802b12f2 0xe643dc825f15b5 0x23640328dd71026 0x26863318497118a))) (q (q (w 0x1fcc23588fd02b5 0x1cc426d8e790a6e 0xb2c1c088c511b2 0x13dc1fb83fd1342) (w 0x18a419283151336 0x182c25f89630102 0x20b2235c9790cc6 0x11ac3318497101a)) (q (w 0x11ae4bc802b1336 0x128440682c31519 0x12fe331880d0943 0xc840ce8dd70729) (w 0x56a27bcb9f0586 0x39e429b87f30882 0x231446c873109b6 0x31746eb8e13092e))))))) (q (q (q (q (q (q (w 0x32e43148625064a 0x13dc040802b0992 0x11ae331846b097e 0x2a8c51282cb0b0d) (w 0x178440687870c3e 0x132433184f70bca 0x1ee412f8c98897f 0x23646eb8f09072e)) (q (w 0x18b424b85a7118a 0x182401584c9097e 0x11ac33184f70102 0x11ae331880d0942) (w 0x14641bb80f51225 0x11ae23584970056 0xa14250ca0b0571 0x198c0ce8dd70726))) (q (q (w 0x204c5cf82870642 0x13246b544bf8586 0x226a25fc2c3097e 0x124445144f78bf2) (w 0x12fc248896a8a6f 0x3b8447c44bf88d6 0x12fc23585370922 0x17c445144bf892e)) (q (w 0x11ac44d8497101b 0x15e2235c491097e 0x15e225fc5391b3a 0x130c05148138bce) (w 0x17141e785708147 0x23f614382c091f3 0x19aa323c6470b9d 0x25ae316862b0c12)))) (q (q (q (w 0xbc24bcc1710169 0x252a178c60d062a 0xfc24cdc19f1586 0x8dc15a49a1895e) (w 0x271e2f78736937b 0x3124ebc4611591 0x1da42d140c589f2 0x15ec2a944f98d9e)) (q (w 0x1dbc12c8d428b47 0x175a3b4c203039a 0x2a3c1ca476f9b56 0x41c06589969417) (w 0x28960248820932f 0xac41d4a399076 0x29a62fb876c9477 0x3aba536c5f90ed9))) (q (q (w 0x10347064a738ca6 0x2a3618387ca94fb 0x5ea54ac5a50aa9 0x5ee0ad8447089a) (w 0x123a54ec45d1001 0x10ec1ed4aa387b6 0x240c56e88fa955b 0x193c657866c955f)) (q (w 0x2b2660d85909573 0x9d2577cb7512b5 0xd2431a45ff8bfe 0x2c061378a5095ef) (w 0xe941d18b0d1455 0xfd41fd84911a96 0x124c3bd4b098802 0x10041fa83fb1612))))) (q (q (q (q (w 0x2c462bf8e289613 0x15d42b882550b9d 0x1c863908746966b 0xb2c6e085e50575) (w 0x30d4242474786b6 0x271a5b2c4ad0972 0x1d2a4e3c88f0056 0x1d245888b6d81f6)) (q (w 0x10041fa83fb1612 0x26b62c089ac9623 0xfec58480fb0e91 0x2f025b7c40107ea) (w 0x268c02885f50cfe 0x311c39b8b6508ba 0xf0c1d384030e7e 0xe841d28b110eae))) (q (q (w 0xfd41fd8b090e92 0x2dbc3a582870802 0x19fc24b8d4a8cff 0x19fe20083f507f6) (w 0x15ec39580a1187d 0x19fc1d183a71882 0xfd41fd8b090e92 0x12fc0d14b118802)) (q (w 0x2d4c51e820915aa 0xb1c0088c351a1e 0x26542424011850e 0x185c5b284d913c6) (w 0x15ec59a44d9824a 0x1cda4cac0a11d06 0x2c44008899509b2 0x1ca403283a3074e)))) (q (q (q (w 0x1d241d083a50cfe 0xfec24b8d4b1612 0x278a008c40107ea 0x2e6c3a9873716ca) (w 0xfa439f874b0e32 0x1d5c1e1840301f6 0x125c6a5845d0022 0x1d241d283a100ca)) (q (w 0x10041fa83fb1612 0x29a4008c67f0e52 0x1cac0088a6c89b3 0xe841fa8617135a) (w 0x12b446f472b874e 0x310c69584db0f1e 0x100c39f86090ca6 0x2043ab84971a96))) (q (q (w 0xfec58487490022 0x2db23a5c40107ea 0x1cac39b874b059a 0xfd41fd8b090e92) (w 0x15ec63b472b8802 0x1cfc2018757166a 0x443b683a3074e 0x125c6a58b090e92)) (q (w 0x1cfe20083f507f6 0xa4c28f85ad0e59 0x29cc52a820904aa 0x310c1e1851506ce) (w 0x371c2f6857b0eae 0x1cdc05086090ca6 0x125c6a5873f09b2 0x443b6872b0e52)))))) (q (q (q (q (q (w 0x1d241d283a1074e 0x10041fa83fb1612 0x15c40e385888023 0x444e343678af2) (w 0xfec1fa8b090e92 0x12a400740118802 0x100629c83cf0bda 0x2dfa26cc971020d)) (q (w 0x67c2a682c319be 0x14e4656828715a6 0xa8414f85548e53 0x178c2378e60853f) (w 0xa941508c05090a 0x11c417742a58102 0x28d4152472b8cfa 0x182c10784bf0b92))) (q (q (w 0x1324335472d8c1a 0xa9431586270b8a 0x15e42ba854b0a92 0x1cb4527888f039e) (w 0xa840ce819f0a72 0x23f2150c19905b2 0x73c54082a59be6 0x2f6a2a4c19f111e)) (q (w 0x35bc0c7472d8c1e 0x19bc33d86ad0d72 0xfc00e80fb01de 0x19453881e3020e) (w 0x1e4c595401d84de 0x38aa39fc3070c36 0x1e4e076874b8cba 0xb6e02d805505b5)))) (q (q (q (w 0x1a244318e5314ad 0x254246fc493114e 0x64446f495180ce 0x312246fc8d91096) (w 0x29646f9819d00ae 0x125c07d88630cee 0x149202bc493114e 0x115e22b8995896a)) (q (w 0x236442588df00ad 0x1f6c26a89e680af 0x255e4ab8b0091bf 0x31ec46483c31481) (w 0x120c0d281a10456 0x22d414a80cb005e 0x20c424988a7092e 0x21e44ab88b4834b))) (q (q (w 0x124c453849700ca 0x2b24abc83102fa 0x7a2220c0b70882 0x237c4d6c06501a6) (w 0x20c424b88b5095a 0x295c20d886291bf 0x229c24285eb01f6 0x58452b49c78926)) (q (w 0xc41138229028e 0xc624988a7138e 0x1f6a4e3c4b91359 0xa5446d89c70062) (w 0x69424b88b51062 0x1ef2018c8df12ae 0x1c7444986c5036e 0x295c4318a1b0596))))) (q (q (q (q (w 0x20446480fb0786 0x1944ab80310cc2 0x125c45a8493114e 0x20c414a88d902fa) (w 0x6961378afc8063 0x237e4f48e0f1d09 0x27da4abcefb00ad 0xc44ab81951ca6)) (q (w 0x229a018c8d900ae 0x1fdc46c849301ea 0xa3410740318062 0x66463c40579b3e) (w 0x17f401849579062 0x20c45608030938f 0xc463c80cb0332 0x27de2f788da93cf))) (q (q (w 0xf9a52cc0651811 0x11b41d48a699862 0x29b4032895694db 0x28ac01849578062) (w 0x255c26d8491116a 0x3262f280c892af 0x271c3c589ff12ad 0x2ebc256820692af)) (q (w 0x22d401889e712ae 0x19446e49578922 0x134c2618008938f 0xc44ab8b5e93cf) (w 0xf7466a88dc92af 0xf763c5875507be 0xc3618685a10c35 0x255c453802b13ed)))) (q (q (q (w 0x10241d840318062 0x168e29c85a28b43 0xe8a4abc5071469 0x192a060c02f0182) (w 0x20442049f7950e 0x3ec6ae883294db 0x3a3c18d87810152 0x124c41d88490ca6)) (q (w 0x1e041b289ea8153 0x2c46288852e950f 0x16c4607820d0ec5 0x12b418d8b111a0a) (w 0x20f40408841150e 0x124c41d8653092e 0x20ea054c0a91092 0x2c462498a8781f6))) (q (q (w 0x1f8461284e71cfd 0xd941b688350b4e 0x20f47478e13066a 0x194c25684c90636) (w 0x2c7c284852e96cb 0x16941b28cc51d1e 0x20cc5b289090f02 0x124c41d80a91622)) (q (w 0x2124329862f0bf6 0x24265f986f48153 0x2a4425840314d9 0x350a054c6d51092) (w 0x2e1a3b4c7691526 0x140744a6d9a82 0x20e422e8cd29623 0x29c401f84d89073)))))))) (q (q (q (q (q (q (w 0x117441b80651ada 0x1b14351881704de 0x2d963bb899f0efe 0x20e25a6c77d1699) (w 0x20e641a881716ca 0x3262054c0a91ded 0x27440544b6584e6 0x2dbe2f7884896db)) (q (w 0x20fa4dfc283137d 0x1d3448185f5194e 0xfaa28ec0a90a3a 0x323c41f83af00b6) (w 0x240c21a899f194e 0x210c41b874d0ea2 0x147425784b508ba 0x124c41d85230152))) (q (q (w 0x1c6c2b1451d88ba 0x24dc419471b943a 0xd6c4f5493781f6 0xe540b0852e96eb) (w 0x14be423865b16ea 0x9dc4fb85e5126d 0x1f840b0831313d2 0x14bc547835f01ea)) (q (w 0x20ec423865b06ee 0x14bc5438e948a5f 0x14be4238493108e 0x274249bc493108d) (w 0x200c5d888171a56 0x278c3a8899f08ba 0x32344e849f78152 0x20f425c883b13ee)))) (q (q (q (w 0x3ec74a49d18152 0x24dc41d865b13a2 0x211c29787c5092e 0x24de0888b1e8a5f) (w 0x14724e8c2690bbd 0x124c41d851d89ca 0x3bdc297884b108e 0x28ec5b7452f908e)) (q (w 0x46406484aa93ef 0x120c23f8a350a0e 0x2df424240c988da 0x289e5138ea2950f) (w 0x2c1a5bac4911079 0x1e2c4ff8a1d07ba 0x11b440b80650bfa 0x28aa1eec491107a))) (q (q (w 0xbb42554b7d89b6 0x28d430785ed149e 0x289c0ca855308fe 0x28aa513c57d0a72) (w 0x2e264258b7f89da 0x14e423688f9144d 0x184c58f4a278afa 0x286400c8291080e)) (q (w 0x16c433785730e06 0xfa42eb805b00aa 0x1e2c3c489ff0ef2 0x2e422e853d106e) (w 0x165c66c8195077a 0x123c1e780c90a9e 0x289c5c487e108da 0x1db4248883d16fa))))) (q (q (q (q (w 0x15f429c8d591c42 0x2822064c5fd07ba 0x23741eec05b00aa 0x289e62f85248c27) (w 0x268a5c4ce190ca1 0x2e3e292874d05b6 0x11a25cdc5ef108d 0x125c5cec3f707fa)) (q (w 0x240c47d4b9b9736 0x28ec2488b9c974b 0x2e6c42480a9108e 0x2e760648d749737) (w 0x37f25dec6571d15 0x13b42914bc18cae 0x2f760af8e0a97b7 0xaf25f9c34d19cd))) (q (q (w 0x38c39a4bfd851e 0x45e08b8b308e6b 0x2c42598c3b310f9 0x2fa41f14b118016) (w 0x211c2fe878b13fe 0x396c4df4c018926 0x25b24dfc2c91a36 0x35243e080b705e6)) (q (w 0x18bc421866b1856 0x30ac05847c1906a 0x46c0a88e651813 0x21041e78b1f130e) (w 0xbc4df87c11a16 0x123c5d780e90052 0xec405c88330a7a 0x28243d68b131092)))) (q (q (q (w 0x12b425c86b70e0a 0x144030805b07be 0x205c01b8c1d1836 0x37640838a270a46) (w 0x210c41b81251582 0x1e3435186ff08da 0x2f6c3f08783130a 0x211c2fe878b0eaa)) (q (w 0xea4248883d0926 0x130c09f43df9802 0x2bc21d8be6827f 0x14409f8b1f0136) (w 0x1f8403087ad02be 0x17f43c5875517b6 0x124441e8493108e 0x2f9a21dc3df0f8a))) (q (q (w 0x554086876d07a2 0x1eb403a815f0136 0x130c5d747c180c2 0x1f8421d87c1163e) (w 0x17f43c5875517b6 0x124441e8493108e 0xf7c3e28c010752 0xf4449b81548877)) (q (w 0x10ec39a8be70126 0x1f8403087ad02be 0x17f43c5875517b6 0x124441e8493108e) (w 0x11b446a83df0f8a 0x211c2fe878b13fe 0x124441e845d0926 0xff42238c9687bf)))))) (q (q (q (q (w 0x71c146828f07b6 0x346c1ac8405166e 0x10ee10a837c880b 0x56c0ab809b126d) (w 0x235660e84128f83 0x17bc424831b175d 0xea42b08841079e 0xfc02083e7091e)) (q (w 0x210c41b8c1d1412 0x1e0c4c280cb08da 0x1d540828c2f0176 0xf7c2fe878b13fe) (w 0x124c4238491107a 0x10460b8bae8ac3 0x148420984ad1412 0x124441e8843106e))) (q (q (w 0x2ec06580d10ac2 0x1e2c4ff8755020a 0x124c42383df0bfa 0xfa402084d88ac3) (w 0x1c8a49bc45f0c02 0x1f042288335162e 0x1f841f4869302be 0x4078804101b2)) (q (w 0x2ec0828843106e 0x136453440018f8a 0x158449b87ad0002 0x27fc3aa8105185e) (w 0x1e0c3c586a31206 0x20dc1ef85fd0f1a 0x211c248883d08da 0x2cc45d740018926)))) (q (q (w 0x134c24988470196 0xec206cc0010f8a 0x15402083e70be2 0x34446a87051412) (w 0x27fc3aa80d9019a 0x210c41b85fd0f16 0x124c4238491107a 0x211a06cc001080e)) (w 0xf741d8c4931552 0x20f44218837183a 0xf7e00084070922 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8191322754809192243252),(1,19949194611137382822494212),(4,119860593524869),(6,119860593524871),(7,119860593524883),(8,9798992004),(10,1950091625946628101),(12,12102523333613684621382),(14,6004286519934192399279571583008809),(18,8560118009301034123397),(21,16979533911),(24,17047003262),(29,10551960982613777399815),(30,9961593119610983661583),(33,162732083322916),(36,1026920227353051177),(38,896320791733747847),(41,9445602263833278414911),(43,869295895434608812),(46,1477236209624621061),(54,11275468937),(55,1148557009912176828),(57,47193029724323313617874886896212115460),(64,139103724535895),(65,1139537711398051893),(67,3914970574576477838235238428475524),(69,999887088877297679),(72,311994441502579288907440308268),(79,9335065932172424052893),(80,139103523110999),(81,140202430685341),(84,136901278269492),(89,8486367034860347514944),(96,896314743211597958),(98,9445872500154771431545),(99,116010960257179),(100,8523427204578061262900),(108,8191322741611495325717),(109,968373436358566035),(129,25994340335143130677428228),(133,15680187379546159652872),(137,9224371956933029240979),(139,7932942222692631871635),(142,9445872506202152771757),(145,1004404982089474194),(147,136904701305001),(158,869294794445946967),(159,8080394567646874599564),(183,136351656640599),(188,2576128490155799620174094440783916),(189,77077212323189069018562719),(196,21103644591356310488466182758950354988),(197,10773132750418941878276),(198,1139547610426122409),(199,10773348927599370608644),(210,495449289687285801),(211,43985162895368),(219,162730472669201),(220,10847144907794660253702),(221,10847144912192706764806),(222,1720444882952609847),(236,1076482371162357967),(237,9187550532977523703905),(238,9445881505704490549431),(244,53332488126472),(246,1148554809681158351),(255,14906410433264178700341),(256,311992928758686608703401328670),(259,8120967260),(261,180326282944580),(262,28790497372),(263,12483674284),(265,11807303351597028188180),(269,76472675441731484377055377),(271,9335065917328211648672),(287,170427993677839),(289,77077323026172059369865375),(291,126941896825298849364230158),(293,105015844151468),(304,1441221704109383721),(320,106115355779217),(331,89462761392976722774892552),(334,24696938593),(335,5091451855366102777275151107399836),(336,344406966077662712247436146751433522217047),(338,824258249155199135),(347,572004985794330655),(365,124825391296339101545201673),(372,9408965508355497320607),(374,100067639189659),(375,124258908332187),(376,76471679389624492671361171),(388,14905446626656480772125),(389,153935184994309),(390,1711436584051908637),(391,307041168527758110209454997532),(393,9445602261633114284177),(397,1139532215585505332),(423,72241877799447149084442760),(426,140200686117036),(434,140200551833772),(435,74962182506742967994728631),(440,864796144030818462),(441,1842008532686258180),(442,9371810781740259516564),(452,1148554809680781481),(454,1333121018595975206),(461,77380587498735597725876384),(463,1076419691079778384),(464,108311694327940),(465,109411205955716),(466,116008275722372),(467,124804368744580),(472,968372879420981256),(477,255044968012293734396577890344),(485,1265612112550961193),(486,12027736550504854511622),(489,876630),(491,126458200178887),(492,19931496456),(493,126457663250566),(494,218257487446025),(495,549710363846913004291758391314),(504,15053020595190753755202),(506,112709740839044),(508,32946955232168386186657838),(509,113809252466820),(511,126451018555440),(512,4685803659969039927738732335292563),(513,69825901371479),(514,67102725662049151032303775),(519,1657385141381210181),(521,980554901272097694702830632989),(522,1031425481885761669),(525,1121502422369714335),(527,68916889231285583149793437),(529,77078356169950321848549463),(533,202317387915335),(534,202316515500080),(535,180326685523973),(537,421971238626495623837783361260723659489286),(538,227057674674255),(540,210563859578960),(541,1441187619047710765),(542,62568921720526575439585416),(544,7637744768020833730696),(545,1153058409375260853),(554,15053020599039849799746),(555,193522435891277),(562,77379554490089513927573649),(565,139103321989303),(569,1139531116677685405),(571,227056533954630),(573,137454121533589),(581,7748727289405614060789395989651518),(592,633883637795520632512958578863),(595,1333091880732508167),(607,71939609694265668510605484),(614,7305671852796144656519),(634,105785658223679725256687646),(635,125358687567925),(636,307042076882518952194490089516),(639,9408956494009484279928),(649,628941247698974383220416831630),(654,9187289266465782030388),(655,9408960980014240940191),(659,3579091739246523285552),(662,1657454959228485679),(663,106114952658996),(667,136354542321750),(669,15436906723),(671,77380661434361466324443317),(676,41210753672982688623333550410553032791),(678,1062975421308903557),(690,131407277514886),(693,75566682310035130728202418),(694,138550679355445),(711,180333128179791),(712,14905541226988472623148),(713,436875554885640197),(714,9445881522747994464413),(717,67798376576661560823769888034120122434),(720,1459221260285812740),(721,1121523316177797284),(726,3579060201954503729193),(727,138554371571884),(734,1720444883556900943),(737,13503584176538181550126),(741,10884840047670129213446),(742,131407076245678),(743,139654017433774),(746,1612380483202375750),(767,262462633281657466569179332624),(768,180326417072145),(777,983038340642413375170636431378),(778,1144052860663316666),(785,23624147041),(795,15975173130948530479112),(797,572013783833624614),(800,4058770141605404352553),(803,1076482920314036398),(812,3800466176181140889641),(814,14943123743886230568966),(818,572013784035098655),(823,1751936540138848260),(824,8191210140627843129491),(825,1769950938648330244),(826,1585447395251576900),(827,136901949841589),(828,1751958533056086060),(829,1823994134176776196),(830,12147966099),(831,9187293793158442303620),(832,123323420671528301392281666),(833,118211593625671),(834,139654687866966),(835,176478864670768),(836,139654687866935),(837,3318029),(839,3318031),(840,3547409),(842,9445881522749269713084),(843,53198639737299335484866695),(846,3449113),(848,3514649),(849,3547417),(850,3416349),(851,3514653),(852,3547421),(853,3547423),(855,2150183025642303197664776273780740),(857,3350821),(859,3252519),(861,3350823),(863,26391030841364),(864,3481897),(866,3547433),(867,128452426897000134244352014),(868,1783483730447679532),(869,14352044320389790793794),(870,1819512527466643500),(871,1842030525603495980),(872,14499618272979467206722),(873,307041169708493860410606764060),(874,136901277958196),(876,292766964349476884),(877,270245117116448776),(878,4697784337),(881,3547445),(882,100066833129512),(883,16913375373),(886,3547447),(887,1823994134915096582),(888,2398355979150169522184),(889,69825901084710),(895,3547457),(896,3187055),(898,3252549),(899,3318085),(901,14462706768234515324934),(902,3252551),(903,3318087),(907,3023177),(908,3481929),(909,4058747620308732420134),(911,14942340130748496445506),(912,3006815),(913,14610298737421724516418),(914,3318109),(915,3318111),(916,5111781308203622105816592549052549),(917,124257364779155),(918,140202900938930),(919,1157564209166721181),(920,69825901346903),(921,138555176222806),(922,810734254589788212),(923,1134987379439861884),(926,2150098845719631841347876782391300),(927,4612172457769041207325),(929,2555846082063747991168796903096350),(931,9445881520548367311031),(932,981902380337037398),(933,53174799168548895386719700154031685638),(938,3514721),(939,1035908187637710950),(941,3416421),(942,1657393389731881008),(943,3449191),(944,3481959),(947,307042076661112988414421516332),(948,76775349875220081504870566),(949,572017632728244271),(950,810728206269186100),(951,7464194160325460987491691713216556),(952,8191340761509778415773),(956,3481969),(957,1117012568181407864),(960,1153061709319733421),(962,3449209),(963,139101174472878),(967,9445872513899271258316),(968,77078282130749907755303060),(969,6491064351629503831386682147708934),(970,1121499673590669445),(972,77380661294719091550183581),(973,1148519072331612332),(980,1148554809747972277),(997,66524816064572),(1002,4685936918814521786416),(1006,138003474841748),(1014,1445715960773869616),(1016,108205650081547648112312383),(1020,16644751457),(1021,1148557008569901247),(1022,1148557009173881015),(1023,202317522280496),(1024,1585335794821365789),(1025,1035926876180766772),(1026,193520556802065),(1027,126457663250575),(1028,197370860855390),(1029,15053034108739421585474),(1030,136353803968598),(1031,77380661335251488196714671),(1032,9408979025201559167157),(1033,1071983719068778662),(1034,1139528366354800704),(1039,633902378470167539338148495518),(1045,1441187619047702573),(1052,569510453152200969752318214172),(1058,8117414157133750182035),(1063,1491011),(1064,828761849185247365),(1070,66498188942734347585355909),(1075,16913301625),(1081,227057674805342),(1086,15302295673),(1088,163284725137456),(1089,991299),(1090,486442088821719057),(1092,136350046027831),(1093,5679337152260212272467214726217734),(1095,1116972980930379896),(1097,77380587377133459648798865),(1099,140200551743647),(1104,193528878342224),(1111,1657368647431487533),(1116,999917328870219911),(1121,1441220604597878829),(1126,1148557008301383839),(1128,227057674805335),(1130,980554901272097694701622673437),(1134,13909844948905871671304),(1135,9445602261633785389213),(1136,626473226892776309469433274421),(1137,2892057),(1138,104465954169013),(1139,9408915964911775596741),(1140,1720444883153903647),(1141,12215107671),(1142,3383639),(1143,3383607),(1144,3416445),(1145,9335097462319832473764),(1146,1396185707164590121),(1147,9335083949869669654692),(1148,9408884439714182652111),(1149,210015244574782),(1150,104465887043750),(1151,130868618288730361684992008),(1152,1153061709319864540),(1153,3383679),(1154,981885336094474395),(1155,1148557009912430812),(1156,1445725305683058743),(1157,869299193969500329),(1158,1157562001754161216),(1159,106115691282591),(1160,1148557007965921468),(1161,9150310206077084893214),(1162,2629929),(1163,1157565308677881920),(1164,1157562001888608320),(1165,106115557138606),(1166,1148557009912299708),(1167,1148557007965921461),(1168,111230362923552006816268357),(1169,495449291633590320),(1170,572013784035213392),(1171,446499648925451104293971846735405886095368),(1172,1157494381789249600),(1173,1148519072331514015),(1174,1148519072331612319),(1175,436900847076171846),(1176,8560329705973257527465),(1177,2892097),(1178,436900845264011305),(1180,140204578291884),(1181,1153061709319864508),(1182,1148519072331636895),(1183,202317522141229),(1184,1720444882952658999),(1185,4685968442362645954608),(1186,22542538670097),(1187,75264155684703894810968198),(1188,571992890495336486),(1189,1044961022799282309),(1190,106115355779241),(1191,202326179414096),(1192,70126220762169645747806343),(1193,218257487749129),(1194,1153060608666992819),(1195,8449613206687204286623),(1196,27649646686),(1197,262470492037476332793191841836),(1198,1139511872942481555),(1199,103366442524819),(1200,109413554888838),(1201,9445872513898734166197),(1202,855785096552456327),(1203,140754468380829),(1204,104465954168979),(1205,76473708738658527365038268),(1206,9445872497403912134830),(1207,175926223011857),(1208,2545947948336506118150),(1209,105015844151461),(1210,3416373),(1211,196821105041478),(1212,68009752068149049088393352),(1213,210560839303216),(1214,1148557009912398008),(1215,1153058409375244457),(1216,1153060605445120093),(1217,3088705),(1218,3383655),(1219,9335052421375286984858),(1220,140204712927420),(1221,9445872513899069612189),(1222,572013781887467568),(1223,15906668685),(1224,911230263721344437423968886801),(1225,17614238568165740544017971682778382365),(1226,1585335794821365837),(1227,10331005444226247024648),(1228,180333263233032),(1229,8560320675683117465733),(1230,53332622893126),(1231,3449161),(1232,1010196854899879905402200621122),(1233,436899746759098376),(1234,436900846270726152),(1235,1153061709319880926),(1236,2150190453584585897409895756611588),(1237,125357210992693),(1238,436899744946921501),(1239,636377653311096785366513262761),(1240,139100905971886),(1241,3449129),(1242,3023145),(1243,118205620953129),(1244,9298203974172413624453),(1245,828762948898160788),(1246,1396149973036703791),(1248,3023129),(1249,62870636653085369849487502),(1250,1441221704109449264),(1251,13909844948905871671337),(1252,139100905914525),(1253,194072325898302),(1254,572010484359217183),(1255,572010484359241759),(1256,1657384041869320233),(1257,1126024165750956215),(1258,138552827412535),(1259,911223011752837792167079780369),(1260,123157516910679),(1261,1008928926440464542),(1262,23623114846),(1263,194068164886588),(1264,3579091739246523301948),(1265,23623114844),(1266,572010485164728390),(1267,121509860581509),(1268,9445602261634255151261),(1269,100067638435892),(1270,117660629598263),(1271,8560320698774472663204),(1272,436900846270726185),(1273,138551350526005),(1274,436899745752399889),(1275,117659824758836),(1276,139650191573079),(1277,138550679928919),(1278,193520556818449),(1279,3514697),(1280,3578974621465345032200),(1281,3578983638010448625672),(1282,3579082725450198794288),(1283,105565330792512),(1284,1787965337157812228),(1285,77378373754333815016521885),(1286,9408839379524223492253),(1287,828761849184362517),(1288,4685896368825488072733),(1289,846777897297813668),(1290,1824111786551951389),(1291,67707446749699107198189704),(1292,1040433780048076967),(1293,180326417088520),(1294,180326417088553),(1295,66497856896837421320347788),(1296,1121496924677243028),(1297,436899746759081992),(1298,8412679167448890220630),(1299,66526963794000),(1300,180326417088580),(1301,8120967262),(1302,1477237308465381417),(1303,623979815286658158755778363540),(1304,103915996954781),(1305,495455339148984400),(1306,125908712800453),(1307,9482747975546707083364),(1308,8412679160297299820596),(1309,1139528365549494324),(1310,828761849185280148),(1311,138553766936629),(1312,53331011903508),(1313,140200686051509),(1314,572010483352567839),(1315,9371909852130196578344),(1316,1121499673590669476),(1317,11275468809),(1318,436899746758688776),(1319,137454121574547),(1320,216195324518236168),(1321,292768064666238984),(1322,1153061709319880894),(1323,139648580960343),(1324,1333122118241820708),(1325,9187442420738211446838),(1326,92368640942129),(1327,100615985537171),(1328,117661570228358),(1329,66499000599473590939918484),(1330,6235747181872878248007),(1331,1441220604597764125),(1333,1661854653530554376),(1334,421967083977700032731452289480930111832068),(1335,18790916101),(1336,162730942472230),(1337,9408979025202230313134),(1338,138555176681568),(1339,138555176222816),(1340,77378373754333815486283921),(1341,180324604715016),(1342,180326148710470),(1343,210015244574814),(1344,136350046027863),(1345,1121523316177813670),(1346,77077544414117043620905126),(1347,1261128856037261320),(1348,864795044384989340),(1349,869298644079460476),(1350,563016478237376541),(1351,106115557081245),(1352,9445881521098324426911),(1353,139654017376430),(1354,9335083949870273822884),(1355,8781695141208258961583),(1356,9150589481488032718968),(1357,69824827482160),(1358,193522435891229),(1359,101167352135719),(1360,59378191638545),(1361,8486502191235264528518),(1362,9445602261634590695569),(1363,9445602263833815277713),(1364,8120336392),(1365,8523251547150365376687),(1366,126457864577158),(1367,15237839367831980859495),(1368,1153060608667295932),(1369,9408708773487305965734),(1370,463918595743842312),(1371,1044962122310688903),(1372,77078171657473041341350078),(1373,8560320698771720708229),(1374,1022420481855627428),(1375,180333128056873),(1376,8120508436),(1377,1022418282630906004),(1378,9445881521095975510191),(1379,1067447680156934276),(1380,2576128492272046993798201755557932),(1381,1040432681274720391),(1382,1612349146651090982),(1383,1153060609606402205),(1384,9298023808193663434908),(1385,8449437547608159715461),(1386,1076461478293684399),(1387,77380661434328480975610037),(1388,101167352160431),(1389,4685936913315822444552),(1390,101167352037439),(1391,180876575752279),(1392,1657394489109307440),(1393,111230584370045441329168464),(1394,828762948696850495),(1395,8191183131675536392351),(1396,9445602261634725044384),(1397,66497856797758229383905413),(1398,262463238002875734110222065670),(1399,500913590835735168380695673416325477548076),(1400,846777897163571333),(1401,194070715285591),(1402,77379554359465331444252831),(1403,1720444884026351671),(1404,8412706209390170570900),(1405,869295895434543263),(1406,495449289687285808),(1407,1130533264211607716),(1408,292756518183534600),(1409,154488296685655),(1410,1720444882482872351),(1411,180326417072136),(1412,118207298977924),(1413,130307430523045),(1414,118211594469471),(1415,1153061709319749822),(1416,98966516703367),(1417,218257487749124),(1418,1612358492499664937),(1419,1720444883154198590),(1420,1139540462862303411),(1421,77380661434346624998064335),(1422,210015244132399),(1423,981897982156111924),(1424,153934379589637),(1425,911230263721344474257608540208),(1426,9408654724793481027741),(1427,77078356174455570743861416),(1428,15938558890169411821616),(1429,175926223011881),(1430,123324010841229073163264048),(1431,9408979015306290380975),(1433,7121262956098378498064),(1434,9371990951566763475142),(1435,869295895434641567),(1436,106115154485407),(1437,9150454354801875927070),(1438,3088681),(1439,1585336894333083677),(1440,4685968444011913281567),(1441,1153058409375260841),(1442,1148557008100139198),(1443,869299739899117598),(1444,869298094457921700),(1445,130307430523052),(1446,235311394046032),(1447,77078171589914098054824056),(1448,77380661164111953040498845),(1449,828761849185288349),(1450,1747451636101980164),(1451,9445872497403442348204),(1452,869283249304879120),(1453,1148557007630377119),(1454,108313439338637),(1455,139653278580857),(1456,125356540370998),(1457,725166955476254736),(1458,572013783363887121),(1459,950363987329343654),(1460,136902083264576),(1461,106115624263861),(1462,136904499953716),(1463,138550545686580),(1464,125358687854678),(1465,77380661434360918045065336),(1466,118209580367924),(1467,136354743689336),(1468,138555109965944),(1469,1148557009039663292),(1470,14966268001),(1471,69827109330975),(1472,869298094457921684),(1473,9445881522747390484639),(1474,1139542110049312935),(1475,1396149423549374502),(1476,631424986385772032009985843354),(1477,24025817095),(1478,1612482187558133839),(1479,2089328377352247362371651319021608),(1480,869298644079050780),(1481,1139516820879220884),(1482,14905446628856040898589),(1483,9298163434072474353694),(1484,1612345295138857007),(1485,120410550468660),(1486,1040449723503157300),(1487,1139516820879220900),(1488,20605184100368234123130393486312914948),(1489,77380587498732848476881044),(1490,227057674805310),(1491,125354929758238),(1492,136349106503689),(1493,2433145),(1494,544958097450631176),(1495,120960709066900),(1496,180325276237865),(1497,1860180168674123855),(1498,1441221708136063035),(1499,2435204420304856203268),(1500,139100570427549),(1501,1441220604597854239),(1502,9408979025751919280321),(1503,1333088032240345093),(1504,1148557008570015937),(1505,120960708673605),(1506,117658348077111),(1507,999917328870465671),(1508,9297974246605583335548),(1509,3088713),(1510,120960708026389),(1511,1040435979809603719),(1512,990910128676315293),(1513,66524816048176),(1514,1720444883154100286),(1515,138551350992960),(1516,104465887019047),(1517,1585336894332993567),(1518,8191178622027521302673),(1519,77378373745326616365891759),(1520,292768063861104678),(1521,1950128466028929083),(1522,210560839303228),(1523,14899929286),(1524,14899929159),(1525,1333157301674344456),(1526,1589891629169811464),(1527,8117535719684710203400),(1528,519972560299795235629690440237428496515116),(1529,38387453493361538668879903),(1530,1589840494832894014),(1531,9335169515514481582200),(1532,235851754471504),(1533,8781690634858913194150),(1534,101167352037523),(1535,106115154485405),(1537,3800344553700622368776),(1538,1139547059999326328),(1539,126456051843159),(1540,554658800159247563837660037256),(1541,1117012568180719693),(1542,138555109081189),(1543,196819964190807),(1544,9408965504507206820030),(1545,130307430326404),(1546,125358687887446),(1548,1153058409174016169),(1549,122408425186410819356295234),(1550,119688342092277903713206338),(1551,238048428613670),(1552,227057674862654),(1553,10920927390935567114248),(1554,1148557009912430780),(1556,29319919473864322891194376),(1557,123159329734855),(1558,1585335794821480477),(1559,1585447395251560456),(1560,122060220809287),(1561,436900846270316552),(1562,99515802632220),(1563,7121271974300132548756),(1564,138553767215134),(1565,138551350829120),(1566,138553767493696),(1568,70126220951332925597876358),(1569,9445881521098660233422),(1570,9445881522747927675086),(1571,1148557008368713906),(1572,139654890029182),(1573,66498484090639526938181777),(1574,138553767673942),(1575,99143944944950097314693188),(1577,139654017458350),(1578,1396172513696210991),(1579,32038969451244420835147780),(1580,1585320400517718047),(1581,9408978992213727289513),(1582,626469297182814283415147675804),(1583,2891897),(1584,139654620758117),(1585,194071185162320),(1587,1148557009173881022),(1588,7010550965916021244049),(1589,1657384043010195473),(1590,24025817167),(1591,14093884486097461321759),(1592,495449291499372592),(1593,68915560935102388437680260),(1594,9335178527112722612397),(1597,1121526065091354820),(1598,2150098845719631791801134055735300),(1600,9187519006128649724039),(1601,732948758531360015135107252228),(1602,138555109965948),(1603,136900472651816),(1604,140204712665245),(1605,1121527164602982497),(1606,1153058409308528824),(1607,32039855025576994484535300),(1608,633902378470036933849577357485),(1609,77380661294714143680905388),(1610,9408965514402811355326),(1613,22012264465),(1614,69824827482120),(1615,572017632728301606),(1616,1720444884026400827),(1617,1126026915805282482),(1618,66498668580611457920770182),(1620,619038332069011620116506788020),(1621,9445881505701604622495),(1624,8301967182757513920671),(1625,207262640013320),(1627,8120721449),(1629,1062977070777999524),(1630,574474002033395901436303573126),(1631,1139548160517439645),(1632,1144031963700273247),(1633,9187347846801680384148),(1634,1148557009912316094),(1635,130307430326444),(1636,71637304344289428509073540),(1637,999917328870793351),(1638,125359358943328),(1639,1139548157295960173),(1640,1148557008100139191),(1641,1657385141381111849),(1643,136354744500320),(1646,202317522018321),(1647,138554371571901),(1648,2695489),(1649,138553498476640),(1650,1720444884026400823),(1651,4685968444013859700798),(1652,1153058409375342773),(1653,9445881521098123239623),(1654,1441187619047645213),(1657,11806740463773597311024),(1659,1148557009039925468),(1661,1040432681274720425),(1662,1044961022799282325),(1663,262474118335261271873208705030),(1664,1148518522240155807),(1665,139654017433777),(1666,1148557009912447198),(1668,2150175605558518084890695901233196),(1669,108209708004933900502892550),(1670,1612345297286389801),(1672,9445881522748464226476),(1673,9445872513898734149806),(1674,6789194545579406041221),(1675,8449626711987856973988),(1676,16040902799),(1677,869295344739205279),(1678,7464233776522707283905759834374210),(1679,153934379515921),(1680,163284859543590),(1681,495452587081146406),(1682,53332488536072),(1683,1585336894333091871),(1685,1153058409173942441),(1686,2576128491667288936085707345477676),(1689,1720444884026662999),(1691,124809335308436),(1692,193520556818509),(1693,170981440938022),(1694,224855966892036),(1695,950360688592978068),(1696,252559716987521837668862312452),(1699,8412679160296561352741),(1700,14906410433264178700348),(1701,1008926177124515936),(1702,122113314174702019078856733),(1703,1477234009930588228),(1704,544996034964021289),(1706,71939646596761015184359593),(1709,119687567288493311217205314),(1710,1121500773102223529),(1711,9408965508355497320620),(1712,990907379897245829),(1713,1071983720074371111),(1714,9187482971285390737566),(1715,15089914069593136472110),(1718,180325276221481),(1720,117661570228361),(1721,10920927384338698674184),(1723,76169447894176890234519582),(1724,1071984270166999175),(1725,1148557008704340161),(1726,1040453574143393927),(1727,869283249305419806),(1728,1333101226581344264),(1729,37782953658532082238308398),(1730,66498041341741466231685172),(1731,1657384041869484049),(1733,9408965514403885097150),(1734,6004316229888901275515296751599620),(1735,13209192871696032776232),(1736,1477237308465479748),(1737,202317320691753),(1738,262474118076966323544475885574),(1739,8560329705973257527431),(1740,75868803088981791333515432),(1745,227056064118871),(1747,162730942472228),(1748,126457663250599),(1749,33551491928950896100589612),(1751,1333091880732368901),(1753,7305658338148032249991),(1754,178676478525444),(1755,693276648355379100007600037917),(1757,14610298723676822274079),(1758,1157564200911634496),(1759,11363433064927097757716),(1760,9445881521098123124919),(1762,8191250689517231005831),(1765,14905446628856175190060),(1766,76473782489586229948162196),(1767,5192923322692710515263050958028956),(1768,631425893006340754539971584148),(1769,1035947774888738918),(1770,9408978994412817555616),(1771,106115691372716),(1772,193520556679197),(1774,14905446628856040955950),(1775,6198808639032118452264),(1776,563016478237376571),(1778,53199193144132843315757192),(1779,633901772863275852881807720476),(1780,9408708777334588899358),(1781,14315123785353289572356),(1784,1031427681043259561),(1785,105015642783903),(1787,77380587552798587014054061),(1789,9445872513898734067886),(1790,9445881522747860443329),(1791,828762948495548575),(1792,1657381293090275375),(1793,127005875413161),(1795,15034138745),(1796,66524816048169),(1800,9371990951566763212966),(1801,9445881522746383933623),(1802,495449291499110417),(1803,1144015472704266388),(1805,235304012013662),(1806,574468863360720706075104714918),(1807,103911969529897),(1808,1044962122512277637),(1809,9335097462319832473769),(1810,9150598490336890331256),(1811,9150598493085333971064),(1813,122113314174702019078897693),(1814,58337681405931764137042065),(1815,9408961000907847622825),(1816,76170886956420411942076580),(1818,9408979025202096079020),(1819,9408979025202364457129),(1820,6936804533563708219540),(1821,6789217066326523355284),(1822,1139547610493231285),(1823,196819494035503),(1824,616564265785070718620582330505),(1825,24763727889),(1826,9408965514402811355295),(1829,1148555357825917087),(1830,8120967255),(1831,196821105041495),(1832,77078245408419437501218975),(1833,1121496924073304223),(1834,3579082725450198777904),(1835,35738154598417),(1836,1040432131183337631),(1838,9335183032362221281449),(1839,175926223028241),(1841,1842020080779862025),(1842,102266461036689),(1845,175926223011885),(1846,1441187617906696221),(1847,8523413693229088104591),(1848,1657384043010334737),(1853,1477234008789229576),(1854,4685936913316963295240),(1857,9408979012556504359093),(1859,168797668231353643618377823241895214628868),(1860,123323420585954960468361245),(1862,1148557007965921437),(1863,1153061709319626942),(1864,233653603672112),(1865,436900843653070865),(1867,131407076245671),(1868,1076487318427615404),(1870,837764099362381959),(1872,14906410421716555063325),(1874,8560329707621518287023),(1875,7121271975400583823526),(1876,6490633543660572011995914073202717),(1877,810742502202318983),(1879,9445881522747927412910),(1880,77078356052819889910890526),(1883,216195324518236177),(1884,9445872502353861918877),(1885,9445872513899338244253),(1886,77077249176143169047486504),(1887,58492522448082075042694697135748079645),(1888,436900846270488596),(1889,62642384592533862073801643577624248348),(1890,53332622516244),(1892,13577375647635077586992),(1894,14906410421716555120693),(1897,16644833367),(1898,9445872501804106473676),(1899,9408961001455388909737),(1900,122113314269300151913152556),(1901,18790645777),(1907,1842030526073356337),(1908,9334881263145949929620),(1909,124807321944247),(1910,572023677492101175),(1911,1153060608063275196),(1913,136354743648309),(1916,16643792983),(1918,122106193731505510781788213),(1919,125355600289832),(1922,1153061709319733357),(1923,136900472733736),(1924,633901772789642017670159401105),(1927,8117414157133615865989),(1928,8191286718314249969809),(1929,10000212009),(1930,1139536614974398628)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2743080 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13662498c5f108d 0x3ac3aa83dd11a9 0x20dc3f085fd0f16 0x101c24988471086) (w 0x124441e83b10002 0x1364209456181b2 0x210c41b83df07ba 0x364248883d0762)) (q (w 0x20dc26c88d487bf 0x20f400084071086 0xb2420246938922 0xef46858840880b) (w 0xcd404682468f83 0x35246e7868d172a 0x13a460d84ad0da2 0x17bc51589e31092))) (q (q (w 0x15640e381bb0cd6 0x123c20288350f82 0x26143aa8833167e 0x1e2c3c280ed0dfe) (w 0x1adc2fe878d0f06 0x15840a483df0d26 0x2b0440b83b100aa 0x11b44218837024a)) (q (w 0x211c248883d0c5e 0x29c00084070926 0x2e74423408d81b2 0x2dfc3f040d98926) (w 0x124c4238491107a 0xa0473288388377 0x57c0568155021e 0xf6c02580470376)))) (q (q (q (w 0xfcc248883d01b2 0x404687c500fa 0x2f0c300400197ce 0x289c3c584ad13fe) (w 0x117c1d880cb0bfa 0x20f400087ad00c2 0x624988470922 0x236248845d1079)) (q (w 0x9ec1408a8f143d 0x1364046852281b3 0x20f4000808d89b6 0x17bc29740018922) (w 0x141462e887c82ab 0xc941aa8b0f1d1e 0x182448886570c4a 0x442584b91092))) (q (q (w 0x6ee3e284ad0a5e 0x2eba123c60f1885 0x32245b7427b8772 0x14bc248883d0376) (w 0x20f20ddc0011096 0x442584fb011a 0x344c12c89a6811b 0x1b4a1d8c6090c9a)) (q (w 0xd9421b88331d7e 0x18ac2cb85ab0bae 0x20dc19a87cb05e6 0x182420384ad1086) (w 0x1e2c3aa878d0dfe 0x11742fe87890ef2 0x211c4248a2b093a 0x5343a143df8152))))) (q (q (q (q (w 0x3040fb4405893a 0x17342b2856b0ade 0x55a060ca891622 0x123c060815f026a) (w 0x13ac1d487e1175e 0xbcc3e584050416 0x17742cb825f12d6 0xf7c32885b10bae)) (q (w 0x1eb40288065102e 0x11744c88a2b11ba 0x121c42188370a32 0x23441a84ad08da) (w 0x212c304840707e6 0x1e2c3aa89ff0002 0x6ec2fe87890ef2 0x20f405488471092))) (q (q (w 0x212c42483b10caa 0x30604684ad0002 0x2b40af814d0fc1 0x20fc3e580c91a32) (w 0x39942eb85990c32 0x193432786110b62 0x14451587890ef2 0x1eb403e8065102e)) (q (w 0x23422e88dd00c2 0x6ec41a846d0bfa 0x12e43e280011096 0x99457740c98182) (w 0xdf46f088c30c32 0x28ac06483350f96 0x1e2437f877908ba 0x19b425785fd0f1a)))) (q (q (q (w 0x101c4218837107a 0x211c41a80c10c2e 0x30624984910376 0x19b422e894f0c91) (w 0x32630b8599107a 0x29209ac45118b1 0xb432880b104ae 0x3247618baf0b62)) (q (w 0x1cd4584827b107e 0x1de40928843106e 0x2e6c24d83fd0f12 0x14451584eb0226) (w 0x1eb403288171cca 0x20f422e88dd00c2 0x124c42385fd0922 0x212c0dd80a30fc2))) (q (q (w 0x23425581150002 0x2d2052c46d095a 0x123c02580b10266 0x1eb440b8e65014a) (w 0x2374028806100ca 0x454248883d08ba 0x17f423684ab1736 0x12b40468493108e)) (q (w 0x1b4c30b866c8097 0xef42228a7d0c92 0x20f4515849d091e 0x212c2368843106e) (w 0x1e2c4ff81250002 0x124c42381bb0bfa 0x12c58f8429011a 0x2dba025c4910182)))))) (q (q (q (q (q (w 0x4425804b0c12 0x184a025c493108e 0x121c391874301d6 0x54405b40a58bfa) (w 0x25ac198822d0162 0x97c25585970236 0x2c7c23487e10bae 0x10a42758437085a)) (q (w 0x23743d68051014a 0x1de422e8a2b1322 0x1e2c3c486090eaa 0x12c425b85fd1092) (w 0x210c41b883d0972 0x211c000884b08da 0x304256808d0926 0x6ec41a804b0f8a))) (q (q (w 0x1234328404b8922 0x2961a086f2811b 0x388a060c2590b9d 0x92a064c5390afa) (w 0x1f32089c2e30442 0x46e41d811581a6 0x1e61da8079084d 0x4ce07580f118f9)) (q (w 0x1e3437f837f04ce 0x28220ddc5fd0f96 0x19e2105c0eb01e2 0xb02125c3430672) (w 0x73454b825784b2 0x101617582c087bf 0xab226cc5390e55 0x1544117856181be)))) (q (q (q (w 0x14e40e6820f033a 0x3022b2c4d9050e 0x30c16085ed0c8a 0x15cc2ba8445050e) (w 0xab2061c5390aca 0x15960ce8551045e 0x30c2b283df041d 0x30e143853909b2)) (q (w 0x13662a9894b0741 0x15c40e783a3033e 0x15ae06185390ae6 0x13642b7c19f0021) (w 0x159423e855289b3 0x19141b285ed033a 0x15d41ef82c11526 0xa1c29c84d9039e))) (q (q (w 0x17f2061c56b0186 0x365a1efc0651966 0xd9430a447d87aa 0xfdc17585a90b4a) (w 0x241db8a9485d7 0xb0c15e44d9833e 0x2a044514565850e 0xf7c451456b8af6)) (q (w 0x37cc16046139042 0x20c2322c287033a 0xde413787df160a 0x1e343c186ff1206) (w 0xd941b48a810bfa 0xa1c1608203066a 0x30c2b4857d0af6 0x15a447e464985e6))))) (q (q (q (q (w 0x260c1bc46938186 0x33841f346b78bfa 0x1adc416806506f2 0x20bc54687c286f3) (w 0xea41bc826f105a 0x83c0ce822f0aaa 0x26c4349833505c6 0x14e417986491462)) (q (w 0x30c1de857d0af6 0xac2f7882e85c7 0x9bc324c82d06f3 0x1a4e061857d0af6) (w 0x17f43c686ff19e5 0x1a4c0618569050e 0x15a4322856a8d27 0xf2c08346b78186))) (q (q (w 0x19435b82ad0196 0xa1c1718693105a 0xb8e061857d0af6 0x9042e182191a91) (w 0x1c0435985d9031e 0x1c0c38487070b2e 0x8422985a10aaa 0x29c46d38bb102fa)) (q (w 0x1bfc36289ff0ef2 0x17f43c6878b0f12 0x228c309826f0752 0x14f41718821113e) (w 0x15ec14a85390ab2 0x63e06183bd0afa 0x21d4120c81517ad 0x15ec2b2818f05c7)))) (q (q (q (w 0x220c7c0c30ad2 0x9ec2a684a50842 0x134c322811e8797 0xecc17584850aaa) (w 0x1cac16084010952 0x17b41e583a30cfa 0xf541e7846d12c2 0xa1c29c8569031e)) (q (w 0x143c08f418f8186 0x121426884d30c2a 0xbae254846d0766 0x169c5c984d512d5) (w 0x12fc30a811f065e 0x3c224850b0a1a 0x123c254849105d6 0x30c2bd867d0e56))) (q (q (w 0xa1c23685ed031e 0x108466f42eb8a72 0x1534156861d0747 0x3021e5c27b033e) (w 0x15e416084490c86 0xf2a200c1cf091e 0x37c17543cb81ce 0x17b420083cb1612)) (q (w 0x63c143853908da 0x67419582ac85d7 0x12fc0e682568797 0x95e0c78287041e) (w 0x299a200ca5d17a5 0x235c3eb8a71122a 0x100652e8401105a 0x27fc2008c9b0f61))))))) (q (q (q (q (q (q (w 0x100443a44a58f16 0x14d405b84a50bfa 0x193c0d4866d0a62 0xdb468085c50a22) (w 0x155408f83a9146a 0xca4110822d00d6 0xb0c30a82f3045e 0x67451e83cb055a)) (q (w 0x19f439584a904ae 0x30c2be857b050e 0x293c06f800b000e 0x2b5425f40078a72) (w 0x28f4188891b00d7 0x63c14382c31702 0xb9c035820e823f 0x18541fe85ce80d7))) (q (q (w 0x88430788e68443 0x15341d081cf0af2 0xab4194822f053e 0x14e41018205033a) (w 0x8b6003818f050e 0xa1c2f6840504ad 0x15bc156429f8a72 0x159c0e784bf05ce)) (q (w 0x63c061822d053e 0x14e414385ed000e 0x1d242688484853f 0x12fc10785c9146a) (w 0x182c30683cb0056 0x17b4175818f053e 0x1dea14fc539050e 0x12fc1078f150b92)))) (q (q (q (w 0x182c30683cb0542 0x228c0c782870a72 0x1006061857b05d6 0x236415b82a50fe5) (w 0x12fc10785670b8e 0x9bc17588a3031e 0x30c2bd857d105a 0x223c0e782a4856f)) (q (w 0xb9c156819f0ad6 0x21d4200822d056e 0xbac061857b053e 0x14e414385ed000e) (w 0x28f403582a8845b 0xa1c29c85ed045a 0x17bc3fa406b831e 0x2082116c7e90056))) (q (q (w 0x1bfc1bf826f01ea 0xab417985fd0f1a 0xde4410429f82fa 0x1e343628043054b) (w 0x15f4143829f0bfa 0x8b412082eb0186 0xbac061856b05d6 0x26cc34e801c8087)) (q (w 0xc5c3eb8a670df2 0x156429e8549055a 0x9bc4468287052a 0x30c2bd857d105a) (w 0x235c1508f14845b 0x14e44518875045a 0xbac0c780c30af6 0x20ba116c257000e))))) (q (q (q (q (w 0x14f444185ef003a 0x1b1435182950ab2 0x90601585fd0f1a 0x2f5c1208d811041) (w 0xfcc26c82c10352 0x1094019805108de 0x1b14175857d033e 0xe942a685fd0f1a)) (q (w 0x1ac0038287179e 0xce06183b30a72 0x2f3a120c19d1a2d 0x15e414fc5cf06ca) (w 0xfcc0c78287039e 0xecc12082570412 0x37cc01942a18a72 0xe945698043045a))) (q (q (w 0xa1c08f806b0542 0x14e41d98241000e 0xa1c104829e8067 0xfd40e7857904ae) (w 0x1c0c7803301ce 0x14e41d9824107e6 0x246c0ce8b488067 0x1cb406040439bae)) (q (w 0x225400e406b801a 0x1b1435188a71062 0x240c31a85fd0f1a 0x18d200ec5fd0f06) (w 0x20b446c826f12f6 0xb8c03585c5003a 0x14f419a82590086 0x15f414382950ab2)))) (q (q (q (w 0x73c2bc85b10066 0x15ec175818f0a72 0x13cc4a1401d8186 0x745e7406b868e) (w 0x1cb4006401d850e 0xc6412b40c18b8a 0x153439482ad0b4e 0x7400880e7033e)) (q (w 0x15ec14385390066 0xdd2003c0070186 0x761438a3d0f36 0x235a019c19d11ed) (w 0x28d42a740c38bee 0x47c66485a2823f 0x63e2bd8539146a 0x56a116c6491041))) (q (q (w 0x41a120c285049a 0x16ac08e424d81a6 0x2c8407c8a08823b 0xaa4145801084af) (w 0x3422142c2af033e 0x34e42908523095e 0xa8632a83b0853f 0x384a15bc3af07c5)) (q (w 0x15f471042e38cae 0xbae12c864685cf 0x45a18bc0e50e69 0xd5c48541178522) (w 0xdd6073899a8633 0x1d1a178c35305e1 0xd5c02143538cb6 0x27e267809e8087)))))) (q (q (q (q (q (w 0x5ea200c6530a7d 0x162c27c417b8a22 0x3660b580d8880b 0x26f2252c26d1d6d) (w 0x19416d44a98696 0xe761ce8db685b7 0x4225fc1d713ad 0x44408684cf8012)) (q (w 0x13e61018ad089b3 0x231a29fc4ed17e5 0x17346af45498bee 0x2a8a2a7c2050412) (w 0xb0c75345658016 0xd045f28ce48acf 0x15ae2fa88568ad3 0x1b22202c4050bad))) (q (q (w 0x34dc2a9456f87ba 0x32fa2c5c19b0772 0xac41745ab9392 0xfa42d083e68c27) (w 0x106e20d87f48b43 0x29230ac2731389 0xb1c00e40a58362 0x106e07a841a8c3b)) (q (w 0x17cc43381991091 0x17a43b489308c87 0x19160e38ed7059a 0x1a6435187591765) (w 0x39bc12c85128c8f 0x298462045139526 0x183c0888b888c93 0x1a4e13686f08223)))) (q (q (q (w 0x1ade30785090c99 0xb541bb89171a55 0x1bce5458b488de3 0x3afa380c2870579) (w 0x240c3aa8b1717aa 0x1e343c1878b0dfe 0x3502394c3410bfa 0x3dc158884f04de)) (q (w 0xf54409848e8e57 0x16c439580130e6e 0x6f465081a909b6 0x1f6418780db170e) (w 0x231c467821501da 0x1ca442480f30fea 0x213c46788a50be6 0x1bb42548eed0562))) (q (q (w 0x3ec3c686ff138a 0x1cae2fe87831206 0x1ca6158884f0e51 0xf3422a8a7d144d) (w 0x1ae435d86d10e1e 0x2e1c5ea81b90d6a 0x3ec3c589ff061e 0x8543c18903162e)) (q (w 0xac442780f70be6 0x1bb437f89c50952 0x3bb42fe878d0682 0xf362f785590e52) (w 0x9cc1e884cd0f6d 0x1d5c36884071ba6 0x35040dc80130d6a 0x11cc5c38bd50352))))) (q (q (q (q (w 0x36c2f7872b061e 0x1fbc42087d3104e 0x240c58b80fb113a 0x17cc07982150f06) (w 0x12a4158884f01ee 0x1bb407686ff138a 0x3bb42fe878d0682 0x2f421e6c3cd0e52)) (q (w 0xc9464843d189aa 0x1aee73181068d6b 0x13741f884551329 0x189222ac68109c6) (w 0x37f4282831b18ba 0x195c3048c89177a 0x212443e80011096 0x27da0aac52f02aa))) (q (q (w 0x55451d431b890e 0x55642480a9108e 0x17f43c480650215 0x20d45ba80a9108e) (w 0x2a44238a3b02aa 0x55641f85f51092 0x5f454189990b45 0x26cc0f08da70352)) (q (w 0x2eca340c065133e 0x1ca637a86fd0eaa 0x1cae18384b91ca9 0x20ca396c34106f5) (w 0x1dda1c4c84b0712 0x322c2d88cd30d02 0x554340c26f08ba 0x18bc07d8389102e)))) (q (q (q (w 0x17ec2978835107a 0x20f20aac4971076 0xe2642584970a3a 0x556249883b02aa) (w 0xefe22883bf1349 0x1d3228ec4dd125d 0x27c41dd42db85b6 0xc5c2c5876c8e6b)) (q (w 0x12b425c87c514be 0x205c5c7858112ca 0x20f422e80a9106e 0x2eda18bc833092e) (w 0x290439580f90b26 0xc5a2c5c45d04de 0x139c3f0883306da 0x125c41e858b133a))) (q (q (w 0x2a42fd852f106a 0x27aa18bc0fb106e 0x162c40b8317059a 0x125c41e80a9106e) (w 0xe242fd852f106a 0x2db40aa88411006 0x27dc42340a98daa 0x24e44e941558152)) (q (w 0x11442914317841e 0x600081548713 0x211c41d804b040d 0x211c18d883d0152) (w 0x1324150404b8152 0x8dc11d856282ab 0x13ec0aa8b6e8477 0x211c02580011096)))))))) (q (q (q (q (q (q (q (w 0x2a442389f70152 0x12e19e86788003 0x2b1a054ce5d0c55 0x1140ea41558462) (w 0x91e1fe82468543 0x175c2ee82170bfd 0xc6e2238806842f 0x21fec3611789)) (q (w 0xc8400044479236 0x162e2fb80008a5f 0x1bca2ffc5f90001 0xac32189fb0632) (w 0x19e601588668c87 0x300a1d3c0df074d 0x5f441780650786 0x73c46381a90de6))) (q (q (w 0x257c1438af10e6e 0x35da36ac2c31236 0x1b5643086d501ea 0x1bce43082c3057d) (w 0x2eb23a3c065105d 0x20bc0be87470352 0x1d5e06f8bc88e8f 0x72c3ab87470555)) (q (w 0xd5c37982c3050e 0x236a36ac8610daa 0x106c46b46f38806 0x106e43082870daa) (w 0x12436ac4911165 0x22945b580430e8f 0x106e41788610836 0x246c157819d0e8d)))) (q (q (q (w 0x1fd4243835d121e 0x20bc4ea8f1301e6 0xe8c6b047478836 0x67c1dc854d055e) (w 0x17ac145873710ce 0x29621d1c7570bd2 0x81c459454d9756 0x106c4ea84ad0922)) (q (w 0x46465e8a348ed3 0x3cc33e88a50fea 0x15142a688c701f6 0x1cdc23884850a96) (w 0xaac0be82b1082a 0x1d5c417841b0746 0x23521d1c8670ed2 0x1e2c4ff8755185e))) (q (q (w 0x1b14641454b8bfa 0x1684463871d0362 0x2e5c24783bd07aa 0xdcc35887090a96) (w 0x2b0406886ef1626 0xd444888cf052a 0x124032853d08da 0x3b407984871166)) (q (w 0x199c1ea8a848cfb 0x15341078249118e 0x5f40ce83950722 0xabc0b085e90512) (w 0x19f45c887d90552 0x3c4c2fd80f30fea 0x124424388b30092 0xe8c3a3841b105e))))) (q (q (q (q (w 0x2c1a124c41b13aa 0x22445548bb7003e 0x1942fe878b13fe 0x22cc14a882f01ee) (w 0x12444ea43a38836 0x22921d1c41b0746 0x3cc3fa454d8922 0x275420d467d8836)) (q (w 0x1cde307864c8e13 0x2b043a3c0d11625 0x17f22a5c0650a96 0x152c5cb845d11ba) (w 0x224446788b300ca 0x1c24248846d0292 0xe8c20d882f0cfa 0x1ccc07d841a8747))) (q (q (w 0xaba1d1c3a311ae 0x379220dcabd19fa 0x22f206cca8f01b2 0x130c531454b8bee) (w 0x4dc6348a8e8cfb 0x277c4f1413782be 0x1cce2858b4e8e13 0xafa3b4c7910001)) (q (w 0x362c22485cd04aa 0x15641ad85e5192a 0x91a3b6c35b0576 0x37400842478a0a) (w 0x2c74363478581c6 0xd2c11f85bf036a 0x247c58582ae847f 0x2190c32116f6)))) (q (q (q (w 0xb0c00046c78be6 0x1e465ff80008587 0x9223d6cb390d8d 0x1b4a124c8a50c86) (w 0xac44e46439a72 0x1f0601588988f63 0x162a3e2c02b1135 0x168a3f0c8610332)) (q (w 0x15b400048038906 0x2043f08802900f 0x1f8642988030332 0x168a401c65b0b9d) (w 0x204e2bd85391c62 0x11344e148178342 0x20ce1018c530b9e 0x20d616986811031))) (q (q (w 0x148c3a689031a65 0x20d44be886309ca 0x20422e81db0b62 0x14e42bd849310a6) (w 0x20d471e884c906b 0x15ec24988530102 0x20de340884c906b 0x20d441cc49710a9)) (q (w 0x251c12a8a8e906b 0xa0c4a88833010e 0x1ebc59987e30f8e 0x1d544fe8bdb185a) (w 0x34cc272845d0f42 0x196c16a88630fc2 0x16c441a88611832 0x15ec29c883903b6)))))) (q (q (q (q (q (w 0x21e249885305ce 0x20e428c88350cd1 0x1fb41bf4087810e 0x201e41a88068fdb) (w 0x38e42a8822f1025 0x21c71788070332 0x15ec29c86030fc2 0x162a043c493106a)) (q (w 0x20d4430808712fe 0x124c42940878af6 0x15ec3d48836845f 0x201c04388191072) (w 0x11744908b068fc3 0x15ec29c81db0b62 0x1e743cf899f0ef2 0x1f844318d33100f))) (q (q (w 0x16c4249885300ca 0x15ec29c883903b6 0xafa043c0871032 0x1a0441047e1839e) (w 0x15ec29c847d1027 0x20cc1de85ac9067 0x20bc00380011902 0x7b40c7800e9067)) (q (w 0x14e452782210c1e 0x1c40b82050406 0x442fb8832831f 0x1c0008127031e) (w 0x7b62bd853903b6 0x66c2fb8681105d 0xedc00380010b46 0x15ec29c89b903da)))) (q (q (q (w 0x228431441ed83da 0x1df43aa87ed05e6 0x49c40942058bb6 0x124c00381ed0102) (w 0x162c43b41ed810e 0x1dc2110c0070102 0x8845b443b78a12 0xfea0f6c1ed010e)) (q (w 0xfcc64089b9031e 0x15ec29c88031526 0xb2c646865b0cc2 0x2a0c3f08a60831f) (w 0x63c0e685c904b2 0x33ea0c7c2cb0926 0x63c165857b0c8a 0x15ec29c81db03da))) (q (q (w 0x1c53a418f810e 0x22620e6c087031e 0x73404081ed892e 0x21c0c780070926) (w 0x63e2fb8a76810f 0x21840e6c0870ad5 0x21140084221824e 0xe9c77445099e1e)) (q (w 0x17a41d3c1c310a2 0x97c4a885710aee 0x175c2ef87af0b62 0x3284367458b9ce2) (w 0x167413285d10b36 0x17a40e483a68b37 0x248c2d885710aee 0x216c427858b0b36))))) (q (q (q (q (w 0x1de43a684351206 0x117427285230ea6 0xeac2588c8e874f 0xef421783e313ca) (w 0x1d4421a899f074e 0x1f1c27285230e9a 0x25fc71b872f10c6 0x213c2bf808105a6)) (q (w 0x1174043885710b6 0xe9e093818d109a 0x8ba2b8cc1b03fd 0x49c42a8221074e) (w 0x22040db4127892e 0x3bc12b422184e2 0x124c0508852845f 0x49c04381cd10c2))) (q (q (w 0x218c72287e2839b 0xe9e26d84e509ce 0x1b622bbc3050d9d 0xdac555458b84de) (w 0x17461ab8aaa8b37 0x42c24487530a45 0x229422e80650b5a 0x333a2d6c5f7117a)) (q (w 0x12142ef82f30bc6 0xea43bf84d51656 0x23fc065811b0df6 0x194580810b1402) (w 0x2046a3889b08ba 0x26ac000826f0b5a 0xb1c00082cb024e 0x21c77f8087039a)))) (q (q (q (w 0x7341638001024e 0x46e35d84548103 0xf3c2d6c50d091d 0x20624980808bb7) (w 0x1ad22f1c5f5105d 0x124000460f86b6 0x1e542e8891a8c8b 0x17dc45245d1850e)) (q (w 0x226c050854a8d6b 0x124c09380870bf2 0x10d621a8c8e8a97 0x208441280a10bc5) (w 0x37c56580108bc7 0x174614385d118e6 0x11747608a0f1269 0x1aec2728c488d77))) (q (q (w 0x28414385d1187a 0x42f180490bc6 0x9bc22e872a8ba3 0x2d4c2fa886d0fa2) (w 0x178c52182870b36 0x1fd434f89968b37 0x21dc03280f50216 0x290c2f1859b117a)) (q (w 0x17445938c4d164e 0x204249854b0002 0x2060e68127010e 0x22ca0e6c5f51151) (w 0x124c44c81cd0142 0x20424b8087024e 0x21e137875c8103 0x202093c28b0ac1))))))) (q (q (q (q (q (q (w 0xb4461b454b8d12 0x166e07d80808ac3 0x15822e8c0490bfd 0x106a2b0c00101ca) (w 0x15442d183b319be 0x17fe0cc85e38a72 0x1a2625c83070e11 0x328a339c6730e15)) (q (w 0x15ca35dc60d0522 0xd3e50c820f069e 0x50a36cc16502b5 0x124c44c41238246) (w 0x1cbe4f785a28e17 0xec23aec5a5023d 0x13543e647718ca6 0x1f4607d8bc48f2b))) (q (q (w 0x20ba004c0090749 0x3ec44d43a59bbe 0x1fb61378a668fc3 0x2221d2c3a51035) (w 0x22605a80af0446 0x2262057c00d099d 0x3c0574223944a 0x114c21583e2801f)) (q (w 0x21a2057c7750e2a 0x339a111c2230d02 0x3074391842b8b72 0x15ec29c872e899f) (w 0x171428589a68e2b 0x1dd629c89ae8e5f 0x125c24980fb1131 0x118411048038102)))) (q (q (q (w 0x15d428985728443 0x416885fe8a27 0x9a40c08da68ae7 0x1b145f585128303) (w 0x175c3d9877f02ca 0x13a426f8d83110a 0x2bdc319834b0fd2 0x201c22e863511d2)) (q (w 0x124c1d185e302fa 0x1ea433085b10a96 0x14e42bd8c8d1916 0x213c0eb804900ca) (w 0x200c28c80810562 0x126643800105a2 0x63424985731899 0x20407d80490afe))) (q (q (w 0x6044da89d08093 0x2ee430189668303 0x6e607b81b8831b 0x88a0c6c18d0001) (w 0x12428c80010926 0x166c111cc871006 0x144e0728e3a8747 0x422b9c32d0cd1)) (q (w 0x35c433483d512ba 0x171c012857503f6 0x38ec0e1824f0b92 0x171c2b9402581ca) (w 0x17a40728e3b0552 0xb4c0248519004a 0xe8c2bf800112fe 0x39400045739006))))) (q (q (q (q (w 0x19a40468c4c8aeb 0xaa41048d55065a 0x17a42ba8e3b147a 0x14642b981db0bc2) (w 0xb4c2cd80491006 0xe8c2bf800112fe 0x14e40128c8a8ae7 0xb4c02488030a32)) (q (w 0xe8c2bf800112fe 0x96428940258ae6 0xdbc0798c3884b3 0x38ec154832d0cd2) (w 0x322c0ed85750bd2 0x15fc169897f04b2 0x200c28c80010102 0x88a012c0250092))) (q (q (w 0x96040802501f6 0x3aa2004c00d0011 0x37642918b3f09d2 0xac442786f50e9a) (w 0x1b241ee8a22801b 0x99417b84b70756 0x27141bd8ea904d6 0x2f5407682b1109e)) (q (w 0x11740068903162e 0xebc58941db8682 0x3764391870d189e 0x1be437e899f0eaa) (w 0x240c5ea8b1703b6 0x226c44f845d001a 0xac4427855901f6 0x3ec3e6400d8682)))) (q (q (q (w 0x1972006c9ed001a 0x320edcb9501ee 0x12440180810926 0x19a43ba854b004a) (w 0xb4c02488030a32 0xe8c2bf800112fe 0x416985fe801b 0x124c62640258afe)) (q (w 0x3471b859b004a 0x3600083a30afe 0x9626d83351989 0x3a024cbf50a41) (w 0x194c03786290946 0xcd40ae42238c12 0x96607982b50fd2 0x3414a808309ed))) (q (q (w 0x79475581d08747 0x172464681d19506 0x1d242d38621088a 0x13042688c7b0b46) (w 0x322c04082b108fe 0xa5404184971132 0x7421d5c3a3001a 0x20415884450b92)) (q (w 0x19220e8c00d052a 0xb9e29c800505ce 0x88c2d282e50181 0x83c2e789070762) (w 0x3062bd85391bee 0x128e237860b1945 0x128c08f85a50e91 0x2c06082090526)))))) (q (q (q (q (q (w 0xb9c0d081e5128e 0xac46468df703a2 0x3414a80830102 0x3872060c57b0a72) (w 0x173c6818b3504aa 0xfec23886ba83a3 0x1724541820f0392 0x3240cd81d1088a)) (q (w 0x194c43486811042 0x14e406086030cc2 0x125c44c8c8b0af6 0x3414a80830746) (w 0x35b441040c18756 0xe8437481c90e32 0x6a417786bb04b2 0x11342e48a83041e))) (q (q (w 0x322c0408449088a 0x20c24b889908ba 0x23cc4a5800d052a 0x11e41d485390af6) (w 0x3261d180c10b46 0xa4c33083150c51 0x1924340800b10d2 0x20c04082b11042)) (q (w 0x15ec29c800d052a 0xb9411185ce83a3 0x39041a741e58412 0x261c0e881e51432) (w 0x1d2430584a305da 0x168c47984790192 0x322c1d580c10e2a 0x14e42bd84971132)))) (q (q (q (w 0x20c04082b10746 0x3a040c00d052a 0x202060c4c509ae 0x134400740818926) (w 0x7466bd80c98982 0xd340f2c9cb17b5 0x17dc006425989da 0x166c2498081114a)) (q (w 0x2063658b54801b 0x310a149c0cb1a6d 0xb4c00042e599d6 0x5e62cf817885a7) (w 0x39ea025c3370095 0x2173c7ab1496 0xb44000431f863e 0xe861fb8ed4869f))) (q (q (w 0x344138403190d 0x28ca1d1c4971046 0x136c2d880c91e0a 0x1fec64a864b1d1e) (w 0x20c432d86090142 0x117424988210746 0x621d5c4971046 0x9d21fdc5990b3e)) (q (w 0xfec2eb85df0b6e 0xf7433786d70e06 0x267c3bc830d01de 0x18402d805511e2) (w 0x34943a787510ea6 0xf0c22e84b90a4a 0xc4c16586e487f7 0x267c07a82e70fbe))))) (q (q (q (q (w 0xf0c1d188310cb6 0xeac41783fb0f86 0x125c41184931042 0x20741bb800d104e) (w 0x139c6f4864e8947 0x16c4262c52309b6 0xe8c418865b0bae 0x208c249882108ba)) (q (w 0x128c3bb8751092e 0x20c432d84c489af 0x124c410845d0746 0x128c3a884971046) (w 0x208c3a889dc898b 0x3662289c4a3092e 0x391416886050646 0x139c3ef879916a2))) (q (q (w 0x1ffc12f851309b6 0x166441284c50b62 0x128c3bb84d70b2e 0xeac41783fb0f86) (w 0xddc40e84931042 0x125c411800d104e 0xb461d188310cb6 0xc8e0ce831d054d)) (q (w 0x14fa1d1c4c10741 0x17bc41643ab8b66 0x128e41783fb85a2 0x1f7a116c2d10459) (w 0xfec4178b5b01e6 0x19c2116c831045a 0xfee0b083610a1e 0x131607183b5175d)))) (q (q (q (w 0x206426d8cd10945 0x128e168882d1456 0x226bc5111d79 0x1444788451395e2) (w 0x20c411684a28a7f 0xa9624882a4845b 0x8b441182d1105a 0xbae22482ea845b)) (q (w 0x11263a389531551 0x307422487ad1031 0x1f7c414881d1bb2 0x17f43c5875516fe) (w 0x112611682d1105a 0xdec1be823b1729 0x2b40238aac8477 0x2b618d807b1386))) (q (q (w 0x209c2d983bd08ed 0x20b411685fd0f06 0xc9c284447785a2 0x81c41644a38f86) (w 0x1124291454b85a2 0x11743ef81650946 0x184c41083d516fe 0x11dc1738755105e)) (q (w 0x8b42fe878b13fe 0x12b4168882d077a 0x4dc06c44498a96 0x5ac1ea85090702) (w 0x36421a882081b3 0xfa4189805100b6 0x2dfc22e86670fbe 0x18bc28c8829103a))))))))) (q (q (q (q (q (q (q (q (w 0x29f425682e70f06 0x17f43c589ff077a 0xb444168477045a 0x12e43e184af0c2e) (w 0x82a06cc54b0892 0x7c105413780b6 0x1c8c09b83e7020e 0x27fc53e878d0d46)) (q (w 0x258436341378f16 0x2ebc1d48a288627 0xef425683130703 0x20b42fe878b13fe) (w 0x146424c83d5001a 0x4fc57c4313801a 0x1d45d7827b076a 0x81a03ac15f13ce))) (q (q (w 0x4fe006882d0626 0x1d5409a8137040d 0xef440e88290f16 0x4de51584e10bfa) (w 0x1c7c3a186310475 0x80c5ee423b9bb2 0x3945dc821b05b2 0x184c11d87c309aa)) (q (w 0x17cc2ae8b8d0002 0x17ec1de8829103a 0x1e0c4c2878d0dfe 0x206c2fe878b0eaa) (w 0x127426d882f0fbe 0x4fc41383e10a4a 0x4dc1de89ff05ce 0x3642fe878b0eaa)))) (q (q (q (w 0x1e2c4ff83bd1436 0x1e2c4ff8a290bfa 0x17bc51583bd0bfa 0xe94180857481b3) (w 0x24f209bc81b0c2e 0x1f7c40c8a47058e 0x1d5407a80fb185a 0x1b9209fc8210dfa)) (q (w 0x4fc1bd83350cee 0x206c09b80e50f86 0x396000882105a2 0xb4407d861d1031) (w 0x2084000882f01ca 0x138c1c440e58926 0x20bc2fb80e4826f 0x4fe33b800081cb))) (q (q (w 0x4c60ae813102b5 0x177211dc28b0001 0xdf2145c5bb163a 0x1de43c686ff1d92) (w 0xac46742e78f12 0xe9606982128627 0x2194c3290001 0xa9c00041918322)) (q (w 0xaae1558000854f 0x21f0c8e50001 0xb1c00042a98552 0xc461888000858f) (w 0x218ec31d0001 0xabc00042ad855a 0x3a614a80e8855f 0x2070c0e10001))))) (q (q (q (q (w 0xa8c00040df81be 0x39e07380008547 0x2167c2cf0001 0xb140004197832e) (w 0xa1e1438000858b 0x2198c2950661 0xa24000429b8536 0x6660cc80008513)) (q (w 0x20cec19d0001 0xa5416b419f833e 0x68614a81a085af 0x2196c32d0001) (w 0x284c000432b8656 0x10d6524800087cf 0x2224ca310001 0xa5417644779442))) (q (q (w 0x110e221800085db 0x2251ca430001 0x28bc00044e1947a 0x15ce4d880008a97) (w 0x22bdcad70001 0x29e4000457f95b2 0x168e55e80008b37 0x22dbcac30001)) (q (w 0x36c00045c99676 0x173e5b5800081b7 0x22f1cb9f0001 0x2d2400045ff97a2) (w 0x107e20f80008c07 0x2302c91f0001 0x2e8c000461d9722 0x19c65c280008c93)))) (q (q (q (w 0x233bcb530001 0x262c0004681986a 0x1b1e55280008d77 0x2381c8110001) (w 0x258c000470d9986 0x1d1e65280008e2b 0x23bacce90001 0x259c00047999376)) (q (w 0x1eb64b080008f57 0x23d4c7a90001 0xa5454448039ac2 0x204670b8000900f) (w 0x2409ce030001 0x37c40004817964a 0x87e10f8000904b 0x2417cdd10001))) (q (q (w 0x2ee400048339c7a 0x20e14a8082906b 0x241bc2951951 0x3ba4000483b96ae) (w 0x20fe62d8000907b 0x2420c9970001 0x1004000437586ea 0x210e6fd80008803)) (q (w 0x233fc67f0001 0x3a0c000484792be 0x1e00380009093 0x2021c0430001) (w 0xf2c000401d803a 0xa5614a8b108797 0x2142c2850001 0xcc0004415882a)))))) (q (q (q (q (q (w 0x159e2b380008067 0x2380c7010001 0x34fc00043d187a2 0x92612480009097) (w 0x220dc41b0001 0x1d5c0004127824e 0xc8619080008eaf 0x282a000c3230001)) (q (w 0x358c1f4432395d2 0x18412641e183c2 0x3a3c064890690a3 0x130c269800e90fb) (w 0x220603281e88987 0x41c34f8719160d 0x228647a8c569107 0x20841bb8b1514b5))) (q (q (w 0x1d84006889d05aa 0x88c32646e98dd2 0x229c30487fb1d1e 0x34840ef464d8cc2) (w 0x6c40c180590b66 0x226c326800d113a 0xd3c1bb8a5b0bf2 0x228202cc2d51042)) (q (w 0x21ec44f82fb0dd2 0x17e444d864d1b7e 0x20841a7837714b6 0x229a02cc05905aa) (w 0x77e19389110dd2 0x32c43d988851131 0x3dc0b084331e12 0xcd41a487e901da)))) (q (q (q (w 0x21ec44f82b501e6 0x18b42cb8911114e 0x16943a481df064e 0x182c2fc889b1d72) (w 0xd3c26a862d0c52 0x20841bb8a5b0362 0x1984006889d05aa 0x319c45341df864e)) (q (w 0x296217dc5b10b66 0x21f236fc6df0d82 0x31c2f6853b0b4a 0xc5412d815305da) (w 0x1bc1c583270f0e 0x3a3c52a86b70e92 0xb2c07983fd0fd2 0x341bb8a5b069e))) (q (q (w 0x31e45386090cc2 0x31a02cc2f300b1 0x16414c425b8dd2 0x10cc0ef87cd022a) (w 0x3b406382b50692 0x96c07b887b113e 0xb5441081b1069e 0xddc52d800d113a)) (q (w 0x3b407b84330dbe 0x31c12d82b50692 0x6c41a7887b113e 0xb54410837714b6) (w 0xd3c35a800d113a 0xe6412f8d2280b3 0x1984006889d00b2 0xad41a488a0818f))))) (q (q (q (q (w 0x16cc69d818302fe 0x4544a287b282ff 0x3cc3f4816102ca 0x60e006889d0362) (w 0x5fa0efc6610d69 0x22740d8887b113e 0x16c4063417f801a 0x229430487fb1b16)) (q (w 0x60c0bf88a70bee 0x351c006889d0362 0xbec063417f83ae 0x1af447782b5066a) (w 0x22740d88a590306 0x31e35a817f001a 0x31c41081df1a55 0x5fe2fc80591136))) (q (q (w 0x6d60da82651291 0x220a0efc6ff0ae1 0x256c06a805b075a 0x13a44818af718ae) (w 0x16cc22e8ce709be 0x175c6b3880a84b7 0x1d343b9837b13c6 0x9ac274825b0dea)) (q (w 0x16cc0da8afd19ce 0x357a0dac45d0682 0xa242f6425b8b62 0x4341fa42fb8c22) (w 0x56c0ab877b0126 0x4461b681110a7e 0x15da1c5c5b70aa5 0x22c1be43ad85f2)))) (q (q (q (w 0x1a74117408b8156 0x39b42c8422f8df2 0x1c7c391822f06f6 0x28221fac4b70962) (w 0xcec36480f901de 0xdec73682611642 0xfd61fa87290c8e 0x1d6459f8d3917e1)) (q (w 0x1a6435186471206 0x1b3a1fec2611cda 0xbcc17b862b0a5a 0x9bc5958e8906fa) (w 0x18247368521095a 0x1d6446c8c2d11ae 0x1a7c35183fd0ef2 0x2234465822f04ae))) (q (q (w 0x17bc3ab422f81de 0x10ce2a688b287fb 0x183a296c0070c89 0x1e54452453f8cae) (w 0xa7a2a6c30105fe 0x12c6f5429f9836 0x30472589c88aef 0x183e30486250c4e)) (q (w 0x3092308c27315f9 0x136c2d3893505e6 0x191e3298d051a22 0x62235bc5b319a5) (w 0x6261bd82611cda 0x2a1236fc57307cd 0xee440146e98512 0x1d865b888a28e93))))))) (q (q (q (q (q (q (w 0x38023cac54d10d1 0x12c44c9480b84c6 0x220e26487c090fb 0x214a442c5ef10c1) (w 0x22450c8eb0fa2 0x231a004c47108de 0xd54325446f8bde 0x177c4e08d1e9187)) (q (w 0xc22472c27108c6 0x1fec5a2430984c6 0x10c16182be8ff7 0x23a62d280c291cf) (w 0xa62477c6cf1d11 0x1a944ba812b0036 0x23d616384008037 0x23de662833519da))) (q (q (w 0x9943aa82f711dd 0x1ac3d0837b042a 0x20c42d98c6f068e 0x209c40e882911ee) (w 0x20b4168881b001a 0x2062035c4e70056 0x1ae3ef806b01fe 0x134403783310e05)) (q (w 0x29cc26b82030412 0x185c309882d198a 0x2084317822d06da 0x185c309882d001a) (w 0xe41b9406f9042 0x8b60ce82ac8073 0x1802168c4d31895 0x2c32269c5fd1796)))) (q (q (q (w 0x208c2368a2b01b2 0x3661bc8821054a 0x339a152c58f0909 0x124c416437988ba) (w 0x2f9447d460181b2 0x36424b882c8c27 0x1bfc5c1806a8e07 0x278c07d87591032)) (q (w 0x208432983b1095a 0x1c0c41180e50c02 0x209a035c0d9105a 0x208440cc00d0806) (w 0x1ac41880d9105a 0x1ae38188230c02 0x13543b888191061 0x20b4072806b0f86))) (q (q (w 0x208c300882101b2 0x3d43ef406b8e06 0x135a381c6011042 0x194c381806f1d76) (w 0x209c39888310c12 0x136c06c882d001a 0x180441080a100d6 0x1ae30088210dca)) (q (w 0x20b403580e51e0d 0x67421a406b81b2 0xb1c2bf8573041e 0x36622985d680df) (w 0x1de43c189030515 0x10ec3e540e58f12 0x10ee07d88a28517 0x119226bc4970922))))) (q (q (q (q (w 0x17cc26b44658a02 0x286050876089af 0x124410f8ab10b4e 0x135c2978169092e) (w 0x169405046018cc6 0x3c241208501001e 0x125c300890f072e 0x182c2978ab10922)) (q (w 0x87c33184c90e2a 0x12443e884d702d2 0x87e2d2800e8143 0x90624b80fb0ec1) (w 0x18a21cbc0ed0cb9 0x135e3048eaf100e 0x18a2280c80912ed 0x1d2300c6271696))) (q (q (w 0x6443cd407581c6 0x182e143883f07ce 0x1a4a313c82500d5 0x5c01c469380c6) (w 0x1ab200bc3eb07c6 0x3dc33740398096 0x10c15d404b81da 0xfae163828707c7)) (q (w 0x29600680a51139 0x29622e8c5d11135 0x23521ecc06507b2 0x376402d866f9626) (w 0x1b963508755020e 0x1ecc3f484630cc9 0xe6c453816b02c2 0x27c44c84d51222)))) (q (q (q (w 0x1984006889d064e 0x1a3401e409f80b2 0x1b440558635143a 0x12dc3488903133e) (w 0x1dcc3bb84df09d2 0x19944928c710efe 0x17c138846318d6 0x1174332403d8b66)) (q (w 0xf43d98aa70fd2 0x244431688a70b2e 0x3444e887b113e 0xe6201ec0590cc2) (w 0x177202fc28102ca 0x9c42318d1f1382 0x3304487805f0f66 0x182445385b31d8a))) (q (q (w 0x164330800d113a 0x17c6608ec48157 0x214c6eb88e50f66 0xa0602c866102fe) (w 0x22740c1876d10a5 0x60e02c806b001a 0xe62231c51f10a5 0xd54633824f0306)) (q (w 0x2ac31285970502 0x14bc18a8787022a 0x1ac44c803d064a 0x27c3e680590cc2) (w 0x2842358852807b 0x33041a680488157 0x3852024c62f0fd2 0x12436387b304e2)))))) (q (q (q (q (q (w 0x14bc51c864d0b66 0x3444e806b018e 0x12b444c80590cc2 0x2202024c0ab007a) (w 0x226403583eb022a 0x2ac01e84ad013e 0x181c2c2804910a6 0xf6006866100b2)) (q (w 0x1dc2024c5d100d5 0x248c63884db095a 0x9bc323845d0b62 0x12401e886900d6) (w 0x41c14b88408093 0x1bfc35186c51656 0x117403281a51652 0x77c3bf409f84de))) (q (q (w 0x31e1378cd31246 0x16cc5a0809f0fd1 0x3444e8049114e 0xf4434806b04de) (w 0x9bc22e8c708093 0x16cc01e886900d6 0x248a04fc00d113a 0x4562d9826f08ba)) (q (w 0x60e006889d00d6 0x1ddc206899f1ad9 0x60c28d8cd3018e 0x1ac43d889f013e) (w 0x22742d9803d10d2 0x12b4483409f801a 0x16c41028c710b2e 0x9bc22e84f70c8e)))) (q (q (q (w 0x182401e886900d6 0xb1c04f88a70ca6 0x3a4434f40498092 0x290435f81070ab6) (w 0x7b204fc26f00ca 0x140c45040498092 0x1ac05288a70ee2 0x124429803d10d2)) (q (w 0x9461440c78992 0x9bc22e806517c2 0x22740d880a5114e 0x124429806b001a) (w 0xf443480c71132 0x28cc2cb860e804b 0x118a01ec3770662 0x117401e886902fe))) (q (q (w 0x8241018a911132 0x182432582550b62 0x88c26d800d14e6 0xf63298e8f198a) (w 0x2ac37883a30a29 0x12632980250c2e 0x21a419f8d5d10a5 0x80c01e87e90092)) (q (w 0xcd45398e8f198a 0x2963298025001a 0x9469583a11ac9 0x31e3298cc51d1e) (w 0x30406382cd1141 0x80c10482230662 0x345398e8f198a 0x3061bb8653004a))))) (q (q (q (q (w 0x22644f1854d13bd 0xdac6898497095a 0x194c30480c11142 0x132468940c1814a) (w 0x30401e865306de 0x1e5438440c78c12 0x344c25680c71132 0xddc060803d06de)) (q (w 0x29605286530c12 0x3a3c42983610fa1 0x294434865305c6 0x1241c1803c8183) (w 0x37540608c430446 0x34052886900b2 0xf63298609004a 0x241c024c5971465))) (q (q (w 0x29606485b109b6 0x3a3c060c64b198a 0x90444c845d0c12 0x100442986531a56) (w 0x31e012803d05a6 0x5fe42184811079 0xbcc3c784ad0e11 0x38d440f886913b6)) (q (w 0x80c104835f06de 0x2264063833502fe 0x100469588530482 0x1824329803d05a6) (w 0x30843a6403d804a 0x16cc24b889913c6 0x3444e803d114e 0xdec43440c7895a)))) (q (q (q (w 0x165c31682f30a5e 0x1e7c37f87790bae 0x226422e86350f46 0x229c2d98497018e) (w 0x31e006889d007a 0x79c36f417f866a 0x2d0c14382b9037e 0x15a4434418385a6)) (q (w 0x214c2d982f30a5e 0xf4453817f0306 0x77e012800d113a 0x18020f3c4390c69) (w 0xe4c13e894d0c1a 0x34ac063834110d2 0x5fc0c1885303be 0x94169803d114e))) (q (q (w 0xd0409f8852818f 0x2a7c31d417f866a 0x64409f8df31982 0x22744298287086a) (w 0x229c0bf82d3001a 0x25dc53287b28307 0x77e37f875f0c2a 0x345426688470021)) (q (w 0x97c3d981a9077a 0x271430a855f12ee 0x1e8c3ce86ff0ebe 0xb4c2d986350b66) (w 0x816006889d02fe 0x1e8c3ce81c103bd 0x65c11d88fb0cfe 0x81441e82af0552)))))))) (q (q (q (q (q (q (w 0x5fc0c182b11142 0xf4453800d113a 0x1984434802505a6 0x5fe063865f1132) (w 0x214a0c1c3410c25 0xb4c2bf41df8ad2 0x340c1889c840b 0x1984434817f05e6)) (q (w 0x60e01e88a7018e 0x15cc0c1820510a5 0x15c20bfc02502fe 0x60e37e87591bb2) (w 0x8160fe858109ed 0x41c35086a30305 0x9fc10280511866 0x117472b87b31ca6))) (q (q (w 0x29143f4887b113e 0x89c16680d305e6 0xbcc52287e91ca6 0x3444e85b303be) (w 0x227c0da418385e6 0x229c006889d10f6 0x37fa0efc17f007a 0x27240ef8853059a)) (q (w 0x29143f481830f9a 0x5fc01e88a7004a 0x17e468e418385e6 0x148c59f8dd909d2) (w 0x1a7c35187790eb2 0x229c2d9887b0c2e 0xc9c3e6817f007a 0x3444e818310d2)))) (q (q (q (w 0x243c02f41df88ba 0x21443d983191142 0x164330802503be 0x5fc3c38315064a) (w 0x60c43483270f9a 0xcd4673405f83da 0x60e68d82bf1982 0x1d642eb898113c5)) (q (w 0x117434f86a30ef2 0xd64660863a83bf 0x9f40d48393066a 0x16cc18c80570306) (w 0x17c01e88a7004a 0x3444e80590cc2 0x15e055889908ba 0x1f343d981df10a1))) (q (q (w 0x3cc3f488df154e 0x16cc012805710a6 0x3444e803d114e 0x164330805f02fe) (w 0x2a202bc0ab1132 0xd1c1bc40598b4e 0x2a645387e91982 0x21ec0da8e5310a5)) (q (w 0x21a4054817f113e 0x227445385b300ae 0xf6012803d001a 0x169c0ca8cbb00b1) (w 0x9402f8581007a 0x960f6817f09ee 0x1aa01ec4611b0d 0xc7c157405783fa))))) (q (q (q (q (w 0x10e02185ce80b3 0x14bc302842116f5 0x2a62f482a880bf 0xaa20bfc19900d5) (w 0x2b141c941838bca 0x2b6a0ccc355041e 0x22d445587b504e2 0x7f62f788d883bf)) (q (w 0x352a0fcc1f900d5 0x2362102c50d0a0e 0xac3e6420986f2 0x89e409806a8447) (w 0x2e92140c4870a5a 0x182c3fb83e1066a 0xdf419a83e0852f 0x1fbc14b806b04de))) (q (q (w 0x1e343c186ff0502 0x124c3f942818bfa 0x1b1453842818502 0x2f6413785fd0f1a) (w 0x1e3437f837d066a 0x1ac3f9826f0bfa 0x1fac14082c5058e 0xa063fa82870922)) (q (w 0x1fbc3fb84030fd5 0x341638401092e 0xa043f4802b0fe6 0x3440dd42818fea) (w 0x182434a41bb9582 0xc660158852852f 0xc96282850b001d 0x90a198caff0c55)))) (q (q (q (w 0xa44178416982d2 0x81627e82048487 0x310a148c16708c9 0xa1c2b342f1801a) (w 0xe0e23a856486bf 0x1daa048c58d0121 0x341b343a38b7e 0xfae0af850886cf)) (q (w 0x2ae21dfc4e3077d 0x35c00d4401801a 0x35e2ce81808037 0x1aa0c0c27d00d5) (w 0x64c035427d84fe 0x6460c8806a8327 0x1aa13bc27700d5 0x1604035427f8506))) (q (q (w 0x10862be806a8507 0x1aa166c2cd00d5 0xb2403542d585aa 0xb3e167806a8593) (w 0x1aa13cc27900d5 0x7ac03541ef83de 0x1a6034806a83d7 0x1aa033c06700d5)) (q (w 0xb140354197832e 0x7c60f8806a858b 0x1aa0dfc1bf00d5 0x70c03541c18382) (w 0x7260e4806a8387 0x1aa0e3c1c700d5 0x66c0354195832a 0x7160e2806a8337)))))) (q (q (q (q (q (w 0x1aa169c2d300d5 0x7cc03541f583ea 0x7ee0fd806a83e7 0x74a035c1f700d5) (w 0x75c0d141d383ae 0x6860eb81a08347 0xb62036c1d700d9 0x75c2c441f783ae)) (q (w 0x10e60eb858685b3 0x2f9a0ebc1d70b09 0x5fc2a944638a1e 0x7560ea806a88cb) (w 0x92223ac2c9057d 0x25c02744cd859e 0x138e2e58d8e812f 0x1dc13e8069016d))) (q (q (w 0xdbc2e3840080ef 0xad4020873c89ef 0xfcc5fb84c489fb 0x71c1648ab2898b) (w 0x23642d888c28a13 0x30a28ace4f181e 0x30a28fc5e10c4a 0x2ea453d452d8cc6)) (q (w 0x14b428f454d8f72 0x131c1fb83f3023e 0x147a2afc497084a 0x147e24b8425098e) (w 0x7bc0ca8af51501 0x228c28f855503e2 0x125c21283b30922 0x7be24b852d0abe)))) (q (q (q (w 0xecc23388e9084d 0x217a0f8c497098e 0x158c07d81a908ea 0x109646283c30b66) (w 0x14a42128cab11b1 0x243c47484270a62 0x146407a89130fe6 0x236223ac98506ee)) (q (w 0x14c42948c431c9e 0x16a40ca842715fe 0x1534389898508ea 0x11d646283c307e6) (w 0x4404a806712f1 0xc7c06f8277010a 0x16dc0008415088e 0xb3c2aa85e90b46))) (q (q (w 0x131c21381ef02fe 0x428a40858766 0x26142aa8aff0bd2 0x11d4389817f059e) (w 0x14c471284190a9a 0x23141e183f7010a 0x131c1d984911146 0x109446c4001892e)) (q (w 0x3d43f9890f02d2 0xf0c2a68713130a 0x37c2424085918a 0x1a4033801108e2) (w 0x5c413f81f1016e 0x169437385a9010a 0x12444518001082e 0x624b84c70766))))) (q (q (q (w 0x56c473809303a5 0x1cc427987f315ce 0x166c251852b11b2 0x231407d885f0586) (w 0x17dc042c171092e 0x217c6eb846b11ae 0x125c24888a301f6 0x6a4474835e82d3)) (q (w 0x9c438e86c514e2 0x16a40b487b90a9a 0x407d885f0786 0x125c24888a3118a) (w 0x1b140be81b682d3 0x153421c871d0aae 0x41e181718f72 0xecc24888a3118a))) (q (q (w 0x155a0dbc169092e 0x7c624b81ef8872 0x375c0f881a10109 0x119c03c842700fe) (w 0x3ec42f8169036e 0xecc24888a30002 0x2942000c497098e 0x10e4137811f0526)) (w 0x1941d983f707e6 0x131c000887502fa 0x125c1d981ef092e 0xf3)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8486533721929878610040),(1,19949194611137382822494212),(3,127008962437172),(4,14161658060),(6,2040039),(7,14631420108),(8,9798992004),(10,1950091625946628101),(11,123624766480033544593907730),(12,12102523333613684621382),(13,15384854802590412783621),(14,864792295807025204),(18,139104932773974),(21,16979533911),(24,17047003262),(25,9335083949869669654580),(28,10810269444492654731308),(29,10551960982613777399815),(30,202317387800593),(33,125907034890292),(36,1067413591336665168),(37,213859441238020),(38,896320791733747847),(41,9445602263833278414911),(43,8560118009300698333224),(44,7121271964953813876788),(46,1477236209624621061),(47,1148557006959288372),(51,79723788034088),(52,79723788017704),(53,8560081975006121230376),(54,9664798761),(55,9335174023510813499444),(57,47193029724323313617874886896212115460),(58,7933027780640057204869),(59,7674624745369370665000),(60,71335109890985051185676329),(64,262473514794756239832709087236),(65,139103723774005),(67,13577366648683569356841),(68,515044717463179285298995593348),(69,53174637196502568512425962432939302920),(70,9408965508355027689662),(72,38085258954455229361668140),(75,7637843850511170732167),(79,463924092295520276),(80,139103321989175),(81,140202430685341),(82,631425893781189597121523490896),(84,1022420481855356980),(85,1139534415145738326),(86,69520577224711166858862737),(87,228705666981956),(89,8486367034860347514944),(96,5192928284428645756642414622941264),(97,138555109081141),(98,9445872500154771431545),(99,9445872513348574822452),(100,16980353230),(107,55530706280489),(108,202317522370639),(109,968361341596360756),(111,10000425012),(112,86321663090740),(114,207266465316911),(115,10000310324),(116,702643465285042229),(129,25994340335143130677428228),(133,15680187379546159652872),(136,347129224992730474656288945580729219186808),(137,12819341489),(138,4685936918816467984425),(139,968376734893375635),(141,7140101464690230811781161137020948),(142,9445872497405053116589),(145,4523522092057984503206996150993036),(147,103365100068916),(152,8191210140077953032334),(153,32038969482774016138928132),(154,193520556695583),(155,193520556761167),(158,869294794445946967),(159,136901949841460),(170,130302598029444),(183,136351656640599),(184,5030621958925841084040307081265193),(188,21104030004188964360348868416266231852),(189,9408807865323961450655),(191,125905154768936),(192,106114751766568),(193,1130506872912248884),(196,435582533303392589543607963695422059651101),(197,10773132750418941878276),(198,139104932306996),(199,138555175993397),(200,95118829191208),(201,95118829854760),(202,125905692565544),(203,90718635196456),(204,633902378359356468307674202284),(205,125905155432488),(206,125905692565556),(207,125905155432500),(209,1026915284114505769),(210,495449289687285801),(211,43985162895368),(218,314468810313172542133776080949),(220,10847144912742865240103),(221,299613528476544798892258222109),(222,1720444882952609847),(223,100617059360808),(224,96218475716648),(225,127005338427432),(226,100616522227752),(227,127005875298344),(228,127004801294376),(230,125359358976096),(232,1148557008704225473),(233,1035923583015108649),(234,4706088535477877643378293350645800),(235,128108541542441),(236,1076482371162357967),(237,5679337152260470594444289525391378),(238,9445881505704490549431),(239,628943061456390936976918126600),(240,6653363282440614524867427883622408),(242,4685909895568496771103),(243,572017633063993406),(244,53332488126472),(245,128104984272936),(246,136903559741526),(249,6789194543930004275240),(250,8560118009300832780328),(251,1116998273120780329),(252,8560118003803140194344),(253,8560118009300832550952),(254,139654620758141),(255,14906410433264178700341),(256,311992928758686608703401328670),(258,1004420928095117408),(259,8120967260),(260,76775939671081947465760830),(261,218257487552516),(262,28790497372),(263,12483674284),(265,11807303351597028188180),(267,7464199112991943486774798014808080),(269,76472675441731484377055377),(271,1139541013222342862),(272,59376379658257),(273,1139528363938881564),(275,127005874356264),(278,8449455560357066211380),(279,8052730667180552387098781711409181),(285,12013690932),(287,128462463042712374295846959),(288,125359426814007),(289,1139516821147476115),(291,1153061707776221399),(292,76170222711481077169332276),(293,14352044306644888551455),(294,153935184896008),(299,119996218165282677155143698),(300,572010484359159839),(301,9408965499556786962543),(304,1441221704109383721),(315,106114751782952),(316,97318524297256),(317,1031445275376517253),(318,97318390079528),(319,106114751537192),(320,6752219967892903854110),(321,136904835899432),(322,8449455563653923258420),(323,12282388532),(324,12550823988),(325,1441218405574623277),(328,9445746396615620681873),(330,85771907293237),(331,1153061709319610556),(333,101716839407668),(334,24696938593),(335,551315923019910383822771350907974771392556),(336,1035927981531652233),(337,103916265185332),(338,12102055019730141175887),(339,846777896962129972),(340,846777896961998900),(341,828760198978109492),(342,846774597487591476),(343,846777896022474804),(347,1477236208484007941),(353,106115288719412),(354,101717106917416),(355,136901614297140),(356,106115288719400),(358,136901614297128),(359,106115287646248),(360,7564011834922329342097),(361,136901613223976),(362,136902151184424),(363,1116998273120780341),(364,136355080077353),(365,13023865234633748037641),(369,1148557007093506231),(370,9445881521098660233415),(371,13909417040961849532464),(372,9408965508355497320607),(373,16040845503),(374,100067571884085),(375,124258908332187),(376,9445881521099935301838),(381,1148542163887808564),(388,122105418765569890686672925),(389,153935184994309),(390,1711436584051908637),(391,307041168527758110209454997532),(392,106115557187636),(393,68177841971287),(395,9408857406568660320428),(396,1139528365683712054),(397,15436669071),(398,106115557072948),(399,106115556941876),(400,77078356079860737182433332),(401,77378373754333815620501661),(402,140202699579596),(404,103915459944500),(405,139100905906228),(406,139100905775156),(408,76473265985273360310304932),(423,136902151184436),(425,1148554809076883639),(426,140200686117036),(431,869295344940531764),(434,140200551833772),(435,8781690635959162945719),(440,864796144030818462),(441,1842008532686258180),(442,1044961019980455988),(444,572017632325910590),(448,12102055022478920261702),(449,1035949974515990675),(452,193520556818511),(453,70126147029240944149037108),(454,1333121018595975206),(459,14943123743887975489542),(461,77380587498735597725876384),(462,84628497113693737793691677),(463,1076419691079778384),(464,1153060608130384091),(465,69825901027375),(466,11807303351597028188189),(467,619045282396224069032445927478),(469,4685936918815528378399),(470,15089999660526313381934),(472,1153061709319749852),(475,9408825870374608822429),(477,255044968012293734396577890344),(479,53332153065480),(485,9335083923479846879284),(486,314473343895699096476005621800),(488,1139528916379344948),(489,876630),(491,126458200178887),(492,463901000940683284),(493,126457663250566),(494,218257487446025),(495,66525151658025),(496,104465954168884),(497,8449478081654409281588),(499,846777897297674292),(501,8117414156583860052102),(504,15053020595190753755202),(506,21103644608692004916113431088352010269),(508,32946955232168386186657838),(509,9408807857625299656851),(510,1134989028707213364),(511,126451018555440),(512,77077802691066369758724286),(513,69825901371479),(514,7464233776522707238867563194990636),(519,1657385141381210181),(521,980554901272097694702830632989),(522,1031425481684066356),(525,8560320677882342178868),(527,68916889231285581740482612),(528,128108608659496),(529,77078356169950321848549463),(533,4685909895568496910398),(534,202316515500080),(535,180326685523973),(537,138546787385430),(538,1121499673590530100),(540,136355080093737),(541,136353804124215),(542,62568921720526575439585416),(544,7637744768020833730696),(545,1153058409375260724),(547,106115557081140),(548,103915527053364),(554,123323420671528301392224322),(555,193522435891277),(561,140202162569375),(562,8560320698773867495464),(565,139103321989303),(567,138553901129830),(569,1139531116677685405),(571,1121496923536261172),(573,137454121533589),(574,8560329705974398378119),(581,7748727289405614060789395989651518),(592,633883637795520632512958578863),(593,140200686051380),(594,292756518183534609),(595,1333091880732508167),(596,1396185707164606511),(607,111233277801860082050605073),(609,14832746653),(610,76473708644072485601452152),(614,76170222711448091618607144),(615,8032148671856153267978860698812478),(617,66526963597329),(619,5192928284427907756267380466221109),(620,7600977380114030616710),(624,828760199582089268),(625,59488632141100814510009097919400132614),(634,105785658223679725256687646),(635,77077544405123038908375199),(636,1135012671898640540),(638,51509734947890912404959554165111144452),(639,9408956494009484279928),(640,69825901346886),(644,9408879915220948369448),(649,846777896961876020),(654,436899747497435206),(659,3579091739246523285552),(663,139101174472756),(667,136354542321750),(669,15436906723),(671,9408978994412817670317),(676,138553900974133),(677,623979815286658157105034461236),(678,1477317026884026438),(679,77078245408419438575182007),(688,1121502421094473780),(693,125356540403766),(694,138550679355445),(695,32038969451239472898392073),(696,6490685541978626338274668043575349),(697,139100905914420),(698,10537312308),(699,2150183025642303247206571399487492),(701,77380661434328480975609908),(703,101167352111156),(709,35738154770452),(711,180333128179791),(712,14905541226988472623148),(713,436875554885640197),(714,9445881522747994464413),(720,12102523333613012975620),(721,1022420481855488052),(725,1139548160517324957),(726,968389382498730143),(727,138554371571884),(731,1022418281489924148),(734,1720444883556900943),(737,13503584176538181550126),(740,9150454321262342078494),(742,131407076245678),(746,1612380483202375750),(749,1040449725517127839),(753,1139516820879081524),(767,990910128676118580),(768,9445872513899270996140),(769,869298094457782324),(770,1148557007965921332),(776,495449289687285777),(778,1441221704109449233),(782,869298640253255708),(785,23624147041),(787,1031427681042202664),(795,15975173130948530479112),(800,4058770141605404352553),(801,58488547095799759462933123253595029532),(802,1026874047126208553),(804,77380587498732847335899188),(812,3800466176181140889641),(814,14943123743886230568966),(818,572013784035098655),(823,7139722649295479706267088868057092),(824,1139542110049198132),(825,252565762797351157964002607108),(826,1585447395251576900),(827,828760199649271860),(828,15301812311),(829,1823994134176776196),(830,8080520668986331078804),(832,81922609283100),(833,118211593625671),(834,139654687866966),(835,176478864670768),(836,563003284097843229),(837,3318029),(839,3318031),(840,3547409),(841,292768063391318033),(843,53198639737299335484866695),(846,3449113),(848,3514649),(849,3547417),(850,3416349),(851,3514653),(852,3547421),(853,3547423),(855,2150183025642303197664776273780740),(857,3350821),(858,138552827101237),(859,13577375652033124114473),(861,9445872513899069415476),(863,26391030841364),(864,3481897),(866,3547433),(868,1783483730447679532),(869,14352044320389790793794),(870,1819512527466643500),(871,1842030525603495980),(873,307041169708493860410606764060),(874,138552894521440),(876,8191223667919399559310),(877,270245117116448776),(878,4697784337),(881,3547445),(882,1062190941012775669417600327700),(884,631419243840446817494164095028),(886,3547447),(887,1823994134915096582),(889,9372080964727183515735),(895,3547457),(896,101167352037428),(898,3252549),(899,3318085),(900,436899745752399932),(901,136904230830166),(902,9187347846801478811700),(903,3318087),(906,9445872513898734166068),(907,3023177),(908,3481929),(909,4058747620308732420134),(911,14942340130748496445506),(912,3006815),(913,14610298737421724516418),(914,3318109),(915,3318111),(916,176480139878479),(917,4612122911576070422557),(918,1441221704109490231),(919,9445881522747994726607),(920,69825901346903),(921,9408956492909435781240),(922,255044968012293734396846424118),(923,1153061707239350462),(927,4612172457769041207325),(929,2555846082063747991168796903096350),(931,66498668580611456309968948),(932,1031445275040849972),(933,53174799168548895386719700154031685638),(938,3514721),(939,1134989028707237940),(941,3416421),(942,76473118411324070645317837),(947,307042076661112988414421516332),(948,77078282130749906077515828),(951,7464194160325460987491691713216556),(952,1148557009912316124),(954,1153058409375342644),(956,3481969),(957,1117012568181407864),(960,1153061709319733421),(962,10537312390),(963,139101174472878),(967,9445872513899271258316),(968,106115154288692),(969,6491064351629503831386682147708934),(972,828762947757178932),(973,1148519072331612332),(980,1148554809747972148),(981,140754468184116),(982,109411407282228),(984,1139537163924217958),(992,1139533865389334624),(994,1139536064412590180),(997,66524816064572),(1002,4685936918814521786416),(1006,138003474841748),(1008,125358687682615),(1014,1441220604597706781),(1016,108205650081547648112312383),(1020,16644751457),(1021,1148557008570138817),(1022,1148557009173881015),(1023,202317522280496),(1024,1585335794821365789),(1025,990907379896852532),(1026,193520556802065),(1027,864795044049289269),(1029,1657381293090267177),(1030,136353803968598),(1031,77380661335251488196714671),(1032,1144015472703995956),(1034,1139528366354800704),(1035,9408623198495705374772),(1045,1441187619047702573),(1047,631425893006340742994898092084),(1049,1139547610493231156),(1050,139100570230836),(1051,619038332069011620116506787893),(1052,136901412257846),(1053,9445872497402972569652),(1056,10331005444224769753096),(1057,9445872513898734010420),(1058,8117414157133750182035),(1059,103366442246196),(1060,9408979012556504358964),(1061,950360687451996212),(1063,1491011),(1064,153935184896017),(1070,66498188942734347585355909),(1075,16913301625),(1081,227057674805342),(1086,2150175606465101724096830399414301),(1088,53332488298516),(1089,1139532216121892960),(1090,138550679904310),(1092,136350046027831),(1093,5679337152260212272467214726217734),(1095,1116972980930379896),(1097,77380587377133459648798865),(1099,140200551743647),(1104,14362787998),(1111,1657368647431487533),(1116,999917328870219911),(1126,1148557008301383839),(1128,227057674805335),(1134,13909844948905871671304),(1136,626473226892776309469433274421),(1137,2892057),(1139,1031430429822206004),(1141,12215107671),(1142,3383639),(1144,3416445),(1145,9335097462319832473764),(1146,1148557009911996468),(1148,9408884439714182652111),(1149,210015244574782),(1151,130868618288730361684992008),(1152,1153061709319864540),(1153,3383679),(1154,981885336094474395),(1155,1148557009912430812),(1156,1445725305683058743),(1158,1157562001754161216),(1159,106115691282591),(1162,2629929),(1163,1157565308677881920),(1164,1157562001888608320),(1166,1148557009912299708),(1170,572013784035213392),(1171,446499648925451104293971846735405886095368),(1172,1157494381789249600),(1173,1148519072331514015),(1174,1148519072331612319),(1177,2892097),(1178,436900845264011305),(1181,1153061709319864508),(1183,202317522141229),(1184,1720444882952658999),(1185,4685968442362645954608),(1189,1044961022799282309),(1194,1153060608666992819),(1195,8449613206687204286623),(1196,27649646686),(1197,262470492037476332793191841836),(1204,104465954168979),(1205,76473708738658527365038268),(1206,9445872497403912134830),(1207,175926223011857),(1208,2545947948336506118150),(1209,105015844151461),(1210,3416373),(1214,1148557009912398008),(1218,3383655),(1219,9335052421375286984858),(1220,140204712927420),(1222,572013781887467568),(1223,15906668685),(1231,3449161),(1232,1010196854899879905402200621122),(1233,436899746759098376),(1234,436900846270726152),(1236,2150190453584585897409895756611588),(1238,436899744946921501),(1241,3449129),(1243,118205620953129),(1250,1441221704109449264),(1251,13909844948905871671337),(1252,139100905914525),(1254,572010484359217183),(1255,572010484359241759),(1260,123157516910679),(1263,194068164886588),(1264,3579091739246523301948),(1265,23623114844),(1268,9445602261634255151261),(1272,436900846270726185),(1273,138551350526005),(1274,436899745752399889),(1276,139650191573079),(1277,138550679928919),(1278,193520556818449),(1279,3514697),(1281,3578983638010448625672),(1282,3579082725450198794288),(1283,105565330792512),(1284,1787965337157812228),(1286,9408839379524223492253),(1288,4685896368825488072733),(1290,1824111786551951389),(1291,67707446749699107198189704),(1294,180326417088553),(1297,436899746759081992),(1299,66526963794000),(1300,180326417088580),(1301,8120967262),(1302,1477237308465381417),(1305,495455339148984400),(1306,125908712800453),(1307,9482747975546707083364),(1311,138553766936629),(1312,53331011903508),(1314,572010483352567839),(1318,436899746758688776),(1319,137454121574547),(1320,216195324518236168),(1321,292768064666238984),(1322,1153061709319880894),(1323,139648580960343),(1324,1333122118241820708),(1327,100615985537171),(1331,1441220604597764125),(1333,1661854653530554376),(1334,421967083977700032731452289480930111832068),(1335,18790916101),(1336,162730942472230),(1339,138555176222816),(1342,180326148710470),(1343,210015244574814),(1344,136350046027863),(1347,1261128856037261320),(1351,106115557081245),(1356,9150589481488032718968),(1357,69824827482160),(1358,193522435891229),(1360,59378191638545),(1367,15237839367831980859495),(1370,463918595743842312),(1371,1044962122310688903),(1373,8560320698771720708229),(1375,180333128056873),(1376,8120508436),(1380,2576128492272046993798201755557932),(1382,1612349146651090982),(1383,1153060609606402205),(1390,101167352037439),(1391,180876575752279),(1392,1657394489109307440),(1393,111230584370045441329168464),(1394,828762948696850495),(1395,8191183131675536392351),(1397,66497856797758229383905413),(1398,262463238002875734110222065670),(1401,194070715285591),(1403,1720444884026351671),(1405,869295895434543263),(1406,495449289687285808),(1409,154488296685655),(1411,180326417072136),(1415,1153061709319749822),(1417,218257487749124),(1419,1720444883154198590),(1420,1139540462862303411),(1421,77380661434346624998064335),(1424,153934379589637),(1425,911230263721344474257608540208),(1429,175926223011881),(1430,123324010841229073163264048),(1431,9408979015306290380975),(1435,869295895434641567),(1438,3088681),(1439,1585336894333083677),(1443,869299739899117598),(1446,235311394046032),(1452,869283249304879120),(1454,108313439338637),(1455,139653278580857),(1456,125356540370998),(1457,725166955476254736),(1458,572013783363887121),(1459,950363987329343654),(1460,136902083264576),(1464,125358687854678),(1465,77380661434360918045065336),(1467,136354743689336),(1468,138555109965944),(1470,14966268001),(1471,69827109330975),(1473,9445881522747390484639),(1475,1396149423549374502),(1477,24025817095),(1478,1612482187558133839),(1482,14905446628856040898589),(1484,1612345295138857007),(1488,20605184100368234123130393486312914948),(1490,227057674805310),(1491,125354929758238),(1492,136349106503689),(1495,120960709066900),(1496,180325276237865),(1498,1441221708136063035),(1499,2435204420304856203268),(1501,1441220604597854239),(1503,1333088032240345093),(1504,1148557008570015937),(1505,120960708673605),(1507,999917328870465671),(1510,120960708026389),(1511,1040435979809603719),(1513,66524816048176),(1515,138551350992960),(1516,104465887019047),(1517,1585336894332993567),(1518,8191178622027521302673),(1519,77378373745326616365891759),(1521,1950128466028929083),(1523,14899929286),(1524,14899929159),(1525,1333157301674344456),(1526,1589891629169811464),(1527,8117535719684710203400),(1532,235851754471504),(1533,8781690634858913194150),(1534,101167352037523),(1538,1139547059999326328),(1539,126456051843159),(1540,554658800159247563837660037256),(1541,1117012568180719693),(1542,138555109081189),(1544,9408965504507206820030),(1545,130307430326404),(1546,125358687887446),(1549,122408425186410819356295234),(1550,119688342092277903713206338),(1551,238048428613670),(1553,10920927390935567114248),(1556,29319919473864322891194376),(1557,123159329734855),(1559,1585447395251560456),(1560,122060220809287),(1561,436900846270316552),(1565,138551350829120),(1570,9445881522747927675086),(1571,1148557008368713906),(1575,99143944944950097314693188),(1578,1396172513696210991),(1579,32038969451244420835147780),(1584,139654620758117),(1585,194071185162320),(1590,24025817167),(1592,495449291499372592),(1594,9335178527112722612397),(1601,732948758531360015135107252228),(1602,138555109965948),(1604,140204712665245),(1609,77380661294714143680905388),(1613,22012264465),(1614,69824827482120),(1615,572017632728301606),(1617,1126026915805282482),(1621,9445881505701604622495),(1624,8301967182757513920671),(1627,8120721449),(1631,1139548160517439645),(1635,130307430326444),(1637,999917328870793351),(1638,125359358943328),(1640,1148557008100139191),(1643,136354744500320),(1646,202317522018321),(1647,138554371571901),(1648,2695489),(1649,138553498476640),(1654,1441187619047645213),(1659,1148557009039925468),(1663,262474118335261271873208705030),(1664,1148518522240155807),(1666,1148557009912447198),(1670,1612345297286389801),(1676,16040902799),(1678,7464233776522707283905759834374210),(1682,53332488536072),(1683,1585336894333091871),(1686,2576128491667288936085707345477676),(1691,124809335308436),(1692,193520556818509),(1694,224855966892036),(1700,14906410433264178700348),(1701,1008926177124515936),(1702,122113314174702019078856733),(1703,1477234009930588228),(1704,544996034964021289),(1709,119687567288493311217205314),(1715,15089914069593136472110),(1718,180325276221481),(1721,10920927384338698674184),(1724,1071984270166999175),(1726,1040453574143393927),(1727,869283249305419806),(1730,66498041341741466231685172),(1734,6004316229888901275515296751599620),(1736,1477237308465479748),(1737,202317320691753),(1738,262474118076966323544475885574),(1745,227056064118871),(1747,162730942472228),(1748,126457663250599),(1749,33551491928950896100589612),(1751,1333091880732368901),(1753,7305658338148032249991),(1754,178676478525444),(1757,14610298723676822274079),(1758,1157564200911634496),(1760,9445881521098123124919),(1762,8191250689517231005831),(1765,14905446628856175190060),(1766,76473782489586229948162196),(1771,106115691372716),(1772,193520556679197),(1774,14905446628856040955950),(1779,633901772863275852881807720476),(1785,105015642783903),(1795,15034138745),(1796,66524816048169),(1800,9371990951566763212966),(1805,235304012013662),(1807,103911969529897),(1810,9150598490336890331256),(1811,9150598493085333971064),(1813,122113314174702019078897693),(1814,58337681405931764137042065),(1818,9408979025202096079020),(1823,196819494035503),(1825,24763727889),(1829,1148555357825917087),(1830,8120967255),(1831,196821105041495),(1832,77078245408419437501218975),(1835,35738154598417),(1836,1040432131183337631),(1839,175926223028241),(1845,175926223011885),(1846,1441187617906696221),(1854,4685936913316963295240),(1859,168797668231353643618377823241895214628868),(1860,123323420585954960468361245),(1862,1148557007965921437),(1863,1153061709319626942),(1865,436900843653070865),(1867,131407076245671),(1868,1076487318427615404),(1870,837764099362381959),(1872,14906410421716555063325),(1874,8560329707621518287023),(1876,6490633543660572011995914073202717),(1880,77078356052819889910890526),(1887,58492522448082075042694697135748079645),(1890,53332622516244),(1894,14906410421716555120693),(1897,16644833367),(1900,122113314269300151913152556),(1901,18790645777),(1907,1842030526073356337),(1909,124807321944247),(1911,1153060608063275196),(1913,136354743648309),(1916,16643792983),(1918,122106193731505510781788213),(1928,8191286718314249969809),(1930,1139536614974398628)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2743080 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x267c34e839d1459 0x249a042ca670df2 0x1941e189b301de 0x38c3ee411f945a) (w 0x236428182e90222 0x23142ec8ae10b62 0x267c08f411182da 0x1ddc0888a80823f)) (q (w 0x9bc04287d7023e 0x1e42cb85a511ae 0x21d4446853d080e 0x231407d885f0002) (w 0x131c1d984911146 0x165c01e4079892e 0x228c46283c302e2 0x47c3bb87b910ea))) (q (q (w 0x14f403c87b904da 0x124445188c5111a 0x125c00088750766 0x994170888a80f3) (w 0xdfc1bd80f904d6 0x1bdc3eb80ef0256 0x25d403e86a10d4e 0x1b7414c87b90dc2)) (q (w 0x1c41e1888d1196 0x1534670896e810b 0x1f5c03e81118f72 0x5fc180808501a6) (w 0x138a042c3c302fa 0x261434e80ef01f6 0x4ae1e186f50df2 0x3ec42f82c50575)))) (q (q (q (w 0x4ac1bd83350bd2 0x223406f8011006a 0x1f43eb85f7060e 0x32c01486dd0f72) (w 0xf0c04285551a6e 0x1e443a88a3118a 0x426383b30922 0x1fca014c49711ae)) (q (w 0x3d437f86910116 0x2ea42a682730e3a 0x14cc2948e250f72 0x1a940964085889e) (w 0x55c08481070d36 0x59c3eb8df301a2 0x39f43dc807d00fe 0x1c40778d3d07ba))) (q (q (w 0x13bc1f8872309b6 0x101c44688cb09e2 0x12ec39884f30fe6 0x13bc42f86cb0e72) (w 0x236407d873109e2 0x109c014861719ee 0x22344658519080e 0xf0c0008875010a)) (q (w 0xecc24888a3118a 0xa61fb8497098e 0x1c63988bb51a59 0xb7419985f70c4d) (w 0x1fc07a820080ff 0x99403880fb10be 0x1bfc533837b04d6 0xc1c44688cb0f2e))))) (q (q (q (q (w 0x1c646b88750fae 0x17dc199862710bd 0x235c43a82dd066e 0x175c38b801880ff) (w 0x1b346d584530e0e 0x9ac132807f12b6 0x232c29e8a6706f6 0x21d43eb8307111a)) (q (w 0x16d406c407f91ae 0x41c06885a0810b 0x214391870507ba 0x267c34e877901de) (w 0x14f403f86f90df6 0x1f5c1e1888d1196 0xc1c038861b0966 0x1c646b88750fae))) (q (q (w 0x121442582c502dd 0x228c2fb817f0aea 0x228c03884970922 0x16a424b88d70922) (w 0x101c01485970b4a 0xecc24b8079118a 0x30a000c001098e 0x1c0b740298106)) (q (w 0x1244451800100e3 0xa44514079892e 0x1e424b80010922 0xa62ba80588003) (w 0xaf419a85e90915 0x240c47681c7057e 0x1e60e282be80b3 0x252a03fc2fd1055)))) (q (q (q (w 0x22e21085390336 0x83a06cc0f30fd5 0xa3415f812b837e 0x42096c79b06ca) (w 0x24b4495828f038a 0x43c74e801082d3 0x55e0ab815b021a 0x2b842ee84590ecd)) (q (w 0x1fc45d2416d8b66 0x1e620b8c5b3130a 0x37cc1f041a182fe 0x37c00841b78322) (w 0x10d42bf857283df 0x1cc427987eb036e 0x3445588f5116a 0x5c437a81fe836f))) (q (q (w 0x4b4240878083e3 0x19ec0f888b50ca6 0x22b443f80f901de 0x6dc00688ab0786) (w 0x188469b42018026 0x252c1dc86070aae 0x17e4454819b0506 0x86a100c1b70402)) (q (w 0x9b626a815f15ce 0x9b43e78a1503e1 0x1a643b98cdd0f6a 0x136c27987eb02e2) (w 0x22b443f85b30e62 0x3d43f5426d8786 0x1a5a149c20102d2 0x9f403d830180ce)))))) (q (q (q (q (q (w 0x57c52f8bdd0022 0x2e407c865c8667 0xccc3e780e903e2 0x1b743da81710d32) (w 0x136c27980cb0fd6 0xa4c45a873104da 0x21fc1e181b70402 0x3a600688ab115a)) (q (w 0x44e15c811303e9 0x3332074c2cd01d1 0x17e02f8d4b1782 0xc7422381bf06bd) (w 0x6de1ed8be682e3 0x114107819100ad 0x11c03540458382 0x141410f890083e3))) (q (q (w 0x8065e087fb0192 0x87e164853f0259 0x18a420e8315106d 0x1824302878f1202) (w 0x74639781d084db 0x8ca022c04503e9 0xa4e0ca807b04fa 0xc562d381950aa1)) (q (w 0x8ae112822b00ad 0xc7610986af19d9 0x3b321cec19107cd 0xf9e09983e18cf6) (w 0x1c0220cc3bd14f9 0xe72212c2c5038a 0x3b321cec2c50656 0x189c3004427866a)))) (q (q (q (w 0x772227c57b073a 0x113a0eec50f06da 0xfc2227c2c50c12 0x85445744679dce) (w 0x7ec0bf8582842b 0x3b41f041fb83e6 0x15721f0c2b1109e 0x24fc208895b0862)) (q (w 0xcf432885b10bae 0xac44278335066e 0x3a238c49d09b6 0x315a0bdc17b076e) (w 0x6a456643b78426 0x60413b881688eb 0x122e1b081610722 0x12bc25a86190edd))) (q (q (w 0x9f40d481f2895f 0x12ee19a8897056a 0x1e6a149c5a70525 0x131e14382c5073a) (w 0x3a271c6090d75 0x195c5e08247052e 0x141613f8e2c852f 0x122a28ac52f052d)) (q (w 0x11a2245c31f059e 0x2dc2208233082e 0x14fc18b40b780f6 0x14244078b670bd2) (w 0x195c1ad82c9038e 0xc5e2e38d788467 0xf540e480671b65 0x13ac25a8466882f))))) (q (q (q (q (w 0x289c5e98339093a 0xce622e87cb1456 0x13d2229c45307e1 0x10de21b85c30e42) (w 0x972284c4d50435 0x70c1b7809904f2 0x107466f41c38b8e 0x6ce0d984a684bb)) (q (w 0x165c2d3825b0bad 0x36ac202425b8c12 0xb0412a81d2880b 0x33da026c04d0ca2) (w 0x91c02f41d38b4a 0x17e317886b1b7a 0x3860708aeb0559 0x138a116c3290459))) (q (q (w 0x1ab464142478caa 0x12e5df804b020a 0x91411e80871b19 0xc1435983ad1b5e) (w 0xdf45e984550236 0x1b1435186ff04de 0x1de43c587550f1a 0x1f8a043c5fd0f12)) (q (w 0xeda08dc365112e 0x332c1f5424598aa 0x18242368e4b1392 0x1064391425589aa) (w 0x1f8c09a820b091e 0x127424383d3109e 0x16c3c5875513fe 0x11b451584db11ba)))) (q (q (q (w 0xc1642a845d0bfa 0x175c2088c6d0e85 0x117442783298b62 0x31d45b043b7893a) (w 0xedc328811b0656 0x26143bc83050292 0x1e0c3c484ad09b6 0x21642fe82071456)) (q (w 0x121c317885507a6 0x2e1a08dc5f30c12 0x1b4c1878a7d0ab6 0x165c04285d71d7e) (w 0xdf4179826512d6 0x127423887cb0516 0x17ec5158a27095a 0x1bb437f86090c2e))) (q (q (w 0x27fc3c189850f1a 0x1e243bc878b0eaa 0x315a042c45d0bfa 0xcf432885b1127e) (w 0x1b32187c335066e 0xa2c33d826514da 0xc3c07687cb06fa 0x21446e805500b6)) (q (w 0x1bfc304846d08ba 0x1e243bc878d0dda 0x17cc42780858bfa 0xa742fd866d0236) (w 0x10662fe87890ef2 0x106222ac5d30ab9 0x17f43c587550c46 0x22b4304830e8833))))))) (q (q (q (q (q (q (w 0x28d4417430f8a1e 0x1354051815f04aa 0x38ac3e783d10aea 0x3b41be867b04ca) (w 0x15402d87b5061e 0x1bfc23688dd00c2 0x22b43c487790f1a 0xacc2b1430f8a1e)) (q (w 0x182419a86510b62 0x11541be44718a1e 0x26141878be908e2 0x3cc3f5850f0f06) (w 0xc3e2fe878d0dfe 0x17cc42784191156 0x10662fd866d0236 0x2c8c36b8b9904e9))) (q (q (w 0x3b42b9821107ba 0xedc328836f112e 0x237403080f30fca 0x18bc51589e309b6) (w 0x1824427846d090e 0x17ec336811b0be6 0x21ac22e886f10e2 0x1e2c3aa8783130a)) (q (w 0x10642fe87890ef2 0x19c034801084eb 0x2eec10a84ae80d3 0xea433a87430672) (w 0x12e43e385f30bfe 0x216408d886108ae 0x1bfc42784870c5e 0x1e2c3aa89ff0f1a)))) (q (q (q (w 0x12b43c48779053a 0x11745158207093a 0xca4327411b8bfa 0x136c24e862f066a) (w 0xbe41f684bc842b 0x1d143648e2b09ea 0xf7433d82650e76 0x3b43e5837d0516)) (q (w 0x154515849d0c5e 0x1e3437f80f300b6 0x854237428b8bfa 0x3cc2f980850516) (w 0x28ac26d88dd0236 0x11b4243820708ba 0x1e0c4c28275109e 0x17f43c48779053a))) (q (q (w 0x17cc1878ce28237 0x46c42a88ab109e 0x12b41d88bd68237 0x9d451589e309b6) (w 0x17f43c5875510d6 0x17cc263411b8236 0x76623681d8842b 0x1a403e824f0161)) (q (w 0x7641c1800f0b9a 0x85408d41d99a32 0x324c1fe84e084eb 0x17cc14382c5084a) (w 0x46c2fd82750cda 0x3ac1f3427596fa 0x46c10a8ce28517 0x1f4180411b84ea))))) (q (q (q (q (w 0x1d603a800f0022 0x1d210acda9091d 0x124408d427582be 0xbe632b8c448237) (w 0xf6c6d4804703f5 0x56a187c48f03f7 0x195c58d43298636 0x1204190433988da)) (q (w 0x21846c28515076f 0x17cc16780f30c5e 0xedc1d843e78236 0x1fd21dbc5150cae) (w 0x17cc16783b707ce 0xd5432843e78236 0xf9e2f783e686ab 0x1eec214827f061d))) (q (q (w 0x127425b80610e86 0x17f45158a2711ba 0x22cc46787d908ba 0x11b431784870bf6) (w 0x213c16783b70922 0x17cc1f3848b0292 0x1eb41c0430f8236 0x17bc1874381877a)) (q (w 0x46e08d85f30946 0xbb44c3875d001d 0x14e430480c91946 0x74632b81d085db) (w 0x441d480dd175d 0x123c1de83d51452 0xa3c00840dd88da 0x71c24782c107aa)))) (q (q (q (w 0xa740428304851f 0x1d5442785f313c6 0x17f43c487790f16 0xc1606c8854810b) (w 0x99421b4085810a 0x28ac22e85df0bae 0x644107430f93c6 0x45e06f8117024e)) (q (w 0x1de03b81510161 0x1de43c58755061d 0x1ed20a8c5fd0f12 0x1e243bc8151007a) (w 0x89425580770bfa 0x9c663800f08d2 0x22c40183b5005a 0x25ac2cb81170022))) (q (q (w 0x52427b8d7d0ae6 0x18bc24385fb010a 0x17cc08d855908da 0x123a016c0c90c12) (w 0x21ac6be80858702 0x46c23680c9005a 0x17f43c589ff0be6 0x278c2568084805b)) (q (w 0x1e2c3aa89ff0be6 0x46c2fe846d1afa 0x123a016c02d19c6 0x46c0168085879e) (w 0xf54374402d88da 0x64415480a90392 0xc7c2ba84c30e8e 0x2a6167846d0052)))))) (q (q (q (q (q (w 0x6440c185c506a9 0xa418f85750152 0x2a62f982cf0236 0x3cc3fa88010f7d) (w 0x2a408d81d108ba 0x338c2fe878b0eaa 0xb408d81d1110a 0x2ebc2c78742822f)) (q (w 0x127425684b713fe 0x17f45158a270f16 0x121c46787d90eae 0x17bc22e884f0c5e) (w 0x52405481d10be6 0x338c236811b1afa 0x46c016811703a2 0x46c2f982270922))) (q (q (w 0x5740058120805b 0x72054c31b07b6 0x45e21282c50eae 0x271a08dc33905f1) (w 0x2b4247415188ba 0x542056cbdd02be 0x54601685fd08da 0x6bc3e783971a99)) (q (w 0x9bc0fb8a71106a 0x21fc45685fb10d6 0x1e3436286a30dfe 0x17a0d7c8550bfa) (w 0xb40d7837703a2 0x54467181510be6 0xfc67f810280bf 0x2ec16f82191352)))) (q (q (q (w 0x29c46d3837d1b5e 0x21ac1378ac11656 0xac443f88ad19a2 0x17f43c686c50dfe) (w 0x121c016805f19c6 0x17dc3ec402d82a2 0xb6248802c80bf 0x13ec26d8a2b10a9)) (q (w 0x14ec1364151805a 0x134432b81d10402 0x28d45d741af88da 0x3cc51587ea844f) (w 0xb428784fb09b6 0x128c08b415182a2 0x5462f98151098e 0x542136c9690021))) (q (q (w 0x2df401641518bde 0x8f44d48d948553 0xdf46d782df0432 0x9bc5958a711b4e) (w 0x128c43582199582 0x2ec07980f110aa 0x1fac43f88ad1582 0x1e3436286ff0a1e)) (q (w 0x13ec15481510bfa 0x6ba016c5f3005a 0xd6403c4151843e 0x8f63878c4e835f) (w 0x1ada154c1bf0f0d 0xa3409542f988ba 0x4ae15d82bf0422 0xc3e27485b906f1))))) (q (q (q (q (w 0x101219cc4e90855 0x1b8c1094355927e 0x8dc60f42138dfe 0x170431c89430f46) (w 0x2e3211bc34109d2 0x277a1c0c7590eca 0x8dc3a085231ace 0x1b4c25e84e908a2)) (q (w 0x117c5f742378682 0x16f21dac7b91752 0x13a4291874d1206 0x97c13a43b788a2) (w 0x9d63088afd0f72 0x4c42fc82271175 0xc6c0058275066a 0x143c0518be7036e))) (q (q (w 0x23142da80f30fe6 0x24cc76641318852 0x2eba13ac33f026a 0x1e1426285a51826) (w 0x13dc6be800f0b56 0x9d43f9850f0146 0x232c28c83770262 0x1c94214860908da)) (q (w 0x92c6b38e6a8263 0x1d6437f8ecd0686 0x1c5c66e4135826a 0xef419987b90a9a) (w 0x217c174848f0b62 0x143c304846d0262 0x1fcc051800f098a 0x1ce43a08725026a)))) (q (q (q (w 0x1b4c25e84291196 0x232c0928617095a 0x23e41764131911a 0xf209ac4210a72) (w 0x3c12a87b91c86 0x1ccc07987f30146 0x28e5f48a7c807b 0x1df41bd825b11c1)) (q (w 0x28c38e89ff0dfe 0x92e20387330c12 0x27fc19a877d15c5 0x104430480a30496) (w 0x217c77984070e66 0x101c2068411007a 0xf646c845d0262 0x19c18089730975))) (q (q (w 0x1f40db8e51141a 0x143c12a815f001e 0x217c16b80f30fe6 0x285a03ec60906ee) (w 0x4ec13c809500ce 0x89c4b585ab0f0a 0xddc1f98ef30b4a 0x76204ac6090a32)) (q (w 0x99404740a3887e 0xdf401d814f0d1e 0x28c32883351d9a 0x1ccc00782550fe6) (w 0x1bfc30488cb012a 0x117429187590d56 0x12201dc3b5014e 0xbd447082650122)))))))) (q (q (q (q (q (q (q (w 0x18241bd837d00fe 0x148c3ac86ff11b2 0x1fe3c2821a8093 0x11b428781c31afa) (w 0x17a42468578811f 0x71c147863f0582 0x3c2e284008123 0x165404884c50e66)) (q (w 0x23c3f9833f10be 0xec2ac8049066a 0x11b428c8377076a 0x127424f88d908ba) (w 0x12b401e83ef0936 0x1ee405687f28077 0x184426d84ed04be 0x23142d9837915fa))) (q (q (w 0x12637f81fe807b 0x1b4c25e83810e4a 0xef44cf8a7c812b 0x2a642eb848f0eee) (w 0x1fcc04a84070822 0x16cc42f803d068e 0x232c09288c5036a 0xf622e846d111a)) (q (w 0x11cc042c085001d 0x101c3f98a99012b 0x185c1a08237139a 0x11b444688cb024a) (w 0x3772051c45d0076 0x16ec522899f047a 0x34e410487f30ea2 0x232c24384db1532)))) (q (q (q (w 0x29e203845d0c5e 0x1d44387899f189d 0x13b45228bdb1dfa 0x2543f940ad88ba) (w 0x101c20680a7015a 0x494243830f0da6 0x1564236888d1196 0xed204ac617007a)) (q (w 0x4427480a7882e 0x12b420384c50da6 0x223446581250c2e 0x2b454c8084815b) (w 0xd1c3f9847314be 0xf4051885f012a 0xf601d846d0c2e 0x374027844b0a2d))) (q (q (w 0x38c1ea841700ce 0x71c1d48baf0f0a 0x2504387885f189e 0x1bfc481899f03fe) (w 0x1d643a68751118a 0x137c29183b5124a 0x117401e83ef0936 0x232c28c84ad090e)) (q (w 0xee249803b0c5e 0x1bf201ec3370489 0x33b2042c72d0dca 0x16c37f82130266) (w 0x148c61987f30eb2 0x223446584db0a1e 0xc7414c409581a6 0x1d6402d86ff0dc6))))) (q (q (q (q (w 0x34c17f85231866 0xdec00d86f68147 0x1c8c0a6820b0296 0x3bcc29e80a309d6) (w 0x117417f888d1196 0x1b8c01e837a8037 0x1d6402d86ff0dda 0x34c17f85231866)) (q (w 0xdec2bb8298807b 0x1bfc3718213002a 0x261c51481090e3a 0xa545d782270752) (w 0x1d0c2188429036e 0x223446588c5007a 0x117404a82ff01a6 0x1f5c00d8ef30a7a))) (q (q (w 0x217c23688d9090e 0x3bcc22e8095026a 0x5623688d90fae 0x25ac1fb81551811) (w 0x9e40548069000a 0x153c1c181b7100e 0x11141b6831b0b9a 0x24201ec60905d2)) (q (w 0x123c1b6803d0116 0x6c3f98ef3002a 0x395c3dc80950762 0xbfc28c837701a6) (w 0x236422e846d0fae 0x1a2c05e8072802b 0x1aa410981ff0cba 0x15402d86ff0d46)))) (q (q (q (w 0x395c2918c330eb2 0x6e22e82ff01a6 0xef44cf85f90031 0x15c424787050df2) (w 0x117400d84db183a 0x54236888d1196 0x1f5c25b84b10fae 0x1cb200ac03b095a)) (q (w 0x5201dc2ff1212 0x10842a840158926 0x5600a80c2807b 0x52039c2830c0d) (w 0x4ac2c840158926 0xa3415d4091866a 0x22ea04acdf3041e 0xfc008838d04f6))) (q (q (w 0x32c0678103006a 0x26cc34e830b020e 0x28e032888d090e 0x1d62054c50d12ad) (w 0x194762852311fe 0x136c056c26f08ba 0x18dc38e4109802a 0x11745d783a91ada)) (q (w 0x35f4032878504de 0x5425688c50212 0x2afa084c7d708da 0x32c47f8baf0e3a) (w 0x2b428d826f013e 0x42400a8065095a 0x34c17f858a815b 0x13da00ac015015a)))))) (q (q (q (q (q (w 0x124c00a40ad8a1e 0x4261978292802b 0x1a4008802f016d 0x86c0a18301021a) (w 0x9f4197820302be 0x6fc04a402f80f6 0x43677582bf062a 0x3a940cd8abb00d5)) (q (w 0x14e423e8e110022 0x22c2035c1c70842 0x124c00a812b8922 0x4c62768ec4802b) (w 0x4ce16583570941 0x83a09ac5b303cd 0x179430685a70266 0x4ce33086290c5a))) (q (q (w 0x1a40a180bf028d 0x375c0ca80b700f6 0x1ee0b5827f0a0a 0x2de4318e8d0f8d) (w 0xafc2f28e970c95 0x1c6461740bf8576 0x13a434f87510da6 0x3b1408380a309be)) (q (w 0x19444688cb095a 0x4c43f98a5f0262 0x28e15881250c2e 0x89c098cccb0021) (w 0x11cc52f813b8152 0x1c643a98bdb0fe6 0x2ebc13d83a9160e 0x11b425680a30196)))) (q (q (q (w 0x28e779845d00ca 0x1b4c38c8759185d 0x137c274869f0d46 0x232c0328ec5020e) (w 0x50e0928617111a 0x58423988450275 0x2ebc13d80f30fe6 0x11b425681430196)) (q (w 0x217c00a8875064e 0x124c4588ef30146 0x1c641de80188147 0x307434f848f0e0a) (w 0x1174762810709b6 0x2234465853d00ca 0x306c184413b88da 0x1947628a510db6))) (q (q (w 0x4ec45d818501a6 0x1f5c069888d1196 0x22c405187d7096e 0xb245ef40a38926) (w 0x9643f9413b84ee 0x9b43c2827a8287 0x52e1648359035e 0x1ae03581c717f9)) (q (w 0x52c3f984ed0769 0xc9c45882c900f6 0x1e1413d801080f7 0x332c60586d28297) (w 0x232c26d84df09d2 0x1d20a6c46d111a 0x1a40a7c90f087a 0x11cc0b0810904fe))))) (q (q (q (q (w 0x12b40a683b48213 0x11cc422814b0212 0x49430b84ad02c2 0x1ec42f8143064e) (w 0x5422e8875095a 0xbc0a7407b9162 0x2114239827f00d2 0x2eba084c161064e)) (q (w 0x50e3c2801110ba 0x37203dc07b1de5 0x2c6446282310246 0x29fc6eb8351070e) (w 0x140e28079057a 0x1fcc27683270016 0x1e616481ae8017 0x16cc31881b90569))) (q (q (w 0x13a460d8d1d0d72 0x3742dd8d1c81bb 0x16e410b40dd89d2 0x2c4c26787230696) (w 0x30cc0de805b00c2 0x1df43d0845d01ba 0x223446586e50dd6 0x22c429e80d30c2e)) (q (w 0x83c3c38c7481bb 0xafc2f2828d037e 0x48e1648359166e 0x12dc09180dd10bd) (w 0x22c403d87d70962 0x1ee256801510ea 0xb2403586651189 0x1ec3f980f310be)))) (q (q (q (w 0x18bc00a887508ba 0x9c5d7407b9162 0x25458c822b0046 0x71c0df85830f0e) (w 0x2cdc03c82bf04da 0x1ec779402386b2 0x2fea03cc4930146 0x23142d8877b038e)) (q (w 0x83c33285d7023a 0x3bbc09d860d0b2e 0x1de41d086290c5a 0x3bca03dcbdb0ea6) (w 0x1e446c89290402 0x185c249801510ea 0x4203cc4930186 0x2562368d7d0116))) (q (q (w 0x5840088dc517cd 0x28e287836107f6 0x376050846b10bd 0x1e400a88750186) (w 0x1b0438c81e0802b 0x1e424a8014823b 0x1a8c5d4824c802b 0x5943dc88050eb2)) (q (w 0x1f5c00a80f30fe6 0x83c04c8a1680f3 0x444878243087a 0x108429c808b062a) (w 0x105c779809984fe 0x214408387b900a2 0x278c3f987590d46 0x1e4069801501e6))))))) (q (q (q (q (q (q (w 0x1e606188b10fae 0xafc2f482eb06cd 0x15341de848f057a 0x8cc0358ef28277) (w 0x30c03c885f0592 0x2bdc428821680f3 0x1e843b18b990d46 0x1b9463887590efa)) (q (w 0x16cc22e814b93c6 0x34c44688cb002a 0x544100878e829b 0x53446c89290c12) (w 0x53630b88c506ee 0x8e16481230045 0x117401186650fe5 0x217c462821f11b2))) (q (q (w 0x1e445887d7029a 0x16cc0a540798186 0x46a091c45d01a6 0x232c091411b8a16) (w 0x5408d88d9111a 0x57208dc8c506ee 0x143424789050636 0x19943f98359166e)) (q (w 0x231442f82c908ba 0x46c42f821f11b2 0x1f5c23684c10192 0x1fca08dc0791162) (w 0xf3c23680f30b5a 0xa3474c85788247 0x52e6eb82b90bd2 0x52c0c980970021)))) (q (q (q (w 0x4ec13f806903e6 0x2ff44f18751133e 0x217c16481c700d6 0x74406483cf0246) (w 0x22c408d801508da 0x288a03cc0c300f2 0x1ee45d4880517da 0x3cc3f9845d0212)) (q (w 0x25e45884d5002a 0x4262768e1b1189 0x2c0a18387057d 0x71c0358bfd00f6) (w 0x1d54481899f0212 0x1fcc693874d0ea2 0x217c164802308ba 0x322426a88d9012e))) (q (q (w 0x1e419388b1002a 0xaa41c9400b8186 0x2932011c2c9057e 0x1ae3dc8ba908be) (w 0x3b437f86a30e95 0x1e63ac833d01ee 0x5417f89e30e12 0x3b3203dc88d1196)) (q (w 0x3b402d867b1b96 0x1bfc109810701ee 0x25e4f187590d46 0x4261a080f707c1) (w 0xf9415982fd09f9 0x1ee45d489f512de 0x1d6437686ff08ba 0x3544f18751133e))))) (q (q (q (q (w 0x223443a8097019e 0x23c03e411b9196 0x46a03ec4d508e6 0xac403e84d51786) (w 0x1fcc08488d90196 0x1bfc37680d501e6 0x21d404b89e30eb2 0x54465888d1162)) (q (w 0x21d403d87d70186 0x15ba03dc8b10016 0x41c11c82e1017a 0xdec1d2812f06fe) (w 0x25b203ec2ff01a6 0x143403a82791392 0x1354239802f17ba 0x3ac3f980c302be))) (q (q (w 0x7fc335867b0172 0x1bfc44688cb0c5e 0x21d445889e30eb2 0x1314336402f802a) (w 0x57c0ee817b0666 0x1fca03ac36d0a1e 0xbc46c80750516 0x84c083803700b6)) (q (w 0x1aa403e87d700d6 0x1d6437f86a30dc6 0x2234458887513c6 0x3492017c0151196) (w 0x40a01bc0550082 0x10644684870292 0xd0c6dd8ddd1cd5 0x282476680410fe6)))) (q (q (q (w 0x35406780370cf6 0x1d6437f885f005e 0x2234458887513c6 0x2c03d80151196) (w 0x14846ec8ac88017 0x1bf43ac83a506f6 0x1a6c35086a312ea 0x26b43eb402f85fe)) (q (w 0xde00588b1002a 0x1944408bcd1445 0x22c400a84d508ba 0x124401b80c30016) (w 0x6c453587fe8017 0x243c1ca40158b66 0x18c1388014806f 0x18e2d8811c8083))) (q (q (w 0xafa035caf70d99 0x60401b407583d6 0x85a01bc9e902c2 0x1aa403e407b95ee) (w 0x6b4535407d8dc6 0x1ca047c80b04c6 0x225a039c2d50cb6 0x124c00540978b4e)) (q (w 0x2e600685488017 0x2f60fa82a100ad 0x16cc4c28475155d 0x231420188b081d7) (w 0x2c451808301ba 0x13941e485008207 0x235c08188748213 0x1243b2410391b2)))))) (q (q (q (q (q (w 0x2c45188cb1c9e 0x1cc4278871f0206 0x228c46b8083118a 0x223446588d90016) (w 0x1dcc2078d908093 0x11643b1898513fe 0x16cc024855d0207 0x235c04188c50786)) (q (w 0x12600588a311b2 0x231402484ef0e61 0x228c46c88d70106 0x1fe2024c5f70016) (w 0x14e401e40838016 0x356c5798e88807b 0x69c02d83dd1a7a 0x117406984b701de))) (q (q (w 0x2bcc291411b8786 0x217c005843a823b 0x2c21188a28247 0x12409180831162) (w 0x1a1c1bf40498186 0x30e06e84988107 0x41c1ee8af30825 0x3bc06984e51606)) (q (w 0x4be120885e8247 0x2dca09dc3691961 0x9dc54741439d1e 0x83a0a5c9e9006e) (w 0x9dc3c3414d8302 0x26920a7c3950732 0x136c49a41518786 0x235c06e887482bb)))) (q (q (q (w 0x229437988c682d7 0x6042d7417b801a 0x5ea02bc0570aa2 0x606024800b0bee) (w 0x2c0c0813d1131 0x34603418582ee 0x148c3a68da30327 0x100c3ed419589ca)) (q (w 0x6544fc419b8fa6 0x614012813d08ba 0x4f60bb80490016 0x1edc3de84030f69) (w 0x1d401141858f66 0xb2c330860706b2 0x1d64351824c8047 0x34c55a40758a46))) (q (q (w 0x19403a84e51192 0x2c012819b0046 0x60422e8049001a 0xafc4c285d48047) (w 0x16cc1e183e90e26 0x22ac44c806108c2 0xb2c1ac8023116a 0x6140bb8173027a)) (q (w 0x8e0058049001a 0x12400588eb0049 0x1d40c0830480eb 0x216203ac02302ca) (w 0x213c01d885b0246 0x66c4fc80b309ca 0x34005802513b2 0x6040c7403b8092))))) (q (q (q (q (w 0xee02480750076 0x3403ac0f50fdd 0x59452b84030247 0x4f6024800b004a) (w 0xbc4f0865d0121 0x24d400d82cd096e 0xbfc00688871182 0x139407c80ef0806)) (q (w 0xbe00680b30037 0x1d6437f86a300f9 0x117403ec11b0a4a 0x232444a88d310f2) (w 0x340cd813d005e 0x2c012803b0046 0x162c074402f8092 0x46e435809185fe))) (q (q (w 0x1cc427987eb02ca 0x22d445587cf01a6 0x340058025005e 0x8e01d80230092) (w 0x124011818f0302 0x53c74981848047 0xb2c09183591126 0x216400d886f0cc2)) (q (w 0x3420180d301f6 0x124005802509ca 0x2c012819b0046 0x27e400dc049001a) (w 0xbe024800b004a 0x53c01dc065034d 0x48e33082cb06b2 0x295c091807d10f1)))) (q (q (q (w 0x34c1e1845d005e 0x6c464889511a6 0x94011800d0336 0x61200dc0490016) (w 0xb2c091889308c2 0x124006800b0cc2 0x34c07d88550236 0x1cc427987eb0786)) (q (w 0x9445a800d1156 0x6c3e780490016 0x63c0c0801b8046 0x21e200dc0490036) (w 0xe9c08e40238166 0x182400680fb10b2 0x1f4426402f88ba 0xbc07d885b10b2))) (q (q (w 0x94427800d08ba 0x1ff2017c00b0092 0x194c6e082e3014a 0x3a3c06440a58c12) (w 0x3d43f7836d09ae 0x194c0058025001a 0x2e0c758411b8092 0x1cd415884db09ce)) (q (w 0xf0c158865310ca 0x14405a87a68247 0x31c4692825f04e6 0x11342568175087e) (w 0x1dc45c182f10b62 0x194c26d84e71a0a 0x48c08e845d0c12 0x1174052811b0786))))))))) (q (q (q (q (q (q (q (q (w 0xbc0058049004a 0xb8c05f402f8036 0x194c006835b0596 0x144406484d6814b) (w 0x1efc0528de706da 0x18bc07d80f50f8e 0x2c012800d0ca6 0xbe00d802f0092)) (q (w 0x242052c0a50091 0x294435409181a6 0x1f3c07d88550122 0x1240058025005e) (w 0x2c35a402f8036 0x15b401780fb0123 0x136c1a940a5805e 0x17dc15888910776))) (q (q (w 0xf0c069803b08ba 0x233c03e403b88ba 0x27cc2fb845d1122 0x200201dc0b90076) (w 0x1f625c89a305b6 0x294024803b0035 0xbc02f802f0122 0x124017818e8037)) (q (w 0x6e02484970036 0x1d2012c0251149 0x21bc33082d50296 0xbe012800d118e) (w 0xe6c39884f31afd 0x29dc486832709aa 0x295a01dc0250806 0xb5401d89190296)))) (q (q (q (w 0x21aa017c02f004a 0x94006802f0046 0x52c07a87f4805f 0xee48b8c8905aa) (w 0x3ec42682cd0259 0xec43b84d50f02 0x9400d802f122e 0x64a017c00b0092)) (q (w 0x1fbc0b0839b0596 0xc9c26a866101ea 0x9400d800d118e 0x2da01dc0490016) (w 0x17e07d88550806 0xb2c09981d70c0d 0xc9c26a866100be 0xc8a02fc125001a))) (q (q (w 0x2d1c48c82cb02c2 0x100c4fd80fb0fea 0x6c02f8a7701ea 0x124017800b004a) (w 0x2b7c5d8403b8076 0x13543b884db0786 0x21bc43b802308ba 0x6c006803b10d6)) (q (w 0xbc0058049004a 0x3bc537867a805f 0x1d6437f86a303fe 0x117427280f90a46) (w 0x17e1cf8a548077 0x1d6437f837b066a 0xbcc26d85970a46 0x194c48e8771120e))))) (q (q (q (q (w 0x221c22e803b1192 0x231c26a800d1182 0x276203ac00d1156 0x1d4201809181d2) (w 0x2de07d8024814b 0x17a05cc0490016 0x136c2cb88a106de 0x194c3b88907159e)) (q (w 0x117405c88630c12 0x9400d80a509aa 0x17e017800b0092 0x6140df81c500fd) (w 0x1354028806103f2 0x43437f842680ff 0x33c07c871d0cf6 0x1fc0d383e901aa))) (q (q (w 0xc42fc88bf0506 0x3452b889511a6 0xf0c02f82cd014a 0x2c012802f00ea) (w 0x1fe22e80490036 0x1fc32987810259 0x17c166801b09aa 0x9401780910092)) (q (w 0x9202fc00b0092 0x12402f800b13f6 0x12141dc8a3e80ff 0x5a449680e30bd6) (w 0x1fc16680f50fea 0xbc03a840311b6 0x29dc00d800b004a 0x110203fc05f0092)))) (q (q (q (w 0xcd412f81590272 0x2cb4288809b02be 0x19ec1b987f51d9a 0x1eec07780f51452) (w 0x18437f899f0ef2 0x1d4c028805500b6 0x147421487590ea2 0x12b426189e31a4a)) (q (w 0xf0c20188db00fe 0x17c44888cf14ee 0x124012801b00ea 0x57202ac02f0016) (w 0x232448e877105e6 0x3446088870076 0x9400d865909aa 0xbc02a80490016))) (q (q (w 0xec32c88c68077 0x2c0248025001a 0x5b201dc02f00aa 0x234435e87731ae6) (w 0x136c2778bdd0422 0x18bc3988a9b03be 0x194455887f04de 0x29542d8864080b7)) (q (w 0x194c483836d0b2e 0x22ac1e1805b116a 0x1fac53b84d5001a 0xec07d80f510aa) (w 0x12400580250036 0x1482005c02f00aa 0x125c005401b8c86 0x21aa005c5f70092)))))) (q (q (q (q (q (w 0x14404c402f892e 0x2c1c6be8b630f4a 0x154c1d480a909a6 0x3cc21085390f7e) (w 0xee23687c90fa6 0x126158884f0dc9 0x1462dc84e90c65 0x1564fe84db11b9)) (q (w 0x332a02dc4db1af9 0x5c388405f8a1a 0x1ec44634017989e 0x1fe055886880eb) (w 0x2292048c1bf0571 0x11ac431407f80fe 0xac46d40998142 0x29613b814c8137))) (q (q (w 0x2e60828db50b41 0x15205fcd7d0021 0xb4431405588be 0xb445240cf90a6) (w 0xb443440d391b6 0x18402a40d590f2 0x22d202ac78b0eaa 0x19ea030c899005a)) (q (w 0x1e0c4c286cd1716 0xb446940e38bfa 0xb444a4105913e 0xac459410d90f6) (w 0x47618c88608237 0x2cfc60d83890e3d 0x1fc44c41239bb2 0xb404c88b480ff)))) (q (q (q (w 0x226a04cc0d300fe 0x3c42096c8bf005a 0xc4c1e941338a1a 0x9ec05481308273) (w 0x227a098c46d146a 0xac03f413d8626 0x26604c80d48297 0x5363ed802d0f99)) (q (w 0x2a0a7c4b51341 0xb44007400b8be6 0x16cc6a841598cfa 0x2c1968cbe82bb) (w 0xd0447d83cc82c3 0x5a408b886082d3 0x1e0c173890304de 0x34c2fe845d1456))) (q (q (w 0x45e0058377119e 0x2c0b9c2871259 0x60628c8e0682eb 0x76a08bce4d022d) (w 0x1a8c4e284a901da 0x1f2c3c686ff0dda 0x10ca076c3410bfa 0x61607d8117822e)) (q (w 0x1d5c1bd81c515b9 0xb1431381a105e6 0x4742fe878d0dfe 0x2c08b8487030a) (w 0xf0c00f80b8831f 0x1e2c4ff8a2d1582 0x1c03a818f0bfa 0x45c2438185023a))))) (q (q (q (q (w 0x2e600588910a7a 0x2cfc6ec80e506a9 0x1de43c5875508ba 0x2bdc36a85b30f12) (w 0x34c448853d0b66 0x17f43c189030fb2 0x22940bf82cf0052 0x45e00580b910ee)) (q (w 0x15c4238ab70021 0x22c232841d19be 0x5fc29c8421007a 0x189a02bc00b059e) (w 0x231c08b886102e2 0x2c05c887700ae 0x22944db86d4822f 0xb0c4fd4117822e))) (q (q (w 0x21dc08b84870492 0x1b3205cc00b0172 0x39457b893f0246 0x1d543c189030b66) (w 0x11743c487790f16 0x49c30f8ca281cb 0x2a404a81178476 0x5a204ac03d0aa6)) (q (w 0x17f43c1890307a6 0x1eac3e741858056 0x12440c7c00b0cd6 0xf4c07681850327) (w 0x213c016802b0bf6 0x45a0c2c3770562 0x1c1c71541178016 0x10b421882650032)))) (q (q (q (w 0x1eac0a68dd91d52 0x1174515866b093a 0x213c2fd8519040e 0x27fc3c686ff0562) (w 0x1e243bc878b0eaa 0xac08283770bfa 0x124445a40198016 0xb429e81850032)) (q (w 0x20400b40198172 0x28ac06880cd09d2 0x376402480e5167e 0x19ac22e87ab0f92) (w 0xac4427802b0bf6 0x17f43c5875513fe 0x1ea00bc00b0a32 0xec2d9823f08ba))) (q (q (w 0xabc02a80cb0092 0x5c29782cf106a 0x5fc29e8519053a 0x1e34376802d08da) (w 0x1e2c4ff87831206 0x2c2fe87890ef2 0xcc13b820e802f 0x332c247848303f6)) (q (w 0x17ec07987eb040a 0xa242d18f1508da 0xabc0738011054e 0x5fc2978127059e) (w 0x2adc0fc403b8016 0xec03dc4210392 0x168c15780e70022 0x21ac29782cf024e))))))) (q (q (q (q (q (q (w 0x5c248800b02fe 0x7ca00bc0190172 0x9fc03484db178e 0x39c3de80111456) (w 0xb3c09382af00aa 0x5c06a80990a5e 0x2e401585fd0032 0x2c016846d02fe)) (q (w 0x68420a81ee802f 0x2c14382c5084a 0xee5ca8d488033 0xb9c3e382650246) (w 0x117433585230f56 0x1e3437f884f0a32 0x2c1bb878b0eaa 0x26424888548133))) (q (q (w 0xac067802d0bf6 0x30ac24740d58bfa 0x28ac034808909b6 0x1ebc00881650126) (w 0x3c5402a80e70fc6 0x20d42d182af16fe 0x14bc1678855024e 0x17f406a884d0922)) (q (w 0x5c09c8019019e 0x5fc05c802b08da 0x27405a40178016 0xfac034853104f2) (w 0x1eac2848163108a 0x88c3d98575065a 0x1bfc43d80ed0c2a 0x2c01585fd0f1a)))) (q (q (q (w 0x3c14887b280ab 0x74c17980c512de 0x15445389890caa 0x1fa40c088991106) (w 0x17f43c686ff01e6 0x12b430240558056 0x32c02489e3114e 0xb3c41a82af0f9a)) (q (w 0x15440a814b0a5e 0xac2fe878b0eaa 0x5c09e817f0172 0x2b743e540558016) (w 0x20541798573037e 0x4742f182c50c4e 0x2e40bf801700aa 0x4c41e840178016))) (q (q (w 0x49c23984d50aea 0x2a405f40558016 0x562034c46d0772 0x2c2ba80898266) (w 0x2c60588176816b 0x54c28382ef0241 0x2ebc09980c8817f 0x24e04980be818b)) (q (w 0x1f3a05fc9b7002d 0xddc07681f7106a 0x2c1588cb70bf6 0x39601583d30922) (w 0x12fc3da80b501b1 0x1eac0c7838f070a 0x4942488835065a 0x1e34362802d0bf6))))) (q (q (q (q (w 0x1e243bc878b13fe 0x21aa05ac00b0bfa 0x30c41ef40d98922 0x2a623683a90152) (w 0x39c00880931af9 0x314005846d01be 0x14e40548033121e 0x1fac0b2815d1156)) (q (w 0x28425f80f30f6a 0x17ec07280b501b2 0x27fc3c686c50172 0x17f43c487790f16) (w 0xce00580bf002e 0x2ec07182f71655 0x2b041308b211156 0x35473680070922))) (q (q (w 0x1e3435186ff196e 0x64c06c800b0bfa 0x2152049c02d0bf6 0x24c248800b0086) (w 0x5c05f83d30066 0x182019c0b90056 0xac05f80330922 0x17ec24c80338172)) (q (w 0x2c8462b40938a32 0x1f3416f8303067a 0x9bc41a8e0906fa 0x21ec2fd881503ee) (w 0x17f43c686a30dfe 0x28600582b10056 0x1f3443d813d01d9 0x5c15881f7106a)))) (q (q (q (w 0x1fc44c80ab0bf6 0x2e401580330126 0x387c4c440a98016 0x226403f80a9114e) (w 0xcc05c802b0126 0x2cf46d340a9802e 0xcb4156817d0bfa 0x862055c00b0aea)) (q (w 0x33437f86c50366 0x21ec2fe8ac10f1a 0x1d405587cd04de 0x2a408e8007050e) (w 0x4f4049807f04de 0x2e401580170066 0x136c45c40178016 0x9dc0e08a3303e6))) (q (q (w 0x31d458c820f0b2e 0x14bc15382890bca 0x235a019c00b02fe 0x2e8203ac0170926) (w 0x1c2406884b701ee 0x278a03fc2f3010a 0x2554256859718c6 0x2c22e82ad0c92)) (q (w 0x1b945a68330810b 0x21406584830902 0x82426f807f08ba 0xce446588c50b66) (w 0x1eac3eb845d0682 0x21d428c862f0cd6 0x64427849310be 0x2c00b807502fe)))))) (q (q (q (q (q (w 0x14e4210809480ff 0xd044e687f300fe 0x6442f817f08da 0x124c03a845d10ea) (w 0x222203fc00b002e 0x64249885f00aa 0x24ea02ac00b02fe 0x118a042cb0f012e)) (q (w 0x223c10a824f03e2 0x9ec72586510a8e 0x18841078897175e 0x124c0bf846d0b4e) (w 0x25aa049c00b0c12 0x214049855508fe 0x3c5419280f30fe6 0x146415685e90512))) (q (q (w 0x5fc093801910be 0x2c2042c00b0926 0x30ac19485cd049e 0x225c046831b008e) (w 0x31d423185a502aa 0x120c2408ccb0662 0x223c07987f30a1e 0x49c02a808501ce)) (q (w 0x6442f817f08da 0x1fc46c86090a32 0x2c00b849300ea 0x6dc02380b080ab) (w 0x2d7423484631ca2 0x34641138baf07ee 0x11e28788970ca2 0x223c0f980670f71)))) (q (q (q (w 0x37c07382a31cae 0x19c412780470196 0x225c7258651180a 0x15cc07987f30a1e) (w 0x154179832d0656 0x146400c885f02fe 0x1fc46c860910ea 0x2c03a8493002e)) (q (w 0x83c18b888e808f 0x22c17d88f3022e 0x11c29c8421007a 0x11b400b807f11b2) (w 0x2c249817f00ea 0x16cc2408032808f 0x11b4462829711b2 0xabc073888f08ba))) (q (q (w 0x14bc0938493059e 0x223c03d800b02fe 0x49c2d182af01ce 0x5c023852f059e) (w 0x2c249817f00ea 0xce00b84930256 0x12dc09486ff0311 0x13a426f8c710efe)) (q (w 0x27c08a85b305f2 0x1bea023c45d04de 0xd044e281a500c6 0x14e4003885f00ab) (w 0x1eac3eb8047118a 0x2234465862f0cd6 0x21d4137851900ca 0x2122023c00b08ba))))) (q (q (q (q (w 0xf440b081f70a86 0x2c304846d106a 0x30a43418a0280c7 0x19e22e80650362) (w 0x121436184ad0419 0x9bc0be85451b4e 0x136c026848e80f7 0x1ec15682f3126a)) (q (w 0xa1c62383cb06ca 0x27c065806710be 0x2c304846d118a 0xa141ea8be6809b) (w 0x6ac43e407b8016 0x293417b83030862 0x9bc2c58a410d7e 0x1fe22e80651852))) (q (q (w 0x15cc042c0ad1111 0x136c03f80cb00f6 0x1c42f81f71852 0x236403187d7009a) (w 0x1d428c845d008e 0x19443a888d1196 0x4ac0058033002e 0x1fca023c493002e)) (q (w 0x1041d587b90112 0x1eac42f838f070a 0x14bc3c888350aea 0x2c06e88b108ba) (w 0x1bbc481806a809b 0x18e52c83d90d7a 0x17a478a8a99091d 0x1df468e406b88da)))) (q (q (q (w 0x7a402484df096e 0x1ac15680cb1d8a 0xf041e3806302fa 0x9a438d87f3077a) (w 0x14f400a81b10756 0x16cc44688cb0a5e 0x1f5c032845d011e 0x37445888c5009a)) (q (w 0x5c03a8033008e 0x2c021404d8016 0x18c026885e80c7 0x89a026c017008e) (w 0x464034406b980a 0x1ac5d78507130e 0x1ae23685db180a 0x39c762805b111d))) (q (q (w 0x11b403580cb01be 0x18c42f82590fe6 0x2c06e88b108ba 0x1d40238033009a) (w 0x80446c4033802e 0x1d400b80331252 0xce249804706ee 0x2c20180711189)) (q (w 0x59c5738572808f 0x217c3f982c50c4e 0x3ec3dc84db09e6 0x2c4628b650e62) (w 0x228c02388b100e2 0x2c00b88d70066 0x13601987f8808f 0x22c432a844f02dd)))))))) (q (q (q (q (w 0x228c02388d9009a 0x5c43a88d70066 0xfc74340478016 0x280c69284dd01a2) (w 0x11741e18151013e 0x2caa01fc065077e 0x1ddc2ec816d043a 0x47c2d984ef0df2)) (q (w 0x14f400388c50e62 0x19464e826f111a 0xcc451816f0016 0x16e00b8875008e) (w 0x2cbc37c811f1189 0xbcc2b984ff1656 0x16c46c898903a6 0x13445884c904de))) (q (q (w 0x223429e8875008e 0x5c46b80331146 0x5c46b80c30016 0x18bc0bd40178066) (w 0x5c53b8033008f 0xb1c0ba87f4809b 0xcc01289fb01ea 0x236a02dc00b002e)) (q (w 0x44a026c05b009a 0x189c09f857304a2 0xa0c169817f050e 0x100c603405b8016) (w 0x94006805b13b2 0x13400b84970066 0x148c471884080c7 0x1fbc07d8859058e)))) (q (q (q (w 0x1394201845d01ea 0x1ae0058065001a 0x1fac09f836300dd 0x1cc407d84f310aa) (w 0x34031806b1156 0x5c24b8033004a 0x218a031c00b009a 0xb4c141897d00b6)) (q (w 0x1a8c420405b8016 0x1fdc50e82c70e3a 0x1be005806510c6 0xfc4f883a71099) (w 0x213c42d87c708ba 0x194c30488f50f56 0x3ec02d80f500de 0x9402680630786))) (q (q (w 0x16e00580170066 0x16c45a88f513b1 0x940268063092e 0x16e00580170066) (w 0x16c46488f5180d 0x34012804d00c6 0x5e0058033002e 0x5a019c0b310d5)) (q (w 0x9742a9404d8bde 0x5c30b8421007a 0x53a02dc00b02fe 0x37c1554063875a) (w 0xb3c014406f8476 0x134c4b88eda8053 0x718016 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,125909182554232),(1,19949194611137382822494212),(3,127008962437172),(4,14161658060),(5,53),(6,2040039),(7,14631420108),(8,9798992004),(10,38387195238923064110817288),(11,1876092),(12,15369429032),(13,7139715221655244075063428449320988),(14,864792295807025204),(17,9371981922918373974080),(18,136903559970902),(20,869284898572501032),(21,16979533911),(22,17114521721),(23,136902083346496),(24,17047003262),(25,8486511185784564539456),(27,77378373745326614755123240),(28,10810269444492654731308),(29,122113314269300151913136157),(30,1062976521021718568),(31,2515281265274554548464194502860829),(32,4685936918813850542097),(33,125907034890292),(34,574460400068223070638363279400),(35,9298280527113097281633),(36,129661980104098591719792660),(37,732890728837653432768869482517),(38,1876089),(40,210015244525647),(41,9445602263833278414911),(42,38386042517325960488997301535348432904),(43,1135034115059884072),(44,1022608294705032899583736995880),(45,1040457423172116520),(46,1477236209624621061),(47,968389382498410631),(48,1008875593884500054),(49,2535563673064669874981211669504046),(51,64987510900721368447770665),(52,8523427204579202424978),(53,1121466132713889833),(54,9664798761),(55,101166076813364),(56,84629271921975329558765574),(57,1148554809546645544),(59,34563498022873369502708616679178412072),(60,106691614588007964855427101),(61,69823915691447921208131732),(62,2535556245424212810780076105187357),(64,262473514794756239832709087236),(65,486432744583692336),(66,5172628537014392699192240507912247),(67,2535600813986079145007360608993321),(71,463914745238724616),(72,7010591510958326538280),(76,62645021659876108029284974688905732150),(77,1143983582907146327),(79,463924092295520276),(80,76472454161846499010863145),(81,9408807857625299656836),(82,106115355779112),(83,41210753650709438510930225324033294376),(86,77077544405119190617677983),(87,228705666981956),(91,136903559970871),(94,574473698252265859756737200168),(96,5192928284428645756642414622941264),(99,9445872513348574822452),(100,16980353230),(103,819724409534857270),(105,1134976383652405334),(107,55530706280489),(109,968361341596360756),(111,10000425012),(112,66497856856305024539598900),(115,10000310324),(116,626472923775638986301167378472),(117,15237839367829363417175),(129,1616852746278461517),(132,572013784035156047),(133,15680187379546159652872),(134,69277353427011),(136,9150233644881674772540),(141,1008874494372872279),(142,963870384137904182),(143,127243242994126700727894057),(145,122416726315824528765763613),(147,103365100068916),(149,136353871233120),(150,1026889992394014806),(151,9150612004984398987384),(154,572016533216821310),(155,193520556761167),(157,8301967178909223223455),(159,136901949841460),(161,77380661434360916971323512),(167,123315045764145496264917058),(171,67102393526067036335349892),(172,62266616406588479379767441),(176,139105000063133),(180,945824577873392795228117065768),(181,1117016410968490048),(183,136351656640599),(184,869298644212678696),(185,1148519072331456564),(188,21104030004188964360348868416266231852),(189,9372081033454109556833),(191,125905154768936),(193,1130506872912248884),(197,10773132750418941878276),(198,139104932306996),(200,95118829191208),(203,90718635196456),(204,633902378359356468307674202284),(205,9371981903127164674076),(206,125905692565556),(207,125905155432500),(209,1026915284114505769),(221,299613528476544798892258222109),(223,100617059360808),(226,100616522227752),(227,127005875298344),(230,125359358976096),(234,4706088535477877643378293350645800),(235,128108541542441),(238,1153061706769293471),(242,4685909895568496771103),(244,53332488126472),(246,136903559741526),(251,1116998273120780329),(253,614087780321131333388574556200),(254,139654620758141),(263,12483674284),(272,59376379658257),(278,8449410521610939695156),(279,8052730667180552387098781711409181),(288,125359426814007),(291,1148557008301170740),(299,119996218165282677155143698),(300,572010484359159839),(304,1441221704109383721),(315,106114751782952),(317,1031445275376517253),(319,106114751537192),(320,6752219967892903854110),(321,136904835899432),(323,12282388532),(324,12550823988),(333,101716839407668),(334,24696938593),(335,551315923019910383822771350907974771392556),(338,12102055019730141175887),(339,846777896962129972),(341,828760198978109492),(342,846774597487591476),(343,846777896022474804),(347,1477236208484007941),(353,106115288719412),(354,101717106917416),(355,136901614297140),(359,106115287646248),(361,136901613223976),(364,136355080077353),(370,9445881521098660233415),(371,13909417040961849532464),(390,1711436584051908637),(392,106115557187636),(397,15436669071),(399,106115556941876),(400,77078356079860737182433332),(402,140202699579596),(406,139100905775156),(412,572010484359356478),(423,136902151184436),(431,869295344940531764),(440,864796144030818462),(441,1842008532686258180),(442,1044961019980455988),(453,70126147029240944149037108),(459,14943123743887975489542),(462,1139511322648936488),(465,69825901027375),(475,69825901371471),(479,53332153065480),(488,1139528916379344948),(489,876630),(491,126458200178887),(497,8449478081654409281588),(501,8117414156583860052102),(504,15053020595190753755202),(506,21103644608692004916113431088352010269),(508,32946955232168386186657838),(511,126451018555440),(513,69825901371479),(523,8523364123394603802664),(525,8560320677882342178868),(527,68916889231285581740482612),(528,128108608659496),(530,100614374064168),(535,180326685523973),(538,1121499673590530100),(540,136355080093737),(545,1153058409375260724),(547,106115557081140),(548,103915527053364),(553,15053020595190955081794),(555,193522435891277),(561,140202162569375),(562,8560320698773867495464),(563,262470492037476332793661702193),(571,1121496923536261172),(573,137454121533589),(593,140200686051380),(594,292756518183534609),(609,14832746653),(614,76170222711448091618607144),(620,7600977380114030616710),(634,105785658223679725256687646),(635,77077544405123038908375199),(636,1135012671898640540),(649,846777896961876020),(659,3579091739246523285552),(663,139101174472756),(667,136354542321750),(669,15436906723),(677,623979815286658157105034461236),(678,1477317026884026438),(688,1121502421094473780),(693,125356540403766),(697,139100905914420),(698,10537312308),(709,35738154770452),(712,14905541226988472623148),(713,436875554885640197),(727,138554371571884),(731,1022418281489924148),(734,1720444883556900943),(740,9150454321262342078494),(749,1040449725517127839),(753,1139516820879081524),(767,990910128676118580),(769,869298094457782324),(770,1148557007965921332),(782,869298640253255708),(800,4058770141605404352553),(802,1026874047126208553),(823,7139722649295479706267088868057092),(825,252565762797351157964002607108),(827,828760199649271860),(828,15301812311),(829,1823994134176776196),(832,81922609283100),(834,139654687866966),(836,563003284097843229),(841,292768063391318033),(846,3449113),(848,3514649),(849,3547417),(864,3481897),(866,3547433),(868,1783483730447679532),(870,1819512527466643500),(871,1842030525603495980),(876,8191223667919399559310),(886,3547447),(887,1823994134915096582),(895,3547457),(901,136904230830166),(902,9187347846801478811700),(906,9445872513898734166068),(908,3481929),(909,4058747620308732420134),(911,14942340130748496445506),(913,14610298737421724516418),(915,3318111),(916,176480139878479),(917,4612122911576070422557),(920,69825901346903),(923,1153061707239350462),(927,4612172457769041207325),(929,2555846082063747991168796903096350),(932,1031445275040849972),(938,3514721),(941,3416421),(948,77078282130749906077515828),(954,1153058409375342644),(956,3481969),(969,6491064351629503831386682147708934),(980,1148554809747972148),(981,140754468184116),(992,1139533865389334624),(994,1139536064412590180),(1002,4685936918814521786416),(1006,138003474841748),(1008,125358687682615),(1014,1441220604597706781),(1024,1585335794821365789),(1030,136353803968598),(1032,1144015472703995956),(1049,1139547610493231156),(1050,139100570230836),(1052,136901412257846),(1053,9445872497402972569652),(1056,10331005444224769753096),(1057,9445872513898734010420),(1059,103366442246196),(1063,1491011),(1075,16913301625),(1081,227057674805342),(1092,136350046027831),(1095,1116972980930379896),(1126,1148557008301383839),(1137,2892057),(1139,1031430429822206004),(1141,12215107671),(1144,3416445),(1146,1148557009911996468),(1148,9408884439714182652111),(1149,210015244574782),(1153,3383679),(1158,1157562001754161216),(1159,106115691282591),(1162,2629929),(1164,1157562001888608320),(1170,572013784035213392),(1172,1157494381789249600),(1178,436900845264011305),(1189,1044961022799282309),(1196,27649646686),(1218,3383655),(1219,9335052421375286984858),(1220,140204712927420),(1222,572013781887467568),(1223,15906668685),(1231,3449161),(1233,436899746759098376),(1250,1441221704109449264),(1255,572010484359241759),(1260,123157516910679),(1265,23623114844),(1277,138550679928919),(1279,3514697),(1281,3578983638010448625672),(1282,3579082725450198794288),(1283,105565330792512),(1284,1787965337157812228),(1288,4685896368825488072733),(1294,180326417088553),(1297,436899746759081992),(1301,8120967262),(1302,1477237308465381417),(1306,125908712800453),(1307,9482747975546707083364),(1318,436899746758688776),(1319,137454121574547),(1320,216195324518236168),(1321,292768064666238984),(1327,100615985537171),(1336,162730942472230),(1339,138555176222816),(1344,136350046027863),(1347,1261128856037261320),(1357,69824827482160),(1358,193522435891229),(1360,59378191638545),(1394,828762948696850495),(1398,262463238002875734110222065670),(1405,869295895434543263),(1419,1720444883154198590),(1425,911230263721344474257608540208),(1429,175926223011881),(1439,1585336894333083677),(1452,869283249304879120),(1455,139653278580857),(1456,125356540370998),(1457,725166955476254736),(1460,136902083264576),(1464,125358687854678),(1467,136354743689336),(1468,138555109965944),(1491,125354929758238),(1496,180325276237865),(1498,1441221708136063035),(1499,2435204420304856203268),(1511,1040435979809603719),(1516,104465887019047),(1521,1950128466028929083),(1525,1333157301674344456),(1532,235851754471504),(1542,138555109081189),(1544,9408965504507206820030),(1545,130307430326404),(1546,125358687887446),(1553,10920927390935567114248),(1556,29319919473864322891194376),(1565,138551350829120),(1578,1396172513696210991),(1584,139654620758117),(1590,24025817167),(1592,495449291499372592),(1601,732948758531360015135107252228),(1602,138555109965948),(1613,22012264465),(1614,69824827482120),(1615,572017632728301606),(1621,9445881505701604622495),(1624,8301967182757513920671),(1635,130307430326444),(1638,125359358943328),(1643,136354744500320),(1647,138554371571901),(1664,1148518522240155807),(1670,1612345297286389801),(1682,53332488536072),(1692,193520556818509),(1694,224855966892036),(1703,1477234009930588228),(1726,1040453574143393927),(1737,202317320691753),(1765,14905446628856175190060),(1766,76473782489586229948162196),(1772,193520556679197),(1785,105015642783903),(1800,9371990951566763212966),(1811,9150598493085333971064),(1818,9408979025202096079020),(1823,196819494035503),(1829,1148555357825917087),(1831,196821105041495),(1836,1040432131183337631),(1839,175926223028241),(1846,1441187617906696221),(1872,14906410421716555063325),(1876,6490633543660572011995914073202717),(1897,16644833367),(1900,122113314269300151913152556),(1916,16643792983)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2743080 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x119a014c00b0051 0x167c26f87a317c6 0x4d44c6892511f6 0x117419c88cb118a) (w 0x1084034846480eb 0x1f5c06d80750a72 0x9641a087f30d12 0x117400b82b1109e)) (q (w 0x1d6005804d1162 0xbcc655815f0221 0xb942f282ad045a 0x1fcc2878463077a) (w 0xddc336817f01e6 0x1d446c80170c2e 0x1f5c005804d0aea 0xdc439b407f809a))) (q (q (w 0x28d419285af00d2 0x16c232841d024e 0x14e4210803d11f2 0x2c0bf80170c2e) (w 0x16e07b8792807b 0x1fc34480791001 0x19b403a88d9007a 0xac4427861706ee)) (q (w 0x22c422e80171196 0x137c0bc403d809a 0x24942de88fb0bae 0x1d6158884f0b66) (w 0xef418d86d90a99 0x1fcc1b0850f08c6 0xc3403a88d901e6 0x23c4481899f0ef2)))) (q (q (q (w 0x1d3c3a687510ea6 0x1f5c46284b91002 0xf443a802900ae 0x5c30b88b108ba) (w 0x2c02688cb02fe 0xa602688a30922 0xa201ec00b00dd 0x19402a402981f6)) (q (w 0x112202ac26f08ba 0x15446c807b010a 0x136c03388c50a72 0xac41bb8c2903ee) (w 0xa42ba846d00ca 0x1f5c24888b108ba 0x327a02ac00b009a 0x199c12f8b5900a6))) (q (q (w 0x5412c80410b66 0x117403286170c5e 0x14e00581b1063e 0x67c4a585e90559) (w 0x236407987f30146 0x5c2ac843900a6 0x124445885750052 0x1f5c02a8875063e)) (q (w 0x130a029c00b009a 0x36c03485ff0bb6 0x117423682590fe6 0x23143eb84911162) (w 0x15e005804d00a6 0xab426185e51821 0x28c287819f04f6 0x236407987f306c2))))) (q (q (q (q (w 0xc7c02988c500ae 0x1f5c2ba805510ea 0x320a029c00b009a 0x7c37786c50d62) (w 0x29345118759078e 0x6c422e89e31a4a 0x194158884f0a7a 0x14c00b84b90052)) (q (w 0x144339401f8016 0x334068890301ee 0x278c69281e90e9a 0xa403282b1109e) (w 0x7c02980170972 0x1fca00fc04d1146 0x34941de80f308c6 0x5c25c801f11b2))) (q (q (w 0x228c029802900ca 0x134451812b009a 0x1b4027401f81f6 0x72c04e83d702b2) (w 0x504087820f0276 0x2c0b184cb0aea 0x7c00c885e8053 0x18c638404f809a)) (q (w 0x11742d987d5076e 0x2c0788bb680a3 0x14446c81dd0fe6 0x19b42c9872b011e) (w 0xddc137809f08ba 0x223446580170c2e 0x1c462804f00ca 0x217c45184911162)))) (q (q (q (w 0x146005804d003e 0x14443a82c307c5 0x7c026885f050e 0x14e77c80518016) (w 0xa1c01480e1111d 0x2c0b18a5f0996 0x55c00487488053 0x40b184cb1962)) (q (w 0x389c01484490016 0x15d411680011be6 0x121c0278007050e 0x22c400f885f00a2) (w 0x2a04005804d00a6 0x47c37c87ed0fae 0x223400b853d04de 0x217c00388c5009e))) (q (q (w 0x2c0268051003e 0x845f588e68003 0x28b45d884090102 0x3ac27786bd0e26) (w 0x232c29e8731193a 0xf0c0278065111a 0xb0c00388c500a2 0x13442f800110ea)) (q (w 0x2362003c00b003e 0x443a80070946 0x2c026801f10be 0x2eda003c4930003) (w 0x280c3958593078e 0x1542004c45d013e 0xe2c2db83b319be 0x7e00580170c2e)))))) (q (q (q (q (q (w 0x13e4395825f0179 0x117400f85750f9a 0x5fc16982830836 0xddc00680170c2e) (w 0x1c00084971132 0x9bc00440218016 0x226401081b100ca 0x1c429889d092e)) (q (w 0x213c000800d002e 0x9dc02240098016 0x4420d8311088e 0xa0c01e886906ea) (w 0x40bf849305a6 0x1bbc52640218016 0x1b3c18f814f0f9a 0x9a40b283910d9a))) (q (q (w 0x1ecc1e083c704be 0x1174020871b002a 0xd2419a8065113e 0x327c1a687e90696) (w 0x5600581b10b66 0x1c340c182890331 0x15d42b0831f033a 0x2c000865b069e)) (q (w 0x1d64362804a8053 0x1f3425c8a9d149a 0x117400a88a70052 0xd3c24b80651132) (w 0x214c44e88690362 0x14f40048021000e 0x213c000800d002e 0x2607d80078016)))) (q (q (q (w 0x15d422e807d0f8d 0x216442a83c3003e 0xa0c20d84970012 0x213c00b817f05a6) (w 0x2c000800d000e 0x164c69e814e802b 0x27c22e83bf1346 0x7e13780650786)) (q (w 0x54003884f002e 0x4006885910b6 0x400488390012 0x1c643a98a9c802b) (w 0x1cc0148a1d0f8e 0x5c1e1840310c6 0x21340068859000e 0x20e400080150012))) (q (q (w 0x72003c0010012 0x124c44e809f0196 0x4163800d06ee 0x2600580070032) (w 0x24249804310d1 0x260058001000e 0x5600582c702e5 0x2c16385750039)) (q (w 0x66c00a87be8043 0x117407a872b0042 0x6400b837704de 0x40038009001a) (w 0x3d400a87e48053 0xa4021800d0046 0x2c00380010012 0x424981ed0013))))) (q (q (q (q (w 0x47c37c87ec802b 0x9bc3f787e70f7e 0xdf40d48ae48047 0x1a8436086fd14e2) (w 0x3d401188410d3e 0x3429e80650042 0xa1c00a826f06ee 0x6400b8001058e)) (q (w 0x24017800b000e 0x2c00380430002 0x1e00582a68003 0xd3a004c00b0555) (w 0x2c15640158016 0x6600582ae802f 0x37a011c00b0ae9 0x2c07340298016))) (q (q (w 0xf6005818a805f 0xa6a020c00b050d 0x2c29740438016 0x12e005832c808b) (w 0x1122026c00b0869 0x2c23b404f8016 0x14e005844680a3 0x128a02ac00b0885)) (q (w 0x2c2a540578016 0x19e005857280c7 0x1da2034c00b0b91 0x2c2f1406d8016) (w 0x1ce005860280df 0x181203ac00b083d 0x2c30e40798016 0xe005800280f7)))) (q (q (q (w 0x19da03ec00b0c89 0x2c09f407f8016 0x21600585128103 0x1dd2044c00b0e29) (w 0x2c3d5408b8016 0x23e00587a8811b 0x20ca049c00b1021 0x2c41d40958016)) (q (w 0x2760058840812f 0x210a04fc00b11e9 0x2c0c640a38016 0x2ae00588468153) (w 0xd7a00ec00b0039 0x2c1e840b18016 0x2d600586808167 0x20d205cc00b0641))) (q (q (w 0x2c16340bb8016 0x30e005831e817f 0xb3a062c00b05a5 0x2c14040d58016) (w 0x31e00580c681b3 0xb1206dc00b032d 0x2c0c840dd8016 0x38e00584cc81bf)) (q (w 0x1092072c00b0739 0x2c0b840e78016 0x3b600581fa81d7 0x21a070c00b01c1) (w 0x2c12340878016 0x3c653b88d68017 0x202030c0611161 0x17c443a4105866a))))))) (q (q (q (q (q (q (w 0x2dda087c00110da 0x45600081138bde 0x2e9c00080f316c1 0x115c14f86cc822f) (w 0x47e0008b768233 0x1246ec80d10cdd 0x135403a40498eaa 0x42090c0010096)) (q (w 0x42042c0ab010a 0x22092c029005e 0x212004c02f01b6 0xafc0df81c500ce) (w 0x37402080e51be6 0x44014801c824f 0x10406e80e70012 0xa672c8066803b))) (q (q (w 0x2644308bb50231 0x9ac13283d302d2 0xb9c37f89030eaa 0x28ac3c687830f16) (w 0x18bc03e85fd08ba 0x48a04cc001109e 0x466750879311c6 0x462091c0490df9)) (q (w 0x48c4e2826501ee 0x1f5c0468c0c8233 0x217c46588bb0232 0x213c317866b0132) (w 0x43c0008cd70002 0x403e801c8133 0x22c2087c001199a 0x26400e810f00fa)))) (q (q (q (w 0x36c00c40998002 0x212087c01101b7 0x35402080e701d6 0x39e0008117010b) (w 0x3543ec8667006d 0x37c05e403780f6 0xe442c1835d121e 0x2d8c3d2827f082e)) (q (w 0x3541bb803500e2 0x17f43c686a3109e 0x2d408740718002 0x2ac01b80bb00e2) (w 0xde04280d500f6 0xbe008802f01b5 0x1e243bc829d0091 0x18bc01b85fd0f16))) (q (q (w 0x2640738085109e 0x404c808516c2 0x2ac01740378bde 0x401b8ccc805f) (w 0x13541c78074806f 0x30c23680bb011a 0x1f401b40718002 0x2dc40008ccd0002)) (q (w 0x45bc40378002 0x1c44514075806e 0x1c604c8075006e 0x217c1a6845d03c9) (w 0x22c43f984ed010a 0x11b402f80c880f7 0x249405388c4810b 0x216017808508ba))))) (q (q (q (q (w 0x29402f80ed091d 0x35f406a83f905ba 0x175c024877c80bf 0x23142d983a300be) (w 0x136c26f84e91afa 0x11b4017845d010a 0x11445d88cb111a 0x40a4806901aa)) (q (w 0x1d445188b100f6 0xdc03887d70132 0x401b88b100fa 0x92024c493006f) (w 0x124000889b0bea 0x7140924037806e 0x19c0174049857a 0x17e06e81bf038a))) (q (q (w 0x34e400d82570e45 0x1a60008c848037 0x99c18183f50a4d 0xcec364407189ca) (w 0x2c5c00d4075868a 0x1ca4481869d0eaa 0x98437a86f90dfa 0x13940778a110d92)) (q (w 0x8bc038807500e2 0x6e465888d09ca 0x1c643a802b10ed 0x217a03ac0e311ad) (w 0x37c00c407b823a 0x17c07280b0810b 0x29607d80368133 0x445d87c51179)))) (q (q (q (w 0x25c11a803a814f 0x2cfc290871f095a 0x42422d86f50e9a 0x394272892510e6) (w 0x231402c89588077 0x223446587d70076 0x374034802b011a 0x1c4317866b09ca)) (q (w 0xdc24380a500f6 0x23400d87d68077 0x1c401d80690056 0x45401b862f0cd6) (w 0x3420188b68037 0xcc01b403b8002 0x273c06c4033801a 0x39415c845d1be6))) (q (q (w 0x3442c804100be 0x5ec0198403018a 0x6c052862f090e 0x6c01b806b006e) (w 0xee2fa803a8067 0x6e01b801b0066 0x1ec02f8afb1501 0x121c03a802b01f6)) (q (w 0xae00d80d5006e 0x2162019c487008d 0x3ec20188c70132 0x6c01b802b001a) (w 0x11e76980368057 0x3401981d70129 0x6c01b802b008e 0xec023401b8002)))))) (q (q (q (q (q (w 0x263200dc0370036 0x3a41378081066a 0x3445580a510aa 0xdc08d88b11166) (w 0x3bc1b9402b8036 0xd44ff83f1085e 0x13c427787630206 0x1cc472783c3005e)) (q (w 0x11400a808b03ae 0x16cc015886b121a 0x22cc458800d1156 0x21fc01b88a90236) (w 0x56000801b115a 0xae02080490125 0x6c45485f50029 0x6e24880158002))) (q (q (w 0x29a017c0011136 0x540178487092e 0x125c00a402f8bde 0x401788bb0067) (w 0x31c451402f8be2 0x5c11481a2806b 0x4011814701c2 0x1045ec8692806f)) (q (w 0x61c252403b86d2 0x1b242c88a090dde 0x245473640478676 0x9440640499846) (w 0x17d4000801b1136 0x6e000801b1136 0x121c00a8497025d 0x166000802f0036)))) (q (q (q (w 0x6a02fc02f16ed 0x49c3f9806981ea 0x5428c80f100b2 0x167476c406b805e) (w 0x40c320871f0dfe 0x393c1e184ef0eca 0x223446585b30e62 0x1ac1378a9b1176)) (q (w 0x6c00a802f02d6 0x304c54340718002 0x179c37c862b0d3a 0x19c708837d0bc2) (w 0x73c5e78e59066a 0x1324020862f000a 0x1d60008059002a 0x2cac1308aed020d))) (q (q (w 0x3e43eb86ff0d46 0x11e464d81210e3a 0x5ac44688cb0752 0x5428c80f100ca) (w 0x22e017806b0036 0x236000804b1b99 0x18ac0be85970441 0x132402c8041002e)) (q (w 0xf140234093802a 0x44411a803b019a 0x24c17980670b16 0x22c3ee808d0fae) (w 0x1d4092888d1196 0x231402c806901b2 0x9bc16c806500e2 0x1ee423080d702d6))))) (q (q (q (q (w 0x146407884c91176 0xbc00a806b0036 0xa4316403b8002 0x1640208aa10b2e) (w 0xbcc2cb8082808f 0xea43ee86290c4a 0x118401d8535008e 0x36403a81250f72)) (q (w 0x1c4462805900d2 0x1ac13782d900ca 0x1464078816b0992 0xee000802f002a) (w 0xa602c80410051 0x1b0437786fb1db1 0x1240f18a5101f2 0xfac00b87d702fa))) (q (q (w 0x1d4092803b0052 0x1c4462806901b2 0x1ac13782d900ca 0x1464078816b0992) (w 0x164020801b002a 0xbc45d888d1196 0xcc000805f0002 0x22ec33c812c802b)) (q (w 0x229a00bc0150002 0x17c400b401b8922 0xbe444885e8053 0x9c101822503a9) (w 0x10c6098cc7000a 0x405d80b302c2 0x278c27a85228067 0x31b43c986a30eb2)))) (q (q (q (w 0x3a84393845d1c7e 0x315402d403b802a 0xec3b286ed0d46 0x12c43a1403b81ee) (w 0x31b44f185231bb2 0x1bd437e89850eaa 0x52401987d70076 0x160c030845d005e)) (q (w 0x14ec23684910bda 0x1824465884f0ab2 0x2364451885f11ae 0x3ec00080150052) (w 0x5c2fa802910be 0x440368a4e802f 0x5c1bb801c8023 0x1041b58090802f))) (q (q (w 0x494008401d81ba 0x440e282bc8023 0x374020800900fe 0x545af4009803a) (w 0x17c409640118002 0x433c8001002a 0xbc2ed84d8803b 0x304c20e8145000a)) (q (w 0x2cc0b0804b131e 0x5c462860909aa 0x2364451802308da 0x303400a8001003a) (w 0x16000801d1176 0x1ee401e80391cbd 0x1d6c4c380770a82 0x4c013800f08d2)))))))) (q (q (q (q (q (q (w 0x10a40578211044a 0xea46638c13083a 0x12147548597131e 0x12b425b84b10c56) (w 0x2b403386091176 0x11b46be812506ee 0x18407987f30a1e 0x143eb88d70922)) (q (w 0x236442788cb10be 0x744518017118a 0xe5a007c0150002 0x278c3ac86a301ee) (w 0x232c4278ea1001e 0x18400287d710be 0x5400e88a30922 0x12c41528742801f))) (q (q (w 0x37644f18523095a 0x1be437e899f0eaa 0x143c6be8125001e 0x18422e80f30fe6) (w 0x232c427846d0922 0x1f5c00b88c510be 0x7446c88a3000a 0x1600e811f002a)) (q (w 0xebc3a8899f1a9d 0x3a84754867b026e 0x12c425b80fd0202 0x122415b8372801f) (w 0x1d5409b852307e2 0x3c37c86fd133e 0x40422e84b70962 0x3b4c002400f81fa)))) (q (q (q (w 0x121c12040138a32 0x217c00988b1000a 0x2322002c001003a 0x400a853b0012) (w 0x4c0e382bc8027 0x374020801706ee 0x21471a4005800a 0x302009c001018a)) (q (w 0x194c304836f1c96 0x28c2408012802f 0x12009c01700ce 0x218c07d80150d0a) (w 0x124c05b4017802a 0x9e002802390c2 0x124c063801311d5 0x117401386090ca6))) (q (q (w 0x2262009c005002e 0x4c249849713b2 0x124c0024013800a 0x5c60a8012802f) (w 0x4c2b580fb0002 0x31401540138002 0xddc00480050026 0x4c002800d0a76)) (q (w 0x2d7c46c40058002 0x1e2009c001002a 0x235c00bc0b90902 0x4c2fa800110ea) (w 0x1443a80d51176 0xd2009c01d0002 0x246443b849301f6 0x5400280130bf6))))) (q (q (q (q (w 0x14426886d0bea 0x3429d80090002 0x54002801310f2 0x179404440098002) (w 0x11400c80070902 0x314002891911b6 0x5401880090026 0x400a88bf0bea)) (q (w 0x4c0628016800b 0x215a003c0010012 0x400984930fc2 0x1c0118012802f) (w 0x1e00b85f5000a 0x1400380570011 0x1e07d807c800b 0x1400a8863116a))) (q (q (w 0x41452940098002 0x13402882f30196 0x54032801111b2 0x2040fe4011800a) (w 0x1cc46d805306ae 0x24008887900de 0x12004c0150062 0x219a003c001000e)) (q (w 0x364c1bb802d0142 0x42fe87890ef2 0x21c0674011800a 0x364c0088855023a) (w 0xb42fe87890ef2 0x4600a8005109e 0x225446980870135 0x4002801500fa)))) (q (q (q (w 0x229c4c480d28027 0x4b445d4017802a 0x2fe200cc0150002 0x11746868763001e) (w 0x17433d401d800a 0x28143a88dcb133e 0x3c07e81010a4a 0xc0c002845d04de)) (q (w 0x1d540338b22801f 0x1bec37e84f70ef2 0x3c49a8b2b09b6 0x9bc1bb801d118a) (w 0x1fcc465860908ba 0x3e3eb800501fe 0x5445a801311b1 0x1f405d800e8027))) (q (q (w 0x22c445d88d710be 0xddc0fb80130022 0x3e0008005109e 0x14000807d0e15) (w 0x216401f87c68023 0xffc05480fb10aa 0x3c006801113f6 0x3e002826f109e)) (q (w 0x400a807d00c1 0x22340014011800a 0x17c407785930252 0x2cac07c810713c6) (w 0x42c37d869f0ea6 0xe002806504de 0xc45987c11161 0xe0088487014e)))))) (q (q (q (q (w 0x3d434f809d01b1 0x4e00280650216 0x4c45a809f1165 0x75c3038025146e) (w 0xc00680bf0926 0x140008015001e 0x3e00081130007 0xffc003801f10b1)) (q (w 0x14427826f00fa 0x400681cd0002 0x18f423d8062800f 0x15433480210102) (w 0x75c0038041017e 0x185c007800d0a76 0x400283770006 0x1e00a801a8007))) (q (q (w 0x3e000824100f5 0x4e00a8c610031 0x47200cc5f50031 0x14dc000802d0482) (w 0x121c00740138026 0x4e00c800f8026 0x3c00985ef02dd 0x6ec3e6400f8006)) (q (w 0x233400582f301b2 0xb4069810d002e 0x14dc00a800507a6 0x3c0018019000e) (w 0x233407a80d8800f 0x29c2f888d911ae 0x17bc005c015090e 0x4e001800f000e)))) (q (q (q (w 0x56c01b8253009d 0xdb428181631a02 0x10426580f50fe6 0x5e00a800511b2) (w 0x12cc2058d3d08a5 0x1cfc2c580d10106 0x166400b87d7060e 0x4c46588bb111a)) (q (w 0x9bc00780070016 0x1e00080050006 0xe00384970005 0x1e00086790021) (w 0x24a446b80450285 0x17d400a88d910ea 0x22ec07a87f306c2 0x44003887511b2))) (q (q (w 0x1e00a80010006 0x1c0018b7702d5 0x2da2003c0010052 0x23a005c0070006) (w 0x124c453800f83ae 0x40058007001a 0x281a005c015000a 0x30ea005c00b0006)) (q (w 0x21b443c800b013e 0x540008003000e 0xc006800e8007 0x60028001000e) (w 0x1c00084970011 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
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
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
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
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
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
  intro h11 h12 h16 h28 h36 h44 h52 h56 h58 h59 h64 h81 h106 h108 h123
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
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
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u75 := (R u11 Z512 11)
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
  have good : Claims4 f s2743080 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3989,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1898 101),Z3096⟩,⟨⟨Z290,Z4086,Z290,Z290⟩,Z1222,(R u108 (R u106 Z2156 106) 108),Z3331⟩,⟨(R u11 Z532 11),Z1513,Z2417,Z3620⟩,⟨Z896,Z1633,Z2688,Z3854⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4024,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1104 85),(R u101 Z1939 101),Z3198⟩,⟨⟨Z345,Z4128,Z345,Z345⟩,Z1325,(R (R Z2299 u41 41) u61 61),Z3437⟩,⟨(R Z669 u69 69),Z1539,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3663⟩,⟨(R Z930 u81 81),(R u101 (R u65 Z1692 65) 101),(R u56 Z2768 56),Z3885⟩⟩,⟨⟨⟨(R u11 (R u1 Z103 1) 11),Z4043,(R u11 (R u1 Z103 1) 11),(R u11 (R u1 Z103 1) 11)⟩,(R u21 Z1142 21),(R u101 Z1988 101),Z3246⟩,⟨⟨(R u65 Z440 65),Z4148,(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R Z1393 u75 75) u123 123),(R u106 Z2361 106),Z3512⟩,⟨Z720,Z1560,(R (R Z2564 u49 49) u52 52),Z3749⟩,⟨Z968,(R u36 Z1771 36),Z2826,Z3941⟩⟩,⟨⟨⟨(R u36 (R u12 Z159 12) 36),Z4063,(R u36 (R u12 Z159 12) 36),(R u36 (R u12 Z159 12) 36)⟩,Z1187,(R u56 (R u36 Z2030 36) 56),Z3303⟩,⟨Z502,(R u21 Z1461 21),Z2386,Z3569⟩,⟨Z806,Z1589,(R (R (R Z2618 u49 49) u52 52) u59 59),Z3789⟩,⟨(R (R Z1014 u28 28) u52 52),(R u36 Z1831 36),(R u121 Z2939 121),Z3964⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4001,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1066 85),(R u37 Z1906 37),(R u121 Z3132 121)⟩,⟨⟨(R Z298 u69 69),Z4090,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u121 Z1268 121),(R u11 Z2188 11),Z3341⟩,⟨Z618,Z1517,Z2424,Z3641⟩,⟨Z901,Z1643,(R (R Z2699 u100 100) u120 120),Z3862⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4028,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1108 85),Z1958,(R Z3207 u122 122)⟩,⟨⟨Z372,Z4133,Z372,Z372⟩,(R Z1337 u122 122),(R u101 Z2322 101),Z3458⟩,⟨Z690,Z1543,(R u108 Z2466 108),Z3670⟩,⟨Z936,Z1712,Z2798,Z3898⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4048,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1156 85),(R u101 Z1998 101),(R Z3258 u123 123)⟩,⟨⟨(R Z455 u75 75),Z4153,(R Z455 u75 75),(R Z455 u75 75)⟩,Z1425,(R u106 Z2367 106),Z3521⟩,⟨Z724,Z1566,Z2580,Z3755⟩,⟨Z972,Z1782,Z2851,Z3946⟩⟩,⟨⟨⟨Z179,Z4069,Z179,Z179⟩,(R u56 Z1195 56),(R (R Z2058 u100 100) u120 120),(R Z3314 u120 120)⟩,⟨(R Z506 u76 76),(R u85 Z1487 85),Z2390,Z3577⟩,⟨Z813,Z1596,Z2630,Z3817⟩,⟨Z1020,(R (R (R u36 Z1843 36) u44 44) u52 52),(R u121 Z2943 121),Z3971⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4011,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z1076,(R u37 Z1913 37),(R u121 Z3144 121)⟩,⟨⟨(R Z326 u5 5),Z4099,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u121 Z1280 121),(R u108 (R u106 Z2250 106) 108),Z3399⟩,⟨Z648,Z1527,Z2428,Z3651⟩,⟨Z920,Z1653,(R u101 (R u85 Z2742 85) 101),Z3868⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4033,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1112 85),(R u37 Z1969 37),Z3231⟩,⟨⟨Z402,Z4138,Z402,Z402⟩,Z1341,Z2333,Z3495⟩,⟨Z698,Z1547,(R u108 Z2478 108),Z3719⟩,⟨Z945,(R Z1737 u42 42),Z2806,Z3903⟩⟩,⟨⟨⟨Z141,Z4052,Z141,Z141⟩,(R u85 Z1166 85),(R u36 Z2016 36),(R Z3263 u123 123)⟩,⟨⟨(R u12 Z470 12),Z4159,(R u12 Z470 12),(R u12 Z470 12)⟩,Z1433,(R u106 Z2372 106),Z3539⟩,⟨Z752,Z1580,(R Z2589 u122 122),Z3760⟩,⟨(R Z983 u81 81),Z1809,(R u56 Z2863 56),Z3953⟩⟩,⟨⟨⟨Z247,Z4073,Z247,Z247⟩,(R u56 Z1201 56),(R u121 (R u106 Z2100 106) 121),Z3318⟩,⟨(R u12 (R u11 Z517 11) 12),Z1496,Z2399,Z3610⟩,⟨Z823,Z1600,(R Z2641 u123 123),Z3825⟩,⟨Z1030,(R u37 (R Z1888 u5 5) 37),(R u58 (R u57 Z2948 57) 58),Z3976⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4018,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1081 21),(R u101 Z1935 101),Z3178⟩,⟨⟨Z334,Z4124,Z334,Z334⟩,(R (R Z1309 u25 25) u28 28),(R u108 (R (R Z2274 u76 76) u100 100) 108),Z3432⟩,⟨Z657,Z1533,Z2435,Z3656⟩,⟨Z924,Z1657,(R u56 Z2764 56),Z3880⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4037,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1131 21),Z1983,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z406,Z4143,Z406,Z406⟩,(R Z1389 u123 123),Z2345,Z3505⟩,⟨Z706,Z1556,(R u121 Z2516 121),Z3742⟩,⟨Z959,(R u106 Z1758 106),(R u56 Z2814 56),Z3915⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4058,(R u12 Z155 12),(R u12 Z155 12)⟩,(R u85 Z1170 85),(R u56 (R u36 Z2023 36) 56),Z3296⟩,⟨⟨(R Z484 u42 42),Z4166,(R Z484 u42 42),(R Z484 u42 42)⟩,(R Z1445 u76 76),Z2379,Z3563⟩,⟨Z774,Z1585,Z2594,Z3764⟩,⟨Z995,(R Z1813 u100 100),(R (R u56 (R Z2881 u52 52) 56) u64 64),Z3959⟩⟩,⟨⟨⟨Z286,Z4078,Z286,Z286⟩,Z1214,(R u108 (R u106 Z2145 106) 108),Z3323⟩,⟨(R u12 (R u11 Z521 11) 12),Z1504,Z2412,Z3616⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R Z1628 u28 28) u64 64),(R Z2646 u123 123),Z3829⟩,⟨Z1039,(R u101 Z1892 101),(R u58 (R u57 Z2955 57) 58),Z3981⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3990,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1060 85),(R u101 Z1901 101),(R u108 Z3097 108)⟩,⟨⟨Z293,Z4087,Z293,Z293⟩,Z1225,(R u108 (R u106 Z2158 106) 108),Z3333⟩,⟨(R u11 Z538 11),Z1514,Z2418,Z3632⟩,⟨Z897,Z1635,(R (R Z2694 u100 100) u120 120),Z3858⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4025,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1105 85),(R u101 Z1940 101),Z3199⟩,⟨⟨Z346,Z4130,Z346,Z346⟩,Z1326,(R u101 Z2304 101),Z3439⟩,⟨(R Z670 u69 69),Z1540,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3665⟩,⟨(R Z932 u81 81),(R u101 (R u65 Z1698 65) 101),Z2778,Z3886⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4044,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1143 21),(R u101 Z1995 101),Z3251⟩,⟨⟨(R u65 Z441 65),Z4149,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1421,(R u106 Z2362 106),Z3514⟩,⟨Z721,Z1561,Z2573,Z3752⟩,⟨Z969,(R u36 Z1773 36),Z2832,Z3943⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4064,(R u36 Z160 36),(R u36 Z160 36)⟩,(R u56 Z1189 56),(R u56 Z2031 56),Z3306⟩,⟨(R u106 Z503 106),(R u85 Z1475 85),Z2387,Z3570⟩,⟨Z807,Z1591,(R (R Z2619 u52 52) u59 59),Z3791⟩,⟨(R (R Z1015 u28 28) u52 52),(R (R (R u36 Z1839 36) u44 44) u52 52),(R u121 Z2940 121),Z3965⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4003,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1068 85),(R u37 Z1907 37),(R u121 Z3137 121)⟩,⟨⟨Z300,Z4092,Z300,Z300⟩,(R u121 Z1271 121),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3378⟩,⟨Z625,Z1519,Z2425,Z3644⟩,⟨Z904,Z1644,(R u37 (R u21 Z2710 21) 37),Z3863⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4029,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1109 85),(R u37 Z1959 37),(R Z3209 u122 122)⟩,⟨⟨(R Z378 u16 16),Z4134,(R Z378 u16 16),(R Z378 u16 16)⟩,(R Z1338 u122 122),Z2325,Z3467⟩,⟨(R Z692 u16 16),Z1544,(R u108 Z2467 108),Z3677⟩,⟨Z941,(R u36 Z1724 36),Z2799,Z3900⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4049,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1157 85),(R u101 Z1999 101),(R Z3259 u123 123)⟩,⟨⟨Z459,Z4156,Z459,Z459⟩,Z1427,(R u106 Z2368 106),Z3522⟩,⟨(R u11 Z737 11),Z1571,Z2583,Z3756⟩,⟨Z979,Z1785,Z2852,Z3948⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z4070,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,(R u56 Z1197 56),(R (R Z2060 u100 100) u120 120),(R Z3315 u120 120)⟩,⟨(R u12 (R u11 Z513 11) 12),(R u85 Z1488 85),Z2391,Z3578⟩,⟨Z817,Z1597,Z2632,Z3818⟩,⟨Z1022,(R (R (R u36 Z1844 36) u44 44) u52 52),(R u121 Z2944 121),Z3972⟩⟩⟩,⟨⟨⟨⟨Z35,Z4013,Z35,Z35⟩,(R u21 Z1077 21),Z1931,(R u121 Z3150 121)⟩,⟨⟨Z331,Z4100,Z331,Z331⟩,(R Z1282 u81 81),(R u108 (R u106 Z2252 106) 108),Z3415⟩,⟨Z651,Z1529,Z2429,Z3652⟩,⟨Z921,Z1654,(R u101 (R u85 Z2745 85) 101),Z3874⟩⟩,⟨⟨⟨Z87,Z4034,Z87,Z87⟩,Z1128,(R u37 Z1970 37),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z403,Z4139,Z403,Z403⟩,(R u11 Z1358 11),Z2339,Z3496⟩,⟨Z699,Z1550,(R u108 Z2479 108),Z3721⟩,⟨Z946,(R u106 Z1755 106),(R u56 Z2811 56),Z3908⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4055,(R u12 Z149 12),(R u12 Z149 12)⟩,(R u85 Z1167 85),(R u56 (R u36 Z2017 36) 56),Z3291⟩,⟨⟨(R u12 Z471 12),Z4160,(R u12 Z471 12),(R u12 Z471 12)⟩,Z1435,(R u106 Z2373 106),Z3540⟩,⟨(R Z771 u75 75),Z1582,(R Z2591 u122 122),Z3761⟩,⟨(R Z985 u81 81),Z1810,(R u56 Z2869 56),Z3954⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4074,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u56 Z1202 56),(R u121 Z2102 121),Z3319⟩,⟨(R u12 (R u11 Z518 11) 12),Z1500,Z2401,Z3613⟩,⟨(R Z825 u76 76),Z1601,(R Z2642 u123 123),Z3826⟩,⟨Z1036,(R u101 Z1889 101),(R u58 (R u57 Z2950 57) 58),Z3978⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4019,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u21 Z1083 21),(R u101 Z1936 101),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z335,Z4125,Z335,Z335⟩,Z1316,Z2276,Z3433⟩,⟨Z660,Z1536,Z2437,Z3658⟩,⟨Z925,Z1658,(R u56 Z2765 56),Z3881⟩⟩,⟨⟨⟨(R u11 (R u1 Z99 1) 11),Z4040,(R u11 (R u1 Z99 1) 11),(R u11 (R u1 Z99 1) 11)⟩,(R u21 Z1133 21),(R u101 Z1985 101),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R u11 (R u1 Z408 1) 11),Z4145,(R u11 (R u1 Z408 1) 11),(R u11 (R u1 Z408 1) 11)⟩,(R (R Z1390 u75 75) u123 123),(R Z2350 u42 42),Z3506⟩,⟨Z709,Z1557,(R Z2537 u81 81),Z3745⟩,⟨Z960,(R Z1761 u100 100),(R u56 Z2815 56),Z3916⟩⟩,⟨⟨⟨(R u36 (R u12 Z156 12) 36),Z4059,(R u36 (R u12 Z156 12) 36),(R u36 (R u12 Z156 12) 36)⟩,(R u85 Z1171 85),(R u56 Z2025 56),Z3297⟩,⟨⟨Z491,Z4167,Z491,Z491⟩,(R Z1446 u76 76),Z2382,Z3564⟩,⟨(R Z775 u75 75),Z1586,Z2613,Z3776⟩,⟨(R Z1010 u28 28),(R Z1814 u100 100),(R (R u56 Z2883 56) u64 64),Z3960⟩⟩,⟨⟨⟨Z287,Z4083,Z287,Z287⟩,Z1216,(R u108 (R u106 Z2147 106) 108),Z3325⟩,⟨(R u12 (R u11 Z522 11) 12),Z1506,Z2414,Z3617⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R (R Z1629 u16 16) u28 28) u64 64),Z2675,Z3830⟩,⟨Z1040,(R u101 Z1894 101),Z3052,Z3983⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3997,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1062 85),(R u101 (R Z1904 u69 69) 101),(R u108 Z3098 108)⟩,⟨⟨(R Z294 u69 69),Z4088,(R Z294 u69 69),(R Z294 u69 69)⟩,(R Z1231 u120 120),(R (R u106 Z2168 106) u122 122),Z3337⟩,⟨(R u12 (R u11 Z567 11) 12),Z1515,Z2420,Z3635⟩,⟨Z898,Z1639,(R (R Z2696 u100 100) u120 120),Z3860⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4026,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1106 85),(R u101 Z1941 101),(R Z3205 u122 122)⟩,⟨⟨(R Z352 u69 69),Z4131,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1328,(R u101 Z2310 101),Z3452⟩,⟨Z671,Z1541,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3666⟩,⟨(R Z933 u81 81),(R u101 (R u65 Z1703 65) 101),Z2796,Z3896⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4045,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1144 21),(R u101 Z1996 101),Z3252⟩,⟨⟨(R u65 Z449 65),Z4151,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1422,Z2365,Z3515⟩,⟨Z722,Z1562,Z2577,Z3753⟩,⟨Z970,(R u36 Z1774 36),Z2849,Z3944⟩⟩,⟨⟨⟨(R u36 (R u12 Z161 12) 36),Z4065,(R u36 (R u12 Z161 12) 36),(R u36 (R u12 Z161 12) 36)⟩,(R u56 Z1191 56),Z2046,Z3309⟩,⟨(R u106 Z504 106),(R u85 Z1478 85),Z2388,Z3572⟩,⟨Z811,Z1592,Z2626,Z3792⟩,⟨Z1017,(R (R u36 Z1840 36) u44 44),(R u121 Z2941 121),Z3966⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4005,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1073 85),(R u37 Z1910 37),(R u121 Z3138 121)⟩,⟨⟨(R Z322 u5 5),Z4097,(R Z322 u5 5),(R Z322 u5 5)⟩,(R u121 Z1274 121),(R u108 Z2201 108),Z3384⟩,⟨Z645,Z1520,Z2426,Z3645⟩,⟨Z906,Z1648,(R u37 (R u21 Z2716 21) 37),Z3864⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4031,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1110 85),(R u37 Z1960 37),(R Z3210 u122 122)⟩,⟨⟨Z400,Z4135,Z400,Z400⟩,(R Z1339 u122 122),Z2329,Z3488⟩,⟨(R Z693 u16 16),Z1545,(R u108 Z2468 108),Z3680⟩,⟨Z943,(R u36 Z1725 36),(R Z2802 u120 120),Z3901⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4050,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1158 85),(R u101 Z2000 101),(R Z3260 u123 123)⟩,⟨⟨(R u12 Z460 12),Z4157,(R u12 Z460 12),(R u12 Z460 12)⟩,Z1429,Z2369,Z3524⟩,⟨(R u11 Z743 11),Z1572,Z2586,Z3758⟩,⟨Z980,Z1791,(R Z2855 u120 120),Z3951⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z4071,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,Z1199,(R u121 (R u106 Z2093 106) 121),(R Z3316 u120 120)⟩,⟨(R u12 (R u11 Z515 11) 12),(R u85 Z1490 85),Z2392,Z3579⟩,⟨Z818,Z1598,Z2636,Z3822⟩,⟨Z1023,(R u37 Z1873 37),(R (R (R u121 Z2945 121) u122 122) u123 123),Z3973⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4015,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u21 Z1078 21),(R u101 Z1932 101),Z3155⟩,⟨⟨Z332,Z4101,Z332,Z332⟩,Z1288,(R u108 Z2255 108),Z3417⟩,⟨Z654,Z1530,Z2430,Z3653⟩,⟨Z922,Z1655,(R u101 (R u85 Z2746 85) 101),Z3875⟩⟩,⟨⟨⟨Z88,Z4035,Z88,Z88⟩,Z1129,(R u37 Z1971 37),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z404,Z4140,Z404,Z404⟩,(R (R (R Z1363 u25 25) u28 28) u59 59),Z2343,Z3500⟩,⟨Z703,Z1553,(R u108 Z2480 108),Z3722⟩,⟨Z954,(R u106 Z1756 106),(R u56 Z2812 56),Z3909⟩⟩,⟨⟨⟨(R u36 (R u12 Z150 12) 36),Z4056,(R u36 (R u12 Z150 12) 36),(R u36 (R u12 Z150 12) 36)⟩,(R u85 Z1168 85),(R u56 Z2019 56),Z3293⟩,⟨⟨(R u12 Z473 12),Z4161,(R u12 Z473 12),(R u12 Z473 12)⟩,Z1438,(R u106 Z2374 106),Z3545⟩,⟨(R Z772 u75 75),Z1583,(R Z2592 u122 122),Z3762⟩,⟨(R Z988 u81 81),Z1811,(R u56 Z2875 56),Z3956⟩⟩,⟨⟨⟨Z284,Z4076,Z284,Z284⟩,Z1203,(R u121 Z2106 121),Z3321⟩,⟨(R u12 (R u11 Z519 11) 12),Z1501,Z2408,Z3614⟩,⟨(R Z826 u76 76),Z1603,(R Z2644 u123 123),Z3827⟩,⟨Z1037,(R u101 Z1890 101),(R u58 (R u57 Z2951 57) 58),Z3979⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4020,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1085 21),(R u101 Z1937 101),Z3192⟩,⟨⟨Z343,Z4126,Z343,Z343⟩,Z1317,(R u37 Z2278 37),Z3434⟩,⟨(R Z665 u69 69),Z1537,(R (R Z2456 u44 44) u64 64),Z3660⟩,⟨Z927,(R u37 (R u1 Z1666 1) 37),(R u56 Z2766 56),Z3883⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4041,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u21 Z1140 21),(R u101 Z1986 101),Z3241⟩,⟨⟨(R u11 (R u1 Z417 1) 11),Z4146,(R u11 (R u1 Z417 1) 11),(R u11 (R u1 Z417 1) 11)⟩,(R (R Z1391 u75 75) u123 123),(R Z2354 u42 42),Z3508⟩,⟨Z718,Z1558,Z2541,Z3746⟩,⟨Z962,Z1765,Z2823,Z3917⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4060,(R u36 Z157 36),(R u36 Z157 36)⟩,Z1180,(R u56 (R u36 Z2028 36) 56),Z3300⟩,⟨(R u106 Z492 106),Z1447,Z2383,Z3566⟩,⟨(R Z776 u75 75),Z1587,(R (R (R Z2615 u49 49) u52 52) u59 59),Z3784⟩,⟨(R (R Z1011 u28 28) u52 52),(R u36 Z1819 36),(R (R u56 (R Z2884 u52 52) 56) u64 64),Z3961⟩⟩,⟨⟨⟨Z288,Z4084,Z288,Z288⟩,Z1219,(R u106 Z2152 106),Z3327⟩,⟨(R u11 Z528 11),Z1511,Z2415,Z3618⟩,⟨Z883,(R (R (R Z1631 u16 16) u28 28) u64 64),Z2677,Z3831⟩,⟨Z1041,(R u101 Z1895 101),(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64),Z3985⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3999,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1064 85),Z1905,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R Z296 u69 69),Z4089,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u121 Z1265 121),Z2170,Z3339⟩,⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),Z1516,Z2421,Z3639⟩,⟨Z899,Z1642,(R (R Z2698 u100 100) u120 120),Z3861⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4027,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1107 85),Z1957,(R Z3206 u122 122)⟩,⟨⟨Z353,Z4132,Z353,Z353⟩,(R Z1336 u122 122),(R u101 Z2317 101),Z3456⟩,⟨Z688,Z1542,(R u108 Z2462 108),Z3668⟩,⟨(R Z934 u81 81),(R u101 (R u65 Z1704 65) 101),Z2797,Z3897⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4047,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1154,(R u101 Z1997 101),Z3257⟩,⟨⟨(R u65 Z450 65),Z4152,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1424,(R u106 Z2366 106),Z3517⟩,⟨Z723,Z1563,Z2579,Z3754⟩,⟨Z971,(R u36 Z1775 36),Z2850,Z3945⟩⟩,⟨⟨⟨Z173,Z4066,Z173,Z173⟩,Z1193,Z2052,(R Z3311 u120 120)⟩,⟨(R u106 Z505 106),(R u85 Z1482 85),Z2389,Z3575⟩,⟨Z812,Z1595,Z2627,Z3816⟩,⟨Z1019,(R (R (R u36 Z1842 36) u44 44) u52 52),(R u121 Z2942 121),Z3967⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4006,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u37 Z1911 37),(R u121 Z3143 121)⟩,⟨⟨(R Z323 u5 5),Z4098,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u121 Z1277 121),(R (R Z2222 u75 75) u123 123),Z3388⟩,⟨Z647,Z1525,Z2427,Z3649⟩,⟨Z908,Z1651,(R u101 (R u85 Z2736 85) 101),Z3866⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4032,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1111 85),(R u37 Z1961 37),Z3211⟩,⟨⟨Z401,Z4136,Z401,Z401⟩,(R Z1340 u122 122),Z2332,Z3491⟩,⟨(R Z694 u16 16),Z1546,Z2469,Z3716⟩,⟨Z944,(R u36 Z1728 36),(R Z2803 u120 120),Z3902⟩⟩,⟨⟨⟨(R Z139 u75 75),Z4051,(R Z139 u75 75),(R Z139 u75 75)⟩,(R u85 Z1159 85),Z2011,(R Z3262 u123 123)⟩,⟨⟨(R u12 Z462 12),Z4158,(R u12 Z462 12),(R u12 Z462 12)⟩,Z1431,Z2371,Z3525⟩,⟨(R Z748 u16 16),Z1579,(R Z2588 u122 122),Z3759⟩,⟨Z982,Z1808,(R Z2856 u120 120),Z3952⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z4072,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,(R u56 Z1200 56),(R u121 (R u106 Z2096 106) 121),Z3317⟩,⟨(R u12 (R u11 Z516 11) 12),(R u85 Z1493 85),Z2394,Z3602⟩,⟨Z819,Z1599,Z2639,Z3823⟩,⟨Z1028,(R u37 Z1879 37),(R u58 (R u57 Z2947 57) 58),Z3974⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4017,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1080 21),(R u101 Z1934 101),Z3158⟩,⟨⟨Z333,Z4102,Z333,Z333⟩,Z1305,(R u108 (R u106 Z2261 106) 108),Z3427⟩,⟨Z656,Z1532,Z2432,Z3654⟩,⟨Z923,Z1656,Z2753,Z3879⟩⟩,⟨⟨⟨(R u11 (R u1 Z90 1) 11),Z4036,(R u11 (R u1 Z90 1) 11),(R u11 (R u1 Z90 1) 11)⟩,(R u21 Z1130 21),(R u37 Z1972 37),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z405,Z4141,Z405,Z405⟩,Z1372,Z2344,Z3501⟩,⟨Z705,Z1554,Z2485,Z3733⟩,⟨Z957,Z1757,(R u56 Z2813 56),Z3911⟩⟩,⟨⟨⟨(R u36 Z151 36),Z4057,(R u36 Z151 36),(R u36 Z151 36)⟩,(R u85 Z1169 85),(R u36 Z2022 36),Z3294⟩,⟨⟨Z476,Z4165,Z476,Z476⟩,(R Z1443 u76 76),Z2375,Z3547⟩,⟨(R Z773 u75 75),Z1584,(R Z2593 u122 122),Z3763⟩,⟨Z989,(R Z1812 u100 100),(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3958⟩⟩,⟨⟨⟨Z285,Z4077,Z285,Z285⟩,Z1213,(R u121 Z2109 121),Z3322⟩,⟨(R u12 (R u11 Z520 11) 12),Z1503,Z2411,Z3615⟩,⟨(R Z829 u76 76),Z1606,(R Z2645 u123 123),Z3828⟩,⟨Z1038,(R u101 Z1891 101),(R u58 (R u57 Z2953 57) 58),Z3980⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4021,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1103 85),(R u101 Z1938 101),Z3193⟩,⟨⟨Z344,Z4127,Z344,Z344⟩,Z1319,(R u37 Z2285 37),Z3436⟩,⟨(R Z668 u69 69),Z1538,(R (R Z2457 u16 16) u44 44),Z3661⟩,⟨Z929,(R u37 (R u1 Z1672 1) 37),(R u56 Z2767 56),Z3884⟩⟩,⟨⟨⟨(R u11 (R u1 Z102 1) 11),Z4042,(R u11 (R u1 Z102 1) 11),(R u11 (R u1 Z102 1) 11)⟩,(R u21 Z1141 21),(R u101 Z1987 101),Z3245⟩,⟨⟨(R u65 Z437 65),Z4147,(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R Z1392 u75 75) u123 123),Z2358,Z3510⟩,⟨Z719,Z1559,Z2560,Z3747⟩,⟨Z967,(R u36 Z1770 36),Z2824,Z3940⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4062,(R u12 Z158 12),(R u12 Z158 12)⟩,Z1182,(R u36 Z2029 36),Z3302⟩,⟨(R u106 Z495 106),(R u21 Z1449 21),Z2385,Z3568⟩,⟨Z805,Z1588,(R (R (R Z2616 u49 49) u52 52) u59 59),Z3787⟩,⟨(R (R Z1013 u28 28) u52 52),(R u36 Z1822 36),(R (R u56 (R Z2885 u52 52) 56) u64 64),Z3963⟩⟩,⟨⟨⟨Z289,Z4085,Z289,Z289⟩,Z1220,(R u108 (R u106 Z2154 106) 108),Z3328⟩,⟨(R u11 Z531 11),Z1512,Z2416,Z3619⟩,⟨Z894,(R (R (R Z1632 u16 16) u28 28) u64 64),Z2682,Z3832⟩,⟨(R u21 Z1044 21),(R u101 Z1896 101),(R u108 Z3095 108),Z3987⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
