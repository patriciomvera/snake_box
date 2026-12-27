import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s2668260 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 1925155) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 4094042157) (lf 1080987069898670284) (lf 140754200363224)) (node (node (lf 9961593105864873598982) (lf 138552693194836) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 1466515) (lf 16846119067) (lf 3522841)) (node (lf 47830836387863) (lf 9298010295745849426076) (lf 13060772240729089523746) (lf 3490139)) (node (lf 53328528793625) (lf 1695949) (lf 68726792429645) (lf 116557896908816))) (node (node (node (lf 10000375941) (lf 138549740404776) (lf 10000375941) (lf 10000375941)) (lf 8707709976289488437388) (lf 8043744303020015894674) (lf 208915598770236)) (node (node (lf 3422724115) (lf 131956697071716) (lf 3422724115) (lf 3422724115)) (lf 1556658) (lf 139103053717661) (lf 3326251)) (node (lf 118757524668552) (lf 140750240579760) (lf 1062977070777794724) (lf 3178861)) (node (lf 99517145063557) (lf 15906513101) (lf 7584211023) (lf 116558433779736))) (node (node (node (lf 891803995215036551) (lf 14228676692) (lf 891803995215036551) (lf 891803995215036551)) (lf 16040452239) (lf 1540282755446358038) (lf 17249050873)) (node (lf 29138736029701) (lf 12685107379) (lf 6376087639) (lf 3326269)) (node (lf 981886983952629915) (lf 55530505183301) (lf 66527500738601) (lf 3252619)) (node (lf 11342766215) (lf 7449731087) (lf 13577312605488242360368) (lf 116558702215196))) (node (node (node (lf 684626317392527492) (lf 14227767368) (lf 684626317392527492) (lf 684626317392527492)) (lf 11879686313) (lf 136904298930389) (lf 3350935)) (node (lf 117108525703317) (lf 12685107381) (lf 53332689952801) (lf 3293515)) (node (lf 34636831121431) (lf 12027628456416746422278) (lf 1117024664621449384) (lf 3539325)) (node (lf 128104984289417) (lf 62128917192783) (lf 811059) (lf 117658348077086)))) (node (node (node (node (lf 1204359) (lf 98967321215016) (lf 1204359) (lf 1204359)) (lf 7315234853) (lf 1080987069898653840) (lf 8389615675)) (node (node (lf 927837190414786694) (lf 15772336214) (lf 927837190414786694) (lf 927837190414786694)) (lf 33538661834773) (lf 123709890977949) (lf 3522847)) (node (lf 10256524826167014998022) (lf 1432179320012783646) (lf 55531981545509) (lf 3440993)) (node (lf 53328528744465) (lf 1695939) (lf 110016824868412175078228012) (lf 15771762704))) (node (node (node (lf 13221666949) (lf 116560312827956) (lf 13221666949) (lf 13221666949)) (lf 7449468967) (lf 1531270608053633044) (lf 1153060609606910172)) (node (node (lf 14161191059) (lf 16108052592) (lf 14161191059) (lf 14161191059)) (lf 3557105689) (lf 9298167940976811344028) (lf 3391797)) (node (lf 17044376608787) (lf 17181409456) (lf 15235342503) (lf 3285391)) (node (lf 125906229502117) (lf 13758931085) (lf 16175194319) (lf 10201423896))) (node (node (node (lf 40134925950981) (lf 15033983072) (lf 40134925950981) (lf 40134925950981)) (lf 62125695688745) (lf 122609976631495) (lf 141303956250849)) (node (lf 46731190509573) (lf 12550824091) (lf 6376054815) (lf 3350935)) (node (lf 10477894764999764770828) (lf 55530236715013) (lf 62129453998121) (lf 3449251)) (node (lf 1433767) (lf 16040730831) (lf 132507191877809) (lf 10469859356))) (node (node (node (lf 42333143965709) (lf 876616) (lf 42333143965709) (lf 42333143965709)) (lf 16174686381) (lf 1117015867454570708) (lf 3514795)) (node (lf 99516339626117) (lf 139100906021045) (lf 1585320401457250336) (lf 3375445)) (node (lf 86441664369572614550798350) (lf 963883583311200390) (lf 1007723) (lf 3441023)) (node (lf 1044928033423917192) (lf 62128917192777) (lf 2056403) (lf 15771877406)))) (node (node (node (node (lf 1089541) (lf 116559507521576) (lf 1089541) (lf 1089541)) (lf 11879686285) (lf 5704933395) (lf 16980598971)) (node (node (lf 114908697059469) (lf 125359358771296) (lf 114908697059469) (lf 114908697059469)) (lf 11363464594523139899412) (lf 123709890928845) (lf 3457321)) (node (lf 1677910025) (lf 1564831) (lf 13134568226422340206628) (lf 3539297)) (node (lf 811043) (lf 1925339) (lf 139104396091565) (lf 85772107743256))) (node (node (node (lf 2617368583) (lf 12080472116) (lf 2617368583) (lf 2617368583)) (lf 11879702695) (lf 990910679573217476) (lf 1153060608667254972)) (node (node (lf 15944596496403) (lf 16913358972) (lf 15944596496403) (lf 15944596496403)) (lf 171531867422760) (lf 53332690034775) (lf 3522869)) (node (lf 10404369013426366930962) (lf 680003) (lf 127558517047462) (lf 3408241)) (node (lf 1026915284316102788) (lf 1695823) (lf 1974385) (lf 138548666662936))) (node (node (node (lf 40134926082057) (lf 1597547) (lf 40134926082057) (lf 40134926082057)) (lf 62125695672337) (lf 122060287959238) (lf 1157563659344281824)) (node (lf 86321931657363) (lf 33539064504349) (lf 123710025162911) (lf 3375433)) (node (lf 103914386137229) (lf 117111747289221) (lf 15638241449) (lf 3187075)) (node (lf 3288670217) (lf 13893165199) (lf 8892402629997261095088) (lf 138548935098396))) (node (node (node (lf 112711552868493) (lf 16912449608) (lf 112711552868493) (lf 112711552868493)) (lf 16174686353) (lf 1794139) (lf 3293455)) (node (lf 6641530511650192507012) (lf 16980091061) (lf 123709890961617) (lf 3490133)) (node (lf 122056462254222) (lf 12101532530700077023300) (lf 2056427) (lf 83572547584016)) (node (lf 1433773) (lf 101553901283135817486237712) (lf 1728691) (lf 11274616867)))) (node (node (node (node (lf 9463472261) (lf 11275165736) (lf 9463472261) (lf 9463472261)) (lf 15906218149) (lf 14698586323) (lf 208915598884972)) (node (node (lf 936845489248256140) (lf 136354475212896) (lf 936845489248256140) (lf 936845489248256140)) (lf 99517749035156) (lf 123709890863261) (lf 3195179)) (node (lf 10330320810210796666888) (lf 17248542909) (lf 1062977070778040516) (lf 3391845)) (node (lf 88255274378863047984037892) (lf 7315529805) (lf 8855504637150434525356) (lf 98966247473176))) (node (node (node (lf 13355786375) (lf 138550545711156) (lf 13355786375) (lf 13355786375)) (lf 11745419407) (lf 990910679573102740) (lf 210014908956734)) (node (lf 46732801122323) (lf 4094124059) (lf 53332690001951) (lf 3326265)) (node (lf 120407194837147) (lf 1728707) (lf 66528037642341) (lf 3506545)) (node (lf 1324083581831888902) (lf 6375989319) (lf 62129722695761) (lf 98966515908636))) (node (node (node (lf 84122371432581) (lf 16643981379) (lf 84122371432581) (lf 84122371432581)) (lf 132503030849705) (lf 119311441764505) (lf 3227907)) (node (lf 117108525670547) (lf 68723570810909) (lf 1008928926708973774) (lf 3490121)) (node (lf 990895282651873428) (lf 1026937276495052932) (lf 136905372803301) (lf 3416479)) (node (lf 97318121824393) (lf 8781650092566125265038) (lf 1007715) (lf 10603749406))) (node (node (node (lf 1171471) (lf 14227955796) (lf 1171471) (lf 1171471)) (lf 1482931) (lf 14832853147) (lf 3326229)) (node (lf 7822230220957885309060) (lf 103915996946589) (lf 1153045214564942032) (lf 3424599)) (node (lf 18144022470681) (lf 12101532530700077023240) (lf 62129722662957) (lf 92368640737296)) (node (lf 1925295) (lf 132506252353741) (lf 141303956185305) (lf 14227767331))))) (node (node (node (node (node (lf 1106053) (lf 16107044899) (lf 1106053) (lf 1106053)) (lf 7315267629) (lf 1008921229322190992) (lf 2056315)) (node (node (lf 113809185431687) (lf 123159664394326) (lf 113809185431687) (lf 113809185431687)) (lf 1482805) (lf 9224371956933029675162) (lf 3326235)) (node (lf 47830433718279) (lf 1564735) (lf 1876195) (lf 3318163)) (node (lf 53328528793617) (lf 1679555) (lf 68726792429613) (lf 117657408552976))) (node (node (node (lf 11074117765) (lf 12080144436) (lf 11074117765) (lf 11074117765)) (lf 4228259887) (lf 1744981) (lf 141304224768221)) (node (node (lf 1812127763) (lf 136354743648356) (lf 1812127763) (lf 1812127763)) (lf 1458342) (lf 139103053652125) (lf 3359023)) (node (lf 14496768136) (lf 17181425852) (lf 15638225063) (lf 3195245)) (node (lf 125906229469349) (lf 14027432077) (lf 7584210991) (lf 117657945423896))) (node (node (node (lf 1122313) (lf 14362001475) (lf 1122313) (lf 1122313)) (lf 8781505959783715618958) (lf 1540278906820018198) (lf 141304224686305)) (node (lf 46730922074117) (lf 16845873339) (lf 52232909938719) (lf 3211583)) (node (lf 981886983818403986) (lf 42336097181701) (lf 57731139051561) (lf 3375481)) (node (lf 1384615) (lf 100949364644900102929432590) (lf 13577312604388730732592) (lf 117658213859356))) (node (node (node (lf 756683911430455428) (lf 14362001480) (lf 756683911430455428) (lf 756683911430455428)) (lf 97318390276241) (lf 123709622493337) (lf 3416479)) (node (lf 99516071190661) (lf 12685107357) (lf 193520556818512) (lf 3342667)) (node (lf 34636696870935) (lf 14430101703) (lf 893035) (lf 3359103)) (node (lf 792726454291169416) (lf 53331750395977) (lf 679987) (lf 123155906297886)))) (node (node (node (node (lf 1597575) (lf 11274838056) (lf 1597575) (lf 1597575)) (lf 7315365933) (lf 1728595) (lf 1007707)) (node (node (lf 927837191354310790) (lf 131955757547606) (lf 927837191354310790) (lf 927837191354310790)) (lf 4094074917) (lf 139103053766869) (lf 3178789)) (node (lf 1253401) (lf 1564859) (lf 59930430971973) (lf 3473761)) (node (lf 303139) (lf 1794255) (lf 139104396091621) (lf 131951059927056))) (node (node (node (lf 13221798021) (lf 117659824472116) (lf 13221798021) (lf 13221798021)) (lf 7449600047) (lf 1531270608053633044) (lf 1153060609606910140)) (node (node (lf 14161240211) (lf 16643981419) (lf 14161240211) (lf 14161240211)) (lf 8120606761) (lf 9298167940976811278492) (lf 3424565)) (node (lf 32437673631771) (lf 1597507) (lf 16040648871) (lf 3309935)) (node (lf 125905692565637) (lf 15906611405) (lf 16175194287) (lf 15771828248))) (node (node (node (lf 22541666230281) (lf 15301640259) (lf 22541666230281) (lf 22541666230281)) (lf 62125695688721) (lf 999917878962176198) (lf 17249018097)) (node (lf 46732801187861) (lf 16845856923) (lf 6375989279) (lf 3547567)) (node (lf 10478020867438799962132) (lf 55531042086981) (lf 66527500509225) (lf 3473785)) (node (lf 1368199) (lf 14027448463) (lf 141303419347121) (lf 15771861020))) (node (node (node (lf 95117487743109) (lf 1925192) (lf 95117487743109) (lf 95117487743109)) (lf 11879653521) (lf 1008925627905638552) (lf 3547567)) (node (lf 117108525670533) (lf 139100906021021) (lf 1585320401457250336) (lf 3391829)) (node (lf 86441664369572614550765582) (lf 40136939708425) (lf 1941739) (lf 3473791)) (node (lf 1044931881915957384) (lf 53331750363153) (lf 2056371) (lf 131951999451166)))) (node (node (node (node (lf 2483134469) (lf 117659019165736) (lf 2483134469) (lf 2483134469)) (lf 15906250925) (lf 6107619411) (lf 16846119099)) (node (node (lf 97316511015049) (lf 15033262176) (lf 97316511015049) (lf 97316511015049)) (lf 99517816152213) (lf 139103322218709) (lf 3506473)) (node (lf 2214797333) (lf 12819226783) (lf 13134550210374361710628) (lf 3309923)) (node (lf 1351717) (lf 1053962173398220994) (lf 139104127590573) (lf 86871619387416))) (node (node (node (lf 4764917767) (lf 15772057652) (lf 4764917767) (lf 4764917767)) (lf 12819243183) (lf 990910679573217428) (lf 8255299679)) (node (node (lf 46730922074131) (lf 136355548954736) (lf 46730922074131) (lf 46730922074131)) (lf 171531867324440) (lf 6510338139) (lf 3211577)) (node (lf 10404369013426501148690) (lf 811075) (lf 130857454583974) (lf 3441009)) (node (lf 1026919682362613892) (lf 5436465223) (lf 62129856946281) (lf 86871887822876))) (node (node (node (lf 84122371432583) (lf 1925315) (lf 84122371432583) (lf 84122371432583)) (lf 62125695639569) (lf 122060220809414) (lf 3162371)) (node (lf 99516071190675) (lf 68723570860085) (lf 123710025097375) (lf 3408201)) (node (lf 121506572181645) (lf 125908377182341) (lf 16712081641) (lf 3219847)) (node (lf 7046832169) (lf 16040845519) (lf 9445818464107209818288) (lf 10603487262))) (node (node (node (lf 95118293049477) (lf 117661971955796) (lf 95118293049477) (lf 95118293049477)) (lf 8855234388183685070992) (lf 12765696389844703002650) (lf 3522833)) (node (lf 7822122132367603810436) (lf 12684992669) (lf 141302345474265) (lf 3539285)) (node (lf 122058542669978) (lf 12101424440460528091144) (lf 1941613) (lf 85771570872336)) (node (lf 1532077) (lf 132506252353743) (lf 137454121795762) (lf 12080021539)))) (node (node (node (node (lf 10000343173) (lf 15771959336) (lf 10000343173) (lf 10000343173)) (lf 12684992653) (lf 14295916691) (lf 1711436586065690684)) (node (node (lf 936845489248256136) (lf 138553498501216) (lf 936845489248256136) (lf 936845489248256136)) (lf 103366241058964) (lf 139103322218653) (lf 3244331)) (node (lf 119307280490633) (lf 17248542897) (lf 1062977070778040484) (lf 3424613)) (node (lf 99517413531813) (lf 7315497029) (lf 9298240007368015970476) (lf 10201096216))) (node (node (node (lf 11208351879) (lf 589891) (lf 11208351879) (lf 11208351879)) (lf 16040452263) (lf 1761367) (lf 210014103650366)) (node (lf 15944596496389) (lf 4228341787) (lf 6510338127) (lf 3359035)) (node (lf 120407060603027) (lf 1859779) (lf 62129454227529) (lf 3359091)) (node (lf 11745435815) (lf 7449731143) (lf 13577312605488510992464) (lf 10469531676))) (node (node (node (lf 92918464454789) (lf 16644595832) (lf 92918464454789) (lf 92918464454789)) (lf 11879702673) (lf 136904298930391) (lf 3252619)) (node (lf 117110136283283) (lf 68723570745373) (lf 1008928926708908190) (lf 3162443)) (node (lf 990895282651873420) (lf 1630279) (lf 132506789388457) (lf 3441021)) (node (lf 128104984289447) (lf 1712209) (lf 1007699) (lf 13087522846))) (node (node (node (lf 43432789811215) (lf 15772319828) (lf 43432789811215) (lf 43432789811215)) (lf 12550840499) (lf 16846151899) (lf 3211543)) (node (lf 17044108140563) (lf 139100905971885) (lf 1153045214564909264) (lf 3473751)) (node (lf 18144022470673) (lf 12101532530700077006856) (lf 68727060930637) (lf 98965710602256)) (node (lf 1925307) (lf 123709085556881) (lf 17181909224) (lf 14362001443))))) (node (node (node (node (node (lf 1204357) (lf 16643981347) (lf 1204357) (lf 1204357)) (lf 4094009381) (lf 1080978823360118928) (lf 1024123)) (node (node (lf 96217938927759) (lf 125358687682646) (lf 96217938927759) (lf 96217938927759)) (lf 3557187621) (lf 123709890978005) (lf 3391773)) (node (lf 47830836371475) (lf 4228341791) (lf 1876069) (lf 3375457)) (node (lf 53328528777241) (lf 1794253) (lf 110016382146554406048989228) (lf 123154966773776))) (node (node (node (lf 13221601413) (lf 13087703092) (lf 13221601413) (lf 13221601413)) (lf 7449485359) (lf 186922681647172) (lf 141304224653533)) (node (node (lf 5570224147) (lf 138553766936676) (lf 5570224147) (lf 5570224147)) (lf 1556646) (lf 9298167940976811344076) (lf 3178801)) (node (lf 118757524668552) (lf 140750240579760) (lf 16040927399) (lf 3309933)) (node (lf 125905424130181) (lf 14832738501) (lf 7449731119) (lf 123155503644696))) (node (node (node (lf 40134925950983) (lf 14362894422) (lf 40134925950983) (lf 40134925950983)) (lf 1450033) (lf 1540282755446259734) (lf 17249050865)) (node (lf 46732801155093) (lf 12819325083) (lf 6376087583) (lf 3244351)) (node (lf 981886983952621714) (lf 55531042054213) (lf 66528037642313) (lf 3408249)) (node (lf 11342766215) (lf 14027448519) (lf 141303419363565) (lf 123155772080156))) (node (node (node (lf 1155085) (lf 15033172040) (lf 1155085) (lf 1155085)) (lf 132503030833321) (lf 136903762026649) (lf 3449251)) (node (lf 117108257235077) (lf 16980091067) (lf 1585320401457250336) (lf 3359055)) (node (lf 34636696838159) (lf 13893165191) (lf 909419) (lf 3383707)) (node (lf 1044931881915957412) (lf 62127843418185) (lf 1666398938913718322) (lf 125354929586206)))) (node (node (node (node (lf 1597587) (lf 13087604776) (lf 1597587) (lf 1597587)) (lf 11879686309) (lf 5839167571) (lf 1007675)) (node (node (lf 82209907356971112272592904) (lf 136353804124246) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 4094074901) (lf 121510733455517) (lf 3309863)) (node (lf 18143619768341) (lf 12819325087) (lf 59930162274341) (lf 3490145)) (node (lf 319523) (lf 1925327) (lf 132507057823949) (lf 136349106503696))) (node (node (node (lf 1105927) (lf 123157382692916) (lf 1105927) (lf 1105927)) (lf 7449468943) (lf 186922681532436) (lf 1153060609606779068)) (node (node (lf 945853788618653843) (lf 16644923512) (lf 945853788618653843) (lf 945853788618653843)) (lf 8120606745) (lf 9298167940976408625308) (lf 3473717)) (node (lf 50029859676187) (lf 565315) (lf 130857454813382) (lf 3342703)) (node (lf 125906229436549) (lf 14832738445) (lf 16040714415) (lf 131951596797976))) (node (node (node (lf 40133852274697) (lf 15302418532) (lf 40133852274697) (lf 40133852274697)) (lf 26941055115281) (lf 122060287959250) (lf 17249018081)) (node (lf 46732801122309) (lf 9224227824150620029082) (lf 123710025195735) (lf 3227975)) (node (lf 10478020867438799912972) (lf 55531042021381) (lf 16175145189) (lf 3506553)) (node (lf 1384489) (lf 14966972615) (lf 141303419314385) (lf 131951865233436))) (node (node (node (lf 95118293082253) (lf 16107044936) (lf 95118293082253) (lf 95118293082253)) (lf 16174686377) (lf 1117015867454570648) (lf 3383707)) (node (lf 117110136348821) (lf 12685058221) (lf 193520556703776) (lf 3424597)) (node (lf 122606218076303) (lf 57729796874311) (lf 1958123) (lf 3506559)) (node (lf 1044931881915941000) (lf 62127843385361) (lf 1859795) (lf 136350046027806)))) (node (node (node (node (lf 4630618117) (lf 123156577386536) (lf 4630618117) (lf 4630618117)) (lf 12684992677) (lf 5839151123) (lf 1135045110511911098)) (node (node (lf 792713258540826760) (lf 15772418144) (lf 792713258540826760) (lf 792713258540826760)) (lf 103366241173668) (lf 123709890928797) (lf 3522857)) (node (lf 1677893641) (lf 12819226783) (lf 13134568226422339960868) (lf 3342691)) (node (lf 55528894308389) (lf 1679437) (lf 139104127393965) (lf 10200834072))) (node (node (node (lf 9597689991) (lf 131953475846196) (lf 9597689991) (lf 9597689991)) (lf 16040468655) (lf 972894631594852500) (lf 210014909087838)) (node (node (lf 29139004465171) (lf 138554572243056) (lf 29139004465171) (lf 29139004465171)) (lf 1405189057927249944) (lf 53332690001999) (lf 3227961)) (node (lf 87421711769747) (lf 1614019) (lf 130857051930790) (lf 3457393)) (node (lf 1026919682631049348) (lf 6376005711) (lf 62129856946257) (lf 10469269532))) (node (node (node (lf 92918464454791) (lf 16107044931) (lf 92918464454791) (lf 92918464454791)) (lf 11215841098488869093392) (lf 123709622509781) (lf 3187075)) (node (lf 117108257235091) (lf 68723570860061) (lf 122610245099679) (lf 3424585)) (node (lf 846763051944411276) (lf 954875284410613892) (lf 16175145129) (lf 3375485)) (node (lf 89464347790445215167578120) (lf 14966972559) (lf 9445818464106941382832) (lf 92369580261406))) (node (node (node (lf 918828891648401540) (lf 123159530176596) (lf 918828891648401540) (lf 918828891648401540)) (lf 1466419) (lf 14967087323) (lf 3178773)) (node (lf 7822230220957885309074) (lf 16980091053) (lf 141302345474257) (lf 3359063)) (node (lf 999903581552459918) (lf 99135754491495030974873608) (lf 68727060930661) (lf 86871082516496)) (node (lf 1925293) (lf 123709085573265) (lf 2039929) (lf 1597475)))) (node (node (node (node (lf 11074084997) (lf 131952670539816) (lf 11074084997) (lf 11074084997)) (lf 15906349229) (lf 14698602707) (lf 208915598884924)) (node (node (lf 936845489248239752) (lf 15301697636) (lf 936845489248239752) (lf 936845489248239752)) (lf 12819259559) (lf 139103053717709) (lf 3260715)) (node (lf 10268868744) (lf 17248526513) (lf 1044961022799544484) (lf 3457381)) (node (lf 95119098552453) (lf 14027432133) (lf 9298226494919463764140) (lf 13087473688))) (node (node (node (lf 13355835527) (lf 1597512) (lf 13355835527) (lf 13355835527)) (lf 12819226767) (lf 47834326425623) (lf 141304224751857)) (node (lf 29139004497941) (lf 94905178124558541550665754) (lf 53332689936415) (lf 3178813)) (node (lf 102815008776339) (lf 1613893) (lf 62129454227497) (lf 3391859)) (node (lf 96218610196615) (lf 5302181903) (lf 13577312605488510992432) (lf 13087506460))) (node (node (node (lf 92919001325701) (lf 16912449603) (lf 92919001325701) (lf 92919001325701)) (lf 16174686383) (lf 123709622509721) (lf 3293443)) (node (lf 86321931657349) (lf 11658617006051033448476) (lf 1004422578034032798) (lf 3195211)) (node (lf 990895282651824268) (lf 47834058006599) (lf 136904835899561) (lf 3473789)) (node (lf 97318121808009) (lf 53331750412361) (lf 1007667) (lf 10603790366))) (node (node (node (lf 43433863536647) (lf 131955623329876) (lf 43433863536647) (lf 43433863536647)) (lf 12148170899) (lf 14967070875) (lf 3375385)) (node (lf 47830433718291) (lf 139100905971869) (lf 1153045214430691536) (lf 3490135)) (node (lf 53328528793629) (lf 647245) (lf 68727060930605) (lf 13087408144)) (node (lf 128655344124076) (lf 132505178579089) (lf 17181909208) (lf 15033172003))))) (node (node (node (node (node (lf 1597573) (lf 16912449571) (lf 1597573) (lf 1597573)) (lf 3020201997) (lf 1080987069898670224) (lf 8389615707)) (node (node (lf 113810124972175) (lf 14362173526) (lf 113810124972175) (lf 113810124972175)) (lf 3557187605) (lf 139103322218715) (lf 3522845)) (node (lf 47830836371463) (lf 4228243487) (lf 59930162520133) (lf 3408225)) (node (lf 53328528777233) (lf 1925325) (lf 110016824881924623630434348) (lf 125353990062096))) (node (node (node (lf 11074183301) (lf 12080185396) (lf 11074183301) (lf 11074183301)) (lf 3154436111) (lf 186922681647124) (lf 141304224522429)) (node (node (lf 12013707411) (lf 16107044971) (lf 12013707411) (lf 12013707411)) (lf 12752142502) (lf 8265136760400524181660) (lf 3326259)) (node (lf 1269787) (lf 17181425840) (lf 15637995687) (lf 3211631)) (node (lf 99517413499013) (lf 15906480325) (lf 13503521126143666798638) (lf 125354526933016))) (node (node (node (lf 40133852209157) (lf 15033172035) (lf 40133852209157) (lf 40133852209157)) (lf 26941189333009) (lf 119311441748167) (lf 17249050849)) (node (lf 29139004465157) (lf 16845889723) (lf 6376054863) (lf 3309887)) (node (lf 1286173) (lf 46734143692805) (lf 66528037642281) (lf 3424633)) (node (lf 11745419399) (lf 14966989007) (lf 132507192074417) (lf 125354795368476))) (node (node (node (lf 24740957921293) (lf 15301640264) (lf 24740957921293) (lf 24740957921293)) (lf 11879686289) (lf 136904298930329) (lf 3482023)) (node (lf 117110136316053) (lf 103916399665309) (lf 193520556818464) (lf 3293521)) (node (lf 86441664369572614550798358) (lf 14430036103) (lf 876643) (lf 3408255)) (node (lf 8560081976655523119240) (lf 62128917192781) (lf 2056419) (lf 10604077086)))) (node (node (node (node (lf 106662426886276) (lf 11274879016) (lf 106662426886276) (lf 106662426886276)) (lf 12685025453) (lf 6107603027) (lf 16980599003)) (node (node (lf 82209907429036952849072136) (lf 138552827412566) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 3557072917) (lf 139103053766813) (lf 3408169)) (node (lf 1677910037) (lf 1564847) (lf 13134568226422340206660) (lf 3514795)) (node (lf 417827) (lf 1794243) (lf 132507057823917) (lf 138548129792016))) (node (node (node (lf 1543626759) (lf 125356405981236) (lf 1543626759) (lf 1543626759)) (lf 91277957943850287122137102) (lf 121510599237781) (lf 1139548160517701820)) (node (node (lf 1220629) (lf 16912449643) (lf 1220629) (lf 1220629)) (lf 8120508441) (lf 1826911) (lf 3506485)) (node (lf 50029725442067) (lf 581699) (lf 130857454813350) (lf 3375473)) (node (lf 810742502202318980) (lf 15906480269) (lf 1080995317913600174) (lf 136349643374616))) (node (node (node (lf 40134926016521) (lf 1925187) (lf 40134926016521) (lf 40134926016521)) (lf 62125695672361) (lf 118761685926086) (lf 17248952545)) (node (lf 83417800140907063963435012) (lf 1548349) (lf 123710025162959) (lf 3342663)) (node (lf 121508719730843) (lf 125908377247941) (lf 16712016101) (lf 3539321)) (node (lf 3288670245) (lf 16040714439) (lf 9445818464107210014896) (lf 136349911810076))) (node (node (node (lf 112710479126669) (lf 16643981384) (lf 112710479126669) (lf 112710479126669)) (lf 132503030800529) (lf 1117015867454554264) (lf 3244303)) (node (lf 117110136283269) (lf 12685058205) (lf 141302345490649) (lf 3473749)) (node (lf 104464276209806) (lf 57729796874309) (lf 1925347) (lf 3539327)) (node (lf 10994736881380318609442) (lf 62128917192721) (lf 1859763) (lf 138549069316126)))) (node (node (node (node (lf 4630683653) (lf 125355600674856) (lf 4630683653) (lf 4630683653)) (lf 11611185293) (lf 14430150867) (lf 2072701)) (node (node (lf 936828446616682632) (lf 131956428636256) (lf 936828446616682632) (lf 936828446616682632)) (lf 103366241173652) (lf 139103322218701) (lf 3162411)) (node (lf 2214797321) (lf 12819341489) (lf 130307497435301) (lf 3375461)) (node (lf 55528894341157) (lf 5436448837) (lf 9298240007368016167116) (lf 92369177608216))) (node (node (node (lf 11208302727) (lf 136351522422836) (lf 11208302727) (lf 11208302727)) (lf 12819226791) (lf 990909030104334484) (lf 210014909087806)) (node (node (lf 46731190509587) (lf 138555109113976) (lf 46731190509587) (lf 46731190509587)) (lf 4228358203) (lf 6510338135) (lf 3309881)) (node (lf 102815008792731) (lf 1630403) (lf 1908841) (lf 3482023)) (node (lf 1368103) (lf 7449747535) (lf 62129856913489) (lf 92369446043676))) (node (node (node (lf 92919001325703) (lf 16107724912) (lf 92919001325703) (lf 92919001325703)) (lf 11879702697) (lf 136903762043093) (lf 3195139)) (node (lf 99516339626131) (lf 68723570810925) (lf 122609976598687) (lf 3457353)) (node (lf 990878240020267148) (lf 1026932878448541828) (lf 16712016041) (lf 3391869)) (node (lf 92919941079177) (lf 16040714383) (lf 9445818463007429755056) (lf 98966650126366))) (node (node (node (lf 918828892453707908) (lf 125358553464916) (lf 918828892453707908) (lf 918828892453707908)) (lf 11289668610479358230546) (lf 14832853203) (lf 3227925)) (node (lf 7822230220957683957892) (lf 16980091037) (lf 1153045214564942040) (lf 3408215)) (node (lf 122058542669966) (lf 12101532526851584983048) (lf 62129722662989) (lf 9663963152)) (node (lf 1532079) (lf 132505178595473) (lf 25233924200) (lf 589859)))) (node (node (node (node (lf 13221568645) (lf 136350717116456) (lf 13221568645) (lf 13221568645)) (lf 15906218125) (lf 14430134419) (lf 1711436586065690684)) (node (node (lf 1543675923) (lf 15772450916) (lf 1543675923) (lf 1543675923)) (lf 12752142502) (lf 121510330736797) (lf 3309867)) (node (lf 14496768148) (lf 12752224432) (lf 1062975421309026468) (lf 3506533)) (node (lf 125905692598437) (lf 14832771277) (lf 1957999) (lf 10201137176))) (node (node (node (lf 13356032135) (lf 14227767363) (lf 13356032135) (lf 13356032135)) (lf 16040583343) (lf 1540282755446358086) (lf 141304224751841)) (node (lf 46731190542357) (lf 12819341499) (lf 6510338079) (lf 3277117)) (node (lf 120407194820755) (lf 46734412161093) (lf 66527500738633) (lf 3506547)) (node (lf 11745435815) (lf 7449862223) (lf 111225344864161882050265136) (lf 10469572636))) (node (node (node (lf 92919001391241) (lf 16913031292) (lf 92919001391241) (lf 92919001391241)) (lf 132503030849681) (lf 136903762043033) (lf 3326211)) (node (lf 99516339658901) (lf 11658900734477227884572) (lf 1843297) (lf 3244363)) (node (lf 1302559) (lf 47833655336967) (lf 136905372803241) (lf 3506557)) (node (lf 128104447385737) (lf 62127843434569) (lf 811091) (lf 116558836432926))) (node (node (node (lf 9961593105863934074886) (lf 136353669906516) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 1532083) (lf 14698569883) (lf 3408153)) (node (lf 17044108140551) (lf 139100905906333) (lf 1859683) (lf 3359067)) (node (lf 18144022437905) (lf 12175328519692063703106) (lf 62129722466349) (lf 9664266256)) (node (lf 1417261) (lf 132506252353681) (lf 16712007896) (lf 15301640227))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22e60298059001d 0x3a40d382f90535 0x22f613c82a09177 0x22fe07481a10535) (w 0x1102460c6050c71 0x85c0aa48c3881a 0x176c21248c5842a 0x1d6c37788c78c32)) (q (w 0x1c6c38e86650cce 0x15d41a2853b0a2a 0x232e2ed86389193 0x1d2466c7590e31) (w 0x12e422240758752 0x23461778296919f 0x1b44469c7650de9 0x235e3ac875691ab))) (q (q (w 0x236e30c88d98e0e 0x237e2c088dd89ce 0x14ba0ecc1d9063d 0xa41ab48e18bde) (w 0x18a421884330b16 0x19f2471c4190c1e 0x103421348e591a6 0x34c071800e91cf)) (q (w 0x23ae3b2876291d3 0x187431c88ed8eaa 0x1cc2477c6050992 0x9fc0a148f191ae) (w 0x40446748f38502 0x20e42c5882e919f 0x193444d48f5906a 0xc4c0fe48f78c82)))) (q (q (q (w 0x1194430430d861a 0x23ee3cf886f11f3 0x23f6437846710c9 0x1d6434248ff8f3e) (w 0x1d943a146858e0e 0x1d9437449018ec6 0x1d4c36e49038dea 0x20442318814920b)) (q (w 0x24263b28704920f 0x2436275890b8ec6 0x103421f89030851 0x19b439d85e4921f) (w 0x24463a486aa8e77 0x244e432845d10c5 0x144a48ac7370df5 0x1d6437549178bbe))) (q (q (w 0x146248dc7071233 0x242437a491d8b16 0x1c3248fc43f1213 0x181431a49218e1e) (w 0x24963a486ec9247 0x10fc493c5db0c69 0x198c38384ec9253 0x19ec084492b8dd6)) (q (w 0x1ee407387c08213 0x24b613081fc8cf7 0x13b2497c26d0651 0x2022342c1490d0a) (w 0x1cba498c81101ce 0x39c43f49338eca 0x162c3184935906e 0x1a7c38186e0926f))))) (q (q (q (q (w 0xa8a49cc1ef06fe 0x9f414b493b8382 0x3a49fc0db127b 0xf04494494181b6) (w 0x9b419043c1877a 0x251618182a09287 0x1a860f786610d41 0x1d8c37588cb0851)) (q (w 0x1c14383866d0cc6 0x105c219494789d6 0x252e0e082a49293 0xa04150494d8622) (w 0x254630881fc929f 0x19ec06f80e11051 0x254e13c82968cf7 0x1aa24aac20d03f9))) (q (q (w 0x216c00746a98eb2 0x21bc22f886292af 0x1c7439b86ee92b3 0x2576289842912b7) (w 0x257e3d685390f4d 0xa924b0c2fd052d 0x15d43d349638376 0xa442f1842a92cb)) (q (w 0x259e495842c8857 0x1d1a4b4c70f0de1 0x24643a2496b8e92 0x1244242839292db) (w 0x25c6305863892df 0x18e24b9c5f10545 0x1a7c0f749758bba 0x24ce49987628d3f)))) (q (q (q (w 0x17da4bbc1c503d5 0x66c0f6496d92da 0x9b4193497984c2 0x25f6465844092f7) (w 0x25823edc7db001d 0x12fc4a3496184f2 0x25fe17b8328928f 0x1d6a4c0c36310c5)) (q (w 0x1d243ad49119222 0x250607789409307 0x18724c2c5270bfd 0x61c27449878c0a) (w 0x2626302861a89d3 0xc7a4c5c8ed0c35 0x3a4c6c2370462 0x1e9a4c7c0dd01a2))) (q (q (w 0x26462b985750a36 0x166a4c9c0dd0249 0x11f426c4995874e 0x5dc0b783cd132f) (w 0x184e30985f29333 0x1c9a4cdc4b7087d 0x24162d3837f120a 0x1be24cec09b0ee1)) (q (w 0x1b524cfc7690e92 0x268e38489a18e92 0x269e27589a586f2 0xde4021804f1339) (w 0xc1c0f7499d8da2 0x13c3b849a9860a 0x26741bc82671357 0x1d0432c49ad8da2)))))) (q (q (q (q (q (w 0x26a4000869b135f 0x111431c80a5020e 0x19b437a8763087e 0x7f400881ff135a) (w 0xa0413f8793001e 0xd6c19b82a102ee 0x1e6c3d487950f56 0x14644b240a5896e)) (q (w 0x9142cd833d0b86 0x1cbc4ce89ad06e2 0xfa42d887ab0da2 0x2924b2c5490f62) (w 0x19b43b186390606 0xfc1ad854912ca 0x1ec430283e9096e 0xcf428c87a6814b))) (q (q (w 0x18641b885730aea 0x198c33287570daa 0x147410c859a92cb 0x8640f6499d8a32) (w 0x17ca4d6c59b0426 0x70c3cb49b18c2a 0xe0432081c9014a 0xf441e283cd0bf6)) (q (w 0x14a43cf833706d2 0x115c3d18527007e 0xbec0fe40a5930a 0x26bc36f49b385d2) (w 0x18524d7c37f0002 0xa042f982a1058e 0x29432587ac936b 0x138a052c5270bf6)))) (q (q (q (w 0x1d5c30e48db91b6 0x236430e49b78cc6 0x26724ddc4ed1373 0x176428849bd86a6) (w 0x270613c8298937f 0x270e33686f51335 0x271637587590da5 0x120a4e3c46b0bfd)) (q (w 0x7f2241c139091e 0xbfc0fe49c98392 0x242c31c42eb85d6 0x197e330865e85ff) (w 0x2652330c27d0159 0x7b428e82130b96 0x143a2e5c1a30a36 0x1bac38c84250bbe))) (q (q (w 0x35c00749958cc6 0x138a4e5c29701d2 0x6ac3d349cd9242 0x14724c8c9910aea) (w 0xcf41a287a70356 0x1d5c33186d306e2 0x3c0fe89910c32 0xd6c19b828104fe)) (q (w 0x259438449918f56 0x1e4c25f84e30e0e 0x18144c882a10622 0x1eb41f487b106b6) (w 0x192c3d685490392 0x1e842948527007e 0x19040e18797014a 0x25964698754814b))))) (q (q (q (q (w 0x138c30c85b50c69 0x199438287550ed2 0x10fc37a86f90cda 0x273e38786fc9323) (w 0x22fc00780d71279 0x24f606b8960917f 0x274618186030c71 0x1e7a4e9c27f03f9)) (q (w 0x181430c40a5814a 0x275e13c85f293ab 0x17ea4ecc0cb084d 0x29605289db8a4e) (w 0x13b24eec3e909d5 0x278630c89df91b2 0x278e0ca85430a25 0x139a4f2c30b0645))) (q (q (w 0x246c273491f923e 0x27a61f484ec93cf 0x139a4f5c9b909cd 0x1c3c36c49ed9212) (w 0x1a02349c69313df 0xbcc18646818cd6 0x13aa4f8c329064e 0x70c40849f387de)) (q (w 0x10924fac8290552 0x2fc3dc49f7868a 0x27ee492875a93f3 0x15cc19e8619085a) (w 0x109a4fec51b0a3a 0x1d6c378861d0bb6 0x1aac35786650cd2 0x196c32c80008cd3)))) (q (q (q (w 0x15d428c88848cb7 0x240c4cd46ab8ae6 0xc824ffc40d084e 0x1672500c2370462) (w 0x16762e785d50742 0x222a501c13702e5 0x15d443646ab8d56 0x12fc3f04a0590ce)) (q (w 0x10743094a07896e 0x163c2c681fd0726 0xd1441746138ad6 0x1a843964a09904e) (w 0x28361cd86189417 0x283e0e489d30541 0x28464078345102d 0xa743094a138386))) (q (q (w 0x15ac2c781c9141e 0xe141c389b48c27 0x146c015800f06aa 0xac1ac4a158a32) (w 0x286613c8294942f 0x283c13f82c70be5 0x20ca50dc1c903fa 0x19ac34a4a1d84f2)) (q (w 0x287e0df81fc8d2b 0x20bc28785431011 0x1c6c21680c5104e 0x18643ad86650dda) (w 0x15d432588349443 0x278c40e4a23905e 0x28962ba864b10da 0x192c1bb85491141))))))) (q (q (q (q (q (q (w 0x289440b886700a2 0x198c33386d30e3a 0x31421686eb0dde 0xdda333ca211446) (w 0x202441a80510a92 0x198c06286d3104e 0x186410c875713fa 0x15ac2b986131436)) (q (w 0x102c2ef8667142a 0x149c01f835b066e 0xd8c30286170a52 0x2852309c1c30846) (w 0x199e19b85ff088e 0x205c32585751039 0x199c51182a9142b 0x19943ad86190ae6))) (q (q (w 0xfc30984250dda 0x181430b85290a4e 0xde2309c1c30846 0x284a510c3e90a92) (w 0x286a509ca090552 0x17fc2b58219088e 0xcf450985190a3a 0x184e29485270c26)) (q (w 0x272335c66b0d61 0xd1c43346b184d6 0x184c0524a13869a 0x6a450c461393b6) (w 0x22f450d8319144b 0x7c1d38354944f 0x68c2e5851b0a3a 0x199e01f86668b97)))) (q (q (q (w 0x6b4007841f1435 0x2702514c51d0352 0xcf428b842d015e 0x1d6c33286ed1452) (w 0xcdc2b585730c32 0x18142948527007e 0x14a429386670c26 0x13b2333c6170846)) (q (w 0xfa41b84a299346 0x1a6e34d81ee9457 0x28b630c89fb084d 0x143a517c1c3101d) (w 0x150c4504a318bb2 0x14451083771467 0x28841a288a0946b 0x28545028051146a))) (q (q (w 0x1994369875b0c32 0x1bb637586ed0cc6 0x1f9451ac3111179 0x199438484ed0302) (w 0x22841f48a210daa 0x22f251bc051068a 0xdfa51cca190632 0x64c51c4a3b8dbe)) (q (w 0x1d6c332871b0a22 0x21b4502853d0c32 0x177c2168a3710ce 0x284430286ed084e) (w 0x199630286ed085a 0x1992376c2e103f9 0xd6c309864b0386 0x199633389db014a))))) (q (q (q (q (w 0xdc430c88d70da5 0x14ec1f48575068a 0x28463e387cd0f7e 0xd6c50882ef12a5) (w 0x64c14d4a118c0a 0x7f251cc513146f 0x2842173c2f905ce 0x199c4ed86130c96)) (q (w 0x29433280bf015e 0x10942ed861c85f3 0x184e33186eb0eae 0x1c2c332c7370e69) (w 0xd1429d83708ccf 0x28f601382969423 0x17ea51fc215052d 0x19042fd4a418c7a))) (q (q (w 0x291639b86d69487 0x1dfa4fcc0c513f1 0x272523c3e907de 0x149c5214a498802) (w 0x29362c9851a9497 0x2527c9190cfd 0x17ea329c6550ca6 0x149c45a86558c96)) (q (w 0x604057894694a3 0x22943f78297068a 0x289c18183110632 0x17ec2ff84470542) (w 0x2084154883904f2 0x22c429485270386 0x251e4388a5107d2 0x251a528c311063d)))) (q (q (q (w 0xbe605282f91496 0x251e13c82e71395 0x139a4e5c40d1335 0x270c3824a53830a) (w 0x295e18188bc94ab 0x251a355c33d0d55 0x1d5c4c349478392 0x137c4e34a598cc6)) (q (w 0xbe617c84230a4e 0x247a166c27f0599 0x295c46549c7896e 0x12dc37a87631336) (w 0x2976008865a94b7 0x139a52fc3e91115 0xd4c28e4a618e0a 0x299622b85fe94c7))) (q (q (w 0x115c1b4838d0dd9 0x27042ff8297042a 0xcdc4a081c904f2 0x22fa533c527007e) (w 0x298245fc1bf05ce 0x296c3e0866d030a 0xfc1ad8337128e 0x299c25b887b014a)) (q (w 0x6144f0466d85f2 0x22fc43b87c10aea 0xfa4440887b0b96 0x1d5c30c45cb90c2) (w 0x1b4c2ba86638cc6 0x1445138a2110ee 0x111c43085cb1022 0xfc1ad833710e6)))))) (q (q (q (q (q (w 0x181443d80a50a52 0x192c43e85270bfe 0x299c525888113b6 0x27d4223c66d05f2) (w 0x113217cc0a505f2 0x4d40ac45cb895e 0x22fe03680988cdb 0x251e1b18a5f1301)) (q (w 0x26624c0c2670131 0x242427549998622 0x27d625b89e1888a 0x204a513c3530871) (w 0xa042f94a5b896e 0x4d40564a5f8836 0x298620d828101b2 0xcf429d899d105d))) (q (q (w 0x1d94368837306f2 0x11144fa86f5022e 0xfa425b8381071a 0x26643eb4117906a) (w 0x209c32581170202 0x14a4293835b1056 0x111c52580a509be 0x1f5208bc36307a2)) (q (w 0xd8c1e881c31332 0x111e26f810106e7 0xfa4275818106e5 0x1d9438281c3103a) (w 0xd6c22384450dea 0xd8c52d881309be 0xaa432581c3145e 0x149c2fd80a5022e)))) (q (q (q (w 0xcdc5328368814b 0xfc29382f9014a 0xa5c10a86ec814b 0x9e408bc1c91382) (w 0xcf44ce42f991d2 0x1b445088371114a 0x22d43b283e90a92 0x20844e5864b0dea)) (q (w 0x1904440888f10e2 0xd6c1b483810bf6 0x17fa1b9c03f066e 0xdce1b9844788be) (w 0x27fa04bc059012d 0x70c1b949f58196 0xdce2938529014a 0xda2525c4650bfd))) (q (q (w 0x292c1b9838d088e 0x294293803f066e 0x2541d1840086e7 0x4d40b743a38136) (w 0x103449589d894cf 0x29a6057811e9257 0x278a535c6690521 0xfc40c887f9068a)) (q (w 0x1c8c37381ef0b0a 0x1cac3a987030d32 0xedc2da85a70e4e 0x82c1698183060e) (w 0x18e431a85630732 0x186430e84e709c6 0x1d5438287170ed2 0x1bd437c87650e92))))) (q (q (q (q (w 0xfc625f8605088a 0x1b9e16c817d13d5 0x2662391c5750c31 0x1f844ccc36907a2) (w 0xfc19b85ff08be 0x29b605284df0a4e 0x6445054a6f896e 0xedc11585e50b4e)) (q (w 0x82c2da82d30512 0x138c31a88c10ac6 0x1da439f86190c3a 0x1d2438787550e0a) (w 0x1bd437c86fd0eca 0x181420689cb13fe 0xd6c5378a6d0dfb 0x117c4cc473f86e6))) (q (q (w 0xcdc52585ff0fbe 0x29426f8527007e 0x105c226473f8e7e 0x282e22388729333) (w 0xb2616582c90be5 0xda2165c4b70df9 0x2882536c337071a 0x1d2408e86d50086)) (q (w 0x138c3e08709131e 0x12fc37e86050dce 0x7fc5074a6f87d2 0x1db446083031352) (w 0x186a4d4c70d0e1e 0x21f22bec57d05ae 0x584275864b07d2 0xf8c2714a71897e)))) (q (q (q (w 0x1d0436f837f14e7 0x3c00880010cb2 0x266c2058413136a 0x18e43b487490df2) (w 0x12fc302861714e2 0x4143fc883f10f2 0x29bc2d34659820e 0x18d44608727060e)) (q (w 0x1c3c34c876d0ea6 0xfc432c870d1352 0x21e43fc881110c2 0x1814294835b0dfa) (w 0x29b439f84bf06e6 0xec41c58a4b0386 0xcdc052852706d2 0x1aac1b843f1807e))) (q (q (w 0x1d243af86d50c32 0x138c38687090e1e 0x192c44589470a92 0xda41f888631026) (w 0xfc19b835b0386 0xdcc30285290a4e 0x149c223873f097e 0x8e404443f1814a)) (q (w 0x29429384468cb3 0x1b7e3af87228d57 0x20d430284b71321 0x20ac414840d0c96) (w 0x1aac1f8837306b6 0xdce29380a51496 0xbe21f8c2ed0dd9 0x2941b98369071a)))))))) (q (q (q (q (q (q (q (w 0x29601f86ab066e 0xbe617682e11391 0xdce2ba860511b5 0x21dc43e84b707d2) (w 0x276a355c87310c2 0x119c2ff40a5814a 0x1a4e34983768ddb 0x187237ec4170869)) (q (w 0x32c473870d93f6 0x8e4045473f85b2 0x264610681b0928f 0xa5c14a832901d2) (w 0xc443eb49a985de 0x276e08089c9854a 0x96c13382c103f9 0xb061938323053e))) (q (q (w 0xc9c191825b07e1 0x29be05f88e694db 0xa52538c45b0bf9 0x84c31585eb041a) (w 0x2396472811894eb 0x109a53bc3ed06f1 0x29ee3028a798e1a 0x29f6095812d1271)) (q (w 0x18d4499c9330b81 0x293e527811894ff 0x20dc540c2790545 0x2a1623085fc9507) (w 0x19242fd4a878c9a 0x140c2984a898aa6 0x572546c54f1517 0x83c1394a8f80da)))) (q (q (q (w 0xb041938323046a 0x9e429a88330c9a 0xaa40e6829f0bde 0x27141bd42c19512) (w 0x28b2548c429138b 0xb02549c5750c0a 0x1ba421242c18622 0x103450486f50eca)) (q (w 0x118426488291186 0x276c3eb864d0bfa 0xb0454682a304f2 0x193453842c18552) (w 0x29c4540882a952b 0x260c38d4a978c9a 0xb041548a969533 0xb0615782a91506))) (q (q (w 0xca2541ca951055 0x7f450c8a97841a 0x22f411b830b07e2 0x2a6e3268a711112) (w 0x9e451eca3d1431 0xaa454d8a82953b 0x22b408b4a9f8582 0xbe450c411784f2)) (q (w 0x20dc08b88ad004e 0x2a8620f844e85f3 0x5141c9849902b5 0x105c20e84cf01e6) (w 0x3ce550844f08a2 0x12661a289170851 0x1c64079845510fe 0x1a3c39b87590dde))))) (q (q (q (q (w 0x228c2a181d50d22 0x28640d482170326 0xc4418583f103fa 0x22b40db88bd046e) (w 0x14443780af10b6 0x42c08b82f910de 0x14942eb4117906e 0xc2c15042f98ba6)) (q (w 0x280417c826903fa 0x15cc2ba88b30c9e 0x176430c4525915a 0x2a7c08b888c9547) (w 0x45e16082af0552 0x250254fc7691181 0xa5c42d8aa58396 0x20dc11b83f104f2))) (q (q (w 0x2a9e15788ad0552 0x1da432388c1116d 0x230c37c87490652 0x28641068aa710fe) (w 0x1fb40fe81010992 0x8dc188830b07e2 0xaa441b88ad0606 0x2fc53d4aa7855e)) (q (w 0x230c48184269553 0x20dc55388bc9207 0x45c16082af0552 0x144025877e954f) (w 0x17cc05484208097 0xfc42b8839110a6 0x2aae13c8a191382 0x2ab617888b107e1)))) (q (q (q (w 0x2a7454bca970361 0x10a40578296955f 0x1f1c3e5834507e2 0x1a4439b86ef14de) (w 0x14dc0db805103aa 0x64c13c854f1352 0x17ec0e685231556 0x19342fe84610392)) (q (w 0x2aba348c40d0876 0x1a4443589a987e2 0x7342918aab0a9e 0x17f423081c90bf6) (w 0x26a2348c43b0c9a 0x153c555869110f6 0x10ec0e681c90a46 0x19342fe84610bf6))) (q (q (w 0x10344fc8a2c8a47 0x20d441788290aea 0x17f4544854f08c2 0xbd441c86050bf6) (w 0x193418581fd05e6 0xbcc0fe46919066 0x1a4415049a985c6 0x27e45494aab8a46)) (q (w 0x20bc4148839081a 0x153c230883505ea 0x17ec2fe8a891436 0x26a455585ef0be2) (w 0xaa429188330c9a 0xfb43bd4a1b8392 0x1b44194837b04ce 0xd1446186f50eca)))))) (q (q (q (q (q (w 0x209c417882900a2 0x14dc2a78461106a 0x13242fd85fd1512 0xc2c3eb81fd0202) (w 0x1bd6419864d0622 0x148c50d8a010646 0x2a9c50dc2a90c9a 0xa5208bc2c1022e)) (q (w 0xb060f9827b0362 0x148e54085231535 0x110e36b89150885 0x150c1a2869303a9) (w 0x7f443f81a91146 0xa5c18581931282 0x7241f888bd052a 0xd6c54081b7007e))) (q (q (w 0x148c4568279066e 0x2bc216469380a2 0x245601f82a28daf 0x1a4a549c3cf0b5d) (w 0x85c0ae4693855e 0x148c349886e9537 0xdda291c2af022e 0x20a41a2840d0886)) (q (w 0x153c23089db105e 0x17ec2fe8a1b0a6e 0x193408b835b1506 0xabc1548523106e) (w 0x1a4437a411780a2 0x45c4134443861e 0x14ba08bc2a90a46 0x116c2ff45238a06)))) (q (q (q (w 0x1a4e3a487328d23 0x10aa37ac2d90521 0x26a2215c0cb05b2 0x1cce1938329061e) (w 0x9740fe89a913c9 0x1c6a4edc73304d2 0x256c2874a1b8e92 0x2a9e2b9862a92b7)) (q (w 0xc3253fc60514fd 0x2aae191832904d2 0x2abe1f984cf09f5 0x186a558c2d911dd) (w 0xd6c29a4ab38aea 0xdd40db859f156b 0x13c1f681d50b7e 0x1d243ad89d486eb))) (q (q (w 0x99c39945bf8e36 0x15d42df85148e37 0x7f22dfc195068a 0x2a6430f471b8e36) (w 0x1ab42154ab78a2a 0x149c151442b8dde 0x1d544ea4ab9889e 0x132446087630eca)) (q (w 0x16fc2ba88630fba 0xdc00d80628b7f 0x2aee091811f0546 0x119c55ec64d0bf9) (w 0x2b0639b871c957f 0x2b0e091801b023d 0x1802562c54f0bfd 0xa6a324c6490aa6))))) (q (q (q (q (w 0x1a4c36a4ac781be 0x13c1f6837b0b86 0xb3c0578a368dab 0x2b2630d84290a2a) (w 0x1d643ae86ef0e32 0x1cd639a87310e6e 0x1bac38c87571591 0xc3411883268eaf)) (q (w 0xc32564c2ed07e2 0x2b2e191832904ce 0xc3412d80850485 0x2b2c17683f11592) (w 0x132452b86388487 0x1d643b382430f26 0x1cd42de859f0eae 0x15d420687ab0c0a))) (q (q (w 0x15d41a286d50ee2 0x17ac55385148dab 0x1cd614d82970326 0xeac2cc82130651) (w 0x2a5a3abc62b0c5a 0x1d5c2f58295004e 0x1bc4387871f0e6a 0x1b543d882f1084a)) (q (w 0x1e8420687a7068a 0x1e8c29b854f0f5a 0x17ec544846111fe 0x73426f85fd14e2) (w 0x1b5632687ab0bea 0x1e4c3b384c90c71 0x1bac18183110eb2 0x180c20684250646)))) (q (q (q (w 0x1e9c1a287ab0eae 0x1cdc37784248eaf 0x15d428a8a978e3a 0xd140ca87570f62) (w 0x1eb43d0840d0f4e 0x23fc3d185370a9e 0x29c42fd8a8908c2 0x19342fa84df0bfa)) (q (w 0x7f23abc6d50f32 0xca4185830f04d2 0x1abc1484aa78646 0x278c38785e11593) (w 0x1cdc212871d0de2 0x6541a2842b0196 0x1ccc12e89a88e3b 0x278e0e4829e8e6f))) (q (q (w 0xa7c3b885ef06e9 0x96c34786d30e62 0x26a43ac83170392 0x14543c887190e66) (w 0xb3c3d585750e3a 0x2b221bac345032a 0xa7c37882750e1e 0x32c18781c90852)) (q (w 0xbdc172879103fa 0xd141ba87b105ea 0x1e8420687a7032a 0x23fc3d185370a9e) (w 0x17f453885fb08c2 0x1d5c1678a890f5a 0x1eac32686d50f32 0x45c26f85f5157e))))))) (q (q (q (q (q (q (w 0x18744c1874686eb 0x1b56302868f8bee 0x173a398c27913c5 0xc3c39847578c9e) (w 0x1eac47fc3f10e63 0x1ebc15587991307 0x2b2646987429513 0x1102566c9010bed)) (q (w 0x2b2620685f71592 0x1e624f1c30f13c5 0x7f2567c2ab0e62 0x2b4e0d48ad18616) (w 0x132456acacd1181 0xaac540879895af 0x2b6e13c829e95b3 0x1eb256ec7450bed))) (q (q (w 0x14ac3cf88c90eae 0x3c20f84530a4e 0x1e8c25781cb0f3a 0x64c18887930992) (w 0x1e9c0d38219041a 0x7f456c8a190352 0x1e6456787ab0616 0x191c19447578556)) (q (w 0x2b7e22a899895b3 0x2b643d887570f42 0x13243d18a19041a 0x1e4c1558799095e) (w 0x1eac18581fd0622 0x24540074757959e 0x2b8622684510152 0x112400785291369)))) (q (q (q (w 0x3cc5708915099a 0x150456a40f38f46 0x7f450c81a90f4e 0x1ec2224c7af0f56) (w 0x2864106844915b2 0xc2c3ab87ab03fa 0x2b3c15587990606 0xa6a224c7af1512)) (q (w 0x22f2294c01b003a 0x1ebc15587990892 0x23a2224c375022e 0xe3c4d847578396) (w 0x228a4d8c3390676 0x25b447349b58a3e 0x2b3e2c5862a9513 0x15ac571c62b1161))) (q (q (w 0xca410681fd0ae2 0x48a572caad1432 0x23a4210803708ba 0xe442b788530be6) (w 0x8340fe8ae78ae2 0x286419480d301ce 0x2222574c27912a6 0x23a2575c45d11de)) (q (w 0x2bac08f8123006e 0xb3c1f888530fd2 0x2b9a474cae515d2 0x1d5a573c0e701a6) (w 0xc644a98ae71362 0xc4418588e90c8e 0x22f4181823704f2 0x8cc4aa47579502))))) (q (q (q (q (w 0x255601c853091d3 0xa5c14d827b11d1 0x1d342fb49b18652 0x2ba636c870f15cf) (w 0xc2c30b864715c9 0x39c21a4aeb861e 0x186447885c295db 0x2bbe00f851c91e3)) (q (w 0x2bc621289fb0c31 0xdea579c4c91591 0x8d41934af587da 0x2be620b8aec95ef) (w 0x29f232fc65f0001 0x5ec0a5814d00ce 0x2bee30288f080cf 0xdea57ec2130a3d))) (q (q (w 0xc0c1914aff809e 0x2c0e12e83f09603 0x2c162a385411141 0x191c1788aeb0645) (w 0xdc1514aeb916e 0x72c1514b078246 0xc9c18783f09613 0x7241524b0b8652)) (q (w 0x2c3e1298782961b 0x5da588c8ef0fd9 0x6b414c4b13810a 0x2c5e11d829e962b) (w 0x1d1a51fca3f0531 0xb3c51b46938d26 0x2c66181829e946f 0xc54152823902ed)))) (q (q (q (w 0x2c6e11882a4862b 0x1eac12286471615 0x1eac47f8296963b 0x2b5c0794b1f84f2) (w 0x7f414a8217034e 0xc4418583f10f26 0x22f415187310606 0x2c7c13c87ab0f3a)) (q (w 0x94c3d640f38f62 0x91418f4ad78ee2 0x3ce58e80f2963f 0x2bc0d484990f4d) (w 0x1e7c3d08a3f052a 0x7f426487a308aa 0xc2c1878ad50f26 0x260c58f83030622))) (q (q (w 0x1d143ac86eb0e32 0x3cc58e87b10bee 0x73c15787ab04f2 0x3ce3ab844903a6) (w 0x1c663c782531169 0x260e3c0825310f9 0x2c7601b803b0129 0x2baa590c8ad11fd)) (q (w 0x230c37c8749153e 0x21fa54fc1010992 0x9e414b8a9f154a 0xc443f6830310b6) (w 0xf6c2924a9f963e 0x1b4c38f837b0a2a 0x1bac37887590e1e 0x2bac1a282790dae)))))) (q (q (q (q (q (w 0xa5c14a81a91146 0xa8c456830b03fa 0x2c7c187886f04f2 0x113c48a89408a4b) (w 0x21fc22a8417052e 0xa8c54f888d0a4a 0x2c8442d87af04f2 0x2fc0808a4e8a4b)) (q (w 0x21ec3f48a6f02f2 0xfc43d587cb1112 0x1184188832905de 0x2af453888bd0e62) (w 0x74412285250c9a 0x1d5c22481d3039e 0x2c6c19340f381e6 0xb940fe81d3861e))) (q (q (w 0xaac419864705ea 0xb3c36a444981e6 0xaac2a588268a4b 0x112441c852501e6) (w 0xa92224c2ab01e6 0x1bc617986d7941e 0x7f23abc037001d 0x3a4a0c2f505ca)) (q (w 0x17c4140844f0072 0x18e4301862a941f 0x1d1c41c87490ed2 0x132410985f715aa) (w 0x20d43eb81fd0a8e 0xc0c188830b061e 0x20cc1948323154e 0x1d1e22480f30556)))) (q (q (q (w 0xc4456a84c90fad 0x2b0c3ab4a4f8606 0x147c50447578246 0x13c1f6837b067a) (w 0x834109877b104e 0x9fc11881fd04ce 0xc7c15082a50bde 0x1d3438786d9149e)) (q (w 0x20e422488330bee 0x193c41a85470c8e 0x8c607982ab0e8e 0xa92224c5030a3d) (w 0x47c06a8757149e 0x151c118882908c6 0x191c3278839106a 0x3cc15588250e8e))) (q (q (w 0x1b66109862a8463 0x18c03883fb1301 0x133c0fe8393128e 0xc2c1878037099a) (w 0xa841518ae10622 0x47c0918ac3141e 0x8c4415874788ba 0x73415588251066)) (q (w 0x7dc180423181e6 0x8740fe498183e2 0x283e19385d30616 0x228a527c5030a59) (w 0xc4458844498892 0x3dc14082a10606 0x22dc4d482cf0846 0x47c45681d31282))))) (q (q (q (q (w 0xf4c5074a9f9586 0x146a507c3f309f6 0x10c41fc83570a9a 0x216c507896f09fa) (w 0x167c29a496f915a 0x2a961f68a7f141f 0x25bc459854904a6 0x7f42648215043a)) (q (w 0xc2c18b85ef0fda 0xe43c6886f0622 0x22e415282a312e6 0x21fc06a8757001e) (w 0x47c0918ac3153e 0x74c4a088b710b6 0x22e611880f3115a 0x22e4231873f10fd))) (q (q (w 0x25043e788b70c0a 0x20dc0e988ad1352 0x240a45cc23101e6 0x240314903881a) (w 0x124c24d896f81ee 0x99c10981cd0c62 0x74c191830b03fa 0x2b0c45c8329115a)) (q (w 0x8c40798123023e 0x16fc19e89b4953f 0x2aec2a485ef0852 0x10ec0e6840d10de) (w 0x7f4109826711d2 0x2bc19481d30616 0x1d8c3b286e9023e 0x22b455388b30c72)))) (q (q (q (w 0x132454f88b70c0a 0xc8c18183110fda 0x8c407988371172 0x17bc2a48aa48b7f) (w 0x3c151803910de 0x16fc43f80d50eae 0x48c5618a9f116e 0x22cc122885b023e)) (q (w 0xc443f684c9154e 0xc2c0fe82670f1a 0xca445681d30646 0x11222dfc2311172) (w 0x11261bd833d068a 0x239c37587590da6 0x18c424d87cf0196 0x1d9436884488dd7))) (q (q (w 0x22dc30286390ec6 0x152402783ed0dd6 0x16fc23188fd10fe 0x132413382130f1a) (w 0x23a445987ed03fa 0x2a9c18183110616 0x137c45c83290646 0x3cc41b81d3115a)) (q (w 0xa043ab44498462 0x17022dfc2a1054a 0x17bc12983ed141e 0x14c2a482a30f1a) (w 0x263c43780370072 0x48c08f8ab10f9e 0x18e43b187650e5e 0x16fc18186050992))))))))) (q (q (q (q (q (q (q (q (w 0x16fc18887ed10b6 0xc6437845bf90b6 0x72c4c746eb915a 0x26340fe821102ba) (w 0xa84152831f04fe 0x18a108c85b115a 0x4740ae801900da 0x46c0ac46f1931e)) (q (w 0xf5c1c58041028a 0xa8c2f785350b5e 0xd6c37880090396 0x1da43a486f9087e) (w 0xc2c187863903fa 0x132437582110606 0x216c45681cd02be 0x191c45b86050c9e))) (q (q (w 0x118c43f840d09e6 0x26a437881fc8423 0xa9411c81370076 0x1fb4188817702e6) (w 0x21fc39f87cf0422 0x16fc23184f309de 0x193c45b88b30c0a 0x22b40e684490c8e)) (q (w 0x8c4079883710b6 0x112600f84348423 0xc4415245bf824a 0x1bc6302873e8dd7) (w 0x216c10887471119 0x84611881cd115a 0x2302118c6cb0d11 0x2afc10846899316)))) (q (q (q (w 0x1e6415788368423 0xaac15487ae8df3 0xc9a37cc6f90e5f 0x193408b82450886) (w 0x3cc10886f90f32 0x3cc10886f91506 0x250455887b0822f 0xc4418787910f26)) (q (w 0xc9c19487330606 0x19341ba82450f56 0x84415480f30df2 0x29c43d14375822e) (w 0x45c154864d06ea 0x3ce07982110df2 0x45e2a5854710d9 0x8465858b03154d))) (q (q (w 0x18aa1bac5e70a3d 0xa5c4d885eb0ad6 0x2292221c2f10646 0x23023a3c871068a) (w 0x85c0d847498992 0x9403a47578046 0x1d8e01d894680eb 0x185232cc03b0cb1)) (q (w 0xcdc1b446158ae2 0x108619c842086d3 0xd5a1aac33506a9 0xcd41ac4357866a) (w 0x16be2b685ae86b3 0x16622cbc56b0b2d 0x15ac2cd45998ad6 0x216e19a8a168b37))))) (q (q (q (q (w 0x2a4a45cc45915f1 0x37c46848fd8ada 0x16262b1858891a3 0x16122c3c5630b0d) (w 0x6340dc45858ac6 0x6e60c78276831b 0x169a13bc32f06c1 0x159c28043618aca)) (q (w 0x6660c581988a03 0x26b22d3c2fb14e9 0xe3c47149478ad6 0xf0626383c091c7) (w 0x232ec65d0001 0x1a5c0f740018cae 0x1a5e34c81ee8caf 0x8ba0f7c69d03dd))) (q (q (w 0x1a9c0dc422f8d46 0xaf635d82bc8373 0xdfa34cc6db06fd 0x1b841bf469d8dba) (w 0xdfe371837e8d47 0x11ca1e1c6e50785 0x1c0423946a78dfe 0x1aee38a850088e7)) (q (w 0x1792280c7130a01 0x1d9411745e58e7a 0xaf63b282bc845f 0x1a9a1e1c7650785) (w 0x1d642f246a78eca 0x11ce38784728bcb 0x19ca343c6cb0d0d 0x1d4432b46738d96)))) (q (q (q (w 0x1a663a886988caf 0x1a5a000c7530001 0x1d4c34e46978ea6 0x19de3a086768d3b) (w 0x1b3235ac7410d69 0x1ca40f746cb8e82 0x19c6381867083df 0x1a8a32ec7030cb9)) (q (w 0x1b2434146a38e06 0x19e636486788d07 0x1ae2360c6c90d81 0x1b240dc46b98d92) (w 0x1b26429800e8373 0x3a1c4c389001d 0xcd400743398672 0x1b363fa800e866b))) (q (q (w 0x3a36dc851001d 0xcdc007432b8656 0xcee19d800e866f 0x3a1c1c383001d) (w 0x2034007438f871e 0x1b86426800e8dbb 0x3a371c83d001d 0x217c00746e59082)) (q (w 0x1c0642b800e8dff 0x3a381c845001d 0x2124007470f8f3a 0x1c56412800e8e27) (w 0x3a394c77d001d 0x341c9400f8f7a 0x1e0038392801b 0x1aea005c00b0725)))))) (q (q (q (q (q (w 0x64428043938322 0x1aee1c288e28a03 0x145238ec2d90e39 0x1504433473d832a) (w 0x740d847418a96 0x255a3a8c299147e 0x22b4003800b001a 0x1d660e185308ea7)) (q (w 0x1d962cc821d0c59 0x1df60d1827d0531 0x1e7606a80e50db9 0x111420a835f0cb5) (w 0x68414c44158882 0x20d429c882e8f7b 0x1f9429f87dc8feb 0x14e42a28866901b))) (q (q (w 0x1d963b28628904b 0x20f6413853f105d 0x2106452853f10e1 0xfb42fb86930b85) (w 0x70c29746938a8a 0x21265608510908b 0xc8c12d826715a1 0xc3c193484d8652)) (q (w 0x21344a0825b10a3 0x215e58e82a290a7 0xb0413d80270529 0x169c11981fd0583) (w 0x217e22183290646 0x238e14d875702b9 0x233446b8aa30a21 0x104420789ae9317)))) (q (q (q (w 0x26b605f842c931f 0x259a4d7c3e906f5 0x28a41bd49b1817e 0x2bc2ef8a38936b) (w 0x166250bc42d084a 0x233450b4a298432 0x12bc2294a179232 0x18b410989509473)) (q (w 0x115c2fe49518c62 0x217e178885e94e3 0xa5c01382190361 0x18c431685eb052a) (w 0x9ec160829694eb 0x99c12d81fc8583 0x2a4e181831e9507 0xdfa54fc4b312e1))) (q (q (w 0x1a9a1f0c3e107ce 0x10742414aa38c16 0x2b2241c60f09aa 0x1e32552c27d083e) (w 0x1622558c8ad1506 0x13b22c4c6a30e4a 0x242c2734abb87c2 0x2b862598a9f15a3)) (q (w 0x1fb2575c3110541 0x2bc2144af9946a 0x14f44514b039232 0x12cc2734b118a8e) (w 0x2c7e46584269637 0x1c1c382891911d6 0x141c39d4b2189ce 0x2aee58d8aba9647))))) (q (q (q (q (w 0x2c9626b84d50ea5 0x18e2593c06d0129 0x14443ff4b29860a 0x2862595c18b0322) (w 0x8c40b34b2d8326 0x15d4287476f8ede 0xcb4199884b10ba 0x15a430d88ae965f)) (q (w 0x18145594b318ac6 0x2cd644088771667 0xf8235ec6bd05b9 0x15d44c54b378d42) (w 0xea401283569673 0xb54304861c9677 0x2cfe2ba89d4967b 0x88e11182250c6d))) (q (q (w 0x2d06198832d0849 0x161e34c87210b0d 0x161a5a1c6a30e49 0x159c28845878ac6) (w 0x2d1e560874a968b 0x109c216834b131d 0xbbc3e8498f9682 0xbc44a94b4985e2)) (q (w 0x2d361788a189697 0x2d3e2b485650c69 0x2d125a8c417086d 0x28c430d4b458ac6) (w 0x2d4e01583349463 0x1b825aac4bf09cd 0x2d5e003800d0016 0x1bfa5acc4bf15a9)))) (q (q (q (w 0x27bc3a64b5b81de 0x2d7e181863896bb 0x2d861cb83991329 0x2d8e2b185670a1d) (w 0x2d9621a83a50955 0xf625b3c2c103f9 0x21c1fb85a906c6 0x1c942c243d989ae)) (q (w 0x1cb41b047258d46 0x16ac0e4852e96d3 0x1c005870296d7 0xdea5b6c889001a) (w 0x2dbe27589a39346 0x10924d2c9a509d9 0x26cc5b34b71881e 0x2dce475863a96cf))) (q (q (w 0x2dd617780ed12a5 0xb0254cca990a1d 0xe941ab42c38586 0x36c5bbc433086a) (w 0x18443154b79800a 0x2b4656888c096f7 0x6c25bec4bf0fdd 0x18aa5bfca19153a)) (q (w 0x2e060fe89b30b22 0x12fc5c1c60513d5 0xd5a5c3c2cf170b 0x10cc21a83a5000e) (w 0x12ec25986a29713 0x12ec2598a3a9717 0x2e3e05f8b20971b 0x10ca5b9cb730e09))))))) (q (q (q (q (q (q (w 0x28ca5c8c41708ae 0x3bc4e04a338a92 0x2e561a28b6e9727 0xfc25cbc3c50801) (w 0x2b2c1218a6d047e 0x9a412e81fc8487 0x2e661b3844e94db 0x184a4d1c9a309c5)) (q (w 0x26525cdca17059e 0x3bc0074b9d8aea 0x181c30c4b9f81da 0x2e8e09c81549743) (w 0x10b25cfc0db173d 0x246c2134ba59236 0x24842734ba789ce 0x2eae20f83389753))) (q (q (w 0x242e273890b0c69 0x97e12f80850131 0xb9e07682e7052d 0x143a5d6c3c90b5d) (w 0x20fa5d7c3410b02 0xe9c1ab4bb19682 0x16041a588c69767 0x13aa5dac8d71232)) (q (w 0x6ec14f44bd897a 0x1a3e2ed868e976f 0x2ee6384896b0bed 0xb1c30a4bbb89ce) (w 0x2efe22f85fc977b 0x12a625683850951 0x2582256c9210e99 0x61446e496181be)))) (q (q (q (w 0x26c00c80769783 0x8f404440778132 0x17f25e1c17302e2 0xdc36e4bc58c7e) (w 0x21342d38272978f 0xbc41088b0b03a6 0x2f12585c81b0c8e 0x162c3144bc988ce)) (q (w 0x47c4b781229797 0x84c139496f9586 0xc8c5538631061e 0x214c4bf82f70936) (w 0xc8a5e6c81b0c8e 0x2f3e18881d31282 0x1e724b7c42312dd 0x47c091844f0072))) (q (q (w 0x1aec2024bd1882e 0xf1c5e884dd070a 0x204424984fd09ee 0x29b442844dd92de) (w 0x25be55382e51282 0x25bc40e85451511 0x117448388130196 0x2f343db8bcf09ba)) (q (w 0x2f2440f864710a6 0x137c40d8b0b1012 0x37c08f44dd901e 0x137c48381229617) (w 0xc443a487d4979b 0x204a5e9c2a50606 0x2bc091845d1512 0x2f3455f881f023a))))) (q (q (q (q (w 0x1514376881e979b 0x203c40e8bcd0a6e 0x1cfc39b87b6979b 0x206c39bc2111012) (w 0x137441086050c9e 0x204c327881b154e 0x206c39b8aa697ab 0x204c39bc64f0c0a)) (q (w 0x137c091845d120e 0x2f365e684dd1042 0x14945ebc3110645 0xd4049806297b3) (w 0x1452049c31b02ee 0x6a440b8575068a 0x64c049831f061a 0x203c40d85290536))) (q (q (w 0x6401a86dc8127 0x5740ac813502ee 0x202439f87b70622 0x13cc27785250126) (w 0x1d1440e88cd17b2 0x46c40f85f70e6e 0x20843028bcd08ce 0x2bc544409389ba)) (q (w 0x1cde049811f09e7 0x24c39b8abd103d 0x1a6c52e86dc8127 0x1b5c15081ff0502) (w 0xc1c18282a5006e 0x2b5408381050606 0x202c3f8881b15e6 0x207a39bc4c91032)))) (q (q (q (w 0x24c3ea8737157e 0x24e26e8821179a 0x204a39bc34506ed 0x2f1a52ec093152a) (w 0x2b0c15082a50502 0x117456a830315e7 0xc0c22e8af2978f 0x1a625edcbcd17b3)) (q (w 0x16143ea8721098a 0x82c19f83451556 0x1b5430c837b059e 0x207432784fb07b6) (w 0x181440c880b1036 0x1d344f7874511ae 0x1142555c4af0bee 0x2f34021837906b6))) (q (q (w 0x18625eec80f08ba 0xefc5558bdd0b6a 0x2f1c2578bdb0c6e 0x1d3446b88eb13de) (w 0x207c2fb87450e86 0x24c409845d14ba 0x18145e68043101e 0x18a049c4dd1042)) (q (w 0x140c29680391586 0x1d9c16789b6877f 0x167c2e486370652 0x2f641ff83bf0c0a) (w 0xefe22e864f09f6 0xfe4005800700c5 0xdc4aa44fb87fe 0x1c2c685208b93)))))) (q (q (q (q (q (w 0x175a4aac01d003e 0x1b74138800d0b1a 0x13ec2e4895500c6 0x117455783bf099a) (w 0x2f54281864f1036 0x151429f881d102e 0x24c29b86ed103e 0x13744108bcd101e)) (q (w 0x1e7401b8bd28127 0x17dc3a188eb023e 0x17243ce811e877f 0x14dc29f88170a06) (w 0x20844078813077e 0x241c4088bcd09ba 0x2f4440f84df0126 0x137c04989071022))) (q (q (w 0x24e0498811150e 0x18ea1dfcb070f39 0x13ac38288eb141e 0xc0c0c383eb096e) (w 0xe440782a50ef2 0x48c2f7803700a6 0x20545e883bf1026 0x3843db879d0126)) (q (w 0x205c28185c8877f 0xefc08f44dd8a7e 0x13ee25f87d4877f 0x11023cec5db0881) (w 0xa92483c4e71212 0x255618189098396 0x2084507c6410bf9 0x17dc25684ea94bb)))) (q (q (q (w 0x2aae2f882a0950f 0x2c1e40b85391039 0x1b9e25f86050dcd 0x1d9a5e3c545101d) (w 0xb644608605136e 0x2f362f58b08936f 0x1b5a579caf30245 0x20725e8c81b05ea)) (q (w 0x15142fb4bc7978e 0x2f56322896e97a7 0xfa45434bd9903a 0x1640924a878a8a) (w 0x27ac1468b2097b7 0x34436e4bdd8c0a 0x2b0c5efc77900a6 0x1edc0c18123023e))) (q (q (w 0xefc40886e717ba 0xc443ea84bf0606 0x20545078821077f 0x20525eecaf30126) (w 0xefe5798093077e 0x5f40c18bdf0f6d 0x203c5438bd897bf 0x48c08f8ac317be)) (q (w 0xefc41084bf1036 0xc443ea8bdd103e 0xefe049881515e6 0x113a579c5530bfd) (w 0x2c2c4044bd992e6 0x14c0914b0b877e 0x2f7e1a2880e97bb 0x47c07180d30db9))))) (q (q (q (q (w 0x259a5f1cbdd17c3 0x2f8c3bc4967868a 0x34c08f4be3830e 0x17dc29b84dc97cb) (w 0xfac276870912d6 0x4840298779101e 0x2bc52b8b2089bb 0x13765f18be109ba)) (q (w 0x11445f3c0390245 0x2f8426e84af14b6 0x202458587b71022 0x13760498815077e) (w 0x1a6c5c585a31215 0x187430c82db0af6 0x2aec38388d7167a 0x202c3f88abb8c0a))) (q (q (w 0x2bcc40e4be19032 0x1ad452e8be317c2 0x207c15a86b70d72 0x42c58587b709ba) (w 0xefc4048093102a 0x13760738952856b 0x29764f585db120d 0x202415a80e7023d)) (q (w 0x277c31042b5877e 0xa6451f81b0877f 0x2c2e036809c93bf 0xa825f0c5930c5d) (w 0x206c5418be384fe 0x18ba5f5c31f17d3 0x17ac1398bed8426 0x168c306893884e7)))) (q (q (q (w 0x10fc31d86390776 0x1d325f7c8d311d6 0x2fce2fb8bf1939a 0x12fc5fac3e90a8a) (w 0x1cca5fbc3110faa 0x2fdc40f864112a2 0x2fde17b881b061e 0xc7c5f582730541)) (q (w 0x2634152427385ee 0x20545fb82f704e6 0x5da139c5b1101e 0x1f541b383630112) (w 0x138c25784bf08a6 0x17c413f89211506 0xa94150874d131a 0x207c23485450bee))) (q (q (w 0x206c191831f0c82 0xbdc40a880f07d2 0x18e2139c2730942 0xacc35986970c1a) (w 0x23ac31d85a317ea 0x12fc0ff84e30e0a 0xc3c18587d503fa 0x206c13983030622)) (q (w 0xad408588190fe2 0x24c40a880f07d2 0x20243208ae484e7 0x185c5fa89d9103e) (w 0x1c1c48c830f0616 0x13ac38288eb1196 0x1f5425f83e902fa 0x207a359c3030622)))))))) (q (q (q (q (q (q (q (w 0x1acc408846517a6 0x5f4275870912d6 0xfa418887d5097e 0x1de40c38a868d67) (w 0x296c5e8831f17d2 0x1acc2328459103e 0x224133831e95cb 0x8e41e8894103fa)) (q (w 0xfc25f87d502ee 0x2fcc40d84af08a6 0xa9415085f104fe 0xfa42fa854508d2) (w 0x20544078ae50d66 0x1c1c52d84e287a3 0x22f440489d91232 0x207c22f8813081a))) (q (q (w 0x1acc572881107a2 0xfa415a82730f6e 0x9ce0498815101e 0x1bc41e8c8bd1011) (w 0x1194408845f1026 0x1f540be8aba8d67 0x1ae435a86b30622 0x1fc42fa82b30d6e)) (q (w 0xad408588191016 0x24c40a82731042 0x5f425f8a868567 0x1ad618887d50d67) (w 0xe1410d80591491 0xa04479831f0dba 0x21c36b82a104ce 0x5dc0b982a50076)))) (q (q (q (w 0x61c0be87790faa 0x2ee427184ed095e 0xacc40f85450d6a 0xfa42d8881b028e) (w 0xace0498815101e 0x8e44d486510645 0x13ec152881b02ee 0x16c45f98815095e)) (q (w 0x1edc049881507d2 0x207c2a282730566 0x12e45f94239901e 0x1ad620a8a3a8567) (w 0xc0c1888b590fa9 0x205440f85450472 0x9cc410880f0126 0x14642b989d48473))) (q (q (w 0xd1440b854f0a06 0x246446b8425067a 0x1ae620684e30e0e 0x1194409881114b6) (w 0x9cc410823908be 0xad4049881507d2 0xc0c4db4239901e 0x1ccc19388090f6e)) (q (w 0xfac3bc82710422 0x192c40d86b904e7 0x1ae45ea88208d73 0x1194409881114b6) (w 0x2f5235cc81b08be 0x29643834a499036 0x206c55382cf09c6 0x20841398a491042))))) (q (q (q (q (w 0x8e440e881b1492 0x9ce0498815101e 0x24c6404893112a5 0x108c1818319136e) (w 0x167c10e85d094b3 0x14dc47586350dae 0xb3c30e86d50eaa 0x181440d8a59063e)) (q (w 0x9c41ed86451042 0x1b7252cc3eb0ef2 0xa9415081c70502 0x2aee40d831f1352) (w 0x205c5de850314bd 0xa04056853f0276 0xc0c36e8ad50836 0x47402c8abb00a6))) (q (q (w 0x9c452c87b701c2 0x1ae440f83eb0ef2 0x1db252cc6451042 0xc0c4608abb939a) (w 0xc7a572c6451042 0x2f461348bbd85e6 0x1b5a5f4c8e1053d 0x2b9440e8bd11036)) (q (w 0x24c2572c81d14b2 0x235c30e82cf05b2 0x2b943db84e30e0e 0x1914410860514b2) (w 0x1ae4234842304e6 0xad44078239103a 0x2d0a139c093102a 0xf741b7858516e2)))) (q (q (q (w 0x248430c84e30732 0x1db40ff891911ae 0x23040fe853f0ece 0xc0c187830b15aa) (w 0x6ac28d49318c0a 0x1b5c0e5858f0dba 0x206c29b853f102e 0xb3c18f4a59854a)) (q (w 0xa045368a590daa 0xa8452cc5ef04fe 0x206c52488211262 0x116440888191016) (w 0x9cc40e86b9103e 0x205415a880f0472 0x296441042738126 0x1f541888bd50542))) (q (q (w 0x1ae440f881b097e 0x205411c881d04e6 0x24e40782b50126 0x8e62c781a90a35) (w 0x9ce2c2837d06c1 0x28e215ac5530bf5 0x294297437d8816 0x18f415a46b98a5a)) (q (w 0x28e6281851a9263 0x472524c5590bf5 0x146252cc0dd00b2 0x2c5a572c54f0a06) (w 0x105c2274b17847e 0x3bc06d86dc9687 0x2fae0e58a8c97a3 0x26b25fbc3e9101d)))))) (q (q (q (q (q (w 0x14e45dc4bf9868a 0xb8c54189f097f7 0x1e5c15683d085c7 0xbfc27343d18126) (w 0x18ac5fec60305ff 0x1f540fe81810432 0xc0c188830f0616 0x20245a683d11036)) (q (w 0xf460498797055a 0x13ac2d1860d166d 0x248431d8a9f0c72 0x17dc3a1874d11d6) (w 0x7fc0d488170a72 0xc2c3ea81fd0302 0x22f41818311061e 0x2d341e88645103a))) (q (q (w 0x206440587f11036 0x24c3cb82ad1012 0x1db40c08ba887a3 0xc0c18888c10faa) (w 0x1de4138881c966f 0x138c0c485b9063e 0x248430c85f709ce 0x1da43b688d712d6)) (q (w 0x208459b86050ece 0x16e6049879707a2 0xc7c3bc82710ca1 0x2cdc26f81890646) (w 0x1e5c40f83d11042 0x14fc1394ba98126 0x1c842fb85b3101e 0x1a5c32b896b0e4e)))) (q (q (q (w 0x139c10582b70e12 0x8ac5d488dd13d6 0x18142dc88c10c6a 0x20643f883d11042) (w 0x6144f54273903e 0xbbc41087b70c0a 0x202413982cf05e2 0x24c3cb881f055a)) (q (w 0x153c28186b884e7 0x14142cf881707a3 0x23741678323142a 0x24c3cb890b166e) (w 0x16ce139860513d6 0x17ea2dcc59f07a1 0x2ea63208b378a9e 0xd1421681151345))) (q (q (w 0xd7420986b497ff 0x269448383490682 0x234c08a810f06f6 0x139c38489a10e0a) (w 0x8ac15d83088d6b 0x182c54f86a71216 0x10f432d86c51476 0x40407e810306ba)) (q (w 0x1c443408119134a 0x10f6273870511d6 0x10f4088836b0889 0x1c1446983490682) (w 0x28ea21ec6b509ce 0x177c209850f0aee 0x11c1ae8907082a 0x10f44d183710222))))) (q (q (q (q (w 0x2ffc4088a711026 0x154c407881d07d2 0x2ea440b85fb0a6e 0x26842d988210c82) (w 0x1c2448c88cd11a6 0x1fc427387070e0a 0x24c3cb88191016 0x1904538411184e6)) (q (w 0x16ce2d08634887b 0x105407e81030cbd 0xf0a35aca3b06fe 0x234c2d0835d0782) (w 0x16e431a43c191d6 0x269638288eb0787 0x236a5ffca830651 0x207450a880f07d2))) (q (q (w 0x190441086050c96 0x2aec31a4a1584e6 0x16e432088210c0a 0x20745fb8273142a) (w 0x2b2a139c2730c96 0x1edc13982e385c6 0x1f540c48779030a 0x24c3cb81110302)) (q (w 0x2a0c18f41119036 0x12fc51a87d484e7 0x13ee18884fa8f6f 0xa942f880a508a5) (w 0x13ec52d8a158542 0x202227dc111095e 0x13ec40f82ad0f6e 0x44604987970222)))) (q (q (q (w 0x2bd227dc81b11fd 0xd1454847b7809a 0xca247fc54f102e 0x296e45e830b11d2) (w 0x205440d864d1432 0x23a2548c4fb0222 0x206c52d4abb8616 0x145252dc4fb1432)) (q (w 0x17dc3a288cd17be 0x6a440b85390aea 0x64c40d830f03fa 0x2a4440f8a19117a) (w 0xc2c45e4a9189f6 0x193c410881d1522 0x44440a8a5b0c8e 0x2aec50c4a919022))) (q (q (w 0x2b2e36883789577 0x115420b89150895 0x205425784c91026 0xec0bb4bdf8222) (w 0x14e456a403b854a 0x7f45ef81a9102e 0xc3c188830b0faa 0x254c5e888bd0606)) (q (w 0x207c40e82791432 0x191c326864f1042 0x206c27d8a9114b6 0x10a227dc111102a) (w 0xa2c51847d592b6 0x25a4560875f0a2a 0x2af440a4a318dde 0x2024156881f0222))))))) (q (q (q (q (q (w 0x296e049879709f6 0x20241568553103d 0x17ec049879709f6 0x207c08888150c9a) (w 0x1e5c27d8809055a 0x28c42144a918126 0x203c06283450aea 0x204422d8813081a)) (q (w 0x296c548881d150a 0x205432685fb0a6e 0x2024156881f0222 0x28c6049879709f6) (w 0x17ec518854f102d 0x207c08888150c9a 0x1e5c27d8809055a 0xfb447f4a318126))) (q (q (w 0x10344298779009a 0x203c409881d0a6e 0x2f1422d8a910bf6 0x20440628a311042) (w 0xab440f864d150a 0x1e5c40d84fb1012 0x24e08888150126 0x10b2088c2cf1659)) (q (w 0x104c48344fb868a 0x2d1c2fb47798962 0x212c29c8b2f11ff 0x296e0c08b549463) (w 0x70c1514a918e0e 0xc8c16288e8965b 0x140c2f94bd18652 0x10c4014843297bf)))) (q (q (q (w 0x264e02e899297ef 0xa6c14b827d16a5 0x212a601c4371803 0x1db4508863b0b72) (w 0x9040bb4c05948a 0x30264e18742980f 0x1b524f9c18313e5 0x15145154c0b8a7e)) (q (w 0xa6a606c32d065e 0x2d741bb4c0f8346 0x34003832a96bb 0x304e302873a9823) (w 0x18c24e1c9c30da1 0xbdc3164c1585ee 0x2f465e8829a982f 0x272a60cc4a10c5d))) (q (q (w 0x109442186e911a6 0xcb4198832f08be 0x11341e6844e9837 0x307e22b844c983b) (w 0x472610c465141d 0xe9421a4c2380be 0x2d942194c258866 0x309e079880a96cb)) (q (w 0x30a6196832f1455 0x10a260fc417183d 0x30ae1968331018a 0x30b6198832f1335) (w 0x2ba2617c05703d5 0xc7a574cc0d0a8a 0x191c27b4c31861a 0x2a960698aa49867))))) (q (q (q (w 0xc9a608c00b1821 0x2dea61ac1e5046e 0x213c6084b7b8b16 0x30de281851c9823) (w 0xcb41978b5d0bed 0x10c42f4862896bb 0xcaa61cc39d0742 0x8345264c3b81aa)) (q (w 0x273c1f48c04987b 0x10fc41d883f0df6 0x12dc198832f08ca 0x2436486863a8df7) (w 0x272602c0e51875 0xcaa61dc3fd00de 0x109261fc05700ba 0x14fc2fb4c4192da))) (q (q (w 0x311620e844c9887 0x17dc3a289191681 0xa9413f88e8988f 0x70c0f481eb0546) (w 0x3126427854b1016 0x21744278bd510a9 0x10c2a28b5c9897 0x152c0cf880a989b)) (q (w 0x163c25f8ad50a42 0xc3c18587d903fa 0x313e42783030622 0xdc28e801d0655) (w 0xa8415285ef0502 0x313442a8c4b189e 0x1897 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14499438098204019703812),(3,1053962173398220933),(5,1053962173398220935),(6,1053962173398220947),(7,702641815212294172),(29,122058542669959),(37,79167588868105),(51,3166850110876437549465608523531967169692860433),(58,108313439240333),(59,62871669684270893469147278),(73,1376296),(75,7674534665130284777605),(82,136902553690209),(121,1843241),(132,14462382474972792766470),(136,12147204133),(139,131949516365865),(198,161631296610310),(204,10773348923201055662084),(220,1842004136921817106),(233,2097327),(236,855787294636171401),(247,14794766160564486242338),(264,140753663508661),(273,210014908588079),(279,124825649438156246720233486),(280,3547423),(284,8892375604550803300525),(289,1153050159615303825),(303,8892267488468435869836),(313,1053946779027325073),(315,1468216364308684806),(345,4464580493531111096351),(346,17181909233),(350,124826092160020613624643610),(352,1026924081684324520),(353,1130528863346401448),(356,124258908332187),(357,4612122915425703477301),(358,1126004373065261210),(369,1153050158138892433),(371,8634035592734449189021),(373,1139539361270186141),(380,9445818463005818880167),(383,549492487161888800),(390,128655679651999),(394,14899601567),(405,80273342496835),(410,108311694327940),(411,109411205955716),(412,116008275722372),(413,124804368744580),(426,116561924366468),(427,125358017388676),(428,125358554259588),(432,1648379043718479918),(436,117661570228358),(441,4612194980717128302672),(442,1130533264211607716),(446,118210788319315),(447,15053020595190753755202),(449,112709740839044),(452,113809252466820),(455,120406322233476),(457,224307083763778),(465,72543814246061062355009672),(479,4612172460518827065376),(480,124825760262757319745069129),(481,14094433994523582144606),(488,136905171443809),(492,1085485721589112977),(496,123314603042287727034376258),(504,128655545508014),(522,8052963392049551181626759792738308),(528,981902380739747986),(533,128150748948012475185659933),(542,139104932782293),(545,140754468380820),(547,136904768675993),(548,7969952822021810364549),(569,15827855906080488570906),(577,1139531116677685405),(588,881516070503235676836121051156),(596,1135030266232471708),(598,3088737),(606,12986944721041146249247),(622,117110606307481),(628,12986944728737794727953),(633,671102871911718997),(637,1531279404348022804),(640,222108060508226),(657,130857454837926),(658,103912238424168),(660,103366240837765),(702,14020088513050473570349),(706,13429734148748914294828),(707,307042983687519092713074475052),(708,2515288693821595319438654726225964),(715,1135039063399366860),(716,1080994217999302828),(717,1135039063399170220),(718,5192920853161189796119410466226348),(723,1153060604975915181),(727,131957436039342),(729,1720442135448895567),(732,136904566497377),(735,7969952822022145998981),(740,127558516547719),(741,118761685925983),(754,1878068121400131634),(777,1878069769795043388),(778,138555311210682),(804,136905372737752),(809,14351864145614343290884),(810,16712081640),(811,14352044302795457003554),(812,113260906021007),(813,14647012050793696116740),(814,14942159955973048942596),(815,15089733908562725355524),(816,945855437886095507),(817,229256563998828),(818,3481969),(819,3023201),(820,1391681010038964244),(821,3547445),(822,8117414156583860076691),(824,3318031),(825,3547409),(827,3252501),(828,3350805),(829,689132662241525788),(832,3547417),(833,3350811),(834,29319402748837683754336268),(835,3547421),(836,4612235516961863745596),(839,563016480854794300),(840,136904768757975),(841,4464621031974131597329),(842,3547433),(843,14499618255385133416482),(844,14352044320389790793794),(845,14610298719827390726178),(846,14499618272979467206722),(847,14905446625006743552034),(848,15089914065743839068194),(849,14942340130748496445506),(851,15237560095721782919194),(852,3416373),(853,72543961856062238917140564),(856,936841640957542536),(857,4464621025926817505309),(858,3813571724292565617873350145786860462323998724),(860,1121527164670066785),(861,77380587593326035388268757),(862,14314948152665208881180),(864,3350845),(868,129202415255684),(869,3252551),(870,80273342496803),(874,68727597760572),(875,15705030828),(876,9445872513896586551469),(877,80273342496875),(878,756685010740740136),(879,1927609368179515493),(880,1026900988382969956),(881,80273342496840),(882,954843394345042004),(883,563003283292282909),(885,1360031),(886,136904768757913),(888,562997787881807901),(890,93091900035063144297766932),(892,136351522684969),(893,616559729435046117177660301374),(894,972895731307806868),(895,1134987379439861884),(896,1080944183911415920),(897,963850593599782998),(902,187475122143292),(903,684627416702812184),(905,1008886589873487968),(906,810728206269186100),(908,9298239956233342033961),(909,9445786910318354735249),(910,309515538334606165947242061853),(913,1711436586065731685),(914,2271899778577775274351287710793772),(916,657604719426961424),(919,136349642825769),(920,1482927),(921,140753193271453),(922,7221171720671603667255883295662148),(923,99135754586077220420763656),(925,1860053722890649650),(926,107598382910851808959569961),(927,4612235505416387600413),(928,125352446599209),(931,1135032458745126981),(932,1720443782971244575),(936,8412530547011919970441),(937,1117012568181407864),(939,125355601207437),(940,127558517047465),(945,113260906135695),(946,77380587633869427754893516),(951,115758115495227372037423126),(956,436899197472735254),(958,1031423831812767891),(974,1540298698834763798),(987,99136086640974748669124625),(990,815249400431542405),(1002,267426484283635822124312592404),(1005,711649014467035166),(1018,8855464075059792781364),(1030,1026907584580100126),(1042,125352446664809),(1054,1026919679208005684),(1056,1135032458745421929),(1058,130857454813353),(1060,15680218908594258329636),(1062,140753193369745),(1064,17181311151),(1065,140754468814993),(1067,801737500427124871),(1069,125358554259621),(1071,9445872505103177916584),(1116,968391031027835033),(1117,99517413433477),(1118,1556661),(1119,7674638263315883761806),(1120,210015110283326),(1121,1540282755446382614),(1122,779213455781740692),(1123,14021056788619290386500),(1124,4612194980716322824228),(1125,210013029818430),(1126,3416421),(1127,12618009843414641926169),(1128,99517748977817),(1129,3383639),(1130,2810185),(1131,3416445),(1132,3121505),(1133,4612235516962065334352),(1134,4612235516962065334304),(1135,37783433323428041827393568),(1136,130857454428326),(1137,68916889132202542184505492),(1138,12654610563498200170504),(1139,186922815889428),(1140,1053947328648847525),(1141,3383679),(1142,3137917),(1143,562997786338361375),(1144,37783433377477285340905520),(1145,119858781192347),(1146,8744567407048492089396),(1147,141303955292256),(1148,1121515614495211592),(1149,977347095474798616),(1150,131957435981998),(1151,23958855784),(1152,3137913),(1153,423386199433068564),(1154,277332120402534598015944507438),(1155,3579091736498884837398),(1156,1556615),(1157,549499634189058080),(1158,4058720597062372016160),(1159,3468379745758919294996),(1160,3121461),(1161,977365238222078024),(1162,13356122247),(1163,13134550210373355077668),(1164,3416405),(1165,2892117),(1166,9335137996365948010692),(1167,3579091736498885148704),(1168,3514721),(1169,210015110414430),(1170,3449173),(1171,210014103650387),(1172,14094852763866106617926),(1173,29319661241973535297241117),(1174,1053944579265773737),(1175,140753663131817),(1176,16980582641),(1177,14130714927699528908848),(1178,9150274193224595308596),(1179,9445872508951536042172),(1180,2150158270771006118241827568320546),(1181,11946762375),(1182,139100368904339),(1183,117110606307475),(1184,139103925936302),(1185,1153054008510218409),(1186,1458239),(1187,76171182140357687318487176),(1188,990910679707459732),(1189,12752068743),(1190,11342700679),(1191,1556627),(1192,77380587561800835915980974),(1193,12617949332),(1194,1105983),(1195,1116972980930379896),(1196,977365239832690760),(1197,12581165904211053658180),(1198,257522057164249056065618214932),(1199,8855464059666629992472),(1200,139100368904345),(1201,12752117929),(1202,3121495),(1203,30528955996469640005156884),(1204,3514709),(1205,3449209),(1206,22885113960),(1207,140754468872426),(1208,210013029883966),(1209,1728678),(1210,210013029646387),(1211,1044931881915711623),(1212,1044934630963486856),(1213,140753663148201),(1214,14094852755069543628822),(1215,140754468339869),(1216,1135011022027219100),(1217,8855391997672062066729),(1218,136903694803111),(1219,25502392380),(1220,208915598770236),(1221,15385147566807795408932),(1222,12617900199),(1223,6896281739058409687821725311483908),(1224,1026918033095172228),(1225,972870438781919365),(1226,15385071003414905397316),(1227,1008928926440472731),(1228,122060287959253),(1229,1540284404713799750),(1230,623994323983129723818510745796),(1231,3137879),(1232,3449161),(1233,31435650401713008532815880),(1234,13024522838248428150878),(1235,257520848090832965900962103304),(1236,128655545450653),(1237,5608458756888971116553),(1238,1531270607113789465),(1239,99136086640987943144554504),(1240,29319587432472643843104793),(1241,1139539361270243502),(1242,31435650338658765123092488),(1243,563001634629001245),(1244,194072191909948),(1245,4612235510913610252320),(1246,5111761502069798697521240633606277),(1247,13134635782615975370788),(1248,12148048020),(1249,1481737609557983302),(1250,12581147876616525348872),(1251,436896998114246688),(1252,98967186997278),(1253,1540284404713824326),(1254,235851754487888),(1255,3514711),(1256,210023566794846),(1257,128654874362028),(1258,25502392428),(1259,137454121795765),(1260,1531270608053510173),(1261,140753663508637),(1262,12987016787982039982112),(1263,8412530547011919970436),(1264,29319919505397767626555414),(1265,1458351),(1266,17181409467),(1267,187473242865696),(1268,1585329197751541792),(1269,4612235510914549776416),(1270,188572754493472),(1271,3514697),(1272,1153050159279759517),(1273,12987016787982039638033),(1274,3579060210201176481821),(1275,1531279404348096585),(1276,810733700538114069),(1277,3121493),(1278,574473397570256365456716374036),(1279,436896998315573268),(1280,140750106255527),(1281,999903583431549085),(1282,1080989263283986504),(1283,117658348167263),(1284,1026919676791791668),(1285,9187523500379407564884),(1286,1711436586065436741),(1287,16980582616),(1288,99136086627470547662479430),(1289,125350030385157),(1290,1121518367435898977),(1291,126037453485805520191922244),(1292,12617949348),(1293,3449189),(1294,15772049460),(1295,1053944578930188455),(1296,99136086609449551411879944),(1297,77682671415708311308050484),(1298,125906699329709),(1299,8449599696438547349637),(1300,1080994217999302821),(1301,99136086640987943144570948),(1302,4612235516961259929620),(1303,11207770152),(1304,1135032458544029763),(1305,1080989261941514281),(1306,1482911),(1307,99515734925349),(1308,129757943210148),(1309,14610298737421724516418),(1310,103366241173637),(1311,99517749108884),(1312,139104932995304),(1313,16980582632),(1314,3481929),(1315,79172421296209),(1316,140754200436965),(1317,136904768659609),(1318,9335097462319832473764),(1319,130857454837958),(1320,12617908383),(1321,1585320401456832537),(1322,1589824000614875206),(1323,1482815),(1324,86321931624581),(1325,193520556302361),(1326,37782510954693659118010390),(1327,137454121820307),(1328,117108659953811),(1329,8560320698775009263749),(1330,136904768676053),(1331,855771350912098446),(1332,14496768021),(1333,37782068079694810389446676),(1334,132506856145073),(1335,1531271707766267929),(1336,140754200223957),(1337,1585320401457225801),(1338,77380587534779238151790760),(1339,99136086640974748803276808),(1340,4612235504316674703380),(1341,562996688168910868),(1342,17613853160286055090968586459025743899),(1343,37783101322570959992520752),(1344,1482918),(1345,128655344148625),(1346,140754200305877),(1347,4464621025928227135520),(1348,544992735355641876),(1349,127558718374054),(1350,136904567210150),(1351,8117414164280441471121),(1352,228704928391193),(1353,12617908287),(1354,16711950551),(1355,196268530483268),(1356,14056905430107817787460),(1357,8117414164280978415764),(1358,12617949317),(1359,210013231210558),(1360,118761685827731),(1361,1860038329258098714),(1362,968373436022988947),(1363,140753663508668),(1364,4612068869479717904409),(1365,1728702),(1366,103915996954748),(1367,9445818456959042117839),(1368,1116994974048518160),(1369,14020088513050473963580),(1370,130857051668551),(1371,309521886043808464727020372004),(1372,1049457474863251634),(1373,1053947328783098033),(1374,16711950552),(1375,16711950489),(1376,3481957),(1377,14496768133),(1378,16711983320),(1379,846776246755106969),(1380,4464580491881843695638),(1381,15200585535083281694728),(1382,25703686248),(1383,9445872513900143747260),(1384,563003286044000288),(1385,8634107655826246582437),(1386,563016480854884414),(1387,8855121781692070961176),(1388,139103321948336),(1389,12752167078),(1390,27918278760),(1391,123709958054101),(1392,53332421361696),(1393,9445858995404277252220),(1394,136905037226180),(1395,28723585128),(1396,544997683828957251),(1397,1458335),(1398,7969952822025031950489),(1399,8560320698771720708229),(1400,4612235516961259929668),(1401,16712081624),(1402,99136086640974748669059080),(1403,140753528930479),(1404,136351589531678),(1405,4612194984565888647216),(1406,8449626707038779580580),(1407,99135754491495030840434705),(1408,17181409343),(1409,1878082963934691396),(1410,1080989263015518249),(1411,8855464068462723014696),(1412,1458311),(1413,7674638263315883761800),(1414,1556655),(1415,7895855044022208176169),(1416,1117018059497611305),(1417,999903582626242705),(1418,1031423832416747653),(1419,16040476847),(1420,11946737727),(1421,193520556793888),(1422,792725353370058887),(1423,14094843747870154670100),(1424,3579091735398031032340),(1425,124826092371712337643085874),(1426,9150589481488032718968),(1427,6494033123002691993736),(1428,1720442134173540383),(1429,1603406818918072355),(1430,1458345),(1431,13135216812939207835715),(1432,208924121587772),(1433,1711436585461653564),(1434,114857251049340192068108348),(1435,17181909221),(1436,15385147569556574478372),(1437,15302434957),(1438,208915598368797),(1439,208915598811237),(1440,22817710147),(1441,118761685950662),(1442,1603340298196131876),(1443,3088741),(1444,103915996545052),(1445,16980025492),(1446,16980025508),(1447,25636462686),(1448,990910129817288852),(1449,108312969494662),(1450,193520556310559),(1451,8634103167071704154212),(1452,4612231011163414446111),(1453,76170185763930494244798588),(1454,544992734415970312),(1455,210019539697758),(1456,15385052987366054699085),(1457,1603340298196131908),(1458,623989487689483388551901184148),(1459,76473192193772023891460264),(1460,1837530228068040750),(1461,132506722255023),(1462,981902380337037398),(1463,257520848090832965900827885576),(1464,186923084324932),(1465,194071185047614),(1466,14295670941),(1467,8412688192243149996164),(1468,8412688192243150266515),(1469,9445872508951535780027),(1470,1134993975838253151),(1471,1026924081281597608),(1472,633901773896662859063968047278),(1473,563003286043983904),(1474,563003283762053151),(1475,851249055559581727),(1476,579424855201029313284707827860),(1477,14942340134597927993410),(1478,14610298741271156064322),(1479,29319919496380670217003033),(1480,1121517267924459668),(1481,117110136406149),(1482,2109620691987628867296612329979912),(1483,1080987069898653895),(1484,118761685926023),(1485,126037194979186909125451844),(1486,126035128889807458127224900),(1487,959366236432547868),(1488,208915598770267),(1489,8080520668436440973452),(1490,194069507112980),(1491,3579091735399373209620),(1492,16980582629),(1493,118211661054084),(1494,131957436063918),(1495,107599010100150317097787465),(1496,22818750531),(1497,130307430326404),(1498,1878069770868924493),(1499,104465551450281),(1500,23690420328),(1501,544992736026804256),(1502,104465417216157),(1503,140754200223897),(1504,37783433354953239218593817),(1505,8191282197671789592710),(1506,139104932864216),(1507,1080956277666684968),(1508,139104932864153),(1509,9445872513900143747292),(1510,2056327),(1511,140754468815007),(1512,9445786911418336108692),(1513,206716307120201),(1514,16980517098),(1515,17181409439),(1516,118761685827750),(1517,972861642084851845),(1518,118757524643975),(1519,137454323122354),(1520,9335178527112722612397),(1521,1556667),(1522,118759403757715),(1523,118760611717255),(1524,130857454518438),(1525,136904567210119),(1526,9335178522162772713645),(1527,4605257708740599656420994075173146015035654178),(1528,207264452165712),(1529,544992736026804304),(1530,544997683829129289),(1531,990910679573217413),(1532,12544240880419002884121),(1533,194071923400805),(1534,1130456839092682784),(1535,1153050160085287057),(1536,887312492832915590),(1537,66498779337639292866560134),(1538,959350843269759043),(1539,1076482369484349599),(1540,1697910391671767110),(1541,563016480653385788),(1542,12101609110037294817347),(1543,1031427680908943508),(1544,119860593524803),(1545,1860055372158091314),(1546,1153060608667254941),(1547,1153060609606779037),(1548,9335178530960543547549),(1549,9187455913945645883459),(1550,118761685926095),(1551,136904097587413),(1552,139104932765849),(1553,92919001415825),(1554,972894631594926228),(1555,15100870723),(1556,12101573076292473528387),(1557,1531270607046877209),(1558,188022998622275),(1559,8560081976655523029127),(1560,1053945678710276255),(1561,1139534415682830552),(1562,9445777897621609062564),(1563,127558718357668),(1564,77380587498748243787522253),(1565,8892253978219175354504),(1566,9335097462319832506541),(1567,761192459464155203),(1568,544992735221399620),(1569,206716307021897),(1570,122060489294039),(1571,66527433498691),(1572,8559901806278054846531),(1573,574473396463330121643503198275)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2668260,get4 s2668260 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2668260 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa8a626c0d30ef9 0x70c61f8c4f8502 0x314e2a5880b18a3 0x309a62ac2811659) (w 0x48c625884718a2 0x309e2ff88591076 0x48a628c1c303d1 0x48a61fc0d5187e)) (q (w 0x14dc62bcb5d0086 0x2b14613883b10b2 0x215418186fa984f 0x1ae410c85c50dae) (w 0x147442388430bf6 0x119c22f854f15ca 0x1bee2818c27109e 0x21540e185471015))) (q (q (w 0x167c2c5852f0bee 0x1db4460863b10ba 0x12dc46989cf0e86 0x140c198832f1336) (w 0x312c6248c4698b3 0x210c22c883f1076 0x1bec42c8c2718b2 0x312e057811c988f)) (q (w 0x1d1402189190852 0xcc462cc5f716ba 0x314c6244c5b865a 0x20fc41d8c591893) (w 0xc0c623884708c6 0xcb4198884f0dae 0x86437d8859184e 0x311e28185190a3a)))) (q (q (q (w 0x210c4cd88d51819 0xcbc2318459108e 0x316c41f48d58662 0x215441d88d5181b) (w 0x216462385370a9a 0x17da37dcc270df6 0x192c42a48d59812 0x14ec4e18c289813)) (q (w 0x20ec4258331065e 0x14fc41d49c38df6 0x234c3a185f7184f 0xcc419784b7087e) (w 0x314e23285fc988f 0x292c41f8c1b15e5 0x215462388590aa6 0x270e37d884b1386))) (q (q (w 0x270c42184590df9 0x316e23a84da9837 0x113c60d8be71809 0x270c4218459082e) (w 0x317648c8bb09837 0x20ec29f85f70e8a 0x317e37d884b1836 0x17c42ff8527089d)) (q (w 0x2942274c618542 0x30a462e86d298c7 0x14dc41d855310aa 0x317c42c845f0bfe) (w 0x270e60d89c31086 0x306e4e18abf108d 0x216437d8c271095 0x2d7441d4c299836))))) (q (q (q (q (w 0x30a45aec1230086 0x3162614cc1b10b2 0x118c41f883b0a7e 0x270c423832d0662) (w 0x1bec4258c1b10b2 0x124c21846fb9852 0x306e13c8b2c9387 0x30a600f80290241)) (q (w 0x316601b803917b1 0x216262ec38509b5 0x315c29b85451496 0x315e56288591076) (w 0x118c42c8ae9108d 0x2ba641d8c5708ca 0x315e2328a3110b1 0xcac602841b1849))) (q (q (w 0xcae37d81cb06ae 0xcac15182751825 0x292c29b8b2f0e2e 0x315c6148a3110b2) (w 0x185c37d83330662 0x157c525432b95d2 0x315e2f782a295d3 0x30fe2318c3f023d)) (q (w 0x1eec3ec817d1775 0x47c60280e1129a 0x105c2268c27095e 0x211c623884308b2) (w 0x21545748859187e 0x192c62947bb8656 0x21642a08b5c95d3 0x202c195885515d2)))) (q (q (q (w 0x311c42147bb8f76 0x1eec2318459108e 0xcac42a8ae910b2 0x309e2ac8a4a8f77) (w 0x210a61fc8d3087d 0x118c22c884711aa 0x309c42c8331065e 0xcac42a87bb1096)) (q (w 0x309c5ae885891ab 0xcac42a87bb1096 0x311e29b8c4896bb 0x216462388d516b9) (w 0x20ec1958855184e 0x2d2a195c7bb1096 0x122c60847bb81ce 0x113c2198c25079a))) (q (q (w 0x217422c8417089a 0x191c5e748d58656 0x266c26488470fb2 0xcc4427832f087e) (w 0x2d7662c81228fb3 0x210c22c88d5180a 0x17dc3a188d30fb2 0x21623ecc32b10ba)) (q (w 0xcac42e87d91842 0x2164623883a8657 0xcae19585371496 0xd623ecc5571495) (w 0x1bec42ecc29158a 0x25a45a048d58656 0x21525a0c32b107e 0x119c5628649165e)))))) (q (q (q (q (q (w 0x1c7c61688471792 0xcac5d846499682 0x192632486f71232 0x1924421845f10b9) (w 0x202a324c32b0df6 0x150c00f885d98a2 0x1bec425835910b6 0xcac324883b0a6e)) (q (w 0x21542a4885c86b3 0x7c015851b0b8a 0x7f22e2c5030a6e 0xa8c152827f047e) (w 0x213e42781c3033e 0x213c40585491811 0x17141aa83a70a36 0xd641e885030bf6))) (q (q (w 0x235423388471076 0xcac37d86490a6e 0x311c1958c0c86b3 0xcae1ac88591076) (w 0x1b921acc13b0159 0x21ec0058007001a 0x34c07186e48b8b 0x11341b38baa8c93)) (q (w 0x37437246fb88a2 0x8d42d7480b81a2 0x68c13d82949077 0x211e12b892c84f7) (w 0x6fe0df825903d5 0x213e4ec817d13cd 0x6ba42dc60511b9 0x140c3ac485d8056)))) (q (q (q (w 0x9e4076829891ab 0x2cbe302890a925b 0x2d0605c80cd0cbd 0x1c005800d0e1d) (w 0x36c3304bab8f56 0xafc0fe46618836 0x8c00c81e29763 0x9c00d81e28047)) (q (w 0x2f3e16c861c8037 0xb5c30e4c058c0a 0xfac0c184ea9813 0xd8c1ea8452981b) (w 0x11a408f4c118112 0x23562a888d4984f 0x311e2f382f70c55 0x1b32624c3b304ed))) (q (q (w 0x314608f8ac301a2 0xca258ac0e31629 0x70c5b3820d0c82 0x1cc44d982950546) (w 0xa5456982791002 0x9e440087311366 0x23243fb4ad3917a 0x15742af87ff1006)) (q (w 0x70c14f4b678316 0x2ede1878bb698bf 0x3196398880107e1 0x1862633c4bf0c71) (w 0x31a65958ac10eba 0x192c40185750a7a 0x181415181c30fe2 0xc2c0fe81a90ffe))))) (q (q (q (q (w 0xa544008731117a 0x2b4c403827918ca 0x6a43028c6898d7 0x1cc445e830b03fa) (w 0x9e463282951002 0x17ec29b8ad3100e 0x154c4014c6d98d6 0x6a43ff8c6d0aea)) (q (w 0xa54398830b03fa 0x17ec569880704f2 0x200463288bd18d6 0x31962328aec95a7) (w 0x31a63ff857518d1 0x144a3dec0ef0f79 0x6440c58c6b868a 0x1d1446687f718db))) (q (q (w 0x1ffa637c5370bee 0x31be3fc8c6f0aa2 0x31c606980e30d99 0x148a639c30f12c5) (w 0x72c63845238392 0x1e541f889530546 0x201413c8801055e 0x1cc460d87f115a6)) (q (w 0x31c60be8b2095a7 0x249c2204c75897e 0x125c2cc862a924f 0x2c00686cc98ef) (w 0x6a45264c79800e 0x31f60cd81e498f7 0xd5263fc0e30535 0x10342f24c81874e)))) (q (q (q (w 0x18d2641c191031e 0x1b32642c605096e 0x47a643c05d00ae 0x2e6c56e4c8988ba) (w 0x320a5cdc3450a7e 0x15d45954c838c0a 0xb8413d4c8b8ffe 0xa4416c87b484f7)) (q (w 0x62c0c780af01c2 0xda2646cad30fe6 0x30bc647c52f079e 0x23540e1850304da) (w 0x324629b85451006 0x1b32649c0570239 0x3256151805d0502 0x325e0e18c93023a))) (q (q (w 0x2b4c3f982ab0fe2 0x47a64cc6a9191a 0x32644028c9b88ca 0x1aa63fc86a9191a) (w 0x326663489a509c5 0x15d44014c9d896e 0x15742af87ff1656 0xfa464c4c9f8a6e)) (q (w 0x17240f54c99896e 0x23541e783691076 0x1ffc1e885030386 0x200c21d8c990a76) (w 0x1fc464f85fb0c96 0x233456987f30552 0x326423087fc9933 0xaa43f88c9f0bfe))))))) (q (q (q (q (q (q (w 0x1fdc4668ad30fe6 0x327e2cf8c849933 0x2012647cc8f0eb1 0x1fe464c8ca1855a) (w 0x1aa43ca8ad30fe6 0x1d243e946a98c0a 0x6d264cc3030622 0x7ac0f28c9100ba)) (q (w 0x26a417981bb0fee 0xaac3f885371002 0x2b4c3f982ad0f2a 0x32346118776836b) (w 0x1d844f5866b030e 0x12dc0da87b5180a 0xc7c32782cf0ffa 0x1e5421d8605064e))) (q (q (w 0xaac3f8826d055a 0x1fe464c8ad30fe6 0x2b720dac6a90ece 0x1fda0dac1b50d52) (w 0x6d42fb88030a8a 0x31a20dac6a90e8a 0x292c3bbc54f0c0a 0x2b763fc81b5100a)) (q (w 0x201456e8ae91005 0x195256ec7f9036a 0x6d44028ae98aa6 0xfa43028c9c9923) (w 0x1fdc2ff84610ffa 0x200c3fc81b5100a 0xaa43f84c9d9922 0x2b4c3f98ca38aae)))) (q (q (q (w 0x2b743ca8c9d194b 0x1fca56ec1b5100a 0xf4264ecad30552 0x200c29d87ff193e) (w 0x17fc23087fd1922 0x6d440286a90ece 0x1fdc56e85370ff2 0x138c2db8c68836b)) (q (w 0x181425b8c850786 0x1ff4230c7670e0e 0xa7a354cc830dda 0x70c1524add84fe) (w 0x17943b38c9918d3 0x10340c8818f0c0a 0x1fcc15587f1036a 0x32c5354c8395a6))) (q (q (w 0x1fcc0c5818f05b2 0x2bc64b4a6b95a6 0x320c32a88049923 0x325c3548802992f) (w 0x20140da8b670d53 0x1aa40da4b679906 0x1182354cc83100a 0x6440c786050bca)) (q (w 0x1aa42a98803081a 0x11860da8c83100a 0x1fc423080f30ff9 0x19342fd446196ce) (w 0x1ba421346a98aae 0x2b4c3f980c5081a 0x10340c8818f1826 0x6d60da84610f2a))))) (q (q (q (q (w 0x25fc230c9e5108d 0x118419449e59002 0x14fc47f8c6c96cf 0x1fc417b89e491ff) (w 0x279656987f30556 0xebe1d7821f0b31 0x1fc2609c8d50ffd 0x11a40914c838556)) (q (w 0x1e546488426992f 0x103415582ad0fe2 0x32464028ad30fe6 0xaac3f8880116cd) (w 0x304a5b3cad30fe6 0x200c4e5853906b6 0x304e32386450ffa 0x1ed416780cb0521))) (q (q (w 0x1fc460989e516ce 0x234c3a285f70556 0x1bcc37489190cd6 0x62c0c788051922) (w 0x2b4c3f981b5100e 0x2d9e652879493cb 0xa44357896913b1 0xb3c17b87b50196)) (q (w 0x1fcc206818b031e 0x2b045954c1395a6 0x109c3f886ef0aba 0x2b4c3f980c50552) (w 0x12dc2714c918a6e 0x1fdc64fc3e91933 0x32443ca8bc90ffa 0x200c206862b0ae6)))) (q (q (q (w 0x32462fd8c130aa6 0x153c3fb8c6d0ffd 0x63c301873b0e2e 0x2caa0c8c5370322) (w 0x324438388cd0a9e 0x304c0c8862b0ae6 0x279420685fb0a6e 0x17ea0c8c1b5100e)) (q (w 0x19040c84c138aae 0x6460da880713ca 0x27960da8a43100d 0x201c0c88c210ff1) (w 0x328c3ca4c6d836a 0x279456987f318da 0x31b61e384fc93cb 0x25bc61c83c70809))) (q (q (w 0x20044298c3309fa 0x2caa429c49308c6 0x211a4b7c7ff0a72 0xda448a8c2f04fe) (w 0x70c2a8852f079e 0x10ec40088d50a06 0xab43ca82ab0fe2 0x2b4c3f989e5100a)) (q (w 0x214e32388529657 0xc0c31d85b509c5 0x25bc0e184b7054a 0x1d3446688eb1242) (w 0x14e42fb87450e86 0xaac3f88b2b0ffe 0xab43ca88530ffa 0x6443fc8ad30fe6)))))) (q (q (q (q (q (w 0x279440281b5100e 0x7ac6178c948323 0x200c13685550386 0xab43f887950322) (w 0x1fcc4f288050556 0x111c3ca419195a6 0x192c2af85fa836b 0x117c154879490a7)) (q (w 0x192c0c887fb0c02 0x2b4c3f988530fe2 0x29943fd46018aa6 0x32743f885570322) (w 0x64421e87fa92df 0x2b042a78c8a93cb 0x14dc30088030d5a 0x1ab4646811e8d5b))) (q (q (w 0x1fec22b89e5100e 0x292c4b787950322 0x201a356c96f0f2a 0x180440186410eee) (w 0x2efc3fd47778a6e 0x1dde5b387770322 0x23f44b7c30f0549 0x140c0e187590d72)) (q (w 0x1fdc40388c90ffe 0x17ec22d86410ffa 0x6443fd818b0bfe 0x1fc43bb86011006) (w 0x6d435687f9193a 0x6d63bb81910ff6 0x31e2300c05d0249 0xc3c2d746ad9002)))) (q (q (q (w 0xa941b188e10eef 0x27960e18bd90546 0x3282595c02b06a9 0x2d9e56987f3036a) (w 0x78a619c2ad0f29 0x211c3158219190e 0x17ac140894103fa 0xa94151830f0616)) (q (w 0x1e5415587f10386 0x2b4c3f9880116ce 0x30e640381b5100a 0xc0410a81c303c9) (w 0x2a9c3998327057e 0xaac29b87f104da 0x2b4c3f988010bee 0x6d44028c390c2e))) (q (q (w 0x1ccc60287b498f3 0x200415587f104da 0x201461c8ad30fe6 0x31e43a288d7036a) (w 0x32344e686ae98f3 0x1fdc1f4811f1872 0x105c22c844d095e 0xab43ca8c791006)) (q (w 0x2b4c3f981b5100a 0x1182357c1910ff6 0x11860e987331352 0x1abc3fc8a6b0f6a) (w 0x1fcc40082ab0fe2 0x6d44028c3915a6 0x118640084608d5f 0x47c3da80af0de9))))) (q (q (q (q (w 0x19ac15587f108c2 0x62c0c785f70e9e 0x151461c8ad30fe6 0x200c0da88050fee) (w 0x2b4c3f98c3318f2 0x30ca0c5c1b5100a 0x1abc3fe818b08ba 0x6d440281910ff6)) (q (w 0x1b320c5cad30fe6 0x7ac0f28281003a 0x23540e183670546 0x20ec0c7c1910ff6) (w 0x70c2a883630a5e 0x23fc3ff850311aa 0xaac3f8818b0c8a 0x1e543fb84590ff2))) (q (q (w 0x1fcc0da8805055a 0x11860c887fb15a6 0xc4446084bf0fa5 0x1d0c18f88eb0606) (w 0x19442fb82cf04da 0x1ff415587f10daa 0x62c230880708ba 0xab43ca81910ff6)) (q (w 0x2b4c3f981b5100a 0x14dc0c787fe8d5f 0x1944357826d11fe 0x11743fc87f708c2) (w 0xab43f8879508b2 0x1fec56987f30556 0x62c0da88050322 0x35453587f8831f)))) (q (q (q (w 0x316462886cd0f6a 0x63c08f8ac30246 0x2792230c1910ff6 0x1fec23088070c8a) (w 0x30cc0c7818b0322 0x2b4c3f981b5100a 0x122c60e86ac8317 0x105c0c78433184a)) (q (w 0x1b32356c1910ff6 0x39406a844f17ce 0x105c3568b670f2a 0x31bc0c887fb031e) (w 0x30ca0c7c1b5100a 0x201456987f308c2 0x62c0c78807036a 0x1fcc0da88051906))) (q (q (w 0xcac3cd418b95a6 0x6461998500831f 0x63a0dac3330725 0x39c324432b9856) (w 0xe4e156818e8667 0x1aea0dfc555037d 0x158c2c444618916 0x162612b8c348a03)) (q (w 0xf02324c1851361 0x6145c743c1898e 0x10241c084068d5b 0x3d400280f8880f) (w 0x3e620d8b7881eb 0x2d321e0c3df0781 0x26ac3cf44098336 0xebc0ae404b8096)))))))) (q (q (q (q (q (q (q (w 0x1abe4e28424875f 0x2bc235dc40d068a 0x14262ec85df0a12 0x18c2366c55f1481) (w 0xe9459546f5874e 0xfa42ba83be8f2b 0x1d4402b8338877f 0x2d5a3a8c5f1003a)) (q (w 0x1a8c0c8479b913e 0x7a23e9c3c10f6b 0x13b23f8c0570382 0x143a256c5f7095a) (w 0x1fce2ef83410aee 0x235c48c8a0d0849 0x194c33a80ce8fef 0x38c5ed46758316))) (q (q (w 0x1ef613c87bc8ff3 0x12b23fdc4630249 0x12ac21b47fd87d6 0xe0c1c783350fff) (w 0x200e1ab84369003 0x2094450853f10d9 0x201e6498800900b 0x31340d182990be2)) (q (w 0xbbc17887bd01ce 0x17c413e8806904b 0xbc43de80e70532 0x302c456480785de) (w 0x119444f886b1162 0x200a47fc2f1059e 0x19840a0838508f2 0x39c08e41418836)))) (q (q (q (w 0x39c3a888009007 0x1ffe1ab87fe8ea3 0x301a4d5c2f10ca1 0x26ac4d8c5d109b2) (w 0xe0419383ab073e 0xe744d886509357 0xe044d58437074e 0x4fc18683270ffe)) (q (w 0x1d4420d86610282 0x211c40181df00ae 0x209440388ff07e2 0xbb417882e105de) (w 0x119422c87bd01ce 0x78a09fc0e712a6 0x26fc5594141837a 0x7ac6178750837b))) (q (q (w 0x68c17782f10f7a 0x4960ee81248cc3 0x4940d180f90cc1 0x7f2092c0e7027e) (w 0xe4402b88470282 0x17c413e8b651002 0xbb417882e105de 0x1ef4073829b0532)) (q (w 0x75c0904141827e 0xb8609f80e70282 0x137409281df0241 0x39c09f814105c2) (w 0x1dd40c387b2824b 0x5f40c18772827f 0x2a0c3bf413f827e 0x5061f483ef10d6))))) (q (q (q (q (w 0x77e1f783eb10d9 0x2c003800d0e51 0x31b427b42e18f12 0x16ce2ed85b289bb) (w 0x16ec2e082030a01 0x8f410d8bb08407 0x5cc0b8815702b2 0x8f601c845082af)) (q (w 0x24e2280c9330c75 0x144c288839b0af2 0x130431a45138316 0x132449346618c16) (w 0x130c22047518202 0x1b3c13b44c38202 0x20060c58a7c8fff 0x194a033c18b00cd))) (q (q (w 0x62c00046538316 0x197e0c5865e8003 0x197232dc18b0cb5 0x62c34f465d8316) (w 0x1a860c586a08d3f 0x195a34dc18b0d35 0x62c34b46578316 0x7be0c581ee8d2f)) (q (w 0x263a20ac18b0829 0x62c49c48038316 0x20960c58bee900f 0x2d0235ac18b0d69) (w 0x1164446418b8316 0x11943d148ff8f5e 0x255a47fc8ff08ae 0x15c4bb493381a2)))) (q (q (q (w 0x263e0e180929273 0x26ae439845f0f41 0x18f6440863d10f9 0x26c63d6846510f9) (w 0x26fe02f81c303c5 0x271606880dd12ad 0x5a24f2c8e10545 0x1a7a017c167005e)) (q (w 0x155c2ff4a0d8cba 0x17d447f89aa9483 0x70c2a8852e9357 0xfac3c74a6b8a06) (w 0x287c1514a7d90e2 0x2f12569c5eb0c22 0xfa42804af188b6 0x2d061f485c09657))) (q (q (w 0x18ea258c4b1174d 0x15c0914b57896e 0x1c4a5b2c99312ae 0x225400680070016) (w 0x2de632f837e96cf 0x2e3e1ee835d06e1 0x1bd25d8c41f0899 0x183c25346f5874a)) (q (w 0x7925e2c62b0c62 0x24a5edc1eb003a 0x8740ae4be78df2 0x287c2994bef843e) (w 0x2ac23f8142980f 0x2a0c03580948157 0xed42dd414380b2 0x1d0c47585a10c6a)))))) (q (q (q (q (q (w 0x10fa1dac74b0cca 0x6d223fc4c706ba 0x422605c35f0316 0xd9c29840018002) (w 0x27c33a4109838a 0xa840dd89d29857 0xcfc5bc49d3854a 0x30d661483549867)) (q (w 0x2dfa61cc1951191 0x7d42fd8b370aae 0x1102628c3170636 0x1fa4636c4c90202) (w 0x31be37488d30622 0xcf41a28ae5113d 0x2eac0628c6f0852 0xe341c3846710d6))) (q (q (w 0x31be206856b0722 0x206c3158c391161 0x154c2ab88a910d6 0x15c41e886b90f36) (w 0xe441c683870ada 0x222263cc56f0ad6 0x31e444a845b18de 0x155c154881a98df)) (q (w 0x21ec62985fb1756 0xe441c6838718de 0x314441983170636 0x31be079889498a3) (w 0x314618d8c510bf9 0x206a63cc1c30a69 0x9b440d4c838556 0x321e2a585451152)))) (q (q (q (w 0x322e3c482711151 0x21aa646c03906d1 0x15b44224c87990e 0x15d434948458ade) (w 0x91442285510f36 0x9ac1708c51115a 0x21ac1c38391071a 0x15c4571826d1152)) (q (w 0xb8618d83170ad6 0x1a4e18887490fd1 0x314445682e11905 0x14bc01f852c85c3) (w 0x14d201fc56f0ada 0x15bc2b681cb122a 0x17cc05486c895c7 0x15bc2b88a3d052e))) (q (q (w 0x20cc18b8ae30153 0x1b2c13b431785c2 0xd9c22942779476 0x20cc13c83168d97) (w 0x15c431542e185c2 0xaac45643178ad6 0x3146157881a95c7 0xc5a648c2ab1065)) (q (w 0x2ab418b4c958c82 0x20ca64ec1f91162 0x3943fd4ca19906 0x329617b84a69947) (w 0x17f250eca1d053d 0xaa44198b7f063a 0x155c40d854f03ea 0x18142ba88f0863b))))) (q (q (q (q (w 0x2d9c4198141193a 0x7ec12280f30552 0x1e6c2a988a90a6e 0xe341c383910a9e) (w 0xc742fc85571036 0xda43488894863b 0xc74296803f0d72 0xfe2b7838d0ada)) (q (w 0x322a18ec65f0ffd 0x21ac0fd814107d6 0x70c1568a1c8283 0xd520fdc2af1036) (w 0x7ec456465f8052 0xe341c38bab007e 0x2d9a01fc2e10722 0x170a0fdc6ed0d72))) (q (q (w 0x22c45b385750282 0xe1c12286410c9a 0x18a2348c391071a 0x10923ffc56b0ae2) (w 0x21ec1a28a1d881a 0xfc435869118a6 0x321e64385f68d23 0xe1c1c883730f35)) (q (w 0x11946524c8b871a 0x283c3208c950ffe 0x50425b8c8b1162 0x22a440d80f316ce) (w 0x7ec2a9854f0aae 0xe1c2b68c87115a 0xfc2b78391071a 0x2d9c0a088f0992b)))) (q (q (q (w 0x22c407985750c0a 0x22a43cd881b141e 0x153c2ab845f0a6e 0x15b412281fb0aa6) (w 0xe445b6803f0ade 0x1b220a0c387071a 0x321c4564ca58502 0x1462643cc950282)) (q (w 0x320a64ac51b10ba 0x15b40fd88ad108a 0x15bc1c8838d070e 0x1a443cd403f807e) (w 0xe341c3854f0282 0x19943a289190722 0x50629b8c870e96 0x1b220fdc0dd0239))) (q (q (w 0x5044544691929e 0xfc40d8ae30aa6 0x5040ed82a48283 0x22f201fc2e1007e) (w 0xfe01f883305c2 0x47a0a0c0f30125 0x261c55641db81aa 0x129c31742e1859e)) (q (w 0x15c44588c9d0c8e 0x2b8e2b58391070e 0x1132641c0d50241 0x15b463c4c8792e6) (w 0x82c2884ca78ade 0x8ac4034205840a 0x32ae422881a9953 0x15b432686b91129))))))) (q (q (q (q (q (q (w 0x129a2b6c5fb0ade 0xe441c38c5308ce 0x12dc1f489cc870f 0x27dc284895a939b) (w 0x21ec20688c9068a 0x14dc5df8c531112 0x21ac2a988a90aea 0x12dc64545098ada)) (q (w 0x314e43583e90a0a 0x2f943fc8bdd0d91 0x1e241298afa8ff3 0xbbc3e547f98ff2) (w 0x21ac61c88a89917 0x15b42ab85531036 0x6146458328995b 0xaa43d54c8b807e))) (q (q (w 0xbdc5078833070e 0x22c464e83170c52 0x155c40d856b0ae2 0x142444f43178ada) (w 0xe1e18b856d0a9e 0x322c5bf82cf077d 0xe1c3d582a91066 0x227c40d81f5062e)) (q (w 0x154c454886b0a9e 0x15b42ab8141112a 0xc4405282a4862f 0x105c4cc84db089e) (w 0x1fe44198cad10f6 0xe441c68c531112 0x22541f4881b0a6e 0x17e443585570282)))) (q (q (q (w 0xc5c32088b10aea 0x154c454854f113e 0x6041df43878ada 0x28d45bf87e9059e) (w 0xe1c3d582a91066 0x225418b86411162 0x50444f886b1152 0x155c2a785531036)) (q (w 0x47a0fac56d03ea 0x15dc403431781c2 0x27ec4fb43878af2 0x2b0c37d43bf8c32) (w 0x15b625f87e88a13 0x1c822b8c34516e1 0x16cc21f47218cae 0x1441bd43b38766))) (q (q (w 0x22b462887aa8ff3 0x43454448a983ea 0xb4c30d410d9592 0xd6c6534c518c12) (w 0x211629b884498a7 0x22a23ffc4930ffd 0x168c34d4845908a 0x16ce2d988069917)) (q (w 0xb8264ec1811775 0x9e449d80a903f2 0x15d42dd40a99152 0x22a6188832685c3) (w 0x17dc3a288d70151 0x1eac42282ad1066 0x1fda054c1f5115a 0xc0c34947ab881a))))) (q (q (q (q (w 0x1fde00f84388d27 0x2116323849b1829 0x239a653cc1b0281 0x103421f86f71232) (w 0x1f2c3f480cb0992 0x15ac32388451152 0x2a4231887b007e 0x1a4c6344cad98a6)) (q (w 0x22c42fb874311d6 0x7d44568833195a 0x21ec0658a888d27 0x191c42287ff0f96) (w 0x7d445688330ad6 0xb6436a47ff994e 0x1b2406887cb195b 0x47c561812300ae))) (q (q (w 0x50434987ff1162 0x7d44568ca71066 0x329459646938152 0x1174561812318b2) (w 0x2a40a086931112 0x940ae4693912a 0x174e1ff85d28fff 0x1a4c29b8c6f1955)) (q (w 0x1eec4688ae28d27 0x9e4054861705e2 0x232c629899a912b 0x1a4c25b8c690606) (w 0x206c3a188eb11a6 0x7d445682ab0bee 0x2b5444a88b095c7 0x22560fa88ad14ae)))) (q (q (q (w 0x2b8c4198693096e 0x2b8e02e81fa9163 0x1f2e3f48a670f95 0x206c15588bd1065) (w 0x299e18181f5115a 0x1b240658c0d0f95 0x15c43d87890112 0x21ac22c805d00be)) (q (w 0xe340fc811f023a 0x22605786930152 0x31a20fccc230f11 0x3282364ca670606) (w 0x1f2e0fa88ad112a 0x7e63f48c0d03f1 0x2bc044831110d6 0x21aa044c0a90d26))) (q (q (w 0x147c43d889f09f6 0x704348802901ca 0x2a42b7856b054a 0x1e222b5c7451232) (w 0x1fa44358c0d137e 0x1a4c01f856b0622 0x15ae3a689210152 0x21ac634831103f1)) (q (w 0x22414881930ad6 0x1d3c33580a90d26 0x23ac4ba874d1242 0x1b2445888890e86) (w 0x7e63e588951066 0x15ae0fa85f71159 0x82c2e141f983f2 0xa9418884da8adf)))))) (q (q (q (q (q (w 0x137c1c8838d1332 0x2a605484590d26 0x2c7a1c6c3e909c5 0x2484044831f0606) (w 0x1d0c3a6891911d6 0x222401f856b0e8a 0x20cc0fc82cf1162 0x2a201fc7cb112a)) (q (w 0x222401f887b0386 0x245a01fc7cb1162 0xe42294089868a 0x1a4c51a856c8153) (w 0x7d44568c91007e 0xc4463441f99036 0xfc25f87e90723 0x266201fc1f90d26))) (q (q (w 0x33432d41f988b2 0x22b42a5886a8ad7 0x14dc655803f03ea 0x35c370403f807e) (w 0xcc61541f581d2 0xd2e1a584248adb 0x1cea348c3bb1245 0xabc04946938c16)) (q (w 0x1e265a588a48d93 0x7be16f81ef0d7d 0x2b5415b822b0611 0xdfa16fc6d51246) (w 0x130426386050f56 0x37c17788e28d7f 0xd1c1ae8b788f97 0x206e1788ad88fd3)))) (q (q (q (w 0xc8a419c1cb0a61 0xa82435c62d13a2 0x7f243dc60316be 0xfc150830b061e) (w 0x15a42b3873a9113 0x91e123869a912b 0x2d2c44d8a5715a9 0x227e54480af01e6)) (q (w 0xdfa456c60d1651 0x18e41dd88b18c16 0x302c34948e38c76 0x10341a2833f0fd2) (w 0x2f5445046938172 0xaac4164917807e 0x244fc89f01e6 0x63c27380c902fa))) (q (q (w 0x2d2c3cc40c9813e 0x183415b8638937f 0x19d400b842493a3 0xaac54480c9013e) (w 0x234c490843f0066 0x1d143a1874d1232 0x103444f85f71592 0x1cea33ac6c9031e)) (q (w 0x92434d41918322 0x934123489f849e 0x219424d87be848f 0x1fbc24d87b2849b) (w 0x10fc00b856c94cf 0x1d0c48c88d3084a 0x10342fb8ac90e8a 0xcc064456d831e))))) (q (q (q (q (w 0x1d344698921087e 0x10342fb8ac90e86 0xd7c3f440c98ada 0x12dc33a456d867e) (w 0x1f8c188803a8fd3 0x2d2c06987130992 0x1fa43d2889b105a 0xaac33a84af0d92)) (q (w 0x22444168b1501e6 0x3cc15586c90f4a 0x64631981908077 0x3cc01d82791059) (w 0xee33a84b70556 0x1462319c5e70a31 0x15b418e4ad98a9a 0x140c56c4b15802e))) (q (q (w 0x7f601f81fc95b3 0x26f2186c03f0619 0xfc36b49bd807e 0x27c601f89f08daf) (w 0xbaa2cec03f0b39 0xfc4ce42eb807e 0xfc601f83f0933b 0x1cca4d4c03f1351)) (q (w 0xfc38d4733807e 0x84601f82108e37 0x2a9a474c03f11d1 0xfc4a04aa7807e) (w 0x26ce01f89b29283 0x217a003c03f000d 0xfc426485f807e 0x254601f8950909b)))) (q (q (q (w 0x2a541c03f1505 0xfc006400b807e 0x2c7e01f8b80801b 0xb9a594c03f1711) (w 0xfc12142e7807e 0x29b601f8a6c8487 0x276a5c0c03f17a9 0xfc13949db807e)) (q (w 0x2e2601f8bd084e7 0x2aea171c03f05c5 0xfc5ff4abb807e 0x211e01f884697a3) (w 0x30c20abc03f02ad 0xfc4e94bd5807e 0x2ffe01f8c0693a7 0x287a0a1c03f0285))) (q (q (w 0xfc5694a1f807e 0x1fa60e687e8807f 0x27e0c7809f0001 0x254a569c3f10535) (w 0xaac079882d0a4a 0x842603c7e9015e 0x301c01d4c0b8c9e 0x1c38a403b839a)) (q (w 0xee01d8a88980f 0x18864c58a370c41 0x1afc4ea81b91645 0x235c2128b3d0c0a) (w 0x17dc3a287431232 0x63c1558675081a 0x2dc01d81cd0d92 0x33c050873a816f))))))))) (q (q (q (q (q (q (q (q (w 0x1afc4ea86790a0e 0x235c212834d0c0a 0x17dc3a287431232 0x63c1558675081a) (w 0x2dc01d81cd0d92 0x195c35e403b9512 0x12dc0a08892816f 0xee0e686750076)) (q (w 0x13cc44d8b4b1059 0xec15580f30fd2 0x74c4a083228077 0x235c31041b98622) (w 0x18862ba85f70e8a 0x301a33ac1bb07e1 0x146a33cc00d0016 0x156c35ec19f0b1e))) (q (q (w 0x67c2c785208d7f 0x16241f847e98ab6 0x1740f645898346 0x211c18f4a3786aa) (w 0x211a603c30d1647 0x184463b4c3185ca 0x169c423895104f6 0xbc440d892f04ae)) (q (w 0xc8c18588468b4f 0x211c428481b8652 0x214640d82e51282 0x148261bc551186d) (w 0x1e62290c55b0b16 0x27e64fc87910196 0x314e41780c50f4d 0x30da62cc5750a29)))) (q (q (q (w 0x3743894c698346 0x9940fe4c6f81a2 0x68c50c425984b2 0x324617b881a98ef) (w 0x2c8a454cc311151 0x4340644b23826e 0x2ef2064ca891776 0x33404f410d84c2)) (q (w 0x2ef60578c26813f 0x17d421d84231512 0x34005800e9863 0x4d40ab4ca1800e) (w 0x1f744fb87e482af 0x329e18581fc994b 0x32ae59685ef0eb1 0x24a064c4b70191))) (q (q (w 0x26fc3d84caf8076 0x32c660d8cae937f 0x66c659c2791111 0x4dc6034cb58536) (w 0x32de2f7829e980f 0x32e64d481bb0dd5 0xc7c1308c0702e5 0x29bc3dc83111972)) (q (w 0x32bc65887990fae 0x1d1448c84c9095e 0x191c2d34cb98bee 0xc3c0dd8ada8b4f) (w 0x206a556ccb5155a 0x32d632388a99152 0x2d2c3e84cbb8fae 0x196c36282de997b))))) (q (q (q (q (w 0x1d0c081810111d6 0xb7e41185f71592 0x20e4362c6471921 0x27e405980c305be) (w 0x32c44168a890f32 0x2ce65780c91972 0x32bc26483910fad 0x98418640c39962)) (q (w 0x329a064c3230652 0x77418f42df861e 0xc0c08e85250536 0x32bc05980c315aa) (w 0x7762798caf155a 0x17d421d8423184d 0x7640f08532955b 0x248c181859f063e))) (q (q (w 0x191c40d41d995aa 0x21420ecc1d91072 0x1b5441c81e18c8e 0x10fc1ad81d9059e) (w 0x1d0c46988eb023a 0x30c556840d0bee 0x13cc0ee8caf0166 0x30e24d81568167)) (q (w 0x18da0ecc3471865 0x55c37141dd8b46 0x2ab618682a489e7 0x30ce46a88fd14d5) (w 0x3102648c59f14d5 0x1742794c41881a 0x324c3df87dd023a 0x1ec2279c0af0196)))) (q (q (q (w 0x193c4ed4ca7996a 0xc3450181fc995f 0xc44327897a9407 0x2c8e4d48b2292f7) (w 0x2754283c5070f69 0x1d0c39d88d70f56 0x17dc54482890e8a 0x2cc20686050daa)) (q (w 0x190c37f47b5865a 0x5ca658c15709f2 0x1bfc3f48135061a 0xcf4658849b0e8e) (w 0x30c380449b9926 0x30e649849b116a 0x1fa429081d71559 0x30c3e887c70f9a))) (q (q (w 0x1e1a061c05d067a 0x30c2d883ed1866 0x15b4021837907b6 0x32c62589ef1846) (w 0x2a243a680af0172 0xc5419680b30bee 0x31043da84af068a 0x13ca061c4c1098e)) (q (w 0x21c454480cb049a 0x12bc05987b50186 0x131c26084c9096e 0x14143e940c39882) (w 0x32bc65287dd0fd6 0x1d0c39d89190f56 0x2a2414487b30e8a 0x181436a82d90bee)))))) (q (q (q (q (q (w 0x1faa0ebc0b3081a 0xf6c1f684f90c86 0x10c02f83790eea 0x312c4f7856d14ce) (w 0x2a243a680b90196 0x1fbc19680b30bee 0x12bc06181d70fba 0x310419684c10992)) (q (w 0x309c4a68c6e8187 0x1d1448c89d90f8a 0x103421d84230bee 0x30c3f180b30bea) (w 0x2ca061c4b70992 0xab438741d7855a 0xc562d185bc849b 0x275414485070e75))) (q (q (w 0x131c26086d51512 0x1eac46b8c41065a 0x17dc3a287430c0a 0x1e9224dc40d0166) (w 0x329c3c944c7994e 0x132425b81d70f4a 0xec049849b0186 0x2e40668a0c8187)) (q (w 0x1b542138c0913a2 0x10fc49180330456 0x246446b88d311d6 0xe4c56487450e86) (w 0x10343028ad50bee 0x32aa0ebc0c30166 0x214443843938aaa 0x27e436287b08937)))) (q (q (q (w 0x1792279c283018a 0x191c24d41b5836a 0x162c319449b90e2 0x141e156879e89f3) (w 0x148613686450641 0x238c2ee81630d4d 0xcfc23f869303b2 0x62c47580b9084a)) (q (w 0x109c469843f0066 0x27c24d8163881a 0x1d0c469843f0066 0x75c06185f71592) (w 0x25b421382ad031e 0x11fe61880b3081a 0x13cc3d28c4909c5 0x62c04f86cf02c6))) (q (q (w 0x234c490843f0066 0x1d143a1874d1232 0x30c2fb8ac91512 0x2cc156818f03ae) (w 0xec049847f081a 0x18dc1818c5e813f 0x15a42fb874311d6 0x1d142f282750aca)) (q (w 0x17dc2b3840d0ad2 0xee04f803b1032 0x26a204fc2ad0f51 0x2ce40d873304ae) (w 0x1eba061c8fd0a5d 0x170205fc7cf017e 0x28fc44441638cce 0x82c05b41d784f2))))) (q (q (q (q (w 0x283a24dc22b08ff 0x190460944f388d6 0x16f65db83f08adb 0x16f22f2c1d90851) (w 0x32340f545bd84f2 0xf3c0fe82650c67 0x23843ac823f11fa 0x9fc2f782a50aae)) (q (w 0x20dc21d82658546 0x199e0e1803b1836 0x10ec132c1c304c9 0x1b160cf8a4c8d27) (w 0x1e32367c05712ad 0xd74565473b8312 0x27a443747ab8782 0x162c2ad851a8f6b))) (q (q (w 0x8de11b81fc8fa7 0x1bfa471c2fd158d 0x146a526c05d00ae 0x30fc38b4a679902) (w 0x18a41d084fc9513 0x2a5c39a46298eca 0x2a5e48d89f68e6b 0x27dc556c91b193d)) (q (w 0x295652a8c9e958f 0x320218ac2230629 0x2b2628e851b0052 0x1092565c181120d) (w 0x176436f495b92b6 0x15d4212895b12d2 0x2b2e25c8aca8dbf 0x1ee2618c5d90a25)))) (q (q (q (w 0xd544ce4c3f85ee 0x31262ae85fa9883 0x19e24adc34512b5 0x18ca243c487092e) (w 0x9fc47083cf04b2 0x9660e18b2d0726 0x23862aa84978876 0x2de2625c0af0fa9)) (q (w 0xc344e94b7986be 0x261c4b288c293a7 0x1b4c5084965896e 0x245648a8336930f) (w 0x1d246498b030ecd 0xa043f6830312ae 0x70c59686eb054a 0x2b8c20688a3068a))) (q (q (w 0x1814437873f0f9e 0x30ca581c03b0cce 0x2c0c4b7c1c312de 0x2c0e01d88990c9e) (w 0x2c0a640c1c317d1 0x240a581c43b04ca 0x1962652c0c50992 0x5cc0b7826b09a6)) (q (w 0x134e4d48b23063e 0x134a554c2d91551 0x134e18886eb12c6 0x1fb2652c1011949) (w 0x2aa43e78ca509a6 0x199c01d840d0f5e 0x4344e944d38c9a 0x1f143f1810d8622))))))) (q (q (q (q (q (q (w 0x134c3d28aa9194a 0x134e333840d1606 0xec26988f7116d 0x274e1678a9289a7) (w 0x1b7a549c61d1182 0x1d7c54946df868a 0x109c374896911d6 0x10ec2118c27015e)) (q (w 0x12dc1368605081a 0x1ebc45b84df0ca2 0x1872549c03b09a6 0x12dc460826d13a6) (w 0x23ac26f86510c0a 0x109c4b4875f0dd2 0x2a4c20688b7018a 0x134e269803b0cce))) (q (q (w 0xc722c2c7210b09 0x16d451647218b42 0x138c2068605190a 0x1ba448c88eb0e0e) (w 0x1a4c2694a93884e 0x12dc2068a9289a7 0x6241f784ec9527 0x27640c289e69553)) (q (w 0x2c0e62a895693cf 0x1f3a652c3cf1919 0xec302873f0166 0x109c48d84e2994f) (w 0x24ae0c3892a9237 0x22dc2698ca70ccd 0xfe427e4ca78076 0x329c2698c129963)))) (q (q (q (w 0x304e0cb880689a7 0x2262581cae31605 0x329e01d84d30c8e 0x11a45b280091605) (w 0x1f3c211843b09be 0xe443f684b9109e 0xec3338ca7081a 0x24e2581c03b0f5e)) (q (w 0x24ca49cc94b0636 0x2262499cc2715c6 0x134c5b2c647096e 0xfc1664cb58076) (w 0x258c13088471646 0x294201fc311063e 0x1e343f682cd84d6 0x240a4b1c1890302))) (q (q (w 0xbdc01f4a51818a 0x1f3c52881010fda 0x2c0c65a8ca713ce 0xec2698667081a) (w 0x25742f08290807f 0xfc42884d28ccf 0x134e026886e807f 0x17924f3c693007d)) (q (w 0x1c1448c83c10656 0x12c41f484eb0e0e 0x8cc4a8432b881a 0x1e5c5e488148963) (w 0x2c0e59b88908bcb 0x11aa591cb370f8d 0x10ec507842301e6 0xcc3904ca78f2e))))) (q (q (q (q (w 0x60c48f89070a02 0x2e043bf886d03be 0xc0c18887dd109a 0xbdc4bf82450646) (w 0x138a390c4b70f7e 0x1034563491f952e 0xfac02786ba952f 0x1f3417b884d0f16)) (q (w 0x1c842fd8553152e 0x103406580cd0172 0x1abc5708b14958f 0x13c0c185a106be) (w 0xfa43c3850114aa 0x10343f28917109a 0xc4418184b7031e 0x9142a782f70646))) (q (q (w 0x17ec5638b2312fe 0x32c06680b90e42 0x2072357c40d031e 0x153c2a98817152e) (w 0x63c20687210d5e 0x33406589e70bf6 0xfb435d46af8172 0x225c4268785009e)) (q (w 0x2c0c2a982f710ca 0x2f2435785e50f8a 0x279c65385fb0196 0x1f740c18ba68d5f) (w 0xc8c42683110efe 0x6e43ee46bb85ee 0x103435d87bf109e 0x13c57a41b9896e)))) (q (q (q (w 0x1c861f58afe8d77 0x18ac43dc5eb10f5 0x1cf43338573059e 0x23ac379866b032a) (w 0x10a43778ac10dd2 0x327c40e4667868a 0x246438386670aa6 0x17ec20683450852)) (q (w 0x109a333c1b9096e 0x228248bc40d155a 0x199c48b85530a9e 0x1e120dcc5fb0372) (w 0xa4416786bb109a 0x1bbc2f0866b148a 0x654214895d0de6 0x21944488897068a))) (q (q (w 0x17942a785531792 0x10342fd86af0372 0x1a9a0dcc9e7194e 0x13c51045e5825a) (w 0x1abe079882c8ccf 0xbc41918abb0651 0x1cd2379c1b9104e 0x154c41a4735868a)) (q (w 0x1e16416882f152e 0x1e642fd854f10bd 0x153c42f878492bb 0x1bcc4ae8bc90bf6) (w 0x245a0dcc1b913ce 0x19040dc46f38196 0x1e1615480928373 0x213419382e51505)))))) (q (q (q (q (q (w 0xcb40ec495d8622 0x108c0a084f283b3 0x6e408589e70876 0xcb61a287d48373) (w 0x227439a83451895 0x159c2b1840d0a9e 0xa1c44a87168e6b 0x22741a2832d16c6)) (q (w 0x158c20688690a9e 0x6e432085fb0ace 0x17ec39a8868850f 0xa1c41882f10c82) (w 0x16b40fe41b98372 0x6e429b8a42850f 0x9d458c89748373 0x159e2c8830c865b))) (q (q (w 0x1e1239ac62b0642 0xbd437a47d5839a 0x146c015885d06aa 0x140c2c5854d0a32) (w 0x24641a5882490bb 0x2b8427587070e0a 0xb7c0c183ef03fe 0xc8c459878d0606)) (q (w 0x12dc2068b81109a 0x1f3a44acbd70fda 0xb7c36b49e7909e 0x225452ac2f51443) (w 0x22560dc803b031e 0x225454bc0f31131 0x6e401d803f103e 0x2ab661e82de912b)))) (q (q (q (w 0x21ba55dc0df0885 0x2b8601d8ac78372 0x22cc48bca69122d 0x108c234828310ba) (w 0x222257ac43b09be 0x2bfe13c8b4d0352 0xfc5708af5106e 0xec44a88a30f5e)) (q (w 0x2ab419448958372 0x2bdc2914aad8646 0x2ab417a894105be 0x225454b4aad8a06) (w 0x6e401d803f103e 0x168c2d08c30912b 0x2a5e456863b0c72 0x191445989170f5d))) (q (q (w 0x2b84234803b1132 0x10ec44a86470846 0x198413b48958372 0x138c1f383b30b6e) (w 0xece428881e84ef 0x234c475870704ed 0x240c37489190066 0x103406589d913ea)) (q (w 0x15241d94277896e 0x16de0dc8b811166 0x1f3c09180571265 0x11a42a486f3103e) (w 0x191432388b31132 0x1ebc21d84230b6e 0x14ec45945b78372 0x16dc56349039146))))) (q (q (q (q (w 0x31ec65945b7912a 0x306c40f49178a06 0x245e29b89171622 0x6b437ac6f506a9) (w 0x162c28d85191267 0x152445188b30a06 0x22ca4fac5370a86 0x27d440f8917125e)) (q (w 0x2b2248bc2f10846 0x27d62818c0f0346 0x152429d881f1146 0x191448b4ac98a6e) (w 0xbc45638ac91166 0x6e421185b7106e 0x95c19045b7912a 0x24a48bcc3305be))) (q (q (w 0x2c145834ae18556 0x2bde08b880e95eb 0x7aa581cae10b6d 0x2ab44024b05908e) (w 0x225429b8b03092e 0x14e44484b038b6e 0x15044044b07912e 0x2c5642f8b11905e)) (q (w 0x146c28c8933104d 0x108c58a85030b16 0x2c0c2db88950a6e 0x1e5c2a387ac962b) (w 0x20d42a388089633 0x303e0578b4a9647 0x14dc5564c31974e 0x16dc44a8b1515ea)))) (q (q (q (w 0x29b42d585ce955b 0x2c4459189410b16 0x14dc55682e505e2 0xb9658185b7112a) (w 0x225424bc537092d 0x1b1448b4aad85ca 0x14dc3fa89178a06 0x211c50f81e48feb)) (q (w 0x140c13d81a30d8a 0x1f340be8c30962b 0x1e22591c40d0fd6 0x1f1c0be8ba7015e) (w 0x12dc59185390fca 0x2aec5838617081a 0x2c544af85a71152 0x16dc55685370fea))) (q (q (w 0xb9644a82e51606 0x2c0c17282f1104d 0x1464178893285cb 0x140c2c5885d0a36) (w 0x1e2629b881d102e 0x162c0d286f50a31 0x201237ac5030fa6 0x1e2429b8497122e)) (q (w 0x108c2a585450a7e 0x16dc44a82e514aa 0x22543228af685cb 0x309a24bc2e50b6e) (w 0x1f4e21d842301a2 0x264c3e989390dc5 0x11a443282770f7e 0x6e421d842310da)))))))) (q (q (q (q (q (q (q (w 0x209c32386450a6e 0x9dc58a880484ef 0x19142db818f0f3e 0x225429b849705ca) (w 0x140c3628a2084ef 0x1f4e38384e2892f 0x151440284971039 0xb9432282770a96)) (q (w 0x9de44a85370b6e 0x295437a42e590d2 0x2064453889d0c8a 0xb942a585450a7e) (w 0x9dc455803b0a6e 0x75213bc1b90846 0xc7c1528245036e 0x5340348066848b))) (q (q (w 0x1a611a852280cf 0xa7a061c0c30a61 0x70c204823585be 0x42c37c42e584f2) (w 0x1be60dc82770b6f 0x1b8a204c40905bd 0x1fd600680070016 0x2b1c13b82ad104d)) (q (w 0xabc172880e90bb 0x2176563827710ba 0xece0dc86f90765 0x1be62e785ab1281) (w 0x20d447a826d0dea 0xab429b8617107a 0x152c2a2853f0f12 0x9dc21183b30076)))) (q (q (q (w 0x258c19543b390ba 0x207c528810301fa 0x1bcc3e782f70b6e 0x2d944598899018a) (w 0x9dc0dc88ab106e 0xecc323864510ba 0x1a42d686328207 0x1d646198a6b0386)) (q (w 0x201429b881d0a06 0x40c01d854b0a8a 0x217421d83b30c8a 0xcae5bd8a6c8207) (w 0x40c0e68aff10bd 0xecc172881e8767 0x230a1d9c1b90206 0x1fb4080818111ca))) (q (q (w 0x16de0288c0f146a 0x16dc40f8ac9007d 0x191c5b288b31132 0x6e421183b30c8a) (w 0x40c178885d04ee 0x108c17287888373 0xec29f85450a96 0x20144fa881c84ef)) (q (w 0x151429b82770c8a 0xbc40dc803b0a96 0x40e42e84230206 0x18ba0dcc59103f9) (w 0x28e213bc60f091e 0xc3436b43b38a9a 0x167c1e8882e8b6f 0x7f42ca86308c67))))) (q (q (q (q (w 0x72c1b4459585d6 0x1bce2d7852f0a5a 0x202a23ec47d0289 0x14ec3f946f581c2) (w 0x1fce22c8c828f13 0x2261c4130985 0x63c6154001831e 0xc76197831c9017)) (q (w 0x27ca35dc5490d75 0x1344284485d897e 0xe1e2b183868a13 0x9621efc3df0f55) (w 0x2d1428942598aaa 0x300c0018bb28a27 0x18bc2f884370a2e 0xa6c25082970bd6))) (q (q (w 0x2a1228bc2fd01da 0x1174284463f8c7e 0x55e06881568a13 0x18823d5c1011595) (w 0x16e459546218a72 0x18440dc4895896e 0x20d20dcc62d0c62 0x8fc4a548e59262)) (q (w 0x235461985ad06d2 0x168418e48f594d6 0xc345898a02863b 0x4e609c8172922f) (w 0x209a174c2e90581 0x552499c7bf0196 0x1d044074993826a 0x27cc29f881693e7)))) (q (q (q (w 0x45c5e348178e82 0x27d62f782a093e7 0x167c15383030c75 0xd6c29885330bde) (w 0x12dc46988eb1336 0x280e29f879e9337 0x32345ff4a398f4e 0x6fe0fb85ab037e)) (q (w 0x209a2d5c23f1865 0x20ba528c8350a8a 0x13aa542c8090a86 0x25743bd416382c6) (w 0x2ab60c081890fae 0x23c5a0822d0101 0x2574337877b04a6 0x40407e87d70cb6))) (q (q (w 0x1a0433986650232 0xd74388870b0692 0x269c2758b6f06be 0xfa4028853d1046) (w 0x12dc3208827155a 0x3f615488e5105e 0x1e14414863f1059 0x24c5d4810301fa)) (q (w 0xbdc0c3879081fb 0xc444ae83230ee2 0x1dc417b884c845b 0x1e4c0be81830f22) (w 0x19c4346422d845a 0x89c1de818d0102 0x23c33381d50062 0x25743b8804b15ae)))))) (q (q (q (q (q (w 0x1eb41f485490f26 0x128460a4031845a 0xe1c2098aa28103 0xec42d188ad1002) (w 0x63c245849d1756 0x15dc2bc88eb0f52 0x1e842b980810f22 0x20040a5418d8206)) (q (w 0x18c41e085a3059e 0x15dc0408791031a 0x58c2e185730af2 0x40c3d087a9031e) (w 0x199438287110d0e 0xfa425b84eb0e16 0x1974082841482c7 0xd24456869f0d36))) (q (q (w 0x93c4d38b6f06be 0xc40b181d10492 0x19cc46988eb1342 0x1c4438287090d2a) (w 0x65425b822d09d6 0x15241f4854f0f4e 0x1e7c2fd87ad0f4a 0x1e8432089310c7e)) (q (w 0x63c3cc87970f52 0x254207ec10301fa 0x2f9a0b1c32504b6 0x2a0c04c40fd81fa) (w 0x89e1dd8ca8831b 0x26a127c1c903f9 0x21e0438177078e 0x297c5fb80f10865)))) (q (q (q (w 0xca2192c60f0832 0x2f9a1dec3230962 0x12743a944b18bea 0x8cc0fe45798916) (w 0x23ac2cf89268467 0xd6c382853311a6 0x14ce25b89e109d6 0x21ba338c1c3191d)) (q (w 0x1914459853307d2 0x15b444c81c310a2 0x15dc26186b48a67 0x9ac0f181930a2a) (w 0x134023836b0f1a 0x233446981190086 0x1c1c382835d0d02 0xfa427589e10e22))) (q (q (w 0x1544459886f1146 0x60429985370aaa 0xe443f684b90202 0x216445581c31132) (w 0x11e07e81e10ada 0xdae28181a514c5 0x18d4181859f17d1 0x12dc4cd85db1196)) (q (w 0xcdc3ac451591d6 0x16ac53545338676 0x104c3c48a3a8aef 0xf042d5c441082a) (w 0x2722346c8d3096e 0x20b425b8a870302 0xab441a882703c2 0x17da3acc1c30aaa))))) (q (q (q (q (w 0x14543a18497107a 0x1d640f082ad105a 0x11e02380fd0386 0x167c1818cb70a69) (w 0x111449388cb06b6 0x78646988eb0882 0x232c2cf8ab5087d 0x234c47584978c76)) (q (w 0x1eb42a285f70e86 0x17bc264879f04b2 0xa9415187930606 0x11c0e1843b0dd6) (w 0x9943d7475981fa 0x10ec07e80470eb2 0x3f62aa8834808f 0x19b23acc0d90e29))) (q (q (w 0x17ac153466d81b2 0x1e2630188eb16be 0x29ac1ad859f1251 0x3419a492991aa) (w 0x25461a9834f0016 0x15544cdc1c30a29 0xde41a08b7894c7 0xb7c0b14aa386f6)) (q (w 0xbdc0ae8bef00ea 0x1d631685e9086e 0x1f3c17b84a10102 0x2bc08182ad10fe) (w 0x21ba0b1c047017a 0x4040f0870513ba 0xe440e189630fda 0x22cc17b87851132)))) (q (q (q (w 0x191415687cf16ca 0x11c05e81630c8e 0x132465d882c82c7 0x2f4c413462d896e) (w 0x70c08781e10e86 0x20dc0238be70c5a 0x21120b1c163106a 0x128417b864700ea)) (q (w 0x18b64708be680eb 0x21162b6816382c6 0x28cc436853d10cd 0x2116422878492c7) (w 0x128432082f70779 0x277608188290f72 0x20c43468633124d 0x23ac46984b71046))) (q (q (w 0x1c1c38288cd021e 0x2ec25b83e909d6 0x18fc41689dd030a 0x239441381031052) (w 0x58e422804702c6 0x18ce245849d0cf1 0x1102263c4c717cd 0x131a220c4c10826)) (q (w 0x322a263c1630c2e 0xf942e185c10afe 0x10522bfca3b113e 0x1d922e0c65b020e) (w 0x1e5c0e189290f12 0x63c51d857f072a 0x23ac46985450f52 0x1b5a3b2c7ad0782))))))) (q (q (q (q (w 0x168c181869b03fe 0x1d9430586610c72 0x1e4406380b50b82 0x1994456864700ea) (w 0x1d0c3a588d311d6 0x11c05785450bee 0x124c3cc87a9031e 0x1eb426481030f42)) (q (w 0x1d60b1879f02c6 0x10ec330c25915c1 0x58c3cc879300ea 0x58c3d787a5098e) (w 0x17dc4e6874c80eb 0x1e7c3d784c78a8a 0x18b40b180750f5a 0x128417b886a80eb))) (q (q (w 0x104c30585e48c5b 0x2d42e0857f0bcb 0x18b44568791018e 0xf044d086650062) (w 0x1a5433988d311d6 0x1c4438287090e16 0x1524320822d09d6 0x63c14786930f2e)) (q (w 0xfa425b87a90f32 0x1e8403a863f0f4a 0x58c3d680470206 0x1d449881630f3e) (w 0x14d41eb80408063 0x132424b404786ca 0x17bc18183110fc6 0x18a203ac2a3054a)))) (q (q (w 0xa942f585770c8e 0x70c2318493165a 0xa3e01880b58282 0x1d0c46988eb00e9) (w 0x225c43285450bee 0xa3c44c8ae10386 0x1d405a882c80eb 0x17436740758062)) (q (w 0xce419a89c2816b 0xfe40058007001a 0x124c27e84dd08c2 0x1d4018864308c6) (w 0x51f 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1106912743459221716996),(3,119860593524869),(5,119860593524871),(6,119860593524883),(7,702641815212294172),(13,792726454291046533),(17,792726454290980997),(23,86441664369572614550798343),(24,139100301754455),(29,66527433515093),(31,1116985623300464725),(35,1017927326380392583),(37,83572547723273),(51,386578382675321619935310031556661039235089),(52,127558718202031),(58,76473708756666875875426391),(59,62871669684270893469147278),(64,1153060608667197597),(67,7637807827212649504904),(68,107598235323379625314820132),(73,1376296),(75,7674534665130284777605),(79,83571004760117),(82,136902553690209),(84,999917328870219911),(85,116010960257179),(89,17181253789),(90,9150346253019401756792),(91,32038784983802034472189980),(95,9150287705672744869909),(97,1080991469085769894),(100,140750106206367),(121,1843241),(122,954862087519273109),(124,1026939476591943827),(126,1049437680566140980),(129,16979255381),(132,1044959372793684103),(134,11342700701),(136,12147204133),(139,131949516365865),(146,1008923426667438233),(156,999919526551478429),(159,711654512695975969),(160,1843368),(161,6862968002277859770501),(171,8191345248066774179987),(177,1139509671972495385),(197,15089819494550180372486),(198,936850986806395020),(199,548888),(200,124836496344376560201646130),(204,10773348923201055662084),(218,15386422093198654062642),(220,9445872508950931800238),(222,7708197100478707265419444872511524),(223,72846340884915190708404393),(233,2097327),(235,1482900),(236,262470492295739760873408970758),(237,118761551241363),(238,1720442135448633391),(239,131947905556497),(240,1860077911878066198),(247,37480611392548597035008028),(250,8412530535465772695652),(252,122060220833945),(253,86321931550853),(254,12483674284),(257,500916249433740747871160036878566971506754),(258,13134550210374361653293),(264,17181843637),(273,210014908588079),(275,2251609936497299083896645445173292),(278,9445872460014408704024),(279,124825649438156246720233486),(280,3547423),(281,105015844151468),(282,11946786982),(283,105015844110503),(284,8892375604550803300525),(286,999917878961578119),(289,140749636362385),(290,89467521260964475859927048),(291,14610298719827592028177),(294,5608467797629438206005),(295,12483657895),(300,16174989481),(303,8892267488468435869836),(306,16711860393),(313,104466222629009),(315,1139540462795194525),(317,125906632220841),(323,131405532577964),(327,76473708689112881464868951),(345,4464580493531111096351),(346,17181909233),(350,124826092160020613624643610),(352,1026924081684324520),(353,1130528863346401448),(356,124258908332187),(357,4612122915425703477301),(358,103365435711633),(367,1564844),(368,111225787599531549473415248),(369,140748159950993),(370,16980025513),(371,959366238379032733),(372,1139536062601142440),(373,139100905914525),(380,9445818463005818880167),(383,549492487161888800),(390,12819202207),(394,115465993126336620609208367),(395,118761551274137),(398,34156249905595844747378692),(402,5132009245120630334746427953217688),(405,9445872508951535780017),(406,210017861746739),(409,815235655193903188),(410,108311694327940),(411,109411205955716),(412,116008275722372),(413,124804368744580),(421,1531279404348096589),(426,116561924366468),(427,125358017388676),(428,8080619758073603588243),(432,1648379043718479918),(436,117661570228358),(437,1044961021926908037),(441,4612194980717128302672),(442,1130533264211607716),(446,118210788319315),(447,15053020595190753755202),(449,112709740839044),(451,279807395833728110513388732462),(452,113809252466820),(454,1585329197751713865),(455,120406322233476),(456,1384607),(457,16174858409),(465,72543814246061062355009672),(471,72544293960510362747117716),(473,132506990715044),(474,13909394532861196697679),(478,140754468700348),(479,37783433354955437638303817),(480,1860048774350102601),(481,14094433994523582144606),(488,136905171443809),(492,1085485721589112977),(495,4169432582853663203336),(496,123314603042287727034376258),(504,12685058222),(515,131956429430928),(516,139101040189609),(522,983027757818548728225922727940),(528,981902380739747986),(533,128150748948012475185659933),(542,139104932782293),(544,188022595969046),(545,140754468380820),(547,136904768675993),(548,7969952822021810364549),(569,15827855906080488570906),(574,1004404982089474194),(575,32947139568993738032529436),(577,1139531116677685405),(579,9335065932723052249140),(587,115465034364048285077528638),(588,881516070503235676836121051156),(589,274855635860932423614562992156),(596,1135030266232471708),(598,544992736026689568),(600,98967322034297),(606,12986944721041146249247),(609,1540281106178498585),(611,544997683829071945),(617,1116958679963410441),(628,12986944728737794727953),(633,9335174020763913715864),(636,9335183037310225391812),(637,1531279404348022804),(640,34156213156235533949059120),(643,83571004473397),(644,123709487833241),(649,484580867950477526198262923972349360717860),(650,1860114200593702999),(651,139102516584605),(656,1139543209628106921),(657,130857454837935),(658,103912238424168),(660,103366240837765),(665,1044928032081494148),(691,1139543212782248095),(693,119989023840511190087385094),(694,16980582569),(695,111225344837124888237309997),(696,1531279404750774345),(699,131956764827817),(700,9335169515514951745656),(702,14020088513050473570349),(703,539068415982747392192498287055545553076265),(706,277331515939669825596911108140),(707,307042983687519092713074475052),(708,9445777926759606821033),(714,77380587498742194661343389),(715,1135039063399366860),(716,1080994217999302828),(717,1135039063399170220),(718,633901471333153050184327233708),(723,139103321890985),(725,3969998170393894388983600433318137190303318020),(727,131957436039342),(729,519970234150802612027097326015809631666220),(731,1409183),(732,136904566497377),(734,12685058217),(735,7969952822022145998981),(736,8052963392049551181626759591378948),(738,981901280825409620),(740,127558516547719),(741,118761685925983),(745,77380144857966263972266129),(754,15237433993282680250397),(768,972870438513442949),(777,1878069769795043388),(778,138555311210682),(784,6678387956155306352741),(793,9335047913926496256052),(798,9482747966750479745108),(799,139104932864213),(804,3579051200253008257049),(809,1751936540138848260),(810,16712081640),(811,1751958533056086060),(812,113260906021007),(813,1787965337157812228),(814,1823994134176776196),(815,116561924366485),(816,132505513435189),(817,229256563998828),(818,3481969),(819,99136086609449551411879953),(820,1391681010038964244),(821,3547445),(822,8117526762517597233299),(824,1044959372726575238),(825,3547409),(826,103915996913831),(827,3252501),(828,981897982156111924),(829,689132662241525788),(832,3547417),(833,3350811),(834,29319402748837683754336268),(835,3547421),(836,4612235516961863745596),(838,562205623091377529427762334888772069670916),(839,563016480854794300),(840,1720443783441145927),(841,16711491671),(842,3547433),(843,1769972931565568044),(844,14352044320389790793794),(845,1783483730447679532),(846,14499618272979467206722),(847,1819512527466643500),(848,1842030525603495980),(849,14942340130748496445506),(851,15237560095721782919194),(852,16711950505),(853,72543961856062238917140564),(854,3579091735398031007769),(855,98962489376809),(856,936841640957542536),(857,4464621025926817505309),(858,465523892125557326400555437718122614956036),(860,1121527164670066785),(861,12101573059248096878609),(862,8892375604550803234985),(863,1085493419445690537),(864,3350845),(866,9335097462319832473769),(868,11275280409),(869,122060220809351),(870,139104932995241),(874,68727597760572),(875,1556652),(876,9445872513896586551469),(877,80273342496875),(878,756685010740740136),(879,37783101295547712356892745),(880,1026900988382969956),(881,80273342496840),(882,954843394345042004),(883,563003283292282909),(885,1360031),(886,136904768757913),(888,562997787881807901),(889,8855482114753311654062),(890,707149264137011284),(892,77380587593334832353484976),(893,122060287959172),(894,972895731307806868),(895,1134987379439861884),(896,1080944183911415920),(897,963850593599782998),(902,187475122143292),(903,684627416702812184),(905,1008886589873487968),(906,810728206269186100),(908,9298239956233342033961),(909,1153023770866458769),(910,309515538334606165947242061853),(912,99135754568056224505733137),(913,1711436586065731685),(914,2271899778577775274351287710793772),(916,657604719426961424),(919,136349642825769),(920,1482927),(921,17181311133),(922,77380587633869974825992351),(923,99135754586077220420763656),(925,9150233644883486449689),(926,107598382910851808959569961),(927,4612235505416387600413),(928,125352446599209),(931,1135032458745126981),(932,1720443782971244575),(936,14094852763865636397081),(937,1117012568181407864),(939,125355601207437),(940,64381941429492603098791988),(945,113260906135695),(951,115758115495227372037423126),(955,131957436039359),(956,436899197472735254),(958,1031423831812767891),(962,11274723353),(970,121510263562405),(973,1026940575633997924),(974,1540298698834763798),(981,436896998113927193),(986,12987624786577393983520),(987,99136086640974748669124625),(989,139102516584601),(990,117110136447109),(997,8412706189046654935193),(1001,228704928907344),(1002,3557105689),(1004,136903493230745),(1005,711649014467035166),(1012,1085493417432424617),(1016,1044928033289609351),(1017,968391028141875336),(1018,119860593524808),(1019,8117540287059636330629),(1020,99135754491495030840434713),(1021,1013427024415588488),(1022,4464580493530171179025),(1023,8117454704923425013893),(1024,2150128559605231334346751075393563),(1025,841831266974903526344485814276),(1026,131956697145449),(1027,262470492037476332793191841836),(1029,15717068780757343856017412),(1030,1026907584580100126),(1035,125355600846953),(1037,17181409449),(1042,562165247648998981496703378317034425663532),(1049,127558517047431),(1053,131957436039345),(1054,1026919679208005684),(1056,1135032458745421929),(1059,12483698857),(1060,15680218908594258329636),(1062,17181409425),(1063,29319919496391666742583325),(1064,17181941929),(1065,16712081577),(1067,801737500427124871),(1069,563009333559541792),(1070,1585329197751197713),(1071,1153060608130064552),(1077,14094465532921690685534),(1085,25637642334),(1092,1458348),(1098,5050887002003250403506372651499568),(1108,140754468282527),(1110,210013029621791),(1112,15053097165180512075842),(1116,968391031027835033),(1117,99517413433477),(1118,1556661),(1119,7674638263315883761806),(1120,210015110283326),(1121,1540282755446382614),(1122,779213455781740692),(1123,14021056788619290386500),(1124,4612194980716322824228),(1125,210013029818430),(1126,3416421),(1127,12618009843414641926169),(1128,99517748977817),(1129,3383639),(1130,15369552041),(1131,3416445),(1132,3121505),(1133,4612235516962065334352),(1134,4612235516962065334304),(1135,37783433323428041827393568),(1136,16174620759),(1137,1139510222534189209),(1138,1139547607002906676),(1139,186922815889428),(1140,105015844151461),(1141,3383679),(1142,3137917),(1143,562997786338361375),(1144,37783433377477285340905520),(1145,119858781192347),(1146,131956765016233),(1147,141303955292256),(1148,1121515614495211592),(1149,977347095474798616),(1150,131957435981998),(1151,977398225181523992),(1152,3137913),(1153,9150666049822886010953),(1154,277332120402534598015944507438),(1155,3579091736498884837398),(1156,1556615),(1157,549499634189058080),(1158,4058720597062372016160),(1159,3468379745758919294996),(1160,3121461),(1161,977365238222078024),(1162,109413353537668),(1163,999893685947834513),(1164,3416405),(1165,3579091735399373602836),(1166,9335137996365948010692),(1167,30528956037004786034933833),(1168,3514721),(1169,210015110414430),(1170,3449173),(1171,14094852763866106617878),(1172,14094852829292081692759),(1173,29319661241973535297216529),(1174,117110136406173),(1175,140753663131817),(1176,16980582641),(1177,810733700538499093),(1178,9150274193224595308596),(1179,9445872508951536042172),(1180,1157552658925691015),(1181,11946762375),(1182,139100368904339),(1183,117110606307475),(1184,16980091054),(1185,1153054008510218409),(1186,1458239),(1187,76171182140357687318487176),(1188,990910679707459732),(1189,12752068743),(1190,11342700679),(1191,1556627),(1192,1031444175731146949),(1193,12617949332),(1194,1105983),(1195,1116972980930379896),(1196,977365239832690760),(1197,32644834507279763442909257),(1198,140754468200593),(1199,8855464059666629992472),(1200,139100368904345),(1201,131956697014313),(1202,4612122915425703395350),(1203,30528955996469640005156884),(1204,3514709),(1205,3449209),(1206,22885113960),(1207,16108003497),(1208,210013029883966),(1209,1728678),(1210,210013029646387),(1211,1044931881915711623),(1212,1044934630963486856),(1213,132506252026015),(1214,14094852755069543628822),(1215,140754468339869),(1216,1135011022027219100),(1217,8855391997672062066729),(1218,136903694803111),(1219,125732454658992389506015302),(1220,208915598770236),(1221,15385147566807795408932),(1222,12617900199),(1223,1368104),(1224,1026918033095172228),(1225,6936691930377139413132),(1226,15385071003414905397316),(1227,1008928926440472731),(1228,122060287959253),(1229,1860114200795029591),(1230,76171182117838041390874820),(1231,3137879),(1232,3449161),(1233,31435650401713008532815880),(1234,13024522838248428150878),(1235,257520848090832965900962103304),(1236,12685000861),(1237,1121515609998917656),(1238,1531270607113789465),(1239,99136086640987943144554504),(1240,9187559531922454118424),(1241,139100905971886),(1242,31435650338658765123092488),(1243,563001634629001245),(1244,194072191909948),(1245,4612235510913610252320),(1246,623994323909329235074650570885),(1247,684628515542695960),(1248,12148048020),(1250,9150292209824074612856),(1251,436896998114246688),(1252,98967186997278),(1253,1540284404713824326),(1254,1932106369059184713),(1255,3514711),(1256,210013029638203),(1257,11811676221),(1258,25502392428),(1259,137454121795765),(1260,1531270608053510173),(1261,17181843613),(1263,8412530547011919970436),(1264,29319919505397767626555414),(1265,1458351),(1266,15973810342),(1267,5030423855269224983958961460256799),(1268,1585329197751541792),(1269,4612235510914549776416),(1270,188572754493472),(1271,3514697),(1272,140749300818077),(1273,131952670613609),(1274,1859774),(1275,1531279404348096585),(1276,810733705034899477),(1277,3121493),(1278,574473397570256365456716374036),(1279,436896998315573268),(1280,140750106255527),(1281,684613670861053976),(1282,1080989263283986504),(1283,117658348167263),(1284,1026919676791791668),(1285,9187523500379407564884),(1286,262463237744553761983627837444),(1287,16980582616),(1288,99136086627470547662479430),(1289,125350030385157),(1290,1121518367435898977),(1291,126037453485805520191922244),(1292,12617949348),(1293,3449189),(1294,186922815889476),(1295,102266125492391),(1296,172),(1297,77682671415708311308050484),(1298,125906699329709),(1299,8449599696438547349637),(1300,1080994217999302821),(1301,99136086640987943144570948),(1302,4612235516961259929620),(1303,11207770152),(1304,1135032458544029763),(1306,1482911),(1307,574468258824014910867908100249),(1308,1026904286045216792),(1309,14610298737421724516418),(1310,103366241173637),(1311,99517749108884),(1312,16711876777),(1313,16980582632),(1314,3481929),(1315,79172421296209),(1316,140754200436965),(1317,136904768659609),(1318,9297920205609078169724),(1319,130857454837958),(1320,1080962874736451636),(1321,1585320401456832537),(1322,2072765),(1323,1482815),(1324,86321931624581),(1325,193520556302361),(1326,37782510954693659118010390),(1327,137454121820307),(1328,117108659953811),(1329,1860119148597354583),(1330,136904768676053),(1331,70126147164364328347664516),(1332,14496768021),(1333,15973785769),(1334,16174760113),(1335,1531271707766267929),(1336,140754200223957),(1337,1585320401457225801),(1338,77380587534779238151790760),(1339,99136086640974748803276808),(1340,4612235504316674703380),(1341,562996688168910868),(1342,1134986279256858705),(1343,37783101322570959992520752),(1344,1482918),(1345,12483698833),(1346,8412526037910505988148),(1347,4464621025928227135520),(1348,1607836749856915526),(1349,127558718374054),(1350,136904567210150),(1351,8117414164280441471121),(1352,228704928391193),(1353,4612194978517433884692),(1354,16711950551),(1355,4259926913787340069807274834045645698254536735),(1356,14056905430107817787460),(1357,8117414164280978415764),(1358,12617949317),(1359,210013231210558),(1360,118761685827731),(1361,29961965646353279914391515904291907012083186728964),(1362,968373436022988947),(1363,17181843644),(1364,1585329197751148561),(1365,1728702),(1366,77380587318538826944880665),(1367,9445818456959042117839),(1368,1116994974048518160),(1369,14020088513050473963580),(1371,309521886043808464727020372004),(1372,1049457474863251634),(1374,16711950552),(1375,16711950489),(1376,3481957),(1377,14496768133),(1378,16711983320),(1382,25703686248),(1383,9445872513900143747260),(1384,563003286044000288),(1385,99517480599700),(1386,563016480854884414),(1388,132506990715076),(1389,12752167078),(1390,12752216230),(1391,123709958054101),(1392,11275280437),(1393,92919269892229),(1394,136905037226180),(1395,28723585128),(1396,2040049),(1397,1458335),(1398,7969952822025031950489),(1399,8560320698771720708229),(1400,139104932864215),(1401,16712081624),(1402,1080989266169765993),(1404,136351589531678),(1405,4612194984565888647216),(1406,8449626707038779580580),(1408,17181409343),(1410,1044937379474096264),(1412,1458311),(1413,7674638263315883761800),(1414,1556655),(1415,7895855044022208176169),(1416,8412526037911579992116),(1419,16040476847),(1420,8855193843688987762712),(1421,193520556793888),(1422,792725353370058887),(1423,77380587633869974691815598),(1424,3579091735398031032340),(1426,9150589481488032718968),(1427,6494033123002691993736),(1428,68916815471344631917691028),(1430,1458345),(1431,563010433071169568),(1432,208924121587772),(1433,1711436585461653564),(1434,114857251049340192068108348),(1435,17181909221),(1436,15385147569556574478372),(1437,15302434957),(1438,208915598368797),(1439,208915598811237),(1440,111225344864159682557190192),(1441,118761685950662),(1442,1603340298196131876),(1443,3088741),(1444,103915996545052),(1445,16980025492),(1446,16980025508),(1447,25636462686),(1448,990910129817288852),(1449,108312969494662),(1450,193520556310559),(1451,1720435537305329726),(1452,4612231011163414446111),(1453,76170185763930494244798588),(1454,118761685459079),(1456,15385052987366054699085),(1457,1603340298196131908),(1459,1008926177124515936),(1460,1837530228068040750),(1461,132506722255023),(1462,981902380337037398),(1463,257520848090832965900827885576),(1464,186923084324932),(1465,194071185047614),(1466,14295670941),(1467,8412688192243149996164),(1470,1134993975838253151),(1471,1026924081281597608),(1472,2072817),(1473,563003286043983904),(1474,563003283762053151),(1475,851249055559581727),(1476,1153024870847832212),(1477,14942340134597927993410),(1478,14610298741271156064322),(1479,99135754568063921825587268),(1480,1121517267924459668),(1481,117110136406149),(1482,2109620691987628867296612329979912),(1483,1080987069898653895),(1484,118761685926023),(1485,6678284371163511169097),(1486,126035128889807458127224900),(1487,959366236432547868),(1488,208915598770267),(1489,8080520668436440973452),(1490,194069507112980),(1491,3579091735399373209620),(1492,16980582629),(1493,981897982155882520),(1494,131957436063918),(1495,107599010100150317097787465),(1496,122060287959187),(1497,130307430326404),(1498,1878069770868924493),(1499,11946811561),(1500,23690420328),(1501,544992736026804256),(1502,9150593984538441097237),(1503,140754200223897),(1504,37783433354953239218593817),(1505,8191282197671789592710),(1506,633901773380077451713015414940),(1508,139104932864153),(1509,9445872513900143747292),(1510,2056327),(1511,1711436586065240093),(1512,140750106345617),(1513,206716307120201),(1514,103365905580191),(1515,17181409439),(1516,118761685827750),(1517,1044931881915957381),(1518,118757524643975),(1519,137454323122354),(1520,9335178527112722612397),(1521,1556667),(1522,118759403757715),(1523,136351522816152),(1525,136904567210119),(1526,9335178522162772713645),(1527,1067474069576982676),(1528,207264452165712),(1529,544992736026804304),(1530,544997683829129289),(1531,990910679573217413),(1532,12544240880419002884121),(1533,194071923400805),(1534,1130456839092682784),(1536,887312492832915590),(1538,208915598319645),(1539,6936750483770103275675),(1540,1711436586065240109),(1541,16175079605),(1542,12986944728737324982289),(1544,7933045803284031463558),(1545,17614319690372888063741565640496234533),(1547,1153060609606779037),(1548,9335178530960543547549),(1549,1482921),(1550,118761685926095),(1551,136904097587413),(1552,139104932765849),(1553,92919001415825),(1554,972894631594926228),(1555,9150593984538441097364),(1556,118760477499525),(1558,188022998622275),(1559,8560081976655523029127),(1561,131956764688553),(1562,972894081436393625),(1563,125907236102308),(1564,37783101282028116576215081),(1565,8892253978219175354504),(1567,1139514621653581852),(1568,623994323909329235074583462020),(1569,206716307021897),(1570,122060489294039),(1571,1153060608667312285),(1572,140754200338601),(1574,1031423831812808851),(1575,1360019),(1576,1711436585125765173),(1577,8412526029114077519893),(1578,1384595),(1579,1859750),(1580,107599010140684363212816420),(1581,1008928926910234782),(1582,1008928925903593630),(1583,12752142505),(1584,1121515068901015719),(1585,9187451444438462947425),(1586,9187437930889862357145),(1587,1720442134374891551),(1588,125907236200617),(1589,107598235323386772274618404),(1590,1540278906819698713),(1591,8264848494286016135264),(1592,29319919496380670149894164),(1593,1433769),(1594,3579051190354920579092),(1595,125906699329705),(1596,130857051930793),(1598,8560104498502420471974),(1599,846776246755074181),(1600,130857454518441),(1602,1720443784515035223),(1603,122060287959206),(1604,123709487784084),(1608,15369314415),(1609,92919001415815),(1610,71335183677961894102401192),(1611,9150593984538441097352),(1612,193520556761168),(1613,136903493099668),(1614,4464580493531580456985),(1615,1585329197751656521),(1616,981897982155915292),(1617,1013427024415490181),(1618,131406002446473),(1621,15570878633),(1622,563016480854548509),(1623,16175079581),(1624,9445818456959310561485),(1625,1482924),(1630,815237304394154012)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2668260 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22621b2c6a116d1 0x1d421d828f0cc2 0x118612c8140851f 0x10ec03a828f105a) (w 0x124e19e86ba851f 0xa3e0188c21051d 0x2f9a26ec0d50e01 0x18a61c884fd8506)) (q (w 0x5da316c5f1053d 0x214043816f132e 0x190e0cd8294810f 0x250c39a830d0bd6) (w 0x1e32330c2f104da 0x128460b44d389a6 0x17ac514862a8d77 0x127421782970536))) (q (q (w 0x1b3e50782f114ea 0x9e45a68a3d0361 0xabc3d2473585e2 0x6e64a081b88ecb) (w 0x5da03fc66f00fd 0x1eec3b2466f807a 0x6143d94765905a 0x1e943dd882c8f13)) (q (w 0x86c03b484595c2 0xbc464a40778132 0x2f2c49b85e705ea 0x74c4a0489f8b16) (w 0x1d0c475886a9287 0x250c25b8af50bee 0x209441a486b9702 0x14442878195072e)))) (q (q (q (w 0x20921cbc8eb1196 0x7fc1cb88a107ce 0x176431585730b32 0x18e454f88cb0c06) (w 0x23ac5a788d3185a 0x24842718b01096e 0x1d143a1874d119a 0x127442f84b70bee)) (q (w 0x250c0498af510d6 0xcc421f43979702 0xbc461f432f865e 0x166658689408663) (w 0x1eb2435c7311365 0x2a1a4a1c8350f76 0x250c4138997896e 0xa7a4e1c7bb055e))) (q (q (w 0x6a416f89dd8396 0x3bc5a682790e1e 0x28a65f389bf01b6 0x2b8404982af1386) (w 0xe5c5c085f50c2e 0x2f5c250813e872f 0xe5c1dec3bd109a 0x2b843b2439794aa)) (q (w 0x16621cbc397102a 0x2cec21b45998632 0xebc0ae8c190bd2 0xebe17b84a101c2) (w 0x170620a81050b81 0x1d96150827f04e5 0x1dec3eb83110b32 0x61c26f83970f76))))) (q (q (q (q (w 0x14c08e459982fa 0x1241a489ae9387 0x2ad61d787c69467 0xd821f3c3e709c5) (w 0x1d9231ac6350456 0x17042bf4abb8622 0x19141cb4ac7915a 0x1664543439789be)) (q (w 0x250c1d787b90b33 0x24c157839715c2 0x39c2cc8cbc9593 0x2b844a186171592) (w 0xe5c1d78093055e 0x166457088268b33 0x232c41245998f76 0xf9c4ee8303153e))) (q (q (w 0x7fc38788eb1242 0xa4c06d87430e9a 0x2d342fb8735004e 0x2f9c3d489bf0f5a) (w 0x2b842fa86170b32 0xe5c04982af031e 0x2b844cb88348527 0xbd455d43e7872e)) (q (w 0x1f5c39ac5b70b33 0x20960c3817d0ef6 0x1b460c8bcd00c5 0x47400c8a210b26) (w 0x1ee433d84a102ba 0x2b841f388250662 0x12dc14988270206 0xa4c51487bb15c2)))) (q (q (q (w 0xabc25b85f50c2e 0x250a149cae10126 0xabc1cb82930a8e 0xc7a149cae10126) (w 0xc1c31d43979282 0x137607284dc87cf 0x9ac02f8087072d 0x1fac3c58311072f)) (q (w 0x137c3e6817d030e 0x250e611877e904b 0x1b8a2d5c35d0b55 0x5643368c0700e6) (w 0x38417b8c9302ba 0x1efa336c7dd0f7e 0xe5c39449978942 0xc444a680e501aa))) (q (q (w 0x61c21d87dd1286 0x250a1cbc4df02fa 0x19b40c187bf01c2 0x1d0a1cbc397132e) (w 0x19b614985f714c6 0x5840c98a9f152d 0x9ac0e181e103c6 0x1f243e6877300be)) (q (w 0x23ac085818f075e 0x19b455a818302fa 0x1d144668bbb02fa 0x1ca614985f70e86) (w 0x10ec0a3838d1049 0x17dc3a689211776 0x1eca3b9c66d0526 0x19b43b983af0722)))))) (q (q (q (q (q (w 0x24a2336c2930e52 0x17dc3a188d311d6 0x2eea336c66d0526 0x12dc149866d072e) (w 0x19863228660872f 0xc2336c2830061 0x10242904397872e 0x306c149440985e2)) (q (w 0x23841494397872e 0x1ca61858adc8a43 0x20141cb4773960a 0xa4c29088f50a42) (w 0xabc42282938876 0x1d21cbc293102a 0x17d43d288e1024a 0x58a03ac3970526))) (q (q (w 0xe5c03a810b05ca 0x58e2d5844480eb 0x1d2147c293051d 0x306c14740758282) (w 0x167c280407580ea 0xa4e0e18ada851f 0xc2172c6570d49 0x1794563439790be)) (q (w 0xf044d086651466 0x1c2438588d311d6 0xef43f684eb0e0a 0x150c455885917ae) (w 0x295403a84b707d2 0x228c1cb83af0f9e 0x22645c088b3103e 0x2a7a1cbc07510de)))) (q (q (q (w 0x234c47586b514ae 0x13ac1a083490e0a 0x1440c28b6f07be 0x145c3e787bb0f5e) (w 0x150c4558859096e 0x22cc1f4881f1146 0x21dec0751132 0x271c096812f06be)) (q (w 0x12dc209860b0d4e 0x4be56387ec8003 0xc7c122804f1561 0xc4454f812e848b) (w 0x28840f982450606 0x19940e48a331282 0x23ac1e085151342 0x1c24385869511a6))) (q (q (w 0x22ac42c87110e0a 0x1e32097c4b70a86 0x5f40c387ed0e6a 0x12dc1f4812f09d6) (w 0x22cc44c83af0f9e 0x228c41b81950062 0x207c2b083bd00ea 0xe5c322807510de)) (q (w 0x9164b88a96825f 0xe5e5ee84dd023d 0x19043678c210061 0x50409783af9262) (w 0x65c1a08806825f 0x17641c385130a1e 0x18ec54f86390b46 0xd145ce41978a76))))) (q (q (q (q (w 0x70c57043878a76 0xef645e82a51062 0x11321efc459062d 0x2f6c29944dd9556) (w 0x2b8429b8109108e 0xa0413f88310bee 0x140615185ef04f2 0x20642fb854b10d1)) (q (w 0x1da44b585010386 0x15a41de83030c6e 0x12bc31d43bd8aca 0x14061528c870606) (w 0x3182290c45f141d 0xd1443c45ab88be 0x2274434841716c6 0x233429b8ac51572))) (q (q (w 0x17fc2b2863b0ece 0x16ac14e830308be 0x12bc4c284508b57 0x1d9a2d5c45f0b56) (w 0x22bc2d585010cc6 0x15a42b1845f0a42 0xef445545018aca 0xab441843bd8a02)) (q (w 0x16ae1a28b628a03 0x21a22d4c5a9149d 0x1b6c3de88791736 0x16f463b893b113a) (w 0xab40a0883104f2 0x22bc54a88ab1762 0xab445e88308bcb 0x1d5447586370606)))) (q (q (q (w 0x16aa305c5650ad2 0x227429f85f7168e 0x50441885bd18ee 0x115443c8869055a) (w 0x1ea454a88ab0bca 0x20c22d5c887077a 0x2bc445582ad0b4e 0x1ea42d585a78282)) (q (w 0x21a22d5c887077a 0x31dc44e85f70a7e 0x186c16785010282 0x1d9c3b488d712d6) (w 0x22bc55e88ab1246 0x15942b485630b4e 0xb3c49745018f52 0x169c2a28b31114e))) (q (q (w 0x1da44b585f70282 0x22ac4348b4f0c16 0x12bc280845b09de 0x221c1de87a90b56) (w 0xbc45c288ae89df 0x23345a24501859e 0x18ec44e87670a86 0x22f444483030352)) (q (w 0x12fc2808a190326 0x206451a87e70302 0x9e42b288691836 0x15a620584528a03) (w 0x140644985010f51 0x13bc280809f1061 0x20c204fc887077a 0x290c45745a78f0a))))))) (q (q (q (q (q (q (w 0x60425f855710b6 0x158c2d383910fce 0x1b343c245a79156 0x179662d8bf68b57) (w 0x224c280809f0b4d 0x221c1de87a909de 0x13be16c89ea813f 0x1e82280c5491681)) (q (w 0xbd431845a7855a 0x40c41545918b22 0xab4446460b9052 0x169c305461b8f46) (w 0x1b922d3c10300ea 0x502331c0750206 0x1132323c64710a2 0x93c29a46a5899e))) (q (q (w 0x1504442424f8a06 0x171235ac813111a 0x14d22e2cb6d0206 0x18ea366c44b0bda) (w 0x211a367c4bb0b42 0x10c239ac2a304fe 0x30923dec9510922 0xa0405647c98be2)) (q (w 0xce422547e7883e 0x2c241994813866e 0x21da40cc27903ae 0x22b42cf819707a2) (w 0x233447583c116ae 0xfa427587070e0a 0x1b9c440893110fa 0x5f425c8879107e)))) (q (q (q (w 0xc0c40c8829032f 0x26ac2fa88fb0542 0x209623388750216 0x20964128aeb0fbd) (w 0x12fc50789b71101 0x21140a08874908b 0x1f044128aeb0fbe 0x2cb418181cb0dea)) (q (w 0x206441482a10546 0xa444888b34904b 0x2202422c61705b2 0x65443e8845141e) (w 0x17fc43b88110aa6 0x20644148ac51482 0x1f7c320895c908b 0x21460c3817d0f02))) (q (q (w 0x19045eb8ac70fbd 0xa4434682cf0002 0x42c43c883f032a 0x20442a488191052) (w 0x1c1c46687110cd6 0x1c141e088eb11a6 0x2144275870b0cca 0x1472000c3e9096e)) (q (w 0x21462f7868d8a9e 0x18f644080010c79 0x18f460288ed1909 0x20a42fd86b90b3e) (w 0x18f62f782751032 0x21f435580011101 0x214443b863d0aa6 0x23ec4d5826510ea))))) (q (q (q (q (w 0x9c422845f08ce 0x51c07b80110052 0x2bc40c810b0bea 0x6412828104ea) (w 0x2a2231ec9cd0ed9 0x183429a851306b6 0x232c2cf85a30bb2 0x1b3c5ab8639153e)) (q (w 0x20fc4d584b70c7a 0x218429b85ef0216 0x21f42ab8811032a 0xc0c4128a0f0aa6) (w 0x1f0437a81cb054a 0x21d440c88290002 0xa3c29a45139792 0x21f402980391306))) (q (q (w 0x1e044d08666851f 0x1d2438d835b0ed2 0x16bc4d585f90a6a 0x12fc14780470246) (w 0x14dc181810b07d2 0x21f443085571022 0xc443ef830f0aa6 0x21d2306c1cb054a)) (q (w 0x144c440860d157e 0x1bd4412827f0bde 0x23f2289c0010f82 0x2794298823f0c96) (w 0x20942f785130bf6 0x1f0437a81cb054a 0x192c37945138002 0x279422f83cf047e)))) (q (q (q (w 0x153c59b8ac517d6 0x72c152851310ee 0x17bc00087c10dea 0x1643c04001904a) (w 0x1a6a1e7c183023a 0x17044568245060e 0x1c1446688d311d6 0x20fc1e784eb0e0e)) (q (w 0x441f484b710f2 0x2f5c1078326879f 0x72c37283cf0fbe 0x144e51081ff054a) (w 0xf3c372828f0239 0xc0c14e83110fbe 0x42f782810a26 0x153c43b81950a6e))) (q (q (w 0x155c40888191052 0xfa408589ab096e 0x154c43e846710ea 0xa3e51081ff10c2) (w 0x1c6c14ec0630239 0x1f7c1e781970f82 0xa8c57583030396 0x7cc0ff828f0542)) (q (w 0x14dc0008a2103e2 0x654430855310fa 0x2064414854f10ee 0x42c4d585571022) (w 0x5720cbc46710ea 0x65c2fe428f9352 0x65c2fc811e832f 0x315c2e440018002)))))) (q (q (q (q (q (w 0x1b5c11f89e4832f 0x248a1e7c1f10392 0x15d447588770b72 0xfa464f88db0e0a) (w 0x42c2fa85ff11f6 0x119e30284b70002 0x42338a431101 0x21d2233c0011416)) (q (w 0x119e00084670dda 0x119c43e80010ca9 0x119e32589da8003 0x201a289c9a90645) (w 0x1aac44045b9975e 0x137c23584f315e6 0x21d2279c0010876 0x21d2306c4f301e6))) (q (q (w 0x183440884f30d52 0x183600f894689e7 0x7a43f8805d0a65 0x21d231ecc550386) (w 0xb7a32ac10300ea 0x199e13c85bd0c86 0x209c4048a850ff1 0x182a355c8291412)) (q (w 0xeca36bc82b00ea 0x25441ab46ed8b16 0x15ae05c856a8de7 0x3a37ac411084d) (w 0x1a3c213471b85b2 0x1fc656689228d1f 0x9523fcc3870fa5 0xfa43fc425585ca)))) (q (q (q (w 0x1fe65d284e285cb 0x1d2c0c886650405 0x6462a285f70e86 0x80e19f857b118d) (w 0x2122408c2af0db9 0x121427b48198bb2 0x155c29944f7899a 0x18ec2cf8c78904b)) (q (w 0x113a422c3370676 0x114a424c339066e 0x1b8a428c339066e 0x117c5b3895717ea) (w 0xe0c1c7838908ba 0xcdc2298849095e 0x20444ab485f8672 0x217c387854f0aa2))) (q (q (w 0x14b411d85ae9023 0xabc4ab423b8a62 0x70c36e885f0e1e 0x231e22b84349127) (w 0x238613c83f1052d 0x83430a86410641 0x2dfc2f982c1052a 0x1c52476c27907e2)) (q (w 0x70c44988ed0f0a 0xc0c1c783390392 0x8ec408885f0e1e 0x16c419d83370712) (w 0x217c3c2870e9023 0x23b615689569127 0x217c3878893104a 0x217c56d871490bf))))) (q (q (q (q (w 0x26a2408c3031022 0x4343c2485f810a 0x28d438a86ad1942 0x12bc26d870f0dca) (w 0x113c229845f08ae 0x204419c833709be 0x4361c1838f0712 0xe240868a9516cd)) (q (w 0x1e6a086c383071e 0x16c429b8539133a 0x214625788509127 0xe241c1889315aa) (w 0x255c19d838f066a 0x191c40886ff021a 0x18e430189d69127 0x244640883390676))) (q (q (w 0x244425f8a350fb5 0xe0c1c4889316ce 0x14dc11d4893871e 0xe2419b833b0b62) (w 0x4344ab85f71223 0x224e449876912d6 0x24a625f8181150d 0x12bc2fb89011089)) (q (w 0x224c38a8ae108a6 0x204408689571222 0x1bba086c339066e 0x20462138a2d1032) (w 0x1b7240cc5570475 0x6c2422c82501e6 0x28fc0fb8b17049e 0x32845cf892d05ce)))) (q (q (q (w 0x153c11d41b184f2 0x2bac3ed41f7825e 0x1c4434081190202 0x12ac21b89e9015e) (w 0x6c40a3818503ee 0xcdc19d85b104f2 0x1c3c41286dd00a2 0x1b8c19a833918ca)) (q (w 0x21145b3810d16da 0x6c61c783830712 0x15cc2ba8ae50f35 0x18542a782c283ef) (w 0x16c413c85f30476 0x209419c83370676 0xe3c08681b10b8a 0x2a6a0d8c3890706))) (q (q (w 0x93e5f7851f042a 0xb0e1f48387130d 0x2672173c8190db9 0x83457e43878a9e) (w 0xcec2d88386841b 0x4345b68103066a 0xe1e1c783830712 0x1bfc1c38c390dc1)) (q (w 0xe240868b6d0206 0x6c438a838f0706 0xcec2d882e70dc6 0xc20d8c389066e) (w 0x7dc46d42e78fb2 0x153c09786ff0c0a 0xcec2d884b70476 0x6c43728337066a)))))))) (q (q (q (q (q (q (q (w 0xfa40868b6d104a 0xe0c1c4884516ce 0x23b40d8c6e3071e 0xc5440341f78e1e) (w 0x31a439186e0870f 0x1d1446b83350c0a 0x2db433186ff17a6 0xe3c1c18389021a)) (q (w 0x1c5437181b112ae 0x255c15786dd03ee 0x15820fbc70f0362 0x10de29a852d0386) (w 0xe2408684c716d9 0x6c44ab838f0706 0x118c21844c78dc6 0x7dc19c84c716ce))) (q (q (w 0x1b8c2a2803b0dca 0x4345b681b112ae 0xcd41c783830712 0x125438d861c8ac3) (w 0x118c57687150ac2 0xce419a84c716ce 0x235c2a2803b0dca 0x198c37f8bd30e8a)) (q (w 0xe0c1c4810d16da 0x1b8c0d88957071e 0x198c37f860503ee 0x4345b681b112ae) (w 0x4361c783890706 0x256a0d8c5491165 0x2cfa0fbc5db0bb2 0x186219cc74511ae)))) (q (q (q (w 0x38c38144c783ee 0x14c381456181a6 0x174381466380b2 0x178c53c46dd80ae) (w 0x177633482910bba 0x10922a0c5410bed 0x22648c88cd0112 0x2522d4c3630b51)) (q (w 0x2922334c09d0796 0x96c4d4471b8c96 0x1f6626a8c448f37 0x12d625a83dd13c1) (w 0x231a40cc417118d 0xae20b802b004e 0x2096444827f03f9 0x70c0fe82c7054d))) (q (q (w 0xa9e5b5828114be 0x113c23a83cd12a1 0x1a163c4170df6 0x32c21e6c49f091a) (w 0x11e40a248458922 0x1ff60c387fc9127 0x1a32463c4cd1889 0x9b40f2468d8a06)) (q (w 0x231646281ae91db 0x12aa480c0570281 0x2e0a488c3810716 0xe7c33c4931896e) (w 0x22a4a1c475078e 0x7dc1df42418482 0x256e1408ab8928f 0x292a4aec23f03f9))))) (q (q (q (q (w 0x10ec30580310a9e 0xb9c1d749719072 0x20e421d860b12e2 0xf3c47e89e485cf) (w 0x25c62f78b2c875f 0x155c0e183af1955 0x15b62b688389307 0x23962d888e51071)) (q (w 0xfa44da8ba91411 0x20e447288350a92 0x15b4404882700a2 0x20a24c2c7b9030a) (w 0x20ac41c8985087a 0x14843cc498585ce 0xb9c4158839130a 0x20d42a48994930b))) (q (q (w 0x2ecc0404987905e 0x105c250843117ee 0x13ea4cac64108ae 0x246438589e90226) (w 0x1444d786d3148a 0x15243208bbf0f32 0x15b440488e5106a 0x20ac4c289951052)) (q (w 0x20bc41c882705ce 0x26544148a0907a2 0xb9c415883907a2 0x2f443bd4997930a) (w 0x140431582530c22 0x27bc4c387390ae6 0x20a43558a090da6 0x26140a38331132a)))) (q (q (q (w 0x20e43208bbf0f32 0x15b440482e71056 0x209c472883507d2 0x190459b89970b3e) (w 0x12fc3eb42e79072 0xfcc1fc86788663 0x20b457888388adb 0x18fc305461185ce)) (q (w 0xb9c41688390c22 0x175410e895c85cf 0x5022eac2bf0bae 0x1d9c31b45d78d52) (w 0xc9c16783030c26 0x15a2305c6050652 0x15d416183bf06b6 0x14741d3860c8ad3))) (q (q (w 0xac21d3c1a50a36 0xd541ca86a30d6e 0x73441888230a32 0x20b425984bb0aba) (w 0x245a158c8370bae 0x1dec3dc89fd0432 0x13b455481850226 0x15cc30c875f1242)) (q (w 0x17fc22f87990562 0x18142b4882f0aba 0x20ac25f87d71052 0x20d41f484af096e) (w 0xb9c2eb882d10a6 0x157428183a7106e 0x185c4148569105e 0x214c41a82e70c0a)))))) (q (q (q (q (q (w 0x20b425b882b095e 0x2902089c8370bae 0x12dc415811308ae 0x44e41b85d7105a) (w 0xb9427189a5105d 0xac61f482e70c0a 0x23ac39183c3105d 0x327c383870511ae)) (q (w 0x20ac1cac2e70c0a 0x155c158882914ca 0x20b442988350226 0x23c2089c8370bae) (w 0x152446481f7039e 0x182a1e1c57507d2 0xc9a2abc2df04d2 0x282441a85570b8e))) (q (q (w 0x155e282859f0786 0x154c41a83e905c1 0x20ac642876b0cca 0x20b42ab882908ae) (w 0x14dc2cf82e70bae 0xb8459b882e85c3 0xb8640485fb0bfa 0x20bc1e182b51069)) (q (w 0xb9c538882907a2 0xb8440485d7105a 0xad41ca883485c3 0x20b4170882b096e) (w 0xe5441642b58bae 0xad432588350bae 0xe561b38b4285c3 0x115c5628a2311b5)))) (q (q (q (w 0xb8441582b11052 0x20d41f482e70c0a 0x175c41682b50c96 0x12bc1888a148563) (w 0x12dc41584bf0fae 0x44c2eb882d0562 0x10345d34113906e 0x44e08988268563)) (q (w 0x137215ac9b909c5 0x12bc25f87d70622 0xf462ef8a9885c3 0x15d429d89f70e46) (w 0x248a26ec82f1412 0x1e6c42645538b3e 0x120430a45578e66 0xcaa164c2c90be6))) (q (q (w 0x19e212ec25d1282 0x11ec2f9432b8f7a 0x10d2053c0a7089a 0x105c0538433058e) (w 0x163456c40a78a06 0x1af415342c792a2 0xa9e084836b0e2a 0x20d42a588090a6e)) (q (w 0x20f428188270a8a 0x29e00280a686d7 0x30dc23dc2af1011 0x10d407280270f32) (w 0x29c1ca871506a6 0x2e6438a4481882e 0x35415787988abb 0x154401388090aba))))) (q (q (q (q (w 0x10c41d585190a3e 0x120433c8951184a 0x105c60e8503082e 0x9c22c84b0804f) (w 0x1534153402792de 0x9e23d8503004e 0x20a2120c3d70481 0x1174231882b0076)) (q (w 0x20d40508190854f 0x146433b85cd019e 0xd1c5048b8d1716 0x109c4fb833d067e) (w 0x20a44138147084a 0x102c2f684170156 0x5c40bb8453058a 0xf6c41888230216))) (q (q (w 0xf2c1e283b11286 0x28625f87d70966 0x2ae4168aad0f31 0x28242c982370a69) (w 0x17dc3a28919084a 0x20a441388350a8a 0x102c2f6862b0ace 0x114c0a782c50bd2)) (q (w 0xf244a1817102ee 0x2f4a067c3cb078a 0xfdc384883512d6 0x60c25f877b09c6) (w 0xf6c25380cf0fae 0x209c1c5882d073e 0x105c22c844a819f 0x250c05580cf029f)))) (q (q (q (w 0x293c41e40ab878a 0xb3420340cf8a6e 0x189c32280a117ce 0x248427180ab0c4a) (w 0x12b43a2874d1232 0x185c2fa83db0bee 0xf2426f83c5019e 0x13c422840a18dae)) (q (w 0x250c050882d0157 0x2aa050c6d7078a 0x2ae36b83c51286 0x33c1ed84bf17e5) (w 0xf24055882d078a 0x33e20b84528157 0x28605580a10fad 0x121c1cf8b810801))) (q (q (w 0x11bc62240a18142 0x109c206882b0157 0xe7c25285f51286 0xf6c27687071232) (w 0x646050882d1052 0xe7c25289430155 0x230a055c5f50142 0x43c055882b096e)) (q (w 0x13b438288d30322 0x1e64414882d07b6 0xc7c42f81748157 0x17d45f3826b0622) (w 0x6243bd81810fae 0x129423c80ab0f32 0x2844a184a9073e 0xcc40540ab905a))))))) (q (q (q (q (q (q (w 0x109421f88c3002e 0x1c1448c88d3084e 0x103425b84e30e0e 0x2b8c62a8532802f) (w 0x209c1b3854b1012 0xf6c00b882b08a6 0x51c41685371286 0x129423b80ab0216)) (q (w 0x20a405084a9073e 0x202412c8834802f 0x2ae413854b0a8a 0xc9c15f87e90601) (w 0x20241368329186a 0x20d4622856c82eb 0x13c405588270a8a 0x294200bc943002e))) (q (q (w 0x2ae00b84850ada 0x12dc271899b0e09 0xf6c413854b1012 0x20ac055882d0a6e) (w 0x326200bc01706d6 0x2ae2fb874d1242 0x2e5c1c580cf0949 0x2841cf89430802)) (q (w 0x20bc2a88be6819f 0xf241e286df0a5a 0x107420b86791052 0x13c4226840b0bda) (w 0x17d41cf8943019e 0x28441c8835002e 0xc440bb40cf904e 0x250c24286790796)))) (q (q (q (w 0x20ac01d8829073e 0x20b20c8c017019e 0x1d344908191193e 0x5c067882b0bee) (w 0x20ba067c827106a 0x20ac2528bfb004e 0x604159838b09da 0xe7c1ed882d0802)) (q (w 0x1e640508835002e 0x2f9a013c0cf0fae 0x6462fa86cd0386 0x2ec0588aa3105d) (w 0x27bc08c84c314d6 0x5043dc868111a6 0x12543a787430e9a 0xec08088290bee))) (q (q (w 0x1340bf81911056 0xf241e283f50ef6 0xf6c41888230762 0x209c3cc80171286) (w 0x9c27880cf0fae 0x9ac29283288163 0x2c420282af1012 0xe7c3cc802709ea)) (q (w 0x9e0508839002e 0x20a401d844d1055 0x250c33c848508ee 0x2c62788017073e) (w 0x182412582510b71 0x1c8c2e185d90c0e 0x1d1446b88cd0aea 0x20ba05dc74b0cca))))) (q (q (q (q (w 0x20c441180bb14d6 0x1dec1e483b107b6 0x2c40a085f707ea 0x28441c8835002e) (w 0x53c41540b1904e 0x20b464f88268177 0x2c42fb874d1242 0x129405d8835002e)) (q (w 0x2c42008b970716 0x9c050839f1286 0x28240ba8798804f 0xde41b8804d009e) (w 0x17dc1ad874d13de 0x20a401d882b0896 0x1dec242848908ee 0x13c41ff856d104e))) (q (q (w 0xe7c4a183db09ea 0x2c601380170142 0x55406880dd071d 0x114c0b883670122) (w 0x248427184bf0fae 0x1b542fb82cf0e9a 0x11dc226846f08f2 0x250c41c8017105a)) (q (w 0xe2c20185f507b6 0x284254839f094a 0x116422640918162 0x12343dc81850f32) (w 0x6243cc40a1882e 0xf141ec814f0ef6 0x12fc3eb80a10cf2 0x12b43a6892109c6)))) (q (q (q (w 0xe7c4a183db0bee 0x2c44168027002e 0x2ac41540278122 0x20b400b83db004e) (w 0x1a3a00bc1130162 0xfbc274402792da 0x135426b86788123 0x2ae322825c8143)) (q (w 0x1de12d808500ed 0x2c625f818109d5 0x317205dc5f108a5 0x15342d440cf8702) (w 0x12ec1ee84e2829f 0x16c4411858702e3 0x114a0bac617104e 0xdc4257817f86b6))) (q (q (w 0xd2c5b0840b09c6 0x31ac287820902ea 0x24844f788cd0dae 0x1d1448c8b710e9a) (w 0x20dc413853f0bee 0x18e20bac61705ce 0x177c4fb41898c6a 0x1d1448c8a0902ea)) (q (w 0x209c417853f0bee 0x5d630b82e7106e 0x248a0c8c53f1775 0x235c47586190936) (w 0x1b543a28743056e 0x82630285f715aa 0x23042cf83031901 0x8de38288eb1246)))))) (q (q (q (q (q (w 0x42628185510211 0x2b52125cc9f1069 0x94608982a50606 0x2a1c25f894d0fad) (w 0x96e0898827106a 0x1eaa0dcc6450371 0x17243b9425d881a 0x193c2e942b38a06)) (q (w 0x39422442c584e2 0xc0607287f6859b 0xc0438a80d516ed 0x133419586790922) (w 0x116420b81f9099e 0x76c38a432b9202 0xb3426b823d078b 0x11643eb84170c66))) (q (q (w 0x105c050844c8793 0x29b404c43f588b2 0x2b441a813d02da 0x248c27187c90b6a) (w 0x1bec38a84af01aa 0x1ff43bd805300b2 0xfd424f83ad0f72 0x235c475892113aa)) (q (w 0x17dc3a287430e9a 0x1f5c00b836b082e 0x5e1e4883908b2 0x2d0a056c4590789) (w 0x5b622c813d8072 0x11341ad84af134d 0xfac0c183c5889e 0x5b405680590ef6)))) (q (q (q (w 0x10c22c8417104e 0xcac41640ad86d6 0xe422740ad815a 0xc044a480d50e2a) (w 0xcac4168827002e 0x5e22c8417015a 0x206461284750de5 0xe438a80d51722)) (q (w 0x307c166844f183a 0x116420b8017106e 0x2b6138809c802f 0x5e22c80170245) (w 0x1d62089c5f50225 0x33c1ab416d81d6 0x1a9464e882c859b 0x105c05086790fae))) (q (q (w 0x1e6423a84af06d6 0x2860898837002e 0x20b43dc81851775 0x1e640508491093e) (w 0x44c41b836b002e 0x266420b8433095e 0x8260c282088143 0x1d3449085cb09cd)) (q (w 0x20b43dc81850bee 0x1e6420b8491093e 0x44c41b836b002e 0x248410484e68603) (w 0xc22104c5f70e9a 0x18e4491822b13a2 0xcae35186c70c0a 0xd5e1bb835b1541))))) (q (q (q (q (w 0x1ac43bd437793de 0x10c0288809009a 0xe741d480f106ee 0x1e640a3833d0052) (w 0x20dc1b580170862 0x105c18080a10226 0x20dc1b5882715ce 0x2e640b643018226)) (q (w 0x28420b83010f72 0xdde19c85f68603 0x19e431989710649 0x51c1048839183a) (w 0xc041b584171062 0x44c41b82e117ce 0x96a192c0170f32 0x1f5c41c8b810302))) (q (q (w 0x5b40e0894d04a2 0x2f9c17083250f72 0x5c3cc80a106d6 0x19e2050c113106e) (w 0x20b456f84cd099e 0x20e2050c3010142 0x20d44188b810412 0x2ee4058416d87d2)) (q (w 0x12fc1b5882702da 0x115c41b8455105a 0x1f5c00b87990142 0x115c00b8be70722) (w 0x26a418f40a18142 0x9461ee84bc82db 0x10ca12dc60509dd 0xea41aa42e191fe)))) (q (q (q (w 0x83c1194025804a 0x3fc32d420f857e 0x43438040fb81f6 0x8ce1b3883281ff) (w 0x16ba180c3d30eed 0x2892192c6150716 0xdae39882df07e2 0x3a407f4391917a)) (q (w 0x40c3d1439d81ae 0x6c443743a98f42 0x20da0d8c9f3103e 0xec41542a7854e) (w 0x22321e4c829106e 0x1ee21fac87f0206 0x100e414879914de 0x255a202c27f11d1))) (q (q (w 0x11fa203c0d501ca 0xe1426c4425856e 0x1e5437643858702 0x432219c58b15b2) (w 0xa6c0d6829704fa 0x11263238838887f 0x113e460822b1245 0x50a228c4d115bd)) (q (w 0xbb4321414383e6 0xa9e55f82a688df 0x1cda23bc4a30b29 0x14e42fb44798a7e) (w 0x83e10785d488f7 0xd92212c5630849 0x191444f43658aca 0x12062a18a3288ff))))))))) (q (q (q (q (q (q (q (q (w 0x12d2242c43b0b4d 0xd14044435d86ba 0x105619784148113 0x17020dfc1f1037d) (w 0x5ec0334487865e 0x58e197816280cf 0xcaa0bdc5490afd 0x2d14122432b969e)) (q (w 0x18143868a6e848b 0xb7c4238c7c865f 0x12260e182930616 0xec0a084958a6e) (w 0x276416c870c8937 0xab43d887910c0a 0x3243a887d6894f 0x1ba416788d311d6))) (q (q (w 0x20e43dc8403065e 0x108c05984a70f32 0x50424d840d0206 0x324327896e8193) (w 0x3260a08a6b0b3e 0xab42538caf12bd 0x103408180c9107a 0x18f2064c49b0076)) (q (w 0xfcc0df81fd042a 0xc9c194820f057e 0x14dc402864f04da 0x28dc3f441bf8282) (w 0x83c1fc82df033e 0x193c13683270652 0x70c1598670841f 0x6fc0a085370a06)))) (q (q (q (w 0x32601d843b0192 0x68c13d8a1f11d9 0x22d20dfc5030472 0x1faa11cc8710a8a) (w 0x3fa159c7dd0a8a 0x68c53342bf800e 0x2082197c50318d2 0x209a1f9c8710a96)) (q (w 0xe4440444038722 0x62224dc4030a96 0x22c4396837f0982 0x12a61f184ec894f) (w 0x8ac2da83b706c9 0xede56a892309c6 0x7f21dcc3b90d21 0x12c62f7827f0d7e))) (q (q (w 0xd92175c2eb1831 0x1b041bf44b5856e 0x134657288a4897b 0x208226acaeb0fdd) (w 0x116c520426584ca 0x996079882104ca 0x116e48c88cd0931 0x135224cc3690475)) (q (w 0x211c0f244d98202 0x22da274c1a304f6 0x20e2277c2650192 0xabc1568093092a) (w 0x21c224ac8b70076 0x24643838c9906da 0x272c61380af084e 0xec20684230876))))) (q (q (q (q (w 0x226c24a87b1116e 0x2ef421344f189de 0x10ec27886f71232 0x1ec4277840d0846) (w 0x34c37f4495892a 0x260450044f181c6 0x22d438d88a489eb 0x125443885490a86)) (q (w 0xfa448f450f9042 0x14ce05784268a33 0x22d427583e910e1 0x226c46188d30e0a) (w 0x60426a455d89de 0xb9c13c84d90aba 0x13bc44d84b7092a 0x1bfa154c8210552))) (q (q (w 0x21e0e3808700b2 0x24643838c9f10e1 0x21c4d487d113b2 0x10ec18882a504e6) (w 0xa04277889b081a 0x1ae2043c27f1506 0xf3c0e580470b5e 0x1bfc02981230bf2)) (q (w 0x213c3e8855714b2 0x17bc14080870fde 0x22d425b8495081a 0x1342023c4ef1136) (w 0xeac4388519074a 0x5540ae813b094a 0xbcc58e86ff01a2 0x213c3e88a5900da)))) (q (q (q (w 0x222415187ef04ce 0x1034211804715d6 0x226c45a84b7092a 0x34414e404789de) (w 0x247c4524087800a 0x7c00e88710d1a 0x125420680dd023a 0x4ee277889b096e)) (q (w 0x2dba043c0870dfd 0x22543f787470306 0x72c15283030622 0x143c4108871009e) (w 0x226c1f784b7092a 0x4ec04341c789de 0x13bc44d878f07de 0x21c49587d0810f))) (q (q (w 0x1e3c38c83ef038e 0x226c45a8821008e 0x2464299404789de 0x5f4273870703ae) (w 0x23443e88aeb0fde 0x125420682e704f2 0x11c277889b096e 0x125457482a90f62)) (q (w 0x11c3498494808f 0x16402986fe808f 0x208415787b0810f 0x71e0a0889a8277) (w 0x245214ec0e703ad 0xaa613c80e301a6 0x14dc11c81bf1081 0x103c20881d88473)))))) (q (q (q (q (q (w 0x14cc216817105cf 0x1d143a689191242 0x226c45b82390bee 0xb4091845d08be) (w 0x38c0698a4d0dfe 0x22bc43881d7015e 0xa744408047111e 0x10b417384268473)) (q (w 0xa6c0d4830c85cf 0x12bc5be8b4902ee 0x12b42718747030e 0xd43c78a7d0e42) (w 0xb9c057811d010e 0x24644f7892102e2 0x22bc2fb87450e9a 0x2411c83f31042))) (q (q (w 0xa744408871005a 0x75a0e3c239038e 0x1d1a0e3c1c709e2 0x29f425787f9158a) (w 0x2bc2788053047a 0x99444d811f0246 0x223c0e388b708be 0x71e14e8881008e)) (q (w 0x108c085814108d5 0x283c4464239839a 0x8f64478239055e 0x17f432583c31115) (w 0xabc0a0888d1106 0x8e611e81cd0472 0x91211ec1c30ee5 0x1c1c38288cd11d6)))) (q (q (q (w 0x1504404429d90ba 0x160c10289888757 0x113a102c8d7119a 0xd6c21b43c3896e) (w 0x744288837909fe 0x16ec2e1859f039e 0x1d2c46689ef0cca 0xfa41d587450e9a)) (q (w 0x14f42d88505104e 0x20dc0e68141105a 0x13ea0e7c5750226 0x26bc021811d015e) (w 0x1d143a58a451232 0x209c41483450bee 0x73c41c86d70142 0x20b4089883717ce))) (q (q (w 0x28629e81cd0282 0x2cfa0e7c3510871 0x20bc30284dd13f6 0xd46050883483a3) (w 0xeae1c0838b0949 0x19c21d3c3a70e29 0x14dc62f894b0bde 0x20dc21d85f717ce)) (q (w 0x8dc5f343f38226 0x20c410484e70a6e 0x20dc08580311072 0xfca11bc4b70226) (w 0x109430e43f38622 0x2304212c60513aa 0x1d0c46b88eb0786 0x6043eb83f30e8a))))) (q (q (q (q (w 0x20e425b8237030a 0x118211bc10b0062 0xfce41688350876 0x10ec47a8339105d) (w 0x20e45e983398b62 0x8dc1f9810b0062 0x20b40a08113106e 0x20da018c827046e)) (q (w 0x20b4224811306ee 0x8de08988371252 0x4243238c4f074d 0x8dc41785030aa2) (w 0x20d40e18929105a 0xc44158a51104e 0x70c4e48113106e 0x1c541b383928213))) (q (q (w 0x70c1368c4f17b6 0xc441581090aaa 0xc6089810b17ce 0x426417817506a1) (w 0x1c9c55d83310311 0x5c4390869d0ef6 0x20c44138a090ae2 0x2ed430280a11046)) (q (w 0x1d0c47587451232 0x15043a6892113de 0x20e436a82cf105e 0x2c4435788290212) (w 0x4260e68113106e 0x2aec0d5821d0a35 0x72c60888510a4e 0xa940bb828108a6)))) (q (q (q (w 0x1f5c1888aeb1556 0x7c428184af097e 0x154c41c42379442 0x163c1348b810ba2) (w 0xf6c1f488350a9a 0x2484510823709c6 0xf243a1874d11d6 0x424413849b0bee)) (q (w 0x44c41b86af039a 0x147c2c7824a8213 0x1c541a981ab104e 0xc0c52f82a50396) (w 0x20ac25b88c110f6 0x5c36b88390d5e 0x44c41b80310f32 0x20da0d5c1090a06))) (q (q (w 0x6aa11bc1130936 0x1d0c3a688eb1242 0x20dc0e682370bee 0x27441b241ab8226) (w 0xf0c41381710daa 0x1d344758921190a 0x2c4405085410e86 0x28840ff81ab105e)) (q (w 0x1abc41584b7039a 0x42400b86d71072 0xc43cc8113106e 0xa9418188c08143) (w 0x74407e4109896e 0x18dc2cf8a6b13ca 0x20a415288270606 0x23ac084882b002e))))))) (q (q (q (q (q (q (w 0x1e6430285f70e86 0x28440481c30062 0x12c207ec113106e 0x20a42aa8175079e) (w 0x20dc36b8b2d002e 0x202401887990226 0xc0422941098142 0x20bc508835b086e)) (q (w 0x42441a857707d2 0x17dc2f7874d13de 0x20a459682a512e6 0x20e436b8827002e) (w 0x1e64089883701fa 0x28440481c30062 0x17400d8120802f 0x2f6439a83670e2a))) (q (q (w 0x28440481c318aa 0x1e6400b882d054e 0xce42fb40178062 0x2844048259106a) (w 0x5c36b88391056 0x20f200bc113106e 0x2cb41e78a510962 0x28440480170a6e)) (q (w 0x186200bc113106e 0x325a018c4e30732 0x1e0c61380d30cc6 0x139c0c281870f46) (w 0x1f0c21185f51242 0xb0453640a19106 0x3f613682f10156 0xca2084c93714e9)))) (q (q (q (w 0x3f6178864501fa 0x31242ce823f064d 0x1672089c26d0abe 0x5d6176826d0b12) (w 0x1fec23180f90db9 0x2e6c43980e7024a 0x218c0ba855b110a 0x44c4468327047e)) (q (w 0x71c49783f105da 0x218a089c26d01fa 0x21cc325888d1736 0x193c07e81c7024a) (w 0x1b740f641138226 0x221462681a30ab6 0x5a089c26d0226 0x9ec00b417587e2))) (q (q (w 0x74617880168357 0x4ea11bc0db16b5 0x72c11b413b838e 0x19f211bc73111c2) (w 0x21c4028811903c2 0x8d451f84b7015e 0x136444d8185046e 0x208409d88b704ca)) (q (w 0x1f4413c81c70f62 0x9e455c413b96ea 0x223c22b8a65082e 0xabc45b413b8276) (w 0x71c3d888210276 0x8de22a84f68277 0x3fa125c3131351 0x12440e7427b9732))))) (q (q (q (q (w 0x2bc0eb8932854f 0x842160c46711f2 0x301400b42118c96 0x109c4b4875f0422) (w 0x103423387bf0582 0x2564081804710da 0x21b457988f90bea 0x277c06980fe8423)) (q (w 0x223c02388808583 0xcc63c287ac8627 0xce607580d901fd 0xac21a8c6050d11) (w 0xcc5064399896e 0xbfc16b82d30456 0x2cbc48380b9019a 0xe644e386051262))) (q (q (w 0x21f21d3c40d096e 0x1bf21e4c0750206 0x19d427443f39802 0x119e14080fe8893) (w 0x122629b848915e9 0x22d2233c4670541 0xab400b43c98792 0x5cc1ea816e892b)) (q (w 0xa9427a882482e7 0x1e4224dc2df117a 0x3243e044d185b2 0x25ec0a044d58f86) (w 0x23b410a82de89b3 0x155440d81c3064e 0x118443644dd84da 0x211411b87f488c3)))) (q (q (q (w 0x193c2308455155e 0x199c190446190da 0x50413684950b7a 0x1256436864f0f3e) (w 0x87462783f905f1 0x126c42487f504d2 0x2abc5538ac3118e 0x1254657845d16ba)) (q (w 0x118443080c910c6 0xbe643686470c9e 0x5c57085550c79 0x9a419482ed042a) (w 0xc0c5ac87dc87f3 0x100c45e8a35102e 0xcda201cae1002e 0x8f41c9893900ba))) (q (q (w 0x21c42018c550aaa 0x8f651083f90c8a 0x23ac25f89d1076d 0x82c3a689210e86) (w 0x17dc3a288d713aa 0xc44134831e8417 0x8f443242699442 0x201a11ec86d05f2)) (q (w 0x2dd400b439398a2 0x6041818ad087f3 0x100e18887dd097e 0xab43018b1f002d) (w 0x100c438864505fe 0xc3c3ee8181097e 0x100e181830b0622 0x191420482f10211)))))) (q (q (q (q (q (w 0xbc614083588213 0x203a1acc23d0a0d 0xd6400b8293055e 0x219411e879f0806) (w 0x31da11ec2f910da 0x306c09d42938892 0x71c3d8413b8626 0x24841db89d486b3)) (q (w 0x1d0c3a688d711d6 0x17dc16d82d50e8a 0x69c63f42d58daa 0x2b544e986d4834f) (w 0x1a5c3618308876f 0x246c20688848613 0x16ba201c3e905ca 0xd3c2cd44098c96))) (q (q (w 0x153c281868d0a36 0xf5c45f434f835e 0x11260f88bad0b5e 0x17fc525845f0625) (w 0x2dac2588b2c892b 0x1e8224dc5030a9e 0x12543d844b18002 0x140c1928a5e892b)) (q (w 0xe441a781f303e2 0x13be2cd8c94869f 0x153c0e183af11a9 0xebe29583ae89e3) (w 0x13d6140841f17bd 0x153c281823316a6 0x141e3c2801689ef 0xd3c1c4450f8722)))) (q (q (q (w 0x23f41c08beb137a 0x19042a785030812 0x24241b4434f966e 0x16b411f8a8d0a33) (w 0x2b1422b834f0392 0x15cc25f88da847f 0x146c3c9860507d2 0x13dc57587ad0f3e)) (q (w 0xc944ce8495088e 0x10241c084ef03e6 0x1ae458b839109e2 0x2cdc320854f0a06) (w 0x10840028c40869f 0x7cc19285f3069e 0x10241c0838b09de 0x13c411f8391162e))) (q (q (w 0x2cdc32085030d72 0xc24c43258a9e 0x267410c81af0702 0x153c2818ae50d1a) (w 0xa400f811c835f 0xe041e785ae803f 0x11ac0d7801f1882 0x8fc56284df0722)) (q (w 0x190428186b909e2 0x2ea00fc54f166e 0x7c1d7823b07a6 0x1c6c278850f064a) (w 0x7e2a785030d72 0x16b432f84a5051d 0xa601283810716 0xa43bb85190475))))) (q (q (q (q (w 0x190438d854f0a06 0x572014cb370c9a 0x72c63783690756 0x148c297852d1352) (w 0x9439f87c50052 0x117c00081af1106 0x153c28187a51496 0x2b1438d8391002e)) (q (w 0x23dc32686050c82 0xe4400b8785166e 0x2ee132889a8053 0x13c200fc01f0051) (w 0x139a00fc01f0936 0x27b4222402996e6 0x8ee4fd84c6835f 0x8fe2ba853b128d))) (q (q (w 0xb9411f835b06f9 0x102c22542658586 0xb9411f835b095e 0x260c0a0428f8586) (w 0x2ddc06a88488587 0x39440c4325882e 0x7c5cc83251852 0x432192c41708ca)) (q (w 0x38c069834f9612 0x2b04215436984f2 0x2fe21bec1950e7a 0x75a11dc5750476) (w 0x9e458482c101c6 0x1ab443e41d78f5a 0xe7407f87cd01b6 0x2a7445e8b090606)))) (q (q (q (w 0x1fac25f88e107e2 0x225c4f1827915d6 0x21f20ebc1d704f2 0x141a1d7c103025e) (w 0x7c4c182c303ae 0x1b9c18b87cc879f 0x102657587eb08ca 0x215420483a710f9)) (q (w 0x2302204c897114e 0x1bdc3b388c302c2 0xc5a0b0c4b90112 0x1f340b080011362) (w 0x150c3f5840902fa 0x65444b886d15d6 0x207445081d7002e 0xf3c3d683af116a))) (q (q (w 0x600f89830586 0x2dda0b0c465072d 0xe5e2f880e10b7e 0x96c0c381610f15) (w 0x1eb44d883970f9a 0x22d421184b70f0a 0x1a842534161875e 0x160430e82d3089e)) (q (w 0x31ac39e85d90b06 0x25a45c78ac10ebe 0x27dc36987670dde 0x12dc2a183450112) (w 0x654453885510da 0x40b0887d081a 0x225c45083af116a 0xb0c0eb8017103a)))))))) (q (q (q (q (q (q (w 0x9ea000c01f1306 0xc94198416192b6 0x260c16181d7002e 0xcc6000888b003e) (w 0x1b4c021835701fd 0x224561812316ba 0x1f541a287ad08be 0x21b42a1833110fa)) (q (w 0x5c0ca80011116 0x7c45082c303ae 0x318a000c983103a 0x24a0ebc2a50be2) (w 0x29462743319306 0x72c4b940a59542 0x294561827b021a 0x1ec21abc001014b))) (q (q (w 0xe5e3d3828f141e 0x307c60e85e502c1 0x12c21d7c41714ca 0xd5c3cf83af072e) (w 0x57c00082c3003e 0xc0c465891e86af 0x1c1454188eb0642 0x12fc5b784eb0096)) (q (w 0x288411681f305ea 0x258c3cf83450c82 0x1e9c21d89ab0662 0x117c3cf83e9003e) (w 0x1ec2025c00106ae 0x1e9c3cf804b04ca 0x7c1ab845f1356 0xf42025c43b0002)))) (q (q (q (w 0x1e7c263823f068a 0x292132c7a70aea 0x75a052c00108be 0x1e4c0ebcaeb0622) (w 0xc821abc0a50096 0xc444a085eb0db2 0x9943d8864115d6 0x16dc0f883571356)) (q (w 0x2943d387930a7a 0x10ec000801f0096 0x28d4283404b8662 0x3ec129807e814b) (w 0xbe0ea8169005e 0x1a5411888010232 0x16841a483410d02 0x24345b787110b46))) (q (q (w 0x12fc05881930f82 0x6dc50c80af073a 0xbb451f8b090606 0x141c13c88bd1502) (w 0xfa441f8a2103fe 0x60422b886100a2 0x115c4b188770fbe 0x22f4283407f814a)) (q (w 0x99613c850681f7 0x1efc1f480511729 0x1e1400b8a3f073a 0x6044b184bf0d5a) (w 0x3ec18182651612 0x12c03f80fb9442 0x421d809f0662 0xe72132c01f1306))))) (q (q (q (q (w 0x1ecc13c8a3f1612 0x1f541a28649002e 0x288413287dd07d2 0xcc4025807f014a) (w 0x260c000843b013e 0x20040174265803e 0x64c08c87c70b46 0x2bc0fa890d0d9e)) (q (w 0x2c2418181b71432 0x22f454082ed147e 0x12fc42581ff04f2 0x1a54340818100a2) (w 0x1c1447587110462 0xbe43383e90162 0x2dbc509833f0a0e 0x12fc1f480510302))) (q (q (w 0x1fc13288670fca 0x27c0008983014a 0x7c4b1804b0876 0x109a03fca210662) (w 0x284c017891918a6 0x2dbc1cd87070816 0x60442d84e7078a 0x229425f83e900a2)) (q (w 0x75c08588670fca 0xa3c3f7402f941e 0x258c01780fb0fba 0xbe50781d71442) (w 0x22041f484bf06e5 0xbc43b88610fbe 0x1fc0eb8a0f075e 0x27c00082c31306)))) (q (q (q (w 0xcc400f804b0876 0xae0158b92805f 0x9e454e89e307e1 0x5740368a208097) (w 0x2964c1878480ff 0x2bac0868763012d 0xe7c1d6877f1612 0x106431689110956)) (q (w 0x10e404885f10836 0xc0c19e8707086a 0xb644db8ab71316 0x15d40ca83170f7e) (w 0x24661088710c0a 0x1efc0868955136d 0x24407280e101aa 0x23e46108871096e))) (q (q (w 0xc72048c79f0962 0x272c64288c30066 0x1d9c05c80cd096e 0x15d459c88110dee) (w 0x108c20681030626 0xce0ca88630122 0x246081812f0961 0xce4b1803310cd)) (q (w 0x25e04381cb00c5 0x48c1408ac3054a 0x1fbc2328aeb0622 0x25a058c3130f62) (w 0x47c09182a501aa 0x21c14e878e812f 0x47c091830301aa 0x119425c8ac3012e)))))) (q (q (w 0xbc18987b10162 0x244000818f12c6 0x1c1a043c01f1306 0x138c2ba81951316) (w 0x21c4b184b707d2 0x40178033032a 0x21e052801f0586 0x18143318b0f11e1)) (q (w 0x223c09180d50aea 0x17d461088ff1936 0x13c4d140978f46 0x21345eb8783140e) (w 0xd14447864105ea 0x288404b84b11872 0x9787d2 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16712073328),(3,119860593524869),(5,119860593524871),(6,119860593524883),(7,702641815212294172),(11,1474612),(13,792726454291046533),(15,2040037),(17,792726454290980997),(18,14228693133),(19,4612231011162609123348),(20,495449291633442848),(21,1121514519010910341),(23,136905305546849),(24,114860939934234693262360653),(25,338961118918072308537589680669046685900824),(29,66527433515093),(31,1116985623300464725),(35,138546787311701),(37,1482885),(51,47189743978921096183509524786616369169),(52,127558718202031),(58,139102516093015),(59,62871669742819338093822097),(63,990895282651824273),(64,1153060608667197597),(67,75264487163082941227507753),(68,15385052987366054633508),(72,9335174022959848939544),(73,1376296),(75,338956796594311763378887403813512050712600),(79,876630),(80,8701708381788376235601937946034261),(82,136905304219673),(83,8449595192839054729363),(84,999917328870219911),(85,139104396026033),(86,1085481869137510536),(89,17181253789),(90,9150346253019401756792),(91,32038784983802034472189980),(93,138555176222816),(95,9150287705672744869909),(97,1080991469085769894),(100,123703179010133),(103,123160269267102),(121,1843241),(122,954862087519273109),(124,1026939476591943827),(126,16980517045),(127,131951194325124),(129,16979255381),(132,139104395952309),(134,80273342496881),(136,12147204133),(137,8892294513365406130262),(139,131949516365865),(146,1008923426667438233),(151,1139536064345866327),(156,999919526551478429),(157,138552827879548),(158,972895731307323527),(159,711654512695975969),(160,1843368),(161,779206857906569349),(167,132506520838351),(171,8191345248066774179987),(176,8855486612855448027268),(177,59157582676319694354885823030704128004),(182,104465417224349),(184,193520556695625),(185,113812205461658),(186,12685000756),(189,65804249997893968256935446047940362281),(191,122060220809287),(196,14094960856855441293390),(197,15089819494550180372486),(198,936850986806395020),(199,548888),(200,4464566982732698689568),(203,127554490015879),(204,10773348923201055662084),(211,846776247359053957),(213,125906632122420),(215,3579091736498079531030),(216,136355549347945),(218,15386422093198654062642),(220,139104395952302),(222,7708197100478707265419444872511524),(223,1085495068914524329),(227,138550613057660),(231,8117540287063461625989),(232,16980090932),(233,2097327),(236,262470492295739760873408970758),(237,118761551241363),(238,1720442135448633391),(239,131947905556497),(240,1860077911878066198),(247,37480611392548597035008028),(251,4538385488073689047113),(252,122060220833945),(253,86321931550853),(254,12483674284),(257,114860497212371975625351241),(258,15385147564608570802221),(260,309521583738566582577609998361),(261,4612231011163414437919),(262,1031448572636569773),(263,72846340952479632962429081),(264,136899466231880),(273,210014908588079),(275,2251609936497299083896645445173292),(278,9445872460014408704024),(279,124825649438156246720233486),(280,3547423),(281,127558517186695),(282,11946786982),(283,1153045214363574485),(284,64681257979041852273532953),(285,309519165813126859627061026841),(286,8121090120),(287,4612194980716322897993),(288,131402243891334),(289,140749636362385),(290,63477857616354517602299312377935724575),(291,14610298719827592028177),(293,105016045330589),(294,5608467797629438206005),(295,69219342092158518741409940),(296,12986944720490987782175),(298,32038674262801896899411984),(300,16174989481),(301,4612122919271846379549),(302,436896998315253785),(303,8892267488468435869836),(308,16174776479),(313,104466222629009),(315,1139540462795194525),(317,8855410051111690846340),(323,131405532577964),(329,127558718234793),(339,8302007727800557142149),(340,109413554921621),(344,3579091736499086163988),(345,1080950780108546078),(346,4612235510914549940284),(350,124826092160020613624643610),(351,8855419053362740609158),(352,594280134307223653600313000068),(353,16712073441),(354,1085498367919530129),(355,8892362087703735025869),(356,1135031365005623451),(357,4612122915425703477301),(358,8412724226536854765700),(362,4612231011163414708253),(367,1564844),(368,66498779337617298539855896),(369,140748159950993),(370,37783101282034715055530057),(371,102762605759835960454053894),(372,1139536062601142440),(373,9335178530960543432861),(376,986403777652359315),(380,123703179214920),(383,549492487161888800),(384,131957436178623),(388,3910993502291873857566),(390,12819202207),(393,138552828133500),(394,115465993126336620609208367),(395,118761551274137),(402,136903627808921),(405,7748189982017836973216184903639070),(406,210017861746739),(407,8560320691076280426628),(409,815235655193903188),(410,108311694327940),(411,109411205955716),(412,1080981019094589574),(413,124804368744580),(421,1531279404348096589),(423,97866333847665),(424,563009333357953084),(426,116561924366468),(428,138550612819992),(430,3579060206902842753046),(432,1648379043718479918),(434,4132570614954423861292),(436,99516071190641),(437,15369494709),(442,1130533264211607716),(443,563016481458946149),(446,2535568626940742380259387772313629),(447,15053020595190753755202),(449,112709740839044),(450,123160269340877),(451,34897455094468409400392161978195980734996658208812),(452,113809252466820),(454,1585329197751713865),(455,120406322233476),(456,1876149),(457,517249969098023311461261407400700556984364),(458,118761685950599),(460,436896998315261972),(462,1080963426908545158),(465,72543814246061062355009672),(467,309517049934625066598818816032),(468,1139528367697231896),(469,1135030266232471759),(473,132506990715044),(474,13909394532861196697679),(475,792702262014967902),(476,210015110160455),(478,14429659243),(479,37783433354955437638303817),(480,1860048774350102601),(481,1720443783642538031),(484,1080932088410931287),(486,995412629462950021),(488,14056905430107817664580),(492,1085485721589112977),(495,118211795460249),(496,123314603042287727034376258),(499,1720435537103675423),(504,12685058222),(505,65289927318511757412171910),(506,1139547059529613432),(508,14295474228),(513,4624919265752496263436296792907796),(514,105015374389413),(515,9150544411403207360632),(522,119998505593084561550655492),(530,14020088480610786852892),(537,1139543212245622996),(539,9150666055327692898502),(542,139104932782293),(543,8449455562004655816817),(544,188022595969046),(545,140754468380820),(548,8855513612460160688273),(551,210015110283311),(552,123709488275615),(557,126034354072502719557697556),(560,123709353230408),(563,131954147115140),(567,99517749108905),(569,15827855906080488570906),(571,9445872489157440684189),(572,99136381775375726545518600),(573,206716307120229),(574,1004404982089474194),(575,9335137996365947961512),(576,99136086627477144262221829),(577,1139531116677685405),(578,1139509671972773975),(579,119998505593084561550729220),(580,1080989267042181225),(585,12101951383607364100113),(587,115465034364048285077528638),(596,1585320400316342304),(598,544992736026689568),(600,136903425425432),(602,33854018477709390057422892),(606,11695713173775615361090),(609,1540281106178498585),(616,5756068766864311230488),(617,1116971880478351369),(618,8301998720048258031644),(620,16175079583),(622,17181843625),(628,1044961019779424422),(633,1121521665768611924),(634,137454323163283),(636,9335183037310225391812),(637,1531279404348022804),(638,136350717378613),(640,111225344864155832655675433),(644,123709487833241),(649,140750240465053),(650,1860114200593702999),(651,139102516584605),(656,139104932782233),(657,130857454837935),(658,103912238424168),(660,103366240837765),(683,17181155473),(688,7896021699202881994838),(693,14647097636781151133702),(695,111225344837124888237309997),(699,131956764827817),(700,9335169515514951745656),(702,14020088513050473570349),(706,277331515939669825596911108140),(712,1153060609002799277),(715,1135039063399366860),(716,139099832049809),(725,1139547611096064025),(729,519970234150802612027097326015809631666220),(731,1409183),(738,9335034403677772824780),(750,4612068857384620294164),(768,972870438513442949),(781,1117010365533306933),(784,6678387956155306352741),(788,136350113398837),(803,2072801),(809,1751936540138848260),(810,1139533859148005463),(811,1751958533056086060),(812,113260906021007),(813,1787965337157812228),(814,1823994134176776196),(815,116561924366485),(816,1139543209023971487),(818,3481969),(820,932341889620869256),(821,3547445),(822,139098422173749),(823,999908531435200647),(825,3547409),(829,689132662241525788),(833,3350811),(834,29319402748837683754336268),(835,3547421),(842,3547433),(843,1769972931565568044),(844,14352044320389790793794),(845,1783483730447679532),(847,1819512527466643500),(849,14942340130748496445506),(851,15237560095721782919194),(854,3579091735398031007769),(857,4464621025926817505309),(858,9150611998933997396054),(860,1121527164670066785),(861,1153060609606721693),(863,1085493419445690537),(866,9335097462319832473769),(868,11275280409),(869,122060220809351),(874,68727597760572),(877,80273342496875),(878,7895967656007152246870),(880,1026900988382969956),(881,80273342496840),(882,954843394345042004),(883,563003283292282909),(885,1360031),(888,562997787881807901),(890,186922681139219),(892,77380587593334832353484976),(894,972895731307806868),(895,1134987379439861884),(897,963850593599782998),(903,684627416702812184),(905,1008886589873487968),(909,16712081637),(910,309515538334606165947242061853),(912,99135754568056224505733137),(913,1711436586065731685),(914,2271899778577775274351287710793772),(916,1532070),(919,136349642825769),(920,1482927),(922,11879653542),(925,9150233644883486449689),(926,107598382910851808959569961),(928,125352446599209),(932,1720443782971244575),(937,1117012568181407864),(939,125355601207437),(945,113260906135695),(946,12752224401),(951,115758115495227372037423126),(955,131957436039359),(956,436899197472735254),(958,1031423831812767891),(962,11274723353),(964,5829873742162616893465),(974,1540298698834763798),(986,12987624786577393983520),(987,99136086640974748669124625),(989,139102516584601),(996,972894631259168916),(997,8412706189046654935193),(1001,228704928907344),(1002,3557105689),(1004,120411020517535),(1005,711649014467035166),(1011,118207835963539),(1016,563016481257619550),(1017,968391028141875336),(1020,3579091735399239286804),(1023,8117454704923425013893),(1024,2150128559605231334346751075393563),(1025,841831266974903526344485814276),(1026,131956697145449),(1027,262470492037476332793191841836),(1030,1026907584580100126),(1032,309517654655852341341196681236),(1033,8191327264453851922564),(1036,1121514519011033236),(1042,1425580),(1053,131957436039345),(1058,9445818456959042101453),(1060,972895726811005060),(1062,17181409425),(1065,16712081577),(1067,801737500427124871),(1069,563009333559541792),(1077,16980091061),(1085,25637642334),(1092,1458348),(1097,995397782834733202),(1108,140754468282527),(1110,210013029621791),(1116,968391031027835033),(1117,99517413433477),(1118,1556661),(1119,7674638263315883761806),(1120,210015110283326),(1122,54407860731847339786010756),(1123,123709756735703),(1125,210013029818430),(1126,3416421),(1127,12618009843414641926169),(1129,3383639),(1131,3416445),(1132,3121505),(1133,4612235516962065334352),(1134,4612235516962065334304),(1135,37783433323428041827393568),(1136,12148129940),(1137,1139510222534189209),(1139,186922815889428),(1141,3383679),(1143,562997786338361375),(1145,119858781192347),(1146,131956765016233),(1149,977347095474798616),(1151,977398225181523992),(1153,9150666049822886010953),(1154,277332120402534598015944507438),(1157,549499634189058080),(1158,4058720597062372016160),(1159,3468379745758919294996),(1161,977365238222078024),(1164,3416405),(1165,3579091735399373602836),(1166,9335137996365948010692),(1167,30528956037004786034933833),(1168,3514721),(1169,210015110414430),(1170,3449173),(1171,14094852763866106617878),(1174,117110136406173),(1175,140753663131817),(1176,563003285574221856),(1177,810733700538499093),(1178,9150274193224595308596),(1179,9445872508951536042172),(1181,11946762375),(1182,139100368904339),(1183,117110606307475),(1184,16980091054),(1186,1458239),(1189,12752068743),(1191,1556627),(1192,1031444175731146949),(1193,12617949332),(1195,1116972980930379896),(1199,8855464059666629992472),(1200,139100368904345),(1201,131956697014313),(1202,4612122915425703395350),(1203,30528955996469640005156884),(1204,3514709),(1205,3449209),(1206,22885113960),(1207,16108003497),(1209,1728678),(1210,210013029646387),(1211,1044931881915711623),(1212,1044934630963486856),(1214,14094852755069543628822),(1215,140754468339869),(1217,16712073385),(1220,208915598770236),(1222,12617900199),(1223,1368104),(1224,1026918033095172228),(1225,6936691930377139413132),(1231,3137879),(1232,3449161),(1233,31435650401713008532815880),(1236,12685000861),(1238,1531270607113789465),(1241,139100905971886),(1243,563001634629001245),(1245,4612235510913610252320),(1248,12148048020),(1249,84122572824711),(1250,9150292209824074612856),(1255,3514711),(1256,210013029638203),(1258,25502392428),(1260,1531270608053510173),(1263,8412530547011919970436),(1264,29319919505397767626555414),(1265,1458351),(1266,15973810342),(1267,5030423855269224983958961460256799),(1268,1585329197751541792),(1271,3514697),(1272,140749300818077),(1274,1859774),(1275,1531279404348096585),(1276,810733705034899477),(1279,436896998315573268),(1281,684613670861053976),(1282,1080989263283986504),(1283,117658348167263),(1286,262463237744553761983627837444),(1287,16980582616),(1291,126037453485805520191922244),(1292,12617949348),(1293,3449189),(1294,186922815889476),(1295,102266125492391),(1296,172),(1299,8449599696438547349637),(1301,99136086640987943144570948),(1302,4612235516961259929620),(1303,11207770152),(1304,1135032458544029763),(1306,1482911),(1308,1026904286045216792),(1309,14610298737421724516418),(1310,103366241173637),(1315,79172421296209),(1321,1585320401456832537),(1322,2072765),(1324,86321931624581),(1325,193520556302361),(1326,37782510954693659118010390),(1328,117108659953811),(1330,136904768676053),(1332,14496768021),(1334,16174760113),(1337,1585320401457225801),(1339,99136086640974748803276808),(1341,562996688168910868),(1342,1134986279256858705),(1343,37783101322570959992520752),(1344,1482918),(1345,12483698833),(1347,4464621025928227135520),(1349,127558718374054),(1351,8117414164280441471121),(1352,228704928391193),(1353,4612194978517433884692),(1354,16711950551),(1358,12617949317),(1359,210013231210558),(1362,968373436022988947),(1363,17181843644),(1365,1728702),(1367,9445818456959042117839),(1368,1116994974048518160),(1369,14020088513050473963580),(1373,12617769105),(1376,3481957),(1377,14496768133),(1383,9445872513900143747260),(1384,563003286044000288),(1385,99517480599700),(1386,563016480854884414),(1391,123709958054101),(1392,11275280437),(1396,2040049),(1397,1458335),(1399,8560320698771720708229),(1404,136351589531678),(1405,4612194984565888647216),(1410,1044937379474096264),(1412,1458311),(1413,7674638263315883761800),(1420,8855193843688987762712),(1421,193520556793888),(1424,3579091735398031032340),(1426,9150589481488032718968),(1427,6494033123002691993736),(1428,68916815471344631917691028),(1430,1458345),(1433,1711436585461653564),(1438,208915598368797),(1439,208915598811237),(1445,16980025492),(1446,16980025508),(1448,990910129817288852),(1450,193520556310559),(1452,4612231011163414446111),(1454,118761685459079),(1461,132506722255023),(1463,257520848090832965900827885576),(1464,186923084324932),(1467,8412688192243149996164),(1470,1134993975838253151),(1472,2072817),(1474,563003283762053151),(1475,851249055559581727),(1476,1153024870847832212),(1478,14610298741271156064322),(1484,118761685926023),(1485,6678284371163511169097),(1488,208915598770267),(1489,8080520668436440973452),(1491,3579091735399373209620),(1493,981897982155882520),(1498,1878069770868924493),(1499,11946811561),(1500,23690420328),(1501,544992736026804256),(1504,37783433354953239218593817),(1505,8191282197671789592710),(1506,633901773380077451713015414940),(1511,1711436586065240093),(1513,206716307120201),(1514,103365905580191),(1515,17181409439),(1520,9335178527112722612397),(1521,1556667),(1522,118759403757715),(1526,9335178522162772713645),(1528,207264452165712),(1531,990910679573217413),(1532,12544240880419002884121),(1533,194071923400805),(1534,1130456839092682784),(1538,208915598319645),(1540,1711436586065240109),(1541,16175079605),(1542,12986944728737324982289),(1544,7933045803284031463558),(1545,17614319690372888063741565640496234533),(1549,1482921),(1550,118761685926095),(1555,9150593984538441097364),(1559,8560081976655523029127),(1561,131956764688553),(1565,8892253978219175354504),(1569,206716307021897),(1571,1153060608667312285),(1575,1360019),(1580,107599010140684363212816420),(1587,1720442134374891551),(1589,107598235323386772274618404),(1590,1540278906819698713),(1591,8264848494286016135264),(1592,29319919496380670149894164),(1593,1433769),(1594,3579051190354920579092),(1595,125906699329705),(1602,1720443784515035223),(1604,123709487784084),(1608,15369314415),(1609,92919001415815),(1612,193520556761168),(1615,1585329197751656521),(1617,1013427024415490181),(1618,131406002446473),(1622,563016480854548509),(1623,16175079581),(1625,1482924)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2668260 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25a058c0890fa5 0x2940198963010e 0x400f82c3005e 0x25e0c3825a810f) (w 0xe9c2588465062d 0x17e456140cd831e 0x1ae4179810d0646 0xa944fa8a210396)) (q (w 0x60c3f28311129e 0x167c04b87c7019a 0x22741f4825314fe 0x1c1a066c4b70f4e) (w 0xa2464f818b036a 0xb2c20182b506be 0x221425b83e9081a 0x14c08640fb8c0a))) (q (q (w 0x47c07280d50246 0x1e1c07d84b108ca 0x22143d3818f019a 0x21c4428091114a) (w 0x7c4b180a50066 0xbc00082c31306 0xd3a019c9830126 0x9e402589df01b6)) (q (w 0x1e8c11c8862810f 0x9e402589df06d2 0x100a048c88510e6 0x13cc0818047096e) (w 0x11c5028810814b 0x219c430840d0206 0x28640c980a512c6 0x278c4ef83f1015e)))) (q (q (q (w 0x9e404380910096 0xbc01980170126 0xbe0008983003e 0x15d446688d70379) (w 0x9e458482c08067 0x13cc2068a2c810f 0x22442ba810d01b6 0x12c3028b09015e)) (q (w 0x220c13c89e311c2 0x40c09788748123 0x24644180911136 0x105c532802b02c1) (w 0x21ac54e402b88ae 0x149c0678452814b 0x190451a85fb178a 0xe7450c8219083e))) (q (q (w 0x2c244d981fd021a 0x2944ef82a30e62 0x244015827905d2 0x3164088861e814b) (w 0x1bbc4b48ac10ebe 0xe743e281f717f2 0x277c0438b090f4a 0xd1413c88150a7a)) (q (w 0x2ec02588910aea 0x21940158875014a 0x31bc08f402b8122 0x12e3e2845f16ba) (w 0x25a40258a1d1105 0xd141be8c590e3e 0x20542ba81950a7a 0xac00b88651122))))) (q (q (q (q (w 0x21e3c287a48097 0x12e01580170096 0x220c3ea85210f49 0x2054025889b0206) (w 0x1f12025c02b002e 0x1d22048c465062e 0x17c457587e3128a 0x178414880af086a)) (q (w 0x286c62c8511067a 0x1d9c3b0875b0cd6 0x24416c80331666 0x220c09780bb0aea) (w 0x65429e832508ca 0x22440158017102a 0x260c000804b10ea 0xce01782c3003e))) (q (q (w 0x21a025c89302a9 0x260c01580170066 0xb0c00f802f0002 0x103425b891e8003) (w 0xae1158364803f 0x321422784b50c39 0x25a4475875f1182 0xefc4fb85830dd2)) (q (w 0x12dc00f840d07ba 0x2ba4000401f8c0a 0xbe60d80168003 0xce20b84570861) (w 0x73a043c92d002d 0xe4a048c007079a 0x11f40ad40a58afa 0x3361f980168177)))) (q (q (q (w 0x36e39080890da5 0x2b0c08f80d50219 0x5a07dc4171732 0x2c15f4111852e) (w 0xf4411f4161801a 0x8ea0c5c575167e 0x14ec0c541b58a76 0x77c3c5418b868a)) (q (w 0x123c2518160837b 0x122c24e8160839f 0x77e177801683af 0x5a0fac9510861) (w 0x82c36a41f7947a 0x8e6219847e8417 0xaf2076c0ed002d 0x37c00b423b8256))) (q (q (w 0x94e45e801681bf 0x164212dc27d002d 0x66c00b42658c8a 0x9f614a80168337) (w 0x5a144c299002d 0xbb400b428f9176 0x39e0738016852b 0x3c214bc29b002d)) (q (w 0x3a400b40f18506 0x3de14180f681d3 0x5a06bc0d7002d 0x38c00b40d381a6) (w 0x3be077801681c7 0x5a0d0c1a1002d 0x68c00b427984f2 0x6a60d480168347)))))) (q (q (q (q (q (w 0x6ca0d6c1ad002d 0xbf400b41b38506 0xa6e17d80168533 0x5a14ec979002d) (w 0x270400b42bd9432 0xb0e2948016857f 0x5a176c8b9002d 0x2be400b42ef8e62)) (q (w 0xbf6221801685f7 0x5a18bca17002d 0x2d2c00b431d8efa 0xc965a680168643) (w 0x5a198c953002d 0x28d400b40f981f2 0x90e1218016869f 0x5a1abcb89002d))) (q (q (w 0x1eec00b435f954a 0xcce199801686d3 0x5a092c125002d 0x2e6c00b437397ca) (w 0x3d614180f486fb 0x5a1c9c961002d 0x188400b43978f96 0xe7614189f88737)) (q (w 0x5a1d3cad3002d 0x302c00b43ad98ee 0xefe4718016875f 0x5a1e2c517002d) (w 0xba400b43cd927a 0xf3e141893285d3 0x5a1e8c46f002d 0xa0c24243f18cc2)))) (q (q (q (w 0x100e49f801687e7 0x5a141c2831189 0x6fc00b436b86d6 0xcbe1978016837f) (w 0x5a204c43f002d 0x2a0400b43918722 0x106e27480168833 0x5a0e3c1c7002d)) (q (w 0x28400b42a98552 0xa4e14980168143 0x5a1acc359002d 0x158400b40fd81fa) (w 0x44e08980168843 0x5a09dc13b002d 0x69c00b442b8912 0xb061608016834f))) (q (q (w 0x5a084c109002d 0x443f40179966 0x9141a58c12886b 0x1d1446689190a72) (w 0x18ec2d185a11196 0x14921a5c74311d6 0xa4e14983ad0a6e 0xa4c442842b06ed)) (q (w 0x191c18983af1116 0xc5405242938282 0x18142ba83b51742 0x1d0c475874511ae) (w 0x9a052c74b0cca 0x2a9c26a82cf0196 0x294445864f195e 0x221c2fb8745176a))))) (q (q (q (q (w 0x191c18988731086 0x14fc29c82f8804f 0x83c0a04027804e 0xeb64b78140841f) (w 0x16c41498027110a 0x222c2ad820e8857 0x50401388850856 0x9e2fa82930c36)) (q (w 0x144a052cbb50149 0x13e456741d383a6 0x1b740a0420f8ab2 0x118c08f812301aa) (w 0x2232013c883004e 0x9e01382938002 0x1d4a03bc07702e9 0x10ae23a839f873e))) (q (q (w 0x11a21cc0e5144d 0x2f8c0fe40478206 0x44e089888a887f 0x246c1b7836d121d) (w 0x1e5a1b7c03b081a 0x10ec234811f04b2 0x110c08f87ac8887 0x97425c836f015e)) (q (w 0x108c21d80c908d2 0xdbe01d85450a96 0xdbc40a8259112d 0x15142a580c90876) (w 0x47c3d742598076 0x246c0578391018a 0x22cc17283e91146 0x137c2348047081a)))) (q (q (q (w 0xb9625c84230876 0x2a2c0e589c5023d 0x9741ad87cf0f5e 0x15341c882cb0dce) (w 0x16c400f42cb808e 0x11a416588a3008e 0xb94211843b09be 0x32bc47a8140803f)) (q (w 0xb2e00f88990876 0x1f3c172c6f1008d 0x22ca165c3910596 0x11c20683af047e) (w 0x137440f423f9146 0x32bc32787cf0e3a 0x5021b7c40d008e 0xdbc459853b007e))) (q (q (w 0x226416588a3047e 0xc5a00fc259003e 0x24645fc87cf03be 0x228c2a183450cfe) (w 0x2fc0ef8330807f 0x22640c08119015e 0xfc028810b01e6 0x14616f831e807f)) (q (w 0xfc11fc02f103d 0x25a4216403f8722 0x2a4444c42598e3e 0x22cc2148caf1232) (w 0x9646358c590bbe 0x64c0878543068a 0xf3406b88b7052e 0x228c11f829512ae))))))) (q (q (q (q (q (q (w 0xfc444828f0722 0xfe13c8b0904f2 0x1c1c0a08b551131 0xfc3e78179062e) (w 0xa5411f81cd0a86 0x228c1a282791112 0x31d444c403f8722 0x94c18188b70c8e)) (q (w 0x31d41d78898847f 0x25a43af8b3f1166 0xc0c451823f085a 0x319c44c423f84a6) (w 0x181418b845d0ece 0xe4c06f8359023e 0x5d41a2823f0f9e 0x1ebc129830305de))) (q (q (w 0x22fa11fc8a30a86 0xdec1d583db0116 0x10c01b806308ba 0xbbc1cb811d023e) (w 0xc8413c88890832 0xa3e0be8b5484b3 0x1f3c1478c891131 0xc5c369870704b2)) (q (w 0x8fc05783a71322 0x57c21181cd0a86 0x69c1c888a3068a 0x223417781751112) (w 0x9e401f87af003e 0x255c06983a6847f 0x8fc40f893b0336 0xbbc4448175034e)))) (q (q (q (w 0xfe13c803f0f5e 0x18c1fd80710319 0x30740458b2d0ea6 0x107c22e88c70246) (w 0xa0444481f303e2 0x31c43e7418d92ae 0xc0c08f80af138a 0x63444c84bf0542)) (q (w 0x8fe4ab828102be 0x96625f80cb18e1 0x7c4045839f117d 0xf1c1ea88be8597) (w 0x574165836308a6 0x46c03182f100da 0x472165c957083e 0x1f3c17982cb138a))) (q (q (w 0x2264150830304b2 0x222411f815f031a 0x279a11fc9570502 0x47447589c51196) (w 0x99c60680630e0a 0x22240f9823f1562 0x226425f82a10606 0x255c140815f031a)) (q (w 0x6364ab8281165a 0x91c18282d10475 0xd1c03d865b011e 0xb9c2f185db0822) (w 0x19cc48c89d9085a 0x139438887070e0a 0x13c06583eb097e 0x47440f80530f1a))))) (q (q (q (q (w 0x51c0be80f71926 0xb400488590846 0x6542a1808880f7 0x147c27288a30e0e) (w 0xa0c0aa8355043e 0xfac0c1847d019e 0x14c01c878d08a6 0x240af84230236)) (q (w 0x117444c84bf103e 0x12fc0c18b208073 0x11f4215815a811f 0x274334803d08a6) (w 0x1e34558806d012a 0xe408e80af011e 0xc0c16f85ef05e6 0x1ca44b982a50546))) (q (q (w 0x117444c800902be 0x2c9a01cc18d16ba 0x33e0f9878d1562 0x1ec3e781cb0071) (w 0x6345ae845d1132 0x173422484368073 0x1e34067809d007a 0x78c047819f042e)) (q (w 0x1cd458280af0606 0x2cc2f7827f104a 0x70405a8c931296 0x1f3c01c893b18e6) (w 0x2d7422e889900f6 0x57201cc18d0012 0xf60f982f30096 0xb3c17b8b85116d)))) (q (q (q (w 0xb7c41282a5131a 0x1e3400c8183007a 0x57c4e28a59023a 0x16ca00cc003000a) (w 0xc14183833f11d6 0x2c843fc8705081e 0x22cc1f484eb174e 0x12fc37388b71702)) (q (w 0x32c0be8a2103fe 0x117444c80190f9e 0x223401c88591586 0x1b5200cc8ab003e) (w 0x37c088401f8a96 0xb3c19840398532 0x234c47589268097 0x234c25b892680f7))) (q (q (w 0x12dc16a408f91d6 0x33e25f88ac816b 0xb9a0adc41f08a5 0x744088415f8ad6) (w 0x70602f812e831b 0x1e7a11dc37d0f3d 0x43d7423f8d66 0x191c3d2823f048f)) (q (w 0x19145fe8ace84b3 0x25040be82590f5a 0x96632387a5097e 0x179c127802502b9) (w 0x512012c5930c5e 0x3244570424f89ea 0x1b43b881830052 0x19043d7824f02aa)))))) (q (q (q (q (q (w 0x1e9425f83030c46 0x9dc1b587930c8e 0x25041d480250b26 0xc4418582df061e) (w 0x1cc1aa8374849f 0x128c3f3803d042e 0x18ac18883a9004a 0x250416f8593049e)) (q (w 0xd54106403d861e 0xf40a280050652 0x94251824f188e 0xc3c4a0830b04ee) (w 0x1616f85930622 0x143c8839d18e1 0x1e9425f83030f42 0xdac18887930c8e))) (q (q (w 0x2a1c0c18770800b 0x1eb43d7815d00da 0x2040dc86410f3e 0x1412c87910942) (w 0x12fc18789410606 0xc443c986470f4a 0x2c62002c2df0b26 0x25ac2fb85370d8a)) (q (w 0x179c30186390ed2 0x8840cf84fc804b 0x1ebc012862f02a6 0xc0c320831b0c8a) (w 0x1e9425f830f1282 0xdac18887930c8e 0x9600282df0b26 0x11dc194865f0419)))) (q (q (q (w 0xc2c0128081188e 0xb7c2c9830f1282 0x30743d14025800a 0x2eac50787af07e6) (w 0x17a4307849d085e 0x3d42c9862b0c62 0x1ebc11f87ac807b 0x1e4401e86410c8a)) (q (w 0xb7c1b58005004a 0xc3c4a083110f26 0x310a002c6470f4a 0x12fc3cf83e917e2) (w 0xc9201ec7ad004b 0x2a7c122834b0326 0x1d0c46688eb019e 0x1eba040c47b0e8a))) (q (q (w 0x1e943208645007a 0x1e9c18887930c8e 0x257c040403d800a 0x12fc3d4818f0f5a) (w 0x20632387a50f4e 0x16c411e822d0321 0x191c3d284bf0102 0x20612387a70f42)) (q (w 0x12fc00081910f5d 0x3d63d386470f4a 0x191c3d280250479 0x1ebc47d8a0e804b) (w 0x1e9411680f5004a 0x20421187a70c8e 0x1e4c1818005007a 0x2fdc07840058622))))) (q (q (q (q (w 0x2cb413c82810f92 0x2eac24881410166 0x115420b88c7183a 0xf613c83d0804b) (w 0x50401e80b309a1 0x25ac62184611566 0x1d243b3876911ae 0xb7c18180250f46)) (q (w 0x1e9c30283110f26 0x2b52012c0050f62 0x943d284bf1472 0x1ec418183110f26) (w 0x9600087af000a 0x1e9c3d78c430f3d 0x1d243b4896b0002 0x165c110403d8f62))) (q (q (w 0x67400d8023054e 0x105c0e18c4f04f6 0x1e94327814108aa 0x1ec43d3853f16b2) (w 0x1e8c00087af0f3e 0x9418c831b007a 0xc443c982df0606 0x152c5ac401b800a)) (q (w 0x140c35f879f0126 0x13f2011c0010f5e 0x8e00080231866 0x502012cc330281) (w 0x8c3d280250d7e 0xc0c00d836b0a06 0xc443c982df061e 0x1dc200dc0050f62)))) (q (q (q (w 0x60c4d4822100da 0x2b8417f8791033e 0x29b42c787af136e 0x8e25f86050e36) (w 0xdac011857715c1 0xc443c980050f62 0xc0c187830b05be 0x2f3c3c84023848e)) (q (w 0x18dc3b388d7195e 0x156c57040258c0a 0x163c012859f0b9e 0xdac3d8864f14da) (w 0xc0c18582df000a 0x1872011c0230f4a 0x80c0ee880705a6 0x131448c88d711d6))) (q (q (w 0x2b543a287430996 0x8c3d6854517a6 0xc443c987a9031e 0x1ec43d0860503fe) (w 0x1400d836b0f3e 0x8e123830305be 0x32bc3c88bcf06f9 0x14fc2fb874511ae)) (q (w 0x963d085b105f2 0x63c2fb80a50e89 0x1eb44af823b0f52 0x181400087af004a) (w 0x82a012c7a70f42 0x1e9400087af1406 0x6c01187a7004a 0xc443c980050f62)))))))) (q (q (q (q (q (q (q (w 0x6ac50f841a800b 0x61c276401b8aa2 0x1174300402387de 0x5cc32c816e804b) (w 0x2060c18782807b 0x1ad2052c76f0c71 0xa4c2fa85390226 0x8f2059c391110a)) (q (w 0x1d141be88d7167e 0x221414980b30bee 0x12c36a40f58722 0x3d443980e70166) (w 0x224431404b8526 0xf141df88730326 0x221405985f70e8a 0x12c44782930722))) (q (q (w 0x2841b4887281eb 0x12c44784df01ea 0xa4c05985f70e9a 0x12c1b4888e8143) (w 0x3d4044887281eb 0x2cc2fb874510c6 0x64c1498391110a 0x200c1a683168113)) (q (w 0x39c2108873005a 0x221c0448297015e 0x2cc2fb87451232 0x7441498391110a) (w 0x28425d804b111e 0x116408f404b804e 0x4f4090408981ce 0x12a050c45901ce)))) (q (q (q (w 0x38c09040b38112 0x3d400e82be81eb 0x38c19040f581c6 0x6b41be88908227) (w 0x7b209ec0e3052e 0x14dc0d6805d04ae 0x7c36a88910126 0x4f4167817506fa)) (q (w 0x117c44c8113038e 0x12c43a80f51226 0x940a0401f8166 0x7e02580e3003e) (w 0x14fc04981bf0dc1 0x9607f85370a96 0x3fc3278525125d 0x191c0e38141004a))) (q (q (w 0x11741b98a9512ae 0x3d622e83730dc6 0x14fc049831d1121 0xc0c12941138a96) (w 0xbf209ec11315aa 0x140c16441418c8a 0x114c1ad84791122 0x17dc257874d13de)) (q (w 0x96c0a081c7027a 0x474021835f083e 0x63432880d30226 0xd5c2fa80d304b6) (w 0xdcc489835f10ea 0x7c07a871301a6 0x44c292804b0166 0x6340e383731226))))) (q (q (q (q (w 0x3d438980d304b6 0xdca059c04b003e 0x1c4c059889908be 0x7e025801f01ea) (w 0x1062059c1a30125 0x7e00f80f58396 0x44e2a3854b0479 0x88c3f285811209)) (q (w 0x12ec5ac863713aa 0x75430283b70966 0x42c0c783a70326 0x1d1446b874f0d2a) (w 0x44c2fb874311d6 0x34c08d8848827b 0x99c32885b1027a 0xa541618063109a))) (q (q (w 0xc3c0db830306d6 0xd3c20c825305be 0x185c04985f509be 0xdc20c413d8086) (w 0x7c025809f027a 0x4f614a81a6806f 0x1e0443e8271076d 0x139c271818707d2)) (q (w 0x21842a58bb9095e 0x51600f80e70cf6 0x1c244b581130bed 0x38c07a86e282a7) (w 0xe44370416f81a6 0x25b427d82e7005a 0x44c04f816f07ba 0x12bc0a2815309c6)))) (q (q (q (w 0x34c07180af0126 0x24642134145803e 0x114c2fb840b0e8a 0x12c08980af0552) (w 0x54e07a83328227 0x44e04981450226 0x1f720a2ca470379 0x44c08e416f8416)) (q (w 0x5142564037806e 0x4fc01b81c71702 0x18a089c34f003e 0x47426b82c30152) (w 0x1d5c0e781551126 0xefc1cb81410be2 0x44c06f83cd0072 0x71c0e8804b05d2))) (q (q (w 0x6a400b4039806e 0x114c25784e2802f 0x17dc3a683671242 0x3fc00b827d0be2) (w 0xe40e880e301a6 0x5140258037038e 0xdc0e38321003e 0x5e01b81c701fa)) (q (w 0x7dc3ab88570581 0xba45418279057a 0x5c07e81d10722 0x33200bc037038e) (w 0x7e07384590142 0x14dc3a08239022d 0x74400f8093002e 0xbc0258037038e)))))) (q (q (q (q (q (w 0x7e01f87ec802f 0xbe2a1834501b5 0x21fc437834f003d 0x400b804b0112) (w 0x1dc1c28176802f 0x2140ef80170876 0xb3c498401f82ea 0x77c00b87cf030e)) (q (w 0xad201bc1d1116e 0xdc3c6801f07b6 0xa5445b830d0c0a 0x12dc26f82cf03a2) (w 0x100c4ab401f802e 0x24d201bc9c3184e 0x246401b80af11ce 0x4f418186390ece))) (q (q (w 0x22dc5ea831f0c0a 0x10ec26f864504e2 0xde1218017096e 0x4944e18409025d) (w 0x194408183f5126a 0x137c12180371166 0x7e00f80170876 0x1b8a01bc4b715a9)) (q (w 0x151c01d4039804a 0xcc44f18174807f 0x7c3f6404b84f2 0xe640c3817d0f1a) (w 0x8f444c87cf126a 0x12c06f80af002e 0x1c1c011401f8422 0x15c136897680c7)))) (q (q (q (w 0x1dc197880480ef 0x38c2a580250126 0x14dc02580d301ce 0x24640318786804b) (w 0x2244617842704d6 0x2bc00d81c50f8e 0x324206804b01be 0xfc0498057053a)) (q (w 0x3fc4368539002e 0x14dc02580d301c6 0x15c049401b804a 0x6c2d8801e807f) (w 0x6e00b80c9004a 0x14dc481832f0361 0x39c00d83af10de 0x138a00fc04b01c6))) (q (q (w 0x22644ff84b706da 0x239c48c8707003e 0x12c057801b10de 0x3d44ab401b802e) (w 0x38c00b801b0076 0x12c0a9804b01a6 0x65401740178002 0x2741e5808a8037)) (q (w 0x1640f882670286 0x12dc0fc8292803f 0x2e644244025895e 0x7a4049404b8fe6) (w 0x18e2ad891c80af 0x204a03bc3f10d91 0x136c1908109085e 0xe2407f82ad00ee))))) (q (q (q (q (w 0x1d43818647071e 0x2edc09740778dfe 0x24dc01985eb0e06 0x128417b86bb0372) (w 0x1d4c07f8645066a 0xe0c1c4838f00ee 0x214c09740338dfe 0x2064381871b0113)) (q (w 0x1dc3a9833501fe 0x1bfc1c18389071e 0x10f404487028117 0x22c07881d1041e) (w 0x42c03b87530066 0xe0c1c78389066a 0xce07f86ff0c8a 0x1d438184591091))) (q (q (w 0xcc5d5800112ae 0x1bfc1c1838f0712 0x24c03186e08067 0xcec07f854b0a7e) (w 0xa3c0074063866a 0x22a413687db12fe 0x17dc3a689210c8a 0x1bfc371806301fe)) (q (w 0x191c389400f95c2 0x1c3a007c6ff001e 0x3c3a985210b56 0xe3c01985c501fe) (w 0x3e1c483830dfe 0xb1a019c0eb0121 0x9e411a40638702 0x2262b1858480ef)))) (q (q (q (w 0x10da00fc003003d 0x1594482408b8002 0x2862b187248123 0x24a054c45901f5) (w 0x98c04940cd84c2 0x36e0ce809281a7 0x24a06fc19b0125 0x9ac04940e384ae)) (q (w 0x3ae136809281cf 0x24a078c55b0125 0x155404940fb8aa2 0x44e13780928213) (w 0x24a02fc05f0125 0x16c049405d80ba 0x15602a809280b7 0x24a092c1a10125))) (q (q (w 0x714049412f8376 0x5060cf8092827b 0x24a0a1c1a50125 0x78c049415383ca) (w 0x6360f5809282ab 0x6ca049c1e70125 0x3f407f419b839a 0xe42007c00f0dfe)) (q (w 0x15644ab80f10556 0x2cc28e40fd81fe 0x676075818c8167 0xcec15782ad0165) (w 0x67e38780fd066a 0x68607f871b12ad 0xcec0d1c98f0a61 0x3f607e8337034b))))))) (q (q (q (q (q (q (w 0x3f40d3c2ab002d 0x8f207ec1a1033e 0xe4104410d821a 0x1b6c25b80171756) (w 0x255c1c4838f0706 0x1f6a01cc00f0e26 0x3ac25f82cf17aa 0x3fc36d82090daa)) (q (w 0x14fc4ab8713001e 0x2eac15780df0dc6 0x1c0c07e82ed0dc2 0xe3c1c183350072) (w 0x2ca01cc9570712 0x4240d240b381e2 0x69c07ec33701fe 0x6860008956833f))) (q (q (w 0x684126819f833e 0x6a64c782a4834b 0xa9418f812f1351 0xebc07f41ab8622) (w 0x6941a741ad834a 0x17d401c827c8363 0x2e1c0d282790342 0x1b940d887db0302)) (q (w 0x1c3c0d68713001e 0xdf43704039833e 0x3c08682af0166 0x1c3c19d833501fe) (w 0xe40d081a5033e 0x7401ccc4f001f 0xe602e80388167 0x272020c0830081)))) (q (q (q (w 0x20e03580d300b6 0x144429b898f0319 0x4362ba85e1050a 0x29da0d6c0e70139) (w 0x6c6437878d09a6 0xd604e80350131 0x6320d9c05d1945 0x2a2c0348523194a)) (q (w 0x72429b8117100a 0x6e600281a8822f 0x6ee2fa872f055a 0xa8c18185ef092d) (w 0x23ac469898f054a 0x17dc0dfc743037b 0x132415585450387 0x45c28180c2838b))) (q (q (w 0x3a08bc537100a 0x45c0e141c7807e 0x16c426481c5145e 0x48a08bc2ab0876) (w 0x6cc23181db038e 0x70c50387e30367 0x45c159803b0fbe 0x6ec21d85b10556)) (q (w 0x7160a18152822f 0x2b0c5ae80d1001d 0xfc02541c7823e 0x73609e82a48097) (w 0x5320e7c0d5001d 0xd4c37e41d1802a 0xc20b804a83b7 0x7764c780388097))))) (q (q (q (q (w 0xa9415184050319 0x7964c7841883c7 0x63426485370385 0x288418880cd0fc6) (w 0x444c898f054a 0x70c01f80388387 0x444c81a7131e 0x263c084818c8073)) (q (w 0x7e035801e831b 0x2262035c98f13c9 0x78c02b41a78002 0x70e075897e80af) (w 0xa540ba812f00ed 0x5d60c9815480ef 0x162c37c8433126d 0x3a055c0ab0a9a))) (q (q (w 0x1e006800b000e 0x11545578237108a 0x1b406982208017 0x1740d2400d8282) (w 0x37c15e403f807e 0x34e09e841880bb 0x2c2a02ec29b00b9 0xe4441414180be)) (q (w 0x78e100856e834b 0x320f3c28d11cd 0x39c18f400d8b26 0x1e4465687b083d3) (w 0x8841d0840083d7 0x7b6036809d0cd2 0x15a100c1a50f49 0x140c119898f03ba)))) (q (q (q (w 0x15143cf405781f6 0x2e437a42038f5a 0x11602281d88173 0x1e820ecc0170f4d) (w 0x83e15582af002e 0x15602a805b01fd 0x3f419e80d916a1 0x114c1ad83671456)) (q (w 0x3940cf405b882e 0x275460480a081b3 0x3fe02b87e48143 0x4c20cfc3e90959) (w 0x1e40b581690146 0x39c0f483a30606 0xdfc0a2868300be 0x33c12884a909d6))) (q (q (w 0x8c44758921097e 0x1d3c3a1874d0fd6 0x229c2fb82f70906 0xe2c26f819f116a) (w 0x51203cc14708e2 0x82c3f584ad05c6 0x1e430b8651033e 0x1baa03cc4df0bea)) (q (w 0x15c45040a3931e 0x32c3a2891909f6 0x67c43e87cd0bee 0x67c3d6407980f2) (w 0x56a03cc18f00f2 0x10c01f837906b6 0x114c1e985348263 0x263c15189730bde)))))) (q (q (q (q (q (w 0x1e4003815b86c6 0x120c32882e280f3 0x137c2fa84bf0fba 0x584256814509ce) (w 0x56c2fb874d1242 0x53415c813282c3 0x39c04e80650292 0xf6c1f0805f0d06)) (q (w 0x12b405c828f0efe 0x5843df83cf0046 0x1a1c48c89211636 0x17dc3a787450e9a) (w 0x2184434886d0f3e 0x8e156818f00f2 0x6b203cc3110399 0xf6c0a2805f00de))) (q (q (w 0x67c3d680b9895a 0x1e7a099c2ad0046 0x8c09982ad0172 0x4ce05187b28173) (w 0x1c4042894117a9 0x39c04e809b00e3 0xf6c0a287eb00be 0x32b4256828f116a)) (q (w 0x24840cf87ad0f9a 0x2e401185f70e9a 0x1c404e4085855a 0x1f7402f80e70746) (w 0x21c425f83db028a 0x1e7c6568bbb095a 0x2e404282ad0f7e 0x8e26f80230702)))) (q (q (q (w 0x70a038cc4f007d 0x6ac5be40858c8a 0x176c05080eb010a 0x63c2d884fb084e) (w 0x17dc3a288d71232 0xeac5e1409b8976 0xfc3ba8157026a 0x26c057811d00be)) (q (w 0x2e340af802d010a 0x1d1448c818f09be 0x1d3449084a91636 0xfac25d84af0bee) (w 0x26e1de84bf095a 0x1e4c050c0eb0355 0x26e01184bf0136 0x4740a882df03d1))) (q (q (w 0x1e3c02f80ad00da 0x26c27340ad810a 0x26e2fb874d1242 0x2e625f80a10fbd) (w 0xc0c0f481510239 0x27404288811182 0xfac3c0805f0226 0x1e8405c84eb07b6)) (q (w 0x1d3447589210136 0xab401185f70e86 0x12fc05087dc810b 0x17dc3a6892109ce) (w 0x1eca042c023010a 0x2e0405187ef180a 0x17dc25f874511ae 0x24842738023010a))))) (q (q (q (q (w 0x3a011c5f70e9a 0xa84140803f03f6 0xb407e4085839a 0x2bc06880dd05ce) (w 0x1384098811c805b 0x17c08e409b895e 0x2b205cc1450143 0xfac05c80eb076e)) (q (w 0xb404d84e307b6 0x1d1448c843b013e 0x1d34490817113de 0x2092016c0230bee) (w 0xc7c04dc0cd01c6 0x1b543d8409f800a 0xb404f82cf05ee 0xd2c0068866805b))) (q (q (w 0x33c0c1823d0efe 0x1f741798871097e 0xc4416f8a9f02de 0x21a40c780850606) (w 0x17dc3a188eb0f3e 0x36156802d0046 0x138c3c083db0281 0x1f7c06684bf0306)) (q (w 0x1e84042831105be 0x17dc3a689210046 0x2502006c2ad001a 0xb6152831f025e) (w 0x1e4c06584fb01fd 0x17dc3a289190f66 0x21600684bf0146 0x12fc04280a30fb9)))) (q (q (q (w 0x232c1408944810b 0x2bc010842701ee 0x8602f811d013a 0x840f58b810f59) (w 0x1d1448c813f01ce 0x138c1ed874311d6 0x2762fb874d1242 0xedc18f894114f9)) (q (w 0x3c0fe80cd0106 0xa94140827f025e 0xf6c1888aeb00f2 0x248427183e9013a) (w 0x3404285f70e9a 0x39c01040798046 0x1efc3cf81870efe 0x21427183db00f2))) (q (q (w 0x1d0c47587451232 0x342fb874d1242 0x61409940218046 0x3401180210302) (w 0xb6188802c8043 0x39c46b8c051102 0x17dc3ef87810e8a 0x843e0817d030e)) (q (w 0x54a006c023001a 0x3ac4c7818d0166 0x860028203039a 0x632011c0571009) (w 0x1c6075898f00e2 0x3429b80210046 0x4dc01e400d855a 0xc7c2f58bec8043))))))))) (q (q (q (q (q (q (q (q (w 0xc445108aeb0047 0xdc4022837880f3 0x20e1158308808b 0x2162d182490a01) (w 0x68204ec5eb0c5d 0x27e20b80d51732 0x1d4a056c30d087d 0x24a031c14f00c6)) (q (w 0x684034814315de 0x3ec28182330186 0x11740e34069931e 0xd140268b6e8127) (w 0x2e618881d2809b 0x1a4067c98f189d 0x3c3ff8b5080d3 0x2ec02d40dd8672))) (q (q (w 0xb7c185809d043e 0xc09e81cd0546 0x21bc45982f70012 0x116c4c781748007) (w 0x1e34383804301ce 0xd1402684eb16de 0x228c459890307d2 0x114a004c0c510de)) (q (w 0x20ec0e2404d8cde 0x313c2978363001e 0x140c4c781a30466 0x12c0e7405b81f6) (w 0x105c47f82e117ee 0x12e085843b10fe 0x22a04fcbf7013d 0xa8c15285ef0602)))) (q (q (q (w 0x22cc0d8835b08a6 0xa8a05dc86f1206 0xb3c0288219013a 0x1540aa81930522) (w 0x12fc19680bb01ce 0x21fc20b80a30fda 0x246447589a117f2 0x1c1c38287090cd6)) (q (w 0x228c43789e90e22 0x22640c288b300d2 0x313c3d787cf017a 0x24843da40c5931e) (w 0x22cc0c28c050ebe 0x226406280f7916e 0x14d2062c7af0f9e 0xa7c2f7827f050e))) (q (q (w 0x10400740fd85be 0x1540aa80fd01b6 0x1c244d080bb01ce 0x1a4627886f13d2) (w 0x105c0eb8363131e 0x259a020c1851166 0x1a4451886f07d2 0x614459804110fe)) (q (w 0x1ebc3e780bd1132 0x1ebc3e780f7018a 0xc06e40419132 0x263c0348c4f1206) (w 0x1fb452d87091342 0x2264250886f0146 0x38c056400385ee 0x22034c1ab019a))))) (q (q (q (q (w 0x1fb40c084bf00b6 0x1ebc001887f00d2 0x2372001c0411132 0x181425f88a30aea) (w 0x1fb40c088b300b6 0x10400188b700d2 0x2e04001c8990f5e 0xa4413a8b088013)) (q (w 0x6340a981930166 0x30143b0866b131e 0x42400488b705b2 0x3ac3d787cf017a) (w 0x123400340418006 0x36c1104007893e 0xa04412800f00e6 0x73415282a1025e))) (q (q (w 0x167c084806a80e7 0x1cc181890d00d7 0x2e1446d82cf0ae6 0x60407584bf0c0a) (w 0x1e341f580690fda 0x1ac014407390de 0x1fb425f81e90606 0x2e14167807300d2)) (q (w 0x22dc03487ed0302 0x1ebc00180410012 0x19a001c72f1132 0xfb42dd85a30b42) (w 0xa606780548013 0x19a4148876302e9 0x39c014810d012a 0x216445580090f1a)))) (q (q (q (w 0x19943ad8a1b10de 0x5e40a680650eba 0x2f433584510fda 0x26243b086870f5e) (w 0x22dc16c88b30aea 0x228c48180030c8e 0x263e7886f00b6 0x6d4014c05b1145)) (q (w 0x191c45b87cf1166 0x1ebc004887f0006 0x313c13d400990de 0x133c266898f0066) (w 0xc22a841715be 0x62c01440098012 0xc32388b70053 0x2443f886f1166))) (q (q (w 0x5dc0268c108013 0x2639780088067 0xc004864f0015 0x1f42d2822e8017) (w 0x1a640db83070446 0x1a2c0a986570ca6 0x81c0cc833f01e2 0x10b445181930026)) (q (w 0x2c43f8bf90bba 0x534095812d0252 0x13643f681790296 0x1d6c34388eb124a) (w 0x22ac30e87610eaa 0x2f443780eb10b2 0x32bc3e782d90f5e 0x191c45b86050012)))))) (q (q (q (q (q (w 0x90416240038006 0x86c10e80350132 0x2134193831105be 0xa004c64f07fe) (w 0x105c60e40038e5e 0x75c21d810b11fe 0x2e001887f0096 0x643f6809b0059)) (q (w 0x2e437800b0006 0x30743ec81d703e9 0x29c0d04013882e 0x75c26d8439005b) (w 0x105c5cc8c1d089a 0x4c21d810b11fe 0xc085887f11fe 0x27c59440138876))) (q (q (w 0x105c60e87d903ae 0xd621d810b11fe 0xd45fb82cd0861 0x4c0fc8c1d03ae) (w 0x10ec43f841711fe 0x2c92009c0030216 0xc7c019820d074a 0x72417a8be10eca)) (q (w 0x17ac18889f51442 0xc4455582a515d6 0x21bc00180190fda 0x28842cc87ec806b) (w 0xbc058878d097e 0x4c01a88a3032a 0x22cc2a4889907d2 0xfa005c00b10de)))) (q (q (q (w 0x23fc091811f01aa 0x4e001810b0876 0x21fc45b80291165 0x4e005886f0026) (w 0x112014c0a90005 0x12cc205841102fe 0xe3453d8171095e 0x2484014887f0196)) (q (w 0x30143ad875f1342 0x1f3c16c83e91156 0x21bc2a48899116e 0xbe07281da8053) (w 0x22cc00580290025 0xa60d9887e8017 0x21bc28487ed0032 0x2e00580f30006))) (q (q (w 0x2e64031802f0059 0x105c21d810b11fe 0xbe2bc8264805b 0xd613a894512e9) (w 0x23ac01a8a690521 0x30143b087550cd6 0x12bc21d810b11fe 0x22dc16c800303f2)) (q (w 0x30744518195005e 0x10ec20b88ff005a 0x2c03887cf0216 0x1772016c0031442) (w 0x8541d988a3032a 0x9a445b82cf043a 0x32c00c87ed1702 0x1c4510802d10fe))))) (q (q (q (q (w 0x21bc00587cf0006 0xb603880028017 0x3344d4830d0645 0x9ca017c9f101c6) (w 0x34401f403585ee 0x1d4a020c123023e 0x255a022cb250272 0x4a025c9c314b2)) (q (w 0x128c5924013805a 0xbcc03c80350066 0x2aac328827f03e2 0x2e41888aeb0b6e) (w 0x21fc00c87ed0016 0x71c437800308b2 0x2e8a016c00b0006 0xc34365806d138a))) (q (q (w 0x1d4c022841d0496 0x26a44c94033964a 0x1bc08d825f0096 0x9c40198c3b07fa) (w 0x2dac4d4403387b2 0x228c281854d04d2 0x21fc019878d0036 0x2264437800308b2)) (q (w 0x71c016800b0026 0x2a009c0030016 0xa00dc00307be 0x1fb400d887f0032) (w 0x2a009c86f0026 0x400180130126 0x30c0f88a208007 0x2e28180fb131e)))) (q (q (q (w 0x7a4045835b0361 0x230449183030b3e 0x13fc0b189cf0eda 0xa2c62c85110692) (w 0x1b4438b8ab3059e 0x40426481bd0eaa 0x223445586eb0fda 0x240c30287af0006)) (q (w 0x22cc451857510de 0x4e4c78647116e 0x22dc001866d1119 0x22641d688a28037) (w 0x14140798012805b 0x248464f8899005a 0x6c302861d0ebe 0xc446886f1166))) (q (q (w 0xb6397800a8027 0x19941c340339146 0x1d543ae88eb0782 0xcc29d85750e46) (w 0x22cc44688ab10b2 0xb4c001886f0c0a 0xd600d801305ae 0xc543db873d04a9)) (q (w 0x228c481834115f6 0x268450d8665005a 0x1d543ad875d11d6 0xd42bd83e50c32) (w 0x21bc30288b31156 0x4c16b82d30f5e 0x7fc2db40138036 0x113c15d87ed0612))))))) (q (q (q (q (q (q (w 0x23ac35384c31182 0x1814455875511a6 0xc44684130982 0xb459f8032805b) (w 0x4c00d88b30f5e 0x10544cf81888027 0x1a8c51d80c10e56 0x19f438280310232)) (q (w 0x14541ae87790eaa 0x263c0c680430c0a 0x22ac42c80eb0212 0x60408080130b62) (w 0x18a43f684b90f5e 0x223433688b710de 0x18200dc72f0006 0x240a9801d032e))) (q (q (w 0x3ac084898f031a 0x1cbc00d88990026 0x13ac0de87048013 0x223445983e9096e) (w 0x832009c86f0006 0xc7c3c6808b0926 0x22cc55d8a2113ea 0x44233401b90de)) (q (w 0x1fb4456817b082a 0x72c18189410036 0x11044be859f0392 0x22ac42c807b03c2) (w 0x234c43788b3116e 0x2684332801191d6 0xd6c38287090e16 0x4c01289e109d6)))) (q (q (q (w 0x22dc1fa800906ba 0x21bc1f48003111a 0x61c3e740139166 0xc7c1098ab105d6) (w 0xa840f982f50bd6 0xc441528a210392 0x4c00188b707ea 0xbdc250807e8037)) (q (w 0x60c3e7878d01c2 0x4c00d87ed02fa 0xc45b83f50012 0xe32009c8b71702) (w 0x187200dcc0511b2 0x1c1446b88d30f3a 0x24200ec38d0e0e 0x110422783bb14e6))) (q (q (w 0x23ac0478921088a 0x30143aa875f11a6 0x223425b886f10b2 0x38408e402d8006) (w 0xfac0c189ba8067 0x12dc00e40358c0a 0x22cc4378003111a 0xcc43f401d8026)) (q (w 0x2401689650f9e 0xce001888d0b62 0x4dc53681c902d9 0x2984152804b007a) (w 0x1f3c43f80e10622 0x16c4004802d12ca 0x23ba016c003111a 0xa04150803d8606))))) (q (q (q (q (w 0x1e34029805912ae 0x22344378009006a 0xcc01687ed0006 0x472009c013003a) (w 0x1c141c6401d880e 0x12dc43788b3037a 0x2e04001802d911a 0xbc3e74033916e)) (q (w 0x137c32884b70036 0xc44688b30c2e 0x1e3402f801c805f 0x12dc172809710fe) (w 0xbc075816d0f9e 0xc44152813d025e 0xc446886f0012 0x15d41a8401d8066))) (q (q (w 0x6a400583031146 0x1fb425c80711166 0xc4468033003a 0x384547401d8012) (w 0x13ac3c6817d0f9e 0xc4449087ed181a 0x27443d82a10eda 0xbd4012859317c2)) (q (w 0xc4401182a0805f 0x7b2011ca2105ea 0x7c0e087cf0336 0x13ac3c68ab102fa) (w 0x223426f8009181a 0xfd443788b307d2 0x1fb417a81f30006 0x12040428a0c803f)))) (q (q (q (w 0x23ac4d08665115a 0x7c38287090e16 0x8c3f68105020e 0x22ac42c802f1146) (w 0x241fa802507d2 0xc4468a2103fe 0x5ca00fc86f1166 0x8e18882a111e6)) (q (w 0x12406381d11345 0x5f4456869f0cba 0x8c3f68105020e 0x1a1c4758665010a) (w 0x1f3c38887050e16 0x15e424584a1071a 0x216451081ff003e 0x15241f4888d1156))) (q (q (w 0xfd4012886f1166 0x4c45b80090006 0xf43f64013803a 0x6c3e780b903a6) (w 0x223426f8651096e 0x185c43788b30006 0x2e0445b40138026 0x7fc15d86968037)) (q (w 0x288420984730e4e 0x5c41f1809106c2 0x2304491844f1932 0x1d543af88eb1242) (w 0x12dc00d86050c3a 0x223443788ab10b2 0x4e00985b10006 0x303407080a10f19)))))) (q (q (q (q (q (w 0x1db400c892110fe 0xc0c18888c10fda 0x6c16c87cf063e 0xb3c004802d01d6) (w 0x223425b886f0026 0xd6c008401d8006 0x1a12008c8d3088a 0x268c1a180151002)) (q (w 0x5f42438049018e 0x15e424580230fda 0x7bc0a38011003e 0x274404281e30d36) (w 0x23ac1e089a10cca 0x1c14384870b11a6 0x216445b83f5193e 0xfa425b80131156))) (q (q (w 0x2234459801d0a92 0xbfa008c86f0006 0x1fb419181830606 0x1f3c2ab8bd70f1a) (w 0x185c30282d90ca2 0x137c00982cf0022 0x46001888d096e 0x56138806d00a1)) (q (w 0x12dc1ae802b0149 0x19cc0b2808c803f 0x242c388801f15a2 0x13c1f58183181a) (w 0x49c03280150f1a 0x21fc070815902ba 0x21bc13487ed0032 0x1f3c30285b1096e)))) (q (q (q (w 0x6c16982d705b2 0x4c167801d0022 0x7e001888d0012 0xc7c138802114d9) (w 0x2b42010c311054a 0x12dc0c1890b0056 0x15340cd40238c0a 0x18642b982210ba2)) (q (w 0xf5c460876711ae 0x26418182df00b2 0x541fb831f0cd2 0xec4011878d04e2) (w 0x1fb400c887f000e 0xb5c3e7801f0042 0x6c30282d905a6 0x12dc00e80110b62))) (q (q (w 0x21bc00982cf0012 0x362001c003111a 0xa444c400781aa 0x1fb2008c0090006) (w 0x21bc00480190146 0xc44c80f30022 0x260dd80038002 0x463e880750f85)) (q (w 0x2cc11985ef1611 0x424075819d02a6 0x12dc0de4013931e 0x195444d40158fc6) (w 0x6e25f83e68033 0x76431853f1109 0x2200fc0270011 0x774091402380e2))))) (q (q (q (q (w 0x7c004845d16ba 0x940388896804b 0x36c00740278012 0x334045815506ce) (w 0x28842f78777007e 0x56c15182a5189e 0x16c400f8009131e 0x15c0d2401f804e)) (q (w 0x7e004801f004a 0x9600481b30071 0x94013c07110f9 0x7c00480390192) (w 0x1bac08b40258006 0x7c0128003131e 0x1c0ee8120803f 0x17da003c459072a))) (q (q (w 0x2c3a18025900a 0x12dc0018023037a 0x155c040400b803e 0x8c4458651150e) (w 0x1f8450386e70f86 0x17d4431898f0dd6 0x2c001801f09be 0xa600480070c2e)) (q (w 0x60c07080a10f05 0x222c3598a870022 0x1bac3f08a070046 0xc00f8863131e) (w 0x1c01480090016 0x79c30e40078012 0x1bac08b80268017 0x240038003131e)))) (q (q (q (w 0x246446b800a8023 0x230418181a88017 0xc4c302800b0ece 0x4400f84b7000e) (w 0x22005c0110206 0x191405540098082 0x2eec189888b003a 0x1f0c37386b302fa)) (q (w 0x281c23488630012 0x2c4c786eb0fc2 0x1c00f84df0bea 0x7c003800d0006) (w 0xe00182ab0006 0xf0c21240078722 0x1d1446b8037016a 0x26001874311d6))) (q (q (w 0x139a005c003010d 0x363a68921096e 0x94a008c0030511 0xc088401d8006) (w 0x8e0018296803f 0x3ba013c00301d9 0xc16e40298006 0xb600182788057)) (q (w 0xc82017c00305f5 0xc19240338006 0xde00180f8806b 0xdf201ec00303ed) (w 0xc1cd403f8006 0x10e00180b68083 0x822022c0030805 0xc09d40498006)))))))) (q (q (q (q (q (q (w 0x13600183f88097 0xd3a027c00301ad 0xc0ef40518006 0x15600180e880a7) (w 0x3d200bc003002d 0xc09240578006 0x16e00180de80b3 0x34a02ec00300b9)) (q (w 0xc03b405f8006 0x18e00181d880c3 0x3a001c00303c9 0x14c00f405580aa) (w 0x11401e800e803f 0xa402c8010807b 0x17c030803c8023 0x5c3d08029805a))) (q (q (w 0xb402e8888808b 0x186014888100bb 0x8f202dc05b1441 0x1245fd80658a7e) (w 0x21e443b84bf14b6 0x1443ef4049800e 0x11403080290092 0x7e013801e808b)) (q (w 0xa6022802910e9 0xabc01680050541 0xa60148005802e 0x1fba022c0170371) (w 0x248452d87e5167e 0x1c3a2874d11ae 0x11411e85b1004a 0x13c02a4025800e)))) (q (q (q (w 0x14c02f805b0046 0x1f9401f87ee8047 0xb6c0444049800e 0x18745438307067e) (w 0x26b459e86050c32 0x229448c88d70d5a 0x296c0c887070f8e 0x8c0248181097e)) (q (w 0x1740038045004a 0xdda011c02900a2 0xfc11e80258a72 0x224402d80351136) (w 0x1400380290046 0x15d400988b2800b 0xbc0c084bf10b6 0x22dc45180170f5e))) (q (q (w 0x12f2009c0071132 0x10c015801b0b4a 0x2c8408781668047 0x12fc0c083050572) (w 0x143408a81d48053 0x2c8411282290a16 0x8c183801b16e2 0x246447580290086)) (q (w 0x1c1c38286950462 0x139c5c285830e22 0x51c026887f10b6 0x12fc46f88ab10b2) (w 0x228c00b87af0302 0x21ba00dc0070c0a 0x15c01e887f17f2 0x2e1438382cf1232))))) (q (q (q (q (w 0x60400d87cf051e 0x22dc009802f005a 0x1ebc44688991146 0x4e0038017000a) (w 0x2c2401e8b2110fd 0x12fc057801d0606 0xbc01680330302 0x22643d7801314aa)) (q (w 0x160008017000a 0x22ca006c00d1885 0x2e0402540138792 0x4e002843b0026) (w 0x6bc15b82db044d 0x297446f8ad11216 0x181425b81850ef2 0x762f88b768037))) (q (q (w 0x8f429f80091885 0x1c00b87af00c6 0x7c02c801c8013 0x2e003800b004e) (w 0x36003800d0f8d 0x541b283b9119d 0xadc16d88d311d6 0x24c448587050456)) (q (w 0x12dc0068a5315a2 0x3611e80050c0a 0x1bac00681810f11 0xb4008800f027a) (w 0x3c18181cc801b 0xb40c2801115a2 0xdc005800d0f9e 0x12dc21d800908da)))) (q (q (q (w 0x1c0098005002e 0x140098009055e 0xadc16d80828017 0x24c44858ad10202) (w 0x1343e781850036 0x2c42c88ab1146 0x12dc00986050012 0xea004c007000a)) (q (w 0x18c3d0800b80ca 0x3600380170f5e 0x2032009c1850561 0xec12e829f0622) (w 0x1c0168877131e 0x540df8c42802b 0x5611e82af096e 0x4e3e780bf0025))) (q (q (w 0x1fb400980530041 0x54459887f04ba 0x1425b8009001a 0x31b2004c001002e) (w 0x201c19582050bbe 0x2ccc5d089d10062 0x23ac490822b0aca 0x2b543f888d711a6)) (q (w 0x1d143a1874d076a 0x12dc518847b0a72 0x1c2ba86050c2e 0x295402b803c801b) (w 0x1421d802d0096 0x2d402687908027 0x5c3d780630a72 0x2d43e34015800e)))))) (q (w 0x1c4518805009a 0x1345e087ce8037 0x5400d8575001a 0x242d88005096e) (w 0x4e00080130c0a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,249),(1,40),(2,1835094),(3,229),(4,15033303137),(5,544997134341693525),(6,37783396483985289161400345),(7,9798992004),(8,117109934825512),(9,15034130529),(11,153),(12,1008874494372872279),(18,68727597834341),(22,179),(27,125358822826131),(28,123155570753623),(29,66527433515093),(32,666601472448667749),(35,8322211925),(49,15301640216),(121,1843241),(158,11208286248),(211,15033368672),(222,227055460081704),(240,1860077911878066198),(256,123159664394264),(263,116556353404969),(286,8121090120),(291,10201530392),(538,14228062292),(573,206716307120229),(683,17181155473),(885,1360031),(925,9150233644883486449689),(1026,131956697145449),(1069,563009333559541792),(1353,4612194978517433884692),(1504,37783433354953239218593817),(1569,206716307021897)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2668260 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (w 0x11ec3a1820f0379 0x1c0238877096e 0x240028047086a 0x10412340158026) (w 0x18c3d08a93015e 0xea00bc007002e 0x1c4518877100a 0x216c2ab873a8037)) (q (w 0x15d40068bc10f9e 0x16c425b86510036 0x5400b86050c2e 0x400280090026) (w 0x1400c81a68013 0x4040f0400d8012 0x4f437587e30992 0x10ec1008011001e))) (q (q (w 0xabc0168009000a 0x310c2368743006e 0x10ec1008899047a 0x2444880050072) (w 0x340128001000e 0x69c00380091122 0x2c44840018012 0x24002800110ea)) (q (w 0x2e00481a7000e 0x2c0d385390075 0x24448800110ea 0xa000c007000a) (w 0x101e6 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h44 h46 h58 h59 h63 h64 h75 h80 h81 h91 h96 h100 h115 h122
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u115 (R u91 Z3040 91) 115) 121)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2668260 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4006,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1078 21),(R Z2058 u100 100),(R (R Z3103 u92 92) u123 123)⟩,⟨⟨(R Z326 u5 5),Z4122,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u121 (R u91 Z1277 91) 121),(R u101 Z2322 101),Z3439⟩,⟨Z519,Z1551,(R Z2511 u51 51),Z3739⟩,⟨Z784,(R u101 Z1889 101),Z2770,Z3907⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4032,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1128,Z2112,(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨⟨(R u1 Z414 1),Z4144,(R u1 Z414 1),(R u1 Z414 1)⟩,(R (R (R u91 (R Z1390 u75 75) 91) u92 92) u123 123),Z2374,Z3525⟩,⟨(R (R Z615 u75 75) u92 92),(R u96 (R Z1654 u92 92) 96),(R Z2593 u122 122),Z3810⟩,⟨Z923,(R u101 Z1934 101),(R u63 Z2814 63),Z3929⟩⟩,⟨⟨⟨(R Z139 u75 75),Z4082,(R Z139 u75 75),(R Z139 u75 75)⟩,(R u85 Z1171 85),(R (R Z2193 u44 44) u59 59),(R u96 Z3303 96)⟩,⟨Z473,(R u85 Z1478 85),(R u63 Z2394 63),Z3604⟩,⟨(R Z668 u69 69),Z1724,Z2662,Z3854⟩,⟨(R u91 Z970 91),(R u37 Z1974 37),(R Z2884 u64 64),Z3950⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z4103 u100 100),(R Z189 u100 100),(R Z189 u100 100)⟩,(R u96 Z1219 96),Z2261,Z3328⟩,⟨Z498,(R u96 Z1527 96),Z2444,Z3668⟩,⟨Z730,(R Z1788 u51 51),(R Z2699 u100 100),Z3879⟩,⟨Z1034,Z2019,(R u57 Z2927 57),Z3971⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4017,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1083 21),(R Z2063 u100 100),(R u57 Z3112 57)⟩,⟨⟨(R Z349 u69 69),Z4128,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1294,Z2359,Z3467⟩,⟨(R Z533 u27 27),(R (R Z1574 u27 27) u32 32),Z2551,Z3760⟩,⟨Z795,(R u101 Z1894 101),Z2778,Z3913⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4039,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1142 21),(R (R Z2141 u44 44) u58 58),(R Z3205 u122 122)⟩,⟨⟨(R u65 Z441 65),Z4155,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u28 Z1408 28),Z2378,Z3564⟩,⟨Z619,(R u96 (R (R Z1658 u80 80) u92 92) 96),(R u115 Z2636 115),Z3823⟩,⟨Z927,(R u101 Z1938 101),(R u115 Z2838 115),Z3934⟩⟩,⟨⟨⟨Z157,Z4086,Z157,Z157⟩,Z1189,Z2207,Z3307⟩,⟨Z477,(R u85 Z1490 85),(R u63 Z2401 63),Z3613⟩,⟨(R Z693 u46 46),Z1728,Z2666,Z3861⟩,⟨(R u115 (R u91 Z980 91) 115),(R u101 Z1987 101),Z2895,Z3955⟩⟩,⟨⟨⟨Z262,(R Z4108 u100 100),Z262,Z262⟩,(R u96 Z1223 96),(R Z2270 u100 100),Z3337⟩,⟨Z502,Z1533,(R (R Z2459 u46 46) u64 64),Z3707⟩,⟨Z748,(R Z1813 u100 100),(R u37 (R u21 Z2720 21) 37),Z3883⟩,⟨(R Z1039 u92 92),Z2028,(R u121 Z2940 121),Z3976⟩⟩⟩,⟨⟨⟨⟨Z35,Z4023,Z35,Z35⟩,(R u85 Z1105 85),(R u57 Z2074 57),(R u121 Z3138 121)⟩,⟨⟨Z383,Z4133,Z383,Z383⟩,(R Z1313 u58 58),Z2366,Z3512⟩,⟨(R u28 Z573 28),(R u96 (R u91 Z1585 91) 96),(R Z2563 u58 58),Z3764⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1901 101),Z2794,Z3918⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4044,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u85 Z1156 85),(R Z2164 u122 122),(R Z3210 u122 122)⟩,⟨⟨Z460,Z4159,Z460,Z460⟩,(R (R u28 (R Z1416 u27 27) 28) u32 32),Z2383,Z3570⟩,⟨(R Z643 u5 5),(R u37 (R u1 Z1677 1) 37),(R (R u115 Z2644 115) u123 123),Z3827⟩,⟨(R Z932 u81 81),Z1958,Z2859,Z3938⟩⟩,⟨⟨⟨Z161,Z4093,Z161,Z161⟩,Z1198,(R (R Z2221 u75 75) u123 123),(R Z3311 u127 127)⟩,⟨Z486,Z1506,Z2415,Z3652⟩,⟨Z714,Z1756,(R u115 Z2677 115),Z3866⟩,⟨(R u28 Z1006 28),(R u101 Z1997 101),Z2908,Z3959⟩⟩,⟨⟨⟨Z289,(R Z4112 u100 100),Z289,Z289⟩,(R u96 Z1228 96),Z2276,Z3388⟩,⟨Z506,(R u96 Z1539 96),Z2472,Z3713⟩,⟨(R (R Z772 u75 75) u80 80),(R Z1839 u44 44),(R u101 (R u85 Z2746 85) 101),Z3895⟩,⟨(R u85 Z1060 85),Z2034,(R u121 Z2944 121),Z3981⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4028,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1109 85),(R u121 Z2096 121),(R (R (R Z3179 u46 46) u58 58) u64 64)⟩,⟨⟨(R Z403 u80 80),Z4138,(R Z403 u80 80),(R Z403 u80 80)⟩,(R (R Z1338 u92 92) u122 122),Z2370,Z3519⟩,⟨(R Z587 u44 44),(R u96 Z1636 96),(R Z2588 u122 122),Z3776⟩,⟨Z906,(R u37 Z1908 37),Z2802,Z3923⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4048,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1167 85),(R Z2169 u122 122),(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨Z469,(R u21 Z1455 21),Z2389,Z3587⟩,⟨Z648,(R u101 (R u65 Z1703 65) 101),Z2658,Z3831⟩,⟨(R (R Z962 u27 27) u51 51),(R u37 Z1969 37),Z2871,Z3944⟩⟩,⟨⟨⟨Z178,Z4097,Z178,Z178⟩,Z1215,Z2253,Z3321⟩,⟨Z492,Z1519,(R Z2429 u127 127),Z3658⟩,⟨(R Z720 u80 80),(R Z1762 u100 100),Z2684,Z3875⟩,⟨Z1021,Z2009,(R u57 Z2923 57),Z3967⟩⟩,⟨⟨⟨Z300,Z4118,Z300,Z300⟩,(R u121 (R u91 Z1265 91) 121),(R u101 Z2311 101),Z3420⟩,⟨Z511,Z1543,(R Z2485 u80 80),Z3719⟩,⟨Z778,(R Z1843 u44 44),Z2766,Z3900⟩,⟨(R u85 Z1068 85),Z2051,Z3095,Z3995⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4009,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1080 21),(R Z2059 u100 100),Z3105⟩,⟨⟨Z333,Z4124,Z333,Z333⟩,Z1288,Z2325,Z3449⟩,⟨Z521,Z1553,(R u121 (R u115 Z2516 115) 121),Z3756⟩,⟨Z786,(R u101 Z1890 101),Z2771,Z3908⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4036,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1131 21),Z2117,Z3187⟩,⟨⟨(R u1 Z417 1),Z4145,(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R (R u91 (R Z1391 u75 75) 91) u92 92) u123 123),Z2375,Z3536⟩,⟨(R (R (R Z616 u75 75) u80 80) u92 92),(R u96 (R (R Z1655 u80 80) u92 92) 96),(R u115 Z2624 115),Z3811⟩,⟨Z924,(R u101 Z1935 101),(R u63 Z2815 63),Z3930⟩⟩,⟨⟨⟨Z141,Z4083,Z141,Z141⟩,Z1180,(R (R Z2194 u44 44) u59 59),Z3304⟩,⟨Z474,(R u85 Z1482 85),Z2395,Z3608⟩,⟨(R Z669 u69 69),Z1725,Z2663,Z3858⟩,⟨(R u115 (R u91 Z971 91) 115),Z1983,(R Z2885 u64 64),Z3951⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z4104 u100 100),(R Z190 u100 100),(R Z190 u100 100)⟩,Z1220,Z2262,Z3331⟩,⟨Z499,(R u96 Z1529 96),(R (R (R Z2456 u44 44) u46 46) u64 64),Z3670⟩,⟨Z736,(R u115 Z1808 115),(R u37 (R u21 Z2710 21) 37),Z3880⟩,⟨(R Z1036 u92 92),Z2022,(R u57 Z2928 57),Z3972⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4020,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1085 21),Z2064,(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨(R Z352 u69 69),Z4129,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u28 Z1299 28),Z2361,Z3488⟩,⟨Z565,(R u96 (R u91 Z1580 91) 96),Z2553,Z3761⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1895 101),Z2790,Z3914⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4040,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1144 21),(R (R Z2142 u46 46) u58 58),(R Z3206 u122 122)⟩,⟨⟨(R u65 Z450 65),Z4156,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u28 Z1409 28),Z2379,Z3566⟩,⟨Z621,Z1659,(R u115 Z2639 115),Z3824⟩,⟨Z928,(R u101 Z1939 101),(R u115 Z2839 115),Z3935⟩⟩,⟨⟨⟨Z158,Z4087,Z158,Z158⟩,Z1192,(R Z2217 u123 123),(R u96 Z3308 96)⟩,⟨Z478,(R u85 Z1493 85),(R u63 Z2402 63),Z3620⟩,⟨(R Z694 u46 46),Z1729,Z2667,Z3862⟩,⟨(R u115 (R u91 Z982 91) 115),(R u101 Z1988 101),Z2900,Z3956⟩⟩,⟨⟨⟨Z285,(R Z4109 u100 100),Z285,Z285⟩,(R u96 Z1225 96),(R Z2271 u100 100),Z3339⟩,⟨Z503,Z1536,(R (R Z2460 u44 44) u64 64),Z3708⟩,⟨Z749,Z1822,(R u101 (R u85 Z2736 85) 101),Z3884⟩,⟨(R Z1040 u92 92),Z2029,(R u121 Z2941 121),Z3977⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4024,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u85 Z1106 85),(R u57 Z2076 57),(R u121 Z3150 121)⟩,⟨⟨Z385,Z4135,Z385,Z385⟩,Z1322,Z2367,Z3514⟩,⟨(R u28 Z577 28),(R u96 Z1587 96),(R Z2565 u58 58),Z3773⟩,⟨Z883,(R u101 (R Z1904 u69 69) 101),Z2797,Z3919⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4045,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1157 85),(R Z2166 u122 122),(R u63 Z3225 63)⟩,⟨⟨Z463,Z4162,Z463,Z463⟩,(R (R u28 (R Z1419 u27 27) 28) u32 32),(R u63 Z2385 63),Z3582⟩,⟨(R Z644 u5 5),(R u37 (R u1 Z1678 1) 37),(R (R u115 Z2645 115) u123 123),Z3828⟩,⟨(R Z933 u81 81),(R u37 Z1959 37),Z2860,Z3940⟩⟩,⟨⟨⟨Z172,Z4094,Z172,Z172⟩,Z1201,(R (R Z2222 u75 75) u123 123),Z3317⟩,⟨Z488,Z1507,Z2417,Z3653⟩,⟨Z715,Z1758,(R u115 Z2678 115),Z3868⟩,⟨(R u28 Z1007 28),(R u101 Z1998 101),Z2909,Z3961⟩⟩,⟨⟨⟨Z290,Z4114,Z290,Z290⟩,Z1231,(R Z2299 u46 46),Z3399⟩,⟨Z507,(R u96 Z1540 96),Z2473,Z3715⟩,⟨(R (R Z773 u75 75) u80 80),(R Z1840 u44 44),Z2753,Z3896⟩,⟨(R u85 Z1062 85),Z2045,(R (R (R u121 Z2945 121) u122 122) u123 123),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4029,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1110 85),(R u121 Z2100 121),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R Z404 u80 80),Z4139,(R Z404 u80 80),(R Z404 u80 80)⟩,(R (R Z1340 u92 92) u122 122),Z2371,Z3521⟩,⟨Z606,(R u96 Z1641 96),(R Z2589 u122 122),Z3778⟩,⟨Z920,(R u37 Z1911 37),Z2803,Z3926⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4079 u100 100),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1168 85),Z2170,(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨Z470,(R u21 Z1461 21),(R u63 Z2390 63),Z3589⟩,⟨Z651,(R u101 (R u65 Z1704 65) 101),Z2659,Z3833⟩,⟨(R u91 Z967 91),(R u37 Z1970 37),(R Z2880 u64 64),Z3947⟩⟩,⟨⟨⟨Z179,Z4098,Z179,Z179⟩,(R u96 Z1216 96),Z2255,Z3322⟩,⟨Z495,Z1520,(R Z2432 u127 127),Z3661⟩,⟨(R Z721 u80 80),Z1765,Z2686,Z3876⟩,⟨Z1022,Z2011,(R u57 Z2924 57),Z3968⟩⟩,⟨⟨⟨Z309,Z4119,Z309,Z309⟩,(R u121 Z1268 121),(R u101 Z2316 101),Z3424⟩,⟨Z513,Z1544,(R Z2486 u80 80),Z3721⟩,⟨Z779,(R Z1844 u44 44),Z2767,Z3901⟩,⟨(R u85 Z1073 85),Z2052,(R (R (R Z3100 u92 92) u122 122) u123 123),Z3997⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4011,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1081 21),(R Z2060 u100 100),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z334,Z4125,Z334,Z334⟩,(R u28 Z1290 28),Z2356,Z3452⟩,⟨Z525,(R u63 Z1569 63),Z2541,Z3758⟩,⟨Z790,(R u101 Z1891 101),Z2776,Z3909⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4037,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1133 21),(R (R (R Z2138 u44 44) u46 46) u58 58),Z3198⟩,⟨⟨(R u1 Z421 1),Z4146,(R u1 Z421 1),(R u1 Z421 1)⟩,(R (R (R u91 (R Z1392 u75 75) 91) u92 92) u123 123),Z2376,Z3545⟩,⟨(R (R Z617 u80 80) u92 92),(R u96 (R Z1656 u80 80) 96),(R u115 Z2627 115),Z3816⟩,⟨Z925,(R u101 Z1936 101),(R u63 Z2826 63),Z3931⟩⟩,⟨⟨⟨Z151,Z4084,Z151,Z151⟩,Z1182,(R (R Z2195 u44 44) u59 59),(R u96 Z3305 96)⟩,⟨Z475,(R u85 Z1487 85),(R u63 Z2398 63),Z3609⟩,⟨(R Z670 u69 69),Z1726,Z2664,Z3859⟩,⟨(R u115 Z972 115),(R u101 Z1985 101),Z2887,Z3952⟩⟩,⟨⟨⟨Z247,(R Z4105 u100 100),Z247,Z247⟩,Z1221,Z2265,Z3333⟩,⟨Z500,(R u96 Z1530 96),(R (R Z2457 u44 44) u46 46),Z3680⟩,⟨Z741,(R u115 Z1810 115),(R u37 (R u21 Z2716 21) 37),Z3881⟩,⟨(R Z1037 u92 92),Z2023,(R (R (R u57 Z2929 57) u58 58) u59 59),Z3973⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4021,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1103 85),(R u57 Z2067 57),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨Z375,Z4130,Z375,Z375⟩,(R u28 Z1300 28),Z2362,Z3505⟩,⟨Z566,(R u96 Z1582 96),Z2560,Z3762⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1896 101),Z2791,Z3915⟩⟩,⟨⟨⟨Z88,Z4041,Z88,Z88⟩,(R u21 Z1145 21),(R (R (R Z2143 u44 44) u46 46) u58 58),(R Z3207 u122 122)⟩,⟨⟨(R Z455 u75 75),Z4157,(R Z455 u75 75),(R Z455 u75 75)⟩,(R u28 Z1410 28),Z2381,Z3568⟩,⟨Z622,(R u37 (R u1 Z1666 1) 37),(R (R u115 Z2641 115) u123 123),Z3825⟩,⟨Z929,(R u101 Z1940 101),(R u115 Z2851 115),Z3936⟩⟩,⟨⟨⟨Z159,Z4088,Z159,Z159⟩,Z1194,(R (R Z2219 u75 75) u123 123),(R u96 Z3309 96)⟩,⟨Z479,Z1496,Z2409,Z3645⟩,⟨(R Z697 u46 46),Z1732,(R u115 Z2674 115),Z3863⟩,⟨Z989,(R u101 Z1995 101),Z2902,Z3957⟩⟩,⟨⟨⟨Z287,(R Z4110 u100 100),Z287,Z287⟩,(R u96 Z1226 96),(R Z2274 u100 100),Z3341⟩,⟨Z504,(R u96 Z1537 96),(R (R (R Z2461 u44 44) u46 46) u64 64),Z3710⟩,⟨Z765,Z1824,(R u101 (R u85 Z2742 85) 101),Z3885⟩,⟨(R Z1041 u92 92),Z2030,(R u121 Z2942 121),Z3978⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4025,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u85 Z1107 85),(R u57 Z2080 57),(R Z3155 u127 127)⟩,⟨⟨(R Z400 u80 80),Z4136,(R Z400 u80 80),(R Z400 u80 80)⟩,(R (R Z1336 u92 92) u122 122),Z2368,Z3515⟩,⟨(R u28 Z579 28),(R u91 Z1596 91),(R Z2567 u58 58),Z3774⟩,⟨Z898,Z1905,Z2799,Z3920⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4046,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1159 85),(R Z2167 u122 122),(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨⟨Z465,Z4163,Z465,Z465⟩,(R (R u28 Z1420 28) u32 32),Z2387,Z3583⟩,⟨Z645,(R u101 (R u65 Z1692 65) 101),(R (R u115 Z2646 115) u123 123),Z3829⟩,⟨(R Z934 u81 81),(R u37 Z1960 37),Z2862,Z3941⟩⟩,⟨⟨⟨Z173,Z4095,Z173,Z173⟩,(R Z1203 u32 32),Z2250,Z3318⟩,⟨Z489,Z1510,Z2421,Z3654⟩,⟨(R Z718 u80 80),(R Z1760 u100 100),(R u115 Z2680 115),Z3873⟩,⟨Z1012,(R u101 Z1999 101),Z2910,Z3963⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4115,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1235,(R u101 Z2304 101),Z3412⟩,⟨Z508,(R u96 Z1541 96),Z2475,Z3716⟩,⟨(R Z774 u80 80),Z1841,Z2764,Z3897⟩,⟨(R u85 Z1064 85),Z2046,Z3052,Z3990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4030,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1111 85),(R u121 Z2102 121),(R (R (R Z3181 u46 46) u58 58) u64 64)⟩,⟨⟨(R Z405 u80 80),Z4142,(R Z405 u80 80),(R Z405 u80 80)⟩,(R u91 Z1378 91),Z2372,Z3522⟩,⟨(R (R (R Z612 u75 75) u80 80) u92 92),(R u96 Z1647 96),(R Z2591 u122 122),Z3780⟩,⟨Z921,(R u101 Z1932 101),Z2804,Z3927⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4080 u100 100),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1169 85),Z2185,Z3301⟩,⟨Z471,Z1470,Z2391,Z3598⟩,⟨Z656,Z1712,Z2660,Z3835⟩,⟨Z968,(R u37 Z1971 37),(R Z2881 u64 64),Z3948⟩⟩,⟨⟨⟨Z181,Z4099,Z181,Z181⟩,(R u96 Z1217 96),Z2256,Z3325⟩,⟨Z496,(R Z1521 u32 32),(R Z2434 u127 127),Z3663⟩,⟨(R Z723 u80 80),Z1770,Z2688,Z3877⟩,⟨Z1027,Z2016,(R u57 Z2925 57),(R Z3969 u100 100)⟩⟩,⟨⟨⟨Z319,Z4120,Z319,Z319⟩,(R u121 Z1271 121),(R u101 Z2317 101),Z3432⟩,⟨Z516,Z1545,(R Z2487 u80 80),Z3722⟩,⟨Z781,(R u37 Z1873 37),Z2768,Z3905⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),Z2053,(R (R (R Z3101 u92 92) u122 122) u123 123),Z3999⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4013,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1082 21),(R Z2062 u100 100),(R u57 Z3111 57)⟩,⟨⟨Z335,Z4127,Z335,Z335⟩,(R u28 Z1291 28),Z2358,Z3458⟩,⟨Z530,(R u63 Z1573 63),Z2547,Z3759⟩,⟨Z792,(R u101 Z1892 101),Z2777,Z3910⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4038 u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1141 21),(R (R (R Z2140 u44 44) u46 46) u58 58),Z3200⟩,⟨⟨(R u65 Z440 65),Z4154,(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R u91 (R Z1393 u75 75) 91) u123 123),Z2377,Z3561⟩,⟨Z618,(R u96 (R (R Z1657 u80 80) u92 92) 96),(R u115 Z2630 115),Z3820⟩,⟨Z926,(R u101 Z1937 101),(R Z2829 u51 51),Z3932⟩⟩,⟨⟨⟨Z156,Z4085,Z156,Z156⟩,Z1188,Z2198,(R u96 Z3306 96)⟩,⟨Z476,(R u85 Z1488 85),(R u63 Z2399 63),Z3611⟩,⟨Z671,Z1727,Z2665,Z3860⟩,⟨(R u91 Z979 91),(R u101 Z1986 101),Z2892,Z3953⟩⟩,⟨⟨⟨Z261,(R Z4106 u100 100),Z261,Z261⟩,(R u96 Z1222 96),Z2268,Z3335⟩,⟨Z501,Z1532,(R (R (R Z2458 u44 44) u46 46) u64 64),Z3694⟩,⟨Z747,(R u115 Z1811 115),(R u37 (R u21 Z2719 21) 37),Z3882⟩,⟨Z1038,Z2025,(R u121 Z2939 121),Z3975⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R Z4022 u100 100),(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u85 Z1104 85),(R u57 Z2070 57),(R u121 Z3137 121)⟩,⟨⟨Z378,Z4131,Z378,Z378⟩,(R u28 Z1302 28),Z2365,Z3509⟩,⟨(R u28 Z568 28),(R u96 (R u91 Z1584 91) 96),(R Z2562 u58 58),Z3763⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1898 101),Z2792,Z3916⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4042,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1154,Z2156,(R Z3209 u122 122)⟩,⟨⟨Z459,Z4158,Z459,Z459⟩,(R u28 Z1414 28),Z2382,Z3569⟩,⟨Z625,(R u37 (R u1 Z1672 1) 37),(R (R u115 Z2642 115) u123 123),Z3826⟩,⟨(R Z930 u81 81),(R u101 Z1941 101),(R Z2856 u127 127),Z3937⟩⟩,⟨⟨⟨Z160,Z4092,Z160,Z160⟩,Z1195,(R (R Z2220 u75 75) u123 123),(R u96 Z3310 96)⟩,⟨Z480,Z1500,Z2413,Z3651⟩,⟨Z707,Z1755,(R u115 Z2675 115),Z3864⟩,⟨(R u28 Z1000 28),(R u101 Z1996 101),Z2907,Z3958⟩⟩,⟨⟨⟨Z288,(R Z4111 u100 100),Z288,Z288⟩,Z1227,(R Z2275 u100 100),Z3385⟩,⟨Z505,(R u96 Z1538 96),Z2467,Z3712⟩,⟨(R (R Z771 u75 75) u80 80),Z1830,(R u101 (R u85 Z2745 85) 101),Z3886⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2031,(R u121 Z2943 121),Z3979⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4026,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1108 85),(R u121 Z2093 121),Z3158⟩,⟨⟨(R Z401 u80 80),Z4137,(R Z401 u80 80),(R Z401 u80 80)⟩,(R (R Z1337 u92 92) u122 122),Z2369,Z3517⟩,⟨(R u28 Z582 28),(R u96 Z1634 96),Z2586,Z3775⟩,⟨Z901,(R u37 Z1906 37),Z2800,Z3922⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4047,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1166 85),(R Z2168 u122 122),(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨⟨Z466,Z4165,Z466,Z466⟩,(R u21 Z1449 21),(R u63 Z2388 63),Z3586⟩,⟨Z647,(R u101 (R u65 Z1698 65) 101),Z2647,Z3830⟩,⟨Z936,(R u37 Z1961 37),Z2865,Z3943⟩⟩,⟨⟨⟨Z175,Z4096,Z175,Z175⟩,(R u96 Z1213 96),Z2252,Z3319⟩,⟨Z491,Z1518,Z2426,Z3656⟩,⟨(R Z719 u80 80),(R Z1761 u100 100),(R u115 Z2682 115),Z3874⟩,⟨Z1018,(R u101 Z2000 101),Z2911,Z3964⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4116,(R Z298 u69 69),(R Z298 u69 69)⟩,(R Z1256 u27 27),(R u101 Z2307 101),Z3415⟩,⟨Z510,(R u96 Z1542 96),(R Z2484 u80 80),Z3718⟩,⟨(R (R Z775 u75 75) u80 80),(R Z1842 u44 44),Z2765,Z3898⟩,⟨(R u85 Z1066 85),Z2047,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),(R Z3993 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4031,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1112 85),(R u121 Z2106 121),(R (R Z3183 u46 46) u58 58)⟩,⟨⟨(R u1 Z408 1),Z4143,(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R (R u91 Z1389 91) u92 92) u123 123),Z2373,Z3524⟩,⟨(R (R (R Z614 u75 75) u80 80) u92 92),(R u96 (R (R Z1653 u80 80) u92 92) 96),(R Z2592 u122 122),Z3782⟩,⟨Z922,(R u101 Z1933 101),Z2806,(R Z3928 u100 100)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4081,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1170 85),(R (R Z2191 u44 44) u59 59),Z3302⟩,⟨Z472,(R u85 Z1475 85),(R u63 Z2392 63),Z3602⟩,⟨Z657,Z1723,Z2661,Z3840⟩,⟨(R u115 Z969 115),(R u37 Z1972 37),Z2882,(R Z3949 u100 100)⟩⟩,⟨⟨⟨Z184,Z4100,Z184,Z184⟩,Z1218,Z2259,Z3327⟩,⟨Z497,(R Z1524 u32 32),Z2435,Z3665⟩,⟨Z724,Z1774,Z2691,Z3878⟩,⟨Z1031,Z2017,(R u57 Z2926 57),Z3970⟩⟩,⟨⟨⟨(R Z323 u5 5),Z4121,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u121 (R u91 Z1274 91) 121),(R u101 Z2320 101),Z3433⟩,⟨Z517,Z1546,Z2488,Z3733⟩,⟨Z782,(R u37 (R Z1888 u5 5) 37),Z2769,(R Z3906 u100 100)⟩,⟨Z1076,Z2057,(R (R (R Z3102 u92 92) u122 122) u123 123),Z4001⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
