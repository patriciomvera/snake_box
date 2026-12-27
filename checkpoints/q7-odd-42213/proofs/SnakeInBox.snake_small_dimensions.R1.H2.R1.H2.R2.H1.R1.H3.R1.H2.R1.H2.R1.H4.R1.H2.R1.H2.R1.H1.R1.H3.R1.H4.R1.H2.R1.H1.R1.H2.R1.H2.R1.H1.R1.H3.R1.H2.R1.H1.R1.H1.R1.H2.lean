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
private def s2668260 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 125358687682646) (lf 57349) (lf 57349)) (lf 11879686309) (lf 1531270608053633044) (lf 3178765)) (node (lf 95118293049477) (lf 99517749035156) (lf 52232909938719) (lf 3539287)) (node (lf 17044108140563) (lf 17248526513) (lf 66527500509225) (lf 15771762704)) (node (lf 303139) (lf 663629) (lf 811091) (lf 16643981347))) (node (node (node (lf 9463472261) (lf 138553766936676) (lf 9463472261) (lf 9463472261)) (lf 11879702695) (lf 118761685926086) (lf 3457321)) (node (lf 82209907429036952849072136) (lf 12819341499) (lf 6510338129) (lf 3506533)) (node (lf 10330320810210796666888) (lf 1613893) (lf 1007723) (lf 10201423896)) (node (lf 125906229502117) (lf 7449731143) (lf 140754200363224) (lf 13087703092))) (node (node (lf 9597689991) (lf 97318524493969) (lf 1117015867454570648) (lf 3211583)) (node (lf 46732801122323) (lf 68723570745373) (lf 13134550210374361710628) (lf 3408249)) (node (lf 120407194820755) (lf 47834058006599) (lf 139104396091565) (lf 10469859356)) (node (lf 1384489) (lf 62128917192783) (lf 140754468946108) (lf 14362894422))) (node (node (lf 84122371432583) (lf 3959857203) (lf 6510190621) (lf 3244363)) (node (lf 117108525670547) (lf 139100905971869) (lf 16040648871) (lf 3383707)) (node (lf 86441664369572614550798350) (lf 12101532530700077023240) (lf 13577312605488510992464) (lf 15771877406)) (node (lf 368675) (lf 5839167571) (lf 17249018081) (lf 15033172040)))) (node (node (node (node (lf 1106053) (lf 136353804124246) (lf 1106053) (lf 1106053)) (lf 12684992677) (lf 117112082825364) (lf 3522833)) (node (lf 1171471) (lf 1556658) (lf 6376054815) (lf 3375457)) (node (lf 47830433718279) (lf 140750240579760) (lf 16712081641) (lf 85772107743256)) (node (lf 1351717) (lf 14027432133) (lf 2056403) (lf 13087604776))) (node (node (node (lf 11074117765) (lf 16644923512) (lf 11074117765) (lf 11074117765)) (lf 11745419407) (lf 136903762043093) (lf 3309867)) (node (lf 936845489248256140) (lf 12819325083) (lf 141302345441489) (lf 3285391)) (node (lf 14496768148) (lf 46734143692805) (lf 2056427) (lf 138548666662936)) (node (lf 1026915284316102788) (lf 14027448519) (lf 1007707) (lf 123157382692916))) (node (node (lf 13355835527) (lf 132503030849681) (lf 14967070875) (lf 3547567)) (node (lf 29138736029701) (lf 16980091067) (lf 125909316706469) (lf 3506553)) (node (lf 1286173) (lf 14430101703) (lf 8855504637150434525356) (lf 138548935098396)) (node (lf 89464347790445215167578120) (lf 53331750363153) (lf 210014909087838) (lf 15302418532))) (node (node (lf 92918464454789) (lf 12148170899) (lf 8389238813) (lf 3359055)) (node (lf 117108525703317) (lf 4228341791) (lf 130857454583974) (lf 3506559)) (node (lf 122056462254222) (lf 12175328519692063703106) (lf 13577312605488242360368) (lf 11274616867)) (node (lf 1433773) (lf 5839151123) (lf 3187075) (lf 16107044936)))) (node (node (node (node (lf 1597575) (lf 15772418144) (lf 1597575) (lf 1597575)) (lf 15906349229) (lf 1540282755446358038) (lf 3375385)) (node (lf 96216999387271) (lf 3557105689) (lf 123710025162911) (lf 3490145)) (node (lf 1253401) (lf 565315) (lf 132506789388457) (lf 98966247473176)) (node (lf 88253503491431971867082756) (lf 13758931085) (lf 1728691) (lf 123156577386536))) (node (node (node (lf 13221798021) (lf 138554572243056) (lf 13221798021) (lf 13221798021)) (lf 16040452239) (lf 136903762043033) (lf 3375413)) (node (lf 1543675923) (lf 9224227824150620029082) (lf 140752589619408) (lf 3441009)) (node (lf 1269787) (lf 97926681079912863791333380) (lf 62129722662957) (lf 98966515908636)) (node (lf 1324083581831888902) (lf 16040714439) (lf 1135045110511911098) (lf 131953475846196))) (node (node (lf 40133852209159) (lf 11879686289) (lf 8389402715) (lf 3227975)) (node (lf 46732801187861) (lf 12685058221) (lf 1062977070778040484) (lf 3375485)) (node (lf 86321998758028) (lf 963883583311200390) (lf 7584210991) (lf 10603749406)) (node (lf 97318121808009) (lf 132506252353743) (lf 141304224751857) (lf 16107044931))) (node (node (lf 756683911430455428) (lf 3557187605) (lf 6510338139) (lf 3473749)) (node (lf 99516339626117) (lf 12819325087) (lf 62129454227529) (lf 86871082516496)) (node (lf 18144022470673) (lf 1925325) (lf 9445818464107210014896) (lf 589859)) (node (lf 1925295) (lf 14698602707) (lf 3260675) (lf 123159530176596)))) (node (node (node (node (lf 1409359877) (lf 15301697636) (lf 1409359877) (lf 1409359877)) (lf 7449485359) (lf 122610110881991) (lf 3326241)) (node (lf 927837190414786694) (lf 171531867422760) (lf 1008928926708973774) (lf 3375461)) (node (lf 1677910025) (lf 1614019) (lf 1925227) (lf 116558433779736)) (node (lf 99517145063557) (lf 6376005711) (lf 141303956185305) (lf 131952670539816))) (node (node (lf 1543626759) (lf 62125695672361) (lf 136904298930329) (lf 3506485)) (node (lf 14161191059) (lf 68723570860061) (lf 1876069) (lf 3359091)) (node (lf 87421711769747) (lf 954875284410613892) (lf 68726792429613) (lf 116558702215196)) (node (lf 1384615) (lf 16040714383) (lf 8389500989) (lf 1597512))) (node (node (lf 22541666230281) (lf 132503030800529) (lf 6510256205) (lf 3457353)) (node (lf 86321931657363) (lf 16980091053) (lf 15638225063) (lf 3473789)) (node (lf 1302559) (lf 12101532530700077023300) (lf 16040714415) (lf 117658348077086)) (node (lf 8560081976655523119240) (lf 132506252353681) (lf 17249050865) (lf 16912449603))) (node (node (lf 95117487743109) (lf 11363464594523139899412) (lf 6510338127) (lf 3408215)) (node (lf 6641530511650192507012) (lf 12819226783) (lf 57731139051561) (lf 9664266256)) (node (lf 53328528777241) (lf 1794243) (lf 9445818463007429755056) (lf 15301640227)) (node (lf 3288703013) (lf 1744981) (lf 3391749) (lf 131955623329876))))) (node (node (node (node (node (lf 286725) (lf 14362173526) (lf 286725) (lf 286725)) (lf 12685025453) (lf 118761551708356) (lf 3244303)) (node (lf 112710479093893) (lf 103366241058964) (lf 6376087583) (lf 3178845)) (node (lf 47830433718291) (lf 12752224432) (lf 16175145189) (lf 131951059927056)) (node (lf 319523) (lf 630853) (lf 811059) (lf 16912449571))) (node (node (node (lf 10000343173) (lf 16107044971) (lf 10000343173) (lf 10000343173)) (lf 12819243183) (lf 122060287959238) (lf 3506473)) (node (lf 82209907429036952849055752) (lf 12685107379) (lf 6510338081) (lf 3539301)) (node (lf 119307280490633) (lf 46734412161093) (lf 1941739) (lf 15771828248)) (node (lf 125905692565637) (lf 5302181903) (lf 2056315) (lf 12080185396))) (node (node (lf 11208302727) (lf 132503030849705) (lf 1117015867454554264) (lf 3277119)) (node (lf 15944596496389) (lf 11658900734477227884572) (lf 13134568226422339960868) (lf 3424633)) (node (lf 981886983952629915) (lf 47833655336967) (lf 139104127590605) (lf 15771861020)) (node (lf 3288670245) (lf 62127843418185) (lf 139105000063164) (lf 15033172035))) (node (node (lf 92918464454791) (lf 3557187603) (lf 8389402653) (lf 3260747)) (node (lf 117110136283283) (lf 139100905906333) (lf 130857454813382) (lf 3408255)) (node (lf 86441664369572614550765582) (lf 12101532530700077006856) (lf 13577312605488510992432) (lf 131951999451166)) (node (lf 385059) (lf 6107603027) (lf 17248952545) (lf 15301640264)))) (node (node (node (node (lf 1204357) (lf 138552827412566) (lf 1204357) (lf 1204357)) (lf 11611185293) (lf 118761551593620) (lf 3178773)) (node (lf 9961593105863934074886) (lf 1458342) (lf 6375989279) (lf 3408225)) (node (lf 47830836371475) (lf 17181425840) (lf 16175145129) (lf 86871619387416)) (node (lf 55528894308389) (lf 15906513101) (lf 2056371) (lf 11274879016))) (node (node (node (lf 13221601413) (lf 16912449643) (lf 13221601413) (lf 13221601413)) (lf 16040452263) (lf 119311441764505) (lf 3326251)) (node (lf 936845489248256136) (lf 16845889723) (lf 123709958062288) (lf 3309935)) (node (lf 118757524668552) (lf 55530236715013) (lf 1941613) (lf 86871887822876)) (node (lf 1026919682362613892) (lf 14966989007) (lf 1007675) (lf 125356405981236))) (node (node (lf 13356032135) (lf 11879686313) (lf 16846119067) (lf 3227973)) (node (lf 46730922074117) (lf 103916399665309) (lf 130307766132901) (lf 3539321)) (node (lf 2214830101) (lf 118211393151111) (lf 9298240007368015970476) (lf 10603487262)) (node (lf 92919941079177) (lf 62127843385361) (lf 210014909087806) (lf 1925187))) (node (node (lf 92919001325701) (lf 1532083) (lf 12839492374438240419868) (lf 3178833)) (node (lf 99516071190661) (lf 4228243487) (lf 130857051930790) (lf 3539327)) (node (lf 122058542669978) (lf 1695949) (lf 13577312604388730732592) (lf 12080021539)) (node (lf 1532077) (lf 14430150867) (lf 3195139) (lf 16643981384)))) (node (node (node (node (lf 1597587) (lf 131956428636256) (lf 1597587) (lf 1597587)) (lf 15906218125) (lf 1540278906820018198) (lf 3522841)) (node (lf 96217938927759) (lf 8120606761) (lf 123710025097375) (lf 3514795)) (node (lf 18143619768341) (lf 581699) (lf 136904835899561) (lf 10201096216)) (node (lf 99517413531813) (lf 15906480269) (lf 137454121795762) (lf 125355600674856))) (node (node (node (lf 1105927) (lf 138555109113976) (lf 1105927) (lf 1105927)) (lf 8781505959783715618958) (lf 136904298930389) (lf 3391797)) (node (lf 1812127763) (lf 1548349) (lf 1859683) (lf 3457393)) (node (lf 32437673631771) (lf 125908377247941) (lf 68727060930637) (lf 10469531676)) (node (lf 11745435815) (lf 13893165199) (lf 2072701) (lf 136351522422836))) (node (node (lf 40134925950983) (lf 16174686381) (lf 6510305309) (lf 3375433)) (node (lf 46732801122309) (lf 12685058205) (lf 1044961022799544484) (lf 3391869)) (node (lf 103364630364308) (lf 40136939708425) (lf 13503521126143666798638) (lf 13087522846)) (node (lf 128104447385737) (lf 132506252353741) (lf 141304224751841) (lf 16107724912))) (node (node (lf 1155085) (lf 4094074917) (lf 53332690001999) (lf 3490133)) (node (lf 117108525670533) (lf 1564847) (lf 62129454227497) (lf 92368640737296)) (node (lf 53328528793629) (lf 1695939) (lf 8892402629997261095088) (lf 14227767331)) (node (lf 1925307) (lf 14430134419) (lf 3293443) (lf 125358553464916)))) (node (node (node (node (lf 2483101701) (lf 15772450916) (lf 2483101701) (lf 2483101701)) (lf 3154436111) (lf 122609976631495) (lf 3227941)) (node (lf 927837191354310790) (lf 1531963) (lf 1008928926708908190) (lf 3391845)) (node (lf 2214797333) (lf 1630403) (lf 893035) (lf 117657945423896)) (node (lf 125906229469349) (lf 7449747535) (lf 17181909224) (lf 136350717116456))) (node (node (lf 2617368583) (lf 62125695639569) (lf 1117015867454570708) (lf 3522869)) (node (lf 945853788618653843) (lf 33538661785629) (lf 59930162520133) (lf 3391859)) (node (lf 102815008792731) (lf 1026932878448541828) (lf 110016824868412175078228012) (lf 117658213859356)) (node (lf 11342766215) (lf 1712209) (lf 1711436586065690684) (lf 14227767363))) (node (node (lf 40133852274697) (lf 16174686353) (lf 8389402709) (lf 3490121)) (node (lf 99516071190675) (lf 16980091037) (lf 16040927399) (lf 3506557)) (node (lf 34636831121431) (lf 12101424440460528091144) (lf 1080995317913600174) (lf 123155906297886)) (node (lf 1044928033423917192) (lf 1080987069898670284) (lf 17249050849) (lf 16913031292))) (node (node (lf 95118293082253) (lf 99517816152213) (lf 53332689936415) (lf 3424599)) (node (lf 7822122132367603810436) (lf 12819341489) (lf 66528037642313) (lf 116557896908816)) (node (lf 53328528777233) (lf 1925339) (lf 1007715) (lf 876579)) (node (lf 4094042157) (lf 5704933445) (lf 3416479) (lf 136353669906516))))) (node (node (node (node (node (lf 155655) (lf 15772336214) (lf 155655) (lf 155655)) (lf 11879686285) (lf 118761551708308) (lf 3293455)) (node (lf 112711552966797) (lf 12819259559) (lf 6376054863) (lf 3277149)) (node (lf 17044108140551) (lf 140750240579760) (lf 16712016101) (lf 136349106503696)) (node (lf 417827) (lf 7315497029) (lf 1666398938913718322) (lf 98967321215016))) (node (node (node (lf 11074084997) (lf 16108052592) (lf 11074084997) (lf 11074084997)) (lf 16040468655) (lf 122060220809414) (lf 3522857)) (node (lf 97316510998665) (lf 12685107355) (lf 1585320401457250336) (lf 3309933)) (node (lf 10268868744) (lf 55530505183301) (lf 1958123) (lf 131951596797976)) (node (lf 125906229436549) (lf 7449731087) (lf 1024123) (lf 116560312827956))) (node (node (lf 13355786375) (lf 11879702673) (lf 1794139) (lf 3309887)) (node (lf 29139004497941) (lf 12685107381) (lf 130307497681093) (lf 3449251)) (node (lf 981886983818403986) (lf 12027628456416746422278) (lf 139104127590573) (lf 131951865233436)) (node (lf 3288670217) (lf 62128917192781) (lf 140754468831420) (lf 15033983072))) (node (node (lf 92919001325703) (lf 1482931) (lf 8389304397) (lf 3293515)) (node (lf 86321931657349) (lf 9298010295745849426076) (lf 130857454813350) (lf 3441023)) (node (lf 105014032031887) (lf 647245) (lf 111225344864161882050265136) (lf 136350046027806)) (node (lf 483363) (lf 5704933395) (lf 1157563659344281824) (lf 876616)))) (node (node (node (node (lf 1597573) (lf 125359358771296) (lf 1597573) (lf 1597573)) (lf 15906218149) (lf 1761367) (lf 3211543)) (node (lf 9961593105864873598982) (lf 1556646) (lf 123710025195735) (lf 3440993)) (node (lf 47830836371463) (lf 17181409456) (lf 16712016041) (lf 10200834072)) (node (lf 55528894341157) (lf 14027432077) (lf 1859795) (lf 116559507521576))) (node (node (node (lf 11074183301) (lf 16913358972) (lf 11074183301) (lf 11074183301)) (lf 12819226767) (lf 136904298930391) (lf 3211569)) (node (lf 936845489248239752) (lf 12550824091) (lf 140752589668568) (lf 3375473)) (node (lf 14496768136) (lf 55531042086981) (lf 68727060930661) (lf 10469269532)) (node (lf 1026919682631049348) (lf 14027448463) (lf 16980599003) (lf 12080472116))) (node (node (lf 891803995215036551) (lf 97318390276241) (lf 1126021967331868826) (lf 3260741)) (node (lf 46732801155093) (lf 139100906021045) (lf 130307497435301) (lf 3187075)) (node (lf 4093911069) (lf 13893165191) (lf 1957999) (lf 92369580261406)) (node (lf 128104984289447) (lf 62128917192721) (lf 210014908956734) (lf 1597547))) (node (node (lf 92919001391241) (lf 1466515) (lf 12839492371139302883356) (lf 3375445)) (node (lf 117108257235077) (lf 1432179320012783646) (lf 1908841) (lf 83572547584016)) (node (lf 122058542669966) (lf 1679555) (lf 141303419363565) (lf 548899)) (node (lf 1925293) (lf 14698586323) (lf 3227907) (lf 16912449608)))) (node (node (node (node (lf 106662426886276) (lf 136354475212896) (lf 106662426886276) (lf 106662426886276)) (lf 8707709976289488437388) (lf 1540282755446259734) (lf 3326235)) (node (lf 113810124972175) (lf 8120606745) (lf 122610245099679) (lf 3539297)) (node (lf 1677910037) (lf 680003) (lf 136905372803241) (lf 13087473688)) (node (lf 95119098552453) (lf 1695823) (lf 2039929) (lf 11275165736))) (node (node (lf 1543577607) (lf 1450033) (lf 123709622493337) (lf 3424565)) (node (lf 5570224147) (lf 33539064504349) (lf 13060772240729089523746) (lf 3482023)) (node (lf 50029859676187) (lf 117111747289221) (lf 68727060930605) (lf 13087506460)) (node (lf 11745435815) (lf 16040845519) (lf 8389615725) (lf 138550545711156))) (node (node (lf 40133852209157) (lf 11879653521) (lf 8389353557) (lf 3408201)) (node (lf 83417800140907063963435012) (lf 16980091061) (lf 1062975421309026468) (lf 3416479)) (node (lf 103364630364300) (lf 57729796874311) (lf 16175194287) (lf 10603790366)) (node (lf 792726454291169416) (lf 123709085556881) (lf 17249050873) (lf 16643981379))) (node (node (lf 9887797121271134814221) (lf 3557072917) (lf 6510338135) (lf 3539285)) (node (lf 117110136348821) (lf 1564831) (lf 66527500738633) (lf 98965710602256)) (node (lf 53328528793625) (lf 1794255) (lf 9445818464107209818288) (lf 14362001443)) (node (lf 128655344124076) (lf 14698569875) (lf 3326211) (lf 14227955796)))) (node (node (node (node (lf 4630585349) (lf 131956697071716) (lf 4630585349) (lf 4630585349)) (lf 7449600047) (lf 999917878962176198) (lf 3309863)) (node (lf 1187857) (lf 4228358203) (lf 1004422578034032798) (lf 3424613)) (node (lf 1677893641) (lf 1728707) (lf 909419) (lf 123155503644696)) (node (lf 125905424130181) (lf 5436465167) (lf 17181909208) (lf 138549740404776))) (node (node (lf 4764852231) (lf 11215841098488869093392) (lf 1008925627905638552) (lf 3211577)) (node (lf 1220629) (lf 68723570810925) (lf 13134568226422340206660) (lf 3252619)) (node (lf 120407194837147) (lf 1026937276495052932) (lf 139104396091621) (lf 123155772080156)) (node (lf 1433767) (lf 53331750412361) (lf 140754468946156) (lf 14228676692))) (node (node (lf 40134926016521) (lf 8855234388183685070992) (lf 6510256157) (lf 3162443)) (node (lf 117108257235091) (lf 103915996946589) (lf 15637995687) (lf 3539325)) (node (lf 34636696838159) (lf 99135754491495030974873608) (lf 1974385) (lf 125354929586206)) (node (lf 1044931881915957384) (lf 1080978823360118928) (lf 141303956250849) (lf 14227767368))) (node (node (lf 112710479126669) (lf 103366241173668) (lf 6510338079) (lf 3473751)) (node (lf 7822230218758660702340) (lf 17248542909) (lf 66528037642281) (lf 117657408552976)) (node (lf 53328528744465) (lf 1053962173398220994) (lf 1007699) (lf 1925155)) (node (lf 7315267629) (lf 5704933397) (lf 3547567) (lf 138552693194836))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 131955757547606) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 15906250925) (lf 972894631594852500) (lf 3375377)) (node (lf 918828891648401540) (lf 12752142502) (lf 52232641437727) (lf 3318163)) (node (lf 47830836387863) (lf 17181425852) (lf 15638241449) (lf 138548129792016)) (node (lf 811043) (lf 893005) (lf 2056419) (lf 11274838056))) (node (node (node (lf 13221568645) (lf 16643981419) (lf 13221568645) (lf 13221568645)) (lf 12819226791) (lf 123709622509781) (lf 3244331)) (node (lf 792713258540826760) (lf 16845873339) (lf 141302345490649) (lf 3211631)) (node (lf 118757524668552) (lf 55531042054213) (lf 1925347) (lf 136349643374616)) (node (lf 810742502202318980) (lf 100949364644900102929432590) (lf 8389615675) (lf 117659824472116))) (node (node (lf 11208351879) (lf 16174686383) (lf 745555) (lf 3350935)) (node (lf 46731190542357) (lf 12685107357) (lf 130307497681061) (lf 3473785)) (node (lf 981886983952621714) (lf 12027664488512300269574) (lf 9298240007368016167116) (lf 136349911810076)) (node (lf 7046832169) (lf 62128917192777) (lf 8255299679) (lf 15301640259))) (node (node (lf 84122371432581) (lf 12550840499) (lf 8389304349) (lf 3342667)) (node (lf 99516339658901) (lf 1564735) (lf 127558517047462) (lf 3473791)) (node (lf 104464276209806) (lf 745551) (lf 13577312605488510795824) (lf 138549069316126)) (node (lf 10994736881380318609442) (lf 6107619411) (lf 3162371) (lf 1925192)))) (node (node (node (node (lf 1204359) (lf 15033262176) (lf 1204359) (lf 1204359)) (lf 12684992653) (lf 1540282755446358086) (lf 3277079)) (node (lf 87420906365063) (lf 12752142502) (lf 123710025162959) (lf 3473761)) (node (lf 10256524826167014998022) (lf 1597507) (lf 136905372803301) (lf 92369177608216)) (node (lf 55528894275589) (lf 15906480325) (lf 1859763) (lf 117659019165736))) (node (node (node (lf 13221666949) (lf 136355548954736) (lf 13221666949) (lf 13221666949)) (lf 16040583343) (lf 123709622509721) (lf 3326257)) (node (lf 1204243) (lf 16845856923) (lf 1153045214564909264) (lf 3408241)) (node (lf 118757524668552) (lf 55531042021381) (lf 62129722662989) (lf 92369446043676)) (node (lf 1368103) (lf 14966972615) (lf 16980598971) (lf 15772057652))) (node (node (lf 1122313) (lf 132503030833321) (lf 6510305365) (lf 3211591)) (node (lf 29139004465157) (lf 139100906021021) (lf 1062977070778040516) (lf 3219847)) (node (lf 103914386137229) (lf 14430036103) (lf 7584211023) (lf 98966650126366)) (node (lf 128104447402121) (lf 101553901350691461298487312) (lf 210014103650366) (lf 1925315))) (node (node (lf 684626317392527492) (lf 1482805) (lf 1826911) (lf 3391829)) (node (lf 117110136316053) (lf 1564859) (lf 66528037642341) (lf 85771570872336)) (node (lf 999903581552459918) (lf 1794253) (lf 141303419314385) (lf 1597475)) (node (lf 1532079) (lf 14295916691) (lf 3252619) (lf 117661971955796)))) (node (node (node (node (lf 1089541) (lf 138553498501216) (lf 1089541) (lf 1089541)) (lf 4228259887) (lf 119311441748167) (lf 3522847)) (node (lf 96217938911367) (lf 8120508441) (lf 122609976598687) (lf 3309923)) (node (lf 2214797335) (lf 811075) (lf 1117024664621449384) (lf 10201137176)) (node (lf 125905692598437) (lf 5436465223) (lf 25233924200) (lf 15771959336))) (node (node (lf 4764803079) (lf 62125695688745) (lf 136903762026649) (lf 3473717)) (node (lf 10403094675) (lf 68723570860085) (lf 1876195) (lf 3506545)) (node (lf 10404369013426366930962) (lf 125908377182341) (lf 62129722466349) (lf 10469572636)) (node (lf 11342766215) (lf 14966972559) (lf 8389615677) (lf 589891))) (node (node (lf 40134925950981) (lf 16174686377) (lf 8389353501) (lf 3424585)) (node (lf 83418980732527781374738436) (lf 12684992669) (lf 1062977070777794724) (lf 3441021)) (node (lf 103364630315148) (lf 44535120453641) (lf 132507191861423) (lf 116558836432926)) (node (lf 1044931881915957412) (lf 132505178579089) (lf 141304224686305) (lf 16644595832))) (node (node (lf 86321394720901) (lf 33538661720085) (lf 53332690001951) (lf 3359063)) (node (lf 117110136283269) (lf 12819226783) (lf 66527500738601) (lf 13087408144)) (node (lf 53328528793617) (lf 1925327) (lf 9445818464106941382832) (lf 15033172003)) (node (lf 1417261) (lf 8043744303020015894674) (lf 3350935) (lf 15772319828)))) (node (node (node (node (lf 78582687194285503361908741) (lf 136354743648356) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 7449468943) (lf 122060287959250) (lf 3408169)) (node (lf 82209907356971112272592904) (lf 4228341811) (lf 1843297) (lf 3457381)) (node (lf 2214797321) (lf 1859779) (lf 876643) (lf 125354526933016)) (node (lf 99517413499013) (lf 6375989319) (lf 16712007896) (lf 12080144436))) (node (node (lf 4764917767) (lf 11879702697) (lf 1117012018962530456) (lf 3277117)) (node (lf 29139004465171) (lf 68723570810909) (lf 13134568226422340206628) (lf 3375481)) (node (lf 120407060603027) (lf 1630279) (lf 132507057823917) (lf 125354795368476)) (node (lf 1368199) (lf 62127843434569) (lf 1153060609606910140) (lf 14362001475))) (node (node (lf 40134926082057) (lf 1466419) (lf 8389402701) (lf 3195211)) (node (lf 99516339626131) (lf 139100905971885) (lf 15235342503) (lf 3359103)) (node (lf 86441664369572614550798358) (lf 12101532526851584983048) (lf 62129856946257) (lf 10604077086)) (node (lf 1044931881915941000) (lf 1728595) (lf 17249018097) (lf 14362001480))) (node (node (lf 112711552868493) (lf 103366241173652) (lf 6376087639) (lf 3490135)) (node (lf 7822230220957683957892) (lf 17248542897) (lf 62129453998121) (lf 123154966773776)) (node (lf 10625473221738958618640) (lf 1679437) (lf 1007667) (lf 16107044899)) (node (lf 4094009381) (lf 5704818709) (lf 3383707) (lf 123159664394326))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20d603080670029 0x3c40cf82dd0505 0x20e61328288906f 0x20ee07881990505) (w 0x104241ec5a50b99 0x15f42e6483f87c2 0x210e36a869a9083 0x1052422c391010d)) (q (w 0xb4c13f484788ee 0x212e37086769093 0x1b54369484d8ca6 0x21462c784e4909f) (w 0x101429e802f0675 0xfb42d685bd0806 0x55c152814690a7 0x212c30842a582a2))) (q (q (w 0x36c075801490ab 0x216637086de90af 0x213c357485b8da2 0x211e083884690bb) (w 0x1ec43da853d0f55 0x17542f0881690bf 0xbc417b81f490c3 0x218e21b87dc85e3)) (q (w 0x1f82432c7170fd6 0x1c5c433c7eb0872 0x1b7c37086be90d3 0x21b6367865e90d7) (w 0x21be3c684350f21 0x1b7c438c6e10d11 0x161243ac4a510e7 0x18d235cc5ff0d72)))) (q (q (q (w 0x10bc3ef46358d8a 0x1ad433e48778fc2 0x21ee2c084c090f3 0x19da43ec6d50cdd) (w 0x1a4c348487190e2 0x22062d285c890ff 0x103c441c57d0b91 0x1836306810e910b)) (q (w 0x221e39880ef0e71 0xc32444c24b03e9 0x1b84356488b84ae 0x1ecc07787fa911b) (w 0x224629e85c4911f 0xda431486870cc9 0x6dc145489383ce 0x225e134827e912b))) (q (q (w 0x38c00a489981c6 0xe8c1d288849137 0x22760c98282874b 0x18aa44fc2e70511) (w 0x1002315c1e70bee 0x17ec36f866f1082 0x1294344868b0bfe 0x22861f584048bf7)) (q (w 0xbd4451c1b70519 0x229e1368288914b 0x221c07380e90f49 0x22a6132827e910f) (w 0x18ca455c20103e9 0x1f5c00a46338daa 0x1fac21887de915b 0x1a7c35a8670915f))))) (q (q (q (q (w 0x22ce26084011163 0x22d639284ef0e3d 0xa3245bc2e104fd 0x14b438f48b98366) (w 0x22f634986729177 0x1b0a45fc45b0e51 0x21f436048c18d8a 0x23162d485cc9187)) (q (w 0x1732463c5910515 0x18a40f3457f8afe 0x223644686de9193 0x165a465c1bb03b9) (w 0x64c0ef48c39186 0x210420848cd8496 0x1d4e3a98014919f 0x17ea45bc265116d))) (q (q (w 0xb6c18645fb88fa 0x18d631a86d691a3 0x226a469c6c50dad 0x13742cf489b81ee) (w 0x235e2d285ba91ab 0xc0a42dc85b0b75 0x5246cc2270442 0x4ba46dc0e501b2)) (q (w 0x112424c48dd81ca 0x5b40b383af11bf 0x238e23a840e91c3 0x154c1b4886d0d4d) (w 0x239605586ec90db 0x1b94473c6c50cf5 0x23ae362865691d3 0x12941b088ed8d1a)))) (q (q (q (w 0x13c02e88e491df 0x79a472c65306c2 0x1bb2478c2e905d6 0xd8412888f380ba) (w 0x17b247ac65311ca 0x1c31388f78d7a 0x173405a810d11e2 0x19dc36f840f082a)) (q (w 0x5c0fb88f50bfe 0x9ac385801503ea 0xc6c144816d04da 0x1c843868723067e) (w 0x22ea05ac4750e26 0x152c190856b099e 0x239447a8359046a 0x157439186530d5a))) (q (q (w 0x22ee27f8729078e 0x1b7c2e682e70169 0xcfc27f88bb0bfe 0x16941e384750096) (w 0x8342a540b58e52 0x77a45dc4cf09a6 0x23962a58207041a 0x1c3a47ac5b10b25)) (q (w 0x17540de80b50372 0xea41d7859b06d6 0x1c5c18d83510766 0x1c6c26e804b09be) (w 0x7d205ac8d50852 0x19821d4c2cd05be 0x23de1b4800711ee 0x164c14482ab0b61)))))) (q (q (q (q (q (w 0x177c39248f984da 0x2d626e859b016a 0x198247dc3371175 0x15ec25f48fd8d7a) (w 0x2406132828091ff 0x17fe2ff867711c5 0x240e33786d50ca9 0x1132482c43d0b3d)) (q (w 0x150c268444d827a 0x241e0de81f48a87 0xb3e16782e303e9 0x2ea171c5f70be9) (w 0x160425e45f584d2 0x3c406f80148bef 0x22fc38c490984fe 0x19fa05ac5d5016a))) (q (q (w 0x37c44b467f8d26 0x242e06f88b6912f 0x243617385a30b99 0x22da487c26b03e9) (w 0x9942c9491181e2 0x245626e859a9227 0xf1c25240b5816a 0x62c27c84c0922f)) (q (w 0x246e17783069233 0x188c48ec6930cb5 0x184e2fe86128c47 0xc3418582d705e1) (w 0x24861e684a4923f 0x1e9414881b90f19 0x31e06387309247 0x17be2f785ed000d)))) (q (q (q (w 0x249611382210609 0x249e23a847d0eb1 0x24a63d183270f55 0x24ae0de890f0511) (w 0x9f2496c0310679 0xaac2c9492f84ca 0x6f40fa892b04d6 0x24ce13287ae9263)) (q (w 0x7d2312c5fd0c49 0x177c3d84935836a 0x1e6249bc7ab0a5a 0x24e63c985df0a5a) (w 0x24ee1e384ff06c1 0x17f431d493d80be 0x18ee12a80ac8bfb 0x24fe19783290fc5))) (q (q (w 0xbf44a0c1a1125d 0xd624a1c8391262 0x189c0f34945878e 0x251e0dc878a8c4f) (w 0x20724a4c57b0979 0xbd441c494b89f2 0x253e3308368929b 0xa0a4a8c2c503e9)) (q (w 0xb2c0fa49538312 0x1ad435942cb85ba 0xd624abc68f12ab 0x19524acc32709e2) (w 0xb413f495b9086 0x257e104827e92bb 0x166a4b0c5d10b35 0x1ad432c49638baa))))) (q (q (q (q (w 0x31e06680c692cb 0x1be24b3c9030801 0x258a4b4c3c7079a 0x1514268496b89ba) (w 0x17a42f3800692db 0x17a62ef859a8bcf 0x17ea4b7c4dd1062 0x9fc1938175017a)) (q (w 0xbd417e88210ece 0x105c144894305ce 0x1ed4132859b0b3e 0x13740dc879d0522) (w 0x25bc1e3882d09be 0xbd418144178fda 0x116c4b584168bf7 0xb2c4844417816a))) (q (q (w 0xf8447142cb84ca 0x250e17388389213 0x2412165c1bd0595 0x105c1fc84dd093e) (w 0xac613582b0882f 0x134a482c0170bdd 0x10a42cf496f866e 0xd441bb895092e3)) (q (w 0x167c13f82090852 0x226c0de82651202 0x25ce26e804b0636 0xb2c4bac4630e71) (w 0x1ff43fb804b0636 0xb2e20b896b12e6 0x105e05a84171246 0x2a2491c13902a5)))) (q (q (q (w 0x944054497380f6 0x238617a88e092ef 0x21c620a88710949 0x11d43c7497988ea) (w 0xfbc136859292f7 0x38409c80ba92fb 0x1eaa4bfc3ef04da 0xd8419084f11176)) (q (w 0x47c370865306b6 0xddc20a89790cee 0x1ec41e3847506d6 0x41c470874e86b7) (w 0x1e9c3d185df06b6 0x127c26f84dd067e 0xecc165896b016a 0x23843a642cb8692))) (q (q (w 0xd6e1a483b30372 0xd6a4b5c49f020e 0x1e641e384a502ea 0x19dc37086890372) (w 0x127c19f896b082a 0x251c1a4897b0f1e 0xb2c14885df0372 0x2d626e859b016a)) (q (w 0x2d418d897106a1 0x2d602584dd082e 0x240413f820912a1 0x215c13282cb837a) (w 0x208419088ba86b7 0x13fc329895906b2 0x19dc41886e1078e 0x1fb43ce89090bbe))))))) (q (q (q (q (q (q (w 0x166c2ea87fd1016 0xc6c19f835106d6 0x10c42cf44178096 0x2d40dc841712d7) (w 0x167a20bc4dd09be 0x25ac1a84979886e 0xc6c4bc841706ee 0x105e05a84dd0096)) (q (w 0x2ac053838d07b5 0x260609c8166871b 0x23861a883b311c1 0x23824c1c45b082d) (w 0x25e42cf87570862 0x127c26e804b0636 0x107a470c983016a 0x25ac3f7498387d6))) (q (q (w 0xabc1568592930b 0xc6c1bb8350855b 0x23c40fb892a855f 0x1a4c374883d05ce) (w 0xaf42dd46918d22 0x79c2a988f18a6a 0xbac17486a70c52 0x172441e86cf0d0e)) (q (w 0x1b44372865f0cca 0x114437086c506d2 0x105433b867b08be 0x1dcc3dd87f50b4a) (w 0x1fe20f3c47d08b6 0x56c25285df078e 0x117c1b4498788fa 0x17b435e86611313)))) (q (q (q (w 0x23e400a8017000e 0x19ec47183df07ce 0x261c2e686e50d8a 0x1fd423e85a50b66) (w 0x43408587730f76 0x19941f389888bdb 0x18a433b868711c6 0x17b434486910dc2)) (q (w 0x1eec3b987dd03ce 0x137c19f845b0fea 0xabc470847d082e 0xd441ca837512f2) (w 0x12c18d80b509ba 0x79c22d87ee83cf 0x105c05a84dd12f2 0x79e05a84dd12d6))) (q (q (w 0x262157c04f0249 0x13744b543958452 0x116c3d245ed816a 0x25e40f384170c53) (w 0x25420f3c4dd016a 0xddc1ad441785a2 0xc6c05a81e706a2 0x241a05ac04b0bda)) (q (w 0x158a0f3c2d1058a 0x154411b85c9111a 0x2d605a891486b7 0xd7a2f6c4390b3d) (w 0xfac20346238c46 0x130c13985ba8cc3 0x26a348c69b0da6 0x8040d448e18452))))) (q (q (q (q (w 0x9f418680f1120f 0x1d3a48ac2d304fe 0x41c4a8c28d05ea 0x94415181f492d7) (w 0xc2c1838287048a 0x261e216859c8547 0x16fc2c5820104f9 0x21540904989840e)) (q (w 0x262e1e5836090ab 0x4ce09981351125 0x172409ac88d0ad1 0x2636132828a911b) (w 0x10cc2ce498f8f66 0x166a4c9c5e11323 0x139a4cac5090bba 0x26662828997896e))) (q (q (w 0x9724cdc07b02ad 0xc2c18382250406 0x13ac3d785e10546 0x704143858f04ca) (w 0xd8a151c9950522 0xa8a481c4011206 0xb5c0a942a385ea 0x19b420080bd018e)) (q (w 0xf8449486770dc2 0xdd43d2883f028e 0x16742ad84330912 0x1d3c11785e103ea) (w 0x9ac27587af12d6 0xa2c2c7826d04ca 0xa8c4ca8999051a 0x17844c342a38522)))) (q (q (q (w 0x261c4c687a6933b 0x234c34e499f8bc2 0x267a469c4c30b76 0xa444c782a30522) (w 0x26743d342a3852e 0x267e100830c931f 0xbbc20b81f5125e 0x261c4028839044e)) (q (w 0x257449749a18bc2 0x263a4d1c26512bb 0x269615182911342 0xb2e13288290595) (w 0x20a401681e7125d 0x10820f3c7b30596 0x51c0aa49a787e6 0xfac1f880fb1353))) (q (q (w 0x10024d5c9a70842 0x1fec43dc32710f6 0x19c434d89ab084e 0x188430f86b50daa) (w 0x62440f84f90392 0x7d449781a10416 0x89c17a82ef082e 0x2f441481af1072)) (q (w 0x79c3f5805f0fd6 0x79e3d981110596 0xb2e2ba84db0af1 0xa444d281e71011) (w 0x20f20f3c2a3052e 0x6fc44d44db8dca 0x99413f87d7134b 0xa443d98227082e)))))) (q (q (q (q (q (w 0x20ca4d6c2971052 0xc3437285db107a 0x1fec41f867b0d8a 0x12244978201135a) (w 0x105c3b281f5020e 0xb9c11382f505de 0xa5c14887b31052 0xa5c14887b31072)) (q (w 0x1be24d6c1e70546 0xfda02cc05f00b2 0xdec3e785930172 0x24bc48084170a52) (w 0x20b420b49af84ca 0x267c0d449b185aa 0x26c44d9c9a3133f 0x9fa4dac5e108ce))) (q (q (w 0xc9c20b8401017a 0x19c44da873f0e86 0x17c0e486210d6a 0x141448a84ed035e) (w 0x13644d7818904ca 0x10cc0de859b0382 0xf8420685e10b3a 0x26ce20b89b28c43)) (q (w 0x26bc28286210fce 0x6f42cd81c109b2 0x10342f0859d0866 0x18843fb89b28c43) (w 0x6f426c8505135e 0x10cc2cd840d0382 0x1e9226cc5e10b3a 0x1ed42ce843308ce)))) (q (q (q (w 0x7d416b82d90e62 0x18863d785e105de 0x26be16382d703e9 0x26ce26c86210511) (w 0xb643d284670f69 0x16442ce89310866 0x26bc39889b30b1e 0xa4426c87af0bc2)) (q (w 0xf2c37a4931837a 0x194c186836304a2 0xc9c41f86770dc2 0x1e8c3d587a500be) (w 0x13b428284330f62 0x12242cd859d132a 0xbbc3a781f5020e 0x19de3d785e105ea))) (q (q (w 0x13644988925060e 0x26b4498c2910bc2 0x9f20f3c2a303ce 0xa8e0f582670352) (w 0x13664c684d91341 0x196632c88790825 0x13e419386230391 0x7d43fd81a1103e)) (q (w 0x9fc17781891136 0x6f420b883904fa 0xcfc4c681af0096 0x136441482650636) (w 0x3c4456462380be 0x21e6233874701be 0x156a4d0c04b0515 0xa5c31149ad8762))))) (q (q (q (q (w 0x26ce10581568c47 0x79c26c86230fd5 0x19641af44d9852e 0x1eac3d2832707c2) (w 0x13b4282843312d6 0x263c2cd859d1262 0x1ecc2f081e7067e 0x17c14b829109b2)) (q (w 0xbcc310867683cf 0x13640f387a28c43 0x12dc27241e78522 0x188e216859e89b3) (w 0x9e232cc6c50d61 0x1ab42b44677857e 0xc3417989ae8d63 0x26bc48d49318616))) (q (q (w 0x24c4129824703ea 0x1a76362869c92d7 0x16fa4dac8b10979 0x169444649b78a56) (w 0xf4424784ae911b 0x26e61dd84b0895f 0x13aa4ddc52d0b75 0x6bc2a689bd867e)) (q (w 0xf2c0e4856506ba 0x26e42b5435d80ba 0x26e636a86af0acb 0x234e193852d11a5) (w 0x1a424dfc2511261 0x1694193852d1372 0x26e64df81f48d23 0x26fe21084dd0515)))) (q (q (q (w 0x1b7c37086ad0ac9 0x1f7c3aa8489107a 0x1c22b2c6910a5a 0x4a414580430046) (w 0x15ec2e64691825a 0x270e2f0859c9383 0x1ad434f49c58872 0x4b40118128938f)) (q (w 0x272e282859e9393 0x17762ee85090b41 0xd8c2b586590cad 0x254a32bc05d0796) (w 0x130c4a9c2b3017a 0x1a6c4e6c5bb0802 0x1ad436a86d90ce2 0x2732359c6b30d5e))) (q (q (w 0x1b4e337869b0da6 0x105c17882210615 0x94417849cd85a2 0x8ca4e7c307061a) (w 0xbc412289d18126 0x273c1688417139a 0x12244a185cc939b 0x1b5437189cd0e16)) (q (w 0x1acc2b1854d0da6 0x14b41f087230b4a 0x14b419386570dda 0x17042c5827e8d67) (w 0x273620080bd0da7 0x6242c589b70985 0x267a4dbc28304fe 0x17042c5827d005a)))))))) (q (q (q (q (q (q (q (w 0x19cc34986a1136e 0x1acc39482d5139a 0x1c641f0871f064e 0x1c6c27685050e4a) (w 0x166c4ca843310d2 0x70424f859d130e 0x26e2359c5e10b2a 0x344384830705e6)) (q (w 0x19c41ae84010dda 0x1ad430f86550d5e 0x130c34d869f0daa 0x161c2d785c50a56) (w 0xf8439287230b82 0x267e38f818b064e 0x88c10282a903e9 0x24c40ab8153060e))) (q (q (w 0x119c2008709017a 0x130c34f86b50ce2 0x62c4cf87290a5a 0x1c641f0871f064e) (w 0x1c6c27685050e4a 0x166c4ca843310d2 0x165424f859d130e 0x1acc38885e10e46)) (q (w 0xbcc12981f48d3f 0x1ad6183830d05de 0x26ba31cc63904f1 0xa1a4cfc931048e) (w 0x163c1ae49d3837a 0x195435782870dda 0xbec0de82450c3e 0x1a6c49889af0daa)))) (q (q (q (w 0x14b423384c30e12 0xd76193818b0e46 0x19cc12f86930c71 0xbcc0de8401050e) (w 0xb2438481f501a2 0xd7439482d905b6 0xf8438f818b064e 0x1c6c27685050e32)) (q (w 0x261c2cd843310d2 0xacc4ca87250b3a 0x178435987110d3e 0x127c2ca89c50e46) (w 0x9944e9435d83ce 0x18e620b861f85e6 0xa4c38886738e46 0x212c35f469f8e4e))) (q (q (w 0x21a643585968d67 0x1ace2cb86b30821 0xbcc4e9498787c2 0xa4c30f8710932b) (w 0x275617781f493a7 0x245418389d78342 0x20f248ac92f04ca 0x2766244886990d2)) (q (w 0x276e149898d0e21 0x165a4eec265050d 0x119c38449df8d82 0x1c5400a80df13c3) (w 0x67c132827f037e 0xbbc0fa89db125e 0xa4c38889d30e46 0x278e2ed830c93b7))))) (q (q (q (q (w 0x1c644f2c4271305 0x8044f1872913b6 0x11bc244871b125e 0xbd438582930e22) (w 0x274c39182ef03ea 0x2e44d0801493b7 0x23e24f3c41f0846 0x123420d801509be)) (q (w 0x1c6c4d589e71342 0x1c7c27b88688837 0x1c8c0fa892f0342 0x278c39444df8e4e) (w 0x7d4497820109be 0xb9c17789db0e46 0x1a7c4e982930e22 0x9414144df8e4e))) (q (q (w 0x4ec0a9469f8046 0x1c4426f883891f3 0xd740f387270526 0x26ae0df885689bf) (w 0xc7418f837911e9 0x274e26a881e91eb 0x20b24edc53d0b7d 0x14a429189e98b7e)) (q (w 0x24bc186820103ea 0x10bc09649eb9362 0x164c42b83f70086 0x14a41bd85270f9e) (w 0x3bc10081f513db 0x22a4497830d01b6 0x119c3fb49ef84ca 0x215a4f9c43513e3)))) (q (q (q (w 0x27cc094812d0086 0xb4c20b87cf0e86 0x27b242bc9eb13de 0x26aa4f6c0ef01b6) (w 0xbf445489ed11ea 0x99417788570bb6 0x215e4c68839044e 0x139a455c2231155)) (q (w 0x1b242cb48f5808a 0x27b632d86931357 0xbbc2d985db13d5 0x9c26949eb85e6) (w 0x27ce244898693df 0xc2a4fac3cb06c5 0xb8c00349f7844a 0x12dc28184e685c7))) (q (q (w 0x27ee10384d493f3 0x20724fec247082d 0xc1a4ffc4fd09ee 0x20cc2ed82d513d6) (w 0x4b4021828a93d7 0x280e0df828a9403 0xc3418582f3082d 0x281e0de828c940b)) (q (w 0xa1a504c1a50501 0x187c0fa4a0b8456 0x257c1404a0d8b5e 0x196632c86c292bf) (w 0x5b2507c2e7050d 0x284617c828d0452 0x2812509c2210519 0x285639182350bb6)))))) (q (q (q (q (q (w 0x994391863904fd 0x67c4ec841a942f 0x1c2c0fa827d0416 0xb9c17a82ef082e) (w 0x1c5441c828b0c3e 0x1ca450b82650e46 0x1bb411d8724833f 0x276611a83028837)) (q (w 0x1c7a0cfca15033d 0x9f405e81a110f6 0x109c38b871912be 0x1c2c0fa84890e36) (w 0xbd417782f310d2 0x1a6c33989d905ce 0x165c36086d50cde 0x9940cf8a150e52))) (q (q (w 0x71c0e182970e46 0x20c20cfc85709be 0x1fe20e3c7070476 0x20ba337c6fb0476) (w 0x19ce2f187050476 0x1a6e0218047014d 0x27aa50ac8290c71 0x20fc33d86c509b6)) (q (w 0x1fea26dc1070912 0x99413f84db134a 0xbd43b282e70fae 0x1a6c33944db93b2) (w 0x21e400780fb122a 0x9f4016820b13d6 0xbbc0fa823504fe 0xbcc132828b1052)))) (q (q (q (w 0x3ee1fc81c113b2 0x9fc21089a11135 0x3ec3fd842707d6 0x99414584db1012) (w 0x3ee50a87d70e4e 0x105c4d889f10e85 0x187c219830d05a6 0x8d407d85e11386)) (q (w 0x3ee0cf885709be 0x67e1798a130615 0x176c16c82c903ea 0x136e07d82930f5e) (w 0x24c44d782231425 0x1ebc233873109bf 0x215e28087a28ce7 0x3ec26d86730f69))) (q (q (w 0x24ac14646738526 0x1cc444dc2d710f3 0x1ebc33982fd08ce 0xa4c07d84db0f6a) (w 0x21a423784ac8ce7 0x54021828d05ce 0x4a409689c901ba 0x24563d284350f42)) (q (w 0x374495c0430029 0x4a409689c9051a 0x10d442b891505fa 0x1ed43d086730f4a) (w 0x136e14980fb09b6 0x19ce16c82c903e9 0x9b421080450029 0x168c2df48578b22))))) (q (q (q (q (w 0x1ed436286e50b9a 0x81c2cb88690d86 0x1d3c0fa84fd0912 0xbd417782f30f62) (w 0xc3418386b505ce 0x136c07d82930f5e 0x21a4244874e8d87 0x24aa48ac2e705ea)) (q (w 0x24a2495c12d1392 0xf2c1b1832109aa 0x81c37a87a300ba 0x8840fa82510402) (w 0xa24146858f04d6 0x1a4c32d89150606 0x136c3d785970d92 0x1ec427e85db0f6a))) (q (q (w 0x3ec14986c30bc6 0x136e25b84d48443 0x37449589150519 0x8843d284350252) (w 0x178c3da87b109fa 0xa4c3d086c30bb6 0x81c2df422181f6 0x1fc1ea89768cb7)) (q (w 0x7d41be88e100e2 0xbcc021848d091e 0xa2c4f382f505de 0x4b44e488570512) (w 0x1e9c349c42f0252 0xa4c3d087af0442 0xb92110c0fb0382 0x207a361c1e903de)))) (q (q (q (w 0x119c3a344db89b6 0x19cc41989af10af 0x134248ac829033e 0x100c1e9833b0a06) (w 0x13aa4bbc7d70962 0xf2c44689a58a9a 0x20bc27f823b13cf 0x1224104821112ee)) (q (w 0xbbc2c7876503ea 0x11438287eb05ea 0x20d4146828b118e 0x1fec06e892b002a) (w 0x4a409689c9122a 0x67c33988330fae 0x1fea48ac2211052 0x20cc48a843508ce))) (q (q (w 0x20a44d786730e8e 0x171248ac221033e 0xc1c17781f5040e 0xc34414819f12ef) (w 0x274a4f5c221122a 0x163c20085650642 0xf843f5869109fe 0x22ac11a840d0382)) (q (w 0xbbc0fa820704a2 0x4a405e830d033e 0x173436f86e10cda 0x169441486b5105e) (w 0x1d9424489eb1066 0x245418382e705ea 0x159611080fb0f66 0x1fac2c784ff13cd))))))) (q (q (q (q (q (q (w 0x24ac00a828b008a 0x20cc2b287fb01ba 0x4a409689c913d6 0x1ad441782350fae) (w 0x1c1417a87650912 0xc1c17781f504a2 0x24541868829033e 0xc9c26d45658442)) (q (w 0x1b8432983630642 0x20cc2d285cd0dbe 0x13fc02e83cb0b8a 0x159421a88670ff6) (w 0x122412882070e0a 0x22ac417876503ea 0x1ad417382f505de 0x127c48a830d060e))) (q (q (w 0x136e110819f1052 0xa24146826d1255 0xf2c4d285688acb 0xa2c382858f0476) (w 0x10c022806109fe 0x119c3a388db0fd6 0x1b84356812d0252 0x169424485cd0dbe)) (q (w 0x1a463eb856505ce 0x14ac0c480730429 0xf2c2dd82790146 0xafc0b8825f0476) (w 0x1d1c14587050fd6 0x374074892b106a 0x181c31886910ff6 0x173436f86e10da2)))) (q (q (q (w 0xbfc3b281f50912 0xbd417782f305fa 0x2f4027856505ce 0x1f5c4148129025a) (w 0xbf444d40a38b4a 0x6fc46d41719052 0x23640fa820502ae 0xa24146830304d6)) (q (w 0x1c22b2c7d71052 0x4940ab802100f6 0x48c0a9460791b6 0xee41ba804d028e) (w 0xa2c2c784eb0ab6 0xcfc303800f037e 0x1b94362867b081e 0xbbc17985cd03ea))) (q (q (w 0x12240b8856505ce 0x1f5c41481c102b2 0x176c41985a50bc6 0x5c621a87fb07c2) (w 0x11c4d7860703e9 0x5ac14682290276 0x5c43b282f502da 0x129c3fd84670e8e)) (q (w 0x20cc41780a3086a 0x70426d85db0bc6 0x3ec3d987d71052 0xbd414640a38442) (w 0x28c349880882e3 0x8840e088290fae 0x8862d288d28147 0x20f226dc6490c2d))))) (q (q (q (q (w 0x2714051456590b6 0x1c4414b87b28147 0xa4c14887268c0f 0xc2a303c6070c2f) (w 0x17840f382350c42 0x3ec05186070e22 0x3ec0518607131e 0x19cc233872883cf)) (q (w 0xc3449882f30e12 0xd7411a87230616 0x181c2f089910e32 0x79c051829101f6) (w 0xda447e864a8147 0x13f43f440fb8662 0x27f435a41e78a02 0xb54369435d940a))) (q (q (w 0x1fb419388208c43 0x19ee244883c8c97 0x1a46014820b0351 0x2382349c02b1089) (w 0x11c1ca46c5808e 0x16c629485b0872b 0xfda1a8c31b06a1 0xc6419c43f7863a)) (q (w 0xcee18c833a8673 0x156a19ec3190679 0x148c2a3455b8a4a 0x152629185488a8f) (w 0x24b22a5c5230a95 0x14944d646d38632 0x1f5e07388488dbf 0x6c229dc51b0a75)))) (q (q (q (w 0xc4419841838306 0xcc618983468363 0x6421a2c3130689 0x14742a941918302) (w 0x12d628f84b4868f 0x23922a9c2df1311 0x13c411048358a46 0x21161bc88528443)) (q (w 0x195a1d2c4850749 0x17cc00346578476 0x17ae2f580068be7 0x7a003c5f1000d) (w 0x19741b4401f8bf2 0x17e632f83688be3 0xda232ec66306d1 0x199c1b4465f8cca))) (q (q (w 0xe9e33483a686d3 0x161225ac6970969 0x1b841d345858d76 0x7e36a801e874f) (w 0x18222c2c6d50b09 0x1b342f846098c92 0x17ae36785ea8be3 0x186a2fcc6cf0bf1)) (q (w 0x1af4328461b8d7a 0x1936354864c8c93 0x1972003c6a9000d 0x1a1c30246518d52) (w 0x17ce34385f28c0b 0x185232ec6870cbd 0x191c30c46158c8e 0x18be323862e8c33)))))) (q (q (q (q (q (w 0x52323c7cf0029 0xc7400a437386e6 0xc6618c8014863b 0x5232fc76f0029) (w 0xc3c00a46638f9a 0xc6e18d8014861f 0x5218fc31f0029 0xde400a436d86da)) (q (w 0x19963c4801486f3 0x52333c7c90029 0x1ef400a46698f72 0x1a5e3ed80148d0f) (w 0x52354c7d30029 0x1c5400a46bb8f82 0x1b363e280148d7b 0x52367c7a10029))) (q (q (w 0x1cd400a46d58dee 0x4e009837c802b 0xdf2006c00d06f9 0x61c25a40118022) (w 0x12d61b7884486fb 0x130a32bc4ff0cad 0x13dc3f146e18316 0x940d446f78a02)) (q (w 0x22b238ac28112be 0x20a400680110026 0x1dbe0dc84e68e6b 0x1e262a482110b81) (w 0x1e860cd82690501 0x1ee606e80ed0cc9 0x10541f483430bdd 0x66414043e98822)))) (q (q (q (w 0x1ec427787aa8f7b 0x13bc27d87e28f83 0x1fcc27a87dc8f8b 0x231c0db831c8f93) (w 0x1e263c485bc8f9b 0x1f3e3d184f50f55 0xf2c2cb86590ad5 0x6e4272465989f6)) (q (w 0x91412889d48fa7 0xc2a3edc30d060e 0x19cc122884585e6 0xc8420448498fb6) (w 0x99c016827c90a7 0x88c0fa82a38546 0x188418683070aa6 0xa0c34881568aa7))) (q (q (w 0xf941f188f68d23 0xf961e3836287c7 0x154a42dc4290b39 0x8340d4455385aa) (w 0x162c13e827f005a 0x9fa44dc5c50b82 0x7d2151c2670546 0x2312469c251048a)) (q (w 0xf141b448db88e2 0x37c34343c58782 0x12541f8844c91c3 0xfcc05d444d8b5a) (w 0x234c38248e584d2 0xa8c46948f79052 0x1974352853a91fb 0x1a9617a82888a77))))) (q (q (q (q (w 0x245643e80bd0801 0x101225dc4bb0d71 0x1164449492b81ea 0x173c2e6854f0b56) (w 0xba42e6492d91b6 0x61c25f87789313 0x136c0af498f8302 0x14b425e49ad8dd6)) (q (w 0xc4418b87c70fb2 0x14842dd882a93a7 0x16944dd49d58a36 0x27ae3fe87f313cf) (w 0xc32315c62b0789 0xac19d49f18bca 0x8642e549fd8722 0x17c43354217842e))) (q (q (w 0xbe617c89d08433 0xda2335c51f097d 0x271c363462f8c5e 0xb54169874893a3) (w 0x284e16a88a8940b 0x130a50ac2d5125d 0x172250bc383070e 0x12f250cc5210a3a)) (q (w 0xfac2044a1b870e 0x12941cd85c8943b 0x146c335439b88f2 0x14e40fd85ba8cd7) (w 0x25264a485ba8a73 0xc6250fc3bd06c1 0xfac4954a218062 0x4c00886669257)))) (q (q (q (w 0x11f44344a23801a 0x289e48e86c8944b 0x28a61f580f50811 0x12f2515c2e70b99) (w 0x7d2516c51b0a3e 0x6f42724a2f8546 0x4435d4a318aaa 0x28ce4028013001a)) (q (w 0xd8a51ac2f30609 0x28ba476c4a511da 0x3d44544a2f8752 0x1aac1a34a3785a6) (w 0xa9e15382a29473 0x16fa51dc0e30809 0x11f43b34a3d8b5e 0x24bc4d181a8947f))) (q (q (w 0x11e4238865c9483 0x11e4238894e9487 0xfac2148404948b 0x252e27f894a948f) (w 0x2402524c32111d9 0xc9c4764a4b81ee 0x94c12381f4949b 0x10942c684e6949f)) (q (w 0x294e1a7842094a3 0x295607a80f70029 0x2952496c5511259 0x8342e14a5581c6) (w 0x29661f9831c94af 0x1cba52dc07d02ad 0x642495c78d1256 0xe3c19d41918c36))))))))) (q (q (q (q (q (q (q (q (w 0x11ee23d84a48c37 0x165a52ec1b3050d 0x167252fc68d1182 0x21fc3644a618862) (w 0x2996077827e94c7 0x1292533c0e7116d 0x262534c17d0792 0x29ae0b58169045a)) (q (w 0x1992536c5d30b39 0x10e45364a6f8086 0x29ce29e85bc94e3 0xc1a53ac20704b9) (w 0x29de17a819f0ce6 0x4b421080450f71 0x171253cc3eb0252 0x67c339830d14ea))) (q (q (w 0x211253ac7971092 0x1ad41648673149e 0x1e5c2ed8a7514f7 0x29f6073812894eb) (w 0x29fe24f886f0259 0xb9c17a867b0e99 0x19940df8a81851a 0x1afc06c80e510b2)) (q (w 0x1e3c23385970e5e 0x29d43ce812d085e 0x29fc4e2879b024a 0x13ec2f6879a94ff) (w 0x1e2c3cc8a7f09da 0x119c4cf872e94ff 0x1e742f18797133f 0x178c3cb86b514ea)))) (q (q (q (w 0x1e5c4cf86b49507 0x127c096886f0bc6 0x267e53f8a750f3a 0x1e5c23384df0e5d) (w 0x29fe17a830689bf 0x10433244df89be 0x54c09c816d0042 0x119c39782f502ae)) (q (w 0x26bc114828c950b 0xbf4233816d0e5e 0x48c26f84a7150a 0x29d43ce899f0f2e) (w 0x199402181708453 0x1e74233872f01b2 0x4a44e4899f14ea 0x241433242298452))) (q (q (w 0xa240fb826d0c4e 0xba4146804310f2 0x43408582e705d6 0x1da43cb89f310d2) (w 0xba624487950f0e 0x1d3417489c50f35 0x29d43ce899f0452 0xba6193835e8453)) (q (w 0x137e114899d0f1d 0xa24146826d14dd 0x21a417389059392 0xcfc2114a6f885e) (w 0x10bc4cf804f06c2 0xeec2554a858f16 0x2474537846f150a 0x137c3cd85970d92))))) (q (q (q (q (w 0x267c114878f085e 0x23d2114ca750f3a 0x2a0c3cc44ab8086 0x13b42f6879b09f6) (w 0x2a02114c78b0452 0x216409487b90086 0x4a226fc5970d7e 0x1e4c25b84ab0f72)) (q (w 0x1e3c26f84ed09ea 0x267c53a879d0f16 0x127c114886f0f1a 0x21bc3c68a790f36) (w 0x1e344c9849f0452 0x28043dc42298452 0x21644d285ce89bf 0x11d4437c4a50d12))) (q (q (w 0x1bcc173817b0792 0x184022878b051a 0x1e3c096858f0086 0x8a43c88a7909be) (w 0x4a4074872f0f72 0x1ee623e874c89bf 0x167247ac1bf0519 0x14ac25e49938baa)) (q (w 0x165c53184a4933f 0x28062c88288934b 0x298e3c984ef0f31 0x4b2537c58b1405) (w 0xb6443c4905920a 0x13ec2cb4a758f2e 0x2a062ec8a7a94f3 0xf1c4d24a838f32)))) (q (q (q (w 0x36433249a589f6 0x1e32542c6f300c2 0x137e26f8a8788b6 0x8a43c889930f3a) (w 0x8a426f87909513 0x5dc542872e89bf 0x26945414a8582e6 0x4a44e48a850f16)) (q (w 0x1e7423e8797025a 0x1d34544879b09be 0x8a43c8890505ea 0x2416284859e89bf) (w 0x15aa541c8c70841 0xc9c3c54a85879a 0x2a2e06d81289513 0x1e32546c0450259))) (q (q (w 0x3bc4544a8f88ba 0xa044af81a89523 0x2a5616d872e9527 0xa2254bc5450b85) (w 0x2a663cb88d304d6 0x81c2e14a9b8606 0x2a7e2c5825d153b 0xe842a885ab1125)) (q (w 0x216420785cf0b9a 0x24b42e74aa19096 0x24b62cb86bf10b2 0x1ec37981771349) (w 0x24b43c680e902ae 0x1e543c3876909f6 0x7d40fb82e705b6 0x11f4179879705de)))))) (q (q (q (q (q (w 0x24c2496c2f50e9a 0x24b43cd85d512ee 0x24b616d879705e6 0x81412e80a50249) (w 0x2a7c14440a582ae 0x2a6e16d83031536 0xb6c54d88d90519 0x15743c58791125a)) (q (w 0x29e43cd492d8452 0x230422e878d086e 0x11f40b984a50d1a 0x2a6e1e382f50e9a) (w 0x2a64379817b1349 0x1e6c4bd8a750606 0x2a3c54d84370856 0x1e2c26f892d0e5e))) (q (q (w 0x1e12496c2290f22 0x11f44d24a759072 0x118c3ce4a8f82e6 0x2a661148791125a) (w 0x6f416b80a513e1 0x3a43cb828d10f2 0x1e442ae845b0f1a 0x1e7454c872f0452)) (q (w 0x28943a640a5925a 0x13ec05282e705ea 0x1e2c11487910f36 0x2a1a052c92d0f3a) (w 0x24b43ce80a5086e 0x29626f82290f22 0x1e72496c4630e5d 0x2a1e3c6845b1502)))) (q (q (q (w 0x2a0254cc797086e 0x25ac4964a9b8f2e 0x1e6454d879d0f2e 0x2a7e1148791014a) (w 0x12dc29f89b309a1 0x7d427684f50f26 0xbcc17782fd10d2 0x17643ce879705ce)) (q (w 0x2a8e16b83029367 0x21441434aa584a6 0x2a943cb8878954f 0x1e6c07489b30f32) (w 0x1e7449687991532 0x2a6421d8a9f0bb2 0x137c3c580a50f32 0x1e72496c2290f22))) (q (q (w 0x10ac3c68a9b08b6 0x137c052892d0f32 0x2a1a496c2290f22 0x24b43cb897b0856) (w 0x8a43c880a50f32 0x68426840a589be 0x14242cd42298a7e 0x100413a84c089bf)) (q (w 0x138c05a84e4925b 0x21f4421892c9367 0x2a1e2e884de925b 0x49254cc50f0b35) (w 0x133a54dc0e500ce 0x24aa54fc505096e 0x8bc505492b88c6 0x2a961f584209417))))) (q (q (q (q (w 0x2aa607b80e30cc9 0x1e2a555c1bf1331 0x28dc3c24aad878e 0x2abe052870f052a) (w 0x2ac616388d3123d 0x118c3c68aaf0e5d 0xa5453a4aaf88b6 0x171253ac0a50e1e)) (q (w 0xbcc17781f5041a 0x1e1450a8a750f2e 0x29d6052870f052a 0x12942a885ab0c55) (w 0x21fc2e788db0b9a 0x165c35f86c910b2 0x7dc0d0879309de 0xbbc3a681f502ea))) (q (q (w 0x20e417382f505e6 0x285453a85d90f32 0x1e543c387690f2e 0x29438782950f0a) (w 0x29d6557879c8c57 0x29d2315c79b0c56 0xa543c2862b05aa 0x18ae052870f0f36)) (q (w 0x29d628284b71365 0x14142cd4aaf8a9a 0x253a55ac5d51567 0x160422384bd070e) (w 0x2ade20883e90682 0x1e7455cc5d510b5 0x2aee22c845f0f1a 0x24ac26182730f09)))) (q (q (q (w 0x1e742d2852d1376 0xfe442d84290baa 0x153c2e4492b8c56 0x1e34200857d07c6) (w 0x2adc3c78abb1256 0x212c42c88eb06b2 0x15443e8843109e 0x1a3408c811d00a2)) (q (w 0x1294476868b0d12 0x1e543c38769078e 0x14631580a50e1e 0x13b402885090f31) (w 0x42417141198c56 0x253c1b483e90206 0x171410383049257 0x1cbc17382db10f2))) (q (q (w 0x2ade3cb845311b6 0x153c1a083a5074d 0x1e721d2c8591096 0xe944958451156e) (w 0x1294344884b10b2 0x1e3c2848799078e 0x1e543c3876910b6 0xe0c31580a50e1e)) (q (w 0x464193878d0656 0x212c1d2892a874f 0xfac252878f0d12 0x1e642018451078e) (w 0x17542ef85990f3a 0xc9c195878d074e 0x1da408c83210706 0x29438787950f0e))))))) (q (q (q (q (q (q (w 0x117c49541198c56 0x144228832b074a 0x1e743cc83c709e2 0x212c2cd85d50bbe) (w 0x1c3c3ca87870ed2 0x14608c862b014a 0x12941e385e90f31 0x46431580510d12)) (q (w 0x116c4b1879c80a3 0x1443c789710f1a 0x1722028c62b0232 0x1a2442c8119955e) (w 0x1e642d283c7094a 0x2acc2ea85df0f3a 0x14631580510f26 0x1e2a1d3c8d30619))) (q (q (w 0x18bc11e405180a2 0x15ac0fd854f0aa2 0x213c4aa89bb0ac2 0x18be2d286e30dce) (w 0x160c16982790f09 0x1b7425f83030bfa 0x14e40fd81f905e2 0x15ac11a823d03ee)) (q (w 0x7e63cb89c712aa 0xbc43c288fd0605 0xacc3cb81f7057a 0x224c15b829883f7) (w 0x7e436c89bb03f6 0x15442fc862d0c7a 0x169437987690a9e 0x17243c387950f26)))) (q (q (q (w 0x13c4228845f0c5e 0x1e4c49c878b078e 0x5f42ca87950f0e 0x1cbc0ba874d0236) (w 0x294387805102f2 0x1e742d285df0f32 0x17220fcc62b0baa 0xacc2fd41fb90b2)) (q (w 0x25542b382350b76 0x8f62d285c90dce 0x24ac3008075003d 0x10441a084470be2) (w 0x1b8c37288e7082a 0x1e3c19081890b92 0x25c426784d10f16 0x14d42998505096e))) (q (q (w 0x1e1c3b4823d0a56 0x46c0bc817d0f2a 0x5d43a68117023e 0x1694052870f00a2) (w 0x7e455785d50f3a 0x2ab431585df0f32 0x1d631585df0f32 0x1e3403a81fb0da1)) (q (w 0x16940fc8aaf08b6 0x1d631585d50f3a 0x1d408fcab1139d 0x5f437981790e5e) (w 0x1c3c02881750e9a 0xc0a028c797014a 0x25343a6407591a6 0xbd43dc41f988fa))))) (q (q (q (q (w 0x164405a842483f7 0x25ec11ec289051a 0x7ee028846f03f6 0x1e6c14a81f90f09) (w 0x294387805103f6 0x7e63cb863880a3 0x240a0fdc05b13e9 0xa662828793064e)) (q (w 0x20e417788ab0619 0x1e5c2f0892f088f 0x14ce0fc80510f22 0x7e44978797088d) (w 0x210c54484c2888f 0x13bc29685970d82 0xbcc0fa81a10f26 0x24bc41c81890f2e))) (q (q (w 0x14ce0fc85330f36 0x20e229cc10713e5 0x1e743cc853305de 0x1e4422385db0bc6) (w 0xd82299c78d00a2 0x268420e45678ca6 0x12243c7842707d6 0x1076028879108de)) (q (w 0x11e146804702d9 0x6843c984ef10d1 0xbbc3a681f5083a 0x20e417382f305ea) (w 0x99449788a91552 0x178c3ce879b0f32 0x14cc22385db0bc2 0x1443c8879703f2)))) (q (q (q (w 0x10764da840083f3 0x1b6c26182731291 0x111e33888bd138e 0x1e6c02889c30f21) (w 0x1c3c0fc8785052a 0x14243cd4533814a 0x1c3c0fc8785052a 0x1e442f0859b014a)) (q (w 0x1e1414a879b00a2 0x1806052870f03f2 0xc9c29684470801 0x1e3c1f0878b019a) (w 0x1e644c8878d085a 0x166c27685330c02 0x1e6c02887910bc2 0x1c3c0fc8785052a))) (q (q (w 0x14143c94447814a 0x1e442f0859b088e 0x1e1414a879b00a2 0x111e052870f03f2) (w 0x1bcc02d83cb0531 0x1e6427683e11092 0x18042cd878b0f1e 0x111c3ce8a6d085a)) (q (w 0x17844c8878d019a 0x7e43c282950f36 0x1e44052870f0f2e 0xb744a0405180a2) (w 0x7e62fb8400814b 0x274c14cc9d10b2d 0xa2a1e5c7c709de 0xaa445544478372)))))) (q (q (q (q (q (w 0x12b2154c30d060e 0xbc20245338bc2 0x1ac46e46018806 0x9fc1348a208c57) (w 0x18be204862d8506 0x25642e78aaf0f8d 0x5b231cc9650dd2 0x17fc35f463d8462)) (q (w 0x1bce0bb89208db7 0xc4418984fb1289 0x1d3627b84c08e5f 0xa923c7c19b0505) (w 0x289c1af42a58106 0x22f62d286b88f73 0x1d322ffc5ff0ca5 0x1d3618b83110316))) (q (q (w 0x170246ec2db0b89 0xaa414148fd85b6 0x55c01081268553 0xebc210412781ca) (w 0x10dc4c943af883e 0x24e603681249207 0x25124bdc0a30f0d 0x156a4dac3110626)) (q (w 0x33420049cf876a 0x24624f9c311062a 0x1e1c3e389b512b6 0x142428685050fa2) (w 0x246618b831109da 0x256e19d838f0b79 0x289e18a831311c5 0x2482544c06503b9)))) (q (q (q (w 0x112c0a2492182fa 0x13ec4f641458b5e 0xbc418149ed8e5e 0x2ab62ed84ac9553) (w 0x2392558c2570af1 0xfbc20248e581b6 0x28f629e8a3c956f 0x165a55dc4b709a5)) (q (w 0x1ee618883130f72 0xe2c20185890b79 0x3741874abd8712 0x2b06100896c957f) (w 0x19f433f83c70c71 0x10dc20787b70f76 0x18e623a83150626 0x2afa43ac8750b9d))) (q (q (w 0x3a45234abf81da 0x194035830e9587 0x2b1e0738152958b 0x165a564c42b1141) (w 0xfc420f4acb89ea 0x2b3e22d87d8959b 0x22aa568c7d10a7a 0x774145828d04d6)) (q (w 0x14043c381b903b6 0x2a043e84ad38f96 0x1ee256ac7d90f96 0x1e1a56bc04f09f6) (w 0x21a426b8501032e 0x1d440fa853f08fa 0xb9c17a82f305de 0x941874ad98f96))))) (q (q (q (q (w 0x163c136804309a6 0x2b5456c8289051a 0x1e8256acad70fa2 0x9b41454ad781b6) (w 0x2b6e0dc8ac515b3 0x111a56ec5010f0e 0x2b6c4bd4adf84da 0x1edc0968ad50f86)) (q (w 0x76a4bdc59f0faa 0x2b140964ad58372 0x13c0964ac581ba 0x13b4570c7b915b7) (w 0x272c4bd87b70faa 0x1f44173863892f7 0x26cc106856d10f2 0x134c3e187bf0b36))) (q (q (w 0x10e42188505153e 0x18e625b897b0f96 0x1f440dc84fd0f0d 0x153429e84e50b2e) (w 0x1ba441e85cf0fb2 0x11d4425867f0d7e 0x12dc18a831311c6 0x1edc4f68ad095c7)) (q (w 0x2b8c3df842b0f76 0x2b4631c87d512f6 0x21f420080bd0249 0x165c3dc86c1009e) (w 0x2b96188831515c7 0x2b8c569cadd15a5 0x1f0c21a87bb0f6e 0x1f2c43c82e715a2)))) (q (q (q (w 0x1f544bd8311062a 0x133c269820d0c72 0x21343974ad1896e 0x10ac3e187bf11c6) (w 0x1cbe18a8313086a 0x1cbc426cae50f75 0x13b428187d10f6e 0x25ec31c87d515a2)) (q (w 0x1b6e36d85968c73 0x26d2397c5df0fa1 0xc5418984f10bfe 0x17fe31c87b70f8e) (w 0x165c4bdc4f50f6d 0x11d4207884b0d7e 0x1672568c3150626 0x25845674add886e))) (q (q (w 0x1f5428489790f76 0x1f1c2ff87d115a2 0x10ac33045ff8c72 0x2afa567c5ff0f7e) (w 0xfac2108acf151a 0x2b3e2ff87bf0856 0x14ac2e182cf0e65 0x116c25e845d0fb2)) (q (w 0xc5c18887cb1086 0x22dc3994ae58f76 0x117405e87d90f3e 0x210c200845b0e9a) (w 0xc542cb86c110fa 0x1d3627a87bb0622 0x1d363a681b90f0d 0x1e7c2cb892d0d81)))))))) (q (q (q (q (q (q (q (w 0xc543a6828b04ca 0x13d43dd83170622 0x18e43e38acf0f6e 0x167c26e84208e9b) (w 0xa3445bc2890b22 0x24643db492d8862 0x2b9e05a84209233 0x16244da8ae50ca9)) (q (w 0x1edc28489bf0fa2 0xa14113859f09da 0x1d343ea892d0862 0x17fc3df86390f8e) (w 0x167c48c879e844f 0x10c4113828b04ca 0x17fc3df874d0faa 0x27143e14227959e))) (q (q (w 0x25ec3e345ff844e 0x1d362ff87d50c72 0x4b402787b90f6d 0x17fc3ea874d0f73) (w 0x1edc27a8ae28e9b 0xc4418a84350f76 0x17fc3ea82270f86 0x89e3a686390f8e)) (q (w 0x4aa2ffc265088d 0x2a0a31cc027005e 0x126a3a6c043008a 0x25e43ea491986de) (w 0x1edc57084ed09f6 0x1f0a496c9cb0faa 0x10dc21a87d513da 0x1f52496c7b7125a)))) (q (q (q (w 0x2ada4bdc4370796 0x27b60df830f157e 0x27b4145825f1179 0x25e427689d30d32) (w 0x25ec31c83cb0faa 0x16cc1138317062a 0x14544bc43cb925a 0x24b62c7828a917b)) (q (w 0x25ee21a8ac50251 0x4a407484630e65 0x1f0c56887bf0856 0x1f4445e87d512f6) (w 0x177c56e47338796 0x1f5427b87b8917b 0x1e1c1e587d1117a 0x2b443df47338e66))) (q (q (w 0x1ccc21a842b0f86 0xf2c3e888bd0faa 0x25ee28789788e67 0x1efa4f6c84b081d) (w 0x10d421587c30db6 0x25ec3ea83150626 0xf2c3e887330f8e 0x25ec3dc87d48db7)) (q (w 0xf2c3e887330f8e 0x2b162768ad28f73 0x1f5456286db0f71 0x1edc1e587d112f6) (w 0x284a1e5c7330f8e 0x176c53b46db81de 0x238c24487c30ea2 0xc543e58313081e))))) (q (q (q (q (w 0x1d463a6812c8e67 0x1efc2158ac9157e 0x165c35f884b0e66 0x1f52399c3cb0fb2) (w 0xf2c3ec87331206 0x1f5456287b68797 0xf2e1e584ed12f2 0xcf2399c50d12f1)) (q (w 0x89c3dcc6391396 0x2a1c3e8497b8796 0x1f0c22d89b50fb2 0x24744bd84390fb3) (w 0x26d63db83cb0f76 0x272c2ee89d30fa1 0x1f0c2eeca710872 0x26d64da86a1144e))) (q (q (w 0xf2c3dd85dd0fb1 0x19f44b286791086 0x1ee22eec7b7136a 0x89c2ee87bf0862) (w 0x2b543c345dd8796 0x1b4c27c80270f73 0x13b411387c7067a 0xcf61e585dd0f6e)) (q (w 0x15b43e884ff0f71 0x13b4013803109a2 0x8bc0fa456d896e 0x65c145828d04d6) (w 0x1cba369c7cb0372 0x1344369878709fe 0x166c2b68339071e 0x1edc19e8a75096e)))) (q (q (q (w 0x13b44bd84390f86 0x89e1e582270bba 0x1edc56283cb1099 0x2ea113c2270faa) (w 0x240209fc3f5027e 0x4c343433d8336 0xf2e3fb8011001a 0xfd606d80eb0d0d)) (q (w 0x108c20f834f14b1 0x36407286868adb 0x1b4e112855a8bbb 0x99e0cd826704f9) (w 0x772397c23f1111 0x69a3c3c1b50486 0x12dc3b747b78062 0xb6c2ec85c48f73))) (q (q (w 0x30406982e28fa3 0x4400986bc8fb3 0x17d2426c723001a 0x7d22fac3ef01c6) (w 0x840ea48898542 0x8c0ea49018052 0x5dc252497b805a 0xedc21249b58792)) (q (w 0x4a24e9c0990692 0x141c3dc4a278876 0x272406c865e8f73 0x116c3b94a598252) (w 0x2afe0758a0894ef 0x2b1610085d50619 0x9f414581b9145e 0x9943be861f0752)))))) (q (q (q (q (q (w 0x187c1d4827d13ae 0x275e41c82650efa 0x2972517c1b9050d 0x1df420b4a5d85e6) (w 0x6fc52a4acf8c3e 0x1ddc22d877308c6 0x2b3c13f828b0bc2 0x2b464eb878304ca)) (q (w 0x267442d8a770eed 0x1a6442c867b0eea 0xbd43a582e7131e 0x20e417781f50342) (w 0x2b3c13e877d0c3e 0x13b44eb878304ca 0x1dfa53bcad10b36 0x1de453b852d0a12))) (q (q (w 0x187c17781f50342 0x275c3c1826504fa 0x2b3c41c8ad10b36 0x118c39649d78efa) (w 0x1ef607b87bc94ef 0x604567c3270981 0x210c3b88ad1830e 0x2b4e27685970d82)) (q (w 0x1dcc56985070ef1 0x36c075865e95a7 0x11d40be84a495ab 0x2b8e17988b895c3) (w 0x2b5226cc1bd09b1 0x105c454828b037e 0x9943be82970e1a 0x17fc3b489d70f02)))) (q (q (q (w 0x220c20849d78c3e 0x2b560c981d69107 0x1722572c38f0671 0x197a574c5a508ea) (w 0x4a2575c06b00ca 0x14b44c74aed885e 0xb141334aef8ef2 0x9e415f872c84cf)) (q (w 0x6040c280bd01d2 0xd42578c9d70ed6 0x2a24579c4e50762 0x1ee40dc84b704ae) (w 0x2bd627684fb0efe 0x197a57bc0650249 0x2be6145806b04da 0x2bee0dc8af7024a))) (q (q (w 0x2bf612b850b03b9 0x1dac1498afb0ed1 0x18cc5788aff93ae 0x2c0e21b81289603) (w 0x18cc5788b010f02 0x15342b04b018ee6 0x4643738a7512aa 0x2c1623a85b9131e)) (q (w 0x1de44c7852d0efd 0x2c1e27685130a2a 0x46c08e8a490811 0x6045828279017a) (w 0x16141ef88430c66 0x6140c389d70ed6 0x77208dc475078e 0xec41a886d30956))))) (q (q (q (q (w 0x29d425b81b90f72 0x103408d84f10ef2 0x2c1c2cd85df0efe 0x275c3b582910ed2) (w 0x10cc3bb411b9086 0x1da4583859f0236 0x210c4eb876b0522 0x1534574411b8ee2)) (q (w 0x18ce579876e823b 0x46c524c2950f01 0x1c344eb876b0ee6 0x1d2a08dc5a51602) (w 0x1d2e17382f50cf6 0x75c57a806b0359 0xb5c0d9877103ba 0x1da4276877d135e))) (q (q (w 0x1dac14a870d0526 0x178c3bb8a7713ae 0x95c206830b0606 0x275c3b582930ed2) (w 0x6b608d86e30e96 0x6b60d6811b13bd 0x165c3bf84fb0ee1 0x6b608d86c1035a)) (q (w 0x169435c83df0809 0x1a8c34c85fd15e2 0x6144bc850515de 0x6b43c08437030e) (w 0x22f43bf46a38ee6 0x1dcc0d687810d46 0x17a628485e88d47 0xbb245ec1ad0f02)))) (q (q (q (w 0x117c0ba86510c86 0x20f4252854f08a2 0x7940f1847515d2 0x1b8c345877b0eda) (w 0x1ddc1e386a30e1a 0x46c3b8859f0866 0x1dfc3b981ad0f02 0xa443b441e3917a)) (q (w 0x275c3b586438a1a 0x1a8c38681e30edb 0x1daa0f1c1ad0f02 0x29d2351c9d70522) (w 0x1dfc2788779023a 0x167c2198777117a 0x6b43c0811b0dc6 0x1dc40f184ed0ee6))) (q (q (w 0xa1a08ec45b0237 0x6e414641ad84d6 0x1614371874b03c7 0xf840c381850b4a) (w 0x1dac14987690236 0x2f457d443393ae 0x1de411087708e97 0x17b428485130efe)) (q (w 0x1e040c0845b0eee 0x2c1a110c11b0866 0x1ddc35c85ed0d32 0x61c0c2845b0b6e) (w 0x1e0408d83e10442 0x28c3bb42218866 0x4761108769023a 0x88628685e10b35))))))) (q (q (q (q (q (w 0xa4422d87690eee 0x47438689d70ed6 0x4743868a490236 0x1daa08dc9d70ed6) (w 0x1cba08ec9d7052a 0x1df446884339236 0x16de219830c8a27 0x2b423bdc77d0566)) (q (w 0x1dc414cc4f50532 0x22f62eb8a730ef2 0x17f42e082b304f1 0x61427d85970d96) (w 0x1dc44eb876b0302 0x1e0c2d188bd0efe 0x275c3b580d10236 0x61c0c286b90bb6))) (q (q (w 0x22f608d878307c2 0xa4c3b482db0a25 0x1522289c9d70ed6 0x144a1c9c3930426) (w 0x1e0c45e872d0bb6 0x1ee43bc45498236 0x246e1498768917b 0x4743868aff0f01)) (q (w 0x10ec09649df8f02 0xa4c3b48af580ca 0x277c07280d90cbe 0x15243bb845d0e5a) (w 0xfe4206811d0e1a 0x4763c089d70ed6 0xb0c0d8864d0c7d 0x1dfc22e84fb09de)))) (q (q (q (w 0x1dec2ed85d90eee 0x61420082790706 0x7940f081810006 0x1dac14987690f06) (w 0x1da4386874b13ae 0x46c2cb8293052a 0x1afc4eb876b07c2 0xe3c0811d0c62)) (q (w 0xa4c3b4877d0b6d 0x22f208ec9d70ed6 0x1dfc48484ef067e 0x6c62ed85d90eee) (w 0x1cb415980d104f1 0x1da40d88513023a 0x212c36085970526 0x19d4336887d0bfa))) (q (q (w 0x6040c287810006 0x275c3b5811b0f06 0x4763b6870c8007 0x1cb422e877714e2) (w 0x6c62cd85c105b6 0x14143b88ad10ef1 0x6142d186b90d32 0x166c0d884ed030e)) (q (w 0x46c3c1800307c2 0x6c6286859a830f 0x1e0c00185d5030d 0x258c3c140038236) (w 0x240c3b941878236 0x78608d87830006 0x1dac0f086430e19 0x12c20c3c18713ae))))) (q (q (w 0xeac1ee41e18756 0x2ab42588a7b157a 0x79621a877d1092 0xb0e3bc84ef131d) (w 0x2684544826b0e5d 0x141c27283b106a2 0x1df43dc84b70372 0x1c341498769081a)) (w 0x1dac0c38781052a 0x3dd93ae 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,5839167523),(3,14794586003383372529668),(6,1053962173398220933),(8,1053962173398220935),(9,1053962173398220947),(10,702641815212294172),(15,126033025614159698469126149),(35,122058542669959),(40,1376296),(44,79167588868105),(58,1053946779027325073),(81,1843241),(82,125906229502109),(90,136902553690209),(99,810733700538114069),(125,2150183033198643116711202311913476),(140,14094433994523582144606),(141,8389320739),(142,136904835268643),(143,1153050158138892433),(147,972880884142383237),(153,17613853160286055090968586459025743899),(154,14130714927699528908848),(159,986386185466314899),(162,1139548704904274066),(184,1360031),(193,161631296610310),(195,16710819875),(200,14646949005897947717636),(207,2097327),(214,12752216230),(216,17181909161),(227,9298239956233342033961),(240,1153045214632018127),(241,1556649),(242,9445872500154368729123),(243,131949516365865),(252,881516070650823149021578166292),(253,99136086640974748669124625),(267,210014908588079),(268,12433582936723997425730),(272,16711950505),(275,1253443),(276,8892375604550803300525),(286,1121518367435898977),(307,125906632220841),(332,544991085953884195),(337,1026924081684324520),(338,65894021045722573658275973),(339,1130528863346401448),(340,9445786911418336108692),(342,124258908332187),(343,10268868617),(344,1126004373065261210),(353,13135108667724278890531),(357,9445818463005818880167),(359,1139539361270186141),(369,15089733908562725355524),(372,99135754586077220420763656),(376,128655679651999),(380,8781442908838572581009),(391,80273342496835),(396,108311694327940),(397,109411205955716),(398,116008275722372),(399,124804368744580),(408,1468220762757849094),(412,116561924366468),(413,125358017388676),(414,125906229469332),(418,1468216364308684806),(419,1648379043718479918),(424,117661570228358),(429,36876406948852788856479785),(430,140753663508661),(436,15053020595190753755202),(438,112709740839044),(441,113809252466820),(444,120406322233476),(446,222108060508226),(454,72543814246061062355009672),(457,131957302001805),(458,113260906021007),(461,14094897806459651350560),(466,124825760262757319745069129),(467,1153050160085287057),(468,1139539361270243502),(471,118761685926095),(482,123314603042287727034376258),(485,981901280825409620),(494,15368642595),(497,2150145892881844370974053398265860),(498,99136086640987943144554504),(500,8052963392049551181626759792738308),(506,7822234722908043788372),(507,981902380739747986),(523,128655545508014),(525,8855121781692070961176),(526,267426484283635822124312592404),(537,1153050160085213353),(547,1458345),(550,1139531116677685405),(573,12986944721041146249247),(597,127558516547719),(599,9445818456959042117839),(602,9445872508950864920789),(605,124826092371712337643085874),(620,130857454837935),(621,3547423),(623,17181909233),(665,136904298971352),(668,4464580488033418338329),(669,2515288693821595319438654726225964),(673,9335097462319832735908),(675,1135039063399366860),(677,1135039063399170220),(681,9445872505103177916584),(685,131957436039342),(690,4612235516961863745596),(691,15200585535083281694728),(694,122060287959172),(703,210013029646387),(706,1878068121400131634),(728,138555311210682),(750,7822126636516986896468),(755,14351864145614343290884),(756,2040049),(757,14499438098204019703812),(758,136904768757913),(759,14647012050793696116740),(760,14352044320389790793794),(761,14942159955973048942596),(762,117110136324243),(763,13134568226422340083780),(764,14499618272979467206722),(765,12617908383),(766,3547445),(767,1482921),(768,118761551708293),(770,3318031),(771,136351522684969),(772,3547409),(774,14462382474972792766470),(777,3547417),(778,3350811),(779,136349642825769),(780,3350817),(781,130307430326404),(783,1482927),(784,140754468380820),(785,136904768757975),(786,3547433),(787,14610298719827390726178),(788,954862085438447668),(789,972870438781919365),(790,887312492832915590),(791,7859258834688257720454),(793,8560307181376104611974),(794,3121461),(796,118760477499525),(797,936841640957542536),(798,1076482369484349599),(803,129202415255684),(804,3252551),(805,1135032458745126981),(808,14794766178158820032578),(811,4169450589554852831249),(812,4464621031974131597329),(813,9445872513896586551469),(814,14942340130748496445506),(815,80273342496803),(816,972895731307806868),(817,80273342496875),(818,756685010740740136),(819,1026900988382969956),(820,80273342496840),(821,1603340298196131876),(823,8855391997672062066729),(825,139103925936302),(827,93091900035063144297766932),(829,1720443782971244575),(831,3514711),(835,954843394345042004),(840,8412562073858579079316),(841,108313439240333),(843,1134987379439861884),(845,792725353370058887),(846,3449189),(847,103366240837765),(849,2751750169),(850,1458335),(852,1080944183911415920),(856,15200626083974682902576),(857,4464580491881843671062),(858,140753663508668),(860,1860053722890649650),(861,963850593599782998),(862,684627416702812184),(865,1135011022027219100),(866,113260906135695),(870,1008886589873487968),(871,810728206269186100),(873,131957436039345),(874,657604719426961424),(877,139102516584601),(879,131957435981998),(880,107598382910851808959569961),(889,12987016787982039638033),(891,125352446599209),(906,8412530547011919970441),(919,128655344148649),(921,136903493230745),(922,1117012568181407864),(934,118761685328007),(936,118761685459079),(937,711649014467035166),(951,127558517047465),(963,1085495065290547336),(964,9445872513900076630220),(967,1031427680908943508),(976,1031423831812767891),(987,887308094182588581),(988,15369552041),(990,959366238378991749),(992,8855464075059792781364),(994,125352446664809),(996,1026937271394050132),(998,116009819324548),(999,1026919679208005684),(1000,139104396083357),(1001,130857454813353),(1003,99517748977817),(1004,123615801299355078483943430),(1005,140753193369745),(1050,76171182140357687318487176),(1051,99517413433477),(1052,1556661),(1053,846776247090651269),(1054,210015110283326),(1055,1540282755446382614),(1056,210013029818430),(1057,3416421),(1058,17181311151),(1059,12618009843414641926169),(1061,3383639),(1062,981897982155882520),(1063,3416445),(1064,130857454428326),(1065,117112082432069),(1066,12654610563498200170504),(1067,1116978477884440661),(1068,3383679),(1069,140754200223957),(1070,3121521),(1071,8744567407048492089396),(1072,141303955292256),(1073,1121515614495211592),(1074,977347095474798616),(1075,977365239832772680),(1076,563016480854884414),(1077,3137913),(1078,277332120402534598015944507438),(1079,559608745709818741716393902112),(1080,29319919505397767626555414),(1081,3137889),(1082,4058720597062372016160),(1083,977365238222078024),(1084,15705030828),(1085,881516070503235676836121051156),(1086,3416405),(1087,3514721),(1088,210015110414430),(1089,14094852763866106617878),(1090,14094852763866106617926),(1091,689132662241525788),(1092,1053947328850149548),(1093,140753663131817),(1094,37783101322570959992520752),(1095,9150274193224595308596),(1096,1153060609002873020),(1097,2150158270771006118241827568320546),(1098,11946762375),(1099,103366241001619),(1100,117110606307475),(1101,9445872501801958678696),(1102,846776247359185044),(1103,1458239),(1104,118761685950612),(1105,12752068743),(1106,11342700679),(1107,1556627),(1108,12617949332),(1109,1053947328648847525),(1110,1116972980930379896),(1111,977365239832690760),(1112,2924885),(1113,257522057164249056065618214932),(1114,8855464059666629992472),(1115,1121515068901015719),(1116,12752117929),(1117,623994323983129723818510745796),(1119,1134990675491332120),(1120,3449209),(1121,22885113960),(1122,210013029883966),(1123,1728678),(1124,14905446625006743552034),(1125,1044931881915711623),(1126,1044934630963486856),(1127,14094852755069543628822),(1128,140754468339869),(1129,128655344148625),(1130,136903694803111),(1131,208915598770236),(1132,12617900199),(1133,210013231210558),(1134,140754468831389),(1135,1008928926440472731),(1136,64079746868077093224218708),(1137,1540284404713799750),(1138,968373436022988947),(1139,3449175),(1140,3137879),(1141,3449161),(1142,257520848090832965900827885576),(1143,257520848090832965900962103304),(1144,14020088513050473570349),(1145,5608458756888971116553),(1146,1556615),(1147,1116994974048518160),(1148,846779544954445972),(1149,5111761502069798697521240633606277),(1150,140754468946077),(1151,13134635782615975370788),(1152,792726454290980997),(1153,139104932765849),(1154,16712081624),(1155,1026918033095172228),(1157,139100368904339),(1158,210023566794846),(1159,128654874362028),(1160,139100368904325),(1161,137454121795765),(1162,1878082963934691396),(1163,12987016787982039982112),(1164,1008928925903593630),(1165,92367097339939),(1166,3514697),(1167,1153050159279759517),(1168,12987016787982039588881),(1169,846764151657365651),(1170,140750106255527),(1171,117658348167263),(1172,1026919676791791668),(1173,3813571724292565617873350145786860462323998724),(1174,1859750),(1175,12617949348),(1176,140753193271453),(1177,15772049460),(1178,1053944578930188455),(1179,77682671415708311308050484),(1180,92919001415825),(1181,99136086609449551411879944),(1182,99136086609449551411879961),(1183,125350030385157),(1184,125906699329709),(1185,1482815),(1186,99136086640987943144570948),(1187,11207770152),(1188,940942028867007175288410374204),(1189,1080989261941514281),(1190,1482911),(1191,14610298737421724516418),(1192,98967186997278),(1193,99509896257557),(1194,3481969),(1195,3023201),(1196,99136086627470547662479430),(1197,9445872513899271069828),(1198,103366241173637),(1199,99517749108884),(1200,139104932995304),(1201,16980582632),(1202,3481929),(1203,1481731012152557588),(1204,79172421296209),(1205,140753663508637),(1206,9335097462319832473764),(1207,8560320698775009263749),(1208,136904768676053),(1209,7674638263315883761806),(1210,954848891298914388),(1211,9445872505100493529262),(1212,136904768659609),(1213,792726454291046533),(1214,137454121820307),(1215,117108659953811),(1216,855771350912098446),(1217,122060287959253),(1218,9187523500379407564884),(1219,4464580491881843695638),(1220,1720442134173540383),(1221,99136086640974748803276808),(1222,1482918),(1224,140754200305877),(1225,16980582616),(1226,1458351),(1227,127558718374054),(1228,136904567210150),(1229,846771848238760081),(1230,16711950551),(1231,13135149190774271000644),(1232,13356122247),(1233,12617949317),(1234,4464621025928227135520),(1235,118761685827731),(1236,65893393982525407459688588),(1237,28723585128),(1238,115758115495227372037423126),(1239,128655545450653),(1240,103915996954748),(1241,1121527164670066785),(1242,12986944728737324982289),(1243,7221171720671603667255883295662148),(1244,9445786910318354735249),(1245,14020088513050473963580),(1246,130857051668551),(1247,1049457474863251634),(1248,210013365452862),(1249,16711950552),(1250,16711950489),(1251,3481957),(1252,14496768133),(1253,16711983320),(1254,841876607301413200737071677508),(1255,131957436178606),(1256,3088741),(1257,7933045803284031463558),(1258,208924121587772),(1259,1482787),(1260,12752224305),(1261,9445872513900143747260),(1262,12752167078),(1264,702645113142812696),(1265,139103321948336),(1266,123709958054101),(1267,1711436585461653564),(1268,9445858995404277252220),(1269,114857251049340192068108348),(1270,1860038328989663302),(1271,8560320698771720708229),(1272,9298276037813631156400),(1273,1531270607046877209),(1274,99136086640974748669059080),(1275,140753528930479),(1276,132506520699046),(1277,8449626707038779580580),(1278,15302434957),(1279,1080989263015518249),(1280,1728702),(1281,1458311),(1282,103915996545052),(1283,1556655),(1284,1031423832416747653),(1285,16040476847),(1286,1139548710138978476),(1287,11946737727),(1288,14899601567),(1289,16980025492),(1290,16980025508),(1291,1603338648727167012),(1292,25636462686),(1293,13134550210374361784388),(1294,118211795779732),(1295,99135754568059523376398344),(1296,108312969494662),(1297,8634103167071704154212),(1298,4612231011163414446111),(1299,9150593984538441097364),(1300,968391031027835037),(1301,210019539697758),(1302,1603340298196131908),(1303,12752142505),(1304,132506722255023),(1305,981902380337037398),(1306,140750106263727),(1307,14295670941),(1308,1819515829558558766),(1309,972894631594729619),(1310,9445872508951535780027),(1311,1134993975838253151),(1312,1026924081281597608),(1313,14942340134597927993410),(1314,14610298741271156064322),(1315,136903627808916),(1316,136342998900761),(1317,117110136406149),(1318,2109620691987628867296612329979912),(1319,132506856145073),(1320,1044957173770666150),(1321,118761685926023),(1322,959366236432547868),(1323,1139548157296091301),(1324,972863841443561507),(1325,923341288241266833),(1326,11946811561),(1327,23690420328),(1328,140754200223897),(1329,8855464068462723014696),(1330,959370086871089305),(1331,139100368904345),(1332,12986944728737324933137),(1333,8191282197671789592710),(1334,139104932864216),(1335,2056327),(1336,139104932864153),(1337,1153060609606951141),(1338,136905171443809),(1339,85770296369187),(1340,206716307120201),(1342,118759403790489),(1343,17181409439),(1344,16980517098),(1345,118761685827750),(1346,111225344855152483302244369),(1347,16980582641),(1348,8560081976655523029127),(1349,118759403757715),(1350,118760611717255),(1351,4464621025926817505309),(1352,117110606307481),(1353,8412530547011919970436),(1354,1139514620848177180),(1355,1139548160047677613),(1356,140754200436965),(1357,86321931624581),(1358,1139548157296124077),(1359,136905037226180),(1360,4605257708740599656420994075173146015035654178),(1361,104465417216157),(1362,118761685950662),(1363,130857454518438),(1364,1053945678710276255),(1365,136904567210119),(1367,136904566497377),(1368,9445818463007429755049),(1369,17181909221),(1370,16980582629),(1371,118761551200403),(1372,139104932782293),(1373,127558718357668),(1375,1031423832416788613),(1376,9335097462319832506541),(1377,1121514519010713753),(1378,1139547607540277413),(1379,846776246285320345),(1380,118211795427476),(1381,206716307021897),(1382,122060489294039),(1383,107598235323386772274618404),(1385,1049455272752259107),(1386,8560104498502420471974),(1387,1031423831812808851),(1388,1360019),(1389,14496768009),(1390,140754200207513),(1391,1384595),(1392,12986944724889503997969),(1393,1433769),(1394,130306356584580),(1395,9187451444438462947425),(1396,1720443784515035223),(1397,761192459464155171),(1398,123709487784084),(1399,13135108669923302113315),(1400,11364153700248353480739),(1401,8560307181378117877894),(1402,74961665921338910543388807),(1403,92919001415815),(1404,6235747178573806485539),(1406,132502493905032),(1409,136903493099668)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2668260,get4 s2668260 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2668260 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x170a0f2c5db03c9 0xbcc2e686730b46 0x6e423a828d05ce 0x210c42c82c30a56) (w 0x13bc2cb86c10d7e 0x1da43be83dd0ef2 0x1c340f287770526 0x1dcc4eb876b052a)) (q (w 0x1e0408d87830006 0x2a2457c4003830e 0x95c28581b903ba 0x1da438680030efe) (w 0x61c3c08293052a 0x166a001c9d70ed6 0x1c3208dc5df0a2a 0x1dd42d084310522))) (q (q (w 0x46c3b485df0006 0x61e28489d70ed6 0x79627181b5139d 0x143400189710ee9) (w 0x1dd2161c6a30ed2 0x2bba1eec0031572 0x1dfc31b89c70a0a 0x4a20c3c4ed030e)) (q (w 0xf743c1818715e2 0x1c3400187750852 0xb0c38689790586 0xb0e22d8776830f) (w 0x17542f083dd8f06 0x1dd2289c1870ee6 0x474289800314c2 0x144e179828c823b)))) (q (q (q (w 0x166c21685d507b9 0x47400187750b3e 0x4ba08ec1870ee6 0xbcc2ad418780d6) (w 0xa341a4885107bb 0x15260dc8a830516 0x275c3b5811d1491 0x16de14a870c8b43)) (q (w 0x16fc1068aeb03a9 0x9b433981f50e5e 0xa2c17982ef0b16 0xa4c3b481b9051a) (w 0x1dac3be85a10e1a 0x1e0c08e878113ae 0x8240dc81d68c63 0x24c418582a105ca))) (q (q (w 0x13b43b482570d6a 0x1dac3be85970526 0x1e0431885b313ae 0x2bb43bb42e5823a) (w 0x1cb413c8463017a 0x95c35a89310566 0xa4c14a87690e1a 0x1dd40c0877d030a)) (q (w 0x18c44eb876b0006 0x1b2c2fe811d0f02 0x3a453b42e585ca 0x1c3421581290c62) (w 0x1dac08e8781052a 0x18de001877513ae 0x67c49889af0865 0x1dcc233872d0867))))) (q (q (q (q (w 0x1df414987690c6e 0x1e0431889d70ed6 0x1df42194637823a 0x1cb405e86768867) (w 0xa4c3b484330252 0x6142cb86cb0bfa 0x18c44eb876b0302 0x4743c0877109f6)) (q (w 0x1dac2db82e50efe 0x60608e878113ae 0x1ddc0c0842f0b6d 0x1e0400187750c6e) (w 0x6064eb876b023a 0x75c13680250cbd 0x6e41a7828b03ba 0x1b4c00187750f72))) (q (q (w 0x6e4283834909ca 0xa643bc84b70f72 0xa4c3b481810bb2 0x1c343b8842b0ee6) (w 0x1dac08e8781052a 0x616001877513ae 0x6143c1842f0585 0xc3ba842b0ee6)) (q (w 0x4743c082950e1a 0x1dca0c2c9d70ed6 0x197c39680dd08ce 0x2724096874d14b2) (w 0xc3ba81850252 0x1e0c2ec85488533 0x60400187750532 0x4743c085b7030a)))) (q (q (q (w 0x10120c0c9d70ed6 0xc3ba83eb030a 0x1084546865e8533 0x168438680ed01ba) (w 0x1dd40c283eb0532 0x4743c08ad30006 0x4743c0891b0302 0x1c4a001c9d70ed6)) (q (w 0xc5c1be411d844e 0x6164f9811c8303 0x472113c0ef07e9 0x142c3c34299852a) (w 0xb961698ac68587 0xe9218bc51b0a75 0xfbc51d437d890a 0xdf61df837c874b))) (q (q (w 0xfd64d387cd0841 0xda2219c1931429 0x1c5a29dc44f08b2 0x55a02cc05911e6) (w 0x16862e285498726 0x171228ac51512c1 0x1f6429d45b7871e 0xc72318c0030802)) (q (w 0x1644012871500ca 0xd641ef88528c6f 0x247435f884b081e 0x206c511463f8d92) (w 0x193632e81808c87 0x197e03281b703b5 0x1604192852f0979 0x1a8e13287bc8cef)))))) (q (q (q (q (q (w 0x1022386c435025d 0xcec20447138632 0x207427a87e88e2b 0x2bdc389472d8f8a) (w 0x66c14085910e97 0x1da635180ef15ae 0xa042c882690e95 0x1d0a3a5c6a301de)) (q (w 0xb54416876b88c6 0xdbc38a476d85a6 0x50e1f785f50286 0x1c4a3b8c0ef0249) (w 0x18f231bc0ef0c6e 0xe242f285730932 0x1c541b58409071e 0x50c0a082f10616))) (q (q (w 0x19431b83ef0bea 0x105c397877103a6 0xb4c3b4874b0eda 0x3bc16882d5058a) (w 0x22a421b842b0d46 0x2b8c20b414181de 0x5060a088111522 0x18da0a1c8ff1375)) (q (w 0x66c35181dd1512 0x12660e8812e858b 0x50424c83a50589 0x164420242c581de) (w 0x5040778281074b 0xa040e5812a8503 0x4aa0e5c14101de 0xa040e582c503a6)))) (q (q (q (w 0x1be20a0c0ef0282 0xf1c1e687e711a6 0xf341e487e88397 0x3400986d483a7) (w 0x12b2140c7010022 0x7f418b41e183c2 0x22220fec5610ad2 0x5440a9822d041e)) (q (w 0x173a162c16b02d2 0x14c44494135826a 0xc26084bf070a 0x16a423f85c8862f) (w 0x41c2408410870b 0x12662c684088903 0x4ca260c3810949 0xc2f341338006))) (q (q (w 0x1e00180068b1b 0xf8a2f3c0030bd5 0xc17143e38006 0x17ae00185ee85c7) (w 0x23222f7c0030be5 0xc31345f38006 0xfa600183e88beb 0x2a82313c0031125)) (q (w 0xc49546378006 0xe00187d88c7b 0x1c4e393842b1011 0x1c4c21484370e35) (w 0x1d2e06c88ac8e27 0x1423b4c0651195 0x10c438c476d8372 0x17443fc47718fde))))) (q (q (q (q (w 0x6e40ea45d18ffa 0x394456477380da 0x2144145477581b2 0x1de632886848eef) (w 0xe60af803902c1 0x167a3bdc5ef0be5 0x1c4c3b8477d8a1a 0x141c27247718b2a)) (q (w 0xa2a3bfc4b70372 0x1e062c585af126a 0x4d23c1c42d14d9 0xf1c2b44787878e) (w 0x1f3623a85ce8f8b 0x18ac45680650259 0x3400886cc8fb3 0xda2424c8110026))) (q (q (w 0xd041ac485385c6 0x107a449c3bd1113 0x170c39448bd87e6 0x940eb48c988b6) (w 0x181c02848f383ba 0x84c108815691ff 0x246e49a84e89213 0x19c4698079014d)) (q (w 0x17241cc85609257 0x255435f88590a9e 0xd0420743998d8e 0x179c3064961890a) (w 0x6ec1a784e68c1b 0xa240d9890e931f 0xc8c429490f851a 0x2acc2868a40939f)))) (q (q (q (w 0xbec17f81ed0b36 0x1224083841093af 0x19b442582f50ec2 0xc9c54f881a93bf) (w 0x3344ef84010642 0xdc421c87e7109a 0xf84291837b06ee 0x16fc22d882c93bf)) (q (w 0x20124f9c5230a52 0x27cc408842d13be 0x1434148879693bf 0x1fdc56e859b109a) (w 0xdec1bb837113be 0x275c3d782fb05fe 0x277e051881093af 0x275e17f89d70b39))) (q (q (w 0x1e5a4f9c1b909d5 0x95c3cb4a238526 0x28ee28084fb104a 0x2926380825b1049) (w 0x1f9a52cc04506a1 0x14943e94a3b9476 0x14b432c47d38a4e 0x8d43e985070c86)) (q (w 0x95414089d71052 0x1f9c1b8837b06ee 0x14a44f48257104a 0xa0617f82fb0a46) (w 0x196617a867b0ec1 0x275c41482811445 0x139402584e28503 0x13aa025c5270a4a))))))) (q (q (q (q (q (q (w 0x149c29281bf1342 0x164c05c86469343 0x149c294895d04fe 0x1ebc17d89a113af) (w 0x19241a242fb8502 0x10924f4c94f1343 0x99417d4a6d869e 0x16fa140c2810f5e)) (q (w 0x20a217dc5230a52 0xbd43b04a778526 0x2a2614b879694f7 0x1eba546c2950f5d) (w 0x26c417d4a918526 0x1eba17dc1f1105a 0x3b43864aa19446 0x14a41f585928e1b))) (q (q (w 0x2af61328aad8a4e 0x1672499c933050d 0xa443d78a410602 0x14343cb850503da) (w 0x2904169876a958f 0x21243d782fb15a3 0x14140f680a30522 0x1e5c1bb837106f6)) (q (w 0x2b1e56385990a1a 0x26cc1a886231021 0x149456384e30096 0x2922025c52706ee) (w 0x1f9c0f981cb0792 0x6e414a89328397 0xce20f9c2970f2e 0x7cc4144623805e)))) (q (q (q (w 0xddc1b8884d0096 0x2122025c28106f6 0x15aa499c5ed1366 0x20b4424852d0396) (w 0xdc411a85d50bc2 0x16f20e5c37b06ee 0x20b2524c5230a52 0xc1c1598a4913ce)) (q (w 0x165a0e5c2810396 0x9c19d4a3b9476 0x10dc074840b025e 0x116c23187f70e86) (w 0x1754524412f86e2 0x28c424812f105a 0x24cc282850d0f2e 0xdc42928a3b1052))) (q (q (w 0x12c293837b06ee 0x2b1e13686469477 0x2b4e26887b7099d 0x24cc41487d31445) (w 0xdec1bb83710a4a 0x190a025c04b0a4e 0xddc1b885050396 0x2554360884f06f6)) (q (w 0x72e2768a3b0d8e 0x191a1b8c0e50249 0x72c412437b914e 0x12c3cb8a770a12) (w 0x72c0e6828c8397 0x20e2025c2810096 0x12e02587af0502 0x4a20e5c0a300a1))))) (q (q (q (q (w 0x119c4d841cd81ba 0x229e2e1882c8503 0x4aa499c5230a52 0x7cc3914a2381ba) (w 0x28ee463841e83e7 0x29de293852513e5 0x116c56bca491059 0x2bb63e9879695d7)) (q (w 0x14942f089b31021 0x1fda292c59b0a4e 0xd8a293cadd15d6 0xdf4475863d0656) (w 0x146436886d71096 0x12e40974aeb8f96 0x3d41d2827e825f 0xd04329893c95df))) (q (q (w 0xaf415b862706fa 0x26ec1598aef0f5e 0x117c3fb874315d6 0xd6c22d845108c6) (w 0x13b43e5851908ea 0x16941e3852d0a4a 0x149c408451980be 0x149e292850d0396)) (q (w 0x1c8c1488ad10f5d 0x1e5c0f68ad70a4e 0x14340e588110a0a 0x4bc40841ed8a4a) (w 0x1754416850d0396 0x1494282881b03da 0x2ab422d87f6825f 0x14643d7880504ca)))) (q (q (q (w 0x20b409787230522 0x20440f685990baa 0x72c40d87e7104a 0x143428285090f2e) (w 0x3a4094412f8a4a 0x14c4297862683db 0x14962858a888a33 0x69a293c47d0ec1)) (q (w 0x1f4c5444531805a 0x2094292812f1052 0x1496391812f1052 0xd8a10cc219079d) (w 0x2a2439143cf80be 0xb8a3e5c12f1052 0x16ea412c1030212 0x29da49ec5a7056e))) (q (q (w 0x13b43e94a77867e 0x176c17d8a8c8fa7 0x2044391812f1052 0x1f4c3e542fb905a) (w 0x2a262a885f48fa7 0xb9c09781f31051 0x20a443482fa83e7 0x7ce0f987d3025e)) (q (w 0xa543d789b10b85 0x148c0f88529105a 0xbee391812f1052 0x116c3fb8a370ed5) (w 0x7cc17d82950f5e 0x7ce391812f1052 0x7c416982810e85 0x22543fb89d70503)))))) (q (q (q (q (q (w 0x1dae3e58265157a 0x191a4ebc2f50615 0x206c3de833d01c6 0xacc14089bb0fee) (w 0x1b04452884f0606 0x12c24485970ec2 0x9943e985250f96 0x1c8c2d282950f5e)) (q (w 0xbec0f9812f1052 0xa543b587ae8503 0xbee09788290e46 0x20142448a7b0501) (w 0x19620f9c1f305f6 0x9c205428185ce 0xcf62ed88dc85f7 0x78a292c5db1491))) (q (q (w 0x165c35f88590502 0x4bc4148525105a 0x2b1c22342818396 0x10bc4e4812d0e9a) (w 0x7cc0e58281100a 0xf642ba42819022 0x13b44ef8aec8a4b 0xb5449942818502)) (q (w 0x39c51345758b66 0x210453b88e28cb3 0xa0423a81e305ce 0x1e5c35f88591096) (w 0x4bc41482930b2e 0x21a42ba882c8e47 0x15d609788291286 0x1c8c3d7828108ea)))) (q (q (q (w 0x1dae03583708e47 0x1ef63b089810e85 0x1e5c14988390f5d 0x1f2e173812f1052) (w 0x191c06889b50f79 0x1943fb87010132 0x1f9c215806b00da 0xddc0f88129024a)) (q (w 0x26605e828103e6 0x78a0f8c9390e01 0x191e3e5837785ce 0x4bc41485751541) (w 0x1d844da81f08f7b 0x26417a87e703e3 0x2660f98281017a 0x3b43a1845d0fed))) (q (q (w 0xa340db837b01ca 0x1c021bdc1f30502 0x1d843f389b50ee6 0xa04025837b05ea) (w 0xdee364887f03e6 0x1f9c0f182f503e1 0x26413c818906f6 0x1b2c2fe81f30502)) (q (w 0x21642bf86c910fe 0x191c39188050d7e 0x2663de85750f5e 0x26409785971051) (w 0xb9c43488a68133 0x12c29185290606 0x4bc41480990566 0xa044a685268097))))) (q (q (q (q (w 0x4bc4148a910096 0xbd40f140998f2e 0x12c23e876103e3 0x260a025c0990502) (w 0x14043f340998856 0x2bb4025812f1052 0x15a2025c04b09da 0x199a097c3970742)) (q (w 0x286a0f9c0f101be 0xe844404281865a 0x1944342846a865b 0xd9e1b3846a86f7) (w 0x226a235c94d0ecd 0x142291c2d50bb6 0x168c2e44527852e 0x169c2dd45298b86))) (q (q (w 0xc342ed875a8aeb 0x208a2d3c2d50bf6 0xcb41b446478ac2 0x19463d6831308aa) (w 0x11fc242846506d1 0x1c061d089e88d0b 0x1c8e0df80db0d99 0x1c8a16ec2dd0d21)) (q (w 0x994454828b12ba 0x39c16986908e47 0xca41a088528d23 0x1d8616a89e28e87) (w 0x6a410687010a51 0x47450a89110a53 0x1ca43848a050972 0x116c227803f0e22)))) (q (q (q (w 0x9943eb470188ba 0x205c16a87228ee7 0x9943eb873d08ce 0x1c8e29387a90e3a) (w 0x2854132895d0a51 0x281438086910e92 0x116422784b9023a 0xfc50c845d08b6)) (q (w 0x42c171853a8a53 0xbd42e7874f0742 0x27a2380c03f05ce 0x8d42ec87b1025e) (w 0xb6c3808303060e 0xfc29487b50e62 0x103c50c832f064e 0x212c42c89550802))) (q (q (w 0x1b0435f86c710fa 0x4741f08597130e 0x116c22c844f0a4e 0x4be051872308ba) (w 0x139a197c04b1419 0x131c2658529837e 0x1af419788c9098f 0x2944858911142a)) (q (w 0x281438f87290e12 0x1cfa265c45b08ba 0x131c2e147018d22 0x36c0d08015065e) (w 0x299c5098a1512ba 0x1d22197c33f04ca 0x132c380832f0ee6 0x1afc425840f067e)))))))) (q (q (q (q (q (q (q (w 0x281429383e10b2e 0x1c8c097845b08ba 0x2434183432f8146 0x28ac14444c78b82) (w 0xbcc0fa44cb8b46 0x1c06025828905de 0x1dce26585c30a8a 0x15140fa88d90a25)) (q (w 0x1dcc2c5826b0b86 0xb6c2cb86bf10b2 0xcbc3da87ab0e62 0x28c391845b08ba) (w 0x1ae2097c04b025e 0x22a2197c5210a3e 0xe842b04723940a 0x250c4344773872e))) (q (q (w 0x2f40518a13102e 0x26223cbc26f025e 0x16a41b447af8b56 0x1ef62e785cd0742) (w 0x1f2e02586b51039 0x1e5c05182930f51 0x1f4e50987108f2f 0x1ef41cb815b0949)) (q (w 0x16ac14e85cc8fcf 0x11643f3853a853b 0x289c3e947e79432 0x1fdc39187b48fef) (w 0x4bc22e80bd08b6 0x16543cb849f0526 0x4be293840d07f2 0x1ae2326c3410c99)))) (q (q (q (w 0x8dc2fa47238302 0x11544a747978472 0xd941b347f788ca 0xc8c1a1874286cb) (w 0x121c087841286cf 0x1c1b4860f073e 0x34c08e83e10006 0x14c1af40078182)) (q (w 0x28543d4410f8686 0x11d40974487902e 0x1d6c17a80468c1f 0x284c06d86cd0912) (w 0x183c38e88170f52 0xa4c097846f0a4e 0x20343d48abf0146 0x28c14985270e3a))) (q (q (w 0x171e2e38722808f 0x28c02382650f51 0x11e09784750526 0x7d23a1c587099d) (w 0x12c17841f58096 0x201602588fa85e3 0x247a408c04b10f1 0x12c167481b8096)) (q (w 0x20a602588ba859f 0x26ba20bc04b082d 0x12c498482d8096 0x226e02589b890f3) (w 0x22aa1aec04b06b9 0x12c35a48a78096 0x19ce02586728d6b 0x321d4c04b0751))))) (q (q (q (q (w 0x12c2a9400d8096 0x1f6e02587da8aa7 0x234a455c04b12ed 0x12c00848bb8096) (w 0x4e02580128023 0x2a02464c04b149d 0x12c4b548d38096 0x1d6025807491f7)) (q (w 0x47a154c04b0551 0x12c1d3411f8096 0x1cbe025872e874f 0x2aa2162c04b0589) (w 0x12c487490d8096 0x246e025891a921f 0x24d248fc04b1255 0x12c3c0492b8096))) (q (q (w 0x183e0e0860e8097 0x24323c0c4170505 0xa410580871176 0xb940ab82830276) (w 0x119c39e4029940a 0x1ea413287d7010f 0xa4c29380a30e3a 0xd72172c60f0382)) (q (w 0xb94023435d8bc6 0x3436740478382 0x1ea4348873c8a4f 0x16d425d460f8e3a) (w 0x169c01689068977 0x11ac5098523090e 0x67c339830688d7 0x1ed43a785db05ea)))) (q (q (q (w 0x11d4244846b0f52 0x12e40e0812f0526 0x222a023c2e5008e 0x44293412f85a6) (w 0x14fc26842e58026 0x121e288846b832e 0x14440cb853f09ad 0xce403581de89af)) (q (w 0x149e39783028a47 0xb24397453f85e2 0x1d8411f88aa8b4f 0xbbc39745b585aa) (w 0x21123b0c30d060e 0x1d8416486730e5e 0x21162838aba8faf 0x241e38e80cd0f51))) (q (q (w 0x31c38480d10e21 0x243629684c2818f 0xb72422c19b1089 0x39436640a5814a) (w 0x93c0fa42dd81b2 0x66c49742438486 0x24ce16d87609263 0x149a2d3c5a713ad)) (q (w 0x92c55149358276 0x25de05e8a2692d7 0x3400980110029 0x260e09c82c49303) (w 0x1c2406f80f10d79 0x26be3dc880c9313 0x26a24dcc7b90c95 0xbbc0fa49a981b2)))))) (q (q (q (q (q (w 0x111c2c7876e93af 0x278e023805093bf 0xda23e9c7d30e51 0x113c2608825072e) (w 0x11d408980cb094a 0x116c3e941138626 0x11d44c380bd0226 0x212c47186c910fe)) (q (w 0x44e1f085970d7e 0x1e8a502c5ff13c5 0x2814388810306ce 0x238c1898475130e) (w 0x113c20086bf1096 0x1b0443e83e10226 0x209434241138b2e 0x283613287008d0b))) (q (q (w 0x14fa50dc2830326 0x163c143453f8276 0x293e29f81529493 0x29de41681b302e1) (w 0xc0c125853f02d5 0x1cc453bc2f514ee 0x278c502874f08ce 0x16d253dc48908de)) (q (w 0x6cc4ee45b58bb6 0x26c650d89b105e6 0x1d8205bc0b702d5 0x1d3c2d3c5db0b4e) (w 0x28143d487b51437 0x29ec244811313c6 0x2a06509874894f7 0x15d414f84bb0e45)))) (q (q (q (w 0xa7e2d28859053a 0xbb4085836713d1 0x1974322821d007e 0x21642e483a10622) (w 0xa7c1f0884b081e 0x172418883a10cba 0x212c42c8401081e 0x119422a887d109e)) (q (w 0x165c4c386c10d7e 0xa7e1f085a510d2 0x212c42c8651081d 0x261c35f882508ca) (w 0x12ee3cf83e10b2e 0x1ed42bac5db1265 0x1c4406380cb0976 0x169c29c874e8977))) (q (q (w 0x1c4425d829f0f6a 0x44c53d8a050f52 0x178c097411393c6 0x12ee32686b8825f) (w 0x278c24481f10e9d 0xbcc4eb4539940a 0x194621988a30c9b 0x1d2406d80eb002a)) (q (w 0x116c22e8659144e 0x165420683f9093e 0xa0c0e883028cb3 0x19744fa8a3883a3) (w 0x1bbc391c45507fe 0x74416984670e6e 0x13c03683a1043a 0x2474092840f1102))))) (q (q (q (q (w 0x1b24232884b10b2 0xa7c2cb82e70d7e 0x44408e83e110d2 0x26c44f181130a72) (w 0x194436641d193c6 0x194632c88170cb2 0x1004207833f1371 0x1b0435f887d1096)) (q (w 0x19442da83e10b2e 0x2f406d80eb053e 0x14e408989e303a2 0x10341fc8a2683a3) (w 0x1c8a32cc5950ca3 0xa7c4408465043a 0x44c088811d10d2 0x2584364891d10b2))) (q (q (w 0xf842cb86bf1096 0x176c3eb47238a72 0x1bd439187b5104b 0x1e8c092804f00da) (w 0x7444f181130cb2 0x36457a86ce8cb3 0x1ea422e873101ca 0x44c2ca840d07f2)) (q (w 0x20940e8865913c6 0x196405e829f0f6a 0x44e4f1853903a2 0x1c7a0e8c329139d) (w 0x15442e5429f8f72 0x19664c186688a73 0xd7a157c2af06c5 0x212c1a18413006a)))) (q (q (q (w 0xd6364891d0d7e 0xf842d284550975 0x1b7c3bf44bb8626 0xe0415747238f72) (w 0x247420080bd000e 0x1b2401a887d1096 0xf842cb86c10d7e 0xabe088847f0226)) (q (w 0x119425685db0e51 0x10040668907000e 0x1afc01a887d1096 0x9bc1f085970d82) (w 0x11fc23a846f0226 0xfe42ca840d087e 0x1ac32c4007855e 0x2bdc39b8755024a))) (q (q (w 0x100201ac0bd01a2 0x44c1f080351186 0xd6003848908de 0x21f420080cd0e2d) (w 0x44c1f085970d82 0x1ca2003c035000e 0xa5438e40358b4e 0x11c0038050855f)) (q (w 0x10fe2f188fa800f 0x111a2d3c82d1269 0xc9c0c0858504be 0x165c36085a507c2) (w 0xe0c32e84890eaa 0x1966188848508fe 0x122432c88250ecd 0xb7232cc00703e2))))))) (q (q (q (q (q (q (w 0x119c39e8a27114a 0x1d6c2ca840d07f2 0x230e23a84890cb2 0xbd403580b701fd) (w 0xfe421d812d0252 0x44c1378595081a 0x11d4244875b08de 0x11fc1c1837b0292)) (q (w 0x230c23a8311090a 0x12ea05bc0070cb2 0xc9c188836704c6 0x1a1453b870886f7) (w 0x11bc194837b0826 0x119c425846508fe 0x44a209c31107c2 0x12ee38b8485852a))) (q (q (w 0x12ea32cc2950d79 0x44c2cb86bf0826 0x12ee2a885628827 0x1e00380b70825) (w 0x122400382950e15 0x1c72003c113016e 0xd43854413806a 0x122423a84850e3a)) (q (w 0x11c0288007016e 0x34c2f587f6800f 0x268201ac4010182 0x119422a87f706f6) (w 0x216444083a1006a 0x21f4425840f007e 0x1b0435f83e10532 0x1c0898597130e)))) (q (q (q (w 0xe041b18344806b 0x49402783770f7a 0xb8c327868306ca 0x34c01f85e70b1a) (w 0x103c05e80c101a2 0x212c42c891d0802 0x1b0435f86c910fa 0x44c1f08597130e)) (q (w 0x44408e8035000e 0x142c4ef40b7893e 0x21f44bb8400868b 0x10341fc85970d82) (w 0x2de05b859507c2 0x33406385750e51 0x165c360887d0802 0xd4089826f07c2))) (q (q (w 0xb8c3f340c7816e 0x304069803f0c1a 0x21fc200840f019a 0x1b2443e884b10b2) (w 0xa644c386c10d7e 0x1c08983e10b2e 0x34c06382ae81a7 0x26e205bc113016e)) (q (w 0x212c207833f104a 0x1c1f085970d7e 0x1d0a063c0b7006a 0x29cc28880d38a7a) (w 0xabe14a87168227 0x4b403287b90ccd 0x44430680af1392 0x26bc22783670216))))) (q (q (q (q (w 0xfe419483270876 0x2dc1888595081a 0x103c01f833f018e 0xf842cb86bf1096) (w 0x1f821b2c007130e 0x194334436788ba 0x111c093812d04da 0x10ec3f6873705b6)) (q (w 0x10341b2836707f2 0x49e06380350b2a 0x26bc227863d053d 0xf842078961067e) (w 0xe0c1888329064e 0x176440d8754853f 0x1cdc3f4810704ae 0x1f8422e87170fda))) (q (q (w 0x212c14f8035107e 0x49c06385970d7e 0x179201ac007016e 0x22e418583030ce6) (w 0x173c2b482e7046a 0x15744f483970742 0x16543f0844f006a 0x255442c83830622)) (q (w 0xf84207803f0d8e 0x1afc425829f107e 0x2dc06381270b2e 0x1e0238051000e) (w 0x28ba01ac8c90611 0x1afc42c85cb05ce 0x97c28e85210b2e 0xf8429086c10b0a)))) (q (q (q (w 0x11c3ca85970a3e 0xa543904007800e 0x21e411f882c808f 0x2bcc27340b78ec2) (w 0x1b7c27240c78a1a 0xa7e4ab8568824f 0xc46132895f0e01 0x6c21b2c43d1325)) (q (w 0x297420b43678baa 0x7460e8840086ef 0x21f420083270fd5 0x9941bb437b8cf2) (w 0xe0652c81dc86ef 0x1b7c1d881f5049e 0x1434428876f045e 0xa2c135858f051a))) (q (q (w 0x17fc3d9840d049f 0x93a1c1c1b9000e 0xe5e206824f8372 0x293a242c19712d9) (w 0x159a2b1c2d3113a 0x13422b3c37d0682 0x7d22bac53d0a22 0x19434b45858a8a)) (q (w 0x2b9426845e780d6 0x1a62327c4d30c1b 0xe2c258468393da 0x27322dec7890b7a) (w 0x75a342c9b71162 0x12ea0dac1b50482 0xbc5724217842e 0xc5a120c4d309a2)))))) (q (q (q (q (q (w 0x194c44944bb8af6 0xb6c398474386fa 0x1ef619c88288ec3 0x21441d882430701) (w 0x6e4223834504d6 0x142c3f3c40d0487 0x224e05e841c90a3 0x31a429c34310a5)) (q (w 0xbc4487489d8372 0x2bdc48a86e29187 0x1d9417388ad0cf6 0x111c0b8828d04da) (w 0xf8440f83270372 0x1fac23387470ed6 0x144c3914907800e 0x178c48385138372))) (q (q (w 0x10341278007102a 0xbac2a78626920f 0x23c433d85c90f5e 0x119422a884f0dd2) (w 0x122441f86790cfe 0x124c1ca490f8b4a 0xc0c0b5816704aa 0x5c445c882d0b4e)) (q (w 0x41c487449385ea 0x243c2498764921f 0x178c41784670e8e 0xe0c00387d50e4e) (w 0x25ac46144938bc2 0x1cf43ad88c385ea 0x177c4098467121e 0x124c40a87c30e3a)))) (q (q (q (w 0x124e1c18007120e 0x1c24988611065 0x241e22d88328927 0x124e1cb80070926) (w 0x243e39782ff0359 0x296248acadf1159 0x2dc3a349338762 0x20cc249800708ce)) (q (w 0xf4c2584935800e 0x24d424981b092c3 0x24d60c686268927 0x24524b5c18904f1) (w 0x176c40a49158ed6 0x24524b6c0070926 0x127c21d87d9001e 0x11743a383f9081a))) (q (q (w 0x1c393800712da 0x24564b383e48fb3 0xbfc3b44967817a 0x1dac3a547699146) (w 0x25542b5474b944e 0x176c23a88148ed7 0x261e003849312ef 0x261c41f83e106f5)) (q (w 0x1c3ec8383019a 0x169c02582b086f7 0xc0c45c824b0e5e 0x41c3b2804b85ea) (w 0x1d1c24982db06f6 0x1c3ec896d08ba 0x1d9412a85fa8563 0xdee0be81750e0a))))) (q (q (q (q (w 0x741e383c101f5 0x10041bd8121094a 0x212c309887d0d12 0x116422786810cf2) (w 0x176416d882f107e 0x11743a380cd0faa 0xb6c025401d87c2 0xac400e81070eca)) (q (w 0x261c4b6845d0e8e 0x1c24983830fb2 0x22cc2c182788097 0x12c3eb849281f7) (w 0xac602d87ea8097 0xd62249c3970095 0x1ab42b045a78686 0x6140e845fb86fa))) (q (q (w 0x1a2c344887d06fa 0xf8422783c7094a 0x25942d38630830b 0xf8433c867d10fa) (w 0x255c25241d1864e 0x88c45545a78ac2 0x1c3c53887908c63 0x19f6559873e8cf3)) (q (w 0x264c1fc80a30879 0xc1a340c70f081a 0x1f6646886318c62 0x25b639b895785b6) (w 0x238c1a180030a75 0xf841e3874303a2 0xb6c2d041d1864e 0x14240e887450a77)))) (q (q (q (w 0x25b405e859b0972 0x2f42d0474381a2 0x142428282db0b43 0x3442cd87430cfa) (w 0x142429d4743823a 0x29c43a1873d0a0a 0x1a042cd80bd01a2 0x117439b40d18926)) (q (w 0x27d23a1c9570a77 0x162c265496d80ba 0x14ac15985bf0997 0x17f40c586e101f6) (w 0x271c33688590cea 0x3ee19384010ce2 0x3ec22e8a95098d 0xc9c200866d10b2))) (q (q (w 0x3ee3a1847507c2 0x1daa336c5050f95 0x131c2e286e70a56 0x234411a866d078e) (w 0x166c23a867d05b6 0x3ee3a180fb08ba 0xacc4b687db0dfd 0x160c2fe896504f2)) (q (w 0x100445986750ce2 0x203440983270316 0x14142848a710fc2 0x166c06880fb0cf2) (w 0x346249868107c2 0x1b8207dc05d1275 0x28c3d4466d9162 0x19d619386848ce3))))))))) (q (q (q (q (q (q (q (q (w 0xb54398845d0f51 0x14142a9467985b6 0xc3233ec7110b36 0x29c433c86318c62) (w 0x175406884930cfa 0x19e6148805081a3 0x1f6c18582c91175 0x72c1b2467d85ea)) (q (w 0x444249840d07f2 0xc9c20e40d181a2 0x19d41938892883b 0x146c1f085051032) (w 0xcbc34c44938a3e 0xc9c20e8a2d04e2 0xf843f285051032 0x17542cd851f0a36))) (q (q (w 0x124c3f2427181a2 0x1eb416a85d50b36 0x258a068c0d104e2 0x15fa068c0d109da) (w 0x19e2138c25f141e 0xb642db432f8382 0x134401887b70672 0x12dc29e8503099e)) (q (w 0x124e22e8746883b 0x193440845038fb2 0x140c2bfc2d90a3f 0x2052281c0d1000e) (w 0x12c3cd85030146 0x1932281c0d1000e 0x39c31046759582 0x1a1606887ea8d03)))) (q (q (q (w 0x68438046e1800e 0xc3237fc265142a 0x136233ac3070cea 0xb64339864d13ee) (w 0x12ea33ac4b70cea 0x173c2e685510a9e 0x2b6c48a44bb8f5e 0x7461f081d1064e)) (q (w 0x55c02e832112cd 0x80410288f709aa 0x204416d81eb0a8a 0x1d1c025879b05fe) (w 0x74440f84b708ba 0xfe421d83e1023a 0x176c40a86e1081a 0x1c9c28185d9105e))) (q (q (w 0x55a3a1c0d1000e 0x26d4382807b1352 0x18dc2e186890b5a 0xbbc0fb85450eca) (w 0xc0c173864d05ea 0x207c22c844f0e86 0x11743a382db03a2 0x25dc393811d07c2)) (q (w 0x1c40a85d9105e 0x176c1fc86e10876 0x746068840d0a06 0x1c22e8a7d0e8d) (w 0x205421d81d10f66 0x1c39385030bb6 0x746068840d07f2 0x2052281c7d70f35))))) (q (q (q (q (w 0x13fc28146e18396 0x1d0e06888d3105e 0x1d1c09680650e95 0x10ec27f845d0f36) (w 0x17642ed882f102a 0x1c9c20683f90e86 0x13c4417474381a2 0x1d0c342474b903e)) (q (w 0x16dc19c474383a2 0x9023b5c1a50b6f 0x1e3e25b878f0336 0x13fc278879b103e) (w 0x8fc18247b789da 0x1423e5c7230c9a 0x27fc53147d98526 0x22c60f3878a9127))) (q (q (w 0x772459c7d90e85 0x19d439649158e5e 0x74427688b30fce 0x13bc40648b38e86) (w 0x13dc3c249679026 0x26862a989878f56 0x1344267876b0f45 0xfe44d084b70a7a)) (q (w 0x22cc3a181d109da 0x1c3c27e87249343 0x1ec427e87849353 0x26c605e8a12935f) (w 0x268444984ed0ce9 0x15c233ac74303a2 0x19cc29e88c90aaa 0xb2416a8987135e)))) (q (q (q (w 0x1d0c0e884ed0cea 0x13b43f342c99166 0x1f9e16481d10ceb 0x1f2e25b84850f95) (w 0x75a3e0c4ed0f82 0x66c242872f1256 0x1d124d0c4b704ce 0x117439f49af88ba)) (q (w 0x1a044b389af09de 0x1f044d088b50b6a 0x22cc3a187e709da 0x1e8a164c1d10592) (w 0xb2645982c905aa 0x134426782d50ed5 0x1e4c25b853d083a 0x133a20ec4ed0f32))) (q (q (w 0x15d429e819d0b6e 0x1f2c3964575896e 0x13d420e84ed0cea 0x15fc1fc850109f6) (w 0xb263a181d10592 0x1d0c0e885d91161 0x36451345b78592 0x19a233ac40d07f2)) (q (w 0x1cdc31586750ed2 0xfe421d87e108ba 0x176c27680d1081a 0x7442db82c90e2e) (w 0x12dc242851e8b6f 0x13ec39687990c57 0xb242ec85b70a02 0x7460e884ed0e86)))))) (q (q (q (q (q (w 0x15fc2ba42c98fca 0x1e5441188190bb2 0xb2428084fb09ea 0x744413800709da) (w 0x7220e8c0d107f2 0xc0c1468235035e 0x89611284d88593 0xa1a093c12709cd)) (q (w 0x6e421985b78c9a 0x444303443384ca 0x19d606881d10c0f 0x19a201ac2f10069) (w 0x1a06009800d0022 0x1a140e882950f45 0xa5c219878a8e87 0x1a1634281d10e86))) (q (q (w 0x140e06886750a05 0x15d42b885550ce5 0x1f3c3d8885f04ae 0x107414a84ed0b66) (w 0x1c28084fb09ea 0x1a140e883f90a06 0x40c1bd81848a07 0x12c278801d0212)) (q (w 0x1d1c16d86070f36 0x20bc40a80cd08ba 0x34441387b312ee 0x176c2ec868503a2) (w 0x15641c0401d8a06 0x1c8c3bf81b9044a 0x13b43cc84b70ede 0x1c28084fb0e5a)))) (q (q (q (w 0x103428185d9003a 0x28f4464401d8d0a 0x70437f85528213 0x10cc3cd4185803a) (w 0x616068801d030a 0x41c0ba8855107d 0x17c4d8894d0eca 0x1e6c3db804a8703)) (q (w 0x25dc41788150702 0x209c0c285d90bb6 0x1a140e880d107f2 0x1072068c01d05aa) (w 0x13ec28083f90866 0x1e620c2c00709ea 0x6142ec872d0f1e 0x1c28084fb09da))) (q (q (w 0xfe400e82d501a2 0x15040fa401d8d0a 0x616178881081a3 0x1eaa0e8c5af0b09) (w 0x17121c0c54d14ea 0x74616785c103a2 0x139427181bf06a1 0x82426a441d8ab6)) (q (w 0xdf42a786b08a07 0x11240a34575877e 0x161607485dc8893 0x288a2eec4f10ced) (w 0xc541f146078856 0x12061f3848087c7 0x1bca33ac4ff12d9 0xc4c4f4467788fa))))) (q (q (q (q (w 0x146628d85188d0b 0x90a2b3c3bf0acd 0x19ac18b42438a16 0x18bc004861a862f) (w 0x170c2c88409099a 0x3d4141827f0b16 0x174c4c840f585c2 0x133606c898285c3)) (q (w 0x1002014c0e70051 0x2abc3c34401864e 0x16bc06845d388ea 0x1ec2068c5c10b8a) (w 0x8bc451462f950e 0x1ee4391855906a2 0x4f40b546b18efe 0x1bfe138896a8de7))) (q (q (w 0x2aa166c2cd0545 0x1bdc3c542498492 0x1d0c27a87928e87 0x163c14447438dee) (w 0xa3c17385ce8ed7 0x139c274858f0a9a 0x212c42c88e3067e 0x13d438b478788ea)) (q (w 0x296448d47938e3e 0x7be0f785550586 0x1e8a161c22f0e45 0x1eaa2aac7b109f6) (w 0x12923dbc78509f2 0x19f437a429f853e 0x1f060ba817d0e9e 0x2843e2821f0119)))) (q (q (q (w 0x19f430186f50476 0x41c081874f0bd6 0x184c30489550242 0xd0434a868f0656) (w 0x23bc25288ed0686 0xf1c02f84f30f3e 0x11d42ea87a30f82 0x40e148862f0f56)) (q (w 0x19e43d282e10f51 0x14455a801d0206 0xb6c0bd87088207 0xbd433e83070dda) (w 0x1bb416d87da843f 0x1c2c0b981770e12 0x181430e421f843e 0x86c1d18183011a))) (q (q (w 0x28407d81c90076 0x19f437680590836 0x1c941e384ff0e16 0x114c28c403b843e) (w 0x1c241be85510f5e 0xa7c2b5852b11ba 0x25543448859023a 0xf1c23a84a50d1e)) (q (w 0x17bc08583e8811b 0xcac3d785f30bea 0x8e447788ed0686 0xec04681c5046e) (w 0x1824425885911d6 0x1a54344868d0c4a 0x62c23a821f094a 0x13fc1e385050e3e))))))) (q (q (q (q (q (q (w 0x1c5c2cd87250e3a 0x1c642ea8a8705c2 0x474388870f0e42 0x22aa046c01d0206) (w 0x23fa050c309048a 0x22ec054408d811a 0x1dc07981568207 0x5b41d580aa8307)) (q (w 0x3e42024095812a 0x16b41f6897d0c02 0x88e11181f48437 0x212c42c854d1105) (w 0x129419f868909d2 0x18ca14fc47510e2 0xf1c3f543a38372 0x1f5c2ec882f053e))) (q (q (w 0xa7e1b388150372 0x130c29784810c79 0x1c1412a81d50312 0x13c02d805506a6) (w 0x184c421884b0242 0x1a5434586890682 0x207c1e384a510e2 0x142c283882f0fd6)) (q (w 0x41c0ba829f09da 0x20540f8876508ee 0xd9c3ea88270372 0x25ba14fc08d104a) (w 0x2a9a1a9c4b7033a 0x21042e482e70a9a 0x216423a87870afa 0xc7c18d876e87db)))) (q (q (q (w 0xb0e161877e8903 0xad615a82bb0be5 0xfa41f385dd129d 0x11d41be82bb8822) (w 0x5d44a844e99096 0x20943d48475134a 0x142c14a87b10f46 0x1f3c2cb452f8372)) (q (w 0x1ea41f686bf0c56 0x6e42978825052a 0x13aa14fc29f011a 0xcfc2a682e71492) (w 0x104420a88831082 0x103a297c84b10b2 0x173c420854d137a 0x1afc42588590bbb))) (q (q (w 0x90c39284fb0b2e 0xb9c2c784890e2e 0x5c4146828b0e16 0x23414f81b9081a) (w 0x17bc12787268bdf 0x236206808d053e 0x248a14fc0e10d9d 0x162c14745ef81c2)) (q (w 0x18162d188591456 0x1dfc19f854d1109 0x4c18c461d8f72 0x18ae19b83330022) (w 0x18ce28581b907d9 0xd8c1b0832510a5 0x1a4c32680a08edf 0x102416d81571212))))) (q (q (q (q (w 0x2374050c5c10b12 0xa543fd874705b6 0x23406280bd003a 0x1a2448b87ea8eff) (w 0xdec3b281070a5e 0x19e440a81f10372 0x1d1c4bb882f05b6 0x1dfc2ed85d9052a)) (q (w 0x1ea21bdc08d018a 0x1dfe23a84891436 0x14bc35f8a790f45 0x23fc3bf81b9022a) (w 0xdec3d887b3011a 0x176c050833c86f7 0x214447f40a185b6 0xd9c1bdc37b067b))) (q (q (w 0x1fa427987e28eff 0x1dfc33c47879296 0x1cc42ea89568eff 0x13a41c088828f83) (w 0x212c23a879f0f5a 0x1a24421811510b2 0x11d41e384a50d16 0x1ea43e081790186)) (q (w 0x1e8c00e87a505c2 0x1dfc046837b0c5e 0x45620988fe8187 0xdee23f83e70821) (w 0x45606185b30229 0x4742c6860b01ad 0x15a429b8a8881af 0x253c3cb83c30ad6)))) (q (q (q (w 0x17ac08683e88703 0x187430287888787 0xe041bf870f0372 0x13ec390811d129e) (w 0x1c941be88591096 0x17d40fb881087cf 0xe142e6855105ce 0x2fc1e183e70b52)) (q (w 0x176c0508709019e 0x212c42c89550f5e 0x13ec2cb86bf0d8e 0x1c8408e808d017a) (w 0x122400e87190e22 0x30c38b80c30e4a 0xe1612187d88143 0x1c4438580a1081a))) (q (q (w 0x1c9c38e81150186 0x6406b40a18186 0xc8435983e50162 0x1014205834307be) (w 0x1b2448e814b0c7e 0xf1c4d284410b2e 0x1c6405e840d09f6 0x1c5c23a849f0e4e)) (q (w 0x7404680a10e4a 0x131a050c33d0186 0x114c1c040b185b6 0x1c2406780bf0786) (w 0x255401d80b10f5e 0x212c42c837d11d6 0x1a3434786250c12 0x87c25286950d12)))))) (q (q (q (q (q (w 0xe5c38784ff0baa 0x1c84388811d04ea 0xb8438e83c708ea 0x23400e87190142) (w 0x30c38b80c30e4a 0x13201dc0a1150e 0x1361a684eb0772 0xbd43ad84890bb9)) (q (w 0xa2c146858f05ce 0xb0c2ed85bc811b 0x10d4223828d0b16 0xec050c1cb0372) (w 0x212c42c808c8163 0x1f8427d85970d7e 0x20543ec81b91026 0x2843d4408d8162))) (q (q (w 0x100a046c03b011a 0x34009831d0632 0x78425a83d30022 0xec2eb84350962) (w 0x150401a40a1811a 0xd62e085c50b5e 0x103405083851029 0x90c0e540a1811a)) (q (w 0x23405087a90163 0xc8433a40a1881a 0xec48180a0817f 0x35e13788fe8143) (w 0x1644143411583e2 0x59c46f816c83c3 0x9f2049c093012a 0xac438240958326)))) (q (q (q (w 0x44c2d6862a84eb 0x14c4204411394e6 0x25740d442b189aa 0x6a616a8265142a) (w 0x2b8c068c67301a1 0x22e301808a867b 0xd21a1c2470ce5 0x1b6c3d4403585b6)) (q (w 0x2b4a1a6c7d90e3a 0x22442c382d905aa 0x103a1c2c53d14e6 0x1d82189c313062a) (w 0x281c339431585aa 0x1ec436d872487cf 0x11fe23a89a48827 0x1934143c1bf050d))) (q (q (w 0x99435e81a10963 0x1f4c07180f7142a 0x15fc31840f791fe 0xf9e17e83e6896b) (w 0x170c2c489fd0811 0xb6c074854902ae 0xfa408583c2898f 0x11b63bc846c8787)) (q (w 0x1d226ac4ab0159 0xf9c274c28904d6 0xf9e37a874f05ea 0x5cc0bd84b50db6) (w 0x14de03081248a63 0x15e02b832b07c9 0x1cfa2a4c5490b85 0x3d401d4589898e))))) (q (q (q (q (w 0x8741a3458d8e12 0x15f442083478b92 0x104401f86848b53 0xbd4274403f881e) (w 0x1ebc1e1838089d3 0x14c629889a48b7b 0x1f6420984c70e62 0x1706028829711a6)) (q (w 0x170407785311501 0xa5c3ec84130b66 0x14c646984c700a2 0x1b6c29887d90f45) (w 0x236c42086368a63 0x2164230828705ce 0x38c35f81f70d7a 0x6a42c6802d04f6))) (q (q (w 0x1f4c3928a150b2e 0x16cc29888ff0e42 0xa5c08e87d90b2a 0x1ec20d4c8d300a2) (w 0x9ee46987d908fe 0xa1e0c282d909d1 0x5ec0b986f50e9e 0x170c537807088ff)) (q (w 0x8428f854500f6 0x1cc44438157024a 0x1f6413d847f062a 0x11d40d487a3003a) (w 0x6a407b86db0fb2 0xa5c23a85950b66 0x104a07bc7d900a2 0xa5c46980f709fa)))) (q (q (q (w 0xc0a07bc7d900a2 0x8b433941a98ce6 0x1b404981a8845b 0x1c0c17a809384aa) (w 0x24e437c41a98ec6 0xaee1a082ba84f7 0x1f5a209c5d91561 0x3dc24f814107ce)) (q (w 0x144429e841287cf 0x14fc04086688827 0x2bdc0ab81530bde 0x1d5439b80e905b6) (w 0x7540cb864c88ff 0x37433481b71146 0x1b412a812501da 0xeec20981d30df2))) (q (q (w 0x37404986d48827 0x9ec17a88a501da 0x5cc0bd840d0eaa 0x3a413d4093893e) (w 0x24c23f81770e6e 0x7c1ab840e8127 0x63c06780730b52 0x1a9c1e180ad0656)) (q (w 0x17e44a7806d04aa 0x20743d888230e06 0x47424f814110a2 0xeec42c884b0222) (w 0x1b0422983c9077a 0x7e07b85970d7e 0x3dc42884c70e89 0x103442881a8819f)))))))) (q (q (q (q (q (q (w 0x33c00f83c9093e 0x1b2443f84a50982 0x7e07b8597134a 0x3dc2cb86330d7d) (w 0x62446d84ba819f 0x6e429781d502b6 0x1d14377806d04aa 0x44408e84c70e82)) (q (w 0x16240bb817310b2 0x210c00f8173019e 0x3dc2cb86bf0d82 0x6e437f81d482b7) (w 0xf9c378806d04aa 0x216436585fd03e2 0x56c07b85970d7e 0x7c0a6814b02f6))) (q (q (w 0x131c0f8872a803f 0x3dc0ad80cf003e 0x212c42c861c803f 0x7c07b85970d7e) (w 0x33e2ec833c803f 0x251c42082e70519 0x1f9439b8453007e 0xf0442c884b0382)) (q (w 0x3dc06784c70fd2 0x129426086bf003e 0x104c2cb86c910fe 0x165c364887f094a) (w 0x7c049801f01ee 0x1474323401f81ee 0x11d400f403f8a36 0x24e137803a803f)))) (q (q (q (w 0x3da00fc01f0075 0x133a00fc01f0bfe 0x3da067c38b0712 0xbbc0d6414b90a2) (w 0x7a0c7c91502b7 0x52c358814b0e5a 0xac200fc40d01ee 0x7c1a640f78a06)) (q (w 0x52e00f8791052e 0x1c7442881410119 0x2360a5801f0b2a 0x30a0d4c2550605) (w 0x52c04681110866 0x30e15d8414811b 0x23200fc01f0141 0x17fc00f408d8396))) (q (q (w 0x153409a401f811a 0x2860dc89dc811b 0x216431e894311b5 0xc9419586891096) (w 0x5e44768567094a 0x1d1c36d872700be 0x209c3ea847501ea 0xf1c3cd881f09f2)) (q (w 0x3d600f8815105e 0x23da09ac5bd0ec9 0x52e18182c900ba 0xb9c17a88db0269) (w 0x19cc28f81eb0296 0x23ac4aa81bd00ae 0x212c42c837d07da 0x1a24346868f0c4a))))) (q (q (q (q (w 0x13e441387d50d2a 0xa1c382413588ea 0x12940b9817b0eca 0x1d1c23a83c7026a) (w 0xec4178815098e 0x7c40f87b30316 0x1fac3cd851701ea 0x3d625a85d9003e)) (q (w 0xea09ac8c50975 0x52e2ea85531206 0x189a07ac1cb01ea 0xc5c25e818d064a) (w 0x17342a8857b0a32 0x63627885cf11b6 0xfe41183c7007d 0x118c3fa8ac30e81))) (q (q (w 0x6e43ec41ad88b6 0x9ee41c828d0f5a 0x4b406c874d0cc5 0xafc3a081291392) (w 0x280420f4287885e 0x1cbc47984808563 0x165c3ec84ed131e 0x994136826b0f5a)) (q (w 0x1f9215dc28b0b1e 0x6e43ca85970a02 0x172c37288c10576 0x1474290827b05ce) (w 0xaee01f87e484f7 0x28ec173846f0b9d 0x10c44c942c9851a 0xd3621888b6867b)))) (q (q (q (w 0xfac51683270fe9 0x272c4df88190fca 0x173c371884309da 0xb9c218859f0a3a) (w 0x108a1a6c34d050a 0x10c41a6846f11aa 0xa1c0d6880e869b 0xb24371884f13aa)) (q (w 0xd3414582650f5a 0x1474218833d1056 0x6b413d8826835b 0x9ee14a87ac835b) (w 0x1fd2143c3271459 0x20ec351874108ce 0x9941bb88950cc6 0x22f414a81cb0f5a))) (q (q (w 0xb26415899d104e 0xb9c14a88390f59 0x148436888590b96 0x2744143434d8a3a) (w 0x24c440c84f50b2e 0xa540e587ad06ee 0xb2421387f50fca 0x6b4390899d104e)) (q (w 0x16d43d642879006 0x72c3c18827052a 0x6b439082870593 0x13d43f242879006) (w 0x72c49888190b2e 0x23042dd82b304f6 0x220437186e5109e 0xb2441589c3104e)))))) (q (q (q (q (q (w 0x1c8428e85210a36 0x208c159888a84f7 0x72c16484fb13aa 0xd3437288c10b2e) (w 0x129c41387e51432 0xa1c237827b085a 0x9ee40181ad0e42 0xb543a084631055)) (q (w 0x210c335428785a6 0x173c40c86e309f2 0x20e438082e70342 0x11f4143892f0312) (w 0x17fc3ca894d0ebe 0xa1e132851d0fca 0x203a164c3df0849 0x11c3d64287850e))) (q (q (w 0x200c0d6827b050e 0xd3633c87ac808f 0x1fd422d89631055 0x209c1a6850d12e2) (w 0xd5e28a8678869b 0x203c14380470699 0x200c0d6872104f6 0x6b627f87c4808f)) (q (w 0x7e649481f90f55 0x9ee2a082d90b89 0xa1e3d2801d0f4d 0xd3638d82951011) (w 0xf0600f801d0d0d 0xf9e2ed87d70395 0xf2e519801d0795 0x103e23c854f0b9d)))) (q (q (q (w 0x104e145826b0e5d 0x2ea211c62b0805 0x5205dc3f304da 0x116c23186871452) (w 0xc4450182268867 0x29d43f9447f84ca 0x1f343d7854d031a 0x1a24421885906fa)) (q (w 0x1fe41e384a50d16 0x1eec23187fd150e 0x6360b984770fea 0xa24173847f0f4a) (w 0x4443b8859510ca 0x1d5a253c4390fe2 0x1ff2253c4a70d4a 0x1fc225ac99308c6))) (q (q (w 0x1ce425384b50396 0xa2c22381bf0b0a 0x9e431a89ea894f 0x1ff225ac5b3057e) (w 0x62c3fc84b51326 0x167c3f9878d0a12 0x11fc3d289cb0efa 0x1d5c2ea867c896b)) (q (w 0x12ee0bd81730df6 0x175453f85bd0ead 0x62c13c82b308a6 0x11fc3d287f50f76) (w 0x1a542fe878d09fe 0x1a241be88591096 0x12ec252868f12aa 0x134a25dc3c708ea))))) (q (q (q (q (w 0x131e2c784c18a0a 0x118c3fe84bb0ba1 0x1ff2267c25f0b36 0x14243fc89750976) (w 0x1fc426387f3099e 0x10e44328771049e 0xbc01684b50862 0x16540a480ff002e)) (q (w 0x97c05e847f0222 0x18c207fc4a704da 0x1bac2fe82790566 0x97e3c6818b04be) (w 0x13ac18b833f0d05 0x15342a8857b0b56 0x1f342e688db1082 0x166423a825f081e))) (q (q (w 0x2f408887bb0ee2 0x1e340c584ed0b1e 0x264c28487f90a1a 0x6fc14682e7094e) (w 0x1e9407f87390b0a 0x97e53887f108fe 0x114337808d09d5 0x3ea046c7f900c2)) (q (w 0xcfc37286fb11d6 0x1664275867b1136 0x134096855b0ee2 0x4441e3847d011a) (w 0x14343c684ed05ce 0xbcc28487f90fba 0x6fc14682f50eae 0x3ec4e287f081f7)))) (q (q (q (w 0x9ac2c7825f0ffa 0x3fc39c8585094e 0x8bc2ef86de81f7 0x3ec2cd877709ce) (w 0x6fc14684a70b1e 0x3ee07f87390b0a 0xec411785df0839 0x272c55587770862)) (q (w 0x3ec3f985051566 0x1ce42c281bf051a 0x3ee253858f01fe 0x5dc09280670df5) (w 0x4d417585f481ff 0x212c42c83c30f5e 0x129434586891086 0x11d43fa87bb01fe))) (w 0xc2a07fc017078e 0x3fc3ab8a7f0406 0x7dc14681bf0d0e 0x25f8a3e)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,15089819494550180372486),(3,66527433515093),(6,119860593524869),(8,119860593524871),(9,119860593524883),(10,702641815212294172),(14,16979255381),(15,139102516093015),(20,61661895237859433451061276),(26,1153060609002299549),(28,86441664369572614550798343),(29,139100301754455),(31,13577884560991651110985),(35,876630),(37,9150346227178059522133),(38,1017927326380392583),(40,1376296),(43,812122821762991257833175326725),(44,83572547723273),(58,104466222629009),(67,1008892086827352149),(69,14610172612438741082118),(70,21925044832758009466886525782767002863197294673961),(73,139098422173749),(74,846776247694762153),(76,122060220833945),(80,12752167081),(81,1843241),(82,815246651585437844),(88,16175079638),(90,136902553690209),(91,17181253789),(93,118207835963539),(95,12101951383607364100113),(97,484618917284410936155224662267531169546244),(99,9187496479882229366918),(103,1044961022799651021),(104,140754468872366),(105,9335183037310225391812),(107,136350717378613),(122,1139536064345866327),(123,4787215711311954991283090314657960),(125,1121512865716674644),(127,158651210982288696800579202108698816383688310922706975),(129,936850986806395020),(132,9445872508951535780017),(135,99135754523020228232028167),(137,77380587593330982787858601),(138,136350113398837),(140,14094433994523582144606),(141,16712081577),(142,548888),(143,140748159950993),(147,1080991469085769894),(151,1085491217402503325),(153,2150128559605231334346751075393563),(154,520010609593181160865145853752143201468447),(159,986386185466314899),(160,1008923426667438233),(161,7708197100478707265419444872511524),(162,1139548704904274066),(165,9335174022962869502039),(173,1532070),(184,1360031),(192,27112800355),(193,959370085260206213),(194,1409183),(195,972870438513442949),(198,41376521479828145555583064327898521629),(199,127554691580040),(200,14646949005897947717636),(207,2097327),(212,104466222489745),(214,111225344864155832655675433),(216,17181909161),(218,1044931332160127121),(227,9298239956233342033961),(229,1843368),(230,118761551241363),(232,1153060608197116061),(233,131947905556497),(240,14161526950),(241,1556649),(242,72544109484064076335489191),(243,131949516365865),(246,118761551274137),(247,72846340884915190708404393),(248,1384607),(249,8412530535465772695652),(250,12483674284),(252,7221379687042121761858491324465172),(253,99136086640974748669124625),(254,500916249433740747871160036878566971506754),(267,115465993126336620609208367),(268,2271892347914856037619194541916176),(269,626465972267857444561692623000),(271,9445872460014408704024),(272,16711950505),(273,105015844151468),(274,127558718202031),(275,815235655193903188),(276,8892375604550803300525),(278,139101040255119),(286,1121518367435898977),(288,8560320698774942154901),(289,16174989481),(292,8892267488467496321160),(295,16711860393),(303,191581309623709813021103823632316428951144703789178916),(307,125906632220841),(312,210017861746739),(314,1116971880478351369),(317,140754468872365),(320,13134550210374361849933),(323,1139528367697461300),(332,8120721461),(334,210013029638203),(335,64381941429492603098791988),(337,1026924081684324520),(338,65894021045722573658275973),(339,1130528863346401448),(340,1153024870847832212),(342,124258908332187),(343,83571004473397),(344,122060287959230),(346,14905446626656480772125),(349,1657456611449176161),(353,131956764827817),(354,999886538988011668),(356,122060220710995),(357,9445818463005818880167),(358,1139536062601142440),(359,139100905914525),(366,8264848494286016135264),(368,139104932864213),(369,1842008532686258180),(370,981897982156111924),(372,99135754586077220420763656),(376,12819202207),(380,8781442908838572581009),(381,972894627433619589),(391,80273342496835),(392,1482900),(393,188022797295683),(394,139100904914972),(396,108311694327940),(397,109411205955716),(398,116008275722372),(399,124804368744580),(406,1720443783441145927),(407,3557105689),(408,1468220762757849094),(412,116561924366468),(413,125358017388676),(414,139104932782233),(417,139104395698353),(418,16174858409),(419,115465919339359775075450943),(422,1117010365533306933),(424,117661570228358),(425,1044961021926908037),(427,1139547611096064025),(429,36876406948852788856479785),(430,16175079605),(434,9335174020763913715864),(435,16980582569),(436,15053020595190753755202),(438,112709740839044),(440,86321931550853),(441,113809252466820),(443,12685058217),(444,120406322233476),(445,188022595969046),(446,1860048774350102601),(448,539068415982747392192498287055545553076265),(449,761165517469425716),(450,9445872508951737442472),(454,72543814246061062355009672),(457,131957302001805),(458,113260906021007),(459,16711491671),(460,13909394532861196697679),(461,14094897806459651350560),(465,1044959372726575238),(466,118761551454356),(467,140750106345617),(468,139100905971886),(471,118761685926095),(480,9334710100518767632471),(482,123314603042287727034376258),(485,9335034403677772824780),(487,99135754491495030840434713),(494,131957436039359),(497,32039670540121858879045636),(498,99136086640987943144554504),(499,2072801),(500,983027757818548728225922727940),(502,1860114200593702999),(506,972895730300952708),(507,981902380739747986),(512,12544240880419607224340),(519,1720437186572705854),(521,11879653542),(523,12685058222),(525,8855121781692070961176),(529,8449590689239293116622),(537,532373460936253588940776251489),(543,16175079581),(547,1458345),(548,1004404982089474194),(550,1139531116677685405),(565,8892375604550803234985),(566,307041169597786374370585231388),(573,12986944721041146249247),(575,12147957844),(576,1044928032081494148),(578,9335097462319832473769),(579,1085493419445690537),(585,1116978477548707925),(588,124808865546388),(597,127558516547719),(599,9445818456959042117839),(600,11946786951),(608,1121522216464842916),(613,25637642334),(614,999886538988003475),(618,70126036402815298098528391),(619,1085493417432424617),(620,130857454837935),(621,3547423),(623,17181909233),(628,12617769105),(649,16108003497),(655,172),(657,574468258824014910867908100249),(658,77380144857966263972266129),(659,104466222629033),(660,127558517047431),(663,1860077911878066198),(665,136904298971352),(667,84122572824711),(668,1720442135448633391),(669,85768417222728),(673,9335097462319832735908),(675,1135039063399366860),(676,76473782543651417588211860),(677,1135039063399170220),(682,1080962874736451636),(685,131957436039342),(689,815244451958202516),(690,4612235516961863745596),(691,4169432582853663203336),(694,122060287959172),(698,4169432582853663203376),(703,2072765),(706,707149264137011284),(720,77380587588826831726551061),(723,279807698323500492044639010848),(728,138555311210682),(731,11946786982),(739,124836496344376560201646130),(745,5050887002003250403506372651499568),(750,115465034364048285077528638),(755,9297920205609078169724),(756,2040049),(757,1787965337157812228),(758,136904768757913),(759,959370085394522259),(760,14352044320389790793794),(761,1819512527466643500),(763,13134568226422340083780),(764,14499618272979467206722),(765,279807698323500486546141339721),(766,3547445),(767,1482921),(768,118761551708293),(771,968391028141875336),(772,3547409),(774,70126147164364328347664516),(775,68917036616036402283642904),(777,3547417),(778,3350811),(779,136349642825769),(780,3350817),(781,130307430326404),(783,1482927),(784,140754468380820),(785,116561924366485),(786,3547433),(787,262470492037476332793191841836),(788,954862085438447668),(790,887312492832915590),(791,1139547607002906676),(792,17181941948),(796,118760477499525),(797,936841640957542536),(798,465523892125557326400555437718122614956036),(801,1026940575633997924),(804,3252551),(805,1135032458745126981),(806,1564844),(807,8560320698774942154884),(808,9150593950999040942165),(811,4169450589554852831249),(812,5608467797629438206005),(813,9445872513896586551469),(814,14942340130748496445506),(815,1044928033289609351),(816,972895731307806868),(817,80273342496875),(818,756685010740740136),(819,1026900988382969956),(820,80273342496840),(821,1603340298196131876),(822,103064911087296949554421801),(824,98962489376809),(825,16980091054),(827,1585329197751197713),(828,11274723353),(829,1720443782971244575),(831,3514711),(832,119860593524808),(834,32039854985043498058178566),(835,954843394345042004),(840,1026920232118362265),(841,108313439240333),(843,1134987379439861884),(845,792725353370058887),(846,3449189),(847,103366240837765),(850,1458335),(852,1080944183911415920),(856,131956765016233),(858,17181843644),(860,1860053722890649650),(861,963850593599782998),(862,684627416702812184),(865,1135011022027219100),(866,113260906135695),(870,1008886589873487968),(871,810728206269186100),(873,131957436039345),(874,657604719426961424),(877,139102516584601),(879,131957435981998),(880,136350717116512),(889,999919526551478429),(891,125352446599209),(896,1458348),(902,1013427024415490181),(905,977398225181523992),(906,8412674679794597789828),(913,131956764688553),(918,131956697145449),(919,12483698857),(921,136903493230745),(922,1117012568181407864),(929,125355600846953),(933,9150666049822886010953),(936,118761685459079),(937,711649014467035166),(948,1157552658925691015),(949,1859774),(950,1368104),(951,29961965646353279914391515904291907012083186728964),(952,1121515609998917656),(953,13577312604388730724423),(954,9150292209824074612856),(955,15973810342),(957,262463237744553761983627837444),(958,16711876777),(960,99517480599700),(961,139104932864215),(963,131956697014313),(967,8560320691076750287017),(969,1026904286045216792),(976,1031423831812767891),(983,210013029621791),(987,8412526037910505988148),(988,15369552041),(990,623994323909329235074583462020),(996,1026937271394050132),(999,1026919679208005684),(1000,139104396083357),(1004,11275280437),(1005,17181409425),(1019,14610384314611207356482),(1026,623994323909329235074650570885),(1032,1556652),(1037,140749300818077),(1044,76171182117838041390874820),(1046,12685000861),(1050,76171182140357687318487176),(1051,99517413433477),(1052,1556661),(1054,210015110283326),(1055,1540282755446382614),(1056,210013029818430),(1057,3416421),(1058,125907236200617),(1059,12618009843414641926169),(1060,1008926177124515936),(1061,3383639),(1062,981897982155882520),(1063,3416445),(1067,1116978477884440661),(1068,3383679),(1069,140754200223957),(1070,3121521),(1072,141303955292256),(1073,1121515614495211592),(1074,977347095474798616),(1075,977365239832772680),(1076,563016480854884414),(1077,3137913),(1078,277332120402534598015944507438),(1079,559608745709818741716393902112),(1080,29319919505397767626555414),(1081,3137889),(1082,4058720597062372016160),(1083,977365238222078024),(1084,17181311133),(1085,881516070503235676836121051156),(1086,3416405),(1087,3514721),(1088,210015110414430),(1089,14094852763866106617878),(1091,689132662241525788),(1092,99135754523024077261185092),(1094,37783101322570959992520752),(1095,9150274193224595308596),(1096,1153060609002873020),(1097,1080989266169765993),(1098,11946762375),(1099,103366241001619),(1100,117110606307475),(1101,1153023770866458769),(1102,1121520566391873670),(1103,1458239),(1104,118761685950612),(1105,12752068743),(1106,11342700679),(1107,105015844151461),(1108,12617949332),(1110,1116972980930379896),(1111,977365239832690760),(1114,8855464059666629992472),(1116,12752117929),(1117,12483698833),(1119,1134990675491332120),(1120,3449209),(1121,11342700701),(1123,1728678),(1124,16174760113),(1125,1044931881915711623),(1126,1044934630963486856),(1127,14094852755069543628822),(1128,140754468339869),(1129,2072817),(1131,208915598770236),(1132,12617900199),(1133,210013231210558),(1134,140754468831389),(1136,64079746868077093224218708),(1138,968373436022988947),(1139,3449175),(1140,3137879),(1141,3449161),(1142,257520848090832965900827885576),(1143,257520848090832965900962103304),(1144,14020088513050473570349),(1145,1044931881915957381),(1146,1556615),(1147,1116994974048518160),(1148,846779544954445972),(1149,17181843613),(1150,140754468946077),(1151,136351522816152),(1152,792726454290980997),(1153,139104932765849),(1154,16712081624),(1155,1135043453593067605),(1156,130303739011220),(1157,139100368904339),(1158,107599010140684363212816420),(1159,141299123822758),(1160,139100368904325),(1161,137454121795765),(1164,1008928925903593630),(1166,3514697),(1167,6862968002277859770501),(1168,12987016787982039588881),(1170,140750106255527),(1171,117658348167263),(1172,1026919676791791668),(1173,102266125492391),(1174,1859750),(1175,12617949348),(1176,125906699329705),(1177,131406002446473),(1178,17614319690372888063741565640496234533),(1179,77682671415708311308050484),(1181,99136086609449551411879944),(1182,1711436585125765173),(1183,125350030385157),(1184,125906699329709),(1186,99136086640987943144570948),(1187,11207770152),(1188,940942028867007175288410374204),(1190,1482911),(1191,14610298737421724516418),(1192,98967186997278),(1193,99509896257557),(1194,3481969),(1196,99136086627470547662479430),(1197,9445872513899271069828),(1198,103366241173637),(1199,99517749108884),(1200,1153054010859258061),(1201,16980582632),(1202,3481929),(1204,79172421296209),(1208,136904768676053),(1209,7674638263315883761806),(1210,954848891298914388),(1212,136904768659609),(1213,792726454291046533),(1214,137454121820307),(1215,117108659953811),(1216,981897982155915292),(1218,9187523500379407564884),(1219,8412526037911579992116),(1220,6678405983748827086872),(1221,99136086640974748803276808),(1222,1482918),(1223,1044959372793684103),(1225,16980582616),(1226,1458351),(1227,127558718374054),(1228,136904567210150),(1229,846771848238760081),(1230,16711950551),(1231,13135149190774271000644),(1233,12617949317),(1234,4464621025928227135520),(1235,118761685827731),(1236,8855193843688987762712),(1237,28723585128),(1238,115758115495227372037423126),(1239,1080949679992873045),(1241,1121527164670066785),(1242,12986944728737324982289),(1245,14020088513050473963580),(1247,1049457474863251634),(1248,210013365452862),(1250,16711950489),(1251,3481957),(1252,14496768133),(1253,16711983320),(1257,7933045803284031463558),(1260,12752224305),(1261,9445872513900143747260),(1262,12752167078),(1263,15570878633),(1264,702645113142812696),(1266,123709958054101),(1267,1711436585461653564),(1271,8560320698771720708229),(1272,9298276037813631156400),(1273,130857051930793),(1276,132506520699046),(1277,8449626707038779580580),(1280,1728702),(1281,1458311),(1284,1031423832416747653),(1285,16040476847),(1286,1482924),(1288,14899601567),(1289,16980025492),(1290,16980025508),(1291,1603338648727167012),(1292,25636462686),(1294,118211795779732),(1295,99135754568059523376398344),(1296,108312969494662),(1298,4612231011163414446111),(1303,12752142505),(1304,132506722255023),(1305,981902380337037398),(1306,140750106263727),(1307,14295670941),(1311,1134993975838253151),(1312,1026924081281597608),(1313,14942340134597927993410),(1314,14610298741271156064322),(1315,136903627808916),(1317,117110136406149),(1318,2109620691987628867296612329979912),(1320,1044957173770666150),(1321,118761685926023),(1322,959366236432547868),(1323,1139548157296091301),(1325,923341288241266833),(1326,11946811561),(1327,23690420328),(1328,140754200223897),(1330,959370086871089305),(1331,139100368904345),(1332,12986944728737324933137),(1333,8191282197671789592710),(1334,122060220809351),(1337,1153060609606951141),(1338,136905171443809),(1340,206716307120201),(1345,118761685827750),(1346,111225344855152483302244369),(1349,118759403757715),(1351,4464621025926817505309),(1353,8412530547011919970436),(1355,1139548160047677613),(1356,140754200436965),(1357,86321931624581),(1358,1139548157296124077),(1359,136905037226180),(1362,118761685950662),(1365,136904567210119),(1369,17181909221),(1371,118761551200403),(1372,139104932782293),(1378,1139547607540277413),(1380,118211795427476),(1381,206716307021897),(1382,122060489294039),(1383,107598235323386772274618404),(1385,71335183677961894102401192),(1386,8560104498502420471974),(1388,1360019),(1390,140754200207513),(1391,1384595),(1392,12986944724889503997969),(1393,1433769),(1395,9187451444438462947425),(1396,1720443784515035223),(1403,92919001415815),(1406,132502493905032),(1409,136903493099668)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2668260 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3fc343808d0249 0xb9c14282f50eae 0x3ec2c7826d04be 0x14143f9818b09da) (w 0x14343c6847f0f4a 0xf1c088877108ea 0x14243fc84390fe2 0x23628f81f70fba)) (q (w 0x226c12fc0710249 0x1d5c07f818d0e72 0xa2c35282e7037e 0x7ac0fb808d0512) (w 0x13b407d851f03d2 0x62c3ee85090ff2 0x11fc3d285050fe6 0x4443b8850d0f1a))) (q (q (w 0x55a046c4390fe2 0x2342ce40ff905a 0x2342cc8128811b 0x24b4255408d81f6) (w 0x1ec03881bf031b 0x20b409281570102 0x93c04680fb0a3e 0x8bc3bb40fb881a)) (q (w 0xa160f481bd1022 0x3ee4ba808d01f6 0x23407d89630ff9 0x1fc207dc08d130a) (w 0x23604680fb0bda 0xc1a07dc3c911dd 0x280c3434317905a 0x994169889712ba)))) (q (q (q (w 0xec433c87a48763 0x1df41b287fd12ea 0x1c64206849f087a 0x28c3f84365811a) (w 0x8843f843b186ca 0xd961d8878d06ca 0x12021d8c0271069 0x6e40ed865f00d6)) (q (w 0x25432643c395be 0xf3a20ec26506ee 0x24a43d187850f6e 0x7c14343cf8f4a) (w 0xa5c332447f8f4e 0x12b624684ac894f 0x27ca240c50d0901 0xc6c18f85cf0a9a))) (q (q (w 0xc7418d8420896b 0xc7418d84248977 0xa414986ce898f 0xdb44c088ad0cca) (w 0x4ec293837306f2 0x5fc04e839502ce 0x153c27583690c32 0xb6c4ec85690a9a)) (q (w 0x113c22e86971302 0x1b1c4aa845b08b2 0x13ec1e38597134a 0x22b4343866902b2) (w 0x10c421588490936 0xc3c331831f085e 0xdb41bc83730636 0x12ec237811105ce))))) (q (q (q (q (w 0xa618e831b084a 0x141428384a71159 0x156a04ec0290d7a 0x5fe27384e30456) (w 0xa435e82971159 0x101a115c1b90cca 0x105c13f44a78852 0x175418244cf84ca)) (q (w 0xa8c13e82010b62 0x99420b8a410b26 0x140c33c86ce8a07 0xc740de81b90456) (w 0xa435e82e706f2 0xc6c1b9817f013a 0x1af204ec55d063e 0x22b2115c0290cf2))) (q (q (w 0x8ac2408503852a 0x1b3a014c0290d7a 0xb9c04e802913ba 0x27614886bc8053) (w 0x11744c088c30cf1 0x1af4343894d0d9e 0x109421884290936 0xc7418d849f0842)) (q (w 0x8ae1b6837906e6 0xdcc115899d1091 0x100a115c36d06f2 0x20a4321449b884e) (w 0x14262ae84ed09de 0x21a4263c46f098d 0xc641b9836d0a12 0x8ac456831f06f2)))) (q (q (q (w 0x14261f380290d2e 0xc7c2e685a31225 0x1d4a28ac029063a 0x212428a847d129a) (w 0xde41b683730a12 0x1574276817e8a13 0x14561b9831b063e 0x230411588ad0b2e)) (q (w 0x2692284c5090dca 0x12d228cc47d02ea 0x1094237859710d6 0x145428486cf0fb2) (w 0xc6c014822b115a 0x29542044029863a 0x14340bf44b588c6 0x120405186648a13))) (q (q (w 0x3d4282817e8a2b 0x146c25a86968a37 0x120418d831f0aba 0xa45198319063a) (w 0xdb41b985151092 0x141415344b586f2 0x9942c9817f0b62 0xc7418d831f0aba)) (q (w 0xa425a83cb0902 0xa9e1b9836d06f2 0x100426182771291 0xc9c43e8843109e) (w 0x12d6284866484ef 0x27ea261c5051051 0x157426142018402 0x28cc00e8319063e)))))) (q (q (q (q (q (w 0xde41b683730052 0x14cc08f849c8987 0x1b5442685e10872 0x195c14888491302) (w 0x14b4193845b08ce 0x7434b84c30cce 0xdb41b980291466 0x19a415386cf06f2)) (q (w 0xc6c18f855d096a 0x1ccc01d443986e6 0x100c21b809c893b 0xa9c367831d0632) (w 0x120433284390d0e 0xa9e35e8503013b 0xae416082170c4d 0x295415cc46908ae))) (q (q (w 0x199c29689bb0812 0x198c2d2837d108a 0x1a1c18e8319061e 0x1b0442784fb000e) (w 0x1b1c4aa86bf10b2 0x28cc1e0869714f2 0xde41b683730052 0x1b3c334809d115a)) (q (w 0x22b414b8665054e 0x145a153c6bd013a 0xb0627584e30372 0x118c4c085850811) (w 0x1c343831d0632 0x28cc1e0869709f6 0xde41b683730052 0xa9c334809d115a)))) (q (q (q (w 0x212421a8402861f 0x1a1c153831d061e 0x22b433484fb000e 0xdcc0148a33013a) (w 0xa618c837906da 0x16941cc82b91375 0x2164360884f0a5a 0xa9e36389550d7e)) (q (w 0xae6032806b0d75 0x232a187c4f70b2d 0xeb4053431d80c6 0x177c54c43c1815a) (w 0x916122882c8873 0x115e23983bd10e1 0x129a234c3eb094d 0xc61f58031005a))) (q (q (w 0x11ce380826b03e9 0x6e40fa82ab051d 0xa3e518826d12fa 0x1302240c48d1599) (w 0x95c0eb44a7896e 0x2460488248896b 0x26a124c36f0549 0x9b44df42318462)) (q (w 0x57e099815e854b 0x25e21b7c22f03e9 0x1034143803b0a0a 0x12740a544c18f6a) (w 0x1ed420682870982 0xa1436f87768297 0x13062c78446893b 0x14340dc849d13bd))))) (q (q (q (q (w 0xd9e1b387b48987 0x138e2ae862f0f69 0x1e92281c45d0e61 0x1e9c3da85031572) (w 0x16840fc45038296 0x210c43e87b109fe 0x180430d88dc8a13 0x175421483eb0806)) (q (w 0x142429585c48a2b 0x52418a83e50caa 0x1754530871100be 0x1e1427187b109fe) (w 0x140c28a87a506ce 0x1ed43d1814b0f4e 0x14543d2892914ea 0x52c3d387b514ea))) (q (q (w 0xe9c37a45178a06 0x6b42df823b0b5e 0x247428486b70a56 0x14543d283cf0caa) (w 0x1c442818149062a 0x1e9c3da85d514c2 0xf1c1b387850296 0x15343d184e30f62)) (q (w 0x1ed42ea8ab30a2e 0xd9e23e874e8297 0x52c3d487830f69 0xe9c1708286874f) (w 0x52e0a587a90f6a 0x15e42bb821106dd 0x8840e542878542 0xb2619f82c88443)))) (q (q (q (w 0x1344269838f0761 0x18a43d442e1833a 0xdbe3d9814b0442 0x1e9c1b784290ef9) (w 0x1ecc11087a908ea 0x55c18081de86df 0x2c01580271442 0x126444e43018012)) (q (w 0x3cc180877d0852 0x118c39881b10a1a 0x1ea40a5845b0f4a 0x52a0d8c0090442) (w 0x13c41b1430188b6 0x18f43d5832b00aa 0x21641be88eb0232 0x1e7c344868d1096))) (q (q (w 0x117c1e385a50f5a 0x31a02ac14b08a2 0x24ac0da833b0992 0xb5c163882d00fa) (w 0x4e42f7840902a2 0xc7404e83ef01c2 0x5d437a874f04aa 0x1cc402a84a514d2)) (q (w 0x25e43d3871108c6 0x52c18087a512e2 0xdbc0d8850d078e 0x8843d4811b0f62) (w 0x216c314409d8f66 0x31e11087a90296 0x1bd40ba811f0e9d 0x1c4402a8a69094a))))))) (q (q (q (q (q (q (w 0x118c3d2873115ba 0x137c3d883c708b6 0x1ea406387a708ea 0xbe2063c14b0442) (w 0x1d40d8c82d037a 0x1534176829b1176 0xbd42d28ae90b9a 0x23ac02b80c280eb)) (q (w 0x1b8c372884311ce 0x1eac49b835b00ea 0x13fc2d287ad0f3e 0x177c3d884630e62) (w 0x3da03ac74f0296 0xc0c1ef83210a56 0x8d420883e50ac2 0x223447388eb12aa))) (q (q (w 0x12dc2a686e50dce 0xbd403a8a750232 0x5d408b86410e9e 0x29a425285f90dea) (w 0x1c4402f80550ace 0x13fc2d287ad0f3e 0x114422f83c70f0a 0x177c3d8845b0f4a)) (q (w 0x52c11087a9018e 0x1544438b0280ab 0x52c22d84630f4a 0x2a9202ac2210f52) (w 0x3841158075869e 0x118c52386010e62 0xc043d2842907d6 0x1ea40a580550f4e)))) (q (q (q (w 0xbd411e40558442 0x1e9c23e874f08de 0x8843d4805508ea 0x1563d187b3013a) (w 0x11f43a782f50561 0x8e42b5409d88de 0x9143ed40c789fe 0x112c2d840f790f2)) (q (w 0x42208cc2ad0b26 0xa3a084c2470ce6 0x263c1a986cf08d6 0x1ec4280878509da) (w 0x1f3c25b87a309f6 0x88652986ce836b 0x12dc20c81e509cd 0xee411841e58a0e))) (q (q (w 0x1e9c00387a48457 0x1cc2118c42f086a 0x125c1724239827a 0x1764084423d892a) (w 0x11f40ba84a48213 0xa3e2c88424848b 0xc2214dc36b1231 0x1f4439842ad84b6)) (q (w 0x1092158c52b08ba 0xac425e42c7867e 0x13d42cb86c11086 0x16cc0a587b30f46) (w 0xbe61a385cc8563 0x1419883590942 0x182c32486a701aa 0x162f8894f0bf2))))) (q (q (q (q (w 0xef42e483a106b1 0xcc41af40d588f2 0x1432480010032 0x100422e80d5129e) (w 0xac42bd858108b2 0x1eb43cf8929089e 0x21f42ae847f081a 0x247435f88590d82)) (q (w 0x1eac27a85970d92 0x16cc0a587b30f46 0xd8c01b83308003 0x141c4c7400586b2) (w 0x3541f142b1896e 0x15f42c08acf0036 0x7e420083e5070e 0x21f44218859123a))) (q (q (w 0x165c36086bf0d92 0x1543d184fb0f5a 0x2f415889290f56 0x13ec1c187a7024a) (w 0x1e8c032803300aa 0x6dc57e87b10037 0x221c57b41f980ca 0x8c409641f983f2)) (q (w 0xc7657e85548603 0x7e43d48301036e 0x1520fcc05500ca 0x6dc032831d863a) (w 0x11fc23187b48663 0x10ac1f58220868f 0x1e941a38009001e 0x15457e87b10036)))) (q (q (q (w 0x6e0fc81b700ca 0xcc400d83010f51 0x294200dc06500aa 0x1f3c22089f903ca) (w 0x13b424f8595008a 0x79600d8055063a 0x6c02a85950881 0x24406841f9893e)) (q (w 0x2462ec84a50776 0x29c178820b03a9 0x18c237808f02da 0x21a2047c36704ae) (w 0x154146822185ce 0xc760f2808f0603 0xd82198ca690f45 0xf2402d891d058e))) (q (q (w 0x165c36483eb0f46 0x21fc198844308de 0xc7437a85970d92 0x6c38880550b2a) (w 0xc760fc81e5093e 0x155c0a2811312b5 0x3e4119816f143a 0x1d3c01a809705ee)) (q (w 0x29a423780d108fa 0x6c3888009001e 0xd63d185d904ae 0x1bd4031808f0121) (w 0x1ed422181f9006a 0x165424f801b063a 0x1540f28a5f00aa 0xd6452874e8037)))))) (q (q (q (q (q (w 0x1ec44d2806388fa 0x5a2047c0550f46 0xb9411e81790472 0x2ac1dd83d7094a) (w 0x2aa048ca690dea 0x1d3c0ba84a50776 0x18c53480910dea 0x114024834b04ae)) (q (w 0xf1c122803480c7 0x44447f80630f62 0x6dc00d40358b2a 0x2401a88ff07ea) (w 0x1ec40ba85950222 0x2b200dc245078e 0x2b6436780691202 0x18e2ec80d0806b))) (q (q (w 0x1ed2048c4630f6a 0x20b446983030442 0xd40d980910e62 0x96c2ca811111fe) (w 0x12dc255818e806b 0x96c2f185248123 0x34607682fa812f 0x23ba089c0451549)) (q (w 0x108420f833f08de 0x1b3c0228420828b 0xfac06888a101ba 0x96c05640d18856) (w 0x10ac068812c82d3 0x5be2ca805481a3 0xbb20f2c0f3053d 0x1734440821d053a)))) (q (q (q (w 0x7e632e86450b4a 0x269a110c0350f61 0x8ce48e835f067e 0x1e1402d863b0de9) (w 0x3e4119804f00be 0xc8401783890722 0x34420187110292 0x22840b787b3036a)) (q (w 0x6d43d189ab07d6 0x792119c16f0f66 0xfac119873114a6 0x130410d42339142) (w 0x118c3da83af05ca 0x23fc11983eb0292 0x23a10dc0d102de 0x1d3c3da88d302ea))) (q (q (w 0x7940db88a50602 0x23fc04e821b0e62 0x34438888a1036a 0xb92047c16f0f66) (w 0x1ea44f2848d091e 0xd2047c233011e 0xf1c3d880ab008a 0x91201ac2550776)) (q (w 0x6d43d1803514be 0x23fc21387a908fa 0x1c4404784290f66 0x6d452f403581a2) (w 0x27604784290f66 0x9141dd83c70441 0x2b8c04d41b788fa 0x109401a80490766))))) (q (q (q (q (w 0x23c21488ff07d6 0x23ba01ac74f01a2 0x1bd402d83c9058e 0x1d3c23e8175006a) (w 0x1ea40da87a307d6 0x23c21487b3084e 0x23fc0f880d10e22 0xd6047842901a2)) (q (w 0x22e40f2c82d0605 0x118c434873105ce 0x19cc0d441f184aa 0x6c0db41a99172) (w 0x1ed40d482f50e9e 0x29a437a88ff03e2 0x11bc04e87b30e22 0x1e8c3d481b5006a))) (q (q (w 0x23c21484270f66 0xcdc50e401b81a2 0x23e1de847a806b 0x252204ec7130809) (w 0xce20d4c843109e 0x10020dac02b0722 0x21f4193852d0bee 0x80c11141b79086)) (q (w 0x4142f541f18542 0x84413e41018202 0x193a082c1a109a2 0x22a2101c4b70342) (w 0x2e605c88390542 0x2e42c982ab1071 0x7d205cc265096e 0x99425b81bd020a)))) (q (q (q (w 0x282205cc98d0172 0x1a5a082c1a50482 0x41405c82030962 0x1aa205cc4b704ca) (w 0xd3c29441058052 0x86e1da83dc8407 0x8862d883750ab5 0x187c32684171281)) (q (w 0x412119c8390447 0x1eca11cc0df01e2 0x1c3d342318462 0x202211ec7a50f66) (w 0x1cc2120c7fb003a 0xa763da87a508ce 0x1ed214fc26b114d 0x87444042ab87ce))) (q (q (w 0x7ac48f421d907a 0x2561688094858f 0xba2118c9c50461 0x13bc2cb42e589ea) (w 0x926005824885d3 0xe120f8c1f1050d 0x13e402b42878bb2 0xbb61a0845680af)) (q (w 0x7ba17dc31307d1 0x13bc15341ef83d2 0x30e18980c2854f 0x7e2180c4ff0701) (w 0x19ac09a41f99432 0x19343978ad4826b 0xc4e0dc80a105de 0x1c0e5831d89da)))))))) (q (q (q (q (q (q (q (w 0xa544f087288663 0xfe405b829d0673 0xa760e58331003a 0x72c14e85e30a25) (w 0xce421f88b4853b 0x7414e87cf052a 0xf0a14ec331000e 0xf440f781f50412)) (q (w 0xc2c18681f10542 0x13b439685e304ae 0x148c26b41ef8396 0x7c41e9864d032e) (w 0x178c12b830b061a 0x6e404883a283e3 0x7bc0e584ed096e 0x246003840d053a))) (q (q (w 0x12d20f7c54f1101 0x8a40cd82671256 0x9b409f4229896e 0x208427b879c827f) (w 0x1d5427d8762853b 0xcc600681048543 0x12dc422819b0c19 0xd1e11987a28673)) (q (w 0xd1c28082330f09 0xd4e03d81548697 0xbde17b82f1105a 0xcb21afc0e1156d) (w 0x121c0fa432d873e 0x170a1b3c58f04d6 0x1a943b342cf859e 0xe061f0840086df)))) (q (q (q (w 0x1df2127c24f0f39 0x28c3ce824f085a 0x21f4421887a849f 0xe161a8817e8707) (w 0x75a1c8c10706dd 0x66e0cd82670e5e 0xe7e12780911065 0xa54028831d0f69)) (q (w 0xc764198007052e 0x2dc1d0c45d0e91 0x2e43ec87b4874f 0xfe41d3829d0173) (w 0x205c419800709da 0xfe405c43a7873e 0x20cc003829d09da 0xa761d088168173))) (q (q (w 0x194439443b1873e 0x1a5a1d9c39f063a 0x39406c85e71196 0x20cc00384ed0766) (w 0xe9c05c85e504ae 0xec418e8729073e 0x3ac06d86968173 0xe9e3618924863b)) (q (w 0x13e441884391041 0x1e7405c87ed09fe 0x12941e387ec8763 0x20fc42586891062) (w 0xdba1d9c39f102e 0x9941c883b302ea 0x205c23a80b90296 0x52e3ce8291073e))))) (q (q (q (q (w 0x6fc026855b1365 0x1840968599050a 0x1d2407b8a9b0d2e 0x2e42c7826d08ba) (w 0x55a026c39f102e 0xb5c34d869701b2 0x11743a48a9b00f6 0x134380828b04a2)) (q (w 0x97a026c39f102e 0x55a12fc00b01b2 0x8428f829185ae 0x1a5a1b7c0e5024a) (w 0x5dc476425f84be 0xbd42e987670c96 0x1740df828d05ce 0x2e41d8879d0fda))) (q (q (w 0xe7c40b83cd08ea 0xe841b7825e8723 0x13438381c70722 0xe7c40b88310f3a) (w 0x2e42f4814b0e52 0x1341cb80b8809b 0x19c0308696809b 0x2e6077831080c3)) (q (w 0x4b4073842f0539 0x1ff4026880b024a 0x10c4c640b98172 0xc7418840b98172) (w 0xe1c1f140b98172 0x119410c414b8802 0x72c21e41c788aa 0x8660e083f90222)))) (q (q (q (w 0x86414b89931011 0x116c3ff42199016 0x86610c81c10396 0x4d20c7c1b9031d) (w 0x1a2c344884310b2 0xc3c3c2425f8cee 0xc4623a821c853b 0x1e9c37a83cd15c1)) (q (w 0xc7412a88fe863b 0x154364887f0b2a 0xcfc16040558e22 0x71425f83610966) (w 0x15842b5854d0386 0x1b1c421891d12aa 0xf1c14e86c10d92 0x13cc2ae84b90f46))) (q (q (w 0x1ecc0e081cb0f52 0x52a0e1c52d02de 0x15ac0d680bd0a9e 0x13c02981c5024a) (w 0x21f44aa805707ca 0x165c36086c712ca 0x1e8c3d283c7064e 0x70c3da847f0036)) (q (w 0x1ea40b787b311fe 0x13cc0e087ad0396 0x52e1a08a1e80a7 0x1ec20e1c3350815) (w 0xb84367429d80a6 0xbe42af88d685c3 0x11d42d28ae903f2 0xe8a18ec45f08a2)))))) (q (q (q (q (q (w 0x13b451788a30b1e 0x1ecc206859711fe 0x1b5c18e433582de 0x12941cd865d0d56) (w 0x1b24460885910fe 0x1e7c3d683350d7e 0x117c22884750b4a 0x23fa18ec03b0f6a)) (q (w 0x4440b782e703c6 0xf41aa868483c7 0x41c0b18847073a 0x1d3c17a831c807b) (w 0x239c43f84a5007a 0x1bac37286e909b6 0x117c0f185cd10d2 0x1ed423a85a508a2))) (q (q (w 0x5bc3d981110076 0xbd419a403d8f5a 0x17940d8830883c7 0x10340b7855d00aa) (w 0x2ba42a682f5093e 0xec3da86bf10b2 0xcb408b841480ab 0x114422f805510da)) (q (w 0x212c42c8ae90622 0x1cc43a781e30d7e 0x5f40bc81750dea 0x1e7c3d68475007a) (w 0xf6088803b0f6a 0x1ea43d8840d0161 0xbd433d874e80ab 0x2dc487830305ce)))) (q (q (q (w 0x26ec15382b30e62 0x1e7c3d686b10f56 0x5bc3d985a5081a 0x2164360884f0aba) (w 0x29e408bc1b90d7e 0x154088803b0f6a 0x72c0b787b3007a 0xee3d1803d0f52)) (q (w 0xe643fb81ff0321 0x14b44dd890d0196 0x1e7c3d685a5036e 0x165c360884f1086) (w 0xaac193816f0f66 0x5bc3d985190f52 0xf9c56c82e0807b 0x1eac25b85070562))) (q (q (w 0x70428c87a9007a 0x15543d187b10372 0xec3d3801b0f4a 0x6e44a8816f0f66) (w 0x1b3c1a783448037 0x6e412b8ad911e6 0xec3d3801b0a16 0x6e0b7811111fe)) (q (w 0xee3d580010539 0x1e9401d845b0f69 0x2a5a01dc01b0ce2 0x116c22e87b5062a) (w 0x844268403d8996 0x131c26e84e90346 0x9b421281bf13a6 0x1a94500828d02da))))) (q (q (q (q (w 0x11bc23e874f05ea 0xf428f81e9096e 0x8f435f88590a3e 0x1e9401d834b0b2e) (w 0x5bc3d986710382 0x3b419b84088077 0xa342c881bf0d9e 0x132c173897d0512)) (q (w 0x19c43d38475107a 0x1c44068847f0f6a 0x12dc0b787b30036 0xd2c3d9403d8076) (w 0x216401e405582de 0x70402a85970d7e 0x35201ec16f0f66 0x117c204886d0642))) (q (q (w 0x6fc36780ed0f46 0x2ba4188859104da 0x216448e8289051a 0x21a435f86c905ce) (w 0x261c029830f08a2 0x1e7c3d6803d0f56 0x19c43d384750382 0x34423f87b50b4a)) (q (w 0x1c440b787b30076 0xb9c41e403b8036 0x18a201ec475051a 0x216401e87a701a2) (w 0x6c38885970d7e 0x1ecc01d87850372 0xa141b3403d82de 0x3443d2850b0002)))) (q (q (q (w 0x5bc3d9847f088e 0xec3c2801b0e22 0xb0410d84248003 0xf1c3d58959067e) (w 0x247400087b10586 0x231c2cb858f0d92 0x3443d28447051a 0xf43da847f0f46)) (q (w 0x6c388816f0f66 0x601d87850372 0x1b3c035897b0255 0x2b7c5418413069e) (w 0x8c401d87850372 0x6c38880010f52 0x1ec408b85968003 0x1e9c01d87850486))) (q (q (w 0x1ecc000847f0f6a 0xd9c3e7400182de 0x13b422382850aaa 0x1ecc01d87850002) (w 0x14d4063400182de 0x256416484008037 0x1b2448e86c110fa 0xf622e873a8077)) (q (w 0xa8c46440538ffe 0xc3412b82d50212 0x202ac2d50bb2 0x99c00040c7882e) (w 0x34616a80008197 0x1ff206ac4270959 0x294c082410988ba 0x7422d804c822f))))))) (q (q (q (q (q (q (w 0x165443388af02db 0x5be3f4890510c6 0x5f6405804d0ff9 0x4120c8c6790e49) (w 0x15920d1c0f301c2 0x18b433041b18b4a 0x7fe136810483c7 0x86e27683131125)) (q (w 0x20ffc1ff0511 0xedc0b34231852a 0xe9c239416b82d6 0x8f63268839051a) (w 0x1ce2133c2bf0e11 0x1fa214ec73b0122 0x35434040b18162 0x2c421384af12c2))) (q (q (w 0xc12058c7e90bc6 0x95c1188377083a 0x1fa42f187170396 0x2b641e982ca81ab) (w 0x12ec34082530422 0x1ad44e48481047a 0x10fc2178751095e 0x1f7404887df01aa)) (q (w 0x1fa41f385e30162 0x1f6428583c281ab 0xc3416882090002 0x28943aa420984a6) (w 0x20e44a6874305ce 0x8c63ec8001068e 0xd143b4806b0635 0x8c456f850b031e)))) (q (q (q (w 0x147c10485d90fda 0x63e3f480d50fc2 0x2104c93d0c4d 0x1cdc14a8231946e) (w 0x8f622d84630fba 0x1fb413dc5d904f5 0x23e211ec64d047a 0x91e12388c9105a)) (q (w 0x1e2a151c18f055d 0xa8c00080a1052e 0x1f840c78717047a 0x189a050c0d50fd2) (w 0x116c4ba418f85d6 0xc9c278866c847b 0x20343c883810a5a 0x156a151c7e10ffe))) (q (q (w 0xccc2a542a78bbe 0x141425b84a709a2 0x10c40be42ab834e 0x111a157c59f12f2) (w 0x12dc2828a3106ce 0xb0e04687188563 0x25f2157c2af0e51 0x7ac0f484b70442)) (q (w 0x2b4a155c2330556 0x12743dc42c98a96 0x1272165c5050372 0x19e400042d589c2) (w 0xdca175c23305c3 0xdac55588050556 0x141425b82a70dbe 0xd42155cab30baa))))) (q (q (q (q (w 0x8bc4cc830991ea 0x10a415581bd0ab2 0x116c3b8422f9396 0x141415789cb081a) (w 0x1ef2155cab30baa 0x164c15583f70016 0xdd416481eb0442 0x8cc50582a706d6)) (q (w 0x12dc4d982cb045e 0x2e2828ab30baa 0x69c1b580090709 0x2a7c2538829041a) (w 0x4920d3c505096e 0x156a013c02f004e 0x9c3de836b050a 0x127c119843d034e))) (q (q (w 0x26cc165822f1396 0x141455985d5096e 0x5fc1da828e804f 0xbac005802705aa) (w 0x12dc4d984390596 0x188c07f400b8a0a 0x9e0da836b0ab2 0x9c1ee830902fd)) (q (w 0x9e21c8505096e 0x20b40df82dd02ad 0x1cf401384d909ca 0x2340d381b508ce) (w 0x12dc38e89790862 0x272c21c82330a0a 0x2acc43085e10baa 0x9e11980010cf2)))) (q (q (q (w 0x9a017c24f102d 0xac4165400b8016 0xd6c313400b8016 0x23626181ca804f) (w 0xfac20280dd0975 0x18e4076846882ff 0xfac21b8a5302fe 0x69e501802882ff)) (q (w 0x6d613280eb01b6 0x1d14071845d0ff1 0x268c5018239020a 0x265413284cf082e) (w 0x1fe2110c2651026 0xb82117c01d01ea 0x93e261808d0442 0x10dc23181ed0e89))) (q (q (w 0xa3e22d87f8850b 0x8bc4188813050a 0x130c046824f0e4a 0xa9408b422f8016) (w 0x40bf8190849f 0x201c261808d0442 0x116c4184191845e 0x1fe41978725067a)) (q (w 0x204c11788070322 0x1e6404682210002 0x164457341918986 0x130c0284221851a) (w 0x269c05a8ad8845f 0xa40df88c6816b 0x2d44e48285822e 0x1ca2152c191016b)))))) (q (q (q (q (q (w 0x93a153c45b1326 0xaae1f589710c02 0xa9415582a70585 0x226c22e8708854b) (w 0x7ac23e88ed00b2 0x175428f821f03d2 0x8bc3c38717064e 0x2c38f840d0ee2)) (q (w 0xa942188717078e 0x10c43b888bf0322 0x2d202cc40d054a 0x88205ac1910862) (w 0xc1210fc6a505ea 0xbd4339858b0cb6 0x116c39485d50d4a 0x6140f482a50ee2))) (q (q (w 0x103402c80b50e16 0x2d64a682e080b3 0xe4080823b0115 0x48401cc1c902c2) (w 0x184c31284db0266 0x15442a7832b064a 0x1ce443a88ed0d2a 0x8e423e82450312)) (q (w 0xb9c0d7892f017a 0x2634168895f1406 0x7dc17082651072 0x17c1e387bb0a3e) (w 0x1d5c0ba84290fba 0x2d421487870fe6 0x61613282e08117 0x1cdc1e3805f1499)))) (q (q (q (w 0x19e4000895f0472 0x5d43c3847d08ba 0x61628f81851406 0x11c11780590116) (w 0x2c2618191081a 0x257c50182388393 0x1174000872b04ca 0x2d428f81c9065e)) (q (w 0x11c11780590116 0x2c2618191081a 0x154409980388393 0x103c0c481210e7e) (w 0x24bc05e81f310ea 0x257c50182e7035e 0x99441c898d05a2 0x17c23e87c703ee))) (q (q (w 0x136c312861302ea 0x91434488590d2a 0xc8c17087e3078e 0x17c0ba88ed127e) (w 0x1f8c3ae847d078e 0x130c05a808b0392 0x16420680470322 0x147c117800b0f0e)) (q (w 0x264c22d88208073 0x61422d87668117 0x22e4c9821f0116 0x51c16b808102a9) (w 0xfcc1f8823d050a 0xf1c02f8175028a 0x22c3ee87570ffa 0xe410f89930556))))) (q (q (q (q (w 0x644261851f03d6 0x8bc005878700b2 0xc60188a4a8073 0x9944d18995082d) (w 0x55c03d851e80b3 0x22e261867880bf 0x1fb40f684630e6d 0x1c5c16188631206)) (q (w 0x4ce22d817c816b 0x1f7c05a83f9003a 0x7407a82c2816b 0x19742a785fa828b) (w 0xd6c2f9845f08a2 0xa20a3c3c70b4a 0x6fc0384185837e 0x272414681af80c2))) (q (q (w 0x1a9417a812d04da 0x5f43948767086e 0xa3406e81ae8393 0x1c1a0d7c129025a) (w 0xb9c06e806104be 0x27240d78129025a 0x1ca40e4843708ee 0x4743c3803902fa)) (q (w 0x2c26181450322 0x7140a5862680c3 0x117c00d856b046e 0x25543358451127a) (w 0x1a3c421884f11d6 0x62c1e3868b0d1a 0x3b40c241af8a5a 0xcfc259840b09d6)))) (q (q (q (w 0x24ec25f8321015e 0x15c1b1814b0ede 0x2be1e38965138e 0x2bc36c893d028d) (w 0x15ac2b081c50a9a 0x14b40c5803f0036 0x2be1e38451086e 0x24f42bd88f1028d)) (q (w 0x210c427866b097e 0x14b40c580af0d5e 0xb0c08e878708ea 0x2d40c5806108b6) (w 0x22c00581910072 0x7dc15b8146815f 0x11d4173864d0362 0x52e47a8028828f))) (q (q (w 0x102c4ca802b01fd 0x52c30080f30b22 0x118c384835f028e 0x279a07fc721023a) (w 0x55c4e382b30db2 0xae190802b121a 0x60c0ab820504b9 0x616079882d0606)) (q (w 0x6f40f0802b0811 0x118c38480f3030a 0x1f41c484d48057 0x1c5420480291176) (w 0x163c2c8826d04d6 0x2654416805e830b 0x3840a54185830a 0x52e07b8599030a))))))))) (q (q (q (q (q (q (q (q (w 0x213c42c81f913cd 0x2a142ba86af0d5a 0x52c376841b02ee 0x118c22f84510e12) (w 0x51c23a802b094a 0x6bc057872101fe 0x18422d852d0586 0x2d41e3811d0f0e)) (q (w 0x64401c808b0316 0x1cea015c00b0986 0x1c4c0f6880b08c6 0x18638d85951206) (w 0x202c2ea82d90c61 0x147c03082c308b6 0xae01c808b0056 0x116c161843703d9))) (q (q (w 0x208438f84630e7e 0x22c0158801028a 0x14401c84c30016 0x38c0d3402b8986) (w 0x18613280591526 0x2a4c0da82190e35 0x22e3f7826500b2 0x184045816d06c9)) (q (w 0xe4015800100a2 0xae0c884c30016 0x14b4421884f0285 0x1cf423383648073) (w 0x280c014823901c6 0x9944ca84cf00b2 0x3d43f840298ffe 0x1ffc0148817003a)))) (q (q (q (w 0x25c4018824e8053 0x24ba018c42907d6 0x187c1d481f5158a 0x8e40434061859a) (w 0x1641328a931406 0xc43f88061005e 0xb7409440298052 0xc639e84310ea2)) (q (w 0x11941b483bf1111 0xa8c08784550006 0x1a8448e80310ffe 0x1f0c1938467121a) (w 0x1e440c584f3101e 0xa400087e1101a 0xc633c871c8007 0xe01480010006))) (q (q (w 0x1ffc197833d0e39 0x1e440018817003a 0x1cf2001c0290002 0x19ea02cc43703da) (w 0x1644352875b113e 0x160c13c80bd080e 0x1a7448684bf0642 0x1b8c36e86d70bfa)) (q (w 0x16415f803913ce 0x1ffc07a802f0a5a 0x62c279817f086e 0x203401480010f22) (w 0x130c0c880030fe2 0xc4015808d0016 0x64426180290002 0x17a4046800b0056))))) (q (q (q (q (w 0x2e2ff80008007 0xa639c80f111c1 0xae1f584290805 0x9da017c8f10411) (w 0x13c429681b707fa 0xe622481548063 0x16629683270351 0x2030c1e30001)) (q (w 0x44198408b84fe 0x1dcc1ac408d8026 0x2be3578655077e 0x253c05ac54f10e9) (w 0x254c48640e3948a 0xc9c4218059036e 0x74c381405989e2 0x43e169800081ff))) (q (q (w 0xc1a0a1c95d0001 0x20a2c30b0686 0x20e400040e781ce 0x52e1348000828f) (w 0x9444b9816505ed 0x64c000416585e2 0x61613e800082ff 0x20c5c8370001)) (q (w 0x3bc000419185a2 0x64e141800081df 0x3f207cc26f01f1 0x3c400040fd84de) (w 0x37e06f800081e3 0x206dc0db0001 0x66400040eb81d6 0x69e13280008333)))) (q (q (q (w 0x20d0c1a10001 0x9bc0d541a5834a 0x6ae16f80008353 0x20d7c8cd0001) (w 0x244400041b5925e 0x71634f8000836f 0x20e4c6210001 0x284c00041d38f42)) (q (w 0x78e50a800083c3 0x20f6c8a90001 0xaa400041f394aa 0x826472800083f3) (w 0x210cc6db0001 0x504000421f844e 0x88654580008283 0x2113ca670001))) (q (q (w 0x2624000422f8d22 0x8ee3c080008473 0x2127c9310001 0x294000425d86ba) (w 0x4be0978000814b 0x212fc5630001 0x242c00042658f1e 0x9ae532800084d3)) (q (w 0x204ac0950001 0x2264000426f8866 0x88e111800084ef 0x2114c2290001) (w 0x8cc000427d8672 0x9fe4c680008467 0x20cdc19b0001 0x15400040b98172)))))) (q (q (q (q (q (w 0x86e10d800080ab 0x2014c0290001 0x1640004283941a 0x16600187fa8003) (w 0x13bc09a82811269 0x17342bd86c11086 0x21642e785510a9e 0x43ef42818d7e)) (q (w 0x200410d85970d82 0x119c14e810f049e 0x5f43f7825d100e 0xba000c1cb07ce) (w 0x14b41cc8455042e 0x2164360884f0b4a 0x85e36389550d7e 0x201c21f84670539))) (q (q (w 0x200c2cb8465042e 0xf9c0be87ef0f7e 0x13d427780d482fb 0x7c40e540d582fa) (w 0x200428981ca82fb 0x7c62ae800101aa 0x7c4403851102f9 0xd340e580d51002)) (q (w 0x85a000c5950002 0x67c18b40d588ca 0x143c06989da82fb 0x37415c81ca81a7) (w 0x421a8129025a 0xc404419f8ffe 0x108a0cfc19f03e3 0x13210bc42707d6)))) (q (q (q (w 0x90c409404d803a 0x244206816d0f22 0x86e00384fb0a02 0x103421f86b10395) (w 0x132121c16d102a 0x90e121874708ce 0x93e026843f10ad 0x20bc278804b0395)) (q (w 0x209c121881f049e 0x12e10d816d102a 0xc0a0b6c45b0dc1 0x2c3cd421b8c9a) (w 0x20cc0e0816c8487 0x62c12188ad04d2 0x69c50181a70e02 0xf9c22e881482db))) (q (q (w 0x5b43a384671066 0xf5403f810282db 0x26c223873500e2 0x10bc240812d075e) (w 0x1c040f581e907e6 0x124a03fc8ad04da 0x1fc40a81290eea 0x266c038410382b2)) (q (w 0x1dd4092418b8246 0x11743a382d70316 0x40c0ac807f102a 0x111c456826d0e02) (w 0x54a03fc8ad04da 0x48c02284250892 0x207a081c00f02b2 0x21042e184010a8a))))) (q (q (q (q (w 0x116c43e88591066 0x11f44da868b0d12 0x12401c84248317 0x1c1447b807b014e) (w 0x40c09280bd0316 0xb9c326858b05ae 0x56c463828d0516 0x10bc40a800f02b2)) (q (w 0x1d1c0df807f0ea2 0x1d44217881508ba 0xb6c483407f80fe 0x1934239828d11b2) (w 0x1dd409280210522 0x10bc40a84930012 0x12c404807f1392 0x39406c836c8043))) (q (q (w 0x1fe2ec81448097 0xfe422d80010ffd 0x212c42c88828003 0x212c23a888281cb) (w 0xdc171410390b2 0x51623e87ae806f 0x170a0acc2db0305 0x56e2d1857b133e)) (q (w 0x1f220c1c48d0e69 0x140402884ed04ca 0x344045418b8fba 0x64a121c14b0117) (w 0x1b407a41998332 0x5561c98154849f 0x1c5a11cc4670471 0xc3934265951e)))) (q (q (q (w 0x13b424289a8853b 0x173437288c10b2e 0x1c9c2e185870b46 0x19cc17385d50bb2) (w 0xf9c38e847d05e6 0x19342a282f50e16 0xa8e326854511ba 0x1c92152c5450b89)) (q (w 0x17542ec872704ca 0x19341518709054a 0xbcc33982f50e16 0x56a132c3e70e3a) (w 0x103c2e6846d064a 0x1afc421885911b6 0x1c5c5478acb0d82 0x16cc390811d07f2))) (q (q (w 0x78a0adc72508fa 0x236c09a82810312 0x1afc4218859028a 0x1c9445a82e90d82) (w 0x1c7c23e8721023a 0x1c6413d83e70e3a 0x9ec0ad4135853a 0x1c74001872709ea)) (q (w 0x56a151c71f07ce 0x1c74050855d09de 0x21944c9415b87ce 0x1c7c151815b0e4e) (w 0x19cc132813507f2 0x1c2c32682f305ce 0x180407c413585ea 0x111c0d3826d074a))))))) (q (q (q (q (q (q (w 0x109c1f581cb016e 0x2560d3809482b7 0x72c04a80b704cd 0x230456580b11376) (w 0x19ec37186e5109e 0x1934173815b0e36 0x1c7c2d282f50e16 0x21a204ac1350e52)) (q (w 0x25438e847d0f26 0x1ca417382f50e16 0x2560018727026a 0x1c7c3938acb0e2d) (w 0x19ec37288c10006 0x151c10a40b18e52 0x6544bd89010386 0xfac0dc8ad9022e))) (q (q (w 0x1c742f181cb084e 0x1ca438f84f5144a 0x1c6c00187270e2e 0x25417e82ff0162) (w 0xbd4385864d05ce 0x14045124095826a 0x12dc243871700a2 0x35a058c0030e4e)) (q (w 0x2c600180b10e46 0x72a05bc7230395 0x2c438e80b7090e 0xb9c04a8223096e) (w 0xbd4385864d05e6 0x1c6204ac1350e52 0x4d4394809508b6 0x2de21f89e08163)))) (q (q (q (w 0x25438c81350e52 0x1ae206bc0b10e3a 0x1924130800507f6 0x253c313855f0302) (w 0x14e42e5802f0cba 0x213c42c891d08ca 0x1afc364848b0906 0x13ec53c88690d82)) (q (w 0x47404880d70e4a 0x7dc17a870b0e42 0x12e439487190b4a 0x88c058871d0e2e) (w 0xb9c3268135012a 0x2dc38c402f853a 0x47406a85968163 0x8e411d40b78e42))) (q (q (w 0x72c0d3817f112a 0x2c439288b5016e 0x1c7c38c80030e4e 0x2c422d871c8163) (w 0x1ca404a8719005e 0xbe179864d026a 0xd8c1ac8019006d 0x32c495819a8033)) (q (w 0x4243a440378a0e 0x124c02c4095847a 0x10bc0c340598006 0x5ac1ca81668163) (w 0x32e0bb86fc816f 0x7c206ac9ad0b99 0x8bc39d40018002 0x1fbc0a0823308c6))))) (q (q (q (q (w 0x1f7a000c49f0002 0x201c0f88759151e 0x35e000880b00aa 0x202c06b82270e75) (w 0x97c11740d78002 0x35e06b823301ce 0x35c02982190fdd 0x67c000880b093e)) (q (w 0x14e0778ac88003 0x10ac07781130255 0x426029800081af 0x782089c1df00a1) (w 0x119c307411781d6 0x4440c98199034a 0x43c043413581d6 0x45c05c81350283))) (q (q (w 0x72a08bc1090fe2 0x407581170162 0x14411486668163 0x414276850109ea) (w 0x4bc2338014822f 0xf9c05c81cb020a 0x4be21782210d0e 0x13d402881d31019)) (q (w 0xb9c0a341358a02 0x7220adc13510d2 0x12dc08c41678bb2 0x109419f82e5101a) (w 0x165c23786c9123a 0x52c0b380b902b6 0x494027820907e6 0x22c2f280db026a)))) (q (q (q (w 0x7e42ca80db0296 0x88443b82090fe2 0x2c409786cd01b6 0x2e40a080010212) (w 0x1b3406d814b0116 0x4058812f0fe2 0x10c4110408b8212 0x4bc366808b102a)) (q (w 0x22e08480010162 0x22c058c1bf04fd 0x36c09184ba8117 0x42405280948213) (w 0x19340c881c504d6 0x2962d981a7028e 0x4052804304fd 0x3bc11e40438116))) (q (q (w 0x87a052c08b01ce 0x25a407f41098162 0x10c052812481ff 0x1cdc1c1873e8087) (w 0x6242cb86c108ba 0x3440f681b5017a 0x8bc04580430172 0x2960d082828117)) (q (w 0x6142c58a970505 0x2e404580d1014a 0x36c121408b8086 0x4140e28124814b) (w 0x29406880b1043e 0x29604580430172 0x3bc21580d700c1 0x62c02a80a480c3)))))) (q (q (q (q (q (w 0x10c05c80d100c2 0xa1c0f340618002 0x18404584ed0dee 0x10e02180b900a2) (w 0x10a030c53b0fb9 0x5b43fd400b8016 0xc005800100a6 0x2e23187468003)) (q (w 0x31a021c4fd000d 0x14e0d381ed132a 0x904447845b0171 0x420680a1102a) (w 0x22e0b7805301de 0x29603282571195 0x144052827d0e59 0x3bc0758501022e))) (q (q (w 0x296276805301b6 0xdc39f845d1019 0x6bc048805301ce 0x4021805100ca) (w 0x3ac08287e909de 0x294276805301b6 0x10e0328050806f 0x29401b855d0115)) (q (w 0x39c42b80010122 0xde000804d00a6 0xdc00380b11159 0x14c06d80eb0002) (w 0x600180530212 0xb1c05683ad0135 0xde03381e904a2 0x11bc23a809903e1)))) (q (q (q (w 0x181c52984ba809b 0x1960ed805080a7 0x18a033ca5b0675 0xa5402a408b932a) (w 0x3d204cc697020a 0xac2c586bb14ba 0xb6c47e80631122 0x1cd408285d90632)) (q (w 0xdb41b983790132 0x46c07a402b8d2e 0x11a435d84390137 0x26439a8319020a) (w 0x1a5c1b6837306f2 0x2ae404d86ba814b 0x29407c80d101a6 0x44404c87350056))) (q (q (w 0xdb41bc83730632 0xae08286970bb2 0x7c35d842b0975 0xac4268003115a) (w 0x1a5c1b6837906e6 0x234422e80148057 0x1a1c08285d904ae 0x563ec86970056)) (q (w 0x1a5c00a83e70d99 0xcf41ab86bc802b 0xf2c08280150e6a 0xdb434b83790056) (w 0x7cc014401586e6 0xae0d385b68053 0x9ba01bc009006d 0xc16040998632))))) (q (q (q (q (w 0x29628e886c8137 0x142058c45b038d 0x93402840b98496 0x3460ca8050817b) (w 0x142069c17f00a1 0x95402840d7847e 0x39e12b805081b7 0x142075c51100a1)) (q (w 0x142c02840ef8a0e 0x42612c805081eb 0x142036c06d00a1 0x1a4028406b80d6) (w 0x45e0e7805080d3 0x14208dc1b300a1 0x65c02841238376 0x4d60ce8050825f))) (q (q (w 0x1420a0c1d700a1 0x774028414783aa 0x1460ec80508297 0x1c20adc1c10351) (w 0x15408240718382 0x52a00ac0150d2e 0x1db4273405581ce 0x20b5c31f02cf)) (q (w 0x3d40b5416d8526 0x5b40b5c31b020a 0x5fe00188ac82df 0x5fc32c816f82de) (w 0x6163b6828c8303 0xa34181811b1059 0x974082418785ea 0x60404c41058302)))) (q (q (q (w 0x5608286cd002a 0x5bc35e829702d5 0x2b6400a409982fe 0x52082c025002b) (w 0x3ac2b9401580d6 0x65656c80988317 0x45e0358043022e 0x126a0c1c48f0305)) (q (w 0x36c056419787d6 0x1c1413a898a8333 0x104054419b8fd6 0x1ac3864041815a) (w 0x68603d864c833b 0x89426c89330295 0x13b40f3872d132e 0xbc0c241a5837a))) (q (q (w 0x6a62ca8617052a 0xa2c173858f0bb9 0x2164425876d051a 0x6ce2cb86bf035f) (w 0x6e6244829309f6 0x1cb40d284b7024d 0x10c04c41a589da 0x251c0d281b28377)) (q (w 0x10342ae84890372 0x6ec09641a58526 0x6e60ce8435039a 0x1d5c0d989270eb6) (w 0xa4c0d282a1000e 0x1e0d4840d0aba 0x2620d2c1350281 0x4a44e4875101b2)))))))) (q (q (q (q (q (q (w 0x14e02180528377 0x2620e0c1230519 0xfac02941c581ba 0x1db400a40538012) (w 0xa2c14f814a802b 0x1db413f41c7851a 0x122427681b28393 0xbd405c875b0296)) (q (w 0x20543b6828d0a3e 0x1ac0ca41b38006 0x5b43b681b30086 0x7d20b6c003102a) (w 0x3d40a5419581ae 0x1e401b41b38eda 0x1e63b68776806f 0x2342032c1c700c9))) (q (q (w 0x46c01541c781ce 0x51a015c191018e 0x2e40fa40c78312 0x4400680988323) (w 0x1ac0c0400d8026 0x1b1405340118086 0x44c0a5820b0782 0x6d2009c06d017a)) (q (w 0x48c13f406b81a6 0x1ae0d5806a817b 0x62089c16d0ffd 0x64a00cc0c107fe) (w 0x2e40ca40298052 0x52e06d83028183 0xf0410a838b07b5 0x1920c0c07b015a)))) (q (q (q (w 0x12dc101876d002a 0x13ec38b406581de 0x38450e41958e4a 0xd3c4a2816b0642) (w 0x5ae1f58425067e 0x5ba0d5c0f30069 0x295c0a340ed81da 0x1943ae416f8022)) (q (w 0x29143248005064e 0xf1c206875708b2 0x29aa0dac47d08f2 0x4f453686f302ca) (w 0x24744aa803f036a 0x269436486c708de 0x5961f883750b2e 0x58c0b080b3026d))) (q (q (w 0xe34044c2e70112 0x185403680db0296 0x1164252836901fe 0x21fc23e8145011e) (w 0x1b243b184db10b2 0xb6c22686cb0d7e 0x1fe441888230b2e 0x11141ba849f02ca)) (q (w 0x1614162408f8292 0x116c3ab813d14da 0xfc44d2846f08fa 0x5c2047c08f051e) (w 0xfc0da80b38eda 0x1b24363891d12aa 0x1fe201fc597134a 0x23c01f8137935e))))) (q (q (q (q (w 0x1ca42268708807f 0x11f422d845d0e16 0xfc38c8725134a 0x47424f837507b6) (w 0x10941da84ea807f 0x1db414588c70b1e 0xfc006808f8692 0x1fb42268754807f)) (q (w 0x21fc252845b08fa 0x47a09ec5970d92 0x11f43aa844d0bca 0x2aa08fc49f0b2a) (w 0xb6c06d814b0112 0x1fb42268755028a 0x1b430a811f08b6 0xf6c09e80ff078a))) (q (q (w 0x136c3f2849f011a 0x1fa435f88590d96 0x23c0a48597089e 0xfc3ee871700c2) (w 0x269201fc295023a 0x165c364891d036a 0x23617a81c08113 0x49417180330095)) (q (w 0xfec0fe85c704c6 0x44002803b0652 0x1afc2068089099a 0x290c363895508de) (w 0x6422d8a450c92 0xdfc2388369078e 0x1b2448e89a508f2 0x150a00cc11d0b2e)))) (q (q (q (w 0x1c7c01680ef096e 0x14041832702ae 0x110c39482db0ada 0x10342ca845b0032) (w 0xf1c23c846f093e 0x291432486c9123a 0x165c36389550576 0xfc1bf89a5023a)) (q (w 0xce05987568033 0x664d2847d0032 0xee092808d0095 0x133400887630e4a) (w 0x11f43b1846f0e4a 0x1b403e81988097 0x1f625283bb01fe 0x165c364887f0096))) (q (q (w 0xa5401f80190e4a 0x1334008803a8033 0x1f423e875508de 0x1c5c2cb86c910fe) (w 0x6601f8019052a 0x117401dc0b30e55 0x11f401989a508fa 0x18400c8137134a)) (q (w 0x2b6400840198032 0xfe2ec81c68067 0x39c01f8187147d 0x39c0c3404b88b6) (w 0x12e025801880c3 0x4940a7864d0295 0x1c1c036816900f6 0x12941dd807d807e)))))) (q (q (q (q (w 0x20e2cb86c910fe 0xb9c19389c10979 0x2244156852b0e3e 0x1ca42ec82db0fa2) (w 0xef405880830dda 0x12c50c84a50792 0x210c08e80190aba 0x21fc35f88590d82)) (q (w 0x1d5a025c5970d92 0x492041c47d00c2 0x20f4173814b029e 0x424056803f0ffa) (w 0xeec1e486fb00da 0x12c38c8083094a 0x1afc364885910fe 0x12e14a80190b2e))) (q (q (w 0x1f7422d803f0fd9 0x1caa025c0190096 0x234c059876708c6 0x20e00c804b08fa) (w 0x2ac03f822d0619 0x1d2403681090bb2 0xef405887090dde 0x129422e83bb0792)) (q (w 0x216443f80831432 0x4742cb86bf0d92 0xa5402580190aba 0x118c46987fc80ff) (w 0x12c00c807f0e72 0x6600c855d0142 0x9b400883710131 0x5ba025c1c10512)))) (q (q (q (w 0xb5c4f8876d15b2 0x127c2ca864d0172 0x2164251804b0996 0x1fe2cb80190d7e) (w 0x1c1c326856f0025 0x5dc02588fb00fa 0x18422d803f0ece 0x492009c07f0032)) (q (w 0x35c239403f80da 0xb6c01783030172 0xa54009845b0e52 0x285c0c481808027) (w 0x1fcc23681170df6 0x2a5c207807902ee 0xb6c3fc87570172 0x153446982f50c9a))) (q (q (w 0x20f426585cf0ffa 0x1fd40a4849f0946 0x12c17388db0f76 0x1b0442180190e32) (w 0x4c2cb86bf10b2 0x46c3394013852a 0x62025c28d0606 0xb9c14040618946)) (q (w 0x1cac146873f028a 0x1d14059876d00ca 0x113c22e870911a6 0x1afc42c8299012a) (w 0x103402380610b2e 0x478026 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1253428),(1,249),(2,812187197062818173496804843588),(3,711635269162033205),(5,1116978477884440673),(6,14631420108),(8,689131016530862120),(9,532378295753975725433708519464),(10,968358041719193640),(12,532378294425733587081711910944),(13,111225787599515054718165033),(14,16979255381),(15,139102516093015),(16,9150274177279327805471),(19,11145210123771448621903518679906219808083902038057),(20,6936714435726596800540),(21,12684001320),(23,12819038232),(24,126035128889805807785943093),(25,747681659977375784),(26,1031442526463230085),(27,779209607222534277),(28,67404551257043693928071308),(29,85764591566876),(30,963856088674517077),(31,84122572824616),(32,936845489248239751),(33,84121834545192),(35,4361242987935609545390977032978456),(37,139100973039656),(38,959350841323298911),(40,8560081975006121230376),(41,7969961830870668075048),(42,1085495064686297128),(43,99136086627477144262221829),(44,116558702510177),(47,103364630315153),(49,16980517038),(50,125908511039528),(51,68916040581961956063322244),(52,79723788017704),(53,139099831173160),(54,84122371432488),(56,648593671881523241),(58,118761685950599),(67,1008892086827352149),(69,16980517042),(70,10671415336),(71,14430101544),(72,123703179010133),(73,139098422173749),(74,138552693456993),(75,1085498367919530129),(76,9798992004),(77,1080994767755296966),(78,7859258812693931016216),(81,1843241),(82,33854018531760832929873966),(87,125732454690528032190963780),(89,1302568),(90,34155733495845924578508832),(91,855775749092884624),(92,11879686184),(93,118207835963539),(94,9060122664),(95,12101951383607364100113),(96,12483698728),(97,59157582676319694354885823030704128004),(99,792724803009445925),(101,7895855035226115022879),(103,1044961022799651021),(104,95118829854760),(105,95118829191208),(106,36875705765372818387845142),(107,11879702568),(109,11879456808),(111,86321663205428),(113,65799077966111156447896891583153815584),(114,1860047125552488470),(115,16174686248),(117,132506789388328),(118,959350843269857414),(119,15638241320),(120,86321663090740),(122,16175145000),(123,17181155473),(124,5756068780064155664437),(125,257520848090801439051752808456),(126,7822104116319625445429),(128,14647012049144898576388),(129,1860047125753815062),(130,968365190423847046),(135,12684861492),(137,123159664861280),(138,136350113398837),(140,1135031365005623451),(141,11745419304),(145,11208286248),(147,1080991469085769894),(151,125905692565544),(153,1135024768069410901),(154,125905155432488),(159,120407060545683),(160,1044931881714614312),(161,103366039478324),(162,210013230948383),(163,792724804889280552),(165,104466222293032),(170,8855504633849214902426),(172,1139527814250373253),(173,1026911433608568873),(175,26125523834744543262775689672621798926481331822614),(179,127558517047336),(181,446487355838399770176474148015762162917416),(182,123155570753623),(184,1360031),(190,17181425821),(191,80273342496888),(192,4868332958840008307124918115508360),(193,9150598493086072537208),(194,1556520),(195,96767694839848),(197,72846562344935913623519272),(198,127554490015879),(199,2150158270771006118244577152696351),(200,102266461077544),(201,103365100077108),(202,1080947481573662744),(203,123709488275652),(205,812163624485228354655679463449),(206,1013427024415465512),(207,117658012614742),(208,105013897732237),(209,1080981019094589574),(210,8560320671284064198696),(211,1466420),(212,10201538613),(213,1031442526463303813),(214,111225344864155832655675433),(215,227055460081704),(216,563009333357953084),(217,132502963421224),(219,139098758094900),(220,123709353566248),(221,118761685491865),(224,12751790120),(225,972894631258914949),(226,959350843269759108),(227,1153060609002283048),(228,426024),(232,1153060608197116061),(241,16979886132),(242,104465417224349),(247,1720443784716337231),(253,99136086640974748669124625),(255,131954147115140),(256,1031448572636569773),(257,127558517186695),(267,8449622215536330580174),(269,12617908396),(270,210015110283311),(274,127558718202031),(277,131402243891334),(280,14295474228),(286,116558702551137),(288,1139547059529613432),(290,1585320400517324825),(291,1085464827646943380),(292,923324795566850181),(295,76472970765273749857050711),(308,139098758209588),(312,210017861746739),(314,1116971880478351369),(315,117110606028852),(317,16980517037),(322,8855410051107395764337),(328,95118293106828),(333,123160269267102),(346,14905446626656480772125),(359,1139548160517324957),(374,3579060206902842753046),(376,12819202207),(380,14094960856855441293390),(381,119998505593084561550655492),(384,65804249997893968256935446047940362281),(413,125358017388676),(425,846771848238809233),(445,188022595969046),(446,1860048774350102601),(449,126034354072502719557697556),(457,131957302001805),(494,131957436039359),(499,2072801),(502,1860114200593702999),(543,16175079581),(548,1004404982089474194),(613,25637642334),(621,3547423),(628,12617769105),(655,172),(663,1860077911878066198),(667,84122572824711),(676,76473782543651417588211860),(691,4169432582853663203336),(694,122060287959172),(703,2072765),(723,279807698323500492044639010848),(759,959370085394522259),(766,3547445),(768,118761551708293),(772,3547409),(779,136349642825769),(781,130307430326404),(787,262470492037476332793191841836),(804,3252551),(806,1564844),(814,14942340130748496445506),(825,16980091054),(827,1585329197751197713),(831,3514711),(841,108313439240333),(850,1458335),(873,131957436039345),(896,1458348),(905,977398225181523992),(918,131956697145449),(922,1117012568181407864),(933,9150666049822886010953),(936,118761685459079),(949,1859774),(950,1368104),(954,9150292209824074612856),(957,262463237744553761983627837444),(983,210013029621791),(1005,17181409425),(1019,14610384314611207356482),(1037,140749300818077),(1046,12685000861),(1054,210015110283326),(1057,3416421),(1061,3383639),(1063,3416445),(1068,3383679),(1070,3121521),(1079,559608745709818741716393902112),(1080,29319919505397767626555414),(1081,3137889),(1082,4058720597062372016160),(1084,17181311133),(1087,3514721),(1088,210015110414430),(1094,37783101322570959992520752),(1110,1116972980930379896),(1111,977365239832690760),(1124,16174760113),(1127,14094852755069543628822),(1129,2072817),(1134,140754468831389),(1140,3137879),(1141,3449161),(1142,257520848090832965900827885576),(1143,257520848090832965900962103304),(1144,14020088513050473570349),(1147,1116994974048518160),(1150,140754468946077),(1156,130303739011220),(1158,107599010140684363212816420),(1168,12987016787982039588881),(1171,117658348167263),(1191,14610298737421724516418),(1194,3481969),(1215,117108659953811),(1229,846771848238760081),(1234,4464621025928227135520),(1242,12986944728737324982289),(1245,14020088513050473963580),(1266,123709958054101),(1267,1711436585461653564),(1271,8560320698771720708229),(1281,1458311),(1288,14899601567),(1294,118211795779732),(1306,140750106263727),(1321,118761685926023),(1337,1153060609606951141),(1351,4464621025926817505309),(1355,1139548160047677613),(1357,86321931624581),(1358,1139548157296124077),(1388,1360019)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2668260 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x11c0ba81790075 0x12a01dc0130032 0x36c23187fd05ea 0x5cc0bd87570df6) (w 0x64009803b0e72 0x6cc08281408027 0x6540e080e70eda 0x1943964019805e)) (q (w 0x1db401981b28077 0x6401d803381ce 0x4e14a801309da 0x66181858b1539) (w 0xee17a851f0d4a 0x11e2a882370359 0x11f40a281ef0c4d 0x18623c80b48097))) (q (q (w 0x3203cc58b0b85 0x15c42c38557019e 0x294c0bf400d8af2 0x14203ec3eb01ba) (w 0x5fc112813513de 0x3bc25b8203024e 0x14f400640518eda 0x16c476400d94e6)) (q (w 0xbd40be405b864e 0x20e001861680ff 0x68a044c0d71469 0x7441c981571406) (w 0x23f42c580890116 0x2b62044c2db11ba 0x286028808b8eda 0xd60d180350131)))) (q (q (q (w 0xd2028c00f00a1 0x2242ec80510116 0x68c2c5854880a3 0x23616d808d0d4a) (w 0x1e4109803902d5 0x704145864d05de 0xb6c00780090246 0x19a004c7eb105e)) (q (w 0xc84476827502b2 0x23ac00481a3143a 0x91423e81750d1a 0x1fac3b283c70e96) (w 0x17644178051011a 0x2640a82db0112 0x29cc07585ad0019 0x2842ec806301ce))) (q (q (w 0x1544080815e801b 0x18443a80e303ee 0x5c14682e70c9a 0x1a5426d847d02f2) (w 0x186c03c400f848a 0x3c07c828b143a 0x1d943b6857f15b2 0x20bc3f583c70166)) (q (w 0x114c23087d5104e 0x340048747102a 0x2600187270106 0x18c326811b0519) (w 0x26041800904f6 0x16bc09d81550b85 0x345088190801b 0x11bc23e8765030e))))) (q (q (q (q (w 0x1db4063400f85b6 0x1a2c02780db0706 0x16c25288ed0e0a 0x20bc3a583c7064e) (w 0x340604039903e 0x1faa006c2db030e 0x1d940ba80cd0072 0x1c9c050800f001a)) (q (w 0x243fd845d0e8e 0xc30b8003102a 0x176430b81c6801b 0x1fec22e8747001a) (w 0x2600188150012 0x3bc25b82030069 0x12cc2a6809a801b 0x23bc25f85a7067e))) (q (q (w 0x1fac13a82730e96 0x3440f852d13ce 0x210c427876d15b2 0x5d41e686770d16) (w 0x3dc3b2870508fa 0x1d1c22d87fb00fe 0x185c419882f08c6 0x205439380090bca)) (q (w 0x61c3b2400d8006 0x3e231874708fa 0xd6091804500a9 0x3ac01a808b02fd) (w 0x4bc32640398356 0x14609181c10282 0x13141da83ab0315 0x4fc50e81190e6a)))) (q (q (q (w 0x5fc070826d0176 0xe4212829b00a2 0x61c1f580eb0356 0x9d407d403981ce) (w 0x502028c7eb0e0a 0x3d43b681b3004a 0x29c028405581ce 0x51c32684ed0416)) (q (w 0xcfc0248045006a 0x26421281230382 0x1d940ba83eb00aa 0xd4a01ac0e7030e) (w 0xf24437404585ae 0x100c20c80450e0a 0x1934177858f0892 0x48c0e0828b05ce))) (q (q (w 0x1fac02a80990676 0x61c3b2817507d6 0xd414d803501ce 0x22c0738815030e) (w 0x39c00787fb0072 0x20cc22d84630e8e 0x240068617102a 0x1fea004c0030e4e)) (q (w 0x20cc3a3846713ca 0x85a006c00907ce 0x102007c48d091e 0xd606d81c10342) (w 0xd2404c86d30349 0x59c1018ad909ca 0x1201cc4b70eda 0x1dc03480ad0776)))))) (q (q (q (q (q (w 0xd601a8098800b 0x119c3fd800f0019 0x241f388330e8e 0x8c05c8146801f) (w 0x62414681c30c9a 0x2b6413c80750132 0x11bc0c1876d04e2 0x1b442fe8859001a)) (q (w 0x3c40f89bb0dba 0x31415f87fb084e 0x20bc2d2874708ce 0x1c9c00483e71066) (w 0xe60778038801f 0x15b456c84a90069 0x36c07b80050eda 0x7ec3fb87050c92))) (q (q (w 0xc9c0188655015e 0x1f54413840d0e96 0x207c29689e50ff6 0x1fac41783e71066) (w 0x7ec38240058072 0xc9c01880db0caa 0xb401187fb028e 0xf9c419824901e6)) (q (w 0x21407e82908047 0x8c142851f084e 0x20bc3a5876d15b2 0xe43f5881f0e4e) (w 0x3c00284910306 0x1630b80090e4e 0x14004843f0019 0x15e41c78196801b)))) (q (q (q (w 0x1d1c23387fb01ea 0x39c2f183e71066 0x14006818307a6 0x24002843f0012) (w 0x2e432640058c2e 0xc002400990f2 0x360108764800b 0x1c4c04e860100f9)) (q (w 0x44420687fb07d6 0xb6c01d400f800a 0x22bc006845d0e8e 0x3c0028833081a) (w 0x6ec3a3400d902a 0x3440a800508ba 0x4a4002400d801e 0x1d1c38981ba801f))) (q (q (w 0x3422d84630ff6 0x14088840d102a 0x14c0ce81c4801b 0x10c0964023885e) (w 0x1fec23387470eea 0x20cc217800f0046 0x28c002800d07ce 0x25a002c003001a)) (q (w 0x84402080a90456 0xc2c17a864d041e 0x362f183d90fb6 0xc1a007c1b90ff5) (w 0x35c05c882d05e2 0x36400840239036 0x22b2016c12d0252 0x2482018c5371536))))) (q (q (q (q (w 0x3dc0d787050d12 0x20cc2f284630e8e 0x20bc24f84750126 0xd639380051012) (w 0x1db409381e90a3d 0x66a01cc4b701de 0x15340a5809b067e 0x1ba441e888105ce)) (q (w 0xcac25980c30cfe 0xacc139890d097e 0x1b4432986991376 0x1d940838489035e) (w 0x14404882702e2 0x1fac3a585a50e4e 0x20cc417881f0a5a 0x205401c876d07ce))) (q (q (w 0x117c0134035806a 0x9e2d2847508a2 0xbe201ac6170069 0x32435582fb11d2) (w 0x117c090865d129e 0xfb417684510c22 0x1db40d9804f0b4a 0x209c3ea80e701ea)) (q (w 0x5d408380350aba 0x4543b284770e4e 0x202404988330fd6 0x1ba01dc617000a) (w 0x340a08025031a 0x39c07a876d0366 0x185c01d8815006a 0x12940d78688801b)))) (q (q (q (w 0x202441783c708ea 0x802012c7eb000a 0xc0c382809b017e 0x20bc274851f0ed6) (w 0x5c0ff40358fd6 0x1d943d7830105f6 0x6fc1738673006a 0xdec467854d037a)) (q (w 0x209c3ea80e50a5e 0x212c3f5882f1066 0x1a3c475895510b2 0x129419f86890d1a) (w 0xbb4012804d10e2 0x20244198241001a 0x20bc3f583c7000a 0xb3c0bd8746802f))) (q (q (w 0x162c181820711ee 0x6f414481eb05b2 0x20cc17a828d0a3e 0xb6c02f4025802e) (w 0x5dc3a3870501d2 0x5c012876502e6 0x144198241001a 0x26d200bc83311a6)) (q (w 0x240be402590e6 0x16cc2f284630e8e 0x49201ac017093e 0x34231874701d2) (w 0x54416b86928077 0x4e41f785ef0812 0x3a401d801100da 0xee00684630e8e))))))) (q (q (q (q (q (q (w 0x1d1c01d843b0059 0x127c006800508c6 0x10607381b28077 0x2164081821d0149) (w 0x1144176868908be 0x10e23b8177136a 0x10c382806d0081 0x1f543f5803b0eca)) (q (w 0x157400680051012 0x6a01ac017006a 0x12a00dc8f110ba 0x19dc2a8868910b2) (w 0x1d9411a8705111a 0x117c03f887901ee 0x118c228801b0e8e 0x1f542f284750b4a))) (q (q (w 0x1440485b3104e 0x1fac27f83c7093e 0x6e01a8017105e 0x232401ac1bd03c9) (w 0xa3401880b70276 0x1fec07482f512fe 0x34231845b0e8e 0x147c16b899a8063)) (q (w 0x1d1c3fd870501d2 0x1f54231845b0086 0x1440487eb001a 0x6c2ae80310eca) (w 0x8340c04017802e 0x170c00887050e8e 0x162c136817702e6 0xb6405c84a50eca)))) (q (q (q (w 0x147c34482f50516 0xf1c0d7876d030a 0x11d424f87eb105e 0x14404800d1066) (w 0x1d1a00dc83311a6 0x127c2f284630046 0x79400540238b66 0xa3408d802301ce)) (q (w 0x6c2011c01b05ea 0xe4173881f0a5a 0x11dc019882f030a 0x202400d80230eca) (w 0x266a00dc00d000a 0x1c140b9874701d2 0x21fc3b289b5094a 0x132c14486e905ea))) (q (q (w 0x1342a28a9700f2 0x64144402385b2 0x6628f82d905ea 0x93c3a3815b0301) (w 0x1c1447b8173006e 0x127c00689b5094a 0x1fac41783c71012 0xb640f580050482)) (q (w 0x11c3bd40318eca 0x23ac4aa87af00ae 0x1a24346868f10b2 0x1d94085810d0062) (w 0x1f54011881f0032 0x90402683c7104e 0x202428f81f7001a 0x663f5882f000a))))) (q (q (q (q (w 0x5e00d80171066 0xb5c43c820502ad 0x1d1c3fd851f01d2 0x342f2846308b6) (w 0x5e00b85b3093e 0xa3200dc8d31065 0x3a417a8247006a 0x20f401287048047)) (q (w 0xc0c0ab82e700f6 0x1d9428f825305ae 0x1fec3a380e90046 0x6c23a845b08c6) (w 0x202400687eb002e 0x16e40134017800a 0x19741be8688804b 0xad42308453094a))) (q (q (w 0x9e1e38475029a 0x3a42a4858b0515 0xc1a018c76d0482 0x1d1c01885e50012) (w 0x6bc34484a5029a 0xacc41783c70072 0x202423a849f0fd6 0x3a401f87048013)) (q (w 0x8443f87fb136a 0xbd441e87650dd2 0xafc3a3830305ce 0x3400480e70036) (w 0x11d43f580170566 0x1a22004c0051012 0x9c252855101ca 0x9e1e38475029a)))) (q (q (q (w 0x1ec03880791405 0x147c09289090102 0x9c3a380e902ae 0x3441387d50032) (w 0x20bc00480170566 0x202441982410fd6 0x159c0124019800a 0x1d1c07b870500ba)) (q (w 0xafc15b82bd0bca 0x20bc27f80190b66 0x1fac00b88270faa 0x240028809093e) (w 0x96c03d821a8033 0xbb40c780d4804b 0x57441e402788ea 0x9c3048859013e))) (q (q (w 0x5dc4da86950d12 0x94382805d0792 0x4c403980230eca 0x1fec074815302ae) (w 0x1f5422d845108be 0x169423a87eb104e 0xafc15b82bd0e8e 0x3400480190036)) (q (w 0x1440480170566 0x2606e80ec800b 0x34002800f1029 0x840598764801f) (w 0x28c00787eb001a 0x160018005102a 0x7c39d400d8352 0x67c006400f8e92)))))) (q (q (q (q (q (w 0x66019800c802f 0x10bc3a880150259 0x204a00dc017001a 0x7e006801b0066) (w 0x51c1a780d10131 0xf7400880b90136 0xa3456c851f0b1e 0x343b6808f0516)) (q (w 0x4600f855d002e 0x4400d80650225 0x6e40b64011801a 0xcc3fc4017801a) (w 0x5b404880170037 0x5e0028011001a 0x143b68171000d 0x4aa008c011002e))) (q (q (w 0x10ac03a8009002a 0x1afc39685968013 0x1400c81af0072 0x32a00ac01108ea) (w 0x201c2f289a501ee 0x249c231873b0032 0x1f7c3b681710eb2 0x14008849f0b2a)) (q (w 0x3400485b3002a 0x3a401f86fc802f 0x2a3c4d2800f02ee 0x1d644938019100e) (w 0x443ef876d02e2 0x5c0068015000a 0x6a004c00d0012 0x143b68171000e)))) (q (q (q (w 0x4ca003c00d0012 0x7400380110012 0xb40064007800e 0x1c3f7843b007a) (w 0x24008849f0b2a 0x440048013000a 0x160028293000a 0x8f4231810f0051)) (q (w 0x140c94007800a 0x3600281a68013 0x78a007c005036d 0x140a14011800a) (w 0x5600282688027 0x8c200bc00504ed 0x1406f4019800a 0x76002810e8037))) (q (q (w 0x200fc00501e1 0x140694001800a 0x8e002806a8043 0xaa012c0050179) (w 0x140e44027800a 0x7e00f8098800b 0x4e00b80130131 0x3e00a800f0131)) (q (w 0x3401280270025 0x340118700802b 0x8e00a87fd002f 0x1c010c0210a3d) (w 0x1e0118015004a 0x1e00380150fe1 0xa5c006802f0511 0x1e00380018002))))) (q (q (w 0x2400ac01b003d 0x25400e80250042 0x5e003801707f2 0x2440b8015010d) (w 0x9401380210022 0x60008007002e 0x2c00c845b0ff5 0x1e00088151066)) (q (w 0x260068a03001d 0x24501801300b1 0x2054003857f001a 0x12000c0030002) (w 0x10146 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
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
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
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
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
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
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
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
  have u110 := (R u46 Z2329 46)
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u115 (R u91 Z3040 91) 115) 121)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2668260 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4125,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1103 85),(R (R Z2141 u44 44) u58 58),Z3372⟩,⟨Z290,(R (R Z1338 u92 92) u122 122),Z2395,Z3724⟩,⟨Z513,(R u96 Z1647 96),Z2667,Z3913⟩,⟨(R u21 (R u1 Z836 1) 21),(R u46 (R u37 Z1907 37) 46),(R u57 Z2926 57),Z4011⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4146,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1156 85),(R (R Z2220 u75 75) u123 123),Z3512⟩,⟨Z378,(R u85 Z1475 85),(R u46 Z2437 46),Z3782⟩,⟨(R Z587 u44 44),Z1712,(R u37 (R u21 Z2720 21) 37),Z3934⟩,⟨Z927,(R u37 Z1970 37),(R (R Z3103 u92 92) u123 123),Z4037⟩⟩,⟨⟨(R u65 Z115 65),Z1214,(R Z2274 u100 100),Z3608⟩,⟨Z469,Z1520,(R Z2565 u58 58),Z3859⟩,⟨Z657,Z1770,Z2794,Z3955⟩,⟨Z989,Z2019,(R (R Z3207 u110 110) u122 122),Z4084⟩⟩,⟨⟨Z172,(R u57 Z1242 57),(R u46 Z2344 46),Z3665⟩,⟨Z492,Z1545,(R u115 Z2639 115),Z3881⟩,⟨Z748,(R Z1843 u44 44),(R Z2880 u64 64),Z3976⟩,⟨(R u21 Z1045 21),(R u57 Z2067 57),(R u96 Z3309 96),(R Z4105 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4130,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1107 85),(R (R Z2168 u110 110) u122 122),Z3399⟩,⟨Z300,(R (R (R u91 (R Z1390 u75 75) 91) u92 92) u123 123),(R u63 Z2401 63),Z3758⟩,⟨Z521,(R u96 (R Z1656 u80 80) 96),(R u115 Z2678 115),Z3918⟩,⟨Z883,(R u101 Z1932 101),(R u121 Z2940 121),Z4021⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4157,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1167 85),Z2252,Z3524⟩,⟨(R Z403 u80 80),(R u85 Z1487 85),Z2478,Z3823⟩,⟨(R (R (R Z614 u75 75) u80 80) u92 92),Z1727,(R u101 (R u85 Z2746 85) 101),Z3938⟩,⟨(R Z932 u81 81),(R u101 Z1985 101),(R u63 (R u57 Z3117 57) 63),Z4041⟩⟩,⟨⟨(R u65 Z127 65),Z1218,(R u101 Z2317 101),Z3620⟩,⟨Z473,(R u96 Z1530 96),Z2577,Z3863⟩,⟨Z671,(R u115 Z1808 115),Z2802,Z3959⟩,⟨Z1012,Z2029,(R (R u63 (R Z3232 u59 59) 63) u64 64),Z4088⟩⟩,⟨⟨Z179,(R u121 Z1271 121),(R u46 Z2349 46),Z3680⟩,⟨Z498,(R u63 Z1569 63),(R (R u115 Z2645 115) u123 123),Z3885⟩,⟨(R (R Z772 u75 75) u80 80),(R u37 (R Z1888 u5 5) 37),(R Z2884 u64 64),Z3981⟩,⟨(R u85 Z1060 85),(R u57 Z2080 57),Z3318,(R Z4110 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4136,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1111 85),(R (R Z2193 u44 44) u59 59),Z3432⟩,⟨Z332,(R u28 Z1408 28),Z2415,Z3762⟩,⟨Z565,(R u37 (R u1 Z1666 1) 37),Z2686,Z3923⟩,⟨Z904,(R u101 Z1938 101),(R u121 Z2944 121),Z4025⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4163,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1171 85),Z2259,Z3563⟩,⟨(R u1 Z408 1),Z1496,(R (R Z2487 u80 80) u110 110),Z3828⟩,⟨Z618,Z1735,Z2766,Z3944⟩,⟨(R (R Z962 u27 27) u51 51),(R u101 Z1996 101),(R Z3155 u127 127),Z4046⟩⟩,⟨⟨Z150,(R u96 Z1222 96),(R u46 Z2332 46),Z3645⟩,⟨Z478,(R u96 Z1537 96),(R Z2589 u122 122),Z3873⟩,⟨(R (R Z719 u80 80) u110 110),(R Z1813 u100 100),(R u63 Z2815 63),Z3967⟩,⟨Z1027,Z2045,Z3301,Z4095⟩⟩,⟨⟨(R Z190 u100 100),(R u28 Z1291 28),(R u63 Z2385 63),Z3712⟩,⟨Z502,(R u96 Z1582 96),Z2659,Z3897⟩,⟨Z779,(R u101 Z1892 101),Z2907,(R Z3993 u100 100)⟩,⟨(R u85 Z1068 85),(R u121 Z2102 121),Z3323,Z4115⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4142,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1133 21),Z2201,Z3475⟩,⟨(R Z349 u69 69),(R (R u28 (R Z1416 u27 27) 28) u32 32),(R Z2429 u127 127),Z3775⟩,⟨(R u28 Z573 28),(R u101 (R u65 Z1692 65) 101),Z2700,Z3929⟩,⟨Z923,(R u37 Z1960 37),Z3095,Z4030⟩⟩,⟨⟨(R u1 Z99 1),Z1195,Z2268,Z3569⟩,⟨(R u65 Z441 65),Z1510,Z2541,Z3833⟩,⟨Z645,(R Z1760 u100 100),Z2771,Z3950⟩,⟨(R u115 (R u91 Z971 91) 115),(R u101 Z2000 101),(R u46 Z3178 46),(R Z4080 u100 100)⟩⟩,⟨⟨Z158,Z1227,(R u46 Z2340 46),Z3656⟩,⟨Z486,(R u96 Z1541 96),(R u115 Z2624 115),Z3877⟩,⟨Z724,(R Z1839 u44 44),(R u115 Z2851 115),Z3971⟩,⟨Z1038,Z2057,(R u96 Z3305 96),Z4099⟩⟩,⟨⟨Z285,(R Z1313 u58 58),(R u63 Z2390 63),Z3718⟩,⟨Z506,(R u91 Z1596 91),Z2663,(R Z3906 u100 100)⟩,⟨Z790,(R u101 Z1898 101),Z2911,Z4001⟩,⟨(R u21 Z1077 21),Z2117,Z3330,Z4120⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4127,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u85 Z1104 85),(R (R Z2164 u110 110) u122 122),Z3385⟩,⟨Z291,(R (R Z1340 u92 92) u122 122),(R u63 Z2398 63),Z3742⟩,⟨Z516,(R u96 (R (R Z1653 u80 80) u92 92) 96),(R u115 Z2674 115),Z3914⟩,⟨(R u21 (R u1 Z842 1) 21),(R u46 (R u37 Z1910 37) 46),(R u57 Z2927 57),Z4013⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4154,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1157 85),(R (R Z2221 u75 75) u123 123),Z3514⟩,⟨Z379,(R u85 Z1478 85),(R u46 Z2439 46),Z3783⟩,⟨Z606,Z1723,(R u101 (R u85 Z2736 85) 101),Z3935⟩,⟨Z928,(R u37 Z1971 37),Z3105,(R Z4038 u100 100)⟩⟩,⟨⟨(R u65 Z117 65),Z1215,(R Z2275 u100 100),Z3610⟩,⟨Z470,(R Z1524 u32 32),(R Z2567 u58 58),Z3860⟩,⟨(R Z668 u69 69),Z1774,Z2796,Z3956⟩,⟨(R u28 Z1000 28),Z2023,(R (R Z3209 u110 110) u122 122),Z4085⟩⟩,⟨⟨Z173,(R u57 Z1245 57),(R u46 Z2345 46),Z3666⟩,⟨Z495,Z1546,(R (R u115 Z2641 115) u123 123),Z3882⟩,⟨Z749,(R Z1844 u44 44),(R Z2881 u64 64),Z3977⟩,⟨(R u21 Z1049 21),(R u57 Z2070 57),(R u96 Z3310 96),(R Z4106 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4131,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1108 85),(R (R Z2169 u110 110) u122 122),Z3412⟩,⟨(R Z323 u5 5),(R (R (R u91 (R Z1391 u75 75) 91) u92 92) u123 123),(R u63 Z2402 63),Z3759⟩,⟨Z525,(R u96 (R (R Z1657 u80 80) u92 92) 96),(R u115 Z2680 115),Z3919⟩,⟨Z898,(R u101 Z1934 101),(R u121 Z2941 121),(R Z4022 u100 100)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4158,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1168 85),Z2253,Z3525⟩,⟨(R Z404 u80 80),(R u85 Z1488 85),(R (R Z2483 u80 80) u110 110),Z3824⟩,⟨(R (R Z615 u75 75) u92 92),Z1728,Z2753,Z3940⟩,⟨(R Z933 u81 81),(R u101 Z1986 101),(R u63 (R u57 Z3118 57) 63),Z4042⟩⟩,⟨⟨(R u65 Z130 65),(R u96 Z1219 96),(R u101 Z2322 101),Z3635⟩,⟨Z474,Z1532,Z2580,Z3864⟩,⟨(R u46 Z684 46),Z1809,Z2803,Z3961⟩,⟨Z1018,Z2030,(R (R u63 (R Z3233 u59 59) 63) u64 64),Z4092⟩⟩,⟨⟨Z181,(R u121 (R u91 Z1274 91) 121),(R u46 Z2353 46),Z3689⟩,⟨Z499,(R u63 Z1573 63),(R (R u115 Z2646 115) u123 123),Z3886⟩,⟨(R (R Z773 u75 75) u80 80),(R u101 Z1889 101),(R Z2885 u64 64),Z3983⟩,⟨(R u85 Z1062 85),(R u121 Z2093 121),Z3319,(R Z4111 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4137,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1112 85),(R (R Z2194 u44 44) u59 59),Z3439⟩,⟨Z334,(R u28 Z1409 28),Z2417,Z3763⟩,⟨Z566,(R u37 (R u1 Z1672 1) 37),Z2688,Z3926⟩,⟨Z920,(R u101 Z1941 101),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4026⟩⟩,⟨⟨⟨Z88,Z4165,Z88,Z88⟩,Z1180,Z2261,Z3564⟩,⟨(R u1 Z417 1),Z1500,Z2488,Z3829⟩,⟨Z621,Z1755,Z2767,Z3947⟩,⟨(R u91 Z967 91),(R u101 Z1997 101),Z3158,Z4047⟩⟩,⟨⟨Z151,(R u96 Z1223 96),(R u46 Z2333 46),Z3652⟩,⟨Z479,(R u96 Z1538 96),(R Z2591 u122 122),Z3874⟩,⟨(R (R Z720 u80 80) u110 110),Z1822,(R Z2829 u51 51),Z3968⟩,⟨Z1031,Z2051,Z3302,Z4096⟩⟩,⟨⟨Z247,(R u28 Z1299 28),Z2387,Z3713⟩,⟨Z503,(R u96 (R u91 Z1584 91) 96),Z2660,Z3900⟩,⟨Z781,(R u101 Z1894 101),Z2908,Z3995⟩,⟨(R u85 Z1073 85),(R u121 Z2106 121),Z3325,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4143,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1141 21),Z2207,Z3491⟩,⟨(R Z352 u69 69),Z1447,(R Z2432 u127 127),Z3776⟩,⟨(R u28 Z577 28),(R u101 (R u65 Z1698 65) 101),(R u37 (R u21 Z2710 21) 37),Z3930⟩,⟨Z924,(R u37 Z1961 37),(R (R (R Z3100 u92 92) u122 122) u123 123),Z4031⟩⟩,⟨⟨(R u1 Z100 1),Z1201,(R Z2270 u100 100),Z3570⟩,⟨(R Z455 u75 75),Z1517,Z2547,Z3835⟩,⟨Z647,(R Z1761 u100 100),Z2778,Z3951⟩,⟨(R u115 Z972 115),Z2011,(R (R Z3180 u58 58) u64 64),Z4081⟩⟩,⟨⟨Z159,(R u96 Z1228 96),(R u46 Z2341 46),Z3658⟩,⟨Z488,(R u96 Z1542 96),(R u115 Z2627 115),Z3878⟩,⟨Z730,(R Z1840 u44 44),(R Z2856 u127 127),Z3972⟩,⟨(R Z1039 u92 92),(R Z2058 u100 100),(R u96 Z3306 96),Z4100⟩⟩,⟨⟨Z287,Z1322,Z2391,Z3719⟩,⟨Z507,(R u96 Z1634 96),Z2664,Z3907⟩,⟨Z792,(R u101 Z1901 101),(R u57 Z2923 57),Z4005⟩,⟨(R u21 Z1078 21),(R u46 Z2122 46),Z3331,Z4121⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4128,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1105 85),(R (R Z2166 u110 110) u122 122),Z3388⟩,⟨Z293,(R u91 Z1378 91),(R u63 Z2399 63),Z3746⟩,⟨Z517,(R u96 (R Z1654 u92 92) 96),(R u115 Z2675 115),Z3915⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1911 37),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4017⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4155,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1159 85),(R (R Z2222 u75 75) u123 123),Z3515⟩,⟨Z391,(R u85 Z1481 85),(R (R Z2460 u44 44) u64 64),Z3816⟩,⟨(R (R (R Z612 u75 75) u80 80) u92 92),Z1724,(R u101 (R u85 Z2742 85) 101),Z3936⟩,⟨Z929,(R u37 Z1974 37),(R u63 (R u57 Z3106 57) 63),Z4039⟩⟩,⟨⟨(R u65 Z118 65),(R u96 Z1216 96),Z2276,Z3611⟩,⟨Z471,(R u96 Z1527 96),Z2573,Z3861⟩,⟨(R Z669 u69 69),(R Z1788 u51 51),Z2797,Z3957⟩,⟨(R u28 Z1006 28),Z2025,(R (R Z3210 u110 110) u122 122),Z4086⟩⟩,⟨⟨Z175,(R u121 (R u91 Z1265 91) 121),(R u46 Z2346 46),Z3668⟩,⟨Z496,Z1551,(R (R u115 Z2642 115) u123 123),Z3883⟩,⟨Z764,(R u37 Z1873 37),Z2882,Z3978⟩,⟨(R u21 Z1053 21),(R u57 Z2074 57),(R Z3311 u127 127),(R Z4108 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4133,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1109 85),Z2170,Z3424⟩,⟨(R Z326 u5 5),(R (R (R u91 (R Z1392 u75 75) 91) u92 92) u123 123),Z2409,Z3760⟩,⟨Z530,(R u96 (R (R Z1658 u80 80) u92 92) 96),(R u115 Z2682 115),Z3920⟩,⟨Z901,(R u101 Z1935 101),(R u121 Z2942 121),Z4023⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4159,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1169 85),Z2255,Z3546⟩,⟨(R Z405 u80 80),(R u85 Z1490 85),(R (R Z2484 u80 80) u110 110),Z3826⟩,⟨(R (R (R Z616 u75 75) u80 80) u92 92),Z1729,Z2764,Z3941⟩,⟨(R Z934 u81 81),(R u101 Z1988 101),(R u121 Z3137 121),Z4044⟩⟩,⟨⟨(R Z139 u75 75),Z1220,(R Z2325 u110 110),Z3637⟩,⟨Z475,Z1533,Z2586,Z3866⟩,⟨(R u46 Z687 46),(R u115 Z1810 115),Z2806,Z3963⟩,⟨Z1022,Z2031,(R (R u63 (R Z3234 u59 59) 63) u64 64),Z4093⟩⟩,⟨⟨Z184,(R u121 (R u91 Z1277 91) 121),(R u46 Z2354 46),Z3707⟩,⟨Z500,(R (R Z1574 u27 27) u32 32),Z2647,Z3895⟩,⟨(R (R Z775 u75 75) u80 80),(R u101 Z1890 101),Z2887,Z3989⟩,⟨(R u85 Z1064 85),(R u121 Z2096 121),Z3321,(R Z4112 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4138,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z1128,(R (R Z2195 u44 44) u59 59),Z3449⟩,⟨Z335,(R u28 Z1410 28),Z2421,Z3764⟩,⟨(R u28 Z568 28),(R u37 (R u1 Z1677 1) 37),Z2691,Z3927⟩,⟨Z921,Z1958,Z3052,Z4028⟩⟩,⟨⟨(R u1 Z90 1),Z1182,Z2262,Z3566⟩,⟨(R u1 Z421 1),Z1506,(R Z2511 u51 51),Z3830⟩,⟨Z622,Z1756,Z2768,Z3948⟩,⟨(R u115 Z969 115),(R u101 Z1998 101),(R u46 Z3166 46),Z4048⟩⟩,⟨⟨Z156,(R u96 Z1225 96),(R u46 Z2335 46),Z3653⟩,⟨Z480,(R u96 Z1539 96),(R Z2592 u122 122),Z3875⟩,⟨(R (R Z721 u80 80) u110 110),Z1824,(R u115 Z2839 115),(R Z3969 u100 100)⟩,⟨(R Z1036 u92 92),Z2052,(R u96 Z3303 96),Z4097⟩⟩,⟨⟨(R Z271 u5 5),(R u28 Z1302 28),(R u63 Z2388 63),Z3715⟩,⟨Z504,(R u96 (R u91 Z1585 91) 96),Z2661,Z3901⟩,⟨Z784,(R u101 Z1895 101),Z2909,Z3997⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u121 Z2109 121),Z3327,Z4118⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4144,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1144 21),(R Z2217 u123 123),Z3505⟩,⟨Z353,(R u21 Z1449 21),(R Z2434 u127 127),Z3778⟩,⟨(R u28 Z579 28),(R u101 (R u65 Z1703 65) 101),(R u37 (R u21 Z2716 21) 37),Z3931⟩,⟨Z925,(R u37 Z1962 37),(R (R (R Z3101 u92 92) u122 122) u123 123),Z4032⟩⟩,⟨⟨(R u1 Z101 1),(R Z1203 u32 32),(R Z2271 u100 100),Z3582⟩,⟨Z459,Z1518,(R Z2562 u58 58),Z3854⟩,⟨Z648,(R Z1762 u100 100),Z2790,Z3952⟩,⟨(R u115 (R u91 Z980 91) 115),Z2016,(R (R Z3205 u110 110) u122 122),Z4082⟩⟩,⟨⟨Z160,Z1231,(R u46 Z2342 46),Z3661⟩,⟨Z489,Z1543,(R u115 Z2630 115),Z3879⟩,⟨Z741,Z1841,Z2859,Z3973⟩,⟨(R Z1040 u92 92),(R Z2060 u100 100),Z3307,(R Z4103 u100 100)⟩⟩,⟨⟨Z288,(R (R Z1336 u92 92) u122 122),(R u63 Z2392 63),Z3721⟩,⟨Z509,(R u96 Z1636 96),Z2665,Z3908⟩,⟨Z795,(R u101 (R Z1904 u69 69) 101),(R u57 Z2924 57),Z4006⟩,⟨(R u21 Z1080 21),(R u46 Z2124 46),Z3339,Z4122⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4129,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1106 85),(R Z2167 u122 122),Z3392⟩,⟨(R Z296 u69 69),(R (R (R u91 Z1389 91) u92 92) u123 123),Z2400,Z3756⟩,⟨Z519,(R u96 (R (R Z1655 u80 80) u92 92) 96),(R u115 Z2677 115),Z3916⟩,⟨(R u21 (R u1 Z849 1) 21),(R u46 (R u37 Z1913 37) 46),(R u121 Z2939 121),Z4020⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4156,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1166 85),Z2250,Z3521⟩,⟨(R Z400 u80 80),(R u85 Z1482 85),Z2467,Z3820⟩,⟨(R (R Z613 u75 75) u80 80),Z1726,(R u101 (R u85 Z2745 85) 101),Z3937⟩,⟨(R Z930 u81 81),Z1983,(R u57 Z3112 57),Z4040⟩⟩,⟨⟨(R u65 Z126 65),(R u96 Z1217 96),(R u46 (R u37 Z2281 37) 46),Z3613⟩,⟨Z472,(R u96 Z1529 96),Z2574,Z3862⟩,⟨(R Z670 u69 69),(R Z1791 u51 51),Z2800,Z3958⟩,⟨(R u28 Z1007 28),Z2028,(R u63 Z3225 63),Z4087⟩⟩,⟨⟨Z178,(R u121 Z1268 121),(R u46 Z2348 46),Z3670⟩,⟨Z497,Z1553,(R (R u115 Z2644 115) u123 123),Z3884⟩,⟨(R (R Z771 u75 75) u80 80),(R u37 Z1879 37),(R Z2883 u64 64),Z3979⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u57 Z2076 57),Z3317,(R Z4109 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4135,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1110 85),(R (R Z2191 u44 44) u59 59),Z3427⟩,⟨Z331,(R (R u91 (R Z1393 u75 75) 91) u123 123),Z2413,Z3761⟩,⟨(R Z533 u27 27),Z1659,Z2684,Z3922⟩,⟨Z903,(R u101 Z1937 101),(R u121 Z2943 121),Z4024⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4162,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1170 85),Z2256,Z3551⟩,⟨Z406,(R u85 Z1493 85),(R Z2486 u80 80),Z3827⟩,⟨(R (R Z617 u80 80) u92 92),Z1732,Z2765,Z3943⟩,⟨Z936,(R u101 Z1995 101),(R u121 Z3138 121),Z4045⟩⟩,⟨⟨Z141,Z1221,(R u46 Z2330 46),Z3644⟩,⟨Z476,Z1536,(R Z2588 u122 122),Z3868⟩,⟨Z714,(R u115 Z1811 115),(R u63 Z2814 63),Z3964⟩,⟨Z1025,Z2035,(R (R u63 (R Z3236 u59 59) 63) u64 64),Z4094⟩⟩,⟨⟨(R Z189 u100 100),Z1288,Z2382,Z3708⟩,⟨Z501,(R u96 (R u91 Z1580 91) 96),Z2658,Z3896⟩,⟨(R Z776 u75 75),(R u101 Z1891 101),Z2902,Z3990⟩,⟨(R u85 Z1066 85),(R u121 Z2100 121),Z3322,Z4114⟩⟩⟩,⟨⟨⟨⟨Z35,Z4139,Z35,Z35⟩,(R u21 Z1131 21),Z2198,Z3467⟩,⟨Z343,(R u28 Z1414 28),Z2426,Z3773⟩,⟨(R u28 Z571 28),(R u37 (R u1 Z1678 1) 37),(R Z2699 u100 100),(R Z3928 u100 100)⟩,⟨Z922,(R u37 Z1959 37),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),Z4029⟩⟩,⟨⟨(R u1 Z92 1),Z1189,Z2265,Z3568⟩,⟨(R u65 Z437 65),Z1507,(R u121 (R u115 Z2516 115) 121),Z3831⟩,⟨(R Z643 u5 5),Z1758,Z2769,(R Z3949 u100 100)⟩,⟨(R u91 Z970 91),(R u101 Z1999 101),(R u46 Z3168 46),(R Z4079 u100 100)⟩⟩,⟨⟨Z157,(R u96 Z1226 96),(R u46 Z2339 46),Z3654⟩,⟨Z481,(R u96 Z1540 96),(R Z2593 u122 122),Z3876⟩,⟨(R (R Z723 u80 80) u110 110),Z1825,Z2842,Z3970⟩,⟨(R Z1037 u92 92),Z2053,Z3304,Z4098⟩⟩,⟨⟨Z284,Z1305,Z2389,Z3716⟩,⟨Z505,(R u96 Z1587 96),Z2662,Z3905⟩,⟨Z786,(R u101 Z1896 101),Z2910,Z3999⟩,⟨Z1076,Z2112,Z3328,Z4119⟩⟩⟩,⟨⟨⟨⟨Z61,Z4145,Z61,Z61⟩,(R u21 Z1145 21),(R (R Z2219 u75 75) u123 123),Z3509⟩,⟨Z375,(R u21 Z1458 21),Z2435,Z3780⟩,⟨(R u28 Z582 28),(R u101 (R u65 Z1704 65) 101),(R u37 (R u21 Z2719 21) 37),Z3932⟩,⟨Z926,(R u37 Z1969 37),(R (R (R Z3102 u92 92) u122 122) u123 123),Z4036⟩⟩,⟨⟨(R u1 Z103 1),(R u96 Z1213 96),(R Z2273 u100 100),Z3602⟩,⟨Z465,Z1519,(R Z2563 u58 58),Z3858⟩,⟨Z651,Z1765,Z2792,Z3953⟩,⟨(R u115 (R u91 Z982 91) 115),Z2017,(R Z3206 u122 122),Z4083⟩⟩,⟨⟨Z161,Z1235,(R u46 Z2343 46),Z3663⟩,⟨Z491,Z1544,(R u115 Z2636 115),Z3880⟩,⟨Z747,(R Z1842 u44 44),Z2862,Z3975⟩,⟨(R Z1041 u92 92),Z2064,(R u96 Z3308 96),(R Z4104 u100 100)⟩⟩,⟨⟨Z289,(R (R Z1337 u92 92) u122 122),(R u63 Z2394 63),Z3722⟩,⟨Z510,(R u96 Z1641 96),Z2666,Z3909⟩,⟨(R Z798 u32 32),Z1905,(R u57 Z2925 57),Z4009⟩,⟨(R u21 Z1081 21),(R u46 Z2135 46),Z3341,Z4124⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
