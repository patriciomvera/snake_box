import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2079849 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 4161200166) (lf 1974509) (lf 141838207991812)) (node (lf 13892706439) (lf 9445602264933595545776) (lf 3293443) (lf 13892706439)) (node (lf 3394345040695296950284) (lf 1712209) (lf 3394345040695296950284) (lf 3394345040695296950284)) (node (lf 8560081976655523119240) (lf 1576312102422495310) (lf 8560081976655523119240) (lf 8560081976655523119240))) (node (node (lf 13221798021) (lf 101717107875993) (lf 16040714415) (lf 13221798021)) (node (lf 10537312403) (lf 56630687883271) (lf 3277117) (lf 10537312403)) (node (lf 53330676293661) (lf 132506252353737) (lf 53330676293661) (lf 53330676293661)) (node (lf 8707709976289488437388) (lf 53332622934096) (lf 8707709976289488437388) (lf 8707709976289488437388))) (node (node (lf 40133852209157) (lf 12685107357) (lf 1728691) (lf 40133852209157)) (node (lf 118207768879251) (lf 8560262138234951729288) (lf 3342701) (lf 118207768879251)) (node (lf 123705863938201) (lf 9076798002144061571222) (lf 123705863938201) (lf 123705863938201)) (node (lf 62125695688745) (lf 129757942939812) (lf 62125695688745) (lf 62125695688745))) (node (node (lf 92919001325701) (lf 12953575607) (lf 140753462083774) (lf 92919001325701)) (node (lf 17593863946248) (lf 15906480325) (lf 1490998) (lf 17593863946248)) (node (lf 100617059377319) (lf 999920078253867162) (lf 100617059377319) (lf 100617059377319)) (node (lf 132503030833297) (lf 7047274537) (lf 132503030833297) (lf 132503030833297)))) (node (node (node (lf 1089541) (lf 105015777091751) (lf 1941709) (lf 1089541)) (node (lf 7674638256168252833928) (lf 9445602263833815416992) (lf 3211529) (lf 7674638256168252833928)) (node (lf 8117414157133615890572) (lf 62128917192777) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 385069) (lf 15101321431) (lf 385069) (lf 385069))) (node (node (lf 2617434119) (lf 106115288604825) (lf 508967238281003056) (lf 2617434119)) (node (lf 10537312389) (lf 118210990497927) (lf 3342661) (lf 10537312389)) (node (lf 53330676293649) (lf 8855378520966094717072) (lf 53330676293649) (lf 53330676293649)) (node (lf 4228243495) (lf 123710025179345) (lf 4228243495) (lf 4228243495))) (node (node (lf 40134926082057) (lf 12953559213) (lf 2023607) (lf 40134926082057)) (node (lf 100615582834823) (lf 1794253) (lf 3252619) (lf 100615582834823)) (node (lf 160531650748420) (lf 123709622509769) (lf 160531650748420) (lf 160531650748420)) (node (lf 35737416572945) (lf 60480119693350) (lf 35737416572945) (lf 35737416572945))) (node (node (lf 110512261243017) (lf 12819325111) (lf 2105537) (lf 110512261243017)) (node (lf 6789122479188201341064) (lf 5436465223) (lf 131954818023496) (lf 6789122479188201341064)) (node (lf 127005875314855) (lf 1567303803656044572) (lf 127005875314855) (lf 127005875314855)) (node (lf 1466515) (lf 7047028777) (lf 1466515) (lf 1466515)))) (node (node (node (lf 4630585349) (lf 9076653869361651925142) (lf 62129856897103) (lf 4630585349)) (node (lf 14161207443) (lf 112713432342661) (lf 3309861) (lf 14161207443)) (node (lf 999887088542466190) (lf 123709085573321) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 1417261) (lf 1843423) (lf 1417261) (lf 1417261))) (node (node (lf 11208417415) (lf 12819325083) (lf 9445818464107210014896) (lf 11208417415)) (node (lf 47830433718291) (lf 127008023044231) (lf 3260747) (lf 47830433718291)) (node (lf 15100813469) (lf 1761367) (lf 15100813469) (lf 15100813469)) (node (lf 12819243183) (lf 9445746397716005126304) (lf 12819243183) (lf 12819243183))) (node (node (lf 84122371432583) (lf 12684992669) (lf 17248919741) (lf 84122371432583)) (node (lf 118209782145171) (lf 6241787981) (lf 1179664) (lf 118209782145171)) (node (lf 11611185285) (lf 123159866687688) (lf 11611185285) (lf 11611185285)) (node (lf 106114751783081) (lf 9076870068535266394278) (lf 106114751783081) (lf 106114751783081))) (node (node (lf 86321394720901) (lf 1564847) (lf 17248952545) (lf 86321394720901)) (node (lf 7969822190145161560200) (lf 14027448519) (lf 1966192) (lf 7969822190145161560200)) (node (lf 819750800968704134) (lf 15101305037) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 12685090981) (lf 128108608430249) (lf 12685090981) (lf 12685090981)))) (node (node (node (lf 10000343173) (lf 12953526455) (lf 16175194319) (lf 10000343173)) (node (lf 15944596496389) (lf 1630279) (lf 3244331) (lf 15944596496389)) (node (lf 1318945) (lf 132505178579145) (lf 1318945) (lf 1318945)) (node (lf 12685025453) (lf 14967038159) (lf 12685025453) (lf 12685025453))) (node (node (lf 1122313) (lf 35738221912093) (lf 2023635) (lf 1122313)) (node (lf 47832446984211) (lf 468418346611163204) (lf 3211615) (lf 47832446984211)) (node (lf 12953329809) (lf 5839044630) (lf 12953329809) (lf 12953329809)) (node (lf 16040452263) (lf 129757943185604) (lf 16040452263) (lf 16040452263))) (node (node (lf 110511187370119) (lf 1432179320012849198) (lf 15839494332) (lf 110511187370119)) (node (lf 118209782145159) (lf 7315628109) (lf 105563585773596) (lf 118209782145159)) (node (lf 56628540153895) (lf 6376104027) (lf 56628540153895) (lf 56628540153895)) (node (lf 106114751766697) (lf 7584161895) (lf 106114751766697) (lf 106114751766697))) (node (node (lf 918828892453707908) (lf 35738289143840) (lf 3195139) (lf 918828892453707908)) (node (lf 14698373275) (lf 16040714439) (lf 14698373275) (lf 14698373275)) (node (lf 468400752277372964) (lf 1008927827197264028) (lf 468400752277372964) (lf 468400752277372964)) (node (lf 103366039732372) (lf 132506789159081) (lf 103366039732372) (lf 103366039732372))))) (node (node (node (node (lf 1106053) (lf 4161200150) (lf 16175177933) (lf 1106053)) (node (lf 6493974569610265067656) (lf 9445602264933595545760) (lf 3326211) (lf 6493974569610265067656)) (node (lf 3394471143134332141580) (lf 62127843434569) (lf 3394471143134332141580) (lf 3394471143134332141580)) (node (lf 8560118005452542083208) (lf 123710025195735) (lf 8560118005452542083208) (lf 8560118005452542083208))) (node (node (lf 7231862348606289805445) (lf 12953526441) (lf 1080995317645164718) (lf 7231862348606289805445)) (node (lf 86321931657349) (lf 12027736546106405347334) (lf 3277119) (lf 86321931657349)) (node (lf 35736342700049) (lf 123709085524113) (lf 35736342700049) (lf 35736342700049)) (node (lf 1433647) (lf 53332622934048) (lf 1433647) (lf 1433647))) (node (node (lf 22541666230281) (lf 12953559213) (lf 135255098540210) (lf 22541666230281)) (node (lf 10268893319) (lf 8560262142083443769480) (lf 3162479) (lf 10268893319)) (node (lf 123708011454617) (lf 9076770979996205891734) (lf 123708011454617) (lf 123708011454617)) (node (lf 62126769446959) (lf 1892455) (lf 62126769446959) (lf 62126769446959))) (node (node (lf 110511187370117) (lf 12953575607) (lf 135255903944894) (lf 110511187370117)) (node (lf 17593863929864) (lf 15906611405) (lf 1572928) (lf 17593863929864)) (node (lf 96218610196615) (lf 1810525) (lf 96218610196615) (lf 96218610196615)) (node (lf 132504104607913) (lf 7584161865) (lf 132504104607913) (lf 132504104607913)))) (node (node (node (lf 872488965) (lf 105015642742935) (lf 1941677) (lf 872488965)) (node (lf 10134659219) (lf 1613893) (lf 3293453) (lf 10134659219)) (node (lf 12819112087) (lf 53331750363153) (lf 12819112087) (lf 12819112087)) (node (lf 163831125229612) (lf 15101321431) (lf 163831125229612) (lf 163831125229612))) (node (node (lf 4765048839) (lf 864792845495894168) (lf 508967238012370992) (lf 4765048839)) (node (lf 702645114753925252) (lf 127007083520135) (lf 3227975) (lf 702645114753925252)) (node (lf 10805813401) (lf 14698602707) (lf 10805813401) (lf 10805813401)) (node (lf 7449468967) (lf 9445746397716005191888) (lf 7449468967) (lf 7449468967))) (node (node (lf 79790579942186610048679940) (lf 12953559197) (lf 16577781975) (lf 79790579942186610048679940)) (node (lf 118207768879239) (lf 1794255) (lf 3187075) (lf 118207768879239)) (node (lf 11611218085) (lf 123709622509721) (lf 11611218085) (lf 11611218085)) (node (lf 62126769446953) (lf 495453140528185382) (lf 62126769446953) (lf 62126769446953))) (node (node (lf 7379454317793767399558) (lf 1564859) (lf 17248952545) (lf 7379454317793767399558)) (node (lf 7969714099905612644488) (lf 7449747535) (lf 1753174) (lf 7969714099905612644488)) (node (lf 127004935774343) (lf 15101305051) (lf 127004935774343) (lf 127004935774343)) (node (lf 12550856883) (lf 16175145191) (lf 12550856883) (lf 12550856883)))) (node (node (node (lf 2483200005) (lf 9076626847213796245654) (lf 62129856897071) (lf 2483200005)) (node (lf 14161240211) (lf 13490495621) (lf 3211559) (lf 14161240211)) (node (lf 999903581619568790) (lf 114912858284177) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 7315267629) (lf 14967070935) (lf 7315267629) (lf 7315267629))) (node (node (lf 13355901063) (lf 855787295844221082) (lf 8892402629997261095088) (lf 13355901063)) (node (lf 30238247673863) (lf 963883583378350214) (lf 3293515) (lf 30238247673863)) (node (lf 10805780625) (lf 52232641372183) (lf 10805780625) (lf 10805780625)) (node (lf 16040468655) (lf 9445746397715736690848) (lf 16040468655) (lf 16040468655))) (node (node (lf 92918464454791) (lf 1564735) (lf 17181802716) (lf 92918464454791)) (node (lf 12282159239) (lf 7315529805) (lf 1245208) (lf 12282159239)) (node (lf 1417381) (lf 123159866687640) (lf 1417381) (lf 1417381)) (node (lf 106114751783057) (lf 9076843046387410583718) (lf 106114751783057) (lf 106114751783057))) (node (node (lf 95118293082253) (lf 1581121) (lf 17248821441) (lf 95118293082253)) (node (lf 10537361555) (lf 14966989007) (lf 131956831289446) (lf 10537361555)) (node (lf 1035923583082487942) (lf 123709890863261) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 103366442500260) (lf 16175145161) (lf 103366442500260) (lf 103366442500260)))) (node (node (node (lf 11074084997) (lf 12416639145) (lf 16175194287) (lf 11074084997)) (node (lf 1243008891726479364) (lf 56630687899719) (lf 3260715) (lf 1243008891726479364)) (node (lf 18143888220177) (lf 114912724066449) (lf 18143888220177) (lf 18143888220177)) (node (lf 12684992677) (lf 1827031) (lf 12684992677) (lf 12684992677))) (node (node (lf 22541666164743) (lf 1423171021246398492) (lf 2023603) (lf 22541666164743)) (node (lf 47832446984199) (lf 468414498119122952) (lf 3277151) (lf 47832446984199)) (node (lf 15100813457) (lf 122609976533143) (lf 15100813457) (lf 15100813457)) (node (lf 16040583343) (lf 129757943185572) (lf 16040583343) (lf 16040583343))) (node (node (lf 110512261111943) (lf 106115691405495) (lf 140753999085790) (lf 110512261111943)) (node (lf 1253401) (lf 14027432133) (lf 1277980) (lf 1253401)) (node (lf 56628540137479) (lf 6376087579) (lf 56628540137479) (lf 56628540137479)) (node (lf 97318390276241) (lf 62129454243913) (lf 97318390276241) (lf 97318390276241))) (node (node (lf 9731956871) (lf 35738289045536) (lf 3227907) (lf 9731956871)) (node (lf 981886983818403986) (lf 16040845519) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 468400752277372936) (lf 1826911) (lf 468400752277372936) (lf 468400752277372936)) (node (lf 103366442385556) (lf 1080992019110232232) (lf 103366442385556) (lf 103366442385556))))) (node (node (node (node (lf 1204359) (lf 3691298838) (lf 16175177933) (lf 1204359)) (node (lf 7674638256168252850316) (lf 9445602264933595480224) (lf 3350935) (lf 7674638256168252850316)) (node (lf 6936696433977169445004) (lf 62128917192783) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 8560118009301034123400) (lf 15101321435) (lf 8560118009301034123400) (lf 8560118009301034123400))) (node (node (lf 1543577607) (lf 12953526425) (lf 1974385) (lf 1543577607)) (node (lf 10537345173) (lf 127007486189767) (lf 3178821) (lf 10537345173)) (node (lf 53328528744465) (lf 132506252353681) (lf 53328528744465) (lf 53328528744465)) (node (lf 3288719399) (lf 53332622835744) (lf 3288719399) (lf 3288719399))) (node (node (lf 40133852274697) (lf 12953559197) (lf 2023655) (lf 40133852274697)) (node (lf 12282175639) (lf 181425459019852) (lf 3260783) (lf 12282175639)) (node (lf 123708011454609) (lf 9076798002144061472918) (lf 123708011454609) (lf 123708011454609)) (node (lf 35737416605737) (lf 61029808136231) (lf 35737416605737) (lf 35737416605737))) (node (node (lf 92919001391241) (lf 12953575599) (lf 2105585) (lf 92919001391241)) (node (lf 88520954929301) (lf 15906480269) (lf 1638472) (lf 88520954929301)) (node (lf 127005338443943) (lf 53332555816989) (lf 127005338443943) (lf 127005338443943)) (node (lf 1499315) (lf 7584161833) (lf 1499315) (lf 1499315)))) (node (node (node (lf 1409359877) (lf 7010591510958326464662) (lf 15906480301) (lf 1409359877)) (node (lf 10403094675) (lf 178125984538628) (lf 3277077) (lf 10403094675)) (node (lf 14966595735) (lf 62127843385361) (lf 14966595735) (lf 14966595735)) (node (lf 1532077) (lf 15101321423) (lf 1532077) (lf 1532077))) (node (node (lf 13355786375) (lf 4228358203) (lf 508966138500743216) (lf 13355786375)) (node (lf 1237015) (lf 127008023109831) (lf 3195211) (lf 1237015)) (node (lf 10805813393) (lf 14430134419) (lf 10805813393) (lf 10805813393)) (node (lf 7449600047) (lf 8302034753247350751392) (lf 7449600047) (lf 7449600047))) (node (node (lf 79791760533807327459983364) (lf 1548461) (lf 16577781943) (lf 79791760533807327459983364)) (node (lf 118209782161559) (lf 14631420108) (lf 3219847) (lf 118209782161559)) (node (lf 11342749829) (lf 119311441666201) (lf 11342749829) (lf 11342749829)) (node (lf 62125695639569) (lf 128108608413863) (lf 62125695639569) (lf 62125695639569))) (node (node (lf 7379454317793767399556) (lf 12819292335) (lf 17248952513) (lf 7379454317793767399556)) (node (lf 7969822190145161576596) (lf 6375989319) (lf 1835104) (lf 7969822190145161576596)) (node (lf 127005875364007) (lf 123709890977949) (lf 127005875364007) (lf 127005875364007)) (node (lf 12282388627) (lf 15638257865) (lf 12282388627) (lf 12282388627)))) (node (node (node (lf 4630814725) (lf 9076653869361651826838) (lf 1648378493358686254) (lf 4630814725)) (node (lf 1220629) (lf 13758931077) (lf 3309863) (lf 1220629)) (node (lf 999903581619568782) (lf 123709085573265) (lf 999903581619568782) (lf 999903581619568782)) (node (lf 4094009381) (lf 14967070935) (lf 4094009381) (lf 4094009381))) (node (node (lf 13356032135) (lf 1548349) (lf 9445818464107209818288) (lf 13356032135)) (node (lf 47830433718279) (lf 1035941177416278150) (lf 3342667) (lf 47830433718279)) (node (lf 12953329817) (lf 6308945990) (lf 12953329817) (lf 12953329817)) (node (lf 12819226791) (lf 9445746396616225063072) (lf 12819226791) (lf 12819226791))) (node (node (lf 110510650499207) (lf 35738356244535) (lf 17181802684) (lf 110510650499207)) (node (lf 14429642887) (lf 6241755205) (lf 131951596797976) (lf 14429642887)) (node (lf 1351813) (lf 119311374549144) (lf 1351813) (lf 1351813)) (node (lf 132504104607919) (lf 9076870067985174806694) (lf 132504104607919) (lf 132504104607919))) (node (node (lf 112710479126669) (lf 35738356162593) (lf 3162371) (lf 112710479126669)) (node (lf 12550643867) (lf 16040730831) (lf 12550643867) (lf 12550643867)) (node (lf 1035927981531652230) (lf 15101304989) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 103366442500244) (lf 16175145129) (lf 103366442500244) (lf 103366442500244)))) (node (node (node (lf 11074183301) (lf 12416639129) (lf 16040911055) (lf 11074183301)) (node (lf 86321931657363) (lf 56629748359175) (lf 3309867) (lf 86321931657363)) (node (lf 35736342732825) (lf 132506252353741) (lf 35736342732825) (lf 35736342732825)) (node (lf 15906349229) (lf 1827023) (lf 15906349229) (lf 15906349229))) (node (node (lf 40133852209159) (lf 12953559227) (lf 1859795) (lf 40133852209159)) (node (lf 10268893331) (lf 468418346611163144) (lf 3318163) (lf 10268893331)) (node (lf 15101075617) (lf 9076798002144061571270) (lf 15101075617) (lf 15101075617)) (node (lf 16040452239) (lf 127558517031076) (lf 16040452239) (lf 16040452239))) (node (node (lf 84122371432581) (lf 12953575611) (lf 140753999085758) (lf 84122371432581)) (node (lf 17593863946260) (lf 14027432077) (lf 1376296) (lf 17593863946260)) (node (lf 10847144907794660253702) (lf 14967087323) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 106114751766673) (lf 62129454243881) (lf 106114751766673) (lf 106114751766673))) (node (node (lf 11745239183) (lf 35738154827808) (lf 3252619) (lf 11745239183)) (node (lf 1286173) (lf 16040714383) (lf 1286173) (lf 1286173)) (node (lf 468400752277356552) (lf 53332690034775) (lf 468400752277356552) (lf 468400752277356552)) (node (lf 1499191) (lf 1941613) (lf 1499191) (lf 1499191))))) (node (node (node (node (lf 9798992004) (lf 34088551759894) (lf 16175177901) (lf 9798992004)) (node (lf 7674638256168252850312) (lf 9445602264933327044768) (lf 3178761) (lf 7674638256168252850312)) (node (lf 8117414157133615939732) (lf 62128917192781) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 8560118009301034107016) (lf 15101321435) (lf 8560118009301034107016) (lf 8560118009301034107016))) (node (node (lf 4764803079) (lf 12416524441) (lf 508967238281003088) (lf 4764803079)) (node (lf 10268876933) (lf 127008023060679) (lf 3293509) (lf 10268876933)) (node (lf 53330676293657) (lf 8855446076609906966728) (lf 53330676293657) (lf 53330676293657)) (node (lf 4228259887) (lf 53332488618016) (lf 4228259887) (lf 4228259887))) (node (node (lf 40134926016521) (lf 1581245) (lf 2023639) (lf 40134926016521)) (node (lf 14429659287) (lf 1695949) (lf 3285391) (lf 14429659287)) (node (lf 1351717) (lf 9076798001593970114710) (lf 1351717) (lf 1351717)) (node (lf 62126769446957) (lf 60480119693382) (lf 62126769446957) (lf 62126769446957))) (node (node (lf 110511187435657) (lf 1581247) (lf 2105569) (lf 110511187435657)) (node (lf 119307280507029) (lf 8707854109071898083468) (lf 126457259802696) (lf 119307280507029)) (node (lf 100616656707719) (lf 53332555702301) (lf 100616656707719) (lf 100616656707719)) (node (lf 1532083) (lf 62129453998121) (lf 1532083) (lf 1532083)))) (node (node (node (lf 2483101701) (lf 9076653869361651925158) (lf 1957999) (lf 2483101701)) (node (lf 14161191059) (lf 13758963909) (lf 3178789) (lf 14161191059)) (node (lf 12819062935) (lf 62128917192721) (lf 12819062935) (lf 12819062935)) (node (lf 12483674284) (lf 15101321423) (lf 12483674284) (lf 12483674284))) (node (node (lf 11208351879) (lf 12819341499) (lf 9445818464107210014928) (lf 11208351879)) (node (lf 30238247673875) (lf 118211393151111) (lf 3244363) (lf 30238247673875)) (node (lf 12953329821) (lf 119861130453138) (lf 12953329821) (lf 12953329821)) (node (lf 11879702695) (lf 9445746397716005191840) (lf 11879702695) (lf 11879702695))) (node (node (lf 79791760605864921497911300) (lf 1548445) (lf 16577650871) (lf 79791760605864921497911300)) (node (lf 12282159251) (lf 5436448837) (lf 85771570872336) (lf 12282159251)) (node (lf 1384613) (lf 123709622395033) (lf 1384613) (lf 1384613)) (node (lf 62126769446929) (lf 9076870068535266394310) (lf 62126769446929) (lf 62126769446929))) (node (node (lf 9887797121270329483268) (lf 1564855) (lf 17248821441) (lf 9887797121270329483268)) (node (lf 7969822190145161576584) (lf 7449862223) (lf 1884262) (lf 7969822190145161576584)) (node (lf 127005875298439) (lf 14832853149) (lf 127005875298439) (lf 127005875298439)) (node (lf 12550824083) (lf 15638257833) (lf 12550824083) (lf 12550824083)))) (node (node (node (lf 9463472261) (lf 9076653868811560468630) (lf 16175194343) (lf 9463472261)) (node (lf 15944596496403) (lf 112163609419908) (lf 3195179) (lf 15944596496403)) (node (lf 999903581619536014) (lf 123709085556937) (lf 999903581619536014) (lf 999903581619536014)) (node (lf 7315365933) (lf 1827035) (lf 7315365933) (lf 7315365933))) (node (node (lf 7305658333200028598407) (lf 35738222026781) (lf 9445818463007429755056) (lf 7305658333200028598407)) (node (lf 47832447000599) (lf 1646665) (lf 3277149) (lf 47832447000599)) (node (lf 15100813465) (lf 6308945942) (lf 15100813465) (lf 15100813465)) (node (lf 11745419407) (lf 1892579) (lf 11745419407) (lf 11745419407))) (node (node (lf 92919001325703) (lf 35738356211759) (lf 17181671612) (lf 92919001325703)) (node (lf 14429905047) (lf 7315497029) (lf 100066027552796) (lf 14429905047)) (node (lf 1368103) (lf 123159866572952) (lf 1368103) (lf 1368103)) (node (lf 132503030849681) (lf 1908841) (lf 132503030849681) (lf 132503030849681))) (node (node (lf 112710479093893) (lf 35738289143856) (lf 3187075) (lf 112710479093893)) (node (lf 14698127515) (lf 14966972615) (lf 14698127515) (lf 14698127515)) (node (lf 1384489) (lf 14832738461) (lf 1384489) (lf 1384489)) (node (lf 101167016476820) (lf 15638012073) (lf 101167016476820) (lf 101167016476820)))) (node (node (node (lf 13221666949) (lf 106115288719529) (lf 16040911023) (lf 13221666949)) (node (lf 10268876947) (lf 56630687948871) (lf 3326251) (lf 10268876947)) (node (lf 53328528777241) (lf 123709085556881) (lf 53328528777241) (lf 53328528777241)) (node (lf 15906218125) (lf 1843297) (lf 15906218125) (lf 15906218125))) (node (node (lf 22541666164741) (lf 1548475) (lf 1859763) (lf 22541666164741)) (node (lf 100615582834835) (lf 468418346611146760) (lf 3260781) (lf 100615582834835)) (node (lf 88521223381137) (lf 8191327264458147414166) (lf 88521223381137) (lf 88521223381137)) (node (lf 1450033) (lf 129757540286628) (lf 1450033) (lf 1450033))) (node (node (lf 110510650499205) (lf 106115691372719) (lf 140753998954686) (lf 110510650499205)) (node (lf 13745371906056) (lf 14832738501) (lf 131952670539816) (lf 13745371906056)) (node (lf 10847144912193109417990) (lf 14698569883) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 132504104607917) (lf 7047274569) (lf 132504104607917) (lf 132504104607917))) (node (node (lf 13892722831) (lf 7121298999747529801888) (lf 3260675) (lf 13892722831)) (node (lf 2213753419977885646860) (lf 8781650092566125265038) (lf 2213753419977885646860) (lf 2213753419977885646860)) (node (lf 8560118009301034123428) (lf 53332690001999) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 34638307581975) (lf 200118431744044) (lf 34638307581975) (lf 34638307581975))))))
set_option maxRecDepth 65536 in
private def p2079849 : Prog := (q (q (q (q (q (q (q (q (q (w 0x85227ac29b0669 0x842106c20d0876 0x5340fd421583ca 0x9940c744f78152) (w 0xe6419e425d84ba 0x2dc06e44f9888e 0x13f621c845a89f7 0xcfe19f84390689)) (q (w 0x3ba1a2c40109e1 0x11a422b44ff826e 0x12b626684ac8a03 0x140225fc4c7097d) (w 0xd3c2724501848e 0xf64215450389da 0x112413782108a0b 0x142615383d28a0f))) (q (q (w 0x7d2285c46708ad 0x7640c7443b8876 0xd8c1fe84588a1b 0x127425e84b28a1f) (w 0x7d2288c18b058a 0x78c140451383d2 0x145e15480068a2b 0xa1a28cc24708ad)) (q (w 0x147609a851b84ce 0x127e0c58485093d 0x83228fc4490421 0xa02290c26102ce) (w 0x148e123814b04ba 0x9ea292c24f08ad 0x4ac075452784a6 0x14ae05284da8a53)))) (q (q (q (w 0xb0616082db0585 0xcfa134c269031d 0xdc41d5452d8716 0x14c622482128a5f) (w 0xeca24ec49d0315 0x1492299c1370722 0x9340c7452586ea 0xdbc1b04535847e)) (q (w 0x10241dc453781ee 0x7be0f784428a73 0x9061208251031d 0x110a128c4850905) (w 0xc241d3448383d6 0x14ee18083a6890b 0x11ee23e847b0001 0x110a23ec04301c1))) (q (q (w 0x7940f9453d8656 0x126624c818a8a7f 0x63a257c4af0589 0x66c0fa4541847a) (w 0x150e20583ba8337 0x1366093811f09b1 0x11d623b84750001 0x118a23bc0b70671)) (q (w 0x2cc0704545872e 0x152602080e28a8f 0x12e22a5c0f7020d 0x12b61c082c5095a) (w 0x5ea25cc2430a81 0x5ea2a0c04907ce 0x102c12e454d8092 0x153e12384550506))))) (q (q (q (q (w 0x21a2a8c30d0579 0xe4422f455380fa 0x155e1db83d08aab 0x29c078801b03ed) (w 0x15660ea82868037 0xed61b883170769 0x66077801901d9 0x85207ac0f50465)) (q (w 0xc40b8455b8892 0x1152105c1b50416 0xa6c19c455d8802 0x158621f81f28abf) (w 0x203cc2e500f1 0x11c15f425184a2 0xb960b78212857f 0x7da134c26d04d1))) (q (q (w 0x6e4107456382aa 0x1124136845d0acb 0x8540da821284db 0x113410a456783ca) (w 0x66e0cd81f68ad3 0x8522b5c40f08c5 0x156a2b6c44904d2 0x1fc17f455b84c6)) (q (w 0x794136853485ff 0x1400180aa84db 0x79406285068157 0x90c0ef8288818b) (w 0x63c135845e83bf 0x156e10c855a8513 0x1482062c21d0189 0x1204000452181a6)))) (q (q (q (w 0x11e623c80008903 0x62a000c47f0001 0x126c0c5447f892e 0x125e25882c48317) (w 0xb1224dc4b30589 0x132c26142c5896a 0x11e626684788963 0x12aa23fc4cd08fd)) (q (w 0x131c26244ab8992 0x626380008967 0x125a0c5c4c70315 0x12f42454497898e) (w 0x129e25e84a68917 0x126a240c4bd0901 0x87c290449b897a 0x12f61118522896b))) (q (q (w 0x147a261c4690a9d 0x73c13d44c584d2 0xe6c133845e898f 0x49c24244c9888e) (w 0x7600e81f2890b 0x7760ee81d3031d 0xb12265c0af08f5 0x1a162c305060e)) (q (w 0x26407144cd8142 0xe9c287842c8a43 0x3d60f380f48a1f 0x9f20eec28503ba) (w 0xcac29b45238396 0x2bc1014395872a 0x35c13082108a6f 0x84622781e50432)))))) (q (q (q (q (q (w 0x14fa2a7c44708bd 0xe6c231456f8432 0x62c2504571881e 0x11a426445738476) (w 0x6000848c8aeb 0x115a246c23904f9 0x25c240457785c6 0x15ee234845e8af3)) (q (w 0x382265c0b30995 0x111c231457d8092 0x160623484548aff 0x7ec0fc81e50455) (w 0x79410c81f48b07 0x161e232845a8b0b 0x117a2c4c26f08bd 0x81a2c5c46d04c6))) (q (q (w 0x26a0d2c1a7034a 0xbbc1e340018002 0x91c29f409b85da 0x35c10b41a78432) (w 0x163602482bc85db 0x151a2c7c021000d 0xd741bc45478076 0x101e20384548b23)) (q (w 0x119422b4593849a 0x165e23285928b2b 0x9622c5c4490b15 0x9a422f42598946) (w 0x1182251c4650b26 0x6ec144459984ce 0x166e2c9854f08b6 0x101e0c78535080d)))) (q (q (q (w 0x9721c0c3590701 0xa9c19f45938b26 0x7600e81f48b3b 0x116c2cfc1bb0845) (w 0xcb400345a18a9e 0x6960d2827a8b47 0x81204dc09b0749 0x126424084cb02b6)) (q (w 0xba41e34499893a 0x21204dc09b05d6 0xcf200bc087002e 0xcec15942e98726) (w 0xeca159c03305ee 0x3c2175c38f0622 0x114a031c063014e 0x113417242f78802))) (q (q (w 0xcee18483a485cb 0x3ba1c7c05d01e1 0x14409983c78186 0x169612e82828997) (w 0x1cc04445a783be 0x16a61db83ba8113 0x158a2b2c1bb0ac9 0x73c21545ab8152)) (q (w 0x16be09380dc8b5b 0x45a2d8c41b08c1 0x114a2d9c461037a 0xa941e745b588ca) (w 0x11822dbc445083a 0xaea2dcc419071a 0xe4423042bb87d2 0x10641ce84608b77))))) (q (q (q (q (w 0x102c12484548b7b 0x16fe1ba850a8493 0x1706099806501d1 0xce19e80330681) (w 0x167e22d859f08bd 0xec22e1c467075d 0x11cc28c45c58722 0xdcc09883ac8b8f)) (q (w 0xce1958032875b 0x15722e4c1cb0855 0x11942cd45cb849e 0x131e09484c68b37) (w 0x85a2e6c05901dd 0x10042da45cf889e 0x17460f281f68b6b 0x7de0a7809f03ed))) (q (q (w 0x174e224826f042d 0x3d22eac21b03e9 0x3d60c7824104d6 0x1a0f0c1e103ae) (w 0x168a2ebc09f014e 0x112c19f83410562 0x53c0f381f28683 0x14360e8850c8b47)) (q (w 0xf3a2ecc44d041d 0x113424143cf888a 0xbfe18982fe8907 0x3ea189c46f0991) (w 0x119c2aa40fb8462 0x13ca21cc4390463 0x63a264c3df07c6 0x115c229819d045e)))) (q (q (q (w 0x111c19582e889e7 0x14a6061852885d3 0x108a07dc0fb0221 0x147a088c1bd05fa) (w 0x47406e41bd8a4e 0x147e0b6855685fb 0x1172293c1530a85 0x11622abc417088a)) (q (w 0x9f41b183fd046a 0xc3c09483a7085a 0xb8414b430f839e 0x12e412e855885c3) (w 0x147a0efc5a703be 0x49c13e451f889a 0x8601082968ab3 0x92214bc2530a9d))) (q (q (w 0x11942ab424988d2 0x155e23285ca8a9f 0x12f20fbc22703ed 0x112425144bd88d2) (w 0x168622385a08947 0x164a0efc46d03bd 0x4bc0ee459388da 0x1ac001806c83bb)) (q (w 0x1ae0f481f68007 0x772036c4470b35 0x52c0d341dd8496 0x7de04c857883d3) (w 0x82125c46708b5 0x2c419c402185be 0x15e6224858885bf 0x8122c4c22d0401))))))) (q (q (q (q (q (q (w 0x6ac20a459b8172 0xe3e053838e8357 0x306060809f01d9 0x118a2d3c0b70409) (w 0xdcc1d845cb883e 0x87c106431d863a 0x7942ea421f84c2 0x15e623385788bab)) (q (w 0x121a24bc497096d 0x13e027848788ea 0x10ba25bc3090855 0xcfa2edc4050632) (w 0x9621a0c341056a 0x86c29f418b8316 0xdfc1be84ae84b3 0x29c10e85628bbb))) (q (q (w 0x178613484628bbf 0xa8a1e8c3eb07a1 0x5ea151c4af0956 0x22c078417b82b2) (w 0xa6c15c44ab81de 0x28c04e8006895f 0x13204ec13f01d6 0x2ec19c404d890e)) (q (w 0x49c13d40bb8542 0x112413785548543 0x1556024817c890f 0x9da288c4130a21) (w 0x2d412845e38396 0x86c10a45e58162 0x10ac0c98426842b 0xebc19183548327)))) (q (q (q (w 0x11fc24943238762 0x144294415d82ba 0x124e1c8857888ff 0x5ca294c46708bd) (w 0x9bc08b802f036e 0x135a0dbc1310ba6 0xe440db44d78ba6 0x15e60ab85d2836f)) (q (w 0x10b20afc18902bd 0x9c422e4189839e 0x15b22f3c445083e 0x874298456d843a) (w 0x17a60b783d28a63 0xda298c1e50a61 0xedc1e7403780f6 0x12321e7c3eb082e))) (q (q (w 0xbc0b941c5838a 0x1124131857a805f 0x15ee05c8338891b 0x11141db841707a1) (w 0x17ae0ac83ca87a3 0xee2248c4a70921 0x2e410143b987d6 0x129e0e5842c8173)) (q (w 0x12721dcc3b70771 0x9bc2ec45ed84ae 0xa0c11e850c8bdf 0xa0e133846f050e) (w 0x7440ec84b90b49 0x1432237c51b050f 0x7ec0fa84bd03ce 0xa1c28e44bd848e))))) (q (q (q (q (w 0x8a61148469026a 0x11ba143c5930a29 0x11a4143446f88d2 0x9c42d84287848e) (w 0x45a28ac5350a1b 0x206061808101f6 0x45a061c123099d 0x111413584610222)) (q (w 0x16ca07dc289031e 0x9c42e5428984e2 0x9ac0c7451b888a 0x11822c9c2710a3b) (w 0xa2407d45a5881e 0x4ac09984ce81f7 0x119428a85948513 0x9660a78258899f))) (q (q (w 0x115421b81b30a69 0x101620283190bb6 0x1a21fc43f0775 0x145602b806100d6) (w 0x63a2cac30d0b59 0x104c215425b84b6 0x95c0e1827a8827 0x8cc0b0818e8b5b)) (q (w 0x96a10fc25d043e 0xb4415c425b84be 0xb461bd856a84bf 0xbda2b5c1110229) (w 0x150c0c745b188e2 0x6bc29a85a30ac2 0x7ea2a1c183030e 0x150a2b0c0a50482)))) (q (q (q (w 0x7c1704543829e 0x118a170c3bd0776 0x15c00344218842 0x1ac1fa854300c2) (w 0x1074222824a80c3 0x45c088846280d7 0x168e0d781748a87 0x16ce18081bf0855)) (q (w 0x9722e5c2550bd9 0xbec22f42498492 0x49423e445d88ba 0x11f608c84fa824b) (w 0x14e2143c223050d 0x75c2a94539851e 0x154e1f585a883af 0x147a01dc03b01c1))) (q (q (w 0x1044288451f883e 0xc6c03a82e68a23 0x1d6204828f06ee 0x8cc049835f065d) (w 0x177a049c1eb0906 0x88c25e428f83ca 0x1b61cd806c85cf 0x17820bdc3e102f5)) (q (w 0x88c141431b8892 0x18611380608507 0x1616580050101 0xb32040c26b080d) (w 0x153a135c3170622 0x20623285e70102 0xbfa188c57708a9 0x8ca17fc39d083a)))))) (q (q (q (q (q (w 0xf740bc431781f2 0x44e07b8112865f 0x85c1ea82b30635 0x147c0b6841f07da) (w 0x11241db8093031e 0x9c421042b384d2 0xd74230431b873a 0x101421883790362)) (q (w 0x155c17b840107e6 0x11942ae85350836 0x17602e80ea86bf 0x79428f85350565) (w 0x10ba075c3b70a4e 0x157419085350836 0xace200846506be 0x9f40df853b086d))) (q (q (w 0x13a41ec84e686bf 0x106e02484e4880b 0xaac0698055006d 0x98c22e405582de) (w 0x107e0b6818e84c7 0xb3203fc07f022d 0x63a210c36b06e2 0xdd426d41b18362)) (q (w 0x8dc11c849c885f 0x120e09382788863 0x42403880f3000d 0x2d401d4071820e) (w 0x2d618f82cc8077 0x492083c44904c5 0x9c42794125816e 0x12761ce850c84c7)))) (q (q (q (w 0x101225ec1590b4d 0x112427044058992 0x1ae1c6806a8993 0xb321c6c0b701c1) (w 0x1472273c4530812 0xe9a24ec5bd093a 0x47c27d436786ce 0x14760b785d8874f)) (q (w 0x9f413c81c70b95 0x38c00580fe8a77 0xc1c1b340ff8132 0xda624b836886cf) (w 0xfea01fc03f0a41 0x51c1df83c1076e 0x10b40be828b07fa 0xadc0e68047057e))) (q (q (w 0xdf41b283a2808f 0xe8c1b282c4839b 0x16b421842bf874a 0x14ea162c49b0a76) (w 0x11a42cc43c18862 0x10b6131846087f7 0x12c244857b08f1 0x2ec15c82bd0022)) (q (w 0xa6c23b40118536 0xd8c11a835e8097 0xae620085b50aba 0x98e23382630871) (w 0x47417e81f70781 0xce40ff83ca86bf 0x7dc2a4848083ff 0x6040f8818483ef))))) (q (q (q (q (w 0x8c62228230830b 0x1682218c1290749 0x8d413e443988ce 0xc8427881cf08ae) (w 0x11842d8832888c3 0xb2416584e309a2 0x4f409d82c986d6 0xdac1d583af0232)) (q (w 0x3dc1318360827b 0x13c2194c36b04c7 0xd8627283e305ee 0x46408d832309a1) (w 0x124c270411b89a6 0x6cc1fb8184875f 0x10c26e842d0372 0xdac22b85350072))) (q (q (w 0xeba021c13b09a2 0xb22021c043071a 0x46c02183b10646 0x4f426984db06aa) (w 0x13ac1b585c70652 0x46e14b82788087 0x46e08d823508ad 0x46e08d851909c5)) (q (w 0x46c08e831309c5 0xca402184d309b6 0x109c278404386d6 0x10b426783fd081e) (w 0x4f41a7836108a6 0x10c09b83b10602 0x114272404386d6 0x107c1ea404589a2)))) (q (q (q (w 0x10f41ea411b876e 0x92a0c2c44b067a 0x89426141b3888e 0x4f2112c1430373) (w 0xf6c257424b8706 0x38400680dc852f 0xb260ad85a6801b 0xc8e22383890a51)) (q (w 0xd61e7803507a1 0x10a023c30d008d 0x13041ff4043870e 0x10042a94329893e) (w 0x97e16a825e86c3 0x11620d9c3890365 0xf2a16ac3770812 0x174a0adc15b053a))) (q (q (w 0x31c296429d81ae 0xe6c1a3436b8696 0xe1e25984ba8707 0x4f2082c0730209) (w 0x57c0a4413d88ce 0x11d4240848f092a 0xa400980b70162 0x15340be80e301c2)) (q (w 0x4e0e583e70092 0x2fc014c0c9000d 0x2e605c800082bf 0xcfa0bec1cb065d) (w 0x155217cc2f905f6 0xb3c14642fb87d2 0xb3e1c58340851b 0xad2085c10b0765)))))))) (q (q (q (q (q (q (q (w 0x11ea019c2e90066 0x118a01ec041007a 0x13f427c40418ad6 0x117215ac2f505e2) (w 0x92623484470492 0x161a178c3890871 0x10641cc832f888e 0x7b406882128683)) (q (w 0x6ec22d41ed889e 0x17421c5c45f09e6 0xe362b6809f02a6 0x6640d843b1843a) (w 0xaac2f44199845e 0x9a404941b1889a 0xedc2268217045e 0x244196818d03ca))) (q (q (w 0x8bc10481f48123 0x8fc049418d83ca 0x242049c32d076e 0x110c0478093031a) (w 0x24622683b703ca 0xedc0f2808f0885 0x6740fc408f889a 0x63a049c1530776)) (q (w 0x24404780930a3e 0x1a047c1e5076e 0xef400f82e10362 0x7941db81530126) (w 0x12415d4091811e 0x113415885e88093 0x163c11f81f88127 0x1a00fc007003e)))) (q (q (q (w 0x63c00f83bd02aa 0x11341e9816d0122 0x3ac049808f03ca 0x14f4166401f876e) (w 0x5541de82950123 0x23c0f2844d000e 0x7c15683b70126 0xcb4221401f81d6)) (q (w 0x7941db844d000e 0x1034048408f8562 0xa2c1df82ed04d2 0x7941db844d0092) (w 0x55415683cd0532 0xa3c26a83ed09d2 0x7c1f783eb09be 0x7b4003408f811e))) (q (q (w 0xa32048c28f043a 0x540ca81490922 0x12413b82fb0b1a 0x173c27182530396) (w 0x7940f680d10432 0x129425881aa8127 0x1634214828d0606 0xa2c1df83fd0a9a)) (q (w 0xedc1e181cb0092 0x138a004c1550012 0x1c0aa8009034e 0x137427284d30126) (w 0xf5c158808f0122 0xf3414c83ef07da 0x9842ec4009803e 0xce2047c1e50432))))) (q (q (q (q (w 0x5414684a90bca 0x72c02482fb0b1a 0x5404784e2802b 0x56275829909a6) (w 0xa3c10e815f0425 0x113426e84e5002a 0xfbc1f683d703ca 0x13c4004801f079a)) (q (w 0x7e2004c01f07d6 0x46a00ac153049a 0x8f425c80498aca 0x113410c85850336) (w 0x15ba047c00903ca 0x24612d84b902a6 0x242049c0c905c9 0x79410c851d0aca))) (q (q (w 0xedc226816f07aa 0x159c04840c98012 0x24610c844d0ad2 0x8f425c82430091) (w 0x2440458007003a 0x113410c808f0192 0x1a004c00903ca 0x794147821d0126)) (q (w 0x7940cd84c48093 0x2462bc8540811f 0x37a049c3b10091 0x1c2064c0ad0836) (w 0x13b4069824f06ea 0x47409384d109b6 0x13ac00980470232 0x32404a84e509e2)))) (q (q (q (w 0x4e27184dd09a6 0xf5c1e1804901ae 0x7c1f783eb07da 0x2fc00940478012) (w 0xf5c1e1804701a2 0x7c1f783eb07da 0x72c04840138012 0x79426984e509e2)) (q (w 0x24a023c4dd09c6 0x2400980470026 0x7c1f683eb07de 0x4e01383388013) (w 0x7e01f803b08f5 0x10041dc802106c1 0x3401580b88043 0x2dc23b84fb040e))) (q (q (w 0xae2348106804f 0xad2023c3850279 0xc5405a40498732 0x24e1f982b28123) (w 0x692038c12d00e1 0x119c1c540b584ae 0x96c10740b98712 0xa4c1de40c98432)) (q (w 0xfb428440df87da 0xb3a075c44b076e 0x4dc00c80ef005a 0x66063836b0696) (w 0xb61cb812b0225 0x102083c34d0b39 0xe5c22f404181ee 0x4e012801281ef)))))) (q (q (q (q (q (w 0x944012c5dd057d 0x1732089c00108f6 0x10aa065c0cb069a 0x27208dc3a105a2) (w 0xd3419f82a900ce 0x176051805c80cf 0x10ca01ec03d0bb9 0x67c03c409d8806)) (q (w 0x28e165859e80f3 0xb7419382f30009 0x1ec02880870106 0x11c17582cc800b) (w 0x16cc1614051876a 0x4ae222845e8107 0xf1a09ec4710a5d 0x2f4003405980b2))) (q (q (w 0x28a02cc059017b 0x32c00340a38726 0x1a060c0630182 0x156a065c0d901a2) (w 0x8640ef858b021a 0x8417b40d189e2 0xdcc1b682cc8043 0xdbc1bb82cc81b3)) (q (w 0x136c05484cc821b 0x54e1be83368293 0xbfa05ec0bd01d9 0xe3c05e4155854a) (w 0x45205ec1330996 0x41208ac07d04e2 0x41608a80f50482 0x15ca050c0a101e6)))) (q (q (q (w 0xd7416640f38b12 0x5760ae8204822b 0x6cc024810b05f1 0x30a085c38905e2) (w 0x5640be40c3823a 0x1fe1ce807e82bf 0xce16583930065 0x5b603584210a01)) (q (w 0x17120b7c1590409 0x3f4217813b08ce 0xea4131809082fb 0x5f607e842f02fa) (w 0x10bc0be83910b85 0x37209dc0fd0276 0xedc06f417d89b2 0x119c1a4810a81bf))) (q (q (w 0x82c231410b8646 0x16dc20e83f1030a 0x112c19e843d067e 0x4c418e4185854e) (w 0x6360f383168263 0x8c20cac1590401 0x5b4277419b84a6 0x1ac21080b882db)) (q (w 0x25423e40b98896 0x67611182e708de 0x1c045808d043d 0x17540f484b5003a) (w 0x236123822303ca 0x13840ce822909a5 0x3b2046c4eb011a 0x16942f540ed8bae))))) (q (q (q (q (w 0xa020cec19504a6 0x3c20cfc46d03aa 0x1ec2eb40f1814a 0x6960e0841280f7) (w 0x92089c0970225 0xfc05885e5003e 0x44c17e401f86ce 0xfc01d8367003e)) (q (w 0xdfc14f8334803f 0xee23585b8804b 0xeaa01fc30b0861 0xc0c21341a784d6) (w 0x119c02381a68357 0xb320d3c3490712 0x6cc0858371083a 0x4f416641a7834e))) (q (q (w 0x92c19083890682 0x92c0d384730692 0x137209ec4730692 0x5b405b808d02de) (w 0x142046c13d09d6 0x11cc269834f0286 0xf6c2a84051811a 0xa1c278408d8536)) (q (w 0x5142688045011a 0x5b425e84dd0506 0x139411284d309d6 0x142a022c57500a2) (w 0x8d4028c06b0842 0xa6c2f5408d84ee 0x10dc20783eb09de 0x13442388325086a)))) (q (q (q (w 0x72c0e484f1068a 0x11427183e9037e 0xe4414d819c827b 0xfa40cd84ef08ce) (w 0x8d402884ee8287 0x4f40a18277032a 0x23209ec04509c6 0x23602284e30336)) (q (w 0x3ea0a1c4710ab9 0x119c1c884550816 0x8d4056814301f7 0x23427782770abe) (w 0x16ea0a2c04509c6 0x94c0ff840f08ce 0x13bc14d814502db 0x11c4010408d811a))) (q (q (w 0xf7c1f184ef09e2 0x10842734021856e 0x21a035c04300d6 0x14542e0809100f6) (w 0x89c27881cf09a2 0x2b4269804300c2 0x13bc14d855f08ee 0x46404681bf00d6)) (q (w 0x138c09e84dd0042 0x1aa021c467008a 0x4dc07d406188ce 0x8d405684d30286) (w 0x5b413c855f08ee 0x10c03084ef0536 0x8602284e30042 0x1372002c1330009))))))) (q (q (q (q (q (q (w 0xb2c1bc404384b2 0xc340c4406b858e 0x21e0c384dc80f7 0x91c28082e30b01) (w 0x2460a784dc811b 0xd0a04fc09f0a25 0x22407a40fb8a2e 0x162044c1d703c2)) (q (w 0x15c26e405980c6 0x18e09a81b880af 0x13a09ac18309b9 0x37407180af0166) (w 0xaf412f803c809f 0xcec24283e30666 0xf60588309024e 0x79410781610481))) (q (q (w 0x31426940af8436 0x85403e802e8163 0x135c1c8826f022e 0x4640f281fd0186) (w 0xbe058811d0892 0xbe01781e5036d 0x794017821b0a0d 0xbe058812709da)) (q (w 0x86c05784f7000d 0xb3203ec26f0892 0x11ac01d813101ee 0x5442c1403b8722) (w 0x2a418d80f50482 0xeb2057c0db04e6 0xc01140b386aa 0x2a4059831f05b6)))) (q (q (q (w 0x17c268400380ee 0x7c400182910046 0xb3406c80770212 0x104054807d015e) (w 0x34c06780070076 0x13b41c8844901ae 0x36c0918127005e 0x16ac13781190162)) (q (w 0x79406980cf000e 0x2c408e84db005e 0x93c2df40038012 0xe4c1cc82cc8047) (w 0xee1fc84dc805f 0x17e22380c70705 0x28a02ec13f00b9 0x111c0194077888e))) (q (q (w 0x1f61cc81848067 0x322051c265033d 0xd3406040a983ca 0x2c61ee81a4815f) (w 0x412020c3970081 0x76426e40b3825a 0x3260ed84dc8183 0x1372069c14b09b9)) (q (w 0x78c26e40d783a2 0x3761fa84dc81b3 0x1372082c3f709b9 0x88c26e410987e2) (w 0x19603284dc822f 0x1372034c06909b9 0x16c26e405380a6 0x4c60a684dc80b7))))) (q (q (q (q (w 0x137209ec22109b9 0x58426e413f8436 0x5160b184dc8287 0x13720a5c16509b9) (w 0x5a426e414d82d6 0x5460b384dc829f 0x13720b0c22709b9 0x60426e416382fe)) (q (w 0x59e0bb817082cb 0x8aa0b4c17702e5 0xc04044416b82ee 0x3f414480650022) (w 0x5b60da81668113 0xa020b7c151000d 0x10440d54171822e 0x12ac01480ee82e7))) (q (q (w 0xa402b80068053 0x39422080fa8053 0x27c0fd81f3014e 0x21c2d1813480af) (w 0x8340a1818e813f 0x3be262826903d6 0x58a07dc0910ba1 0x2a20bbc20f0332)) (q (w 0x2a612184b90286 0xf220bfc0d304b9 0x1141d7418182b2 0x3240d0404589c6) (w 0xeea039c0d300e6 0x14fa0c1c40b01a6 0x2fc1c640d381a6 0x58400d8028817f)))) (q (q (q (w 0x29c0b7401b83ca 0x58405f808f0a62 0x23e12f83688053 0x29e09f824d01a5) (w 0x740fa808b000d 0x83c0a1853502a2 0x79405380ef04d2 0x22e2708449027e)) (q (w 0x1382069c26d0085 0x4fc06940ef818a 0x12da0a8c4e101a7 0x111c12982750ae2) (w 0x164c064800482df 0x3a42a180a50bae 0xc3c26880650266 0x31c278840502c2))) (q (q (w 0x1442002c4470736 0x9f41be819704aa 0x1ec2ca84c705ae 0xa5c09481cf007e) (w 0xc2400284eb0022 0x101427284ef09e2 0x13b427180db0116 0x64c16c8328800b)) (q (w 0x95c231840f084e 0x461bd825304aa 0xa640b9825f0959 0x2b422c833f07fa) (w 0x442418203046a 0xd8c1848331088e 0x49c19d835906f6 0x2d41af808e8023)))))) (q (q (q (q (q (w 0xf405d829b004a 0xcec1ac801109d6 0x13bc2788485024e 0x22c20284e509a6) (w 0x13b4271800506ae 0x39c072801a800b 0x4f407d8029017e 0x119406e82b88023)) (q (w 0xa603680048037 0x484268808909b5 0x44270801b0252 0xa427580db07be) (w 0xa627284ef000a 0xa426981270035 0x1627684e3000a 0x119c17880490a65))) (q (q (w 0x5c03c401b8696 0x30c0df8455010a 0x9e413b85350232 0x94c08881bb05ea) (w 0xbc419181b30a4a 0x11040fc401788ce 0x6415780ec8053 0x5841b58137018e)) (q (w 0x134a00cc0050696 0x142718019002e 0x7dc0e183c0802f 0x14dc0ad811d0852) (w 0x103c21783fd09c2 0x142c22a80d304a6 0x13c423383230366 0x5c11a801b09a6)))) (q (q (q (w 0x138c2728405000a 0x840a8401789de 0x139400b84eb08ce 0x11ac2434017800a) (w 0x1b400b401989c2 0x13ac01080188037 0x1400b84e50036 0x23412482cc800b)) (q (w 0x30406b80f4802f 0x66133812f04fe 0x18c1ab8033002d 0x5e0028313000a) (w 0x6e22480a90085 0x134c00d804b09c1 0x5c27284ef09d6 0x14ca002c00500c6))) (q (q (w 0xb3200bc04704d6 0xb6099802d00fe 0x14d2019c40b00e5 0x21c02b8135035e) (w 0xd3403481050122 0x50c29a403d82c2 0x9a4065820f003a 0x79409f80a7098a)) (q (w 0xc6c166401d888e 0x1d4019839501ea 0x2ba019c447049e 0x1201ec161007a) (w 0x3c201fc06d0216 0x50c12040478282 0x414048804302ee 0x27a021c13f03ca))))) (q (q (q (q (w 0x5842b08135028a 0x1124021404980d2 0xc3c01984d08087 0x13bc27883d9000a) (w 0x1ba019c4e309da 0x156407f8103038e 0xd1a025c12106ce 0xaa406a80ab0052)) (q (w 0x13c00581008053 0x26424c400b81c6 0x8e411b800b012e 0x16b41e0848b0096) (w 0xd941d1835b0242 0xd9c187809b058a 0xf6415b803d09a6 0x74270812109e2))) (q (q (w 0x136c2778447000a 0xfc27184ed0066 0x44024400b80da 0x4600281050122) (w 0xa641e2808302c9 0xe42cd82df02ae 0x13ec00680e10002 0x4141ec80b70176)) (q (w 0x10c270401d8122 0x49c07e801d0067 0x13b4008835309a6 0x2c27584e3000a) (w 0x11a008c4ef09e2 0x761a7806902c2 0x8d41fe843f03f1 0x5940df827d0852)))) (q (q (q (w 0x166c16f8157078a 0x38404a80010072 0x2dc04884fb001a 0x134201cc3d90176) (w 0x7426981230276 0xf401c8032807b 0x134c07e84f1020a 0x138c0028011003a)) (q (w 0x46277800b09d6 0x3ba00ec1210399 0x941b3801d058a 0x13ac27184ed0242) (w 0x136c27784f10016 0x16427f40338022 0x584019834f026e 0x34a019c00500d2))) (q (q (w 0x2542b1403988ce 0xc4067817d000e 0x9bc283820f015a 0x138422481e5027e) (w 0xd9c012801d058a 0x13c426d84e3023a 0xd7c12b8202804b 0x1382018c0b70176)) (q (w 0x9427680310072 0x4426d803309a6 0x13ac27784e309e2 0x2e00280930016) (w 0x92403b83110599 0x62008c24708d2 0x2a00cc245022e 0x3408940118022))))))))) (q (q (q (q (q (q (w 0x136c08f83a706ce 0x13ac05b82c90032 0x13c427784ed0022 0x114005806309a6) (w 0x6c005827309c2 0x16c0ba40118016 0xec051808702c6 0x3640b8817f01b2)) (q (w 0x1094068811708da 0x140058011048e 0x1c09880de800b 0xb340c7832b03de) (w 0xedc08485390306 0x2e075814b029a 0xba403e82c10599 0xa9c0848069069a))) (q (q (w 0xedc2db800a8023 0x17ba005c109088a 0x6e0f2813f029e 0x53402980d5006d) (w 0xdfc1d240258562 0x741b382c5060a 0x140c00b401d8242 0x3a200bc02109ca)) (q (w 0x31c09980250bae 0x58418784d100ca 0x1400884e507c6 0xe02008c4ed09e2) (w 0x109c1778415070e 0x143c22c81c307fa 0xd8c1bd851b0a6a 0xc241f184850676)))) (q (q (q (w 0xcc427880050786 0x13b400884d3024e 0x4400584e48023 0x15d4271400b800a) (w 0x2f2005c00b0023 0x572010c1610a56 0x4c05a8255038e 0x49c07080270a1e)) (q (w 0x93c01084d3016e 0x7418784db09a2 0x13941a8830907c6 0x4e27584ed09e2) (w 0x146c228818d031d 0xb342c9839701ee 0x14e42db83bb0a4e 0x4c08483b70122))) (q (q (w 0x6c27084450786 0x117a005c00b000a 0x140413380190b22 0x2c2718469011a) (w 0x12005c005088a 0x14040800b00c2 0x2e03a82cc800b 0x87400180cd0379)) (q (w 0x110400a401383ca 0x3d416682ad00be 0x14d4052839505aa 0x6625f83fe802b) (w 0xb4c0cb823b0942 0x15fc20785050852 0x148c13d8253045a 0xb3200dc1cb07ca))))) (q (q (q (q (w 0xbc00d40218a96 0xa200dc0fd00ea 0x6a40b48179028e 0xe6c0c5829d0346) (w 0x139400d84db038a 0x134428784ef0612 0xc3c11a822d0012 0xc009852304f6)) (q (w 0x138422383e503ca 0x1427881cb09da 0xc10884e28007 0xe270849309c2) (w 0x150c184810709c9 0x9ec11a82530a1e 0x31c1cd84470a46 0xf9418784d10266))) (q (q (w 0x4e00284f10396 0x13bc0ac80b101e5 0x164c2f180150322 0xb4184816f04e2) (w 0x93c03382d509ca 0x31c009812109b6 0xf94187839b09a2 0x13b400284f10006)) (q (w 0x65c18383288027 0x118c20784290b92 0xe6c129825504ae 0x134c093855904f6) (w 0xc22383e50026 0x1427881cb09da 0x60427740118022 0xf940d980b9081e)))) (q (q (q (w 0x44002800309e2 0x129c16b85dc8007 0x11ec18484f5052e 0x5ec2cd800f009a) (w 0x72c0ac80bb02be 0x43c02e400f87ca 0xe7405080b3000e 0x1c41b1810d0236)) (q (w 0xadc184835108fe 0x14ac0e5828909a2 0x111400e84db049e 0x314270800f09de) (w 0x18c27183e5061e 0xc27584ed01b6 0x82003c00509e2 0x1c2728155021a))) (q (q (w 0x93c16a800f09de 0x7414484db0a56 0xc3c26880c509c2 0x138c06d84ed09d6) (w 0x13c41f2800300c6 0x642144007800a 0x15cc11d81ad0942 0xc6c005400f845a)) (q (w 0x104007819101ea 0xa8412983c3025a 0x7c26d830f09a2 0xc24272830709d6) (w 0xc2ac82350a1e 0x1c269812707ca 0x13b427880050396 0x52408680708017)))))) (q (q (q (q (w 0x2c277805502aa 0x136c287830909ca 0xc3c00f823509a2 0x13ac0e581270ab2) (w 0xc00384d309da 0x112400284f107ca 0x23408a8500801f 0x3c271848d0056)) (q (w 0xc1418382a2801f 0x10ec28782df0016 0x3411a80950002 0x16bc0b585470afa) (w 0x72c0938559003a 0x138405b815304e6 0xf9400384d3001e 0x13ac276800509e2))) (q (q (w 0x4ac21140018006 0x164403581d307f6 0x99c09c81dd050a 0x11a40468501048e) (w 0x494268800109c6 0x13b4275800f09c2 0x14001800709a6 0x1382003c4930003)) (q (w 0xc2758007002e 0x1e0008467073e 0x13bc22e80310991 0x94c28580510842) (w 0x474291827b046a 0x1c269802309b6 0x72c233800309d6 0x142788001008a)))) (q (q (q (w 0xf4401a816c8003 0x138425180008007 0x103c0c040078736 0xe6c0028001065e) (w 0xb32003c4ef000e 0x79c119831101f2 0x101c29a8593093a 0x4232850d0b2e)) (q (w 0x139404980008017 0x13ac005837b09ea 0x2003c4ef000e 0x13ba003c0070102) (w 0x1400383e10012 0xb3418c809c8013 0xc0b381af0a8a 0x105c22283d70012))) (w 0xf3c152803507a2 0x13bc1f484e50002 0x2800707c2 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2079849 : (runProg 5 (evenMask 217) (s2079849,get4 s2079849 0) p2079849).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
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
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  intro h15 h28 h44 h58 h60 h64 h79 h81 h106 h127 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u62 := (R u60 (R u58 (R u57 Z2947 57) 58) 60)
  have u50 := (R u60 (R u58 (R u57 Z2948 57) 58) 60)
  have u42 := (R u60 (R u58 (R u57 Z2949 57) 58) 60)
  have u26 := (R u60 (R u58 (R u57 Z2950 57) 58) 60)
  have u124 := (R u60 Z3052 60)
  have u63 := (R u127 Z3211 127)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3995 u42 42) u106 106)
  have u90 := (R (R (R Z4039 u26 26) u42 42) u106 106)
  have u33 := (R (R Z4081 u42 42) u106 106)
  have u97 := (R (R Z4082 u42 42) u106 106)
  have u114 := (R (R (R Z4116 u42 42) u50 50) u106 106)
  have u53 := (R (R Z4118 u42 42) u106 106)
  have u117 := (R (R Z4119 u42 42) u106 106)
  have u126 := (R (R (R Z4122 u42 42) u62 62) u106 106)
  have u125 := (R u127 (R u126 (R u121 Z3132 121) 126) 127)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have good : Claims4 f s2079849 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R Z1363 u25 25) u28 28) u59 59) u155 155),(R u126 (R u114 Z2790 114) 126),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R u79 Z344 79),Z1654,Z3325,(R u79 Z344 79)⟩,⟨(R Z693 u142 142),Z2011,(R Z693 u142 142),(R Z693 u142 142)⟩,⟨Z1038,(R (R Z2408 u15 15) u63 63),Z1038,Z1038⟩⟩,⟨⟨(R u65 Z71 65),Z1428,(R u127 Z2852 127),(R u65 Z71 65)⟩,⟨(R u90 Z491 90),Z1785,Z3602,(R u90 Z491 90)⟩,⟨Z793,Z2054,Z793,Z793⟩,⟨Z1128,(R (R (R Z2456 u44 44) u64 64) u176 176),Z1128,Z1128⟩⟩,⟨⟨Z156,(R u126 Z1536 126),(R u121 Z2944 121),Z156⟩,⟨Z542,Z1868,Z3817,Z542⟩,⟨Z816,Z2219,Z816,Z816⟩,⟨Z1189,(R (R u114 Z2593 114) u122 122),Z1189,Z1189⟩⟩,⟨⟨Z181,(R u79 Z1585 79),(R u127 (R Z3261 u125 125) 127),Z181⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u101 Z1937 101),(R (R Z4054 u42 42) u106 106),(R (R (R Z590 u28 28) u44 44) u140 140)⟩,⟨Z967,(R Z2325 u125 125),Z967,Z967⟩,⟨Z1224,(R u60 Z2656 60),Z1224,Z1224⟩⟩⟩,⟨⟨⟨Z35,Z1372,(R u126 (R u114 Z2796 114) 126),Z35⟩,⟨Z405,Z1658,Z3352,Z405⟩,⟨Z723,Z2028,Z723,Z723⟩,⟨(R u21 Z1044 21),(R u127 Z2414 127),(R u21 Z1044 21),(R u21 Z1044 21)⟩⟩,⟨⟨(R u1 Z102 1),Z1437,(R (R Z2881 u64 64) u184 184),(R u1 Z102 1)⟩,⟨(R u90 Z502 90),Z1800,Z3641,(R u90 Z502 90)⟩,⟨Z797,Z2060,Z797,Z797⟩,⟨(R u21 Z1140 21),Z2466,(R u21 Z1140 21),(R u21 Z1140 21)⟩⟩,⟨⟨Z161,(R u126 Z1541 126),(R u127 (R u121 Z3038 121) 127),Z161⟩,⟨Z546,(R u101 Z1891 101),Z3854,Z546⟩,⟨(R (R (R Z908 u17 17) u26 26) u50 50),Z2254,(R (R (R Z908 u17 17) u26 26) u50 50),(R (R (R Z908 u17 17) u26 26) u50 50)⟩,⟨Z1199,(R (R (R Z2616 u49 49) u59 59) u179 179),Z1199,Z1199⟩⟩,⟨⟨Z187,(R u127 Z1592 127),(R u127 (R u126 Z3294 126) 127),Z187⟩,⟨Z612,(R u37 Z1959 37),Z4110,Z612⟩,⟨Z971,(R (R Z2354 u42 42) u62 62),Z971,Z971⟩,⟨(R u121 (R u90 Z1271 90) 121),(R u60 Z2667 60),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1390,Z2812,(R u1 Z39 1)⟩,⟨(R u65 Z447 65),Z1751,Z3495,(R u65 Z447 65)⟩,⟨(R u79 Z772 79),Z2042,(R u79 Z772 79),(R u79 Z772 79)⟩,⟨Z1076,(R u127 (R u79 Z2418 79) 127),Z1076,Z1076⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1487 85),Z2907,(R u65 Z128 65)⟩,⟨Z516,Z1811,Z3666,Z516⟩,⟨(R u79 Z807 79),Z2170,(R u79 Z807 79),(R u79 Z807 79)⟩,⟨(R u85 Z1157 85),Z2485,(R u85 Z1157 85),(R u85 Z1157 85)⟩⟩,⟨⟨Z172,(R u126 Z1546 126),(R u126 Z3199 126),Z172⟩,⟨Z554,(R u37 Z1907 37),(R (R Z3907 u42 42) u106 106),Z554⟩,⟨(R u90 Z926 90),(R (R Z2270 u106 106) u124 124),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1213,Z2642,Z1213,Z1213⟩⟩,⟨⟨Z284,(R u127 (R u79 Z1599 79) 127),(R u126 Z3304 126),Z284⟩,⟨Z617,(R u101 Z1985 101),(R (R Z4120 u42 42) u106 106),Z617⟩,⟨(R Z983 u81 81),(R u126 Z2369 126),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R u90 Z1325 90),Z2683,(R u90 Z1325 90),(R u90 Z1325 90)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u90 Z1421 90),(R u127 Z2840 127),(R u65 Z63 65)⟩,⟨Z470,Z1765,Z3521,Z470⟩,⟨Z777,Z2049,Z777,Z777⟩,⟨(R u85 Z1104 85),(R u127 Z2425 127),(R u85 Z1104 85),(R u85 Z1104 85)⟩⟩,⟨⟨Z141,Z1514,(R u121 Z2937 121),Z141⟩,⟨Z528,(R (R Z1839 u44 44) u164 164),Z3752,Z528⟩,⟨(R u79 Z811 79),(R (R (R (R Z2194 u41 41) u44 44) u59 59) u171 171),(R u79 Z811 79),(R u79 Z811 79)⟩,⟨(R u85 Z1168 85),(R (R u114 Z2588 114) u122 122),(R u85 Z1168 85),(R u85 Z1168 85)⟩⟩,⟨⟨Z176,(R (R Z1579 u15 15) u63 63),(R u126 (R (R Z3209 u122 122) u125 125) 126),Z176⟩,⟨Z558,(R u37 Z1913 37),Z3946,Z558⟩,⟨Z945,(R u37 Z2278 37),Z945,Z945⟩,⟨Z1219,(R u60 Z2652 60),Z1219,Z1219⟩⟩,⟨⟨(R Z298 u69 69),(R (R (R Z1629 u28 28) u64 64) u160 160),Z3319,(R Z298 u69 69)⟩,⟨(R u79 Z660 79),(R u101 Z1996 101),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1011 u28 28) u148 148),(R Z2377 u106 106),(R (R Z1011 u28 28) u148 148),(R (R Z1011 u28 28) u148 148)⟩,⟨(R (R u90 Z1339 90) u122 122),Z2692,(R (R u90 Z1339 90) u122 122),(R (R u90 Z1339 90) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R (R Z1364 u25 25) u28 28) u59 59) u155 155),(R u114 Z2791 114),(R u65 Z19 65)⟩,⟨Z400,Z1655,Z3327,Z400⟩,⟨(R Z695 u142 142),Z2017,(R Z695 u142 142),(R Z695 u142 142)⟩,⟨Z1039,Z2409,Z1039,Z1039⟩⟩,⟨⟨Z87,(R u90 Z1431 90),(R Z2855 u117 117),Z87⟩,⟨Z496,(R Z1788 u33 33),Z3610,Z496⟩,⟨Z794,Z2055,Z794,Z794⟩,⟨Z1129,(R (R (R Z2458 u44 44) u64 64) u176 176),Z1129,Z1129⟩⟩,⟨⟨Z158,(R u90 Z1537 90),(R (R (R u121 Z2945 121) u122 122) u125 125),Z158⟩,⟨(R u79 Z543 79),Z1869,Z3818,(R u79 Z543 79)⟩,⟨Z822,Z2220,Z822,Z822⟩,⟨Z1191,Z2594,Z1191,Z1191⟩⟩,⟨⟨Z182,(R u127 Z1586 127),(R u127 (R Z3263 u125 125) 127),Z182⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u101 Z1939 101),(R (R Z4068 u42 42) u106 106),(R (R (R Z591 u28 28) u44 44) u140 140)⟩,⟨Z968,Z2329,Z968,Z968⟩,⟨Z1226,(R u60 Z2664 60),Z1226,Z1226⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1384,(R u126 (R u114 Z2797 114) 126),(R u1 Z36 1)⟩,⟨(R u65 Z434 65),Z1712,Z3378,(R u65 Z434 65)⟩,⟨(R u79 Z756 79),Z2029,(R u79 Z756 79),(R u79 Z756 79)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u79 Z2415 79),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨(R u1 Z104 1),(R Z1445 u124 124),(R (R Z2884 u64 64) u184 184),(R u1 Z104 1)⟩,⟨(R Z507 u106 106),Z1801,Z3645,(R Z507 u106 106)⟩,⟨(R u79 Z804 79),(R u121 Z2102 121),(R u79 Z804 79),(R u79 Z804 79)⟩,⟨(R u21 Z1142 21),Z2482,(R u21 Z1142 21),(R u21 Z1142 21)⟩⟩,⟨⟨Z162,(R u126 Z1542 126),(R u121 Z3039 121),Z162⟩,⟨Z547,(R u101 Z1895 101),Z3866,Z547⟩,⟨(R u90 Z920 90),Z2256,(R u90 Z920 90),(R u90 Z920 90)⟩,⟨Z1200,(R (R Z2619 u59 59) u179 179),Z1200,Z1200⟩⟩,⟨⟨Z192,(R u127 (R u79 Z1595 79) 127),(R u127 Z3298 127),Z192⟩,⟨Z613,(R u37 Z1961 37),(R (R Z4114 u42 42) u106 106),Z613⟩,⟨Z972,(R u126 Z2358 126),Z972,Z972⟩,⟨(R u121 Z1274 121),(R u114 Z2674 114),(R u121 Z1274 121),(R u121 Z1274 121)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1391,Z2813,(R u1 Z43 1)⟩,⟨(R u65 Z450 65),(R u114 Z1754 114),Z3500,(R u65 Z450 65)⟩,⟨(R u79 Z773 79),Z2044,(R u79 Z773 79),(R u79 Z773 79)⟩,⟨(R u21 Z1080 21),(R u127 Z2420 127),(R u21 Z1080 21),(R u21 Z1080 21)⟩⟩,⟨⟨(R u65 Z129 65),(R Z1496 u125 125),Z2908,(R u65 Z129 65)⟩,⟨Z520,(R Z1813 u97 97),Z3668,Z520⟩,⟨(R u79 Z808 79),Z2188,(R u79 Z808 79),(R u79 Z808 79)⟩,⟨(R u85 Z1159 85),Z2486,(R u85 Z1159 85),(R u85 Z1159 85)⟩⟩,⟨⟨Z173,Z1553,(R u126 (R (R Z3205 u122 122) u125 125) 126),Z173⟩,⟨(R u79 Z555 79),(R u37 Z1908 37),(R (R Z3929 u42 42) u106 106),(R u79 Z555 79)⟩,⟨(R u114 (R u90 Z927 90) 114),(R (R Z2272 u106 106) u124 124),(R u114 (R u90 Z927 90) 114),(R u114 (R u90 Z927 90) 114)⟩,⟨Z1216,Z2644,Z1216,Z1216⟩⟩,⟨⟨Z287,Z1606,(R u126 Z3306 126),Z287⟩,⟨(R u79 Z645 79),(R u101 Z1986 101),Z4150,(R u79 Z645 79)⟩,⟨(R Z985 u81 81),Z2370,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R (R u90 Z1336 90) u122 122),(R u114 Z2685 114),(R (R u90 Z1336 90) u122 122),(R (R u90 Z1336 90) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u90 Z1422 90),(R u127 Z2841 127),(R u65 Z64 65)⟩,⟨(R (R Z484 u26 26) u42 42),Z1773,Z3522,(R (R Z484 u26 26) u42 42)⟩,⟨Z788,Z2050,Z788,Z788⟩,⟨(R u85 Z1107 85),(R u127 (R u79 Z2427 79) 127),(R u85 Z1107 85),(R u85 Z1107 85)⟩⟩,⟨⟨Z149,(R (R Z1525 u26 26) u62 62),(R u121 Z2938 121),Z149⟩,⟨Z532,(R (R Z1842 u44 44) u164 164),Z3754,Z532⟩,⟨(R u79 Z812 79),Z2214,(R u79 Z812 79),(R u79 Z812 79)⟩,⟨(R u85 Z1170 85),(R (R u114 Z2589 114) u122 122),(R u85 Z1170 85),(R u85 Z1170 85)⟩⟩,⟨⟨Z177,Z1580,(R u127 (R Z3258 u125 125) 127),Z177⟩,⟨Z565,(R u101 Z1932 101),(R (R Z3950 u42 42) u106 106),Z565⟩,⟨Z956,(R u37 Z2291 37),Z956,Z956⟩,⟨Z1220,Z2653,Z1220,Z1220⟩⟩,⟨⟨(R u79 Z331 79),(R (R (R Z1631 u28 28) u64 64) u160 160),Z3321,(R u79 Z331 79)⟩,⟨(R Z669 u69 69),(R u101 Z1998 101),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R (R Z1014 u28 28) u148 148),Z2382,(R (R Z1014 u28 28) u148 148),(R (R Z1014 u28 28) u148 148)⟩,⟨(R (R u90 Z1340 90) u122 122),(R Z2698 u124 124),(R (R u90 Z1340 90) u122 122),(R (R u90 Z1340 90) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R (R Z1365 u25 25) u28 28) u59 59) u155 155),(R u126 Z2793 126),(R u65 Z25 65)⟩,⟨Z403,Z1656,Z3328,Z403⟩,⟨Z718,Z2019,Z718,Z718⟩,⟨Z1040,(R u127 Z2411 127),Z1040,Z1040⟩⟩,⟨⟨(R u1 Z90 1),(R u90 Z1432 90),Z2859,(R u1 Z90 1)⟩,⟨(R u90 Z497 90),Z1797,Z3632,(R u90 Z497 90)⟩,⟨Z795,Z2057,Z795,Z795⟩,⟨(R u21 Z1130 21),(R (R (R Z2460 u44 44) u64 64) u176 176),(R u21 Z1130 21),(R u21 Z1130 21)⟩⟩,⟨⟨Z159,(R u90 Z1538 90),(R u127 (R u121 Z3036 121) 127),Z159⟩,⟨(R u79 Z544 79),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3822,(R u79 Z544 79)⟩,⟨Z823,Z2221,Z823,Z823⟩,⟨Z1193,Z2613,Z1193,Z1193⟩⟩,⟨⟨Z184,(R u127 Z1588 127),(R u127 (R u126 Z3292 126) 127),Z184⟩,⟨Z592,(R u101 Z1941 101),(R (R Z4103 u42 42) u106 106),Z592⟩,⟨Z969,Z2333,Z969,Z969⟩,⟨(R u121 (R u90 Z1265 90) 121),(R u60 Z2665 60),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1388,(R u114 Z2798 114),(R u1 Z37 1)⟩,⟨(R u65 Z437 65),(R (R (R Z1737 u33 33) u42 42) u50 50),Z3417,(R u65 Z437 65)⟩,⟨(R u79 Z757 79),Z2030,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u85 Z1062 85),(R u127 Z2416 127),(R u85 Z1062 85),(R u85 Z1062 85)⟩⟩,⟨⟨(R u65 Z118 65),(R u21 Z1449 21),(R (R Z2885 u64 64) u184 184),(R u65 Z118 65)⟩,⟨Z512,Z1808,Z3663,Z512⟩,⟨(R u79 Z805 79),(R u121 Z2106 121),(R u79 Z805 79),(R u79 Z805 79)⟩,⟨(R u21 Z1144 21),Z2483,(R u21 Z1144 21),(R u21 Z1144 21)⟩⟩,⟨⟨Z163,(R u126 (R u90 Z1544 90) 126),(R u121 Z3040 121),Z163⟩,⟨Z548,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3868,Z548⟩,⟨(R u90 Z923 90),Z2258,(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1201,Z2630,Z1201,Z1201⟩⟩,⟨⟨Z193,(R u127 Z1597 127),(R u127 Z3299 127),Z193⟩,⟨Z614,(R u37 Z1969 37),(R (R Z4115 u42 42) u106 106),Z614⟩,⟨Z980,Z2359,Z980,Z980⟩,⟨(R u121 Z1277 121),(R u114 Z2676 114),(R u121 Z1277 121),(R u121 Z1277 121)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1392,(R (R Z2832 u53 53) u63 63),(R u1 Z45 1)⟩,⟨Z459,(R u114 Z1757 114),Z3505,Z459⟩,⟨(R u79 Z774 79),Z2046,(R u79 Z774 79),(R u79 Z774 79)⟩,⟨(R u21 Z1081 21),(R u79 Z2421 79),(R u21 Z1081 21),(R u21 Z1081 21)⟩⟩,⟨⟨(R u65 Z130 65),Z1500,Z2909,(R u65 Z130 65)⟩,⟨Z521,(R Z1814 u97 97),Z3670,Z521⟩,⟨(R u79 Z809 79),(R (R (R (R Z2191 u41 41) u44 44) u59 59) u171 171),(R u79 Z809 79),(R u79 Z809 79)⟩,⟨(R u85 Z1166 85),Z2487,(R u85 Z1166 85),(R u85 Z1166 85)⟩⟩,⟨⟨Z174,Z1554,(R u126 (R (R Z3206 u122 122) u125 125) 126),Z174⟩,⟨(R u79 Z556 79),(R u37 Z1910 37),Z3936,(R u79 Z556 79)⟩,⟨(R u114 (R u90 Z929 90) 114),(R (R Z2273 u106 106) u124 124),(R u114 (R u90 Z929 90) 114),(R u114 (R u90 Z929 90) 114)⟩,⟨Z1217,Z2646,Z1217,Z1217⟩⟩,⟨⟨Z288,Z1614,Z3317,Z288⟩,⟨(R u79 Z647 79),(R u101 Z1987 101),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z988 u81 81),(R u126 Z2371 126),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R (R u90 Z1337 90) u122 122),(R u114 Z2686 114),(R (R u90 Z1337 90) u122 122),(R (R u90 Z1337 90) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u90 Z1423 90),(R u127 Z2849 127),(R u65 Z69 65)⟩,⟨Z486,Z1775,Z3524,Z486⟩,⟨Z789,Z2051,Z789,Z789⟩,⟨(R u85 Z1111 85),(R u127 (R u79 Z2428 79) 127),(R u85 Z1111 85),(R u85 Z1111 85)⟩⟩,⟨⟨Z150,(R u90 Z1527 90),(R u121 Z2942 121),Z150⟩,⟨(R u79 Z539 79),(R (R Z1843 u44 44) u164 164),Z3756,(R u79 Z539 79)⟩,⟨(R u79 Z813 79),Z2217,(R u79 Z813 79),(R u79 Z813 79)⟩,⟨(R u85 Z1171 85),(R (R u114 Z2591 114) u122 122),(R u85 Z1171 85),(R u85 Z1171 85)⟩⟩,⟨⟨Z178,(R u127 Z1583 127),(R u127 (R Z3259 u125 125) 127),Z178⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u101 Z1935 101),(R (R Z4023 u42 42) u106 106),(R (R (R Z588 u28 28) u44 44) u140 140)⟩,⟨(R Z959 u17 17),(R u101 Z2304 101),(R Z959 u17 17),(R Z959 u17 17)⟩,⟨Z1222,Z2654,Z1222,Z1222⟩⟩,⟨⟨(R u79 Z334 79),(R (R (R Z1632 u28 28) u64 64) u160 160),Z3322,(R u79 Z334 79)⟩,⟨Z671,(R u101 Z2000 101),Z671,Z671⟩,⟨(R (R Z1015 u28 28) u148 148),Z2383,(R (R Z1015 u28 28) u148 148),(R (R Z1015 u28 28) u148 148)⟩,⟨Z1341,Z2753,Z1341,Z1341⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R Z1366 u28 28) u59 59) u155 155),(R u126 Z2794 126),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z404,Z1657,Z3351,Z404⟩,⟨Z720,Z2025,Z720,Z720⟩,⟨Z1041,(R u79 Z2412 79),Z1041,Z1041⟩⟩,⟨⟨(R u1 Z92 1),(R u90 Z1434 90),(R (R Z2880 u64 64) u184 184),(R u1 Z92 1)⟩,⟨(R u90 Z499 90),Z1799,Z3639,(R u90 Z499 90)⟩,⟨Z796,Z2058,Z796,Z796⟩,⟨(R u21 Z1131 21),(R (R (R Z2461 u44 44) u64 64) u176 176),(R u21 Z1131 21),(R u21 Z1131 21)⟩⟩,⟨⟨Z160,(R u126 (R u90 Z1539 90) 126),(R u127 (R u121 Z3037 121) 127),Z160⟩,⟨(R u79 Z545 79),(R u101 Z1889 101),Z3823,(R u79 Z545 79)⟩,⟨Z883,Z2222,Z883,Z883⟩,⟨Z1197,(R (R (R Z2615 u49 49) u59 59) u179 179),Z1197,Z1197⟩⟩,⟨⟨Z185,(R u127 (R u79 Z1589 79) 127),(R u127 (R u126 Z3293 126) 127),Z185⟩,⟨Z595,Z1957,Z4107,Z595⟩,⟨Z970,Z2344,Z970,Z970⟩,⟨(R u121 (R u90 Z1268 90) 121),Z2666,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1389,Z2806,(R u1 Z38 1)⟩,⟨(R u65 Z441 65),(R u114 Z1750 114),Z3488,(R u65 Z441 65)⟩,⟨(R u79 Z762 79),Z2031,(R u79 Z762 79),(R u79 Z762 79)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u79 Z2417 79),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1475 85),Z2906,(R u65 Z126 65)⟩,⟨Z515,Z1809,Z3665,Z515⟩,⟨(R u79 Z806 79),(R (R Z2112 u97 97) u106 106),(R u79 Z806 79),(R u79 Z806 79)⟩,⟨(R u85 Z1156 85),Z2484,(R u85 Z1156 85),(R u85 Z1156 85)⟩⟩,⟨⟨Z164,(R u126 (R u90 Z1545 90) 126),(R u121 Z3041 121),Z164⟩,⟨(R u79 Z550 79),(R u37 Z1906 37),Z3896,(R u79 Z550 79)⟩,⟨(R u114 (R u90 Z924 90) 114),Z2267,(R u114 (R u90 Z924 90) 114),(R u114 (R u90 Z924 90) 114)⟩,⟨Z1202,Z2641,Z1202,Z1202⟩⟩,⟨⟨(R Z270 u5 5),(R u127 (R u79 Z1598 79) 127),(R u127 Z3300 127),(R Z270 u5 5)⟩,⟨Z616,(R u37 Z1972 37),(R (R Z4117 u42 42) u106 106),Z616⟩,⟨Z982,(R u126 Z2365 126),Z982,Z982⟩,⟨(R u121 Z1280 121),(R u114 Z2677 114),(R u121 Z1280 121),(R u121 Z1280 121)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1393,(R u127 Z2837 127),(R u65 Z62 65)⟩,⟨Z460,(R (R Z1760 u97 97) u106 106),Z3519,Z460⟩,⟨(R u79 Z775 79),Z2048,(R u79 Z775 79),(R u79 Z775 79)⟩,⟨(R u21 Z1085 21),(R u127 (R u79 Z2424 79) 127),(R u21 Z1085 21),(R u21 Z1085 21)⟩⟩,⟨⟨Z139,Z1503,Z2911,Z139⟩,⟨Z522,Z1818,Z3746,Z522⟩,⟨(R u79 Z810 79),(R (R (R (R Z2193 u41 41) u44 44) u59 59) u171 171),(R u79 Z810 79),(R u79 Z810 79)⟩,⟨(R u85 Z1167 85),(R u121 (R u114 Z2516 114) 121),(R u85 Z1167 85),(R u85 Z1167 85)⟩⟩,⟨⟨Z175,Z1558,(R u126 (R (R Z3207 u122 122) u125 125) 126),Z175⟩,⟨(R u79 Z557 79),(R u37 Z1911 37),Z3945,(R u79 Z557 79)⟩,⟨Z936,(R (R Z2275 u106 106) u124 124),Z936,Z936⟩,⟨Z1218,Z2647,Z1218,Z1218⟩⟩,⟨⟨Z291,(R (R (R Z1628 u28 28) u64 64) u160 160),Z3318,Z291⟩,⟨(R u79 Z648 79),(R u101 Z1995 101),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z989,(R u126 Z2375 126),Z989,Z989⟩,⟨(R (R u90 Z1338 90) u122 122),(R u114 Z2689 114),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1425,(R u127 Z2850 127),(R u65 Z70 65)⟩,⟨(R u90 Z488 90),Z1782,Z3525,(R u90 Z488 90)⟩,⟨Z790,Z2052,Z790,Z790⟩,⟨(R u85 Z1112 85),Z2435,(R u85 Z1112 85),(R u85 Z1112 85)⟩⟩,⟨⟨Z155,(R u126 (R u90 Z1533 90) 126),(R u121 Z2943 121),Z155⟩,⟨Z541,(R (R Z1844 u44 44) u164 164),Z3814,Z541⟩,⟨Z814,Z2218,Z814,Z814⟩,⟨Z1182,(R (R u114 Z2592 114) u122 122),Z1182,Z1182⟩⟩,⟨⟨Z180,Z1584,(R u127 (R Z3260 u125 125) 127),Z180⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u101 Z1936 101),Z4030,(R (R (R Z589 u28 28) u44 44) u140 140)⟩,⟨(R Z962 u17 17),(R u101 Z2320 101),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨Z1223,(R u60 Z2655 60),Z1223,Z1223⟩⟩,⟨⟨(R u79 Z335 79),Z1653,Z3323,(R u79 Z335 79)⟩,⟨(R Z692 u142 142),Z2009,(R Z692 u142 142),(R Z692 u142 142)⟩,⟨Z1037,Z2387,Z1037,Z1037⟩,⟨Z1358,(R (R (R Z2778 u50 50) u53 53) u62 62),Z1358,Z1358⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2079849 ok2079849)
