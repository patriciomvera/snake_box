import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s2079870 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 9664512016) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 123705863954589) (lf 106115624206496) (lf 827433)) (node (node (lf 112710479126669) (lf 16912449571) (lf 112710479126669) (lf 112710479126669)) (lf 1532079) (lf 1925327) (lf 1024117)) (node (node (lf 47830836387863) (lf 1925187) (lf 47830836387863) (lf 47830836387863)) (lf 1482805) (lf 12544308438262509764628) (lf 8657838145)) (node (lf 837756402579759250) (lf 68723839311917) (lf 52232909938719) (lf 3195211))) (node (node (node (lf 11074084997) (lf 10201382936) (lf 11074084997) (lf 11074084997)) (lf 123708011454609) (lf 125907840344261) (lf 15906676909)) (node (node (lf 927837190414786694) (lf 105565196386356) (lf 927837190414786694) (lf 927837190414786694)) (lf 8707709976289488437388) (lf 13758931085) (lf 7986798679)) (node (node (lf 118207768879239) (lf 835668) (lf 118207768879239) (lf 118207768879239)) (lf 1499191) (lf 123709622509769) (lf 3490067)) (node (lf 8117288054694580748428) (lf 103915996946589) (lf 14967038159) (lf 3473751))) (node (node (node (lf 11208351879) (lf 125354795368476) (lf 11208351879) (lf 11208351879)) (lf 125906229502117) (lf 963880284776317062) (lf 15973843152)) (node (node (lf 12013707411) (lf 12214501430) (lf 12013707411) (lf 12013707411)) (lf 8781505959783715618958) (lf 8781650092566125265038) (lf 2056411)) (node (node (lf 10330428900450345598996) (lf 15301697636) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 35737953558581) (lf 14967070875) (lf 3260715)) (node (lf 122606352326807) (lf 106115691405471) (lf 123710025113761) (lf 3178861))) (node (node (node (lf 110512261111943) (lf 10604036126) (lf 110512261111943) (lf 110512261111943)) (lf 1384489) (lf 119311039013001) (lf 2056437)) (node (node (lf 86321931657363) (lf 12885778496) (lf 86321931657363) (lf 86321931657363)) (lf 106114751766673) (lf 8265082710607389065360) (lf 1139548161054572732)) (node (lf 972861642219094152) (lf 4228358203) (lf 139103053766813) (lf 3350935)) (node (lf 35736342749201) (lf 1581121) (lf 130307497681093) (lf 3539325)))) (node (node (node (node (lf 1204359) (lf 10200834072) (lf 1204359) (lf 1204359)) (lf 106113677910161) (lf 581699) (lf 909419)) (node (node (lf 918820095555379332) (lf 11274838056) (lf 918820095555379332) (lf 918820095555379332)) (lf 1417261) (lf 5436448837) (lf 8389566565)) (node (node (lf 47832446984211) (lf 16913031292) (lf 47832446984211) (lf 47832446984211)) (lf 93091568025198314593337364) (lf 12618104422856248672278) (lf 3195139)) (node (lf 981886983952621714) (lf 106115557187765) (lf 123710025195735) (lf 3457357))) (node (node (node (lf 11074183301) (lf 86871887822876) (lf 11074183301) (lf 11074183301)) (lf 303139) (lf 1026932878448541828) (lf 139104127590605)) (node (node (lf 44531361882121) (lf 12080283700) (lf 44531361882121) (lf 44531361882121)) (lf 3154436111) (lf 6376005711) (lf 16577650871)) (node (node (lf 118209782145171) (lf 123159664394326) (lf 118209782145171) (lf 118209782145171)) (lf 93696104703966975552176150) (lf 123159866687688) (lf 3408153)) (node (lf 8117414157133615890572) (lf 7084401006900703232156) (lf 1843297) (lf 3277149))) (node (node (node (lf 13356032135) (lf 10603487262) (lf 13356032135) (lf 13356032135)) (lf 1026919682631049348) (lf 40136939708425) (lf 15839396016)) (node (node (lf 12013756563) (lf 12214648886) (lf 12013756563) (lf 12013756563)) (lf 35737416605737) (lf 12396644407632502259728) (lf 70926889607229)) (node (node (lf 88520954929301) (lf 1925222) (lf 88520954929301) (lf 88520954929301)) (lf 4362543159) (lf 1810525) (lf 3375413)) (node (lf 8191210140627843104918) (lf 12953575607) (lf 1013431976714764496) (lf 3359091))) (node (node (node (lf 92919001325701) (lf 12080021539) (lf 92919001325701) (lf 92919001325701)) (lf 97318121808009) (lf 972888033719779464) (lf 2056439)) (node (node (lf 99516339658901) (lf 13423370312) (lf 99516339658901) (lf 99516339658901)) (lf 12953460905) (lf 5704933395) (lf 16577847519)) (node (lf 32437673631771) (lf 12685107355) (lf 139103053652125) (lf 3522881)) (node (lf 35736342732825) (lf 96718788228421268288241712) (lf 1099008066820260004) (lf 85771570872336)))) (node (node (node (node (lf 1089541) (lf 105563317338136) (lf 1089541) (lf 1089541)) (lf 106113677893785) (lf 1630403) (lf 1958123)) (node (node (lf 43432789811215) (lf 117659019165736) (lf 43432789811215) (lf 43432789811215)) (lf 12685025453) (lf 7315497029) (lf 7852433461)) (node (node (lf 84022336846697872777953286) (lf 125357748158536) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 103915996881045) (lf 122610110881991) (lf 3326211)) (node (lf 85837127663781805736230924) (lf 139100906021045) (lf 15101321431) (lf 3375445))) (node (node (node (lf 2617319431) (lf 100066027552796) (lf 2617319431) (lf 2617319431)) (lf 1351717) (lf 56630687948871) (lf 1958095)) (node (node (lf 7674638256168252850316) (lf 12080431156) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12819243183) (lf 16040730831) (lf 70376663973944)) (node (node (lf 118209782145159) (lf 15772336214) (lf 118209782145159) (lf 118209782145159)) (lf 105015642742935) (lf 1794139) (lf 3522841)) (node (lf 52228882915351) (lf 1564735) (lf 12986944728738600452128) (lf 3342687))) (node (node (node (lf 22541666164741) (lf 105563719991326) (lf 22541666164741) (lf 22541666164741)) (lf 88859811084653856798556166) (lf 4899512329) (lf 1007735)) (node (node (lf 46730922074131) (lf 12885450816) (lf 46730922074131) (lf 46730922074131)) (lf 97318524493969) (lf 123709085556937) (lf 114852675792889672658419772)) (node (lf 119307817394327) (lf 4362543157) (lf 68725987057749) (lf 3522869)) (node (lf 1318945) (lf 105015911309471) (lf 1013431976446263456) (lf 3187075))) (node (node (node (lf 110511187435657) (lf 1597475) (lf 110511187435657) (lf 110511187435657)) (lf 92919873962120) (lf 745551) (lf 2056419)) (node (node (lf 810731505810817156) (lf 14362894422) (lf 810731505810817156) (lf 810731505810817156)) (lf 3691421747) (lf 14430134419) (lf 137455464202430)) (node (lf 87421711769747) (lf 16845889723) (lf 1135028616763637916) (lf 3260741)) (node (lf 53330676293661) (lf 106115691421873) (lf 6913024071) (lf 98965710602256)))) (node (node (node (node (lf 4630683653) (lf 10201235480) (lf 4630683653) (lf 4630683653)) (lf 123708011454621) (lf 55531042054213) (lf 68726792429645)) (node (node (lf 113810124972175) (lf 11275165736) (lf 113810124972175) (lf 113810124972175)) (lf 15906218149) (lf 14832771277) (lf 138554908639412)) (node (node (lf 87421443301511) (lf 138551887888456) (lf 87421443301511) (lf 87421443301511)) (lf 1098981675319574676) (lf 9076798002144061571222) (lf 3514795)) (node (lf 103914386186389) (lf 139101174472885) (lf 15101321375) (lf 3490133))) (node (node (node (lf 4765048839) (lf 109961632350236) (lf 4765048839) (lf 4765048839)) (lf 99517145063557) (lf 113812943986823) (lf 16040960209)) (node (node (lf 1543675923) (lf 105565330604086) (lf 1543675923) (lf 1543675923)) (lf 16040452263) (lf 13893165199) (lf 13946297033705294348346)) (node (node (lf 7896026205551489900678) (lf 15033262176) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 1107989974220161174) (lf 14832853203) (lf 3522847)) (node (lf 86441664369572614550798350) (lf 34638307647519) (lf 123710025212113) (lf 3514795))) (node (node (node (lf 84122371432583) (lf 10603888670) (lf 84122371432583) (lf 84122371432583)) (lf 100617059360903) (lf 119311039013063) (lf 1007667)) (node (node (lf 46732801155093) (lf 117660629778496) (lf 46732801155093) (lf 46732801155093)) (lf 11879702673) (lf 14027432081) (lf 114852675792886373586534460)) (node (lf 119307817394313) (lf 4362543129) (lf 68725718556701) (lf 3522871)) (node (lf 53328528793629) (lf 12819292335) (lf 1876069) (lf 3391869))) (node (node (node (lf 24740957921293) (lf 15033172003) (lf 24740957921293) (lf 24740957921293)) (lf 10994736881380318609442) (lf 1679555) (lf 1859763)) (node (node (lf 30238247673875) (lf 15302418532) (lf 30238247673875) (lf 30238247673875)) (lf 12550840499) (lf 12544200348022960848916) (lf 1126035162746568894)) (node (lf 120409073885339) (lf 1548349) (lf 53332690034719) (lf 3375433)) (node (lf 53330676293649) (lf 869299194305052832) (lf 6913040425) (lf 13087408144))))) (node (node (node (node (node (lf 1106053) (lf 138548129792016) (lf 1106053) (lf 1106053)) (lf 88521357598865) (lf 106115489988768) (lf 6778593321)) (node (node (lf 95118293049477) (lf 98967321215016) (lf 95118293049477) (lf 95118293049477)) (lf 1925295) (lf 1794243) (lf 958565)) (node (node (lf 47830433718279) (lf 1597547) (lf 47830433718279) (lf 47830433718279)) (lf 33538930286613) (lf 1761367) (lf 1729453183732547648)) (node (lf 981871590655615122) (lf 68723839311901) (lf 52232641437727) (lf 3244363))) (node (node (node (lf 13221568645) (lf 10201423896) (lf 13221568645) (lf 13221568645)) (lf 7084274890716363292816) (lf 112713432342661) (lf 16980484301)) (node (node (lf 927837191354318991) (lf 12080144436) (lf 927837191354318991) (lf 927837191354318991)) (lf 1433647) (lf 15906611405) (lf 7986667575)) (node (node (lf 118209782161559) (lf 876628) (lf 118209782161559) (lf 118209782161559)) (lf 93694038668630720082395158) (lf 123709622509721) (lf 3178773)) (node (lf 8117414157133615939732) (lf 139100905971885) (lf 122609976598687) (lf 3490135))) (node (node (node (lf 13355835527) (lf 10469818396) (lf 13355835527) (lf 13355835527)) (lf 125906229436549) (lf 963883583311200390) (lf 15973843120)) (node (node (lf 14161191059) (lf 117659958689846) (lf 14161191059) (lf 14161191059)) (lf 1450033) (lf 1712209) (lf 2056379)) (node (node (lf 10330428896601853558792) (lf 15772450916) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 31339772813337) (lf 14698569883) (lf 3309867)) (node (lf 122608365592731) (lf 12953575611) (lf 123709890961617) (lf 3309933))) (node (node (node (lf 84122371432581) (lf 10604077086) (lf 84122371432581) (lf 84122371432581)) (lf 2751782921) (lf 972891882211819716) (lf 2007267)) (node (node (lf 99516071190675) (lf 15772155968) (lf 99516071190675) (lf 99516071190675)) (lf 12953460909) (lf 1728595) (lf 1139548160517701820)) (node (lf 972865490711134344) (lf 4228341787) (lf 139103322218701) (lf 3408193)) (node (lf 53328528793617) (lf 70922862583869) (lf 134706081079493) (lf 3383707)))) (node (node (node (node (lf 1597575) (lf 92369177608216) (lf 1597575) (lf 1597575)) (lf 123705863954577) (lf 680003) (lf 876643)) (node (node (lf 918828891648401540) (lf 13087604776) (lf 918828891648401540) (lf 918828891648401540)) (lf 3288702989) (lf 7315529805) (lf 8389566549)) (node (node (lf 47830836371463) (lf 13422461000) (lf 47830836371463) (lf 47830836371463)) (lf 93091568007182266614972436) (lf 12618104419007622332438) (lf 3227907)) (node (lf 1286173) (lf 106115557187741) (lf 15101321435) (lf 3178833))) (node (node (node (lf 13221666949) (lf 10469269532) (lf 13221666949) (lf 13221666949)) (lf 319523) (lf 1630279) (lf 139104127590573)) (node (node (lf 6493974569610265067656) (lf 117659824472116) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 4228243471) (lf 6375989319) (lf 1056887)) (node (node (lf 100615985488007) (lf 125358687682646) (lf 100615985488007) (lf 100615985488007)) (lf 93696104730989123407757334) (lf 123159866687640) (lf 3424537)) (node (lf 1302559) (lf 9298023808194401697964) (lf 70925010329693) (lf 3211615))) (node (node (node (lf 7305658333200028598407) (lf 92369580261406) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1368103) (lf 5436416071) (lf 1007733)) (node (node (lf 14161240211) (lf 12214689846) (lf 14161240211) (lf 14161240211)) (lf 35737416605713) (lf 123709085573321) (lf 70926889492541)) (node (node (lf 84122774184073) (lf 16912449638) (lf 84122774184073) (lf 84122774184073)) (lf 3825655849) (lf 53332555817045) (lf 3391797)) (node (lf 8191210140627843104910) (lf 106115691307167) (lf 8302034753247350751392) (lf 3391859))) (node (node (node (lf 110511187370117) (lf 12214255651) (lf 110511187370117) (lf 110511187370117)) (lf 792726454291169416) (lf 972891882211819656) (lf 2023651)) (node (node (lf 99516071190661) (lf 688195) (lf 99516071190661) (lf 99516071190661)) (lf 11879653521) (lf 6107619411) (lf 16577847487)) (node (lf 50029859676187) (lf 16845873339) (lf 1135030266232520908) (lf 3547567)) (node (lf 53328528777241) (lf 96718788228421268288241696) (lf 1062975421309026468) (lf 86871082516496)))) (node (node (node (node (lf 872488965) (lf 10201096216) (lf 872488965) (lf 872488965)) (lf 123705863938201) (lf 1728707) (lf 1925347)) (node (node (lf 87420906365063) (lf 123156577386536) (lf 87420906365063) (lf 87420906365063)) (lf 15906250925) (lf 7315496973) (lf 16980549861)) (node (node (lf 87421443301523) (lf 13422608456) (lf 87421443301523) (lf 87421443301523)) (lf 134702322458773) (lf 118211661586583) (lf 3350935)) (node (lf 88521223397525) (lf 139100906021021) (lf 123710025162911) (lf 3391829))) (node (node (node (lf 4764803079) (lf 105563585773596) (lf 4764803079) (lf 4764803079)) (lf 99517413531813) (lf 56630687883271) (lf 1958063)) (node (node (lf 7674638256168252850312) (lf 12080472116) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 16040468655) (lf 14027448463) (lf 2056315)) (node (node (lf 6715326495144419672198) (lf 138552827412566) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 135801968320663) (lf 6376104027) (lf 3195163)) (node (lf 52231030431767) (lf 35738356244511) (lf 12987084341976450695200) (lf 3375457))) (node (node (node (lf 22541666230281) (lf 10603749406) (lf 22541666230281) (lf 22541666230281)) (lf 100617059377319) (lf 12101424440460528091144) (lf 974931)) (node (node (lf 29139004497941) (lf 13087801408) (lf 29139004497941) (lf 29139004497941)) (lf 11879702697) (lf 14027432137) (lf 114852675792889672658288700)) (node (lf 88520954912905) (lf 3825639465) (lf 53332555767837) (lf 3359031)) (node (lf 18144022470681) (lf 12819325111) (lf 1013430876934635680) (lf 3219847))) (node (node (node (lf 110512261177481) (lf 13422362659) (lf 110512261177481) (lf 110512261177481)) (lf 96768366002312) (lf 745539) (lf 2056403)) (node (node (lf 810733704834072708) (lf 15033172035) (lf 810733704834072708) (lf 810733704834072708)) (lf 3959873587) (lf 14698569875) (lf 137455464071358)) (node (lf 102815008792731) (lf 12550824091) (lf 1135030266232406172) (lf 3293509)) (node (lf 35736342700049) (lf 106115691421857) (lf 6912794663) (lf 100065222246416)))) (node (node (node (node (lf 4630814725) (lf 117657945423896) (lf 4630814725) (lf 4630814725)) (lf 106113677861009) (lf 55531042086981) (lf 13429720636300764741676)) (node (node (lf 96217938911367) (lf 15771959336) (lf 96217938911367) (lf 96217938911367)) (lf 12684992653) (lf 15906513101) (lf 974951)) (node (node (lf 100615985504407) (lf 14362001492) (lf 100615985504407) (lf 100615985504407)) (lf 1098977826827436180) (lf 9076770979996205891734) (lf 3547567)) (node (lf 121506572230805) (lf 106115557073053) (lf 14967070935) (lf 3539285))) (node (node (node (lf 10134560903) (lf 10469670940) (lf 10134560903) (lf 10134560903)) (lf 125906229469349) (lf 118210990497927) (lf 16040960177)) (node (node (lf 82814444134824463330082835) (lf 12214362166) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12819226767) (lf 16040845519) (lf 2072827)) (node (node (lf 7896026205551422750854) (lf 15772418144) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1107986125593821334) (lf 16846135515) (lf 3309863)) (node (lf 88521357615255) (lf 11732417495893935505438) (lf 123710025212065) (lf 3539297))) (node (node (node (lf 92918464454791) (lf 117658348077086) (lf 92918464454791) (lf 92918464454791)) (lf 819750800968704134) (lf 119311039013061) (lf 679987)) (node (node (lf 46731190509573) (lf 123158187999296) (lf 46731190509573) (lf 46731190509573)) (lf 106114751766697) (lf 15101206729) (lf 139104127525053)) (node (lf 720660063086346376) (lf 3825541145) (lf 105181121531399715726917660) (lf 3211577)) (node (lf 18144022437905) (lf 12819292319) (lf 7315693637) (lf 3416479))) (node (node (node (lf 42333143965709) (lf 15301640227) (lf 42333143965709) (lf 42333143965709)) (lf 1433773) (lf 1794253) (lf 1728691)) (node (node (lf 47830433718291) (lf 835651) (lf 47830433718291) (lf 47830433718291)) (lf 12148170899) (lf 12544308438262509879316) (lf 8658067553)) (node (lf 102815008776339) (lf 68723839311931) (lf 53332690001999) (lf 3408201)) (node (lf 88521357631641) (lf 106115624304816) (lf 843849) (lf 109960827043856))))) (node (node (node (node (node (lf 1204357) (lf 85772107743256) (lf 1204357) (lf 1204357)) (lf 106113677910169) (lf 1597507) (lf 598057)) (node (node (lf 112710479093893) (lf 100066832859176) (lf 112710479093893) (lf 112710479093893)) (lf 1925307) (lf 1053962173398220994) (lf 958549)) (node (node (lf 47832447000599) (lf 1925315) (lf 47832447000599) (lf 47832447000599)) (lf 93089501971846011145191444) (lf 12618104422856248672326) (lf 3162371)) (node (lf 981886983952629915) (lf 33538661785629) (lf 12913153249393756454942) (lf 3293515))) (node (node (node (lf 11074117765) (lf 15771828248) (lf 11074117765) (lf 11074117765)) (lf 8264866511433774596240) (lf 125907571875973) (lf 16980484269)) (node (node (lf 927837191354310790) (lf 13087703092) (lf 927837191354310790) (lf 927837191354310790)) (lf 4228259887) (lf 15906480269) (lf 2023639)) (node (node (lf 100615985488019) (lf 1925204) (lf 100615985488019) (lf 100615985488019)) (lf 93696104730989123407855654) (lf 119311441666201) (lf 3211543)) (node (lf 8117414157133615939724) (lf 139100905971869) (lf 14967038111) (lf 3539287))) (node (node (node (lf 11208417415) (lf 10469859356) (lf 11208417415) (lf 11208417415)) (lf 810742502202318980) (lf 1646665) (lf 130857723101360)) (node (node (lf 10403111059) (lf 123157516910646) (lf 10403111059) (lf 10403111059)) (lf 35737416622121) (lf 53331750363153) (lf 2072701)) (node (node (lf 10330428900450345598984) (lf 138553766936676) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 3825655861) (lf 16846119067) (lf 3326251)) (node (lf 7010483411371519295630) (lf 106115691372719) (lf 123709890961569) (lf 3285391))) (node (node (node (lf 92918464454789) (lf 138549069316126) (lf 92918464454789) (lf 92918464454789)) (lf 3825606697) (lf 7969930299079227113608) (lf 2007251)) (node (node (lf 99516339626131) (lf 138551351017536) (lf 99516339626131) (lf 99516339626131)) (lf 11879686289) (lf 5839167571) (lf 9335178535360133824700)) (node (lf 972865490711117960) (lf 12819341499) (lf 123709890863261) (lf 3440961)) (node (lf 53330676293663) (lf 70922862583841) (lf 130307497435301) (lf 3211649)))) (node (node (node (node (lf 1597587) (lf 98966247473176) (lf 1597587) (lf 1597587)) (lf 123708011454623) (lf 811075) (lf 1007723)) (node (node (lf 918828892453707908) (lf 109962437656616) (lf 918828892453707908) (lf 918828892453707908)) (lf 4094009381) (lf 5436448781) (lf 8389566517)) (node (node (lf 47832447049751) (lf 117661166649416) (lf 47832447049751) (lf 47832447049751)) (lf 93091568025196665124454420) (lf 12618104422856248573974) (lf 3252619)) (node (lf 85837127663781805736280084) (lf 139101174472891) (lf 123710025195679) (lf 3260753))) (node (node (node (lf 13221798021) (lf 92369446043676) (lf 13221798021) (lf 13221798021)) (lf 417827) (lf 47834058006599) (lf 9298226494919463764140)) (node (node (lf 7674566190327676371080) (lf 123157382692916) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 91277957943850287122137102) (lf 14027448519) (lf 974905)) (node (node (lf 118208171532423) (lf 14362132566) (lf 118208171532423) (lf 118208171532423)) (lf 93696104730988573316399126) (lf 119311374549144) (lf 3473689)) (node (lf 52231030448159) (lf 9298023808194401632412) (lf 70925010329633) (lf 3277151))) (node (node (node (lf 1122313) (lf 98966650126366) (lf 1122313) (lf 1122313)) (lf 30239724216359) (lf 4899528713) (lf 958547)) (node (node (lf 7748434236364146507923) (lf 15772074038) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 35737416572945) (lf 14027448521) (lf 70926889361469)) (node (node (lf 119307280507029) (lf 16912449643) (lf 119307280507029) (lf 119307280507029)) (lf 3825655833) (lf 68725987057755) (lf 3424565)) (node (lf 8191210140627843072142) (lf 12953575599) (lf 1013431976714764448) (lf 3252619))) (node (node (node (lf 110512261111941) (lf 12885426211) (lf 110512261111941) (lf 110512261111941)) (lf 96768366002340) (lf 972891882211803272) (lf 2023635)) (node (node (lf 99516339626117) (lf 1597524) (lf 99516339626117) (lf 99516339626117)) (lf 12953460881) (lf 5839151123) (lf 16040845503)) (node (lf 10404369013426501156891) (lf 12819325107) (lf 1008927827197264028) (lf 3178821)) (node (lf 35736342732817) (lf 96718788228421268019740704) (lf 1099004218327990436) (lf 9663963152)))) (node (node (node (node (lf 1409359877) (lf 13087473688) (lf 1409359877) (lf 1409359877)) (lf 106113677893777) (lf 1859779) (lf 2056427)) (node (node (lf 96216999387271) (lf 125355600674856) (lf 96216999387271) (lf 96216999387271)) (lf 12684992677) (lf 100344827939109294114897932) (lf 16980549813)) (node (node (lf 100615582834835) (lf 13422649416) (lf 100615582834835) (lf 100615582834835)) (lf 846776247694688404) (lf 9076798002144061571270) (lf 3416479)) (node (lf 103914654638235) (lf 106115557138605) (lf 15101321423) (lf 3424597))) (node (node (node (lf 1543626759) (lf 10469531676) (lf 1543626759) (lf 1543626759)) (lf 95119098552453) (lf 98531217785703672605851654) (lf 16040714415)) (node (node (lf 7674638256168252833928) (lf 15772057652) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12819226791) (lf 14966972615) (lf 8389615707)) (node (node (lf 7895918115861830975622) (lf 125359358771296) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 855784546461073558) (lf 6376087635) (lf 3326235)) (node (lf 86441664234464075638292494) (lf 35738356211743) (lf 12987084341976316379168) (lf 3408225))) (node (node (node (lf 40133852274697) (lf 13087522846) (lf 40133852274697) (lf 40133852274697)) (lf 96218610196615) (lf 114912455614661) (lf 974899)) (node (node (lf 46731190542357) (lf 109964048269376) (lf 46731190542357) (lf 46731190542357)) (lf 106114751783057) (lf 114912724066449) (lf 114852675792889672121417788)) (node (lf 119307817394325) (lf 3825639449) (lf 68725987057693) (lf 3408183)) (node (lf 18144022470673) (lf 12819325087) (lf 1859683) (lf 3342715))) (node (node (node (lf 110512261243017) (lf 688163) (lf 110512261243017) (lf 110512261243017)) (lf 96768365985928) (lf 12175328519692063703106) (lf 2056371)) (node (node (lf 1237015) (lf 15033983072) (lf 1237015) (lf 1237015)) (lf 3691405331) (lf 51132995510293) (lf 137454927200446)) (node (lf 120407194837147) (lf 16845856923) (lf 1826911) (lf 3342661)) (node (lf 53328528744465) (lf 106115691323553) (lf 108203214782563297027211302) (lf 105562780467216)))) (node (node (node (node (lf 9463472261) (lf 123155503644696) (lf 9463472261) (lf 9463472261)) (lf 123705863905425) (lf 55531042021381) (lf 16980484325)) (node (node (lf 113810124955783) (lf 138549740404776) (lf 113810124955783) (lf 113810124955783)) (lf 15906349229) (lf 14832738501) (lf 974935)) (node (node (lf 118208171548823) (lf 15033172052) (lf 118208171548823) (lf 118208171548823)) (lf 9002857884217955877012) (lf 9076798002144061472918) (lf 3383707)) (node (lf 121508719730843) (lf 139101174472877) (lf 122610245099679) (lf 3359063))) (node (node (node (lf 11208302727) (lf 117658213859356) (lf 11208302727) (lf 11208302727)) (lf 125905424130181) (lf 118211393151111) (lf 16040730801)) (node (node (lf 10134659219) (lf 13087719478) (lf 10134659219) (lf 10134659219)) (lf 16040583343) (lf 14966972559) (lf 16980599003)) (node (node (lf 1253401) (lf 138553498501216) (lf 1253401) (lf 1253401)) (lf 1107989974220062870) (lf 14832853147) (lf 3162411)) (node (lf 88521357615247) (lf 11732412989545260630046) (lf 123710025179345) (lf 3359079))) (node (node (node (lf 92919001325703) (lf 123155906297886) (lf 92919001325703) (lf 92919001325703)) (lf 95668787273862) (lf 114912455598217) (lf 111830139851395718072385586)) (node (node (lf 46732801187861) (lf 125357211287616) (lf 46732801187861) (lf 46732801187861)) (lf 97318390276241) (lf 14027399313) (lf 1139548161054703836)) (node (lf 7969714099905612644488) (lf 94298575369917379513745432) (lf 139103322218715) (lf 3277119)) (node (lf 35736342749209) (lf 12819226783) (lf 7315693605) (lf 3441021))) (node (node (node (lf 86321394720901) (lf 835619) (lf 86321394720901) (lf 86321394720901)) (lf 1532077) (lf 1695939) (lf 9224480056518695862450)) (node (node (lf 17044108140551) (lf 1597542) (lf 17044108140551) (lf 17044108140551)) (lf 12550856883) (lf 12544308434414017740820) (lf 8658067521)) (node (lf 120409073901723) (lf 35738221977629) (lf 53332690001951) (lf 3457353)) (node (lf 88521357631633) (lf 106115624304800) (lf 843817) (lf 117657408552976))))) (node (node (node (node (node (lf 1597573) (lf 86871619387416) (lf 1597573) (lf 1597573)) (lf 123705863954585) (lf 565315) (lf 893035)) (node (node (lf 774704907479523460) (lf 105564391079976) (lf 774704907479523460) (lf 774704907479523460)) (lf 128655344124076) (lf 1679437) (lf 958517)) (node (node (lf 47830836371475) (lf 16912449603) (lf 47830836371475) (lf 47830836371475)) (lf 93091568025198314593337380) (lf 12617996332616565440534) (lf 3187075)) (node (lf 981886983818403986) (lf 68723570810909) (lf 12913148743045081579550) (lf 3342667))) (node (node (node (lf 13221601413) (lf 138548666662936) (lf 13221601413) (lf 13221601413)) (lf 8265006124671624773776) (lf 918844288368394372) (lf 15906480301)) (node (node (lf 1187857) (lf 109963242962996) (lf 1187857) (lf 1187857)) (lf 4228243495) (lf 8707854109071898083468) (lf 2023607)) (node (node (lf 118208171532435) (lf 16912449620) (lf 118208171532435) (lf 118208171532435)) (lf 93696104730989123407855638) (lf 123709622395033) (lf 3375385)) (node (lf 8117414155484147122316) (lf 139100905906333) (lf 14966972575) (lf 3178845))) (node (node (node (lf 13355901063) (lf 138548935098396) (lf 13355901063) (lf 13355901063)) (lf 1026915284316102788) (lf 4899528773) (lf 15973613744)) (node (node (lf 12013723795) (lf 125356540198966) (lf 12013723795) (lf 12013723795)) (lf 35737416622097) (lf 12396576851988690042896) (lf 70926889607261)) (node (node (lf 10330428900450345582600) (lf 876646) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 35737953558553) (lf 9224371956933029675162) (lf 3359023)) (node (lf 8191075032088930599054) (lf 106115691372703) (lf 123709890896033) (lf 3482023))) (node (node (node (lf 110510650499205) (lf 11274616867) (lf 110510650499205) (lf 110510650499205)) (lf 97318121824421) (lf 936859236700815496) (lf 2007219)) (node (node (lf 86321931657349) (lf 13422362691) (lf 86321931657349) (lf 86321931657349)) (lf 106114751733905) (lf 6107603027) (lf 1139544861982818492)) (node (lf 1269787) (lf 12685107379) (lf 139103322218653) (lf 3506497)) (node (lf 18143888220177) (lf 96716463925156082222497824) (lf 1099008066820260036) (lf 83572547584016)))) (node (node (node (node (lf 106662426886276) (lf 100065759117336) (lf 106662426886276) (lf 106662426886276)) (lf 88521223381137) (lf 1614019) (lf 1941739)) (node (node (lf 25840603766799) (lf 11274977320) (lf 25840603766799) (lf 25840603766799)) (lf 11879686309) (lf 6241755205) (lf 7852564565)) (node (node (lf 47832446984199) (lf 123158724870216) (lf 47832446984199) (lf 47832446984199)) (lf 93091568025198314593222676) (lf 103367511432038389123694614) (lf 3293443)) (node (lf 85837127663780156267462668) (lf 103916399665309) (lf 123710025162959) (lf 3293521))) (node (node (node (lf 1105927) (lf 98966515908636) (lf 1105927) (lf 1105927)) (lf 811043) (lf 56630687899719) (lf 1957999)) (node (node (lf 7674638247921714299016) (lf 125356405981236) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 11879702695) (lf 14966989007) (lf 1056825)) (node (node (lf 118209782210711) (lf 14362173526) (lf 118209782210711) (lf 118209782210711)) (lf 105015642841239) (lf 123159866572952) (lf 3490073)) (node (lf 34636696870935) (lf 9298010295745849426076) (lf 12987084341976450695248) (lf 3318163))) (node (node (node (lf 22541666164743) (lf 100066161770526) (lf 22541666164743) (lf 22541666164743)) (lf 56628540137479) (lf 5436416069) (lf 958515)) (node (node (lf 1220629) (lf 138550679928886) (lf 1220629) (lf 1220629)) (lf 106114751783081) (lf 15101206735) (lf 114852675792889672658419804)) (node (lf 88520954929289) (lf 35737953542169) (lf 68725718605909) (lf 3506485)) (node (lf 8191210140077751713934) (lf 12953575583) (lf 1013431976714698912) (lf 3449251))) (node (node (node (lf 92919001391241) (lf 548899) (lf 92919001391241) (lf 92919001391241)) (lf 792726454291169416) (lf 745549) (lf 2023603)) (node (node (lf 702645114753925252) (lf 14362001475) (lf 702645114753925252) (lf 702645114753925252)) (lf 7084346957107568115856) (lf 14698602707) (lf 137455464202462)) (node (lf 10404369013426501148690) (lf 12819325083) (lf 1135030266232520860) (lf 3227973)) (node (lf 53328528777233) (lf 96718788228420168508112928) (lf 1099008066820014244) (lf 92368640737296)))) (node (node (node (node (lf 4630585349) (lf 109961363914776) (lf 4630585349) (lf 4630585349)) (lf 123705863938193) (lf 1613893) (lf 1941613)) (node (node (lf 96217938927759) (lf 11275124776) (lf 96217938927759) (lf 96217938927759)) (lf 11611185293) (lf 14027432133) (lf 16443547829)) (node (node (lf 118207768879251) (lf 15772221512) (lf 118207768879251) (lf 118207768879251)) (lf 1098981675319574692) (lf 8191327264458147414166) (lf 3449251)) (node (lf 86322065875085) (lf 106115557138589) (lf 123710025097375) (lf 3473749))) (node (node (node (lf 4764917767) (lf 13087506460) (lf 4764917767) (lf 4764917767)) (lf 125905692598437) (lf 118211393167559) (lf 16040714415)) (node (node (lf 1204243) (lf 138550545711156) (lf 1204243) (lf 1204243)) (lf 11745419407) (lf 16040714439) (lf 8389615675)) (node (node (lf 7896026205551489900690) (lf 15033221216) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 1107989974220161190) (lf 14967087323) (lf 3522845)) (node (lf 86441664369572614550798358) (lf 35738356146207) (lf 123710025212121) (lf 3490145))) (node (node (node (lf 79791760605864921497911300) (lf 109961766567966) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 100616656707719) (lf 110514274869385) (lf 1007699)) (node (node (lf 46730922074117) (lf 12885590080) (lf 46730922074117) (lf 46730922074117)) (lf 12953460911) (lf 15101206733) (lf 114852565098911132447113276)) (node (lf 119307280490633) (lf 4362543145) (lf 68725718556749) (lf 3506487)) (node (lf 35736342749213) (lf 105015642808479) (lf 128658163130562) (lf 3375485))) (node (node (node (lf 7379454313395251101828) (lf 14362001443) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 876591) (lf 1695949) (lf 1859795)) (node (node (lf 17044108140563) (lf 15301640259) (lf 17044108140563) (lf 17044108140563)) (lf 12282405043) (lf 12544308438262509879364) (lf 135255903944894)) (node (lf 120407060603027) (lf 9224227824150620029082) (lf 53332690034775) (lf 3293511)) (node (lf 53330676293657) (lf 106115557105825) (lf 843877) (lf 9664225296)))) (node (node (node (node (lf 10000343173) (lf 125354526933016) (lf 10000343173) (lf 10000343173)) (lf 123708011454617) (lf 97926681079912863791333380) (lf 15906676941)) (node (node (lf 783713206245908614) (lf 100067638165556) (lf 783713206245908614) (lf 783713206245908614)) (lf 15906218125) (lf 15906480325) (lf 974903)) (node (node (lf 100615582834823) (lf 15301640276) (lf 100615582834823) (lf 100615582834823)) (lf 1098981675319459988) (lf 9076798001593970114710) (lf 3326217)) (node (lf 6936696433977169445004) (lf 139101174472861) (lf 14967070879) (lf 3408215))) (node (node (node (lf 13355786375) (lf 123155772080156) (lf 13355786375) (lf 13355786375)) (lf 99517413499013) (lf 927851487757353094) (lf 15906513073)) (node (node (lf 10403094675) (lf 109963377180726) (lf 10403094675) (lf 10403094675)) (lf 16040452239) (lf 16040714383) (lf 16980598971)) (node (node (lf 10330320810210796666888) (lf 15301656676) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 9076653868811560468630) (lf 14967070931) (lf 3244331)) (node (lf 105014166282395) (lf 106115691405495) (lf 123710025179297) (lf 3457383))) (node (node (node (lf 110511187370119) (lf 125354929586206) (lf 110511187370119) (lf 110511187370119)) (lf 100067236438150) (lf 119310502109321) (lf 2023669)) (node (node (lf 83417800140907063963435012) (lf 12885737536) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 11879686313) (lf 15101206673) (lf 1139548161054703804)) (node (lf 972865490711134356) (lf 1531963) (lf 123709890977949) (lf 3326271)) (node (lf 53328528793625) (lf 7084410014100092207262) (lf 6778560549) (lf 3506557))) (node (node (node (lf 95118293082253) (lf 1925155) (lf 95118293082253) (lf 95118293082253)) (lf 1925293) (lf 1794255) (lf 2007157)) (node (node (lf 30238650343447) (lf 876611) (lf 30238650343447) (lf 30238650343447)) (lf 12282388627) (lf 102762974726246480931749908) (lf 70926889394241)) (node (lf 120409073868947) (lf 68723839311925) (lf 53332689936415) (lf 3162443)) (node (lf 106113677910173) (lf 869299194305052832) (lf 827465) (lf 123154966773776))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfaa35cc60d0d71 0x22124a7c1d7076a 0x14124a8c3570692 0xcf2218c4310af6) (w 0xc7a19ac3350cde 0xe8418ac3150cce 0xce219ec0ed047e 0x8e418a495385ee)) (q (w 0x1394284495581da 0xa5414b819e92af 0x1b3c32b84f692b3 0xf0c1e6828692b7) (w 0x17c035800e92bb 0x1434329850692bf 0x1436250808a8a0f 0x1b8a4b0c6970851))) (q (q (w 0xc22371c6e70cc2 0x1b9e178869101b2 0x14524b1c3970631 0x1e724b2c6a50b42) (w 0x1f8c3a949678fc6 0x50419387270ea7 0x1f624b4c0d905e2 0x25b63da896b8fb6)) (q (w 0xcfa4b7c5b30d9e 0xa1c1ec86f10572 0x25c63718393074e 0x17ae2f586630bdd) (w 0x50215fc2bf0141 0x19cc37745ef820a 0xda40c449738cda 0x1c9a4bac1a10352)))) (q (q (q (w 0x196c284497792ce 0x162c24249798caa 0xbc4193497b8b2a 0x1aec36e497d821a) (w 0x260627284fa92ff 0x4744c1c6a50a31 0x38c075800e930b 0x2626086850a930f)) (q (w 0x14724c5c4e50d46 0x10dc28bc5170cda 0x34c184451d8b1e 0x22dc30e88ae931b) (w 0x249c30e891e931f 0xf041e582869323 0xf2e10281628783 0x1e424c9c6bb0dc1))) (q (q (w 0x1d8a4cac79d0fc6 0x1f4c3c049978fb6 0x87c102885c9333 0x17224cec1631337) (w 0x1a544c9499f89b6 0x1eca4d1c3991343 0x265427e49a58fc6 0x1a144d4c505134f)) (q (w 0x1f2432e49ab89ca 0xf74143471d8e3a 0x26b63e7874c8f93 0x26be48785251251) (w 0x26bc29185271219 0x26764ce88da935f 0x267410f820710a1 0x10ec025499d82c6))))) (q (q (q (q (w 0x26ce1e786f29363 0xc944dac7530e91 0x26e61ed8334936f 0x26ee35383db0671) (w 0x1ed44dec7db0f25 0x270630e85e6937f 0x270e40789bb100d 0xc2a4d2c9a50f39)) (q (w 0x269428249c5868a 0x1ede3dc87b6938f 0xf9c4e4c9970e95 0x26ec45c49cb860a) (w 0x273e3e78794939b 0x16c24e8c5930a31 0x274e3428501137e 0x275646a852711b5))) (q (q (w 0x275e42b852710b9 0xa1a4ecc6bb0dbd 0x276e119823b1286 0x26aa4eec43b0a2d) (w 0x16444ee49ab8d3a 0x27862fb893493bf 0x1cca4f1c4db08d5 0x1a1427f47338fa6)) (q (w 0x27963f187d689ff 0xc3a4f3c1fb0389 0xf9c3278765135a 0x19bc18c43e79396) (w 0x27a616d82869397 0xaa615582a90649 0x71a155c2e90805 0x136c2e949eb83f6)))) (q (q (q (w 0x20e4293883e93db 0x271617889c493df 0xc16187864f0609 0x1b7a187c61d0dc5) (w 0x1b8a327c6670cea 0x1ebc3c249f18732 0x1e1613c84750e86 0x18444f9c633050d)) (q (w 0x190c1c6839d13eb 0x95c19d49f78dbe 0x27ee4ae840093f3 0x3a4fec2e907f5) (w 0x8cc18a49ff8876 0x280e31986429403 0x1a0c3584a058c3a 0x28261cc86e0940f))) (q (q (w 0x19342804a0b8d2a 0xf3c20044f989f2 0x1c4c3a2464d840a 0x26dc4e2474584f2) (w 0x26de178869f068a 0x9c2506c6a70671 0xd143584a0f8092 0xf3c0e64a118d3e)) (q (w 0x8cc4ae83fa9427 0x1a543704a158732 0x16944c24a17874a 0x28463438a10930b) (w 0x2866234849708d5 0x1d2a50dc28f050d 0x188c3714a1d8fb6 0x1ee43a74a1f8ad2)))))) (q (q (q (q (q (w 0x13f41858a218f32 0x28964df85b49447 0x289e34383510d61 0xcd2514c3a50631) (w 0xf4c1434a2b84a6 0x14065128500945b 0x288a512c7b90f31 0x87c4504a238d22)) (q (w 0x10444ff4a2f915a 0x24a410f88d893ff 0x28ce17482749463 0x84446d4a358476) (w 0x1a143584a378426 0x28ee2c489dc9473 0x1ef251ec293050d 0x19ec19d4a3f8fc6))) (q (q (w 0x1af42a34a418cda 0x291634e8a389487 0xcea523c5630b91 0x196c27e4a498d4e) (w 0x1d0e3a182789497 0x293610385990ba1 0x285a527c53d0b99 0x12742424a178ace)) (q (w 0x17442e984b50a6e 0x25c433386dc94a3 0x13cc0bb854692e3 0x295616f827494a7) (w 0x295e16d823304e9 0x192252cc2e90801 0x29763128a5b85be 0x284e10685991425)))) (q (q (q (w 0x1d2c19387150ea9 0x1a1c4e2834505e2 0x3a40b24a5f8d3e 0x21540074a618422) (w 0x298e2aa819090ab 0x28a2532c6a90675 0x9ca533c2f70d2a 0xe7c2014a6985d2)) (q (w 0x26b43ee4a6b8422 0xe1c3698309135b 0x29b634680d30aaa 0x1f62537c07102b9) (w 0x29c61f58997932e 0x592539c9ad060d 0x1c6c3d24a7581ce 0xc2253bc7590a1e))) (q (q (w 0x7944034a798cb6 0x29f635d86ee94f7 0xa1a53fc7cd0e15 0xc64540c3910746) (w 0x453f87829507 0x1f643694a7f88ea 0x25b43694a858e2a 0x1e0a544c5b5150f)) (q (w 0x19413a47cd8f9a 0x5d42b085469517 0xd041788324951b 0xe4c1d38286951f) (w 0x1c4638987109523 0x1d5c389c7b90f45 0x2a4e17e82868f47 0x13ea54ac6bd0cf9))))) (q (q (q (q (w 0x2a5e348855301ba 0xff24b6c96d0b69 0x271c2d94a99877e 0x2a6e4df85b2938f) (w 0x1b4a54ec37907fd 0x27241f54a7194e2 0x2a1c2d949c98612 0x191c1498640950f)) (q (w 0x25f6351897c953f 0x2a7c3164aa18686 0x1b0c1434aa38c82 0x1b464cb86d0954b) (w 0x13da398c71b0e61 0x35441749978832 0x2aa64e787dc954f 0x2aae369865709f5))) (q (q (w 0x1c5c38c87dd0f32 0x238cc74d0e9e 0x1c62385c70d0e16 0x1e5427d470d8d16) (w 0xc243ee865b0e2e 0x1c5e345870d0da6 0x1c6615a82af07f5 0x190c323849b0c59)) (q (w 0x1e560b981c88e9b 0x1b3a3ccc37f0e2d 0xbdc18b4aad8922 0x2ac61b8867c955f) (w 0x1e6606c834f0f31 0x3a3acc71b0eb1 0xbc41854ab385f6 0x1d4255ac0d90686)))) (q (q (q (w 0x904557471b8e36 0x2ade38683088ea3 0x1e641a7837f0cb2 0x2ada3ccc0d90d16) (w 0x1cfc13c4ab98d16 0x2aee55484fa8e7f 0x1a2c32886530d9e 0x1e0e3c18474957b)) (q (w 0xa1a55fc389050d 0x20cc560c3a1071e 0x195c3694ac391c6 0x1e4c3ec84f7158b) (w 0x1f6c39447d98e2a 0xa5418c474b8e96 0x1a4406c830a958f 0x2b2e00f82749593))) (q (q (w 0x2a9a3bec7c70ef9 0x18ac2f44aa781b2 0x7dc0f58832959b 0x2b464de8728959f) (w 0x2b560a38ad389fa 0x1c1638387050001 0x1c1e38a879309f5 0x142a38ac55309f5)) (q (w 0x1a8c08285ef12ee 0x154c2d9479389ca 0x2b661e486f095af 0x50230ac6151549) (w 0x13ea552c4fb15a2 0x8b45644adb95a2 0x1f3c3954ac98452 0x1f3e17e83768e57))))))) (q (q (q (q (q (q (w 0x2b7635183b50655 0xc8a56fc6bb0de1 0x213a191c32b0caa 0xbdc541432b8202) (w 0x19643694a8384b6 0xb940584ae18612 0x1f7c3a78ae095c7 0x7944254ae18d1a)) (q (w 0xe1c06e8ab695cb 0x1c341864ab78d1a 0x2ba600e81a895cf 0x1a341c381d9150d) (w 0x11d44cc87aa95d7 0xadc05545878b0e 0x2bb61b483aa9333 0x592050c2b70141))) (q (q (w 0xe1c4194aef80ea 0x1e8e3d1850a95e3 0xeb255fc395157d 0x26d41844af3852a) (w 0x2bde25685ca95eb 0x190a55bc559156d 0x29257cc6470936 0xb5455f4afb856e)) (q (w 0x20c257ec40107fa 0xa3c18b4aff81aa 0xa4c36f86751603 0x2c1604b80b29607) (w 0x1e12583c55909f5 0x4d20b4c16902d6 0x146a584c0050006 0x2c2e354812909e2)))) (q (q (q (w 0x2c36201828f0629 0x1aa41e485910de5 0x255c4ca84fa961f 0xe2c1cd82869623) (w 0x2c562cc86f29627 0x214256dcadb027d 0x27943de49cd939a 0x279655d86d28f7b)) (q (w 0x273607a81011399 0x9f417c8247062d 0x2c5e10c84029577 0x2c6602380490675) (w 0x290419c82b504b9 0x26542854b1b8cf6 0x594010831a963b 0xb5c2004b1f81d6))) (q (q (w 0x100c1e28b129643 0x2c4c54c4b238802 0x2c8c17182d7050e 0x158c26885d29647) (w 0x2c9e55486d6964b 0xff420182e30781 0x1efe3e387be9653 0x2cae267858f0ba1)) (q (w 0x2cb62c4855f0b99 0xce4157811f04b9 0x1ac53a4b2f866e 0x58c00f815e9663) (w 0xc641b28af29667 0xabc2004af38636 0xe5455f83c1166b 0x100c17083c0966f))))) (q (q (q (q (w 0x25c1604b3987fa 0x2afc59b83c105aa 0x100a59bcb39072a 0xf344ae8abf05c2) (w 0xa1a59dc22115fa 0x100c1df83c505c6 0x105c2534b3d87fa 0x1e4436b84f70c2e)) (q (w 0x14243ce87e30fae 0x21c40c855909ca 0x16442dd8b091036 0x15d42e0897b0b32) (w 0x1bdc200869b0d66 0xae415788210de2 0x2cec4a9833701ea 0x20141e286810d4e))) (q (q (w 0xe5c1ca8abf104e 0x209440a83790732 0x20341a5880f05ee 0x1a9c19b408786a6) (w 0x203c17b83c50e32 0x17061a9880d0696 0xdda3cec3bf050d 0xf2419b47d782e6)) (q (w 0x2c2617b897b8d4e 0xd4c406834b101e 0xd2c1e4880e9677 0x7c0108314967f) (w 0x2d0e1bb82869683 0x2c3a5a2c5910a29 0x1a9c4a94b478cc2 0x2cfc12e80451693)))) (q (q (q (w 0x203c04385c11676 0x20441a9834b101a 0xff2043c35b04c2 0x2d2446645c1843e) (w 0x10041578abf0696 0x2cd455f4b3b843e 0x1144c38905167f 0x24162e0821f1676)) (q (w 0x2cee30285fd1225 0x2d2e3408685124d 0x87c0af85271675 0x185430886f0969b) (w 0xccc20082af157e 0xcce5a68395043e 0xd2c19988cd167d 0xcce2e08905043e))) (q (q (w 0xad4198804504b5 0x241630e86de8b83 0x149c59fc605117d 0x87c12d803d02c6) (w 0xf2413085c1056a 0x96e58483330696 0x286a199c34b1199 0xd2c59f45c18562)) (q (w 0xa3c18f48cd8a4e 0x170250dc3950806 0x100c18c831f05f2 0x233612d88cc863f) (w 0xa1c1b889051575 0x100c07582b11606 0x233c1cc83fd063e 0xccc130834b043e)))))) (q (q (q (q (q (w 0x2d361a588ce9613 0x2ace18c8b411565 0x2aca5a7c0230bd9 0xe5c0748a610076) (w 0x13dc55486ce96a3 0x14dc24e857096a7 0x136c2e885d308ca 0x198c33c831696ab)) (q (w 0x198c33c831a96af 0x2d6615986f08cc7 0x17b25adc49b0ba5 0x840118b5d8cc6) (w 0x136c3234b5f8d2e 0x1914252808c96c3 0x2d8403b84df0162 0xb5c20082bb057a))) (q (q (w 0x1c46388800080ef 0x6340c8807902d1 0x164428b407983aa 0x2d8e30088c682d3) (w 0x261c0238b55167d 0x87c0b18a6102ca 0x2afa4c3c8bd0d8a 0x2d445af8ab300ee)) (q (w 0x9840af8a1b0076 0x1a5c4c388bd043e 0xb5c55f407796c6 0x38c4af8b3e9437) (w 0x233445e898700ee 0x2d3203bc3330696 0x1de03b8b090d2a 0xcce1e28b35066d)))) (q (q (q (w 0x2b6203bc25b00ed 0x2afa12dc6610cbe 0x23362018401078a 0x9724afc0970399) (w 0x1bc419b89878c66 0xf645164ab38d4e 0x1a5c121831a945b 0x2c2615c833695b3)) (q (w 0x1a9c35d83d90de2 0x254c15a833a966b 0x1afc1438b3f85ee 0x17f446f4b4d8cd2) (w 0x2b1e563831a96a3 0x2d425aac5911305 0x4ea03bc07706ae 0x1da25afc0050006))) (q (q (w 0x28b44a947698ed6 0xf245a44b638d4e 0x2d9655f83fa9693 0x2a0203bc077010d) (w 0x2cd617b8087966a 0x4da5b3c6150de1 0x100209bc1390012 0x3ba09cc20d0782)) (q (w 0x1da5b4c0090006 0x1394583407786ae 0x1a9c56f4b6b8d02 0x187c21085e696db) (w 0x2dc62fe88b096df 0xa1a03bc07706a6 0x2c1a5b9c39d071a 0xeba5bac69101ba))))) (q (q (q (q (w 0x2b7a1d7c27b0502 0x1bc25bbcb730566 0x6bc0c64b798cea 0x2c462728b10835f) (w 0x57a39cc76b0e71 0xd2c44f4b7b8236 0xd6c4064b7d86a6 0xe0c4184b7f86a6)) (q (w 0x18cc30a4b81919e 0x210a5c1c6f70de6 0x1bca5c2c94b0706 0x196435983270762) (w 0x11d43e6876e970f 0x46c4dd476f883e 0x1f245c147cd85ee 0x219408688ce8f93))) (q (q (w 0x233450d8b3c9713 0xe541718402919b 0xa1c1ea86f29717 0x183c36f4b8d8c2a) (w 0xff418c831f0cea 0x19a437b431f8732 0x43446446f58dea 0xa5c12346f790c2)) (q (w 0x12fc15f4b8f804a 0x1436013850c857f 0x28257dc04115f5 0x10442214b918082) (w 0x10fe208843e8887 0x10a22ebc4150bad 0x103c4b04429881e 0x109e207842692c3)))) (q (q (q (w 0x110228ec5210a39 0x183c31644418822 0x258e07489628c5b 0x94230dc6070c35) (w 0x101c20f42518456 0x10d62048434883f 0x2712373c3430dcd 0x14844ef49c58d0e)) (q (w 0x2ad63488ab493bf 0x10c2566c6931599 0x1a1c4db44318d42 0x2b760868adc936f) (w 0x2c0a583c68b160d 0x103c5284b038746 0x273608289cc94a3 0x2c6a59cc2091671))) (q (q (w 0xd0c4b44b1b8cda 0x2bae2aa8aea92d3 0x2cda541c6951505 0x19445c34b378412) (w 0x25c635d8970970f 0x2387c70f0001 0x1c8405d40018e12 0x1c2639e82788177)) (q (w 0xab213cc74104f1 0x1dfc23a42ad8e8e 0x1cf63c084748e43 0x125223ac78708e9) (w 0x1f2c32e44958f12 0x1ae63ea86b88cbb 0x1972156c7e30559 0x1f1c24a465d8fb6)))))))) (q (q (q (q (q (q (q (w 0x1cbe3dc872e892b 0x1cda05dc7b90175 0x1f4438447378ed6 0x1c863e887208e13) (w 0x1cf2000c7d30001 0x1f143b8473d8fa6 0x1d1e3e2878c8e83 0x1dca13cc7c504f1)) (q (w 0x1ebc3bb476b8f5e 0x1dce3d7878e8ee3 0x1d7a387c7af0e1d 0x1d8439a475f8ec2) (w 0x1c7e3b0871e8e6b 0x3a23ec47d001d 0x103c00744138826 0x1d86438800e881f))) (q (q (w 0x3a3bbc903001d 0x10440074405880a 0x105620a800e8823 0x3a23cc479001d) (w 0x222c00744838906 0x1e0647c800e8eff 0x3a3c3c8e9001d 0x234c007478991da)) (q (w 0x1e3e484800e8f1b 0x3a3d7c8f1001d 0x23f400747b9917a 0x1f1e40a800e8f8b) (w 0x3a3e5c8f5001d 0x1fe400747d1914a 0x3e41b800e8fa7 0x1212006c00d0909)))) (q (q (q (w 0x2c2424007800e 0x121634a8b028017 0x25c21f8c3f116ed 0x4543c647d58d4e) (w 0x289457047db823e 0x3742ac86fd16ea 0xdf41bf88468fc7 0x2b1c01082468ff3)) (q (w 0x109423648158636 0x103a438c4db106f 0xc9a445c11f022a 0xc9a452c3b5021a) (w 0xb7c1d448bd8eb2 0x1b8c36e86490d7e 0xeb21d4c6930c3a 0xc6c2f482f90c42))) (q (q (w 0x8ec34b8663062a 0x187c26b864091a7 0x162c2ca800a91d3 0x8ec17d831a91db) (w 0x23d65168a0c91e3 0x199c559811f1419 0x1a0c48f48f98cc2 0xd4444f46838d0a)) (q (w 0xaf41ef48fd8692 0xf7e35d8a7d0de6 0x47c445841108d1 0x8e418d4903822a) (w 0x244a484c69505ee 0x242a4b8c5ff0bee 0x255a570c91f0bfe 0x133c2e44b038d3a))))) (q (q (q (q (w 0x2bd44be4b778b2a 0x2bd61da834105e2 0x2e4e08f81150efd 0x1f425cac6fd0d61) (w 0x10025cbc11f022a 0x2dcc1f88b99879a 0xb54170879c87e3 0x10023cec40307fa)) (q (w 0x2dcc16a8b9b878a 0xfc41fe479d8f3a 0xac415d80aa87e3 0x2e7e0148316973b) (w 0xa1c55dcabb05f2 0x100c1fe84850562 0x2e3c0d44ba1863e 0x139c53f4b8f862a))) (q (q (w 0x2b4427c44e989d2 0xc225d1c14714ff 0x292e50e89bd1496 0x1c5e38b86591571) (w 0x2e8255cc6bb0de5 0xc625d0c3990d2a 0xa1a55dc2f91576 0x146a5d2c2e105aa)) (q (w 0x15e42d94ba78ce6 0x1f5e17c87d68af3 0x2a325d4c4a30ad9 0x167635e859d09de) (w 0xbec27881270199 0xc9a546c0e502e2 0x2ae207cc0f905ea 0x2ae25d5c6a50b4a)))) (q (q (q (w 0xf3c4274bad8d4a 0x152c2bc4baf8792 0x34407b81409763 0x196c329832681ef) (w 0x1c9c4de875309f6 0x2ece07f81410e52 0x2ed62d283cf1759 0xb8625082e10119)) (q (w 0x5125dbc4a10119 0x343c64bb981fe 0x2d25ddc0070016 0x13ea5dec07d00ce) (w 0xf3c1ff4bbf8a92 0x24c03f80aa9783 0x2f162a489929787 0x13e02780fd0289))) (q (q (w 0x16d207ec12d13b9 0x9e43ae4bc78aa2 0xffa1b0c3610776 0x18343674bc98762) (w 0x2f362d185169797 0x13da5e7c6b70da5 0x27625e8c40b080e 0x2f564ae8bd38c4a)) (q (w 0x1e2e26387210f15 0x2ae25ebc2f70631 0xae45404bd987b6 0xe545c14bdb8c22) (w 0x2f2a5eec3c907f6 0xdec5e74bcb8c0e 0x2f7e0ff8bc0979f 0x14602880d7028d)))))) (q (q (q (q (q (w 0x2f861cc8397108d 0x2f8e34a839917ad 0x1bca5f2c3c907f5 0x1aec1ed86a50b4a) (w 0x2fa62d2886497cf 0x2fae34a839913b1 0x2fb634a8399155d 0x103a5f7c4dd08cd)) (q (w 0xecc1f54bf1805a 0x2c3c04bf386f6 0x254a5fac007001a 0x238c5dd4bf78d52) (w 0x1c0437d88e49777 0x21945f489b297f3 0x2fa607f83289367 0x15b25fdc63114f9))) (q (q (w 0xe8c5e94bfd8a6e 0x342084bff8d2a 0x1224245895a9803 0x2e0c17183fe8913) (w 0x24fa601c3cf03fe 0x24aa602c6010bfa 0xb8c5c14c078c02 0x2f7635383c917ba)) (q (w 0x34003800b0f5d 0x1d741de49319262 0x2ffc51686f2877b 0x139c27b475d8d76) (w 0x30264ae8b8289cf 0xb8c16b895d16cd 0xbb410483fe96cf 0x303635f86de9817)))) (q (q (q (w 0x25ac27b85db0d9d 0xaf45c64c0f937a 0x30465ff8bad14fa 0xa1c54086250dbd) (w 0x3dc028870a9827 0x2c5f8404f809e 0x1c2e1ee8b8281ef 0x1bfc2aa838314e1)) (q (w 0x1b4636883ea94e3 0x26ea60ac5a510a5 0xaf455f4c17825e 0x82459c8b3715fa) (w 0x2bf62a885b28413 0x2cde17182d7050d 0xc6a59ccbff12b9 0x2cdc1fd4c198cea))) (q (q (w 0x30762a888ce9837 0x300621b843b1801 0x11a260fc42308d9 0x13e2610ca190852) (w 0x184c2eb4c23937e 0x11ac01184628baf 0x309e2898b1a984b 0x30a62d989bf09f5)) (q (w 0x145a5cfcb9f0631 0x305a615c43b0262 0x18c45514c1785ee 0x30b631986f09547) (w 0x30be31983dd0de1 0x306a618c0ff10b5 0x15444474c1b9576 0x30d65e888ea9867))))) (q (q (q (q (w 0x186c20f876b0f85 0x186420d895a8ed7 0x256e4b589bd0d12 0xcda61bc25f04dd) (w 0x185c36c4c3984a6 0x15442aa883a9877 0x30fe2cd8514987b 0x1ac43288653181d)) (q (w 0x1ed2621c7631883 0x1a6c3584c419882 0x2c42623c8fb188b 0x3140c44c498d0a) (w 0x15cc23d856e9897 0x31362be884a8ae7 0x313e2be86a51121 0x2c4059801d0119))) (q (q (w 0x31460f88ad68163 0x314e2cb84cb0ba1 0x221262ac4b50885 0x2e8444183450792) (w 0x17c3bf4ba19136 0x57c0b180e318af 0x1a5458f8b9318b3 0xd444a8888305ee)) (q (w 0x18741b886de98b7 0x100c1588485050e 0xdc6349889b0732 0xa3c36f86710bd1) (w 0x2dcc14384030c56 0xd1444283c5077e 0x2e8434983711106 0x149c44d8c5b110e)))) (q (q (q (w 0x58c0708c5686e3 0x12165988b9302be 0xd4444283c9110d 0x3ac0b24b31868a) (w 0x315e62c8ba180d6 0x11a461089610bd1 0x100c149828f16ae 0x25742e8839509a2)) (q (w 0x11c4488b110aea 0x20b43bf85590242 0x223c07480e30296 0x3d4340889b019e) (w 0x315c5c988850d3e 0x52e29388831742 0x25864ae83951619 0x2e4c4a888870296))) (q (q (w 0x2cc44418ba118ae 0x149c44d8371113a 0xc7e34a831e8297 0x220c1fe8a1b0801) (w 0x22144a88345110e 0x57c0b2806b1726 0xdc60a585271136 0xff420082b3157d)) (q (w 0x224462485750dea 0x1564090869f110e 0x20b43bf888512a2 0x3a40718b9301ea) (w 0x220c4478ba118ae 0x33c0a585271136 0x1a9c597437186e2 0xebc148828706ce))))))) (q (q (q (q (q (q (w 0x1b1444d83fd0802 0xd444428887090a 0x149c1b88301068a 0x2db444243718296) (w 0xe641598883068a 0x221c1fe840116e6 0x52c1b8889d18b6 0x2820a5c5271136)) (q (w 0x71419a81c9097a 0xd4405f8887078e 0x17c03888830efe 0x2ccc0af816318ae) (w 0x17dc44b40a18236 0x1a5c25ec89506e3 0xc6444d80869437 0x21e0a482f71436))) (q (q (w 0xa04353825d066d 0xc640438af3075a 0x87c0a4811f158e 0x21e50d82f70426) (w 0x3ac3bf8b1913c5 0x23d4563815301c6 0x286c17b889b0d4e 0xd442938883010e)) (q (w 0x52c10f888712a2 0x52e01e877e810f 0xfc2140c61d0db9 0x254a1f8c3c90d4e) (w 0xbdc5798ad91726 0x17ec44b4af38d2e 0x21e0438b0d911a 0x2cc644685ff1129)))) (q (q (q (w 0x221262bc6570dad 0x4744e84c59868a 0xbfc0a549d18a46 0x2ccc19c83350297) (w 0x187c3244c5b8246 0xcec01e816098bb 0x26942844c5f9726 0x146c44849a58b66)) (q (w 0x318e091851898c3 0x31962ba857d1122 0x2762633c4c51119 0x18cc5b983fb0c76) (w 0x195c5754c6995be 0x814416884b16ea 0x195c5434c6b8422 0x26f43488b75070e))) (q (q (w 0x31b62a885b30f6a 0x1aa40918c5b02c5 0x141422384f698b7 0x316c44884e50d3a) (w 0x31b44168485111a 0x1ecc4de896718d6 0x154434885b30f6a 0x212c0678b7a888f)) (q (w 0x2244272857d09f6 0x138c632448598b6 0x20b44258b75189e 0x1a442428211040a) (w 0x309c28b44858aa2 0x224463281231856 0x814425857d189e 0x31344484b7b8aea))))) (q (q (q (q (w 0x2dec62d80a1184f 0x1ed42da84c5111a 0x15442238485137a 0x28644780871126) (w 0x2ae2242c89b07e1 0x1214102884b189e 0x1244c344858aea 0x146c19a8adf130f)) (q (w 0x139444886a90246 0x1ed44de8a9709c6 0x1214108882d15ae 0x28444e83f11126) (w 0x28644780871136 0x121610d889b0f39 0x26e40b18b330295 0x15f4425811b1376))) (q (q (w 0x2244242889d088e 0x2843f7821b18b6 0x28644780871126 0x39c0a5c06302c9) (w 0x7640f1882d0fde 0x7445c9811b1096 0x97404b81c4888f 0x7640f7884b0fde)) (q (w 0x1dfc07080bf105a 0x57c5998335007a 0x12160e8844702c6 0x1a9c3cec8f918d1) (w 0x226c05086fb113a 0xf240438893090a 0x2841a888868143 0x121602f84128143)))) (q (q (q (w 0x91a050c0a118b1 0x3144b189590d2e 0x2d0418a877f05f6 0x29841cb815f0076) (w 0x269247cc0e90422 0x212c272869d0afa 0x48c08d84471122 0x1074273444781ea)) (q (w 0x2443a187850e1e 0x6dc5e78035011e 0x26f44b5895b0372 0x1eec3da81670e72) (w 0x16cc05b80cd0512 0xc54632877f048e 0x2b0442587ef1682 0x7ec10783b1007a))) (q (q (w 0xcec59f816103a2 0x2544223815f0672 0x1a5444e85510df6 0x226c32f86650cce) (w 0x224c44c888910ce 0x23e444380e9010e 0x225434780a11106 0x15f428c8890806b)) (q (w 0xbdc4a8408f8aea 0x221c0748161102a 0xd4050888311f2 0x154444e4035911e) (w 0x25443808a67088e 0x223c0438893006a 0x220c47c888701d2 0x2b645c940358142)))))) (q (q (q (q (q (w 0x221c074895105ee 0xd4050888311f2 0xbdc5638b62836f 0x3a444d81b712a2) (w 0xd434b88f9110e 0x224201ac0a11106 0x15f4627808f09e2 0x6e6031877e836f)) (q (w 0x57c0b281130232 0x4640b1470f8406 0x1dfa3a1c0590406 0x1d0c38780eb01c6) (w 0x89c03181608e1f 0x145a3a1cb3301d6 0x6dc44884131632 0x23e2ba857d011e))) (q (q (w 0x13ec27184e518c1 0x205662f8b19019e 0x89c0388af31661 0x38c0af81611506) (w 0x1ed44de88150efe 0xcec59f808f15ae 0xbdc34281f11136 0x154c22387431096)) (q (w 0x1a9c1f08893105a 0x28444189510f9a 0x1c0401a8087111e 0x306a047c0871126) (w 0xe6459c89d90c3a 0x1d0e44e84478d2a 0x276240ac89b0df6 0x226c22348f98c3a)))) (q (q (q (w 0x25664ae83fc888f 0x1c3c3f7495b9716 0x1c3e0ec81ef1096 0x212c448857d1605) (w 0x3d4089811714c3 0x2bce0868b029507 0xe2444a86970631 0x166c44b81850bee)) (q (w 0x1a9427880cd0a32 0x212c0db8af31122 0x2d240af8885040a 0x2cc63bf82fb1506) (w 0xc542f483791875 0x1a5c56c82430cf2 0x20b42a984bd16f7 0x111c44e888f0d0a))) (q (q (w 0x23c4438893102a 0x21c01a80a11106 0x298261dc7b512d6 0x298607a81190242) (w 0x29840b0805f1619 0x1ecc4b38c3b1662 0x223c01a808f110e 0x21c44980a11106)) (q (w 0x146c21d8b0c9663 0x22442718a610d4a 0x38c5b58b070efe 0x259c59880cf01d6) (w 0x20b43da87b3137a 0x224c223889d111e 0x220c01a808f110e 0x2232271c0870142))))) (q (q (q (q (w 0x15f4262889113ba 0xf2c10d884b0fde 0x1fba4eec57502c6 0x16402f8b3198ce) (w 0x30ee53089dd93ba 0x6dc0af82051095 0x1ac59841b781c6 0x3ac59981610436)) (q (w 0x12f20dbc1b70efe 0x1fbc262888d106e 0x1dfc261821b029e 0x16d461d81b71506) (w 0x1c3c2718ad70aa6 0x220c40a8035105a 0x223c04788870142 0x2cc241bc0871126))) (q (q (w 0x20dc0b28ba100c6 0x6dc541877f01d6 0x138c2da8ad71876 0xd4416870f0aa6) (w 0x23c4438815111e 0x21c44980a11106 0x2a0e0758b7a906f 0x2cc60898117184d)) (q (w 0x1dfc08c8121184d 0x154c25e8a831662 0x2b5c223889d0d0a 0x20b4387888f09c6) (w 0x23c4438815006a 0x21c44980a11106 0x111e41b879f12d6 0x16d422389dd036d)))) (q (q (q (w 0x20542a984e315ae 0x20b4387808f110e 0x224c0508883006a 0x59201ac88f010e) (w 0x2542047c15f0076 0x1932050c8870f9a 0x221c44d8abf05ae 0x15f442587cd12a2)) (q (w 0x149404388931122 0x221c1e783fd006a 0x15f442587cd12a2 0x149444880871126) (w 0x226c4ac41b7806a 0x269408d8ae4888f 0x21c449870112a2 0x224434e888f09ca))) (q (q (w 0x138e07a80350a4a 0x8fe18a823f088d 0xde41cc86d91139 0x25ac44a85db047e) (w 0x14243cf89bd09ee 0x8fe27286850d3a 0x8fc34b824316b9 0x1e7c4de84f7082e)) (q (w 0x1394342869d0a12 0x22741cc895a847f 0x138c443823f0df6 0x226c0ad80f5036e) (w 0x224444780871126 0x6de03580350a4a 0x1c0437d8743110d 0x2bcc425423f9136))))))))) (q (q (q (q (q (q (q (q (w 0x4f41f0820506ba 0xd42928891111e 0x6ac26e8226888f 0x111c44383490222) (w 0x1d6c39180df0316 0x438284670e4a 0x13dc27d84170172 0x10ac01b89bd12ce)) (q (w 0x16cc4e387b50f66 0x4f44448867134a 0x1a7444784e50d0a 0x8fc18085251122) (w 0x440438893006a 0x460db81d100d6 0x15f442582050141 0x21c44981b70022))) (q (q (w 0x4601a85251122 0x221c1218211171d 0x299c1d28951062a 0x15442a9889d105a) (w 0x21c44980110a92 0x268c4434011911e 0x22744168a6712a2 0x223c2a485510aa6)) (q (w 0x119a01bc0871126 0x13dc2d784170986 0x259c2be89bd0f66 0x11c530884b0f3e) (w 0x1a1402f815b0232 0x8243f740a189ca 0x26940ec81ef1096 0x8fc34e84e51136)))) (q (q (q (w 0x1c143b6841e8173 0x1b6406d849101bf 0x26f44b587d909f6 0x1fbc0f785b30f6a) (w 0x3d4087815b00e2 0x111444488670172 0xde411f84e50d0a 0x1b6205cc399113a)) (q (w 0xafc37a40db92da 0x212c0ad81cd00e2 0x15d42be8b3112ba 0x258c563882d0172) (w 0x226c2ec86970632 0x2843bf82fb016e 0x223c2928891047e 0x4444284bd1126))) (q (q (w 0x2de0438035006e 0x1dfc05b81151691 0x1494448888f0142 0x21c4498035047e) (w 0x205bc0370022 0x1d6c27b84fb0032 0x42c3da835d137a 0x26942d9810d020e)) (q (w 0x744102884b0afa 0x222443383e1016e 0x223c2728685027a 0xc0429288910d3a) (w 0x21c4498035047e 0x1f344254037806e 0x2b1a05bc8910afa 0xbdc44d8b631436))))) (q (q (q (q (w 0xdc44389511726 0x2dc2d940118022 0x1ed411f895103e2 0x20b42a984fb137a) (w 0x1a14043889301d2 0x223c292889109ca 0xde01a8011019e 0x24c05982e10159)) (q (w 0x130c3f7884b08ce 0x16bc21581ef03b2 0x2de41685050b66 0x73404d8abf07f9) (w 0x15d42be884b079e 0x1ed401b8887016e 0x13ec3c889bd12ce 0x38c416877f0aa6))) (q (q (w 0x5340ab80eb01d2 0x8fc00880cf02aa 0x1a1404388931136 0x224434e888f09ca) (w 0x972008c0350a4a 0x7340208037856e 0x81408d89b90173 0x15d42be8baf1096)) (q (w 0x221429288911126 0xcd401b81c4820f 0x20b40ec884b078e 0xde3bf80e1017e) (w 0x2c4c0b98b3707f1 0xcd4020825913ce 0x2ca085c89b078e 0x1fc05a410f85da)))) (q (q (q (w 0xcd41df8287174a 0x1fbc0878041012a 0x2dc085884b03c6 0x130c233802b006e) (w 0x14142d985af0856 0x1e444de89670f6a 0x33c0a6815709f6 0x223c27286851136)) (q (w 0xde29288910d3a 0x23d204ac3c90671 0xbfc44d825d04f6 0x1dfc17f897b0efe) (w 0x224401b80a11726 0x29205bc88f0a4a 0x2d423382d50972 0x1f420b84c3015a))) (q (q (w 0x20b43f784f70b5e 0x3740f189bd0f66 0x2694425879f12ce 0x3d408d85091892) (w 0x28405b806b02b6 0x223c2728685006e 0x220c29288910d3a 0x1ed44de8a96806f)) (q (w 0x74410885b3105a 0x13944498107006e 0x220c44785251122 0xf243ce4037910a) (w 0x226c37d889d0d4e 0x2b610883fc8143 0x227441683c9073e 0x28401b85510aa6)))))) (q (q (q (q (q (w 0xd441a28887110a 0x224c44780111106 0x465868035010e 0xd631082410bd1) (w 0x265a01bc3cf07f9 0x18c0ad40a18d1e 0xaf458440b781ce 0x42e072877e820f)) (q (w 0x43e00883591015 0x8fc088c3551105 0x31a20abc0111016 0xd3444241b79672) (w 0x8fe022825c838b 0x2a1c3bf8379173d 0x13ec44886570252 0x3543da89bd16d6))) (q (q (w 0xbdc34081eb15ae 0xd54441834d110a 0xb5661980111016 0xe5c5eb8b9f0215) (w 0x11444782d5105a 0x1a5c5a482f712f6 0xd541a68883110a 0x444058371112a)) (q (w 0x42e0ab810f110e 0x55e1e486a718d1 0xd3444188850d2a 0x226c085889d06aa) (w 0x43c44380111016 0x2f4022877e8217 0x221a087c339066e 0x41c30a42d586b2)))) (q (q (q (w 0xb8651686f50de6 0xd7600882d51015 0x42c1b8c57517b9 0x220c1ae834d110a) (w 0x42e008880b06aa 0xbdc5cf810f17ad 0xd345a38884821f 0x42c44980111016)) (q (w 0x4041b88c4886bb 0x3541ae88910d3a 0x834416884b0ab2 0x224c44d8b3d0432) (w 0x223c34a889d0216 0x44405834d110a 0x2afc083825a86bb 0x199c1a6888506ba))) (q (q (w 0x44405889b0cbe 0x156406a8b1084b7 0x164434d8891111e 0xb8407a88970aea) (w 0x42c4498b490d4e 0x1a041cb882d072a 0x221417b8399113a 0x226c008880b069a)) (q (w 0x19d458086148217 0xf24353810e86bb 0x96c008880b038a 0xabc12e410b8216) (w 0x71626d8648821f 0x44405810b0221 0x4461d087508217 0xb5212dc0ed15b1))))) (q (q (q (q (w 0x42e008880b0216 0x148416ac4db0ba1 0x14cc29a84fa86e3 0x8ac1168324888f) (w 0x138e082850a864b 0x137c22980550fed 0x14ce20384090986 0x1a7429ac34d0d61)) (q (w 0x1a141aa86b08d1f 0xff41b785c08e0b 0x76c5dc470f8806 0x5cc3fb885300a6) (w 0x1c8e4808b3705da 0x502392c701144d 0x7ac2a9874394fe 0x1a453a475b81aa))) (q (q (w 0x15443458bd08edb 0x205606981408f3b 0x20de06a855309f1 0x1a8c205840909c5) (w 0x1a2c2ac8bd092a3 0x25b6510830892b3 0x265e34380dd152e 0xf344dcc6330de9)) (q (w 0x20d44cb88ea938f 0xbc42058379073e 0x241c29e8993068a 0x279e075840493bb) (w 0x15144ee8a091145 0x30224eec9070a7a 0xde43718a1b8c4a 0x13f43cd871b0612)))) (q (q (q (w 0x2986203840b1202 0x240453ac9c7050d 0xe7c0d484050106 0x20d4108817702f2) (w 0xd1453080cf01ba 0x1a5447588a305e2 0x241c4ee865f0cfe 0x1ac24eec53d0a82)) (q (w 0x2b9637d8a7f8d02 0x2c2634f8b01868a 0x239c03a8a571811 0x2b941a580110bfe) (w 0x1a7c480869711ee 0x2c044514b318cbe 0x2cc634f8b311603 0x23ea5a3cb0913b9))) (q (q (w 0x2e3e47b8b7b8bee 0x2a0c20280bf11e1 0x28941a580110fbe 0x1a7c3ce855115ca) (w 0x2692541c6fb0d02 0x4345c9c57d03b2 0x2e3c54188ea974b 0x228c2a089dd1662)) (q (w 0x3140af49dd968e 0x2a0e5d08405017e 0xafa598c69f0d61 0x284c1e786f509be) (w 0x142c4c580f510a6 0xafe205840912ce 0x5d40bb813b02b5 0x13406780dd106a))))))) (q (q (q (q (q (q (w 0x1de43c8845309fa 0x239c2e784c3057e 0x148c29388ef11d6 0x102c20486870b9a) (w 0x23cc10f869f080e 0x22ec2a0853d13ba 0x222451a88f68277 0x114c30285ff009a)) (q (w 0x20d215fc4070812 0xc7c0ba890712b2 0x13f44c580cf10a6 0x1dec3bc89bd12ce) (w 0x23ac4738685057e 0x130c291852711de 0x102c20485cf0b9a 0x87c29e8541080e))) (q (q (w 0x2774479813b1146 0x20c53a413b9176 0xe5c10c84050352 0x35441a817702f2) (w 0x24043c884fd019e 0x14f42a084070816 0x1a9460444538d0a 0x101407681a90106)) (q (w 0x24040bb83970432 0x2eca041c53d0a82 0xec41e7885303a6 0xd342ac86a50de6) (w 0x241a0bbc0d50d0a 0x20c41a81771416 0x23bc29e85410a8a 0x23ac229896712a2)))) (q (q (q (w 0x1c7436486e68107 0x13f43cd87910e36 0x101c20588eb01b2 0x1a1c178869f081a) (w 0x4ec40980831146 0x14842e444539176 0x17fc473877b89b6 0x23bc370869311ee)) (q (w 0x259c373895106f2 0x13f43cd87910e36 0x1a1c203840b01b2 0x114c48388eb12b3) (w 0x228c29e85410a8a 0x22ec09d88130106 0x1c1638288ea88a7 0x1a7c04188a308a6))) (q (q (w 0x20e09d88131176 0x114e18480d31069 0x204c45d869f0e09 0x1a7c572498b8276) (w 0x241a505c34d13bb 0x228c5058a759346 0x23cc45d853d1316 0x4ee09d88130106)) (q (w 0x1b84371865f1435 0x1bec4e3890716e6 0x240404188f30276 0x20e29e85410a8a) (w 0x1a7c09dca3911d5 0x286e38083491317 0x2d1e30e85ff11ed 0x2e3a09dc7010275))))) (q (q (q (q (w 0x15145d0c6dd0c3a 0x8ec18e4bb98a7a 0x309e34288ea97af 0x241a619c3491661) (w 0x137c2e74c3b9772 0x3d42918518989b 0xed4452832711de 0x20d40bc83de989f)) (q (w 0x1d544de84fd01ba 0x101c2058853189e 0x23441a4869f0a86 0x14f44ac881305e2) (w 0x313e45d85450a82 0x149c62cc5ff11cd 0x204c62782070b9a 0x15142a0853d12b2))) (q (q (w 0x136c4734c4f9176 0x23dc62788a298b7 0x19fc349869511d6 0x286c4798c3b0cbe) (w 0x20c46888bb120e 0x1a0461988ba9877 0x20c4688c3b0dfa 0x29fe37e8a7e8107)) (q (w 0x1bf461dc6811865 0x102c204898898bf 0x24044dc8c129313 0x180447b4c618d76) (w 0x8ec18a4c659112 0x31ae2fe88fa98cf 0x286e4688a1b11e5 0x22ea637c3490d61)))) (q (q (q (w 0x2d1c36e4a1b9436 0x2bde2c78af698e3 0x60c003808512e9 0x2bdc042c901080a) (w 0x16445aa8515018a 0x25d635289d10a46 0x84c0c180c516a9 0x1a9429189d112ea)) (q (w 0x84c103818292eb 0x163c26785ca93a3 0x164c2e64af7810a 0x13c44e88af718e7) (w 0x60a4bac52312ea 0x10144e880e718e6 0x25d62918975017e 0x2bde45189a1120d))) (q (q (w 0x1d644a7897d0706 0x2bda4a7c3b50ed2 0x1d644a7897d0dfa 0x142a4a7c3b50692) (w 0xda4086894f0f4a 0x81c41a818510a6 0x1a7c20584090426 0x2124a7c97511de)) (q (w 0x18144444085801a 0x1a639c06915ef 0x291263ac4d7099e 0x173a63bc8d10692) (w 0x14142ba890118ea 0x23bc4a7840b0812 0x1a7c50d88d112ea 0x3263ac0831176)))))) (q (q (q (q (q (w 0x15d42e784d7099e 0x102c48084090a0a 0x23bc63a84050d3e 0x234450d894f12ea) (w 0x2124bac8bb0106 0x174c5bb859909ae 0x1b72042c9010b9a 0x17fc5a388f70d26)) (q (w 0x21463ac52711ce 0x33c37e89070d76 0x23ac34284fd0d62 0x253c4ba879f137a) (w 0x1a7c04184070816 0x286c45d88d10692 0x253e2fd88fa810b 0x31e6293897591ce))) (q (q (w 0x31ee31885950de9 0x60c0c2800d06de 0x239c26d8a4d18fb 0x241c2b38563129e) (w 0x31f263fc9010dfa 0x2f4263ec5670ac6 0x1a1434f8989132a 0x32c06285189903)) (q (w 0x164435285d113a2 0x29344298c8111de 0x3400384049907 0x13fa643c4cf190b) (w 0x1ac227fc3091442 0x21463fcc7918fe 0x1a7c46883491436 0x21661380831176)))) (q (q (q (w 0xda450dc36f07f9 0x2fc0cd8c89830e 0x1a4c4824c8b843e 0x3222646c8f7120b) (w 0x1c3c18a4c89843e 0x323e07a815a8e1f 0x1e444b3850b18e6 0x148c5e888e711de)) (q (w 0x1a1420584090a4e 0x133c6414c91843e 0x32242b280071922 0x152434f8901080a) (w 0x32044294c899916 0x57a649c8ef1923 0x32560628c79043e 0x23c264bc0dd0611))) (q (q (w 0x32546444c998d2e 0x2bda644c8eb1916 0x1fdc10d815b00de 0x15ba15fc2bf098a) (w 0x214c1028171063e 0x2fc47585491902 0x1a541c68318863f 0x844102856f030a)) (q (w 0xc7c47785251506 0x1e5c3be82bf11ce 0x152464488f317a2 0x31405f88eb0d0a) (w 0x93415642bf8192 0x1d1444482a90772 0x1ae416182e90c5e 0xd7c1c286490c82))))) (q (q (q (q (w 0x6144cb84a30932 0x81441a856d10a6 0x11cc47f886f0422 0xbc438e879b0eb2) (w 0x2b943c8840d0816 0x1a142a48bd1068a 0x936479869f11d6 0x1d4154cc6b1111)) (q (w 0xc7e292815d055b 0x271c59b8b731781 0x1414429857502f6 0x93418f88ef1902) (w 0x2b94483894f11ce 0x31415f88a3068a 0x102c4808409017e 0x2f443c889670d3e))) (q (q (w 0x1a142a48c8911e6 0x323c28542bf91d6 0x1a18fc40b0812 0x2e1c0c185a10ad2) (w 0x1a940ae80f5023a 0x240418f88ef0a4a 0x2ca218fc06b0d3e 0x66c184818306f2)) (q (w 0x253c473831f019e 0x93438e8ae5120e 0x102c48082f1068a 0x1c6c3ac869f081a) (w 0x2f443c889670f36 0x23ac342854911e6 0xda41cb81868337 0x90c11c8c64849b)))) (q (q (q (w 0x228c075824d062a 0x322415f84050336 0x84410281828337 0x22ec041819a857f) (w 0xba4535419b810a 0x19321afc835063f 0x31415f438585d2 0x5821dcc16102ca)) (q (w 0x1d41dc447380ea 0xafc03581648773 0x154c61a456f880a 0x84447988350d73) (w 0x239a3a2c8eb043e 0x314202856f18e6 0x241a2b7c15f02ca 0xd7e3ce855306be))) (q (q (w 0x23dc34986bb18e1 0x239c57285ff120e 0x21be291852511e6 0x39c599811d0305) (w 0x21bc2b780bf080a 0x21445d869f0106 0x27f415448ff8336 0x8440c2836f06d2)) (q (w 0x21447f82050106 0x15be10f856e91ff 0x62430f84bb0019 0x16f40e186490c8e) (w 0x135c64341c386de 0x10040e185cf0b7b 0x17fc44488f705d2 0x240429388e70c0a)))))))) (q (q (q (q (q (q (q (w 0x33c4d541c3843e 0x70c2e6856f0aea 0x70e2038409043e 0x2dcc2b7c65f1325) (w 0x26ac2ba89c714c2 0x228c20389010812 0x271e37d89071346 0x20d41cf830f171d)) (q (w 0x228c17889c701ba 0x23cc37d89071346 0x23bc47586b10386 0x22ec34f808311fe) (w 0x29d20cdc19b010a 0x2fc4f341c38df6 0x614167813891ff 0xda41cb8395157e))) (q (q (w 0x9324e3c9010e1e 0x279e633869711e2 0x8140ad807518b1 0xe5c1268185018a) (w 0x29864f388f706d2 0x23cc42985511901 0x1494293820511de 0x316403a83b902b6)) (q (w 0xc5411c8405018a 0x279c47b88eb14c2 0x8e420243b991fe 0xe6418c831505f6) (w 0x23fc1dc89070d2a 0xd2c00883451146 0x21404188bb0336 0xe6418a4011984e)))) (q (q (q (w 0x66e3008888810b 0xc621dcc4050472 0x1a5447b83b90192 0xe6404288f90732) (w 0x8ec15440858d2a 0x3542ac87428773 0x864429883501fe 0x23cc4e381d1041a)) (q (w 0x180444488eb15ca 0x23dc1a6869f080e 0x20c00888130772 0x21604289071176) (w 0x62459b824d17bd 0xc6c17c82fb030e 0x24040428b8f0d2e 0x1a5c5c740858106))) (q (q (w 0x3b40c38373173e 0x21405f8405049a 0x8341fe40858106 0x1bd2126c6fb11e6) (w 0x6121b9c6310b4e 0xda41cf8b73185e 0x1a4c35d86a511f2 0xee648086fb120e)) (q (w 0x1a4c35d839d0dbd 0x147c1b8843e8e87 0x62462582190196 0x1bbc1e78631030a) (w 0x32e2c886a50de6 0xffc07f83b1064d 0x23fe5ef821910a6 0x23fc0c283cf0499))))) (q (q (q (q (w 0xbc4409834d0d3e 0x114a126c8bb1146 0x1d2412683790736 0x1acc32e871d0eaa) (w 0x18843a189070196 0x1644604827d05c6 0x103420589010d4a 0x44409834d0d3e)) (q (w 0x228c34388bb05e2 0x2e3c1dc88f3010a 0x18ac3a140cb8106 0x1a1c3638c34849b) (w 0x1d0e37388ea88a7 0x1a4c3a1837911f1 0x26f432e8453120e 0x138c3d2879f0e36))) (q (q (w 0x102c20480cb11de 0x44409869f081a 0x228c34388bb05e2 0x228c3828b8f010a) (w 0x44409869f010a 0xd3459840859176 0x114e34086fd0197 0x2342299c53318b5)) (q (w 0x204c1a6808514fe 0x241c45d869f0022 0x1d0e35d8a168e0b 0x1a5406480bf1451) (w 0x31f41b48992817f 0xf7463040c9830a 0x3240bd85991826 0x240438088f30d76)))) (q (q (q (w 0xd344c540c98d2a 0x22f645e87a482f7 0x5ee409817b1175 0x1c1400880bf0192) (w 0x2fe041808511a2 0x77407f896911d5 0x3260b88853076a 0x1d3c51284fd11d5)) (q (w 0x20d41be80d30612 0xbc4203840b0192 0x1a7c05f88a30d0e 0x22ec0088813069a) (w 0x25d205fc08511a2 0x285c41a40c98a42 0x13f406c80d51146 0x23bc271879f137a))) (q (q (w 0x102c20486bb0192 0x326342869f080e 0x23ba065c6850195 0xdbc2cc8793175a) (w 0x61c0c181e901aa 0x174a47cc409106a 0x1c26b8a1f032a 0x32447c856716ee)) (q (w 0xd34041890111d6 0x234445d80111026 0x2fc2028705010a 0x2fe3808a388107) (w 0x204c1a6869f11a2 0x21404188f311d6 0x572008c8bb0022 0x7607381a9003a)))))) (q (q (q (q (q (w 0x20e28c84b50a35 0xff420182b11479 0x80c53740859202 0x1c161ee81cc8193) (w 0x102c34880dd09fd 0x1f2227fc553080e 0x7942d947c99202 0x24042de48f98dfe)) (q (w 0xdd41b786f28b7b 0x25f43518a7686eb 0x214c47783b5021a 0x102c20485990b22) (w 0x8642e748ff8aea 0x1bcc1e781889317 0x271e1ba867309de 0x279e28a80470a31))) (q (q (w 0x2c096843d0a2d 0x242b385630306 0x28a630e85e8887b 0x146a51cc4270bd9) (w 0x36427e4a3d808a 0x2986203840b0d22 0x150425784d70015 0x732537c5cd0ba6)) (q (w 0x29d600489d10232 0x9ca53bc5491869 0x26ac4754a7f80ba 0x1a7c32586b09507) (w 0x1afc2a2818695ef 0x257412a8b649653 0x1741748a5704e6 0xd2c1a288891146)))) (q (q (q (w 0x2d9634f890115ca 0x228c0dbc695036d 0x1ac45c3c901068a 0x1a9434f8b65120e) (w 0xc3c47b4b658d0a 0x222441a8601073e 0x2f442a4835f0aa6 0x1bec4838685137a)) (q (w 0x146c21d88e686bf 0x1b843718665168e 0x11b2437c12110de 0xc0058429099a) (w 0x2d1c21d8a18968f 0xee4473852500be 0xee6480853d129e 0xe7c17889971069))) (q (q (w 0x70c43788a306f2 0x241c35d8b870772 0x1a7c2058b650df6 0x2e3a0e1c8eb0d4a) (w 0x17417482750476 0xd2c1a288891146 0x4ea1dcc69f0d62 0x440e188d10692)) (q (w 0x30ca09dc8bb0d3e 0xd1445141c38d0a 0x70c46883990d62 0x265a0e1c6850d3e) (w 0x228c41a82f1068a 0x1c044688399073e 0x70e20583790386 0x197c28285751811))))) (q (q (q (q (w 0xd7c31289930f3e 0x2404204870111a2 0x228a1afc6e30816 0x1a1435883451346) (w 0xd7c63b869f06be 0xda0e1c69f0386 0xd2401bc8d1057e 0x1ac4380803686bf)) (q (w 0x61a01bc69f06be 0x214c01b8369033a 0x70c2a4853d1902 0x234201bc6850012) (w 0x1bec57283490772 0x23bc34f8037120e 0x4409d88eb0d0a 0x18c437a40379176))) (q (q (w 0xe7c5e28bd08277 0x1d6c3cf8835137a 0x1a14203810512a2 0xd3434f8ae5120e) (w 0x2c2d08c088387 0x1a944ec853d0c4a 0xe7c4808a1f1326 0xd3434f8ae5120e)) (q (w 0x2ea21afc1c311de 0xde437086df0a7a 0x3543cd8737031a 0x2ca441b81eb0aa6) (w 0x59c203835f106a 0x2b9448385a90012 0xd7e1a6869f11d6 0x241c1af8693171d)))) (q (q (q (w 0x204c1a6869f15ca 0x2344380817a86bf 0x4445d803706be 0x3544d38950806f) (w 0xa020bdc4070816 0x31d42e642818d26 0x27453a435f843e 0x158c0c3800b06de)) (q (w 0x2624429835f0a7a 0x26ac3c8857512ce 0x102c480840909fa 0x24594869f080e) (w 0x20d4342817b1026 0x228c1cc870e86bf 0x87c1af80cf01ba 0x1a140bd88131202))) (q (q (w 0x14f463f435f906a 0x1c3e1a486850d3e 0x150410381190e09 0x2a040c381810136) (w 0x228c004890106d2 0x264c41a88eb01ba 0x1c3c06e88a30d2a 0x5ec409835f11a2)) (q (w 0x23cc47588350d0a 0x2ee434988f68e0b 0x135c473800b0bfe 0x81c2e784cf09b6) (w 0x15d44b3898910a6 0x1c1427e89ab0f22 0x204c1af88d10e1e 0x20d4475868502f6))))))) (q (q (q (q (q (w 0x101c20589010812 0x23cc45d869f0022 0xe9c371435f806e 0x173c0c487c90c72) (w 0x159c47f83750dde 0x228c47b8c4f0692 0x197c33086950d26 0xd7c10980110012)) (q (w 0xf84342803711e6 0x1a1459847059176 0x1c1435d8ba08e1f 0xdc479835f0ace) (w 0x1b8c50d80848e0b 0x159c38288d1073e 0xdc479835f0426 0x2984475470591d6))) (q (q (w 0x26f435d8a171146 0x102420584e30f3e 0x1c14409875b8d3e 0xdc47988bb06be) (w 0x15042c9818286bf 0x1f264ac88a28e0b 0x4b41b7809d0399 0x158c0c181870016)) (q (w 0x1c1429e843d0b8a 0xdbc5d6409d8012 0x2d522e2c0090e0a 0x1a9460845438a86) (w 0x23ac4ac88a3106f 0x1c1404e85c50302 0x204c00489011652 0x1aec50b87c8813b)))) (q (q (q (w 0x27440988eb0ace 0x22ec008835f11de 0x23cc2c8803711e6 0x2761af88ef006e) (w 0x17322e2cb5b0dc5 0x2448089d1087a 0x4842c885430a46 0xd7c477809d0a46)) (q (w 0x27601b88f30022 0x241a1afc6811661 0x33c541443d98be 0x22ec04e843c8a87) (w 0x1f261788308887b 0x293a437c6fd1661 0x134447649518a82 0x2a4acc5d30b9a))) (q (q (w 0x15242b28c830996 0x87c480895112b2 0x23ac4a788e70a4e 0x48408c8c9292b3) (w 0x256441a855902c6 0x239c02f852711d6 0x267a4acc21f129e 0x23aa4c4c5410a7a)) (q (w 0x269e340899782f6 0x269c477870501f9 0x2441a89890306 0x10f446889591026) (w 0xdc479809d120e 0x29ba07ec8bb0022 0x2404629800b0aca 0x1cc439188888e0b))))) (q (q (q (w 0x138c1ff87a505d2 0xd3434f840b0812 0x23ba391c36f06d2 0x1c140c4872313be) (w 0x256440980091312 0x108423249898432 0x16441b8446589a2 0x256409b8219134f)) (q (w 0x10f446880fd1312 0xdc479809d120e 0x1c1209bc0111176 0x3f410c813702ea) (w 0xdc479843d11a2 0x6745ef40fd8022 0x8344808a6f166e 0x18f41ff413782e6))) (q (q (w 0xf3c37a83690ba2 0x4dc4a881870b32 0x172209bc009041a 0x514396877d0a66) (w 0x254411087f700aa 0x60c0e985410a7a 0x15642988e7106a 0x23bc2c886a506e9)) (q (w 0x8644a881890e46 0x4dc42980ff00aa 0x204c1a6800901fa 0x241c21e88d112b2) (w 0x4401b88f3013a 0x164447740559176 0x16fc0c181890e46 0xfd8a82))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14499438098204019703812),(3,1053962173398220933),(5,1053962173398220935),(6,1053962173398220947),(7,702641815212294172),(8,100065961099331),(14,544758906216522944908151144581),(26,1099004218327867565),(27,100065960796227),(39,65968618575985228681328421245043335193),(40,84627943571740694122012677),(42,118759470882883),(59,15099961385),(60,25942836127355921462632720756362311845709443399697),(65,9076770979996205965462),(66,8744625989032986542147),(67,1013402285403217960),(71,972865490711117959),(74,1107991623487602838),(78,139100435996739),(80,12544240884268099321929),(86,869299194304897177),(88,515044718053547161499015979150),(91,5903665252851260727429),(92,67102393508056486183690390),(93,129660319644891343849947155),(95,531478088048451640),(100,65289410566464070132859025),(101,70374448881689),(109,2596457949340068861777887034310688),(111,2028429149014349121198275170451460),(123,70730204155725630730969234),(124,93696104730989123407650835),(126,37389060896116686798444824474627268633),(131,1108016912255041711),(133,11274756136),(135,97318054715526),(136,9003042532902391095453),(156,8634089642526913167519),(157,14899863742),(165,7969714099905478402181),(171,1139544861848379575),(180,1013428677844189334),(187,41542878095583183874656872220894404633),(189,35062058885135877185708057),(205,11275116611),(215,5760432127447098322723087904333844),(219,1139545961360007349),(220,50780529785106249844572200),(225,604173073421122190209427365913),(226,129757473218736),(260,1053948427824783505),(287,95668787273879),(294,139103590424749),(296,10847144907794660253702),(301,1031423832416821381),(316,14794766160564486242338),(320,139105000005852),(340,1376323),(341,106115489931424),(342,110511187370051),(351,8043649699386536173714),(362,1013431976446206112),(368,9076852048635977154732),(386,11363464596172608667668),(391,139103590645948),(394,103366241058964),(399,1139516819939500185),(401,11437260579666835849238),(402,11437512784544570728483),(405,6715326459403781218327),(409,9076667379610442653856),(410,104465886920854),(414,99517413433477),(430,9261364506677514477742),(431,70377133244471),(432,262462633466178950501803245598),(440,1013431976379097248),(441,13893091487),(450,106114214781081),(468,626466878999079603339101806748),(471,1135011022027219100),(476,58336316108148739026739255),(478,14757679017633627095070),(480,1053948428495978655),(485,7969862721992052097160),(495,76473634888614243275817118),(499,1318510146938183532983522861252628),(504,1139539361538695328),(514,80273342496835),(519,108311694327940),(520,109411205955716),(521,116008275722372),(522,124804368744580),(527,11953940561512800755716),(531,112163609419908),(532,125358017388676),(536,12618036870511105556559),(538,12027736546106405347334),(542,100065960550465),(543,113263121064070),(544,117661167575174),(545,117661570228358),(547,12544308439912179998740),(553,68723839262745),(562,69219305180660922494533768),(569,7969898756286629200020),(570,15053020595190753755202),(572,112709740839044),(574,113809252466820),(577,120406322233476),(578,7785431306752970793092),(580,7708157487304587255841587886432333),(586,128452353245149422426816524),(606,15302197288),(625,103367511400510442147602457),(627,12544308438262912557124),(628,2150145892881844370974053398265860),(636,1531274456545656852),(639,240186059767164536844997509149),(640,2596435660676373731903298160820244),(643,1540282755446259734),(646,108313439240333),(651,999917878962077846),(654,1013428127551529110),(665,1477304386861948953),(666,576525631274541081),(673,5497553120163873194051),(695,139104798605500),(697,138553499295900),(700,106390194929469984516341791),(707,262472003637517751443241058334),(718,1139531116677685405),(734,1013429776952639555),(736,1053947328648847525),(738,76472860116369143634559136),(747,1868003),(757,129757741613220),(759,84628017358724685541613588),(778,16845750444),(781,1639370194458083372),(790,1135037413527748780),(806,106114684543129),(807,139104060145843),(814,126035018231867610875183154),(817,124806717800596),(833,1867893),(839,576524529816756249),(860,12544308441011288825885),(872,21270183535851542844455005678278737952),(881,139104060407996),(883,11363577188362450542617),(890,15973728446),(891,819742000445841431),(899,15385107025613780828180),(900,14352044302795457003554),(901,1108007565869285535),(902,93394242494713510052200468),(903,70374448889911),(904,15089733908562725355524),(905,3514711),(906,102762974748764479068282900),(907,316950432383504056055876722708),(908,106115489980583),(909,3547445),(910,124826092412252981700476978),(911,3350793),(912,14352044320389790793794),(914,64877696131125),(917,3449113),(919,3514649),(920,3547417),(921,3219739),(922,3350811),(923,3547421),(924,3547423),(926,14499618272979467206722),(927,14610298719827390726178),(928,3285317),(929,139103321890973),(930,12544655253371532247107),(931,3285329),(933,2531609),(934,9298230998519090905260),(936,9003042535651304448173),(937,3383607),(940,3547447),(941,76472859832571439348113433),(942,9335160515463126376629),(943,3350847),(944,80273342496803),(948,3547457),(949,32946918275626545650696196),(950,7969754636151019479173),(951,2150183033198643116711202311913476),(952,3318087),(953,3318097),(955,80273342496875),(957,1013431976714756297),(959,756685010740740136),(960,1026900988382969956),(961,14610298737421724516418),(962,2150158270771006118241827568320546),(963,900800198816596040),(964,80273342496852),(965,262470492148165809933201719312),(966,864771401797632064),(967,1134987379439861884),(969,215427259092119380839597547540),(970,67102393593621030745907350),(972,38690238328064460303278105),(974,1531292599292960835),(977,11474406286437630132246),(983,963850593599782998),(987,3514721),(988,819735405523927094),(990,3121511),(991,3481959),(994,80273342496870),(995,684627416702812184),(996,93091568025198314727579668),(997,1008886589873487968),(998,100617461948569),(999,9224227824150620070042),(1000,810728206269186100),(1001,657604719426961424),(1002,76473266007791357574488214),(1003,75564874335441879479607453),(1004,1032480683002443303966862770236),(1005,7084373967159050666048),(1009,309510702520570674647996473373),(1020,1134992872366907445),(1034,84626873647068672082255894),(1051,9335106465670058385567),(1066,711649014467035166),(1079,563013729458257975),(1080,8449622214435878797445),(1093,887309742174822532),(1106,767558490878640635589368889375),(1118,103669742742809814099181590),(1126,1053948427959181472),(1129,76170776109298042581254292),(1140,130857253478605),(1142,1053966022829768839),(1144,9003042531802073956499),(1146,1053942930065424534),(1148,106390084249006641838039071),(1150,100067638255673),(1151,68010304902956678457516085),(1153,65289410674550461256761476),(1154,139105000005820),(1156,9334876759545986842757),(1176,981902380337037398),(1191,598083),(1193,1107989974220185750),(1194,846776247090651269),(1195,12618104422856248696854),(1196,557131354068397317380658192439),(1197,1053948428294725792),(1198,128655814025388),(1199,67102393539577835217404049),(1200,8633945526239661129876),(1201,9002880402216092672153),(1202,972895731106570438),(1203,3383639),(1204,292179541232660548004851425302),(1205,3416445),(1206,103065206037019005284663316),(1207,2596457951153752788647355769126944),(1208,1638501),(1209,15973728467),(1210,1638467),(1211,2810137),(1212,1540282755446104086),(1213,106115154460838),(1214,93694961032856553415680031),(1215,139104597410012),(1216,12544308438262644121620),(1217,999917878962176150),(1218,972895731106177177),(1219,131404995559591),(1221,8302034753246813757597),(1222,762606125262424593148619759641),(1223,1067452076055625780),(1224,130300450209876),(1225,139104597278908),(1226,2810197),(1227,4280036475105527963673),(1228,53199193175658590463164552),(1229,869283249036984350),(1230,65287639638491247896166430),(1231,1013431976714764489),(1232,139102986404021),(1233,139102986444981),(1234,2596440612436604691929739217338390),(1235,123709488177312),(1236,2393611563732978195513216317554708),(1237,3468379745758919294996),(1238,3121461),(1239,977365238222078024),(1240,64987179143083960426365063),(1241,76171551115762211568451614),(1242,2548021),(1243,2287643992259098345492),(1244,14899724463),(1245,100617260621974),(1246,3416405),(1247,2892117),(1248,1139544861513105604),(1249,6567725519850956898328),(1250,1387138925356941332),(1251,74357129229058352600014994),(1252,21270000853023623231395072899421569044),(1253,1112523260997050516),(1254,7084351412871190749207),(1255,3449173),(1257,240188780772708476631948460052),(1258,8006751703237483102272),(1259,8006598580850152505374),(1260,139104597409980),(1261,6863004042621361627236),(1262,68725986754615),(1263,1013428127148458119),(1264,125359358795872),(1265,1013428676904665224),(1266,2596457951153752716583163855863828),(1267,9076798002144061571207),(1268,8633945523490613739689),(1269,67101249760377172994998414),(1270,1013430876934578336),(1271,8006589573650897764380),(1272,1139540462862344373),(1273,131407344517292),(1274,16040542380),(1275,9335178535360133603504),(1276,9076622340864785694855),(1277,1053948427489345696),(1278,106115624304809),(1279,968384434159108228),(1280,846776247359185044),(1281,15839133871),(1282,139103590285487),(1283,70376663851064),(1284,9335178535359059861685),(1285,68725986746393),(1286,104465887019158),(1287,896309245586243719),(1288,8590385205),(1289,1013416029701980302),(1290,76473192036146037067686053),(1291,1139548159779184797),(1292,972890232944377992),(1294,3416373),(1295,139101979771037),(1296,2793781),(1297,210474592166826171374978236436),(1298,3514709),(1299,70376663556149),(1300,1139544861513105572),(1301,855784546259771542),(1302,128655679742124),(1303,6641553030194527731764),(1304,7895931627206777421888),(1305,106114214822024),(1306,1031430429688012936),(1307,725165861937872960),(1308,73752924623203818026598532),(1309,68010158000122906362953863),(1310,74356907868128918665224327),(1311,3383655),(1312,116010759012502),(1313,9335052421375286984858),(1314,70374583345208),(1315,9335065933273479381197),(1316,100617260679318),(1317,1032477054749028743806328414228),(1318,1013428677374107801),(1320,70730462455180858096132256),(1321,9224371956933029240979),(1322,95119098544264),(1323,869294245496037512),(1324,106115624149152),(1325,129756332138665),(1326,139102180974761),(1327,2287643992258964013076),(1328,1531270607046877209),(1329,703187724824897537175839735820),(1330,968374537145335958),(1331,1139511323186667668),(1332,106114214838408),(1333,1139516820409262233),(1334,2596457951153051578161181973782553),(1336,2535603292888472165723091914457117),(1337,115154464233165297031725092),(1339,186931808731203),(1340,93091568128783305247465492),(1341,5829855727766254919704),(1342,139104731644126),(1343,792726454291079303),(1344,1139539361270243502),(1346,126035239624324992524320828),(1347,2596457951153752739106110466129952),(1348,2596457951153752739105010149195808),(1349,792726454156796037),(1350,968373436358566035),(1351,93696104744503220824875046),(1352,1139539361270186141),(1353,1053942930132549804),(1354,76473634987712128990462130),(1355,12544222866021097578525),(1356,869298094726373536),(1357,12581255972354840559648),(1358,869299193499615293),(1359,15973613741),(1360,93694961032856003525468185),(1361,9298212980820704616652),(1362,2352987320683521464206593913700372),(1363,810733700538114069),(1364,3121493),(1365,7708157487304587255841587886260244),(1366,940873120095352198416701169733),(1367,1098981675453816996),(1368,74357940935336641831592114),(1369,9224227821401236897926),(1370,11363577185613537116185),(1371,38690238296523319187750941),(1372,139104731513022),(1373,9003038032051945513128),(1374,38690238449674296438202388),(1375,1053948428361834670),(1376,1053946228801650845),(1377,7084401004151520624668),(1378,114852675792886372512718908),(1379,1098977826827509908),(1380,11363577186163292921881),(1381,792726454156828805),(1382,1139536614974136484),(1383,864776896871931929),(1384,2793753),(1385,10367592633716290650132),(1386,2352969988615760595337709577469960),(1387,106390194929471083625316381),(1388,1031423832416747653),(1389,2352987320683521356116354364768264),(1390,93694961046367352297668639),(1391,139104731644094),(1392,15302459476),(1393,7674624745369370738828),(1394,68727396376632),(1395,21270183520989007969540004267191205908),(1396,66497856775238581375541381),(1397,316950433490362762365474431005),(1398,9298023808193998979227),(1399,7969898756287098986644),(1400,7084252354570109820981),(1401,12617996332616766644255),(1402,287228385649131817761157406740),(1403,70376999026743),(1404,15973589168),(1405,113260906135695),(1406,106390195055573523063545888),(1407,6715317451105014849557),(1408,6641390881366556041271),(1409,1540282755446382614),(1410,62870636662092569238446216),(1411,12544348966810663755796),(1412,68725986746421),(1413,972895730301067411),(1414,13423149096),(1415,1126023616330735799),(1416,292188911588520833979833827348),(1417,1053948428361777309),(1418,1126035161873891487),(1419,1013416031648350365),(1420,1107994922022486151),(1421,950360137964634246),(1422,12581210930860203229206),(1423,73752444805181622010978437),(1424,106115624198304),(1425,1053948427959009437),(1426,9335065929974206242976),(1427,103065538357668497993728060),(1429,1013428677844263072),(1430,8302021240249377882269),(1431,74355948493304304097362073),(1432,70376529264695),(1433,972865490711134341),(1434,1139539361270259893),(1435,128655813984433),(1436,1139539361538760885),(1437,1638441),(1438,1053948428294742176),(1439,1107986125795221654),(1440,103366240837765),(1441,619040748813747115864070914202),(1442,9076811512942943682758),(1444,106115154485398),(1445,2064501),(1446,76473819410093227761827990),(1447,9003042556540749947013),(1448,12885426217),(1449,2596457951153752788644606385995844),(1450,1013428677844287638),(1451,124807187701924),(1452,1126035159524974767),(1454,9003042540049216602260),(1455,963870386419851397),(1456,130856984846512),(1457,1053942930266751126),(1459,1108016365921902769),(1460,85772108734599),(1461,12544348967910376710164),(1462,139104194379959),(1463,1099004218328064201),(1464,12080021545),(1465,1139539361538744494),(1466,12544348966810663952413),(1467,123709823844559),(1468,135255903682739),(1469,827459),(1470,100067638190121),(1471,98966247514153),(1472,9297978754048064987190),(1473,135254829940908),(1474,1134992874849968189),(1476,9297978755151536250903),(1477,106115020202144),(1478,9076852048635373125791),(1479,1867843),(1480,113260906021007),(1481,2596440612436530882432694040633366),(1482,563014832392511544),(1483,6752319063033396625460),(1484,106114684674208),(1485,869295345209041056),(1486,7047444454062500708488),(1487,1098981675319574661),(1489,227806659411186194648897060872),(1490,2596440612436530882432695651262493),(1491,9261373529272213880982),(1493,139102650876063),(1494,139103120842942),(1495,106115690315806),(1496,106390194929469434357874719),(1497,19275672131033363205785930835484155924),(1498,139102650900639),(1499,887303695062114436),(1501,981897982156210240),(1502,62871559003799854209179781),(1503,12544781329417523314708),(1504,869298093987987615),(1505,435807185773826451725500874887),(1507,106390195055573522459525152),(1508,869298093987987519),(1509,14020102025498824892508),(1510,7969961827575153287318),(1511,114852675792886372512571451),(1513,139104597016749),(1514,9335151508261925544124),(1515,73752924452054386326446228),(1516,1139545960554619039),(1517,1139542110049312935),(1518,122058744193205),(1519,869298093987979421),(1520,869298644079050780),(1521,1139516820879220884),(1522,106115490046128),(1523,139102650818719),(1524,767558489734897463723427094553),(1525,139104060186805),(1526,1139516820879220900),(1527,905332389907144840),(1528,108312969494662),(1529,792320315380849828911548465183),(1530,8634103167071704154212),(1531,968378385771700374),(1532,138551351058529),(1533,139104731513039),(1534,1008928926910218396),(1535,16980025517),(1536,70730204196258027646017668),(1537,9076797989497865494685),(1538,1867817),(1539,125358687567913),(1540,1108014166093340844),(1541,869299194304913553),(1542,1139544861982556347),(1543,8458081755156237015120613089124434),(1544,76473634942673933424828575),(1546,122609975451678),(1547,118209782390943),(1548,1130537659036631188),(1549,604185469744297626763353563304),(1550,9297978721614351212598),(1551,7969930301278451204229),(1552,8412688185645274824836),(1553,1589821251701473300),(1554,972891882211819653),(1555,958531),(1556,2596435660676447550407540109213716),(1557,8191327264457543311495),(1558,137455463809199),(1559,137455463686303),(1560,7895918079571503816727),(1561,70376529338423),(1562,186924762103875),(1563,55012618830098828113281158),(1564,9076653868811560542377),(1565,70377133318199),(1566,85770296369245),(1567,9076784491345179459782),(1568,874024357973914633728047095864),(1569,794796195459650296134503145528),(1570,70376529649720),(1571,70376529354808),(1572,35666780080896418227863572),(1573,981886983952621719),(1574,1013431976714305681),(1576,106390194929471083625586717),(1578,122609909424262),(1579,114852565071885135562563644),(1582,125908041703600),(1583,8389140535),(1585,74357129233564152391721113),(1587,1031427680908943508),(1588,9335160520961489903806),(1590,316950432568012042933312421917),(1591,576525631274623031),(1596,123709622001731),(1597,15101190334),(1600,3394592769463879655455),(1602,8634058124478225891395),(1606,1139548157295493187),(1608,5829585506292397006903),(1611,762606126184779812882075762717),(1612,1031423831812767891)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2079870,get4 s2079870 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2079870 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x32042a484db0b9d 0x25d429088ef11d6 0x204c07e88530432 0x14844cb88ee826f) (w 0x23ac0bb852c830f 0x15143408813030e 0x3f409b88350306 0x147a07ec813120e)) (q (w 0x1a9450989c70086 0x6ac2968c15025a 0x24483895901fa 0x166453b85ce8087) (w 0x138c3cf89bd09b6 0x834021852111de 0x2564409805501fa 0x241c340843d11a2))) (q (q (w 0x1a7c01b88f3013a 0x102c20480110012 0xe5c0d140119176 0x1d6c48340378432) (w 0x228c01b88d10dfa 0x29dc27e8a61019e 0x1e7c3478835137a 0x23ac271868502f6)) (q (w 0x102c204852111de 0x22ec34f8011080e 0x31e4409404392ea 0x18744bf40438086) (w 0x278a04ec69300ab 0x101421382710092 0x234c07180eb02a6 0x17a42f6849f0c3a)))) (q (q (q (w 0x87c10986970476 0x23441a4886e81fb 0x4de34288bb043e 0x2a040e282b30c81) (w 0x4dc483830f0c3a 0x239a09bc90109b6 0x4de44481370c0a 0x3f602180fd11d6)) (q (w 0x101c2058ad30281 0x3540298ad482ef 0x80410588350fee 0x5ee0e884070816) (w 0x1ac437e8055120d 0x35441a821911a2 0x5ec42980ff02ee 0x74434f88eb0d0a))) (q (q (w 0xde43684055869a 0xed437e81a715ee 0x86410b88d10a1a 0x5dc06780d5106a) (w 0xd340e8801101fe 0x23420bdc6811176 0x5ec429820d172a 0x1a0445d834d0d3e)) (q (w 0x188430b85ed11d6 0x8ec2f4861d120e 0x3f440980551112 0x173202ac6971176) (w 0x2c2de40fd8b22 0x138c07e88ee82f7 0x174c299877912ce 0x3f634f840b0812))))) (q (q (q (q (w 0x1af426b84cf02f5 0x240430e86dd0ba6 0x133c2c5817a830f 0x24042e985cd09ae) (w 0x33202ac04300aa 0x19dc33c811701c6 0x17c21d846a833b 0x110a0cec19d080a)) (q (w 0x12ec03a89e30016 0x172432081370b16 0x108447589010ba6 0x10c26d8425033a) (w 0x82e02a85e10022 0x4dc22184b50b95 0xfc0358075033a 0x136c105846308da))) (q (q (w 0x15402188eb0022 0x6762fd88e6826f 0xc6a09bc8fb026e 0x164c429420b819e) (w 0x1e4c0bb88ef01fe 0x1724444823b0416 0x17ec47384db0bfa 0x23ec33c84090d0a)) (q (w 0x3f40e8834d00aa 0x10c34b81371026 0x33202ac8eb1176 0x45c07182fb09e2) (w 0x147451d800a81fb 0x5de2c885c8826f 0x204a02ac055171d 0xd241a688d1043e)))) (q (q (q (w 0x8865ca89068417 0x19041598a8113b1 0x1a5c480861d0c92 0x1542e38b7b11ee) (w 0x82c613869f0442 0x2afc5a1420b9176 0x302431986690cde 0x1924323862112ba)) (q (w 0xbe41bb43759202 0xfdc59b83f506ba 0x1a5c1ba890105ae 0x2dec47b820b11a2) (w 0x15400885c70b76 0x18544ae83768417 0xb8c59b8abf05f2 0x46008890105ae))) (q (q (w 0x12ec1aec00b1909 0x240432486470946 0x16e400883758a6e 0xad4200401180aa) (w 0x2afc21ec2d304da 0x1814444823b0556 0x442e884db11ce 0x4610580431202)) (q (w 0x14364808a810441 0x241c299c61d1819 0xa1c28686b10dfa 0x1a7c48082df05a6) (w 0x143645d83490d2e 0x5ea1bac3750ba1 0x8820bdc4cf1202 0x5ea110cc270aba)))))) (q (q (q (q (q (w 0x14341ba45458932 0x1514613820b0086 0x4446883490442 0xaa402a88bb0d3e) (w 0x16544768c848023 0x1bf44738907164a 0x15142e886b10bfe 0x1a7c48083490442)) (q (w 0x2e2c4fd4221984e 0x23440cd890105d2 0x82c00888f70442 0x4602a80431176) (w 0x23bc429810d0a1d 0x102c2048b2b0b2e 0x24041ae40558aea 0x66c02a85d08337))) (q (q (w 0xac432240558a8a 0x88603588708417 0x48421d8465026d 0x1624521413780be) (w 0xd762ff8c8c8553 0x68a1bac905171d 0xdd2232c2130ace 0x25b427e450d8d76)) (q (w 0x2342287c4070816 0x159c1cf85cd11fe 0x37440988350426 0x14341bc850f01b2) (w 0x22ec1a282f10086 0x23ac00888a30d0e 0x135c2b285d28b27 0x17342c5817a8b2f)))) (q (q (q (w 0x259c02a417b8ba6 0x5ec53b855f0f22 0x204c41a821f0b2e 0x1a1c34f80d901ba) (w 0x1e44364871c80ab 0x234402a84fd0a1e 0x102c2c989070dfa 0x10c34f840d080e)) (q (w 0x1a1c45d834505e2 0x1ac447580111146 0x228c34383450d3e 0x66a008c8bb0022) (w 0x151a021c5890b1e 0x1bd202ac58b0d82 0x1d520bdc4af0962 0x1aec372440d8cba))) (q (q (w 0x164e27789e68963 0x136626c80810169 0xe9635d83a51209 0x1aec287837906e9) (w 0x241c34282f101b2 0x22ec1a6869f15ca 0x31a21bac01111e6 0x23bc59c850f8d4a)) (q (w 0x228c34a89010386 0x1a7c572890706ea 0x4447988bb069a 0xdd638086b08387) (w 0x22ec1a6869f017d 0x234205fc01111e6 0x191a05fc0bf0386 0x2fc47541c3899a))))) (q (q (q (q (w 0x165e11885ea817f 0x19022dcc6350c85 0x7c41f545bd8c62 0x1b4602f847c8b97) (w 0x1b9602e80690809 0x1452382c57d0b65 0x14344834723887e 0x143600888f30df6)) (q (w 0x228c178834509fd 0xde41cf8399106a 0x1bec46889070a1a 0x4447988bb0e02) (w 0x81464844ff91d6 0x25745d683fd11de 0x15b403a853714ae 0x27641ae84a311ce))) (q (q (w 0x222405f88131202 0x23441cc86950696 0x1ac41a288a30692 0x23ac342854909fe) (w 0xd7645d869f0022 0x38c1dcc3b90809 0x2fc4098319173e 0xd2446883990d2a)) (q (w 0x13fc35883451146 0x22ec34f88eb0d0a 0x1b7c10880848a1b 0x143433a82f906ba) (w 0x2fc40986950732 0xd14451834911a2 0x23ac34284ff0d62 0x2e3a042c8bb0d3e)))) (q (q (q (w 0xe5c074835d98ce 0x234445180850ae6 0xd2c1a483451112 0x23ac34284ff0d62) (w 0x204c45d869f0022 0x3ac1dc4085817e 0x1bec34088bb01c6 0x204c00888f3120e)) (q (w 0xd761ae83b9817e 0x1a5c13a88f10dc9 0xb3c1dc8b8f0476 0x204c480835d157e) (w 0xd2457240bf817e 0x4447980bf11a2 0x2fe48388bb0d3e 0x2fc444834b15c9))) (q (q (w 0x22ec34f801111e6 0x22ec34f8b01120e 0x4600888f3120e 0x2fe4de86b911d5) (w 0x30b21aecb311175 0x27c445143b98d4a 0x22ec1a4834511a2 0x445c7861d010a)) (q (w 0x4427f835c8023 0x1b442344011984e 0x2404600819b1616 0x166c28c40858022) (w 0x1aa4042835d89de 0x23d2042c0110246 0x134c23644ff846e 0x21615680850a1b))))))) (q (q (q (q (q (q (w 0x10c156c4ef0a31 0x4435484d10336 0x66c2ba82ac8087 0x17ac2a9849b13a6) (w 0x39c014883511d6 0x58c0b081d1019e 0x130c256804311e6 0x214035846d08d2)) (q (w 0x443548123080e 0xf243498c688087 0x1c0437d88d1120e 0x126e35d8b0e810b) (w 0x212021c04312e9 0x1012042c0111202 0xbfc01e85ed0042 0xce419a86670cf2))) (q (q (w 0xbfc19d46b98022 0x1b9626d846c8da3 0x23bc396c69d144d 0x214a3adc7010086) (w 0x1de6008857d0f9a 0x222411d85430635 0x1a5c3bc86b106ae 0x1c043ad88a305ee)) (q (w 0x1a7400884070812 0x1e7a2a1c04311de 0x1de441a8505017e 0x102417b869712c6) (w 0x10c47780110816 0x1ae41e540bf91e6 0x142c42980f50797 0x1a9c1e489670afa)))) (q (q (q (w 0x2a5c06e87911356 0x44203840b0812 0x1ae602188ef0d3a 0x2ebc353811b0795) (w 0x44190857d10a6 0x2ba21e5c04311de 0x15244838405073e 0x13dc3ce803b022a)) (q (w 0x26ac067815f02ca 0x101c35c88350422 0x26f405f88a30022 0x23441e585050f3e) (w 0x23cc204869d0a86 0x2fe205804311de 0x21600886a70109 0x239a05fc0bf11d5))) (q (q (w 0x101447d85fb10e2 0xf2e008811f022a 0xc5c5b1829d0bd5 0x228c17b86970476) (w 0x1ac45138077010e 0x87c46880111202 0x23bc34e83cb02c6 0x25d21e5c0bf0086)) (q (w 0x1ac403b808700ea 0x2fc02188ef0d3a 0xbf459740438796 0xf242008b3705d2) (w 0x21e00889010d4e 0x15742a285bd0335 0x1a4c30e81870ac6 0x21c46886fd120e))))) (q (q (q (q (w 0x19e42dd82e0810f 0x17ac2f386dd052a 0x1a4c35d861d120a 0x234437e89070d4e) (w 0x444808087043e 0x61e02f8162810f 0x309c05f80870085 0x23cc29388e68087)) (q (w 0x309c3588085129e 0x289c1f888d0810f 0x241c41a8a671146 0x23ac61a879d0aa6) (w 0x253c473852711e6 0x5440a689010d5e 0x102c285879f137a 0x3d4204812311de))) (q (q (w 0x10c0438011184e 0x4409188ef0d3a 0x23bc2928974810f 0x1ac205fc0430d3a) (w 0x1a4c4e0419b8d0e 0x8ec1a888a28797 0x19d4379454391a2 0x1a9c42983db1376)) (q (w 0x102428285750afa 0x23422a2c0110816 0x299c3a288a3144e 0x33c483883502b6) (w 0x30d427e879d0aa6 0x1d42a2879f137a 0x21434285fd1112 0x149447988ef11d6)))) (q (q (q (w 0x102c2fd88e70a4e 0x21c0218011080e 0x10e5c788fb017e 0x582043c07508d9) (w 0x2d5205fc0230056 0xaf4143440789e2 0x16ee21289748a8b 0x1ae617b86970635)) (q (w 0x2144758685188d 0x442dd888a810b 0x29a42a145bb8086 0x38c18d454384e2) (w 0x9d23a2c6970476 0xd4446882e909fe 0x101417f87451146 0x44480854304ae))) (q (q (w 0x1d40218425010a 0x17f444485bb12ea 0x1d40b1408591f6 0x9d22a1c52709ff) (w 0xb7c0e245bb8522 0x23d4473875b8c42 0x222c20282ff129e 0x222402180111202)) (q (w 0x21447988fb0bfa 0x10c212819c810b 0x8dc516419d91f6 0x95c02e833504e2) (w 0x22240ce888b010a 0x4448088fb0bfa 0x2fea021cb8f0086 0xa5c12240858b2a)))))) (q (q (q (q (q (w 0x9161ac86b0833b 0xcfe35383db067d 0x10a2202c23b0d71 0x1de62318c25093e) (w 0x2a8a3bec0d90bdd 0x2dca3fbc477099e 0x1874482864305ae 0x214e4bc8328906b)) (q (w 0x2c003800d0f11 0xf543eb486f924a 0x8ec17c83168faf 0x228e16789e89117) (w 0x11b425b803f0885 0x76454d48bb88c6 0x9c2473c553152e 0x2a041888275055e))) (q (q (w 0x23be0fb8a7a91d7 0x1f62479c20d1781 0x343e348ff8aa2 0x209641280070016) (w 0xaa62ae84ef0551 0x2406339866d1629 0xa1a492ca2d16d9 0x1b7414e894f86ca)) (q (w 0x74c40a49518dc2 0x1a942778c3e902b 0x25d60758ac692b3 0x916342869d0489) (w 0x56c0af80710a51 0x48c291851692ff 0x1a447887609313 0x101443d499780ba)))) (q (q (q (w 0x27062fe85f710ce 0x1d844e3c0eb15b1 0x274617b811f022a 0x146a4e9c3c51871) (w 0x4c44fc49e98246 0x26262c8898893e3 0xcec07582570ec1 0xbdc4e884050e8a)) (q (w 0x95c08f833a93a3 0x27ee2fb887c93f3 0x1a9c4e88a1390f6 0x38c075876093a3) (w 0xa1c2eb8ab09437 0x21fc18982330476 0x1bf462183ea8627 0x1a141ac81e90706))) (q (q (w 0x2d2443643838ab2 0x1a5443d88810706 0xe0e41583b10d2e 0x220443683591729) (w 0xe0c18b83a3157e 0x1a1418983d3050e 0x21fc06180e510ea 0x254c59f89d11012)) (q (w 0x30e17b887d0d36 0xa1c1488383173d 0x7c43a827507a6 0x30c3b0823901da) (w 0xcec59f895304ae 0x274440482f710fe 0x8e400f82708187 0x9c41198a2c8627))))) (q (q (q (q (w 0xcc418987610076 0x2202189c0bd10fe 0x17ac358861d0dfa 0x1a6c1ac85f710f6) (w 0xe0c174886c8707 0x7c43a82750d0a 0x1d8443e82390056 0x2f41898337008a)) (q (w 0x274440482f70186 0x17fc43940c38d4e 0x30c4e0887c8627 0x95c06281348187) (w 0xf4e34288748707 0x219a4e0c5fd10f9 0x21f406189d18bfa 0xf4e1e986b08187))) (q (q (w 0x2cf251dc9c110cd 0x8740594a43843e 0x290c43c40b389be 0x21fc37e86fb10da) (w 0x293e02981469487 0x2ae2530c5fb10f9 0xec4533c6a50b22 0x29be1a4869f064a)) (q (w 0x23aa53ac67b0635 0x21cc3318b5700ea 0x21fc30e8a610bd2 0x27ec43d823b0d2a) (w 0x343b048eb9476 0x29ee0038a778016 0x21da541ca6110e5 0x8ac5378329020a)))) (q (q (q (w 0x29be1a6869f045a 0x212435285911821 0x5042f780ff10ee 0x285c41581e901aa) (w 0x1cbc1a6887f0d76 0x23ac4048a6f0eae 0x29be43a80c310d6 0x18941fd85450c8d)) (q (w 0x180443388a309b6 0x1b8c530887310fe 0x1a5450486bf0732 0x21ea2a2ca6f10da) (w 0xe6437185450c3a 0x7122a2ca6f10da 0x17a4120828705ae 0x187436f86710d7e))) (q (q (w 0x21b41cc869510fe 0x2826530887314de 0x8341d88bb31091 0xba415583fb03a2) (w 0x282443d860110ce 0x15242b3882b01aa 0xe6443a86850a8a 0x21ac1a68a6f10da)) (q (w 0x151647588090186 0x2eaa475c20507f9 0x2fa419288490762 0x21ac34f83d29413) (w 0x8ac5044a618186 0x1c045304a09845a 0x306a2a2c54510f2 0xe641fd890505d2)))))))) (q (q (q (q (q (q (q (w 0x21fc59c869510fe 0xd242a24a618d76 0x30c4358a6110da 0x298624f84268a8b) (w 0x29be37c86730a3d 0x8b434584e50cb9 0x17d443e465d845e 0x15444c04a9b8c5e)) (q (w 0x220437e835e9303 0x30c43583490a8a 0x265e50d89969547 0x286e34b83891115) (w 0x265e34b805d132d 0x23c43318b4f0ec1 0x9b413a803d0d2e 0x21b443f8a1b1146))) (q (q (w 0x315a478c23b1546 0x25ac2f58b070c2e 0x2e8c3948417137a 0x1cc3f681e7028e) (w 0xde42ac85fb10e6 0x21d407283171056 0x33c00f876105f6 0x265c404834d11e2)) (q (w 0x9d4136804d007a 0x21fc11d8a1b1146 0x220434080c310d6 0x21f4551886d0a8a) (w 0x21ea061ca3b0d2e 0x21f406185458bee 0x2afc4ae8b208187 0x21e23f6c95b1716)))) (q (q (q (w 0xf2452c48f18df6 0x1bec43c821f12b7 0x70e31881c2932f 0x1a4551c23504e9) (w 0x94c4518761050e 0xcd417f82fd04ae 0x1d861e4887f141a 0x1ac2526c4db1499)) (q (w 0x1a343584ab18df6 0x2932569c0c310d2 0x2b4c37d88790a4e 0xd14194810d1092) (w 0x8b411580c310d2 0x1b241834a4d9506 0x287432e83450d62 0x8a41168a4d0eaa))) (q (q (w 0x21d406188690d1a 0x1b2617e83368cbb 0xc1c1bc8a430d61 0x21a43468229045a) (w 0x290e32e886b0186 0x1bf451b8b2310d9 0x2dd43588ab11056 0x21fc521874f144a)) (q (w 0x139406188690d1a 0x290e43a865d10d6 0x100437986c31145 0x1d8407a89570aea) (w 0x219c43a887f0f3e 0x21b41e486a706a6 0x30c4348a4306a2 0x20aa526c65d10d6))))) (q (q (q (q (w 0x29344de8b751646 0x21b443a84e510fe 0x21ac061886906a2 0x31b2526ca430cba) (w 0x21e4424882b0afa 0x74410f82050422 0x219c4368997149a 0x21a4521835306a2)) (q (w 0x197443588750186 0x3742ac8ae68cbb 0x1a34114822d070e 0x1ac24cbc0c310d2) (w 0x1c7451284fb0d8e 0xd5456487490e9e 0x139432e880901b2 0x8bc116868d10ea))) (q (q (w 0x21ea32ec0c310d2 0x1b1e35988810502 0x36427d854913f6 0x8bc116871d0cba) (w 0x139406188690d22 0x21ac1d8832493f7 0xf8c056886c9487 0x228a056c3790762)) (q (w 0x29ac1088a4d9532 0x29342014a9990fe 0x154c43c821f149b 0xc0c54c84fb1056) (w 0x21a4348887f06f2 0x21fc1f84ad38186 0xd44436834510d6 0x20aa56ac0c310d2)))) (q (q (q (w 0x87c1088879152e 0x21a41a8886d15aa 0xc7c4154ae78186 0x2ba60618869152e) (w 0xe7c54c8a4307f9 0x27b629389ec9487 0x1b1c2ff8af790e6 0x20ac06e84fb0a92)) (q (w 0x2ba443c821f1486 0x2b9c06188690d22 0x149c3724a439102 0x17fc4398b0180ea) (w 0x13f42a484170d8e 0x30c434869109f6 0x159c4f68a828d8f 0x1b1c06e882b0426))) (q (q (w 0x290c436870110f2 0x197444089c110ce 0x8bc116871d0ea6 0x139406188690d22) (w 0x21b2363c9fb1012 0x30c434821f144e 0xc4e189887a9383 0x27041408a4393da)) (q (w 0x13ec06e882a9383 0x21a434885490ace 0x27044044a838186 0x1c7432e88810d66) (w 0x21a4348822f045a 0x2a0c36389fb0186 0x270632e888109ca 0x21ac436839f1531)))))) (q (q (q (q (q (w 0xd4c1a2835110ce 0x2bba58ac0c310d2 0x1d42944aef8a4e 0x1ac2590c15f02b6) (w 0x21e454b882b162a 0x27ec40486c71382 0x1a44272865d1102 0xc32363c0c310d2)) (q (w 0x2204114822d15a6 0xd4c433886d0d22 0xd54404834510d6 0x20aa4e0c0c310d2) (w 0x20244e080dd162a 0x22043588a2706aa 0x21a434884e50cba 0x2b9c40449c18186))) (q (q (w 0x27ee061886906aa 0x2bda51dcae91475 0xdbc4514ad38c0a 0x2b4c4338a6b07fa) (w 0x28ec43c8a830346 0x290a51dc87f0422 0x1aec4828a830426 0x21b2521c70110f2)) (q (w 0x20ac52180cf1476 0xc1c40480dd06f2 0x27044fd8ac90616 0x8a411686c70e92) (w 0x1a44272865d1102 0x21ea363c0c310d2 0xc4a4e0c601120a 0x21e4482821315de)))) (q (q (q (w 0x21ac54c886d0e02 0x270443380ad064a 0x33c06e83791056 0x2b2418583071012) (w 0x21a43488229045a 0xde41fd40ad8186 0x37418683c905d2 0x21b440482111056)) (q (w 0xd5456a886710d6 0x2b41a9834506a2 0x21a43488229045a 0x15f456b40ad8186) (w 0x87c10288791092 0x2c544158a4d03a2 0x21ac1a9886710fe 0x21a41aa8809068a))) (q (q (w 0x37418643138186 0x2c54189882b06f2 0x289c1aa886d1012 0x1ed435980ad0d62) (w 0x26f43ac871b0e3a 0x8b4363879b0f22 0x1974440822f0452 0x30c434869109ca)) (q (w 0x20ac2b386e0815b 0xc2c18380dd06f2 0x21a43488229045a 0x18cc5b943138186) (w 0x1aec41a8905064b 0xb44582465d90fe 0x1c040ab886c8d8f 0x2b443a415790fe))))) (q (q (q (q (w 0x20d651084fa815b 0x1c5a056c69d0159 0x7453b49c18aa2 0x21fc2b382130b12) (w 0x29ea00ec0ad10ee 0x1a4c50949fb90fe 0x21dc09187609427 0x219c1a8886d015a)) (q (w 0x21a41a2886b06a6 0x1a7c19448678186 0x8ac07a812310d6 0x28ee0568877045a) (w 0x84c2c785c50039 0x19cc41585190ace 0x21d418980dd0cd2 0xde418580ad10ee))) (q (q (w 0x21a43438229060e 0x274200ec22d0186 0x21d22e2c87d0ec2 0x20ac061886901ba) (w 0x143a3b0c2e914d6 0x8ac3b089b70762 0x30c434822910fe 0x21ac50980ad10ee)) (q (w 0x188c4ec450f8b8a 0x166c5b989fb0b8b 0x2b7c5d686330c62 0x1d86056887710fe) (w 0x143e43e850f13a1 0x287400e837510f1 0x8ac34f8a8f0eaa 0x274606188690d0e)))) (q (q (q (w 0x21f21e9c86707a5 0x28fc54d4a438d36 0x16443a4842b0dde 0x21e435d801d02d2) (w 0x1aa452183d302ae 0x8bc11589d110d6 0x219c50980ad10ee 0x21e200ec50f10da)) (q (w 0x2b443b870114ce 0x1d3c3db8ad682af 0x2a44183882b10ea 0x79431189d906f2) (w 0x2124319887913f6 0x2b7c2c885a10b36 0x21fc11686a51756 0x1a1c05688770452))) (q (q (w 0x15d40ab80c310d2 0x741d888671426 0xec45d6850f10da 0x760568877003a) (w 0x21b43528bd50ec1 0x2b443b887f0e02 0x20ac625846482af 0xc4c06e86bf0d7a)) (q (w 0x1ac40ab887910ea 0xc2c18380cf06f2 0x21ac3aa869f143a 0x74091811d1476) (w 0x8a41168a1310ce 0x21a434380ad10ee 0x17fc43d401d8186 0x21e4380886d0cba))))))) (q (q (q (q (q (q (w 0x7429288730a46 0x109a00ec0ad10ee 0x219c358402d805a 0x21a4343801d1486) (w 0xd540cd401d8186 0xc4e061886902af 0x21d21e9c01d1012 0x30c43483551592)) (q (w 0xf4e52183d288cb 0x2a44287c6250dc5 0x16445d683d9145a 0x2b443b887f0ace) (w 0x21f432e85448ec3 0x1d8443c870110da 0x26d423243d387a6 0xf4c435869f1412))) (q (q (w 0x20241aa80ad10ee 0xf4e0618869003a 0x119631184d70c91 0x1a6c2fa844d10e5) (w 0xb0c312887d038a 0xdf40f4814707ce 0x21ac5878a2d10da 0x1bbc1d8862f136e)) (q (w 0x21fc11585911572 0x1cbc3a48a3f045e 0x20ac069830b0e9e 0x74404835507a6) (w 0x30c434822d0d0e 0x2b443b86a50452 0x197443641478d76 0x17dc358887b0e02)))) (q (q (q (w 0x1a1c1aa887d0d36 0x51c43c80c310d2 0x174200ec01d1012 0x287a0a3c21d09be) (w 0x74440421d873e 0x21a45218a26803b 0x8b600e86fd0186 0x8be0618a1110d1)) (q (w 0x100419c82fd166d 0x8bc43583c90246 0x1a94116886d10fe 0x21d2117c0ad10ee) (w 0x8bc108882b132e 0x8be116886d003a 0xf4e4ac8593087d 0x174459584d713f6))) (q (q (w 0x164410f852306e2 0x7411786fb10f2 0x21dc352822d10da 0xec44db422f815a) (w 0x8ac58786f310d6 0x1a9406188690452 0xf9e05688770b22 0xb8c1ff82950bd1)) (q (w 0x1a9443f8c090c42 0x8b443680ad10ee 0xf244db886a8a8b 0x198433885450762) (w 0x3642ff887b07ce 0x16441b8887310ea 0x2b443b82290456 0x8bc404822d10da))))) (q (q (q (q (w 0x21f21b8c0c310d2 0xf9e43c86fb188a 0xd5400e868706e2 0x30c434822f1012) (w 0x1bcc2c883e686e3 0x21dc352801d0d0e 0x8bc4048355015a 0x23c21f3c0c310d2)) (q (w 0x34c41586b10432 0xf24435869f136e 0x1a1c114822b0762 0x30e061886906aa) (w 0x27ec26b86270c91 0x164460486f50c62 0x1b0405688770d4a 0x30c1f386c3166e))) (q (q (w 0x74117880906e2 0x2b6116886d10fe 0x21e437d8a430625 0x741178809015a) (w 0x10e0218812803b 0x14ca056c6970221 0x149c11040c38d26 0x88635489f08223)) (q (w 0x2292114c6971115 0x1a8c271422b8d46 0x4de2928136845b 0x1fda117c3430ef9) (w 0x1a741ba43138902 0xf9e3488a4a86e3 0x1d72240c68b0fb1 0x7c453844e38d4e)))) (q (q (q (w 0x151634e8c488a67 0x122232ec3870fc5 0x1a2462044898d16 0xb8635382e08ebb) (w 0x42a3b0c6a310a5 0xbec3a2477d86ae 0x19761a8865c8e8b 0x3082244c5570911)) (q (w 0x1ac23ecc4690056 0x8cc5f646838d06 0x3de00680f68fc7 0x37a3fbcb3b1619) (w 0x288418240df803a 0x1b7c2a4837909f6 0x1dcc3e148098dba 0x1d4c4b387608ee7))) (q (q (w 0x173c26d852c8ec3 0x1a9c5ec47c38b9a 0x5044bb89569027 0x1b4c5548b069057) (w 0x212634586590cb6 0x214e1a681050285 0x19f2433c94317e9 0x219a434c6bb0d4e)) (q (w 0x2e0a435c55d0ac6 0x29f4319829d12a2 0x1b7431188670b16 0x250c042886b1326) (w 0x148c0a3486b8d76 0x95c13841478b22 0xc079486d80ba 0x1eac2c248738012)))))) (q (q (q (q (q (w 0x142a43bc73d10eb 0x147a217c6a1085e 0x13da43cc6a509de 0x1c4406f84750a9e) (w 0xbd419440df803a 0x2ab427b41098212 0x21ee4b589bd0aae 0x57a0a5c0eb0295)) (q (w 0x230a43ec11701c6 0x20a243fc69d0d3e 0x1fa2440c7eb03de 0x220644081d903c6) (w 0x222e26b85650b9d 0x253a452c3810da5 0x6840d182bb0536 0x145a14dc1c913d6))) (q (q (w 0x145a478c0450092 0x14224a7c03b007e 0x1e24bbc1010b02 0x740004079803a) (w 0x13a600e84e88003 0x1cfa388c01d0e21 0x74384473f803a 0x9e600e82788e13)) (q (w 0x13a3c2c01d0f09 0x741b0404f803a 0xd8634d8896803b 0x265e02e825704e5) (w 0x26d646385f71191 0xb2e3c582cb0f09 0x131648c84c51005 0x152e2bb854b1851)))) (q (q (q (w 0x15de35181051055 0x34003800b0f95 0x134c32049d19276 0x2c4c58b49f18c46) (w 0x207c2fb882093f7 0xe6435d89051413 0x28ee10a83fe9427 0x13c435481290a31)) (q (w 0x290e30e8648947f 0x1af42b64a4b89b6 0x2b7a526c6df0dc6 0x841364325864a) (w 0x2dfc0854a6784e6 0x29de069883a94e3 0x484478894f1361 0x19b409183389363))) (q (q (w 0x4044154a7b8cf6 0x2a4a547c1dd1507 0x2a4e19a88f504a6 0x325a54cca2d0df1) (w 0x23e21bec69106fa 0x41419348f98aa2 0x2a6e17886a30686 0x1902554c2e91135)) (q (w 0x2ab6307861109b6 0x2b260b180bd02c9 0x512554c5fd1551 0x3640a14ad383b6) (w 0x2b5e398814295ab 0x8fe19b823f0671 0x2b9e3a7872f1029 0x8b2554caa91291))))) (q (q (q (q (w 0x56a574c3290cb6 0x1dc0854af781ce 0x2c363028916960b 0x184458684dd0c81) (w 0x9fc177889b0c1e 0x104213fcaa90506 0x83c0ae80e701c2 0x250c4ed85e882bb)) (q (w 0x184c30782850506 0xa1652085188507 0x1a6c5548a2711c5 0x1a5c14142ef9292) (w 0xbbc45a85f71286 0x17ec48b42839292 0xa0c380893b155a 0xa0e4a48aa911c6))) (q (q (w 0x1c8a177c07108d5 0xe043c2461393ce 0xbbe29282ee8f0b 0xfb213fc28304fd) (w 0x153c367428383ee 0x47428b489b8d6a 0x197c3378316916b 0x245e0248a3c91c7)) (q (w 0x1e6249dc049087d 0x184432149438aa2 0x311213fc27f0c1e 0x1c243e0460f86b2) (w 0x3ec08187108c23 0xcc0188ae881f7 0xd8c0b64031820a 0x40e5c881cc8067)))) (q (q (q (w 0x8aa0b6c4570bd5 0x8ae2be810d12f2 0x13fa239c52508e5 0x196c54b44ff8a4a) (w 0x1c2638d89bd06fa 0x204a3e0c7010e59 0x10cc28549498b32 0x2e207dc0fb0e22)) (q (w 0x2e6100833f07b6 0x24dc42187431295 0x1a54353886a92f3 0x21ae4638935128a) (w 0x14aa05cc5990171 0x276e234846709b6 0x2f8c5f6802901dd 0x28f6022897a81df))) (q (q (w 0x79c0ed80330175 0x1c4402b80f905ea 0xc423a87350e3e 0x111c2478419083a) (w 0x13ec27e85ef10a6 0x139411684ab0d0a 0xc634e810512ae 0xce10c85670f85)) (q (w 0x2ee45c881310a1 0x12ac00b84490edd 0x255c223850b0286 0x139427d84fd091e) (w 0x12ac000887481f3 0x10664dd884c8003 0x2e0a20ec00d0fa1 0x1072223cc030736))))))))) (q (q (q (q (q (q (q (q (w 0x2d8a20ec0070016 0x136c231444984fe 0x2034509882688c7 0x22dc04e88ae88eb) (w 0x1cd65a488ce8e23 0xa1a3b7c27f1699 0x9fc19c83bf078a 0x284e17b8a4890eb)) (q (w 0x2906306860b0e39 0x252554c52708c5 0x10b420f40958d4e 0x1e9c3d487210e82) (w 0x27b2216c48f0ab6 0x9fc492455b8426 0x1d0613f8a2c8e43 0x1e9e48785671071))) (q (q (w 0x1cfa3d4c61d0bd5 0x2372492c3b3076e 0x27ca4f6c8e5013a 0x19ac5c18a7d06ca) (w 0x1a4c3d485e7052a 0x9fc35d89050c3a 0xb5629382d493e7 0x6722adc5670ab5)) (q (w 0xf2455c4025804a 0x231c46e819d8d4e 0x235451b82d4945b 0x2ab6408883311b6) (w 0x2ba635383c90de5 0x454586c11f0f1d 0xbdc56c8ac716c6 0x209c4a288cf0d2e)))) (q (q (q (w 0x107258ac27f116e 0x1c442ae8563010a 0x190220ec27f115a 0x6744504711896e) (w 0x19c42f34b17913e 0x87c4b083fc964b 0x9fc4ae4b2984fe 0xa1e13f828692bb)) (q (w 0x29423eac27f0fa9 0x9fc1e04a5184fe 0x285613f8a148783 0x2a423a6c27f0e99) (w 0x9fc5604a9184fe 0x2afe13f8abe9583 0x2332589c27f1625 0x9fc2e048cd84fe))) (q (q (w 0x4e613f81388b83 0x2a02598c27f16e5 0x9fc5c64a8184fe 0x2cd613f8b34967b) (w 0x1a47ac27f11e9 0x9fc005400784fe 0x3613f800c8017 0x138a476c27f11d9)) (q (w 0x9fc41b44e384fe 0x2d0e13f8b66906f 0x25825a3c27f1811 0x9fc0db496184fe) (w 0x2d3613f8c68836f 0x2cda104c27f0411 0x9fc3f64b3784fe 0x2ce613f8b388fdb))))) (q (q (q (q (w 0x2c8a1f8c27f07e1 0x9fc6004b2384fe 0xb8613f82e0969f 0x254209bc27f026d) (w 0x9fc451495184fe 0xa6e13f829a9147 0x27ea07bc27f01ed 0x9fc54c49fb84fe)) (q (w 0xc9613f83249533 0x1c7213fc27f1525 0x1bec5e542f385e6 0x1adc179471d929a) (w 0x2074106880685e7 0xccc11f46b79336 0xcce17b86a70792 0x258a4cdc0070fa1))) (q (q (w 0x1f3441449638d2e 0x343dc4a939062 0x343c74b5b800e 0x3400587c496c7) (w 0x15742b18b65800e 0x2db63198abe96cf 0x10041fe83891145 0x201c35b8b73879e)) (q (w 0xb3c58946b79022 0x2dee1e4840107fa 0xe144264b7f8432 0x2db65b683fa870b) (w 0x1004201839512b9 0x2afc4ae83fc970f 0x2e1e5c382cf05b6 0x2d72217c995085d)))) (q (q (q (w 0x2c4a4cac23b0d2e 0xba437a8bdf0c66 0x2c4cd4b5d879e 0x18842f4499b801a) (w 0x17412f4b8b846e 0x257411b827504da 0xf341e482e9115e 0x2e3e31085ea971b)) (q (w 0x10f455f4b91846e 0x71446a443d8476 0x46c1ed827e9743 0x19d431986ee9747) (w 0x234c18d8ac10cde 0x234e11d869718ce 0x1a9c5d4c7411705 0x109c03482749757))) (q (q (w 0x19ac31d85e89773 0x8a41b286f30dea 0x95416f82870c2a 0x1e3402e827104ea) (w 0x8ec34b88d301d6 0xcc5534bc18e8a 0xbe44514033915a 0xe6418a8319142a)) (q (w 0xe344514a158d2a 0x2f16102864d0556 0x1dfa5e5cb3913f9 0x10025e8c007001a) (w 0xe345eac95d1146 0x2f2a5ecc2ab073a 0x87c5ec4bcb8732 0xff41df88a297d3)))))) (q (q (q (q (q (w 0x228c5cd4bed8806 0x2e6e5f6838d1662 0x2a045f6c3dd1371 0x2fee11e827097eb) (w 0xf7a600c3dd050d 0x272a601c66f05f2 0x27d437c49cb8cbe 0xe0a37cc67505f2)) (q (w 0xbf41bb83370376 0xe0e353827f050e 0xc1a4fac37f0db1 0x2c5b14c098cb2) (w 0x84c5774b63800e 0x207406c88ac95df 0x302660486d2981b 0x3046293807513c5))) (q (q (w 0x2a9c40280dd1019 0x22bc06c881e9827 0xd641a4880e982b 0x26865fa89a09837) (w 0x29125fac219170d 0x1d0461c4c258dfa 0x1d045608a00984f 0x95c5244a0187b2)) (q (w 0x1d429381609493 0xe2c1cd8bd4986b 0xb440554bd58556 0xb4c16f82869873) (w 0x3e2620c26f187f 0x1a743428031020a 0x205608088148063 0x1fc621c173050d)))) (q (q (q (w 0x68e54881a90346 0x221a623c20d109d 0x312644e8885033a 0x312e34b823b155d) (w 0xf461eb83d1050d 0x2732627c4751021 0xb6c1c149cd9692 0xe0e1e483fb059e)) (q (w 0x1bba39ac735116d 0x1d0413f4c53896e 0x315e2b08bba84ff 0x2a023eac6250fa9) (w 0x27c436f86490566 0x27c634a862309a6 0x31662cf85a71775 0x2a0461f86330c89))) (q (q (w 0x1b7436f84990722 0x316e34a86bb0c46 0x12e12a809b0095 0x273204dcaff101d) (w 0x2d2440880f505ee 0x5c414d49cd81ea 0x39407687c682e3 0xbdc524429b900a)) (q (w 0x167c2d389d09493 0x2c3658688ce95ff 0x2d6a5e8c00b17a1 0xefc1434b5b8016) (w 0x2dae06a8b6a98c3 0xc2128c2a704a1 0x311c4624031869a 0xba445d8b60988f))))) (q (q (q (q (w 0xce019880c98cb 0xf02089c11302e1 0x5c6475840305b6 0x1f2a1e0c3c518c1) (w 0x28aa475c1250256 0x1e5414343d787ae 0x304446a479587a2 0x18743498b2498c3)) (q (w 0x2c0446a4c698502 0x299c124826c98d7 0x246418f88388493 0x3a4577431f91aa) (w 0x15641c38b2695df 0xa443a04b2796ea 0x1a9c638c33704d6 0x20fc06a881c98e7))) (q (q (w 0xbdc4e98abe98eb 0x31e6221846698ef 0x1f5e14386150fad 0x139427e8ad10bdd) (w 0x15f40f289a48bdf 0xba45b686f498fb 0xb4c31a864496db 0x2a92322ca810db6)) (q (w 0x10bc05046db819e 0x1c4c07c40a189ca 0x1d543ab89bd0e5e 0x2f0e02d8bc2885f) (w 0xa1a315c62b050d 0x283c6084acd959a 0x316c2144a0f80ea 0x2d5c5664c7f9602)))) (q (q (q (w 0x9d41578a810452 0x8ec03a8acd84e2 0x1a402e878e9903 0x3a456083149907) (w 0x2e963518ba4990b 0x1e92566c23b1599 0x7a42f74ad795ae 0x29821a3c0d5068e)) (q (w 0x29862f685e90056 0x321e335866f0636 0x2a925e1c2dd1785 0x2692644c68b0aa2) (w 0xa542014c8b83be 0x322a09cc20d0272 0x1c2c59e4c8b8afa 0x191626786448e17))) (q (q (w 0x105258ecb1d09ed 0x2b34514806900ba 0x2fa566c23b0e8a 0xb4c5b040bf96be) (w 0x10842f54b3d8c66 0xf5461f4b5f8c3e 0x319c5ab8a60991b 0xe6c319874c96af)) (q (w 0x10e4005439b9626 0x15742b1899a8873 0x11b42568442991f 0x10942f54c9188d2) (w 0x10842334c93847a 0x273e4e784f6992b 0x259c3978a2501f1 0x1b9c07cc7490e9e))))))) (q (q (q (q (q (q (w 0x19ac2f64c97820a 0x2c642084c9b8cbe 0x327e157825e993b 0x186a650c27504e2) (w 0x294458046118c22 0x250a651c4db1822 0x26fc2d749438dfe 0x135c2e949bf89f6)) (q (w 0x329e0e98aa4994b 0x134c3244ca98ab2 0x6b43ac8aa09957 0x13ec5888aa50f36) (w 0x40406c869109ca 0x13421584669543 0x3643488c96995b 0x7741da8968992f))) (q (q (w 0x32c63108648995f 0xaaa5eac21917a9 0x2c4c2014cb39626 0x8446594cb58422) (w 0xf3416784009967 0x72659c2111966 0x7619482a7051a 0xa3621584171351)) (q (w 0x13ec285801b0859 0x1c4c1be830b09fa 0x1d543ab8a1d137a 0xbc434884e5064e) (w 0xa9e45e89568037 0x1a8c2c083b50035 0x19c4514401b8682 0xdf2185c6930502)))) (q (q (q (w 0x28a2216c0dd106a 0x2e8c4dd82370cf2 0x16e2389c6930236 0xe4e1c98a91187e) (w 0x1af426784d701ed 0xa0418583a918d2 0x108459286dc8753 0x8ba2dcc6930c52)) (q (w 0xd3c0f4837d0e96 0xec454e422f85e2 0x2e6c35d8382869f 0x154c0f58aa48707) (w 0x1c9e39381408eaf 0x22f62ae856316b5 0x25724d4c56918ad 0x12ec55c424d849a))) (q (q (w 0x293a54ec6bb0de2 0x2b5c4ab4a4f83ea 0xcdc38c823e95af 0x2e8e38d8304964b) (w 0x13f2214c42908cd 0x1c6c4de8ab50bbe 0x4144ab87a50f3e 0x255e06c869109ca)) (q (w 0x1e4a62bc74b0285 0xec42f983fd03a2 0xc2454d832906f2 0xbc41a1842f01f2) (w 0xff606c8691020a 0x31a621282430bd9 0x192265bc4c314b9 0x2cdc21080f7099a))))) (q (q (q (q (w 0x3de2f485e70d7a 0x32e644986011269 0x28a265dc3530215 0x228c1394a298d26) (w 0x30c33880f6997b 0x3de30e8693120a 0x280a65fc57d11cd 0x24141c68b31166e)) (q (w 0x1aec6028a038c3a 0x16c465b827e9983 0x15143da80f50dee 0x154c54b857d137a) (w 0x87c43080dd126e 0x2f645e2884303a2 0x208466088971966 0x330444b46f789ca))) (q (q (w 0x32dc5e588b0996f 0x3dc40f46f78dee 0x3dc44a4cc3902e 0x3dc42f4cc5911a) (w 0x12643244cc790ae 0x1a4c30e830f149a 0x92c11889b6949b 0x231c65e827501ba)) (q (w 0xf241e18075171a 0x293448888411672 0x100c1fd821f0762 0x330c66282e914d6) (w 0xf0e37b85fd0bee 0x29ae65e82b90c85 0x228c03a8b310c3a 0x1b14416831f1082)))) (q (q (q (w 0x24d218fc39f071a 0xae45b086430c3a 0x2812661c075197a 0x202c40f8b311146) (w 0x281444a4cc9871a 0x271430e88c6912b 0xae412982310c86 0x1e265eccbd04ea)) (q (w 0x245442b819100f6 0x1bc03a88810ff6 0x1cdc4b38431197a 0x2a5c3cd87910e36) (w 0x3742fb84e50aa6 0x2fa448740798546 0x22545e280791986 0x2cc42fb85fd166e))) (q (q (w 0xc7c1cf838d06f2 0x17f41e180431992 0x29aa021c6f70bee 0x263c03a8b311146) (w 0x10c453880d1106 0xf0c1cc838d0d8a 0x17ec37b85f70bfa 0x1f8c1e040438dee)) (q (w 0x74407a882a80f3 0x231a03dcb9b1456 0x24d218fc8bf01ee 0x2f421e1c90f01ee) (w 0x2c3c344318c46 0x1a3a37bc00d000e 0x404623468f8d0a 0x17dc65b47e3820a)))))) (q (q (q (q (q (w 0x2a0c5d747fb998a 0x23245cd83fb03a2 0x22c41aa80d912ae 0x2256174869d0bee) (w 0x15dc15381d11791 0x30541a6810505e2 0xe0c482831f115e 0x4f428188950d76)) (q (w 0x1fec5e582e90d3a 0x36401948959982 0x17dc1fe4033827a 0x222465b88831892) (w 0x330434e86c51132 0xff602188950aea 0x1a3c2d585ad1549 0x1a1427288b101b2))) (q (q (w 0x21822d6c105069a 0x2226174893711e6 0x18944c9865f168d 0x222455085490dc6) (w 0xd342d685751162 0xff402188950d3a 0xe0c46445ad8bee 0x140c2fb85ad1113)) (q (w 0x16b61fe8043027a 0x293455387571081 0x16a41748cc716ba 0x15d434284e50afa) (w 0xd342d683fd112a 0x17ba4abc043020a 0x1cf454d848f035a 0x160c2c08aa1085e)))) (q (q (q (w 0x24146638941115e 0x1c0c35d88f30fca 0x1a7436282e90786 0xd342d683fd0d0a) (w 0x1a3c1908011020a 0x22542ba89570066 0x2a6a019c0430a06 0x10bc64b8ab5003a)) (q (w 0xd34342869d01f2 0xbc41908011020a 0x15bc379401d9162 0x2a6c55083b10a92) (w 0xe0c18f40f98d76 0x4f428185ad0066 0x1b6a019c3fd0086 0x2f6450a854903a2))) (q (q (w 0x13941a681051346 0x1e446441ad8d0a 0x17dc3fd81ad13fa 0x6b45e58cc4835b) (w 0xce0218cc10066 0x231c0d6c2530491 0x250464b88ae8493 0x1ea18fc3210022)) (q (w 0x17dc458407b8782 0x1cbc51280308787 0x1d3c3a989671482 0x139417886e70e92) (w 0x2324018c6850d3a 0x228c0d680110786 0x6b62ec85f7196e 0x20bc3ab8b3d1159))))) (q (q (q (q (w 0x440188883114e 0x1394190834d020a 0xe7c5538b310d0a 0x1c821fec3790732) (w 0x15be442848f8c66 0xd5403d85750339 0x2814124407b8d3a 0x6b41fe856f1146)) (q (w 0xe741bc8cc11662 0xe641cf8aa7071a 0x26aa019c0430066 0xd3456b8451089a) (w 0x30c59b41ad820a 0x92611d8b568187 0x251c00e842f01f1 0x4140d680110aea))) (q (q (w 0xd54342869d0642 0x17fc2fd88b101b2 0x140c44480430066 0x1fdc2fd8043027a) (w 0xc200ec033088a 0xc606c83210022 0x2cc4018807b1191 0x36400e8379073a)) (q (w 0x1fdc2fd80431162 0x2f2c01984450c0a 0x7601984450fee 0x1c6c1f385df0609) (w 0x237a019c7a50f3e 0xe4c4d440438bf6 0x3e61a287c880f7 0x1f6c13f82950b75)))) (q (q (q (w 0x1e6c38d80f91172 0x1ec41980dd09f6 0x24142a48c9306f2 0x17dc46e89ed0c3a) (w 0x1394408807511be 0x221c45086850d8a 0x10c35d88d516a2 0x17dc46f41ad803a)) (q (w 0x316405d438d803a 0x2d7c398881510a2 0x8c401888330f36 0x20241bc807b09f6) (w 0x1a4c30e89050a92 0x3641c688dd13da 0x1b1427281ad06aa 0x2d4444388a10d0a))) (q (q (w 0x7402186bb11aa 0x2f6c22e8c4080f7 0xb4c46a86430c92 0x237c54083910bf6) (w 0x1ea42f48671120a 0x18745a888870476 0x1a5400e838d11ba 0x8dc52a401d80f6)) (q (w 0x19840bc854680f7 0xabc32140bb8cca 0x2a441d3848e835b 0x6b615c81ac871b) (w 0x2a421c9c1e9107d 0x1a4c35d89d9185e 0xf5460043a78c3a 0xf9e1c68c1287ab)))))))) (q (q (q (q (q (q (q (w 0xfa21fec11b02c5 0x165c40443e98ec6 0x1a442dc8629093a 0x114635f862a889b) (w 0x1b72247caff1025 0x1b8a2b7c6290ad2 0x159c54886e108a2 0x160e0138bb688a3)) (q (w 0x271a2d6c59b10f1 0x1a8c08445b985ee 0x16ee29289b08213 0x3e22efc69718d1) (w 0x1a4c2b740f98d0e 0x102e20584e88adf 0x25da274c5a5106d 0x1a9c54c45ef89d6))) (q (q (w 0xa1635482848c57 0x27d2347cac10fad 0x149c65146db8d1a 0x123e4a4848e8e07) (w 0x23fa228c69308a1 0x1564424473d8d16 0x1ea6345887a8eaf 0x300a20ec41d116d)) (q (w 0x19bc37c47c985ee 0x1ade35b880a8df3 0x5c23ebc68d164d 0x197c6434171840a) (w 0x1fee07f8cae8fcb 0x152a124c6970491 0xf3c22344eb89d6 0xa9e35182a6888f)))) (q (q (q (w 0x202207dc6a101f5 0x102c06f454b8d22 0x6204800081bf 0x2f0a204c69d15c9) (w 0x1a4c566440b83fa 0x20261068b728d43 0x322a089c0e10225 0xe7c1cd48138202)) (q (w 0x20de3508bc08737 0x37a350c6a111a5 0x18d432340df8d16 0x22f404e4635899a) (w 0x22ec3204849810a 0x70c64686f490f3 0xa34580487b8c62 0xa9a146c4e51822))) (q (q (w 0xbc41da810d0682 0x110c023827e854f 0x21426d8c1114ba 0x9043b743418d4e) (w 0xbdc34a8905062e 0xf444af87948edf 0x22260f481408f2b 0x2fe63f80bf1601)) (q (w 0x110a0bac1750391 0x278c26d861d0e22 0x2fe64080be8e23 0x22560f881f71009) (w 0x15b415885370de9 0xa0430e89f10c86 0x24145408633074a 0x35441648bd8d76))))) (q (q (q (q (w 0x8042e748d39016 0x255e06e883091ff 0x257e41c80dd114d 0x22c44bbc0dd1085) (w 0x26c606e8840931f 0x35442149c7915e 0x301425e49ed9042 0x27c62fe8936897b)) (q (w 0x17f441049f59126 0x18cc3204a159016 0x22f448284db1502 0x27d245ec61d0d76) (w 0x743be868506e2 0x19ac33c83389483 0x2d942fe8bd0949b 0x19042ae85630c62))) (q (q (w 0x18743fb84db013a 0x22ba520ca41097a 0x7439683c38786 0x27864f089368e5b) (w 0x29ae00e872d0e02 0x15d428480f504fd 0x136c52e87411706 0x17fc2fb89131533)) (q (w 0x1a9c520869d09ca 0x17ec54c89109543 0x13943538aa1127e 0x210a54cca410d3a) (w 0x81c1008821045e 0x136c43d8b670b9e 0x17fc2fb88c91226 0x16644a48a41003a)))) (q (q (q (w 0x10bc1f18326845f 0x250406c8105063e 0x81c381431f85e2 0x244418f881f1543) (w 0x8bc49f88c70bf6 0x1a1434e89490022 0x741e183511482 0xca117c72d14d6)) (q (w 0x1b8c1bc8a91131e 0x162c5b285630c46 0x1d043908b830c66 0x17dc48984db14ba) (w 0xce35380850bfe 0x271c1468a8f103d 0x158c31186e31522 0x18cc2ba858b10ce))) (q (q (w 0x29743a087211706 0x217c2fd891109b6 0x2a640428033127e 0x2904342869d0d4e) (w 0x29ac00e83c306a2 0xdf44214033845e 0x20843aa855b143a 0xed417887fb12fa)) (q (w 0x17dc464891310c2 0x741a8869d0bfe 0x6c2ad89c6851b 0x1fec1538911103e) (w 0x217c46385fb021a 0x44146893f1282 0x29ac2d4822f0066 0x7434e86c50786)))))) (q (q (q (q (q (w 0xce1ac880c8037 0x1132117c7c10039 0xe34487871318ea 0x17ec35d89d9091e) (w 0x1a4c272822f126e 0xd44520801b0c3a 0x288427b428d803a 0x179c1188417060e)) (q (w 0xc7e30e86931452 0x19ac1d3842d107d 0xbc42a48379063e 0x8bc462809d13b2) (w 0x1a4c34284e5051a 0x741a8801b0c3a 0xe9e03a8a54851b 0x205455c881d0e82))) (q (q (w 0x8c42b687310a6e 0x13ec2a5844d0f36 0x243c2a4883f01ba 0x2744ec86a7071a) (w 0x24dc42e85fb0d76 0x1a4c34284e5045e 0xd44520801b0c3a 0x2ae21dac28d003a)) (q (w 0x15d433583df06ca 0xa9c2a48379063e 0x217404e89d905e2 0xa341da822f118a) (w 0xf8434284e506a2 0x6c30e8693003a 0x916122880c845f 0x1ee5cb807b04fd)))) (q (q (q (w 0x1d403d88fd06e1 0x1c044538c93048a 0x8bc45888ad0bf6 0x6c30e801d0d0a) (w 0x2145b2422f9482 0x274353855d0ac6 0x3420a8a28848b 0x21411880070016)) (q (w 0x1a9c2a5855d0ac6 0x1a4c27286bb013a 0xd44117801b0c3a 0xd041f3428d803a) (w 0x37404e89d90f4e 0x140c12285fb051a 0x290400d861d0d26 0x212122c22f0b52))) (q (q (w 0xde418f8b650cd6 0xbc42a4855d0ac6 0x1a4c464809d13b2 0x3e4424428d8c3a) (w 0x1e6c514871b0cd6 0x1a142a584fb0462 0xde404e85490d76 0xa9e30e869313b2)) (q (w 0x304403a84390e21 0x374609895f13de 0x15742b18567054e 0x91414685fb013a) (w 0x290434284e50a06 0xd4411785a90036 0x18c46474245803a 0x190416984510752))))) (q (q (q (q (w 0x17ec45384db1496 0x187411782451162 0x290400e83e10036 0x12ec29f8b648037) (w 0x2ffc2718c5b0e42 0x12ec29f8866845f 0x17dc2718c5b0e42 0x175c4348bff045e)) (q (w 0x31ba122c69505ee 0x1a14146c7010d3a 0x278414689b4854f 0x290400e8685048a) (w 0x17dc42042458036 0x30fc5028a80863f 0x28a433889050722 0x2904122801b0476))) (q (q (w 0x175c1178868848b 0x21ac2fb82f70d2a 0x16a400d8a410d8a 0x24fa117c321048a) (w 0xd064b889110bf6 0x25e21d4c00d10a9 0x1cc111431f863e 0x15243e189db1342)) (q (w 0x2a9420b85750856 0x7a41a385770f26 0x140c35d8a17063e 0xf8434284e50d8a) (w 0x9142d4801b1482 0x4141a0801d1836 0x76504822f136a 0x16a43628743063d)))) (q (q (q (w 0x6c504801d01aa 0x2a8405f401d848a 0x8bc00e83410a4e 0x91400d8a410a06) (w 0x340038414803b 0x19c448286450016 0xc2c514855d0ac6 0x6c122801d0476)) (q (w 0xd44019401b9482 0x1ac2019c6b1003b 0xf2454e40bf91fa 0x91634388a8845f) (w 0x29c434e801b0d62 0x26604c81cc8617 0xc7e2ae856310dd 0xa1a13cc2790779))) (q (q (w 0x136c52e42b18562 0xed6529800c868f 0xcaa1dec38d143d 0x7f40d1432b820a) (w 0x8be353822e8347 0xc5a1f3c07514d1 0x259c115442d8466 0x2574192422b8ea6)) (q (w 0xf744a84325873a 0x1d8439343dd8d76 0x113635e82808873 0x3e21b9c3cf06e5) (w 0xd64450448f81a6 0x132c2e4454b86aa 0x156e00d8ae08997 0x1a9c174832517c9))))))) (q (q (q (q (w 0x6c302890a8acf 0x27da2b6c01b111e 0x235c4c882e90d76 0x1a4c2ec86c50e02) (w 0x6c48e856d0aef 0x18a4437456d8ab6 0x67418f858b0dba 0x1af436e4629845e)) (q (w 0x1924267831f10de 0x1a4c30e82e908ca 0xc7c26785bc8c8b 0x6c3628991013a) (w 0x156e2b6855b0bb2 0x15b64478601123d 0x223c2dec5fd1241 0x2482389c01b0e23))) (q (q (w 0x6c390c91f0bee 0x6c48e85770e4f 0x17dc48f45778e26 0x1904318831e8e27) (w 0x1b144c8809d09b6 0x87c381472d8bb2 0x156c39687268e07 0x2c22adc01b0aee)) (q (w 0x2082058c27b05b2 0x1c1216cc84303d6 0x8ac3d9857783ca 0x2c604b80b08457) (w 0x2a02382c7710e75 0x1a9c17b83a3184e 0xe6403c89fc8e4f 0x1cb61a2819a80f3)))) (q (q (q (w 0x259c3b085f30a0d 0x1cee2fb88dc8a0f 0x17ec453474391be 0x205a3b0c8b10eab) (w 0x1e9e41087718bf6 0x5021eec3dd1201 0x1a3d9c105069a 0x312a3e0c4cd09a6)) (q (w 0xefc3e747278e4e 0x7c40fc87e8877f 0xb444cc826a8f87 0x83c03e8239190a) (w 0x148428a42d180de 0x154449147cf8b22 0x1fee4a6871d0fd3 0x248a40acb1307f5))) (w 0xd1c4a648498d0a 0x1bf444c82e1068f 0x199c33f86b10bfa 0x33fc3590d36))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,237713202851742565558676144132),(3,119860593524869),(5,119860593524871),(6,119860593524883),(7,702641815212294172),(8,1491011),(13,16979255381),(14,98966247579705),(18,98967322140813),(22,112163609419941),(24,26297272793356932942725145),(25,6641512484055462871105),(26,1099004218327867565),(27,68010194790009567702106260),(33,12885499968),(37,59848285192545700758487175),(39,8052809884763821860513723162288153),(40,84627943571740694122012677),(42,1013430877135978650),(59,15099961385),(60,1139516820879220905),(61,567031852990540594182773309492),(65,9076770979996205965462),(66,139104731537615),(67,7969930299079092674713),(71,972865490711117959),(74,106115154460822),(76,67103020796430335752716433),(77,6715317487940734992405),(78,16980418780),(80,31133566511758590756855830),(86,1031424932129906845),(88,62871669679760696973426833),(89,8301827550826086908040),(91,5903665252851260727429),(92,68008829663386972093390998),(93,9039904516195933970589),(95,6715425561139867451457),(97,1139536612759666865),(100,65289410566464070132859025),(101,70374448881689),(109,2596457949340068861777887034310688),(111,3791296842547965798876687812898302277837701124),(119,76471679358095995268432018),(123,1139536613296578748),(124,1387141674270367764),(125,8296352310013454361379438493581316),(126,968373436022988947),(129,549707644132933932576710770832),(131,1108016912255041711),(132,11437373169657520111635),(133,11274756136),(135,97318054715526),(136,1031448023216103557),(137,67103500276667713489936531),(155,8449622213886123122823),(156,1013416030842953887),(157,14899863742),(163,123709487784081),(165,7969808679346279424133),(171,70376663457817),(174,534850246823776878918754173062),(180,1013428677844189334),(182,8707894637619850805385),(184,869298093518217369),(186,67103463518288104782012566),(187,1013430876934693072),(189,14027448510),(195,7969898751338826875015),(205,70376663482421),(206,139103120662711),(209,76472675441731484377055377),(214,15839125671),(215,5760432127447098322723087904333844),(219,139104731275445),(220,50780529785106249844572200),(225,13893181616),(226,129757473218736),(260,106115020087441),(261,1071986467646464175),(270,139101979811997),(272,968374537145360519),(276,1031427681311695017),(277,316941969902775763599687606303),(278,12617964804669589348377),(279,139102114029751),(287,9076653868811560534184),(290,12080554068),(292,1031434278448570537),(294,139103590424767),(296,10847144917140509089798),(301,1031423832416821381),(316,32038858770779428822024222),(319,100616858050710),(320,139105000005852),(321,792320314347832162433081147417),(322,8191327264456335212694),(323,12483674284),(326,522470888927928375),(333,6678405983748827086872),(339,436896998315532343),(340,1139534415481462938),(341,106115489931424),(342,9076798003793396162710),(344,105015844151468),(351,8043649699386536173714),(357,144294679032498808326202026140991415001134),(360,6678482549341814923397),(362,1013431975439237273),(364,702645111599407137),(368,122058073063596),(375,7933036810931807658129),(377,1022576255735541137062188507191),(386,11363464596172608667668),(389,9334863241599138136151),(391,139103590645948),(393,138553767764175),(394,103366241058964),(399,1139534415615606868),(401,11437260579666835849238),(402,139104731275453),(405,819741999438700567),(409,869295345544528032),(410,104465886920854),(414,99517413433477),(415,824256599485046934),(416,1867976),(419,8301940151813497913451),(423,869291495843684413),(430,1108005919353659542),(431,70377133244471),(432,11275264040),(440,522470888927928376),(441,13893116063),(442,531488534214221880),(446,93090424349583742737989661),(449,76472454166386937446080664),(450,7121253953303814242334),(454,139100905988253),(457,8264843959344669401113),(461,1026926830597570717),(466,139103590326429),(467,905318644200013977),(468,65894058146376852752597022),(471,1135011022027219100),(474,75566055071188231870718099),(476,137453383434415),(478,139101979730077),(479,9224241334949502181530),(480,106115691372716),(481,15302295604),(485,139103590695108),(488,105015642783903),(489,74357129247075501365379272),(490,12819202207),(491,824254950418931862),(494,9335151503315935322271),(495,76473634888614243275817118),(499,905329639316308121),(500,125733007899172368481189936),(504,139101174423712),(510,7969817686545936883848),(514,1031424932129874068),(515,1013428677843796115),(516,68725987008568),(517,6383334645262242160775),(518,93998484012079937745469490),(519,108311694327940),(520,109411205955716),(521,116008275722372),(522,124804368744580),(524,6752319076777224208414),(526,9076608800374458679348),(527,11953940561512800755716),(531,112163609419908),(532,68916446482413364322566276),(534,9002857884217955950761),(535,3467926510924654703377131268278102849885487124),(536,9335119974269313155112),(538,12027736546106405347334),(540,1906761921237083463626170269089812),(542,8449478084403054059680),(543,113263121064070),(544,117661167575174),(545,117661570228358),(547,1108007567077138589),(548,100617462055062),(550,139103590645979),(552,1139536614907035805),(553,68723839262745),(561,1013428676904665284),(562,139103322087600),(569,7933005268139210096788),(570,869278299288141848),(572,112709740839044),(574,113809252466820),(576,126035239624308497769332796),(577,120406322233476),(578,7785431306752970793092),(580,114860497225889371577262157),(583,11363464595622852796441),(586,128452353245149422426816524),(589,1139534415212847287),(600,1139544861982818492),(606,1867944),(610,9298059812248247607377),(613,8302034753247350743241),(620,7563957791726800871560),(625,139103120580789),(627,12544308438262912557124),(628,139102650802335),(629,316947712484904400320446332948),(636,1531274456545656852),(639,7933005268139679883414),(640,2596435660676373731903298160820244),(643,124825391327875843943227414),(646,972890232944361608),(647,139102986404013),(651,999917878962077846),(654,1013428127551529110),(665,309521886338924824917369618461),(666,576525631274541081),(673,8301940149613870915734),(674,3468402264857574031380),(677,105565196328985),(685,16979599447),(691,139101174423721),(694,15302197332),(695,1139548160047816861),(697,138553499295900),(699,106390194929469984248176671),(700,106390194929469984516341791),(705,108313439338637),(707,262472003637517751443241058334),(713,9076798003793396162695),(715,129757741613093),(718,1139531116677685405),(726,120410953269398),(732,1031424932129742981),(733,8191322753158112985223),(734,688169),(736,105015844151461),(738,139104597156028),(741,792320314347832162433349648413),(747,1868003),(751,1031448572972146821),(757,129757741613220),(759,12618104421206980812825),(775,576524530890579993),(776,32947139744644019507281964),(777,74357129233564152391909576),(778,16845750444),(781,1639370194458083372),(788,626473226745170889415316660308),(789,1126030763625996460),(790,1135037413527748780),(794,113812943798447),(802,9335083949319712481364),(806,106114684543129),(807,139104060145843),(814,4612068869480053645341),(817,124806717800596),(831,4969747493015137078937894200549401),(833,125352916467768),(839,815247201609703581),(848,69219194392096892892946580),(859,54709501580141129143402520),(860,1031424932129833108),(867,62870599741582824055120008),(868,1107989974488637606),(872,1107986124788383891),(877,114852675792881974466060341),(881,139104060407996),(882,1013428676904648840),(883,11363577188362450542617),(890,15973728446),(891,981897982156275784),(892,999903583029059756),(897,1013420430030348441),(898,2679079),(899,15385107025613780828180),(900,1072182108116885335159970635805),(901,135254829793439),(902,93394242494713510052200468),(903,70374448889911),(904,1376340),(905,15301664852),(906,102762974748764479068282900),(907,316950432383504056055876722708),(908,106115489980583),(909,3547445),(910,14020660466904212447324),(911,3350793),(912,1867860),(913,609133602681357536394523246726),(914,64877696131125),(915,1139536612088520873),(917,3449113),(918,70376663474229),(919,3514649),(920,3547417),(921,3219739),(922,9298028290349390544948),(923,3547421),(924,3547423),(925,125357211312192),(926,126035239624311246548402236),(927,1783483730447679532),(928,12819292332),(929,15302393920),(930,1031423831812808851),(931,3285329),(933,2531609),(934,1135037963283333292),(936,9003042535651304448173),(937,3383607),(938,109963243216948),(939,38690238296525518076616724),(940,3547447),(941,1031448023216267433),(942,106692426510479379246260280),(943,3350847),(944,13423247412),(948,3547457),(949,32946918275626545650696196),(950,7969754636151019479173),(951,9335083928978076377238),(952,109961364168728),(953,2990417),(955,80273342496875),(956,8744783630414584029382),(957,1013431976714756297),(958,11274821689),(959,756685010740740136),(960,1026900988382969956),(961,14610298737421724516418),(962,20771337592410081520240230993746149422),(963,900800198816596040),(964,80273342496852),(965,262470492148165809933201719312),(966,864771401797632064),(967,1134987379439861884),(969,215427259092119380839597547540),(970,549700692145356836058130727057),(972,38690238328064460303278105),(974,1531292599292960835),(977,11474406286437630132246),(979,13423018008),(980,126035239624324990443864141),(983,963850593599782998),(985,10330568524683647590420),(987,3514721),(988,819735405523927094),(990,3121511),(991,3481959),(992,119860794826885),(993,702640713217089569),(994,80273342496870),(995,684627416702812184),(996,9335052405979573805214),(997,1008886589873487968),(998,100617461948569),(999,9076811512392852250822),(1000,810728206269186100),(1001,657604719426961424),(1002,9335043393831979688086),(1003,37783433354946641343717405),(1004,8412688185645274931336),(1005,7084373967159050666048),(1009,58337386136381010359820311),(1010,1112515015465148580),(1012,68726658179165),(1014,12953493664),(1019,1638568),(1020,1134992872366907445),(1021,1711506404651393121),(1028,1013416031178530975),(1033,316948316947818711234459721753),(1034,869299193499730077),(1042,981897982155882520),(1045,2393557092255555536847344857432084),(1050,11400610305692517679124),(1051,69219194392096892892946496),(1060,958571),(1065,10330568524683177787400),(1066,711649014467035166),(1076,9335151503865019818162),(1078,824251651548455047),(1079,119860593524820),(1080,8449622214435878797445),(1081,98966516703367),(1082,9076667379610442629270),(1083,262472306053458110236139733022),(1084,8707836097972124852420),(1085,999912930219991199),(1086,7969961813278951940243),(1087,14362787959),(1088,711654512695975969),(1092,84627205701971148200394772),(1093,1013431975707672733),(1098,702645111263600673),(1101,114852675792886373586526293),(1105,106115355779241),(1106,940873120095352198416701071405),(1114,8191327264457341788313),(1117,8818516562414382162116),(1118,139103590490293),(1126,106115154485408),(1129,6198808653876867432469),(1137,135802303979684),(1139,316941969976553742040918384669),(1140,130857253478605),(1141,8264965591174996852832),(1142,123710025072775),(1143,711652310518341665),(1144,999917878961823879),(1145,1013416031648350367),(1146,100617260728470),(1148,106390084249006641368277023),(1150,100067638255673),(1151,8302034753246813479069),(1153,65289410674550461256761476),(1154,139105000005820),(1156,9334876759545986842757),(1163,9076770979996205637767),(1170,14610298723676822274079),(1176,981902380337037398),(1181,113263121064103),(1185,4612122914324849532953),(1191,999917878961578119),(1192,9335178535359059845294),(1193,1107989974220185750),(1194,846776247090651269),(1195,6715317451105015078933),(1196,120411020517574),(1197,106115154387104),(1198,12953575596),(1199,7379508363184359145493),(1200,869299743590973588),(1201,8449478080004806123673),(1202,972895731106570438),(1203,3383639),(1204,292179541232660548004851425302),(1205,3416445),(1206,103065206037019005284663316),(1207,2596457951153752788647355769126944),(1208,1638501),(1209,15973728467),(1210,9002826357370961207429),(1211,702617622667501589),(1213,106115154460838),(1214,93694961032856553415680031),(1215,67707741825542844557983889),(1216,102763306875732796166021140),(1217,999917878962176150),(1218,972895731106177177),(1219,131404995559591),(1220,1013428126947401881),(1221,8302034753246813757597),(1222,762606125262424593148619759641),(1225,139104597278908),(1226,1031432078955454612),(1227,824255500174696583),(1228,53199193175658590463164552),(1229,981897982156111924),(1230,65287639638491247896166430),(1231,1013431976714764489),(1233,139102986444981),(1234,2596440612436604691929739217338390),(1235,123709488177312),(1236,9335047910077265846336),(1237,3468379745758919294996),(1238,3121461),(1239,977365238222078024),(1240,8412417914134711410709),(1241,76171551115762211568451614),(1242,15302311990),(1243,2287643992259098345492),(1244,14899724463),(1245,100617260621974),(1246,3416405),(1247,2596435660676447550407540109606932),(1248,316950432567971496792972238868),(1249,6567725519850956898328),(1250,1387138925356941332),(1252,21270000853023623231395072899421569044),(1253,135802303979668),(1254,6752323566078972657687),(1255,15532680978203457241156),(1256,1008926177124515936),(1257,9076667379610442653865),(1258,8006751703237483102272),(1259,8006598580850152505374),(1260,139104597409980),(1262,68725986754615),(1263,1013428127148458119),(1264,15302656096),(1265,1013428676904665224),(1266,2596457951153752716583163855863828),(1267,9076798002144061571207),(1268,74356907868128918665355417),(1269,67101249760377172994998414),(1270,702645111599308821),(1272,15033172009),(1273,139103590662340),(1274,15033761888),(1276,9076622340864785719431),(1277,1013416030843027613),(1278,106115624304809),(1279,968384434159108228),(1280,7047480494406002516116),(1281,139105000005825),(1283,70376663851064),(1284,15302066200),(1285,68725986746393),(1286,104465887019158),(1287,8301940149614139351175),(1288,8590385205),(1289,100617462005910),(1290,11275534360),(1292,972890232944377992),(1293,1031430430090764457),(1294,3416373),(1295,139101979771037),(1297,210474592166826171374978236436),(1298,3514709),(1299,70376663556149),(1300,139103590695076),(1301,855784546259771542),(1302,9335079444064575684662),(1303,6641553030194527731764),(1304,7895931627206777421888),(1305,106114214822024),(1306,1031430429688012936),(1307,725165861937872960),(1308,73752924623203818026598532),(1309,7121298999746992775313),(1310,869295345343062151),(1311,999917878961954963),(1313,139103590547632),(1314,70374583345208),(1315,9335065933273479381197),(1316,824258248953741447),(1318,124807321936022),(1319,84628386293598462681448465),(1320,8302007725051375820960),(1323,869294245496037512),(1324,106115624149152),(1325,129756332138665),(1327,2287643992258964013076),(1328,9003042556543166087317),(1329,703187724824897537175839735820),(1330,968374537145335958),(1331,96768366002309),(1332,106114214838408),(1334,2596457951153051578161181973782553),(1335,74357719556396108056346774),(1336,98967322034233),(1337,115154464233165297031725092),(1338,1098994319703179412),(1339,702607724915138581),(1340,93091568128783305247465492),(1341,968389931113570457),(1342,139104731644126),(1343,792726454291079303),(1344,139100905971886),(1345,2393557092255555536847345260109844),(1346,126035239624324992524320828),(1347,2596457951153752739106110466129952),(1348,2596457951153752739105010149195808),(1349,792726454156796037),(1350,968373436358566035),(1352,139100905914525),(1353,6678424000340991131676),(1354,76473634987712128990462130),(1355,12544222866021097578525),(1357,11437373172956055117849),(1358,139104731390142),(1359,15973613741),(1360,1013420428419653785),(1361,792728653515522181),(1362,2352987320683521464206593913700372),(1363,810733700538114069),(1364,1013420430366113945),(1365,7708157487304587255841587886260244),(1366,67102466970721374605377560),(1367,1098981675453816996),(1368,563014832392773688),(1369,9224227821401236897926),(1370,11363577185613537116185),(1371,38690238296523319187750941),(1372,139104731513022),(1373,9003038032051945513128),(1374,38690238449674296438202388),(1375,106115557138606),(1376,103915996954781),(1377,7084401004151520624668),(1378,114852675792886372512718908),(1379,1098977826827509908),(1380,972865490711109768),(1381,792726454156828805),(1383,864776896871931929),(1384,2793753),(1385,84626873547985631519580168),(1386,84627943571747290721992712),(1388,1031423832416747653),(1389,2352987320683521356116354364768264),(1390,93694961046367352297668639),(1391,139104731644094),(1392,15302459476),(1393,7674624745369370738828),(1395,93391585839274183843061782),(1396,137453853221047),(1397,316950433490362762365474431005),(1398,9298023808193998979227),(1399,8301940156211544694937),(1400,7084252354570109820981),(1401,12617996332616766644255),(1402,287228385649131817761157406740),(1403,5903665252851260653701),(1404,15973589168),(1405,113260906135695),(1406,106390195055573523063545888),(1407,1008928925768999008),(1408,1013420430231675033),(1409,1540282755446382614),(1410,15100870713),(1411,12544348966810663755796),(1412,68725986746421),(1413,972895730301067411),(1414,76167972019532010070442038),(1415,1126023616330735799),(1416,292188911588520833979833827348),(1417,106115557081245),(1418,76167787430468789033402392),(1419,9335052399374651277364),(1420,1107994922022486151),(1421,950360137964634246),(1422,2393611563128515285705901730201622),(1423,73752444805181622010978437),(1424,67707741866079089696358548),(1425,106115154313373),(1426,74356059205299441707139240),(1428,8301904131263621701780),(1429,1013428677844263072),(1430,8302021240249377882269),(1431,74355948493304304097362073),(1432,139101174472878),(1433,972865490711134341),(1434,139100905988277),(1435,12953534641),(1436,139101174489269),(1437,1638441),(1438,123708548440233),(1439,1107986125795221654),(1440,103366240837765),(1441,135255903707313),(1442,9076811512942943682758),(1443,135254829965484),(1444,106115154485398),(1445,2064501),(1446,1139545962031095998),(1447,8043748802220925706372),(1449,2596457951153752788644606385995844),(1450,1013428677844287638),(1452,1126035159524974767),(1453,981897982156128310),(1455,125907840344228),(1456,130856984846512),(1457,1135026966690889852),(1458,119860593524838),(1460,85772108734599),(1461,12544348967910376710169),(1462,999905232900497577),(1463,1099004218328064201),(1464,12080021545),(1466,12544348966810663952413),(1467,123709823844559),(1468,135255903682739),(1469,869295344739156125),(1470,100067638190121),(1471,1013416031312748701),(1472,9297978754048064987190),(1473,135254829940908),(1474,1134992874849968189),(1475,106115020169376),(1476,9297978755151536250903),(1477,1099004218327802025),(1478,58337718263382866656002100),(1479,125907236135076),(1480,125907236135081),(1481,2596440612436530882432694040633366),(1482,563014832392511544),(1484,106114684674208),(1485,1139516820879122592),(1486,7047444454062500708488),(1487,1098981675319574661),(1488,8707876618271994740800),(1489,15975150614599996571668),(1490,316941969902775772945469136925),(1491,9261373529272213880982),(1492,135254829883564),(1493,14899667116),(1494,139103120842942),(1495,106115690315806),(1496,106390194929469434357874719),(1497,19275672131033363205785930835484155924),(1498,139102650900639),(1500,61662596385281466688635033),(1501,981897982156210240),(1502,62871559003799854209179781),(1503,12544781329417523314708),(1507,106390195055573522459525152),(1509,139101174407337),(1510,7969961827575153287318),(1511,114852675792886372512571451),(1512,981897982156013608),(1513,139104597016749),(1514,123708011520157),(1515,73752924452054386326446228),(1518,122058744193205),(1519,869298093987979421),(1520,869298644079050780),(1521,1139516820879220884),(1522,106115490046128),(1523,139102650818719),(1525,139104060186805),(1526,14899601567),(1527,905332389907144840),(1528,108312969494662),(1529,792320315380849828911548465183),(1530,1013416031178530973),(1531,968378385771700374),(1532,138551351058529),(1533,1031417234541576325),(1534,1008928926910218396),(1535,16980025517),(1538,1867817),(1539,125358687567913),(1540,63144577098891861946400707908039254052),(1541,869299194304913553),(1542,8264952076524132671509),(1543,8458081755156237015120613089124434),(1544,1013420430365892761),(1545,810733705034899477),(1546,8412526029114077519893),(1547,118209782390943),(1548,1130537659036631188),(1549,100065759207481),(1550,9297978721614351212598),(1551,7969930301278451204229),(1552,8412688185645274824836),(1553,1589821251701473300),(1554,562997787881906232),(1556,2596435660676447550407540109213716),(1557,8191327264457543311495),(1558,137455463809199),(1560,7895918079571503816727),(1561,70376529338423),(1562,8301940149613401129108),(1563,55012618830098828113281158),(1564,52896740328292604724740232),(1565,70377133318199),(1566,85770296369245),(1567,12483698857),(1569,783720903834050715),(1570,70376529649720),(1573,1031427681043259561),(1574,1013431976714305681),(1575,684615317376630808),(1576,106390194929471083625586717),(1577,1126035161672704199),(1578,122609909424262),(1579,11400340052877007552520),(1580,1004414879975858240),(1582,125908041703600),(1583,8389140535),(1584,68009383128760127515590720),(1585,74357129233564152391721113),(1586,557138307568823636464294699177),(1587,1031427680908943508),(1589,68009309341783832677384256),(1590,316950432568012042933312421917),(1592,609123627825693951110115786888),(1593,57128497286855859746668680),(1595,9076667382909313130665),(1596,64685206122769361331617926),(1597,15101190334),(1598,2596440612436530882432696322351126),(1600,9335083936124767641753),(1601,9297920205609078169724),(1602,815247201072816281),(1604,2535541386516779351824868166516756),(1607,9335065932723052249140),(1608,7969957320676856627334),(1609,1062975419631083653),(1610,8449545647194900054152),(1612,1031423831812767891),(1613,135805055565988),(1614,9076694401208206639236),(1615,100067437764742),(1616,819748051920945286),(1618,1013430876934611104),(1619,19275672131039407834775915940630675476),(1620,20771540404127925831882873617476927508),(1621,129756131041456),(1622,936859236565573641),(1624,125908041466029),(1625,106114214764697),(1626,869291496783978649),(1628,125359359328352),(1629,11274756149),(1631,316941969718299325008984662045)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2079870 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x175c14a816d10e1 0xcbc31288690dbe 0x1bf4379894d0e82 0x90c2128b8e8dbf) (w 0x19f451385d71166 0x1a6c3798741065e 0x238433f86df0cfe 0x279c3bb8515161e)) (q (w 0x2d542c88a3f0d52 0x2534340860e865f 0x1b4551460f8d76 0xb844c382db0cff) (w 0xb6e1e4897b0dea 0xb6c47086fd0c1d 0xcbc33a86bb129a 0x1aa44f387770a2a))) (q (q (w 0x245216dc591147e 0xb6e16d832f8bf6 0x17ec37e83471229 0x2c6447a8b1b0d62) (w 0x19ec34d86a90a26 0x1a143398b0f11c2 0x158c00343479246 0x2534083863112a2)) (q (w 0x1ac437e86ef0de6 0xd1c0b481310eee 0x248c470868506b2 0x199433d84ef161e) (w 0x1aa451f82db0ce6 0x41e2c8869b1196 0x41e0838521065d 0x2abc29983a31299)))) (q (q (q (w 0x9041d88359108a 0x254c34b88e1015a 0x2b63068b490892 0x212434d8ab11299) (w 0x23841e48b4c85b7 0xb6c34987250747 0x1aa405688b306aa 0x2502056c8490d36)) (q (w 0x2b605682db8bee 0x23844a685671131 0x1ac438086fb0bfa 0x144e34d868706aa) (w 0x22644b587270ff5 0x3d40a085fd0e52 0x33c097886303be 0xbdc56c89230d0a))) (q (q (w 0x14ce09481310eee 0xd6444c8c7711c1 0x1a5c5cf853306b6 0x1aa428988b305ee) (w 0xb6c09481310eee 0x232c0838939015a 0x1dda056c947125e 0x25442b1800b000e)) (q (w 0x28fc5aa82ad0cca 0x16445d686bb0d52 0x29f45d684b707b2 0x41e0b485910d52) (w 0x252056c0ad1045 0x5a647083a30cce 0x1ac216dc69b144d 0x24521d1c69b1092))))) (q (q (q (q (w 0x17ec45989411902 0xe8c513877d0bee 0x1aa409181690d36 0x48c0b487011196) (w 0x41a0b4c8cb0d52 0x48c0b489390a46 0xd4445941079196 0x2c3c47a897511c2)) (q (w 0x199433d83470eee 0x2d5414280490ce6 0x16442918989147e 0x1ef438e41698246) (w 0x10ac12585510bea 0x182428b82851246 0x1a6c4a681230c16 0x7943f4896e850b))) (q (q (w 0xd1e37d860d0c0e 0x1ddc42282111665 0xbfc459891715d6 0x2545fb833514f6) (w 0x218c1a388e10792 0x1bec14285750b4a 0x48c354860d1092 0x5a60b48939129a)) (q (w 0x41c0b48525065d 0x24bc4658947015a 0x41e3328514815b 0x5a612982e91029) (w 0xa161fd8377166d 0x156418489ad0dad 0xcbe1c3868d01ba 0x1a2c06e896d16e9)))) (q (q (q (w 0xda40ca8180868f 0x1a0a1d1c1bb018a 0x206446b83590502 0x1af434e801b0ab6) (w 0xa0457044b78aba 0x267a289c55d0d7a 0x17fc49545338aba 0xb041434609921a)) (q (w 0x182423f85171276 0x14cc140863f0c72 0x5f40dd81bf037a 0x17341068207096e) (w 0x1b74370829d0b92 0x151a0dec6bd0aba 0x157435e81bd07ba 0x146426d8608837b))) (q (q (w 0x199434985470376 0x81c25b81bd0cbe 0x17342e486bd041a 0xd1440741bb8aba) (w 0xd3444f41bd86aa 0x10fa0dfc1bd101a 0xe8c0c085170012 0x279c21f42c186d2)) (q (w 0x1b8432f86128747 0x13bc15482c107bb 0x173410981bb0583 0x14cc2ae86bd08fe) (w 0x157435e82810c12 0xf7225bc5330036 0x11fc27782a9032a 0x6562ae86bd0b9a)))))) (q (q (q (q (q (w 0x88c0ca801b0c11 0x12dc29981bb0b9a 0x172426f86bd0502 0x11fc16041958aba) (w 0x173410c81bb0d7a 0xa040ca86090aba 0x14cc00d855d0d7a 0x15742e484db0a26)) (q (w 0x17dc140891e832b 0xd641a688b88377 0x7cc0ee87ea8553 0x21440ed87f48583) (w 0xe7437143dd8582 0x6c45544b78c4a 0xd5440d45139152 0xc2e2ad830a8a67))) (q (q (w 0x281a305c58b15d1 0x2c1448f869d0ab6 0x1a4c314460d9736 0x1c82306c6bb0c1a) (w 0x1dba185c30b0c8a 0x2f8c0778399017a 0x183410c87210616 0x3bc24d891a81df)) (q (w 0xc2e2c784ca81df 0x132e1f98a2b1661 0x9b21c1c49b0705 0x1ca450e83050462) (w 0x94c07a83550282 0xde41fb8b310996 0x35403c88ab0706 0x2dfc5cd883d03a2)))) (q (q (q (w 0x3bc00d849b1036 0xc162fe892c80f3 0x1e400d83839122 0x1874495407981de) (w 0x14e0298ad281df 0xfc203cc49b00f1 0x224203cc079043e 0x1aa44f4449b980e)) (q (w 0x18363528a7c8997 0x12b6256800b087d 0x183e20884131689 0x41a0cac5890329) (w 0x1a943e741078cbe 0x91634282448c27 0x1b62314c669174d 0x123a31fc6d50c96))) (q (q (w 0x21b43c3448f870e 0xd043a2823b0b72 0x51400a81408c8b 0xf440978338802b) (w 0x8c13743d18d52 0x18fa325c23d0bda 0xb1c3c546698c2e 0x13dc32986b0858f)) (q (w 0x332341c7b5137a 0x33627882ff0252 0x1af620884130a29 0x1b56461801b1181) (w 0x4d236bc2fd166d 0x6c48e46d9817a 0x16842cd899a8dbf 0x16444b986128e3b))))) (q (q (q (q (w 0x1c5634287148c27 0x29ba392c6bb1209 0x73435284b9097e 0x10fc28f44b98b46) (w 0x1bcc37a86730c62 0x308c2d744bf8d4a 0x1a0455e86b08b47 0x19ce097833e8b5f)) (q (w 0x2c4a393c12f0f29 0x31dc625476f812e 0x1ee43bf87d10eef 0x1dfe1a6835b06aa) (w 0x279a2c7c58f13cd 0xf341d647958b12 0x9aa13dc36504f6 0x28f45a443ad84ae))) (q (q (w 0x17dc49547bd85ee 0x22ac49684050f9f 0x1df41a488c306a2 0x89c03782748fd3) (w 0x2c8411982df190a 0x45407188f5167e 0x1fee3e686a705ee 0x1a9c3fd89f90f5d)) (q (w 0x47c52447fb85ee 0x206c07587e8902b 0x1fa61a888ab06b2 0x206c3be83e10ff6) (w 0x22ac1a488c306b2 0x47c3d747fb86a2 0x30d43044823822a 0x1ebc41180e30e8a)))) (q (q (q (w 0x22ac3fd88150fd2 0xd241a8881b1186 0x1eba304c3590efa 0x27923f4c05d00d2) (w 0x1c3418686590cb6 0x25ac604430d8d16 0xe1c1a3470d943a 0x2d425980aa868f)) (q (w 0x271407f8ae68967 0x67a3fdc0d306aa 0x622422c0bd018a 0x7ec08941898a7a) (w 0x68457681a88227 0x16262c482ac8343 0x1f5a124c43d0491 0xcba21ec6590cb6))) (q (q (w 0xd5421e83470cae 0x1eec38487b4865f 0x160c25285ea8cb3 0x1944367408d811a) (w 0x16d434184910d62 0x12262a8868b0912 0x146a2c1c6271955 0x10dc0034683822e)) (q (w 0x12644cd4709969e 0x1f42257c537095e 0x10323ebc121022e 0xbd617a810909da) (w 0x266a15ec2bd050d 0x6545958c8f194a 0x4c409487d0881b 0x191c14e82bc89db))))))) (q (q (q (q (q (q (w 0x2a2a15ec3650c92 0x1544454484985ce 0x1a2c2728c2890c7 0x2c4c1ff48678aa2) (w 0x21ae2d2844690d3 0x32d2459c6d707f5 0x30a2465c2111732 0x1554609896f0cae)) (q (w 0x3172480c68b105e 0x2cc4061491189a6 0x194454240c385ae 0x1c744c149158ec6) (w 0x4bc354851e922f 0x24be26d87609247 0x24e637d860d116d 0xf9a49dc4cd0ec1))) (q (q (w 0x138405185bb04be 0x2dc444184030436 0x1a941928ae9176a 0x24e4450863d0c66) (w 0x14ec28984af0e02 0x323c45684991336 0x18740d640a39276 0xf9c47883c304be)) (q (w 0x1a7c3588b7d1106 0x6b62898525113e 0x228231ec6a918c5 0x227c0d6869f017e) (w 0x144c25785250c7a 0x12644cd82450a72 0x28e3b080a31276 0xd341d88bb31099)))) (q (q (q (w 0x22843528ab9176a 0x6b62898701162e 0x248c09784590559 0x227c35483f1044a) (w 0x1374358834d0a96 0x1ed44de84fb0ca6 0x7ac3b081ad0b6a 0x20bc051880d1826)) (q (w 0x14e44548245115a 0x24ec4cd8c8f0ac2 0x12bc2a484c30a26 0x116429740a38932) (w 0x120a0d6c2ad0a3e 0x8f40d681310252 0x176c35488af0bd6 0x139436788ab0c2e))) (q (q (w 0x140427d84170cae 0x15ac29c8681095e 0x1ed44b589bd0932 0x22a426185490b6a) (w 0x28c45b88ad0df6 0xba4036827487e3 0xf0c11e884909c2 0x3340d681310906)) (q (w 0x14f423f84af0d52 0x28c24c856b0a72 0xd3444f854b14e2 0x1a9c22340cd901a) (w 0x22ac2728813109a 0x227c1f880cf019a 0x1ac41a68a710a96 0x15cc34084af0a92))))) (q (q (q (q (w 0x22a445688b70df6 0x72a066c80d0146 0xb9c1e383f90ede 0x20341a68a71113e) (w 0x22840ef884d0d62 0x20340fa87f103ee 0x15ac29e80cd03a2 0x1a0425785730932)) (q (w 0x22b405188b70df6 0x33434d88b0819b 0x6b6292863c819b 0x1ec31586391925) (w 0x22c42fe88831722 0x72e1e1845b08c2 0x1ec00184251921 0x22c42fe888300ea))) (q (q (w 0x1d840d681cb0786 0x18e437741cb895e 0xf0c2fe88831926 0x149428c87d71162) (w 0x33425787610d4a 0x12642b5853b0a72 0x32cc44142e78146 0x22ac14688a116e2)) (q (w 0x3340e5889f05ce 0x15ac2b9853b0a72 0x22dc3408499115a 0x2d1a051c92f0146) (w 0x25cc4b240cd8d4e 0x3de59880f68397 0x28c173c44d1335 0x3dc48886490c6a)))) (q (q (q (w 0x3de1e1861d0186 0x192405184cd05cd 0xb9e1e1861d1222 0x324c1f8cb711105) (w 0x6521fcc3c30c3a 0x111e28988ad0a42 0x1c0444f869f017d 0x253c09387d0817f)) (q (w 0x304425d851d0446 0x136c384899b08d6 0x190420685630a42 0x136c29084510502) (w 0xfe407b88ad088e 0x30fc35f82d305d6 0x144c1e1861d07e2 0x384113412785ce))) (q (q (w 0x1f5c27f84730fa2 0xf441ba801d0442 0x1a6c2d480bf05fa 0xbac61f88b1024e) (w 0xb9c1fc83f105be 0x144c12280f71142 0x32608e80c8817f 0x28ea07bc06b0909)) (q (w 0x1684306412785da 0x17fc45342e78c62 0x1c9a1bac8af017e 0x150c3b043d183fa) (w 0x1141f088ad145e 0x2465980f287f3 0x11402e815b0006 0x111e05f8760881b)))))) (q (q (q (q (q (w 0x243b080f308e5 0x3ce0c580450006 0xde419683b113f9 0x195c3dd8a870eb2) (w 0x15545c985b30cb6 0x43445b86810df6 0x3cc45585130afa 0x227c34f824b03b2)) (q (w 0x1032079c3f904ae 0x3cc426432d840a 0x32cc41740f3865a 0x3ce02e8a6901e6) (w 0x28e2e880a30b99 0x2f4a196c6a5168d 0xfe6352832d064a 0x1aa417f81290675))) (q (q (w 0x11360368bfa881b 0x204c228c4e51151 0x1034455846190c6 0x2fc45b844d0fa2) (w 0x11340308a68889b 0x213410c88ad0786 0x1394409444d83fe 0xf040b444858aa2)) (q (w 0x11743244169846e 0x4a443a8b910c42 0x22a424288ab0d52 0x9d403687d105fe) (w 0x95c1e182e902d2 0x213405f88b7089a 0x1d8410c88ad03fe 0x152c53886af0d5a)))) (q (q (q (w 0x5a6406834d113e 0x102c0258c43038d 0x12e0fe812d0126 0xa0c1f783b70f09) (w 0x4b637f81f717e6 0x1c6c06e8a79152d 0x71e3da89bd0f76 0x2dda0ffc36f0561)) (q (w 0x110c23b847f0ae2 0x6ea1dbc4db08d6 0x1aec48d82e7063e 0x1c04493891d0ab6) (w 0x81459041bb8dfa 0x9c2508426863f 0x9d431d85ea804f 0x8e4202801f0056))) (q (q (w 0x1bbc3618c3e889b 0xa4415844af8c8e 0x21cc61a429186ca 0x298456c42b1808e) (w 0x12ee34b82430bbe 0x2a5201ac6970069 0x2afc3a844cd89de 0x204227fc6970782)) (q (w 0x2b1c47a45018efa 0x6c448451f85ee 0x2bc44724539911e 0xc1e34383070ff2) (w 0x14ee55b80dd0ead 0x1702012c025094d 0x1c14128454385fa 0x85c6264251886a))))) (q (q (q (q (w 0x10d62f98322842f 0x2b522b5c43f0a35 0x1e8c19145c186aa 0x2bfa2e6c4e5020a) (w 0x48c41145db8b32 0x18361e28a2a8bbf 0x182a216c3950859 0x1484185460b8d82)) (q (w 0x18d627787948617 0x13fa32dc4f10d05 0x1a2c44d43c5878a 0xaf614882bc89ff) (w 0x14ea0e5c5a10395 0xe4128453b870e 0x94637e8a268073 0xbd2341c68d0e19))) (q (q (w 0x41421c42f58d46 0xb1e13b82c68873 0xb2a244c6fb0911 0x191445342c7858e) (w 0x24642fd894a8597 0x8ec43687c48c8b 0x22c41a087450b72 0x2322165c2cb0bf6)) (q (w 0xb2c351c8bf0bf6 0x1344210846c8597 0x1d42c583c31336 0xd442ca82cb0a4e) (w 0xeda356cb050692 0x2054577852700ea 0xd241a882cb0d5a 0x1ab6281801b160a)))) (q (q (q (w 0x105c28284810f3d 0x134450c846d0856 0x20c42ac858b16b6 0x233c44f8aef1702) (w 0xb2c03a85270d5a 0x2c14272801b0d3a 0x15d41a883490d5e 0x8ec5af44818b2a)) (q (w 0x2c142c588251412 0x120400e859506b2 0x12061ac84810f4e 0xd2416583590f4d) (w 0x283c12f44d186a2 0xabe1388275055e 0x26d458280750476 0x13441a88349113e))) (q (q (w 0x17dc42f4505960a 0x17dc4a246ad90c2 0x20541db46bf9296 0x1d41a883c315de) (w 0x2c1426885050a4e 0x1042382c5030036 0x16e43a2823b10da 0x1d4088807a8e1b)) (q (w 0x1c363868c108e4f 0xd4428287050e4e 0x296a282cb0509a2 0x136c58282e10c42) (w 0x282460d801d05ee 0xd6424084d10a0a 0x2d8440b401d960a 0x2afc15c88210bf6)))))))) (q (q (q (q (q (q (q (w 0x1dfa170ca1b1146 0xc5c4718b410182 0x22fa060c697062a 0xae446485fb16c2) (w 0xf40608abf04a6 0x286c451826d04ea 0x306582823b069a 0x11343388b910c55)) (q (w 0x1d0c56c84bb0056 0x26ec092812b0f1a 0x1012240c2f70b32 0xcdc3a182570db2) (w 0x12ee35382f7141a 0x1d0c2fd86211741 0x12ec3a082df11be 0x2c1440882a90902))) (q (q (w 0x12ee01e825e8903 0xfd41198a5704da 0xf245c3895d079a 0x2c14281801d0902) (w 0x15142ba8b6c87eb 0x228c170826c89a3 0x2c1411d8a1b18ce 0x156426880cf1412)) (q (w 0x1adc4078805021a 0xc0403b85a9189e 0x12045828bf507ea 0x26d2170c503003a) (w 0x1204170834d0182 0x31da060c503003a 0x1dda170c9fd0d4e 0xb8406044d18d4e)))) (q (q (q (w 0x2c14281848107ea 0x199c5c540c1803a 0x3d413f8a0d149a 0x207c37985751606) (w 0x18fc36985dd0d66 0x289418689670fbe 0x2c1c2ac83870f22 0x304c40283c90d4e)) (q (w 0x209c4068bd5037a 0x1abc27286850036 0x266a0decb050182 0x24bc17481c318ba) (w 0x227c30583c30ec2 0x2c140de834d06aa 0x152c40841bd8182 0x30600e80c1037a))) (q (q (w 0x58c10982b1076d 0x318421284571206 0x17ec63588d513aa 0xd1445c874311be) (w 0x6c28185a91142 0x6f600e80c1160a 0xc843a1870d0595 0x10c46a42b18602)) (q (w 0x10c03a82ae8087 0x2672157c2b10476 0x259c28580f5021a 0x20cc2ac84f70f22) (w 0x105c215845715de 0x31ac63088d513aa 0x22e415788dd0bfe 0x16a447281bd0562))))) (q (q (q (q (w 0x1394342801b0d3a 0x76060801d160a 0x6f61a087031609 0xabe11b8bb91721) (w 0x1d841a283c10d45 0x100c15e84d7055e 0x2c1410f82e90802 0x2c1410f8249037a)) (q (w 0x30400e8703037a 0x306522801d960a 0x22da01cc4ab0071 0xe20dec82701b2) (w 0x214c1168b0304c6 0x41427287290f3e 0x13ec3668a108073 0xe450e89bd0dce))) (q (q (w 0xbc42178329064e 0x1394342869d01b2 0x32b42854039820a 0x1ca4272869d0b82) (w 0x185c2cb42498f3e 0x105c27a86db0d06 0x2b02131c37f12d6 0x2d7a158c847167a)) (q (w 0x32c2012c61f004a 0x87c16a42cb85c6 0x2afc1cb80b085c3 0x2c61768c0b1222) (w 0xd1a1dbc2f1068d 0x163447f43f5887a 0x17f44a544038abe 0x262a22bc89d087b)))) (q (q (q (w 0x74455244818abe 0xc41bc86cd07fe 0x257450d8c13105e 0xba43248621050e) (w 0x1394342882d167a 0x41409e84db003a 0x1b2c24a887689eb 0x13241dd818f04ee)) (q (w 0x1d1c3af801302de 0x1eb43d880fb0e66 0x42417984170f56 0x17c423385850646) (w 0x13421584ab0be6 0x1cdc4b38853045a 0x79c0e987590e62 0x2a943cd87910f2e))) (q (q (w 0x15645b580d50a8a 0x1a742d485fd09ea 0x111400e84e50d0a 0x4e37e810509b6) (w 0x200443083cf0161 0x2a940e881e703a6 0xe42ac88b10163 0x4c4a3884313da)) (q (w 0x7427286850902 0x14c42ec84db088a 0x41409e858b0022 0x109404640fb8182) (w 0x119c05a823b0c42 0x1cc450842b0c92 0x1fd4247822d05d6 0x7440f3871b12ce)))))) (q (q (q (q (q (w 0x354552879b0f22 0x1a14419855916d6 0x1bca046c10509ca 0xec411d84171936) (w 0x26f419188a109fa 0x1b3439485f30062 0x10bc55287b30f26 0x176427286850d3a)) (q (w 0x17f444388e1020a 0xd414340b58dfa 0xd618e867905f2 0x228434b823b1586) (w 0x74405a80cf01b2 0x2340c5855f0b9e 0x237c2fe8887167a 0x7406086fd01f6))) (q (q (w 0x162c360801109b6 0x20dc1db88a0811b 0x237c55685fd110e 0x286c40640fb9022) (w 0x185c31083f5050e 0x202c59e82e90c92 0x120441088050bfa 0x5be2c584db05c2)) (q (w 0x2340b78b9501f5 0x1394342869d0b52 0x2362c58445003a 0x105c5c485491639) (w 0x2c0455085c90856 0x139400d85271822 0x54000418b89b6 0x2db44728add07ca)))) (q (q (q (w 0x4241d882f1116e 0x17cc21983230652 0x259c283822d0d62 0x1e6c3c887590e62) (w 0x4142fe889d0d3a 0x1a5c11d80348003 0x33c06a81bd0562 0x8ec64d4015904e)) (q (w 0xec417886f3116e 0x1e4a01ac3230652 0x173c0e880350be6 0x13ec27e8549082e) (w 0x4140008015085e 0x227459e818b104e 0x2344a6894b0bfa 0x1a1400d869d0b52))) (q (q (w 0x176426d801d09ca 0x162c36080110a62 0x26f45df80548003 0x1ee439484f302fe) (w 0x13403680610286 0x136c5c88467050e 0xfd444f4035967a 0x20c43248b870c2e)) (q (w 0x50424082e903a2 0x1e6c37e87311172 0x139434284fd148a 0x233c2c584db003a) (w 0x2dac418408d8036 0x1e7c45c89bd0902 0x1a74522850b0dfa 0x233c26d801d09ca))))) (q (q (q (q (w 0x2e5445c41098036 0x23420b80348287 0x1bf445c84810136 0x1a74084842b0d62) (w 0x136c00e84e50d0a 0x221400d88cf0b16 0x4f400088c90bfa 0x173c29e81c8806b)) (q (w 0x1bf445c87e3079e 0xd407a832b0d62 0x74342869d0b52 0x4467858b09b6) (w 0x5bc0a140358036 0x1a7400088cf006a 0x7427286850036 0x237c2fe88868003))) (q (q (w 0xd45ca8456806b 0x1d0431081c505be 0x26e0808ca6811b 0x1b042c5808d0de5) (w 0x1a7400086a70c16 0x600e86850036 0x2d8c2108b911751 0x23635384af0c62)) (q (w 0x99c084c7410d91 0x2d7c4888b91187e 0x2342ca8b630842 0x227400084db0d4e) (w 0x23600d894b0bfa 0x62c62a842111d9 0x50e2818c111602 0xf741d884350f25)))) (q (q (q (w 0xba417586f510f6 0x4140e186310b2a 0xc41f18a9a82df 0x8ec17488b711ca) (w 0x5bc5b18b5f1222 0x54082842f0d62 0x233c59e8143104e 0x252c2fe889d011a)) (q (w 0x6c34e894d120e 0x42ec801d0d0a 0x1c6c55a88a0802b 0x8b452287a50dfa) (w 0x944408408d89ca 0x1a74046880d0287 0x23461288b8811b 0xba413484670856))) (q (q (w 0x2d7c11d82310842 0x5be0e18824811b 0x36412486cd0e0d 0x103c50d899b0062) (w 0x2c5dd8287020a 0x70c5ad800d000e 0x42728685167a 0x136c32486211222)) (q (w 0x5bc06080150dfa 0x22820b7c0011222 0x2d44b480cf17ae 0xaf41b6865f07ba) (w 0x1bd4257887b0762 0x16540828615187e 0x2eec45c88df0c62 0x434e86fd1022))))))) (q (q (q (q (q (q (w 0xb7c16982e90022 0x136c00a808d05d6 0x1a740b786b1003a 0x220a046c01d0d0a) (w 0x262a05ac0d90fda 0x2a9421c85490aea 0x1a3c3f7884b03b6 0xffc16b82e305da)) (q (w 0xec41788883072e 0x2d421783230652 0x226426d84e50be6 0x15a0b7c219020a) (w 0x212c017871f03b6 0x107c2cc8c550eea 0x105c00b898b08ce 0x13f402685490aae))) (q (q (w 0x140c3c9885309f6 0x136c222801d0d0a 0x1e9439880150bb2 0x1394285879f137a) (w 0x37a00bc1050d3a 0x76c0da824f0122 0x18bc3f781670bea 0x190417680370baa)) (q (w 0x187c48885650bce 0x212c5e884870842 0x11142ba85990b2a 0x1a5c44c85d909b6) (w 0x5bc05a8016805f 0x1a1434e80130432 0x225c52286fd110e 0x4e00a801d0bb2)))) (q (q (q (w 0x17345e883b10275 0x37c017824f1116 0x36406882191106 0x13ec4168019019e) (w 0x26f43df8b6b09ce 0x1e943cf87a10e72 0x1394342869d0a16 0x1bf444381050002)) (q (w 0x176444b8899148a 0x11bc238801d088a 0x5e00a80130a9e 0x212c445837317a1) (w 0x259c28385ef0aea 0x35c10c80df0f22 0x202c082889911a6 0x2f42017c46f08e2))) (q (q (w 0x214c1b9804d192a 0x1e6c2c087311096 0xbd401784fb0a8a 0x10ac2f985f10866) (w 0x4c2a786b5002e 0x41452286fd110e 0x234442880b112e 0x7427286850d3a)) (q (w 0x42ec84db088a 0x1fb2009c011002a 0x156405840178432 0x5c410884313da) (w 0x41406086fd006a 0x208446480391162 0x4c13085fd128e 0x7427286850022))))) (q (q (q (q (w 0x542ec84db088a 0x2dfc02988968023 0x1bf404088df1002 0x2dac35884a71086) (w 0x22ec39889bd0b6e 0x2c0c32087a50f3e 0x2d9408084210c3e 0x15d42cc859510c2)) (q (w 0x74342869d0a06 0x4e00a800109b6 0x30945d582cb11bd 0x136c00e88210026) (w 0x2f42009c011002a 0x18c416f828f16be 0x136c3108a9f038a 0xbe2fe8bab002f))) (q (q (w 0xa1c09a82fd1419 0x16542cc88ed001a 0x99c3648c3e806b 0x1a9c01a8b5f1222) (w 0x2cf401785fd002e 0xccc37e8886806b 0x16dc2df86b1004a 0x108430f86411176)) (q (w 0x16543a0803517a2 0x1a742818017005e 0x426d801d0d0a 0x4c2fe8011002a) (w 0x3ec01788b88023 0x4f422285a905c2 0x108430f88788027 0x962ca8bd0802f)))) (q (q (q (w 0x1c0c60884b51775 0x1bf40098017004a 0x139428185fd0182 0x5400084db003a) (w 0x3092009c0110a4e 0x2d9200ac015003a 0x237c17080170b2a 0x442938013002a)) (q (w 0x626d85030002 0x46000801b0625 0x4e10c839b07fd 0xcbc4588abf13f9) (w 0x18cc4ae80131086 0x282400d86bf0c4e 0x192430b8b610e06 0x136c00084bd05d2))) (q (q (w 0x210c4f68ca88027 0x162c19588610902 0x18b414e8be511e6 0x1a14008801316ca) (w 0x6c35f801d09ca 0x136c32487031412 0x4600084bd05d2 0xf0c404809b10bd)) (q (w 0x1a142ac80d5065e 0x6c35f801d09ca 0x192430b87031412 0x136c00084bd05d2) (w 0xc9a009c0110bee 0xbc4018842f069e 0x26d460a88af020a 0x210410c8b7f17ea)))))) (q (q (q (q (q (w 0x17dc4a088f70026 0x1c0c1748a090022 0x301400e86850d3a 0x1d0a008c001097a) (w 0x1a7435f8011172a 0x400e86850036 0x109c01182748003 0x2e4411b864909ae)) (q (w 0x1fdc1a082df0c42 0xba45ca88de8023 0x252c5b284d718ba 0x563fb83410027) (w 0x31741748b9511a9 0x17ec48c86f709ae 0x1fdc1a08015002f 0x1a745d585950b16))) (q (q (w 0x4400e86850036 0x1a7400b40158002 0x400e86850036 0x1a743fb83410026) (w 0x400e86850036 0x1302009c5950b16 0x99c51c4017899e 0x9632086470c3e)) (q (w 0x28c0b18c13136d 0x171c2af82310476 0x109c02a85ed0b86 0x5c01284d70016) (w 0xdbc377865f0cd6 0xf402280490082 0x97c14386150006 0xec44b9824b056a)))) (q (q (q (w 0x37441440178dea 0x1d4c512897d09f6 0x157c18387490e9e 0x1394342801b0a92) (w 0x209a012c2f1003a 0x6a4017c2130286 0x2142018c0cf01b2 0x297c5c4810d184a)) (q (w 0xdbc1d581810062 0x8ec3b0802500aa 0x1b043778c9b0462 0x137c00584270116) (w 0x6c34e84cf09ae 0x1a8c1a087f7003a 0x25741d88973002a 0x4400986f507aa))) (q (q (w 0xc600180090002 0x271201ac02500a9 0xbc0cf4037906a 0x15c401b80cf01b2) (w 0x1974414402f8a92 0xc9c4be8b8910a2 0xc1c3a487530073 0x173c296821300a7)) (q (w 0xd4005802f16ee 0x8c411d876105e2 0x19ac213808b0bda 0x187c17581ff0cbe) (w 0x190432384af057a 0x1a7428180030062 0x7427286850036 0x5435183410fee))))) (q (q (q (q (w 0xf544ae83b112e6 0x400880130dea 0x2d942fd86f6805f 0xaec175809e8063) (w 0xd626784c10c8e 0x139400d869d00a5 0x941da405385e2 0x8f43b0848300a6)) (q (w 0x1fdc00e82310476 0x401886a30682 0x1e6c3ac803880a7 0x15242af82f109ee) (w 0x7fc18e80550ec2 0x105c213864b0522 0x14c33785ed14c2 0x1b04377865f0cd6))) (q (q (w 0x110447480350062 0x25741ea8017005e 0x140c37a89730762 0x1394342801b0d3a) (w 0x1a8c1a087f7003a 0x400a80110026 0x20e42fd8842802f 0x197457a8864805f)) (q (w 0x1394342801b0ff2 0xd1c472403581ba 0x139400d802f006a 0x9c0d3403585e2) (w 0x15433b8a610bda 0xd941b7855f0176 0xd41148760804f 0xd043fb801d004e)))) (q (q (q (w 0x18c401880150d46 0xd941ea895d0026 0x4400b8633050e 0x84c07840278002) (w 0x85c04581a5034e 0x1d840048035004a 0x8c411d823d00a6 0xf541b78365004e)) (q (w 0x1fdc00e83b112ba 0xa1c00a86a30682 0x18c401886330c2a 0x40088013002e) (w 0xd410f852c804b 0x5f40bc85cf0b92 0x400e85030a7a 0xdc06e802e804f))) (q (q (w 0x9c02a85490abe 0x1d8421385e70c72 0x1a14118823b047a 0x1a8c1a087f709ca) (w 0xc43198287002a 0x19ac32f80170c62 0x440128b830cda 0x30da013c0010026)) (q (w 0x109c011863b0006 0x19ac0138c9b0bd2 0x540128b830cbe 0x4400983410fee) (w 0x5e00b86330002 0x84c10380350ec1 0x172429681550d42 0x1a8c00e85030b9e))))))))) (q (q (q (q (q (q (q (q (w 0x135c62e82e9002a 0x4c3fb80170682 0x37401b40138002 0x17ac118823b0ec2) (w 0x15242b2849d005e 0x1a8c00b861f0026 0x1a1400a87f70682 0x1ee2009c00109ca)) (q (w 0x5620884130996 0xbc41a1868d0611 0x761e08336802f 0x8e46b801311b1) (w 0x9634683871319 0x1f2a013ccbb0a75 0x279a018c1170242 0x248201ac6a50b22))) (q (q (w 0xa1a01cc92d0036 0x293451580539716 0x19e417e805280ab 0xce417e805480a7) (w 0x167c0fd817480ab 0x22e1d88bb280af 0x322046c3a3020d 0x1ddc35f40918a4a)) (q (w 0x233c47288b70d4e 0xd341ac83550216 0x27e522809b86b6 0x2fb45ef82e30d1d) (w 0x28e2ba857d10ca 0x2c607a81050e69 0x115c4fe8a5712b9 0x1e943988145009a)))) (q (q (q (w 0x2f8405180b11606 0x36406a81bd108e 0x26c09e8013127a 0x20ac2d58aa48147) (w 0x199c02a40b189ca 0x1afc2fe889d1376 0x2ebc43286a71296 0x3d40828101119e)) (q (w 0x27c5fc80a30162 0x1a14009893d0136 0x167c5b140558d3a 0x2c4c3198bed15f2) (w 0xf3c60582ed06e6 0x7dc47281f51006 0x77c43281eb108e 0x156009893d00aa))) (q (q (w 0x22dc50888cb17f1 0x5c45c4409b81d2 0xbc407c832906f2 0x27e467869d068a) (w 0x320c13a823b0d7d 0x92c04f88b701c6 0xdc45b409f819e 0x9b43c7823101c6)) (q (w 0x239404f8a7f14ce 0x1e6c3ac871b051a 0x26c42385530e2a 0x1a14009893d09ca) (w 0x233c0678055104e 0xba414688e4806f 0x4c49e88cf006e 0x38c3c740378d0a))))) (q (q (q (q (w 0x9fa04dc81501d6 0x2c344368997051e 0x9fa04fc3210f1e 0x191464882df029a) (w 0xc014802b04ea 0x32fa014cc83013e 0x254423886517f2 0x45417f80e11376)) (q (w 0xdc04d88b70052 0x4c49e84e50a06 0x2392014c055104e 0xde009893d054e) (w 0x1afa04dc3a70c89 0x2c5204dc09b046e 0xdc4a585f7144e 0x4c49e88e517f2))) (q (q (w 0xde01480550d3a 0xba4051c23d04e9 0x45435f8c83013e 0x1c6204dc09b04fe) (w 0x11412f88cb075e 0x1d41f38a3505d2 0x209c04d86450d7e 0x1afa04fc03700aa)) (q (w 0x22dc27b8417132a 0x2c443cf80dd137a 0x211c2be855315e6 0xc7c10888651712) (w 0x26c467809f1642 0x13942818029006e 0x1a743428013127a 0xa622b8055104e)))) (q (q (q (w 0xde360859f0de5 0x249a02ac0d91505 0x1e3a04dc9330052 0x327204fc121022e) (w 0x2c617b80eb01c6 0x130c20b8bf90b45 0x11ac234855305d2 0x1d44f1893d04ea)) (q (w 0x15d40748847019e 0x38c3c7843b0a2e 0x24cc075809f0a4a 0x1f6205ac9270052) (w 0x1e3c21d80b50476 0x1d429280eb01c6 0x2d649380291266 0x48404f82391941))) (q (q (w 0x1d405a84730246 0x27e49380291266 0x29d205ac6611831 0x27c32240bb8cca) (w 0x4842928186813f 0x32617b8a648183 0x101a068c57f0f05 0x115a06bc523022e)) (q (w 0x1294316409f813e 0xc9437040df853e 0x128c38e40e18d76 0x1a9419283f913b2) (w 0x22a2070c6a501c2 0x245a078c8ab0026 0x10ec06b87d70826 0x21c60888ab0842)))))) (q (q (q (q (q (w 0x22a429388830026 0x24bc1e185fd0222 0x22b2043c8b10ec2 0x199404640f990c6) (w 0x1094036846c811b 0x10ec038815c81f7 0x307a09dc517026b 0x10ec38487d109a6)) (q (w 0x145c15684f101ee 0x1fc57140f78a32 0x14e33380528287 0x1bf40a2c447116d) (w 0x22c434d803282ab 0x21c0aec68502aa 0x105c5c8827e810f 0xf0c23980cf09f2))) (q (q (w 0x1ed44de86b10efa 0x554458869b11f2 0x2fc45b85510d0a 0x21e0918087115a) (w 0x1494043857501ed 0x1a6c01986a90246 0x1d5434281551162 0xb7c33f40339162)) (q (w 0x3d403a827f00f6 0x220c2428c7d101a 0x17f41e188ad0aa2 0x4c01484e50ec2) (w 0x1a6c01988ab0a26 0x4ea019c1551162 0x14c20c40878a4a 0x17f41e1888307ae)))) (q (q (q (w 0xcc42688b10236 0x892019c8a902ba 0x8f403d40f782d2 0xba41e1807504ea) (w 0x228445885fd1106 0x1184406407b8066 0x22dc2fd88a700f6 0x22c434d85030a26)) (q (w 0x17f44ad888280f7 0x4ee01988a11162 0xbb445384dd0c91 0x22c448086170bf6) (w 0x8540a2821b03a2 0xcc45088a90276 0x137465883c2828b 0xcc45082ed168e))) (q (q (w 0x22ac3f886a9114e 0x22c42fd857500f6 0x21d20a2c7f1028a 0x183413a8053046e) (w 0x220c091807505d2 0x229c2fe83c301ee 0x22c434d85fb0d62 0x91435481ab0b52)) (q (w 0xcc450807b1156 0x1ee0a280a70276 0x14e30680530671 0x266a051c06d0145) (w 0x1a9c1b980371222 0x17f41e1888305d2 0x21341e385fb114e 0xcc45088b100f6))))) (q (q (q (q (w 0x14c27680f080f7 0x1d843ad83c10146 0xf0c01988a105d2 0x1a9c45885fd1106) (w 0x1ee03d88ad014f 0x1bec45b856707e1 0x228403d80a7115a 0x1a4c07040338066)) (q (w 0x1bec0df835e80f7 0x22dc019889f115a 0x22da053c5030a26 0x386281851301f2) (w 0x1a04019828d113d 0x22b42818513116e 0x3dc1c288a081ef 0x2e4a07bc0a707e2))) (q (q (w 0x1a7c659882f08a2 0x144c45b86fb07e2 0x43407080a70a06 0x22b407b8033113e) (w 0x228447e822a814f 0xcc44f80f7014e 0x140c28988b70df6 0x97a053c0e1115a)) (q (w 0x32cc53483fb075e 0x22c42fb8b8d05d2 0xd7c1a488a101e6 0x227c45b88ad0df6) (w 0x2fc03a83f10066 0xdd205fc76107e2 0x22b437d88b700f6 0x1a7c35880a71156)))) (q (q (q (w 0x2fc0df8245113e 0x1c3c44f407b8066 0x228445487010066 0xcc05f81bf00f6) (w 0x12ec13a407b915a 0x29e16f823704da 0x1ac42fb86fd0839 0x16a444f869f048a)) (q (w 0x1a9401988fd00f6 0x1ec07888b11142 0x443ad83c28067 0x22ac2c88033065a) (w 0x220c03d88a90026 0x82442d403396e2 0x23640f781d90ffa 0x154c3db8c510b66))) (q (q (w 0x2cda03dc929107a 0xe6434a80c31576 0x2ce41fd40bf85d2 0x9d2061c399017e) (w 0x2574119831502a6 0x3864fe82ab05d2 0x1ec32187df0cd1 0x246c5b686330aea)) (q (w 0x28c41f985550df6 0xde417483e1043e 0x38455f8397107a 0x1ee3f680c3013e) (w 0x36a061c7e904e9 0x190c32386170986 0x3861bc8abf0c66 0x3c62dc85df12a5))))))) (q (q (q (q (q (q (w 0x2242079c69b1259 0x18c449840f78bfa 0x136c2ae85630c82 0x24ac48682810c3a) (w 0x24b435d85f70bf6 0x4363f6803281f3 0x24ac09dc5f71259 0x54e3028890828b)) (q (w 0x29641e680a712b9 0x29e19083051122 0x55620086d7165d 0x29c461895b0705) (w 0x24cc37e88d9028a 0x2afc01940a781f2 0x516126814482bb 0x18cc2fb80ef0c85))) (q (q (w 0xe0c17483ff1662 0x23644998145125a 0x29c49487010df6 0x4ec501892a814f) (w 0x35448d40ef8d76 0x206c4948219107a 0x3bc49986fb1462 0x243209dc0a707c2)) (q (w 0x286c01941458bf6 0x2cf4247828702cf 0x22444958a1d0eb6 0x5042fe85f70e52) (w 0xd3410c883d03a2 0x216c0a2813b01fe 0x28c440d8929041a 0x24cc05383e10df6)))) (q (q (q (w 0x136c632413b81de 0x24c45d5849f0b7e 0x7145f281c3053a 0x182c05380f705d2) (w 0x1bec494813b1186 0x24b40a280ef1266 0x1bf407c8932814f 0x29c46c87011252)) (q (w 0x4ee1cc803281ef 0x5a62c585951261 0x5be31a858f0015 0x2a220b8c553124d) (w 0x1a2c1c38a970cae 0x15442da87b5137a 0x5e62a884fa82eb 0x1b920bec0d91381))) (q (q (w 0x136c5288c55007e 0x60615a825e807f 0x1daa0c3c3c91649 0x1a941ae418b8922) (w 0x257430a8376831f 0x45c23941a5850e 0x1d451a41a781c6 0x6d63de80328357)) (q (w 0x239c0dec6530335 0x7262c88baa837f 0xc2a0f3c8b31649 0x159400341eb8ae2) (w 0x8645968b2b0ba6 0x7fe30b85ae83eb 0x7ae23b847f03d5 0x81e0198aa714ed))))) (q (q (q (q (w 0x1c104c2e30b05 0x7d40f5860b0392 0x7d626d80790a42 0x31e210ac69d01e5) (w 0xc010847709b6 0x4c2b642298846 0x8a61148b5f0936 0x11dc001806d18f1)) (q (w 0x7d426d82290846 0x2064000881a83eb 0x8ae07b86b08453 0xf243058c7b000d) (w 0x4c41d41f583ea 0x4c437422d907a 0x182c63d82459262 0x162438442498792))) (q (q (w 0x1aa429081291616 0x18d428e800a849b 0x93e35485210262 0x1aa4290824d0c1d) (w 0x9260fa8249049e 0x101a126c13113bd 0x148412684790252 0x24b40098920849b)) (q (w 0x16fc1048baa849f 0x405342779432 0x634d86b10e22 0x2334019835514d2) (w 0x11401d822904ee 0x26c340811f008e 0x2c14000404780f2 0x9de03c809b0d02)))) (q (q (q (w 0x8243bc85bf0199 0xba462e895b038a 0x93c023844304ee 0x9fa023c47709b6) (w 0x412740cd8412 0x2c1403c809b0d02 0x9241268047019a 0x440e4400183ea)) (q (w 0x242c009890d008f 0x125c15740018002 0x9c1a086491722 0xa7448c80330df6) (w 0xb8c5f2839d072a 0x53c13f40799072 0xba452c823104ea 0xcc4af8027061a))) (q (q (w 0x1e41e088390aa6 0xfdc07040278df6 0x1bec01388cd03a2 0xde441c85530d0a) (w 0x24343548324804f 0x9e01389190036 0xf0401389fd0fed 0x844591402780f2)) (q (w 0x4487802700f3 0x17f444640279216 0x244a066c5671226 0x205c1aa819b0d36) (w 0x243c06689190df6 0x29b2066c0270002 0x1bec0ab86550ca2 0xe5c4fe40e186aa)))))) (q (q (q (q (q (w 0x7d4353818683eb 0x61e17b83c9072e 0xbb41fd8c770fed 0x2f745a481c1044a) (w 0xcc0c386a70fda 0x401383c9019a 0x131c3b9861a804f 0x27c41340cd8916)) (q (w 0xfec4fe810e830f 0x43c63b89f4821f 0x1a9c1e487bd12f6 0x30f454341f585ee) (w 0x74404f86810df6 0x89426e86468493 0x15d40e086b30492 0x1fb45ee8b491566))) (q (q (w 0xf041cb837905ee 0x94c1c48b37072a 0x7d455f82b904b2 0x25ea0e0c2f712f6) (w 0x7041e487bd021e 0xcc17b80270002 0xe6405f8be4804f 0x3ba013c033004e)) (q (w 0x1b7c49440bf8ab6 0x6260c4819e81df 0x67e2b2855f000d 0x6c014868b1301) (w 0x7d608e8bcc8383 0x2362124c1051861 0x5a126c8d70036 0x5e1a181410e96)))) (q (q (q (w 0x960698c570049 0x21641c381d3002d 0x5e18082071076 0x19840838c530119) (w 0x17441098570811b 0x34e23f84770b92 0xc5a083c3970065 0xa20a0c241072a)) (q (w 0x74e085801b0812 0x12f2103c10b13b9 0x227435d8325120a 0x2244352820704b3) (w 0x14e20e9c88f03a6 0x166c2184207976a 0x8bc0ce80bf0dc6 0x1a9c37d889d064a))) (q (q (w 0x42c1b086b084ef 0x287c5e8427f8d02 0x8bc0ce839f0b36 0xa36442827f113a) (w 0x15a42b0822f17a1 0xa3437d8277113a 0x1bec12c4277910a 0xca12cc8850d4e)) (q (w 0x128c4478beb037e 0xa36103884b0216 0x268c01981bf111d 0x166c4258bd1051a) (w 0x8bc0ce82070aea 0x9fc44e419d8216 0x9dc12c882d033a 0x1a14447419d910a))))) (q (q (q (q (w 0x81e34e810b0d62 0x2242117cb9f0065 0x2fc44e4207840e 0x2fe0ce82070df6) (w 0x2fa04cc5a70131 0x4419640bf83a6 0x4c448819d8b22 0x74e05f8893111e)) (q (w 0x164419682cb0979 0x74c26d80131122 0x2fe44780bf1126 0x291a0e9c43703e9) (w 0x16441738bd109ae 0x65637e889d032a 0x65405fc0bf110d 0x65429087f6832b))) (q (q (w 0x7d637e80be832b 0x22742ad81951121 0x1c0405f419583ea 0x1bc205fc1951126) (w 0x1c2a0cac6330416 0x3a401941f58b4a 0x81e1bf871681d3 0x64e0e781930399)) (q (w 0x82e23f859b07a5 0x21ba12cc2fb0065 0x1f8455542779116 0x64213fc68b0f36) (w 0x6462ac827f0e6e 0xca146c3a10065 0xc5c01942338466 0xa7618d8032851f)))) (q (q (q (w 0xca14fc33d0065 0xc6401942a792a6 0xab61c480328557 0xca157c3950065) (w 0xc5401942b1863a 0xaee4aa8032856b 0xca076c0ed0065 0x38c01940e581ca)) (q (w 0x3ae075803281c7 0x1a62170c6950065 0x1a5c01942ed8602 0x8e611c803285e7) (w 0xca17ac2f70065 0xe3c01942f785f2 0xbee1c8803285f3 0xca11dc23b0065))) (q (q (w 0x90c01942418482 0xc1e18880328487 0xca184caaf0065 0x2d24019430b9582) (w 0xc4e5a080328623 0xca18ac7cd0065 0x2cd401943179502 0xc6e22480328633)) (q (w 0xca18ecb3f0065 0x2b64019431f963e 0xc9e33180328647 0xca199c301075d) (w 0x2424019433d951a 0xd1e64c80328687 0xca1a7cbf70065 0x2ffc019435d89c6)))))))) (q (q (q (q (q (q (w 0xdb6274803286c3 0xca1b7c9610065 0x2ce401941b7836e 0xdd660b803286e7) (w 0xca07ec0fd0065 0xe94019425b84b6 0xe262028032870b 0xca1c7c6b90065)) (q (w 0x21f401943918e8a 0x52e0a58032872b 0xca1cbc5b90065 0x284c01943999652) (w 0xe761808c0c8737 0xca1cfc7c90065 0x31dc01943a18df2 0xe964b180328747))) (q (q (w 0x304a1d3ca350065 0x273401943ab8602 0xa6e14d8032875f 0xca1dac68f0065) (w 0x2e1c01943b79896 0xf0e46680328777 0xca1e3ca010065 0x272c01943d39526)) (q (w 0xf765e5803287af 0xca1f1cc850065 0x22f401943e58fca 0xfc6216803287cf) (w 0x682168c2d10065 0x205401941a18602 0xfd622680328603 0xca1e2c3c50065)))) (q (q (q (w 0x32401943f98a3e 0x27e04f80328193 0xca05ac0b50065 0x2c401940bb8176) (w 0x3c607880328163 0xca202c4d10065 0x1ec0194187830e 0x69e0d3803280f7)) (q (w 0xca0d5c1ab0065 0x21fc35840338282 0x82a203c0f70283 0xd3420344198a46) (w 0x246c342822a883b 0xc4607a83108457 0x101c1158653154a 0x74434280a70a76))) (q (q (w 0x156410f881b01aa 0x3e404d8219045a 0xe8c08744079236 0xf2435381b512f6) (w 0xd3429988c305ea 0x87c40d8407160a 0x107e582895b080f 0x107c46183450775)) (q (w 0x5021ddc407160a 0xeec48d8685014e 0x8b45bd81528283 0x50400083c30a76) (w 0x3e404d84070776 0x24b2053c0a71236 0x125c2f540f98bf6 0xea20a0c61f0c92))))) (q (q (q (q (w 0x10220a9c00b000e 0xbdc33e43a9868a 0xbe415843bb8d86 0xc9c2f642f985ee) (w 0xf0e2d288b4864f 0x146a203c0bd0265 0x5bc09985890e12 0x3ec22b416f8a42)) (q (w 0x158c38440fb8d7e 0x804445441f8aba 0x109e07582b48403 0x9de201859904ed) (w 0x1bba201c21b0219 0x10ae35286c10b36 0xca617883450651 0x19bc33d825902dd))) (q (q (w 0xa600d802882df 0x10b632f866f0539 0x23c08a806f0371 0x26aa0dcc97f02ca) (w 0x13944df844f0896 0x10be01485510df6 0x78c3e9876d0fdd 0x6e407a8115134a)) (q (w 0x140c108815f011e 0xc445c9408f8afa 0x1bec34e84e511ce 0x6e601485510afa) (w 0x1a74017808f1041 0x33c0dc85030a52 0x12142be8551085e 0x1a1401484e50df6)))) (q (q (q (w 0x181422280130d3a 0x17ec00989370bf6 0x6a2047c4450d46 0xba45f241898312) (w 0x11bc3b584fe8353 0xb5e16b83fa8373 0x177a188c2310619 0xa44321442f872e)) (q (w 0x12740d0443195be 0x187c04082e50bd6 0x98c39e41a189b2 0x1bfc2a8820706fe) (w 0x1824079822a84c7 0xf142178a0c8457 0xb9611588d905ea 0x8ec1c888a30185))) (q (q (w 0x1ac41a5889102ce 0x246c34280f301ee 0xb94461822b11b2 0x3ce4fe81e68187) (w 0x24ac02980a30bbd 0x3e42fb8891121a 0x3cc49683f70bfa 0x14e46c83c90d4e)) (q (w 0x1a9c029895b02a9 0x1cb2029c8d90792 0x230c03d887f01ee 0x14e46c80530706) (w 0x24cc340841d1185 0x23640cd881b07ba 0x230c1a6887f01ee 0x1ee1c180531036)))))) (q (q (q (q (w 0x2c4c49980e11079 0x2de44e940a39662 0x6a41d180a30c66 0xf2435389290706) (w 0x206c46c807b014e 0xe1c467405380a6 0xd6c085407b9062 0xcac12488c28147)) (q (w 0x5564ae89fc81f3 0x1bf40e18b4311b5 0x9042f541678c62 0x28c28041a98c42) (w 0x4fc067838e8147 0x79e3a086f0827f 0xac2115c95d0de1 0x1a1462242498482))) (q (q (w 0x2fe44780bf0216 0x42e02c812102b5 0x4b205fc0bf112d 0x18c40e5412d858e) (w 0x33c15841cb8e12 0xb9611c82b4858f 0x1dc40b6845f1615 0x9d41438b910c42)) (q (w 0xedc11d83650522 0xbd419c88211412 0x28c1a886a9063a 0x6120b6c8111836) (w 0xa44565432b831e 0x8e450483b70712 0x88419c816d0f8e 0xd4417a80a30d52)))) (q (q (w 0x270a0b6c8111836 0x26044de87b50aee 0x4c37e881d0aa2 0xbd41a486850052) (w 0x33c40c8c1b06a2 0x28241a88c1b0712 0x2044051816d1036 0x1a9c1e3833682db)) (q (w 0xec138422185ea 0x19c40f3438384ae 0xac5c885ed1936 0x2f41c187c707ea) (w 0x282417983890476 0xd440518c1b02da 0x2b9022 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,123708011634760),(3,119860593524869),(5,119860593524871),(6,119860593524883),(7,702641815212294172),(8,15101132973),(9,15100207189),(10,65289927048272686871511094),(11,391236205133209488442150559766),(13,16979255381),(14,9076667379610442629286),(17,123709420994624),(18,309501936738399741272404443144),(19,106115153592372),(20,8322211925),(21,105563317280792),(22,112163609419941),(23,13423050780),(24,8265109703064537825376),(25,9003042538399747907636),(26,1013428677844287623),(27,135254628614303),(28,16980295782),(31,68010305574074946283954336),(33,13423345728),(35,123709488169143),(37,4503227306075627334214216531902599),(39,8052809884763821860513723162288153),(40,84627943571740694122012677),(41,14362001472),(42,2393557092255555536858890199359513),(43,8080529675635695755414),(59,15099961385),(60,106115154288793),(61,9297978754047796494389),(65,9076770979996205965462),(66,139104731537615),(67,67103315993873461336522897),(69,31737671386685549027807404725985550356),(70,9076901588234093125832),(71,7120835072353611726879),(72,7933005262641651941521),(74,106115154460822),(76,7637807818416556523665),(77,16913186940),(78,16980418780),(79,138548733771828),(80,31133566511758590756855830),(83,123709421002838),(86,7181353014),(88,9076694401206528942132),(89,8301827550826086908040),(90,137999716352052),(91,5903665252851260727429),(92,68008829663386972093390998),(93,116009483796532),(95,1376296),(96,968384431541919879),(97,1031441972680376372),(100,968374536339898420),(101,70374448881689),(102,32946918298147842523758608),(104,980480551227337207140613373983),(105,76170628670472685797105817),(107,123709487784083),(109,2596457949340068861777887034310688),(111,138554371768461),(112,563003283292266521),(113,84122639949876),(114,86321663205428),(116,86321931657268),(117,84122639835188),(118,86321663090740),(119,139103255052384),(120,74357387370869998001766452),(121,1107991623957446839),(123,14362353750),(124,963870386418819095),(125,9298131905031825301628),(126,968358592548855860),(129,549707644132933932576710770832),(131,106115556941876),(132,1107988324952670374),(133,7932820611758059298951),(134,12953321524),(135,869299194304979078),(136,1031448023216103557),(137,8191345248066774179987),(147,869299194304897169),(150,1961687838096656972459921906114772950156539145343696363545),(154,534855084150575985353580265617),(155,8449622213886123122823),(156,1013416030842953887),(157,139101174472756),(159,5679641720874867436501370121928712),(160,125907840139428),(161,7674624745370176069774),(162,117661166788694),(163,123709487784081),(165,7969714099905276977204),(169,981897982155931678),(170,106115489956009),(171,70376663457817),(174,106115557081140),(179,74357202980000348565905504),(180,1013432526067826774),(183,4564074536701151770123606389096500),(184,1134975282328608797),(186,316950432567971507787887018013),(187,1013430876934693072),(188,102763306875732796031778836),(189,14027448510),(190,316950432567971496792972238873),(192,105015575634054),(195,138546787024920),(196,465521675725584822268471689356),(197,4021840607618468773892),(199,120411020517526),(200,316950432125137033638283739148),(201,67102393467518591308046478),(202,1126035162612236463),(205,70376663482421),(206,123709488169153),(207,1013431426018943109),(208,343042679166054701683483768152968968339509),(209,76472675441731484377055377),(210,7121289987050045800602),(211,7933005268139210072116),(212,125907236134964),(213,8449514115398290841652),(214,8191322758109136871577),(215,5760432127447098322723087904333844),(218,106115154108468),(219,139104731275316),(220,63140926257728007701270802036144046084),(221,70925412892737),(222,70374314672181),(223,316941969976553727747267223581),(224,1531277205459083284),(225,13893181616),(226,129757473218736),(227,874020730163298487581935050781),(228,123709488029868),(229,8043753311868269723849),(233,7969961827575354613913),(245,9298172441277165543580),(250,135254360031391),(255,71633577741650184907456532),(256,1013431975707664541),(259,316950432383504058804655792148),(260,112713432309933),(261,1108005919353659592),(266,1753207),(267,1013431976714281105),(270,139101979811997),(272,6752269530584723914804),(276,1013427577392660504),(277,1126035162746331308),(278,123709420699676),(279,1098981675117879348),(281,95119098552372),(284,92919806599220),(285,125905424130100),(287,9076653868811560534184),(288,125905692565556),(289,125905155432500),(290,1013429777288773836),(292,73752924452052736723288116),(294,139102583783488),(295,15101247590),(296,68727396114485),(300,12013690932),(301,1031422181739896884),(305,1032511208379303001110971088949),(315,68009752126687049090834516),(316,32038858770779428822024222),(317,1135012122142826652),(319,130568711447863357174415380),(320,139105000005852),(321,792320314347832162433081147417),(322,9224241336049080877210),(323,12483674284),(326,103915459944500),(327,1098981675118133300),(328,12819341489),(333,5608481308422950846488),(334,1098976176620339252),(335,95118292983860),(339,1107989974219931700),(340,105565330546713),(341,1098981675118002228),(342,106115557187636),(343,106115557072948),(344,9002857882567748780084),(346,103365100077108),(349,846769649215381556),(350,13960208573),(351,8043649699386536173714),(352,711647910324084761),(355,9002857882567747993621),(357,125908041605293),(360,6235706646177697013812),(362,1013431975439237273),(363,106115624304815),(364,702645111599407137),(365,70375656923189),(368,16980549684),(370,846769648611401780),(371,16980304079),(374,138554908639285),(375,7933036810931807658129),(377,16443547700),(378,12282388532),(379,12550823988),(380,9002853371271070253108),(381,139100906020916),(384,824251650810110004),(386,14362001449),(387,103914923008052),(388,1098981675453677620),(389,103915527053364),(390,316950432383504056055675256852),(391,139103590645948),(392,408558903202503555176678727700),(393,103363288014900),(394,100615985504308),(395,139100905914420),(396,139100905988148),(397,100616857894964),(398,1107986125392363572),(399,73752444791660927054290996),(401,1031422181135917108),(402,139104731275453),(403,9003042540048075620404),(404,11437512780696078565398),(405,65289927196898073121087638),(406,122060220670124),(407,4612172453919945105433),(409,1135011021691519029),(410,104465886920854),(414,968361341596360756),(415,824256599485046934),(416,1867976),(417,9334876752947507666996),(419,1031417233333706804),(423,968378385771446324),(430,139103120580660),(431,70377133244471),(432,16979959860),(438,139102650622004),(439,869299742181589044),(440,522470888927928376),(441,139101174489140),(442,118209782210612),(446,93090424349583742737989661),(450,139103590129716),(454,139100905988253),(455,1031424930988851252),(457,8264843959344669401113),(458,7969961801733610037300),(459,1031424930250530868),(460,8301904131261742612532),(461,100616455241780),(462,8264825944947502260245),(463,9335052405979439415348),(464,999903582894784564),(465,9076667382909313032244),(466,8449478078354129362996),(467,1031430428882436148),(468,563003285574180917),(469,702645110458195989),(470,6752301057431852613767),(471,6752192925954107408407),(474,783720903834050612),(475,1031427681043161140),(476,137453383434415),(477,9076897086833086128180),(478,139101979730077),(479,9224241334949502181530),(480,106115691372716),(481,972895730300870809),(482,1031430430359216180),(483,7047480487808127369268),(485,139103590695108),(488,67103315912816914783772817),(489,5756073231430671646748),(490,12819202207),(491,135802303709236),(495,76473634888614243275817118),(497,783716505653289012),(498,1112515015465009204),(499,139103590490164),(500,125733007899172368481189936),(504,9002880400566489784372),(508,1098978924459884596),(510,7969817686545936883848),(513,106113140924468),(514,1031430429822230580),(515,6715326495144419696774),(516,68725987008568),(517,6383334645262242160775),(518,118209782268051),(519,108311694327940),(520,109411205955716),(521,116008275722372),(522,124804368744580),(524,9076811514592211042457),(527,9335065932723656401095),(531,846766900167876660),(532,68916446482413364322566276),(533,15973703895),(534,135800693096500),(536,1139545961628795069),(542,16912449577),(543,113263121064070),(545,117661570228358),(553,68723839262745),(561,1013428676904665284),(562,139103322087600),(569,7933005268139210096788),(570,869278299288141848),(572,112709740839044),(574,113809252466820),(576,8302034752697057943709),(577,120406322233476),(580,940937193163679166728839299104),(583,11363757329598631878681),(598,981899631423717575),(600,1139544861982818492),(601,7637744768020833730696),(603,139102986444973),(604,7933032301282316247190),(606,1867944),(607,8191322752610840264838),(610,9298059812248247607377),(614,76473634987712128990503090),(629,316947712484904400320446332948),(636,1531274456545656852),(646,972890232944361608),(647,139102986404013),(666,576525631274541081),(669,4722929479556069236765),(673,860288146155643045),(685,16979599447),(693,609131789255712106105778913414),(695,1139548160047816861),(697,138553499295900),(700,106390194929469984516341791),(705,112713432170669),(707,262472003637517751443241058334),(708,9076811514592278274198),(713,9076798003793396162695),(718,1139531116677685405),(726,120410953269398),(727,38690238400125903974105108),(733,8191322753158112985223),(734,688169),(738,139104597156028),(741,792320314347832162433349648413),(747,1868003),(749,122609238007904),(757,129757741613220),(772,117653516066873),(776,32947139744644019507281964),(777,1071980420802355398),(788,1130522268155822230),(794,9076811514592278274183),(798,8191327264458147291289),(799,14020102025498287898684),(802,16913072252),(806,106114684543129),(807,139104060145843),(812,106691282632183030533759005),(813,9076770979995400216723),(825,968374537145335967),(849,13423263798),(854,15302115358),(862,74357129233564148096352388),(863,16913301628),(867,62870599741582824055120008),(872,1107986124788383891),(874,139102583701558),(881,139104060407996),(882,1013428676904648840),(890,15973728446),(900,981902929958609095),(903,70374448889911),(905,15301664852),(907,316950432383504056055876722708),(912,1867860),(913,609133602681357536394523246726),(914,16980418748),(917,3449113),(919,3514649),(920,3547417),(923,3547421),(925,125357211312192),(926,126035239624311246548402236),(927,1783483730447679532),(928,12819292332),(929,15302393920),(934,1135037963283333292),(937,3383607),(942,106692426510479379246260280),(948,3547457),(957,1013431976714756297),(960,1026900988382969956),(963,900800198816596040),(964,80273342496852),(965,262470492148165809933201719312),(966,864771401797632064),(967,1134987379439861884),(972,38690238328064460303278105),(974,1531292599292960835),(979,13423018008),(980,126035239624324990443864141),(983,963850593599782998),(987,3514721),(988,819735405523927094),(992,119860794826885),(993,702640713217089569),(994,80273342496870),(995,684627416702812184),(997,1008886589873487968),(999,125358687707222),(1001,657604719426961424),(1002,9335043393831979688086),(1004,8412688185645274931336),(1005,7084373967159050666048),(1019,1638568),(1021,2029380558681591226393),(1045,2393557092255555536847344857432084),(1058,6936696433976968110220),(1066,711649014467035166),(1075,316950432568012044034971533332),(1076,7121298993149788815517),(1077,1108003718786441373),(1080,8449622214435878797445),(1087,14362787959),(1088,711654512695975969),(1092,84627205701971148200394772),(1098,702645111263600673),(1106,940873120095352198416701071405),(1117,8818516562414382162116),(1125,106114684526745),(1141,8264965591174996852832),(1143,711652310518341665),(1146,100617260728470),(1148,106390084249006641368277023),(1160,125907840344240),(1162,97021019953572243063930940),(1170,14610298723676822274079),(1176,981902380337037398),(1185,4612122914324849532953),(1191,999917878961578119),(1195,6715317451105015078933),(1196,120411020517574),(1198,12953575596),(1204,292179541232660548004851425302),(1205,3416445),(1208,1638501),(1211,702617622667501589),(1218,972895731106177177),(1220,1013428126947401881),(1225,139104597278908),(1228,53199193175658590463164552),(1235,123709488177312),(1236,9335047910077265846336),(1239,977365238222078024),(1240,8412417914134711410709),(1241,76171551115762211568451614),(1242,15302311990),(1244,14899724463),(1245,100617260621974),(1246,3416405),(1252,21270000853023623231395072899421569044),(1255,15532680978203457241156),(1256,1008926177124515936),(1259,8006598580850152505374),(1260,139104597409980),(1262,68725986754615),(1264,15302656096),(1269,67101249760377172994998414),(1270,702645111599308821),(1272,15033172009),(1273,139103590662340),(1274,15033761888),(1277,1013416030843027613),(1279,968384434159108228),(1284,15302066200),(1285,68725986746393),(1286,104465887019158),(1288,8590385205),(1290,11275534360),(1294,3416373),(1297,210474592166826171374978236436),(1298,3514709),(1299,70376663556149),(1300,139103590695076),(1302,9335079444064575684662),(1305,106114214822024),(1307,725165861937872960),(1311,999917878961954963),(1313,139103590547632),(1318,124807321936022),(1319,84628386293598462681448465),(1327,2287643992258964013076),(1329,703187724824897537175839735820),(1337,115154464233165297031725092),(1348,2596457951153752739105010149195808),(1352,139100905914525),(1355,12544222866021097578525),(1358,139104731390142),(1359,15973613741),(1364,1013420430366113945),(1378,114852675792886372512718908),(1380,972865490711109768),(1383,864776896871931929),(1384,2793753),(1389,2352987320683521356116354364768264),(1396,137453853221047),(1403,5903665252851260653701),(1404,15973589168),(1405,113260906135695),(1406,106390195055573523063545888),(1412,68725986746421),(1416,292188911588520833979833827348),(1417,106115557081245),(1431,74355948493304304097362073),(1435,12953534641),(1437,1638441),(1443,135254829965484),(1445,2064501),(1449,2596457951153752788644606385995844),(1452,1126035159524974767),(1453,981897982156128310),(1455,125907840344228),(1456,130856984846512),(1457,1135026966690889852),(1460,85772108734599),(1463,1099004218328064201),(1466,12544348966810663952413),(1468,135255903682739),(1473,135254829940908),(1474,1134992874849968189),(1479,125907236135076),(1486,7047444454062500708488),(1489,15975150614599996571668),(1490,316941969902775772945469136925),(1493,14899667116),(1494,139103120842942),(1496,106390194929469434357874719),(1497,19275672131033363205785930835484155924),(1498,139102650900639),(1501,981897982156210240),(1502,62871559003799854209179781),(1507,106390195055573522459525152),(1511,114852675792886372512571451),(1523,139102650818719),(1527,905332389907144840),(1528,108312969494662),(1529,792320315380849828911548465183),(1532,138551351058529),(1534,1008928926910218396),(1538,1867817),(1543,8458081755156237015120613089124434),(1550,9297978721614351212598),(1552,8412688185645274824836),(1556,2596435660676447550407540109213716),(1557,8191327264457543311495),(1558,137455463809199),(1561,70376529338423),(1564,52896740328292604724740232),(1565,70377133318199),(1566,85770296369245),(1570,70376529649720),(1576,106390194929471083625586717),(1580,1004414879975858240),(1583,8389140535),(1590,316950432568012042933312421917),(1592,609123627825693951110115786888),(1593,57128497286855859746668680),(1597,15101190334),(1598,2596440612436530882432696322351126),(1604,2535541386516779351824868166516756),(1613,135805055565988),(1615,100067437764742),(1628,125359359328352)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2079870 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16ba051c3b7017d 0x4c40c40bd8aa2 0x79e60e88c082db 0x5c661e8171108d) (w 0x2d4a0f7c1ef02e9 0xe0e34286510ca6 0x231446080131185 0x25e04b8c388713)) (q (w 0x32e21c8c3e100a5 0xfcc1dc43b78472 0xedc15a80b502ba 0x2fa1dbc0eb02ca) (w 0xfcc61643b984ea 0x19d415a83dd82ba 0xedc19182430cde 0x146a191c0eb02ca))) (q (q (w 0xacc21f8401029e 0x5744ae86f10c6e 0x2ec05a842d055e 0xc8c010831300d6) (w 0xd2c358414f81d6 0x2fa189c69f0567 0xae437843238c0a 0x1a4167826b016a)) (q (w 0x5744ae83230472 0x9ae35280eb055e 0x24d41728601017d 0x9ac07582b50486) (w 0x53e1c8814f135e 0x10b42c8836f0de5 0x148c0b28021016a 0xe44075814f043e)))) (q (q (q (w 0x53e2fd87c4816b 0x24d20b2c21f0219 0x18142ff80bf068e 0xb8409d82aa8487) (w 0xe5412189ae84d7 0x2d40b287cb01c6 0x150419642438722 0x61615782ad030a)) (q (w 0x91c23985ff121d 0xc649a82b50062 0xbcc01882331971 0x8140c282b50556) (w 0x3f41f08243146e 0x5943e580e304b2 0x32e2018c0b50722 0xa144ae803307e2))) (q (q (w 0x146c332867b07ba 0x63c15f86a50c52 0x24da019c0090242 0x61648780b58bf6) (w 0xe4401880330876 0xcc05a89ae8067 0x2d606081848067 0x2d2121c23b017d)) (q (w 0xce01883910066 0x148c0b18591129d 0xc40908033043e 0xe543e240318722) (w 0xa72019c525040a 0xbcc05ac0e304b2 0x1ac02f84bd0f8a 0x91e05f85fd1676))))) (q (q (q (q (w 0xe9415582ad0655 0x45c071825901fa 0x12f43e282f30066 0x2fc2fe852500be) (w 0xe4459d82470042 0x9c45f4033817e 0x2c461040fd8c0a 0x5841e280b181d6)) (q (w 0x14943548123069e 0x17f446442478722 0x2772142c0bf04b3 0x91c14282b98696) (w 0xce01980bf0062 0x1bec07e834b06bd 0xc601980bf0062 0x6da019cb9d050d))) (q (q (w 0xe44018809f0d4a 0x8e44ff8c208063 0x149403a8a33074e 0x8ec1a040fd834e) (w 0xc41c88a3301fa 0x91e0a78786834f 0x56432d8083087d 0x91c08b84f1021a)) (q (w 0x3f435281a700ba 0x28ca041c3910062 0xc4041823900d2 0x20e17b83768063) (w 0x8403580bb0ad5 0x86075800302c2 0x2ee33086750555 0x55207ec2110219)))) (q (q (q (w 0x180405f81558466 0x231c047802682b3 0x434102885f174a 0x56448f884109ca) (w 0x27c01881710df6 0x23c0aa8cb8811f 0xad41cc80fd011f 0x3f615582f304d6)) (q (w 0x25741438b5907f5 0x554120808e82ab 0xf5c0db810d0422 0xbdc15a83990176) (w 0xae446040fd81fa 0x5ec2704155923a 0x2cdc3198af90c8e 0xabc4ae815d0806))) (q (q (w 0x5660b280fd055a 0x27d461e86fb01b5 0x191c0d586170986 0x574319874d0c86) (w 0x4ec04f810706f2 0xabc4ae840103a2 0xab43458159166e 0x59407e813b013e)) (q (w 0x6ac0aa80be81b7 0x2be4323817b09c2 0x257420186330e9a 0x4ec04f82af02ba) (w 0x2cdc06d816501fa 0x1ffa04fc0fd055a 0x220442e883f03aa 0x27d420289e081b7)))))) (q (q (q (q (q (w 0x3f435383a282ab 0x181401340fd813e 0x27e04f80fd017e 0x43207ec5fd017d) (w 0x6ac3894159840a 0x6c047417b81fa 0xc4519830702f6 0x1d40b2809f01d2)) (q (w 0x242a047c0fd0356 0x1741d341658bf6 0x3ac3c383410fee 0x17ec047809f01c6) (w 0x28cc11d893e811f 0x53c05f805d011e 0x38c07585ff0c0a 0x564430417b813e))) (q (q (w 0x232461e86fb174a 0x27c07489371086 0x9c2728029011e 0xc60bd80310026) (w 0x248202ec05d017d 0x2fa018c08f0062 0x48c112408f84e2 0x2fa04fc4010672)) (q (w 0x48c18d41598c06 0x69e17182a082f7 0x24c20d5c95d07fd 0x31c20dbc5370946) (w 0x8bc00f831704a6 0x8e417a82e10686 0xcdc129830a803f 0xc5443041d585ea)))) (q (q (q (w 0x18c05542059042 0x45415b885500fa 0x7545978337023e 0xa3418587410636) (w 0x8be18a86a705ea 0x8bc15582f30d59 0x3a418a87eb05ea 0x2822117c32107a6)) (q (w 0x4ac09287c704b6 0x23bc44a82f51376 0x7c40f281f9045e 0x5b440d422f83a2) (w 0xa9c117881d025e 0x6220b6c6a707b6 0x9f4146807f108a 0x1f1c062808280ff))) (q (q (w 0x1fc15d80bb050e 0x88415381d504a6 0x2014353829b078e 0xb7411983ac8107) (w 0x95c02d83370e82 0x7843f38a150106 0xbd40b6880703ae 0x9d202dc6a703a2)) (q (w 0x20e03782dd0466 0x275c42c85590141 0xe5c0a5818710be 0x81442d8855003e) (w 0xc0435381d103ae 0xc6c08a80f502f6 0x16c11783150106 0xb44116883e803f))))) (q (q (q (q (w 0xbac57d80b28143 0x28403787cb08fa 0xc6c19b8115003e 0xbd4041874102f6) (w 0xc0418a822f0d4e 0x8b406d401f80b6 0x31cc091833103aa 0x8e4034842702b6)) (q (w 0x1a9c0e882f501d6 0x78442a4083862a 0x8b429440a18fa6 0x56c0af8075078e) (w 0x36a059c6a7054e 0x57c1e380b30a46 0x28408a82a701c6 0xc5435381d10106))) (q (q (w 0x75c3f540838602 0xc5400f808303da 0x4c42c401f80b6 0x1244c4808390b6) (w 0x1a9c18e839b04ba 0x17e442f40a1862a 0x47c08a8855072e 0x28642e82050142)) (q (w 0x16c18a822f03ae 0x282059c01f017e 0x93a050c0bf062a 0x2fc09180bb8bfa) (w 0x8fa062c05b003e 0x1d0459783371332 0x3a403e807f00c6 0x31441f87ff0f96)))) (q (q (q (w 0x1a9c17a811f022a 0x2cc05081e1062a 0x744117805b003e 0x20fc4c4822c80c7) (w 0xf4024815b01d2 0x18c18e839b04ba 0x8bc02d801f0166 0xa9a00fc6a703a2)) (q (w 0x1a9c414805b87b6 0x18e00f81e903ba 0xbd405c80fd10c1 0x28600f81dd00c6) (w 0x95c14f80e510a9 0x26ec19d831b078e 0xbd403180a1054e 0x18e00f81dd0d4e))) (q (q (w 0x1a9c031805b10b9 0x16e00f81dd03ee 0xf6c4fa81d50575 0x1a9c41f885d11d6) (w 0x137c009827680c7 0xf6c3e987af18f6 0x80401b80068143 0x494050859918f6)) (q (w 0x18c353812f0256 0x7dc0ee81e900b6 0xf6c0e8801f03e6 0x2ce2c882168143) (w 0x1d040598c7b033d 0x4c442a80ed00fe 0x28416080830252 0x7740f4805b00c6))))))) (q (q (q (q (q (q (w 0x1fe0e8801f03ee 0x1fc414812f0459 0x7740f4805b00c6 0x20a200fc01f03ee) (w 0x207202dc1f103ca 0x6da031c8950726 0x264c1ae89d9153a 0x1fe17086a70e82)) (q (w 0x231c14986930961 0x2e740ac80ab050e 0x7340cb819902e6 0x164049810b13d6) (w 0x44c10780b70f72 0x20e08e8087117e 0x102c0b981970065 0x169404189eb039a))) (q (q (w 0x16408c820f0daa 0x20425640338126 0x20c02580970d8e 0x83c2ce85a50b76) (w 0xcc0d1809300b2 0x25c0d140338daa 0x1ee403780e700fa 0x1b542d281130106)) (q (w 0x2d6a019c20f0066 0xb1a025c5690ac2 0x26f439e84f906f2 0x17dc3e240598aa2) (w 0x10541e5807d8f02 0x11d2040c78f081e 0x16440b440838062 0x25e29281d2810f)))) (q (q (q (w 0xca2050c6a50415 0xf3416b40b38d3e 0x2e61e68c2c816f 0xa2062cafd0051) (w 0x1c0462840db90ce 0x7617a801c81cb 0x1062073c68b02f1 0x1a940fa40ed8d4a)) (q (w 0x42e303861081fb 0x71a089c2f3064d 0x149409a41198d22 0x23632f808c824b) (w 0x2fa094c2dd017d 0x8d405f412b85be 0x52e11980be826b 0x2fa0acc2e9017d))) (q (q (w 0x99c05f415f85d6 0x5b616980be82d3 0x2fa0b9c269017d 0x1cc05f406f80de) (w 0x1d603a80be80e7 0x2fa034c069017d 0x18405f406580ca 0x5e611c80be80c3)) (q (w 0x2fa0bdc253017d 0x8dc05f418784aa 0x65e11e80be8313 0x2fa036c06d017d) (w 0x9b405f419984ae 0x68e13980be833f 0x97205fc26f017d 0x15342bc41b784c2))))) (q (q (q (q (w 0x7362908462838f 0x74e17982430bd9 0x1e320eac1590345 0x6245c741d784a2) (w 0xd6c1aa81d283bb 0x7a662287c483c3 0x1e1c0e689d10df6 0x105434081e1029e)) (q (w 0x11e42088081081e 0x7863e3847d0906 0xd1400a8525048d 0x784207841503a6) (w 0xd5c018878c83db 0x7b60f081ed06a6 0x14944e889dd0029 0x1044040840f039a))) (q (q (w 0x78423e848308f2 0x18143c3401583da 0x1d42344015802a 0x1e1c0f9c52503db) (w 0x103c0f08015029e 0x1d745e340158822 0x1ee20a7c6fb0aa2 0xd541a6878d004e)) (q (w 0x1a240f441e186b2 0x20437d80150f02 0x11f424181cd13a2 0x7cc3e381e108f2) (w 0x73620784110f0e 0x2020f0c07317dd 0xf0443441e99612 0x1ee40bd81d70422)))) (q (q (q (w 0x1bec0f7800f03d2 0x130c3e587d30312 0x2aa40f083b90346 0x1e1c0e9807508ce) (w 0x2042fb85fb0f02 0x1e242088415081e 0x17dc3c0400f8d36 0x1e340ac800e83af)) (q (w 0x1a6c04085fd04a2 0x75c2fe824283c3 0x1e020ebc7c503c2 0x103c2fb85fd03a6) (w 0x8aa0f0c4150f8a 0x1e3433086210c72 0x17b42f58c9b08ce 0x17f43c0807504a2))) (q (q (w 0x1a6c20780810bee 0x75c20a84110f8a 0xf2407941d783c2 0x1a9c5bc833681e7) (w 0x7a60eb878683c3 0x10540e987810bfe 0x17f43e241ef881e 0x7a20f7c1ef03e7)) (q (w 0x17fc3c041e98c0a 0x1f1200ac1cd002a 0x9443c68159001e 0x20400a87af0d3a) (w 0x52007c1e903de 0x1bec05e401583e6 0x4c20487ca817b 0x3c3e3808106aa)))))) (q (q (q (q (q (w 0x3e3c480150f5e 0x1a942c885210d79 0x7cc0e94081848e 0x1f40078415081e) (w 0x4ac0c480be80fb 0xf6c25c810283d3 0x1f2081c12f067e 0x1a6c4a541ef8332)) (q (w 0x5b414341f382ae 0x1d423541f58256 0x8060ac864883ef 0x1f2102c4d70c3e) (w 0x82e5648163023e 0x82e105805d00f9 0x83e0cc81310669 0x6da10bc11500f9))) (q (q (w 0xbfc2068a0d07b2 0x1ac03a805f00fa 0x40a02fc12302c2 0x1284057406b8b4a) (w 0x57c0d1846d15f6 0xee2081c4d508ee 0x1084286422182be 0x8be27889fe8457)) (q (w 0x8ce1dc8c9f011d 0xcd419d85430345 0xcd40bd8286846b 0x8de47a874105fa) (w 0x236a11cc12b0771 0x8ee1a483450062 0x1b4211ec243071d 0x174034807d022a)))) (q (q (q (w 0x56e037815a847f 0x2e8a123c3570d61 0x1564186879b0d5e 0x25617f809484a7) (w 0x2dd41c380dd04a5 0xee4272883f0462 0x24f40ac891d1196 0x1d4018850301de)) (q (w 0x24dc2fd890f13e2 0x25608a809484a7 0x6240cb8217046d 0x17ec48780750772) (w 0x85e0cc893713c2 0x1a9c10b823f0345 0x8ee11d835e842f 0x1bf410b823f918a))) (q (q (w 0x3bc49e825311b6 0x1bf411d42178a06 0x3bc49e825311b6 0xe5c4f0423b8a06) (w 0x66408a807d04a2 0x1a7411d88c5046e 0x236c28180ef127a 0x1a9c084423b84a6)) (q (w 0x236c37e823f0213 0x140c077893d04a6 0x85c09581f50476 0x1a0434e8247042f) (w 0x24f412988db0dfa 0x23a11dc50301de 0x8fe0cc8061046a 0x91e19b8291033d))))) (q (q (q (q (w 0x1452032c0650441 0xaf4110c45508b6 0x2ff42778bad13e6 0x18cc54882e713a2) (w 0x1c94352861d0862 0x956288846684a7 0x27cc0b9825788da 0x134c210891116be)) (q (w 0x1922129c09d04a6 0x62431085eb0442 0x886277859b065a 0x236c0ac891113a2) (w 0x94c49e86fd02ce 0x243c2fe89e10d4a 0x288a0b3c9370bf6 0x8c412182f1073a))) (q (q (w 0x139420b845d0772 0x18e42f342538476 0x257432f866b0dea 0x231412981dd168e) (w 0x24444e886c115d2 0x15ca0eec1590386 0x5fc0d285470716 0x19b4337806100fa)) (q (w 0xa1c2128b470772 0x18cc45d86210bca 0x24740ee86470c92 0x24a411d852b01de) (w 0x70c48889d10d82 0x7440d5417f82b2 0x217433e805506ce 0x176c29f86e90776)))) (q (q (q (w 0x5fc36082870aea 0x178c31085e1123a 0x70c31989e113a2 0x1abc281823b103a) (w 0x3da12dc49f0d56 0x191c46d825b02ce 0x59c077425b8c92 0x96c077c6fd127a)) (q (w 0x96e07788db02b2 0x24a445d823b0a55 0x56412d864702ce 0x96e07788db13e2) (w 0x15406782430225 0x217408081db1056 0x8ec2ba85db103a 0x2784494891d02fe))) (q (q (w 0x236c35586af02ce 0x13743ff84d301de 0x152080c9f104b6 0xe2442e815503b6) (w 0x94c40e85750bb6 0x24a448e823b03ba 0x27c40ac816713c2 0x134c26e87ff0202)) (q (w 0x236c35586af04b6 0xc9202ac18501de 0x1a9443540ef8d4a 0x6d408783368203) (w 0x72087c3c905ea 0x76157815d02f6 0x1b7418b84990329 0xb8435d86230b8a)))))))) (q (q (q (q (q (q (q (w 0x55639285d68227 0x2d7c0b982550455 0x2ff424e84991222 0x116c4ac8bba82cf) (w 0x27cc15e842108aa 0x17ec46a8167175a 0x3bc4d488df0bfa 0x59e392809d05ce)) (q (w 0x10fc29781170b59 0x59c39d41738142 0x3014100417f91be 0x59c31186e30932) (w 0x16b20cac17f01de 0x26d20dac18f08b2 0x20620edc3ab14be 0x20ec42c88c10ff6))) (q (q (w 0x6d407a811703b6 0x137404481a70462 0x18942b081730c92 0xec41b984b705c6) (w 0x166c5d6832d15d2 0x2ed40778195001a 0xb9c35d807d02fe 0x1b412b408982ce)) (q (w 0x30141a087c10846 0x59c173859b000e 0xcb409a80be82e7 0xd043a1815900da) (w 0x5cc5d68181180a 0x156c07b808902ce 0x16b2036c0550e02 0x13bc0d68123087e)))) (q (q (q (w 0x2ba43a141738b36 0x19220c0c6bb0b36 0x1b8c1df8499166e 0x1d0c5da80ef0306) (w 0x6040038623077a 0x59c17386bb00da 0x156c07b8089000a 0x1922002c0550e02)) (q (w 0x60c24c81a505c6 0x188c10e86e30c9e 0x1aec05c8bb508f6 0x2eca036c0ef0d4a) (w 0x14944bb882105b2 0xd141a086ad0bee 0x2ba45da89b50d0e 0x2eb41b983b10d76))) (q (q (w 0x15842a486a50b26 0x2262cd832d096e 0x2ecc40f85250681 0x26c4420834503b2) (w 0x1c84044885f145a 0x1a942c983b1176a 0x15245d683730d0e 0x166c19684b70ac2)) (q (w 0x24173806d0016 0x156c07b8167000a 0x3dc0bf80550e02 0x1602a87010ab6) (w 0x10a2036c14b12b9 0x16b4196803b0c42 0xc4ff800b0b36 0x83a01dc6390012))))) (q (q (q (q (w 0x1140f440898792 0x2c2cd85ad065a 0x1840e186bf1222 0x19144ff843d02b2) (w 0x145fc86fb0136 0xe001800900aa 0x26030819903a9 0xf4143814b0771)) (q (w 0x2be45b1403d830e 0x1437d843c8173 0x52c0cf417f80aa 0x3cc1fd825f12ba) (w 0x1afa0c0c15902ba 0x25a20c1c1591222 0x233c1d881df01fe 0x1b0457486f31366))) (q (q (w 0x3fe04d86a50b36 0x1a6c07f818316c5 0x3fe0ac81c31296 0x604319842b0171) (w 0x56432281c301fe 0xa3a05cc09b0d4a 0x23433a82af0296 0x18c42d086ef065a)) (q (w 0x5ec0f0408d8d4a 0x1b415a40ff8c66 0x2e4493418387f6 0x2fe40bf80030df6) (w 0x2da05cc055000a 0x54411b41878666 0x1d4292822a82a3 0x4642d884c50d7e)))) (q (q (q (w 0x27c5b188cf068a 0x166c2d083790436 0xfec20083670aea 0x7644ae8287065a) (w 0x211c0c3864d10ca 0x27e35281591196 0x68c5b1817304bd 0x56403a81c30b06)) (q (w 0x56446581870c8a 0x249c04d8171013e 0x2e404188271196 0x2fe4001817f02b2) (w 0xe02a86fb000a 0x1c005800d0101 0x2482002c5630aba 0x2741a040558376))) (q (q (w 0x20617380050ef6 0x179c51484650059 0xa041b5867103ea 0xb6349861d061e) (w 0x202041c50f1755 0xc2ad80f70b22 0x188409586488103 0x20437e8644813f)) (q (w 0x46604f8baa8173 0x34a05cc0b90085 0xd439140d3899e 0x27fa01ac6a50b22) (w 0x252c2fe81f701f6 0x44409b807c81f7 0x15c40b982328223 0x27fc3728bf10846)))))) (q (q (q (q (q (w 0x14840fb80750876 0x5ce10980d709b6 0x35c26d86fd01f5 0xc04080b90a42) (w 0x2e406b81110e86 0x18c430940d78006 0x15942af8b630e12 0x219207dc5910ef6)) (q (w 0x3f45c188cf0116 0x17f435f809f0392 0xd6407d884701aa 0x1544a588270d0a) (w 0x74426d86a50dfa 0x2e43bd8549134e 0x35c00180810b22 0x22e4045885080ab))) (q (q (w 0x27c0e480fd1706 0xd5406c85fd0e86 0x269c0e884db0d4a 0xc2c8877b0a92) (w 0x237c04088e50d16 0xaf41638bb28117 0x22e40b788510762 0x2d7c0e480fd1706)) (q (w 0x1d0c121809f05e6 0x1a2c04586af0bfa 0x235c47288df1022 0x7442a480d700aa) (w 0x2e426d89a70ef6 0x20400185910d4a 0x26c37e802280ab 0x156040800300aa)))) (q (q (q (w 0x93c1968013010d 0x17ec00882051242 0x21e02a80030682 0x242c009819d01ed) (w 0x2cec02a8003010e 0x93c0098164810f 0x2e610c88688117 0x1f201ec03d033d)) (q (w 0x1e006800b000e 0xfec184814b0781 0x1a005c159003a 0x92c059400d8282) (w 0x1d240268753017e 0xbc41aa848f004a 0x149c01f81f6804b 0x4c40c84db05aa))) (q (q (w 0xc04389a701ee 0x21c4d380ba807f 0x91201fc003007e 0x6ac37682090902) (w 0x70c02a8b130172 0x269c26d86470c66 0x92026c0870006 0x13411680170272)) (q (w 0x5640008389020a 0x15404085a9124e 0x3dc01f8013088a 0x2ec0438003134e) (w 0x960438003134e 0x203c460832f1061 0x97c0cf403f919e 0xcb410482990076))))) (q (q (q (q (w 0x18cc0e181c50b22 0x13626d81590c8e 0x8a407c8013002d 0xfc02680f70136) (w 0x56400081c50c2e 0x86404384450102 0x154012821f041a 0x31c09940178006)) (q (w 0x162417685d70cfa 0x15c431086c109de 0x82454f81c50076 0xcb40f5817705c6) (w 0x8342c886a50a42 0x21c222800109b6 0xc0128219043e 0xc05d808100aa))) (q (q (w 0x2da40c04017802e 0x27ec1fd81830dd6 0x564323863302ba 0xc4043800309b6) (w 0xcb200bc055002e 0x164426d8c050596 0x15400b8003010e 0x3dc00985bc804b)) (q (w 0xe0018017004a 0x3e02e8069001d 0x5e14982990771 0xa5c2598afb0155) (w 0x1bc09483b90346 0x8d409a81ee804b 0xc5c0a583088077 0x1a94091831d0636)))) (q (q (q (w 0x38c1fc403f85c2 0xc7c1054055822a 0x3ac0f7405d85ea 0x20602a83f90736) (w 0x322043c3550055 0x24a2055c1990262 0xd6401540b38476 0x2fe0a583e28173)) (q (w 0xf7c33e82fb02a9 0x1c2cd84ef073e 0xb8401f836d0226 0xfe35286bb05ce) (w 0xfc36a831900fd 0x12c019403f86c2 0xce41887f3109e 0xef43ea856102a5))) (q (q (w 0x48c5f3823700b6 0x7c40fc82e70066 0x1bc1fe403383ca 0x14a436a87fd10b6) (w 0x7940fc81d10066 0x15d426181188067 0xbc32c80e50b6a 0x1c941a88549071a)) (q (w 0xc00d803f013a 0x17201fc6a30682 0x20402a814d0292 0x273a025c2f3047a) (w 0x2a2448987dd089e 0x1944329869b0da6 0x19142a8825106fe 0x12c3428003007e))))))) (q (q (q (q (q (q (w 0xca01fc3410d46 0x48c0ad40338036 0x1a6c10a80cf1002 0x19142a88251040e) (w 0xfc0e881f90066 0xd04351804b06a2 0x1a140018c330006 0x28408980068067)) (q (w 0x2e0a01fc6a505ce 0xaf432c80e50aea 0x15bc24c802f013e 0x27439282e7000e) (w 0x15635283410d76 0x250c128869b1041 0x156050805480b7 0xa402a81451259))) (q (q (w 0x42a02ac05b0c8a 0xa2c24982a506c6 0x298c1f583ef031a 0x2f401787690e6e) (w 0x5ec067830b04fe 0x28c123823d06f2 0x25c4001801f05ea 0x1762a883410486)) (q (w 0x191402e835f0d45 0x15400186a5007e 0xc35840558a5e 0x1be10a805d8d0a) (w 0xce01980b900aa 0xf41dc806900f9 0x3a41f182f902da 0xf612182f3016a)))) (q (q (q (w 0x15648585fb1241 0xce0c280430066 0x1a600181f3104d 0x191401680850009) (w 0xb635280330682 0x232203fc2150d61 0x442fd81c90e1e 0x2061a880330006)) (q (w 0x2161a880030e1d 0x2040428047117d 0xc1a8807f0066 0x74c1a040478d0a) (w 0x19dc26b8177093a 0x3b40698035000e 0xcc2c880470a46 0x1a8a01ac02d0d8a))) (q (q (w 0xd7c01980110392 0xc01680350172 0x85430486b08023 0xc00986850022) (w 0x4602180550066 0x48c00a800f15ed 0x8440188089012a 0x3ca00ac8bf1072)) (q (w 0x246445f802d81de 0xb446440338d4a 0xcc016c5fb1296 0xc50880110d4a) (w 0xee2019c0110062 0x12fa01ac2370076 0x48c0ec8c6d0aea 0x210c01dc3c90112))))) (q (q (q (q (w 0x193401888c910c2 0x215a021c1591196 0x17ec45f80150076 0x193401880030086) (w 0xc40018a1102b2 0x560c280330022 0xfa016c6a50059 0x17ec4a5882102ae)) (q (w 0xb6001802d0d3e 0xb448c81670681 0x3fc589402d87c2 0x203c40283c901e6) (w 0xd541bc817c8067 0x17ec464882101e6 0x43a01dc6a50006 0xec2fd88c9003a))) (q (q (w 0xc508401d8d4a 0x14bc016801d0077 0x3201fc011002a 0x56440f808d0486) (w 0xfc2ff8a0b0142 0x54297802d003a 0x55c013400d8022 0x205c34d8a0b117e)) (q (w 0xc016800d1226 0x61400880150a5e 0x3602a8011033a 0x254118800f0771) (w 0xea41c386a3061a 0x232c2a8802f01ba 0xa40ac8003042e 0x3c0ab87a6801f)))) (q (q (q (w 0x441f0800300a6 0x3e02a800d042a 0x44007808b014d 0x14d4351400f801a) (w 0x90c17983e50016 0xc34283410f4e 0x3c018800d042a 0x3112005c0550022)) (q (w 0xc45c88c906a2 0x196c0eb400d8d0e 0x17ac21084250e12 0x3e29286a50312) (w 0x1f6409585830e11 0x8dc0c78017001e 0x34091823f00be 0x2c29280750d4a))) (q (q (w 0x2082007c0031422 0x20a008c00305b6 0xe34003859b0ac2 0x289a00ac2e7077a) (w 0x5442140178006 0xb61be801d9296 0xbe00b86550d36 0x194c34d8a970039)) (q (w 0xc3a78a2502ae 0x21c0088943005e 0x311446f4011801a 0x21c34380030022) (w 0x24dc16d88da8023 0x284400780030022 0x107c0b9400f8006 0x1dec2e881f7086e)))))) (q (q (q (q (q (w 0x46290859109b6 0x1200ec00b001e 0x1dec034800585ce 0x27c0e4402f8b22) (w 0xbc3cc880f1412 0x1dec2a484db0006 0xc00e8a110b22 0x1ac2007c00b001e)) (q (w 0x1a6c00e802f810e 0x1a1c001800f11be 0x7600b88d6801f 0x3e00789210d36) (w 0x94404d838d0e49 0xfe495883d1186 0x5e0078215002d 0xa240cb87db046d))) (q (q (w 0x6430b818b0bd6 0x1cf40e0863f082e 0x662a889bd12d6 0x78c11b80250fe9) (w 0x142406280f503a2 0x15f4272879f0f6a 0xc0c0e0402590a2 0x17a200cc9bd0032)) (q (w 0x293431081890cce 0x46c1ed82371376 0xd1445c8019004a 0x1a1c22286b10006) (w 0x17dc04d802f0006 0x93446c88db0e86 0xc00b88df0046 0x3c10a86870016)))) (q (q (q (w 0x15c04c8006802f 0x5a408440198406 0x9144888b5f03ea 0x1d045d58c7b0b16) (w 0x72012c4db013e 0x3e0078215002e 0x1c2cd839f0999 0xb9c1f381130bae)) (q (w 0x5e352836d05c2 0x45c119817900f9 0x2c402f401d8242 0x1a9403a85250096) (w 0x10e0a58238805f 0x8ba023c4a90259 0x4741e189850042 0x8629286a5012e))) (q (q (w 0x1d4292801d02c5 0x15e20b805880ab 0x12c12181370465 0x5c005405980ea) (w 0x72c0034069801e 0x1dec29085650abe 0x1940e6407f8b22 0x72451f82230296)) (q (w 0x1962c880ab06ea 0x28c123817b0615 0x582040c2f50486 0x149401780e9003a) (w 0x3114410408380ea 0xc041802b8056 0x216007800b0d0a 0x1374081870903ed))))) (q (q (q (q (w 0x15400e818f044e 0x1d42928021005e 0x1a1400180850056 0x252a00ec00f0016) (w 0xd643428003188a 0xc62288c88057 0xac1af83590d0a 0x311202ac3590006)) (q (w 0x2161ac86850006 0x21e3428003181d 0x4b420d86190705 0x194c043876317e6) (w 0x23e425486b10ca2 0x24fc3ae814f1762 0x1afc2a8808511f6 0x20405686ad13c2))) (q (q (w 0x1541908375003e 0x1a142228003002e 0x2c00786a50a06 0x2222043c01d06b2) (w 0x1cc439b85cb035e 0x21842a8827f0ed2 0x24dc4218b8513da 0x1541ba802b010a)) (q (w 0xc1ac808700c6 0x3c00e8017027a 0xaa41af402b8016 0x39a02ac0031172) (w 0x15444de896b158a 0x1e2c054813e80c7 0x2f1c2bf81b1091a 0x5ac03187b515fa)))) (q (q (q (w 0x9fc3988737031a 0x2b3c1bc80cf0322 0x28c11e88511066 0x90c02a83750102) (w 0x236c47287430aa2 0x5c01588d111c2 0x2c2228003003a 0x763528685001e)) (q (w 0x18d40c784070561 0x2e0c0b78571057a 0xbcc04f8b5f01fa 0x136c29086a50486) (w 0xae2c8877b00fe 0xac35f835f1369 0x1fc05c89a700ca 0x3c22280030022))) (q (q (w 0x74034800b0a42 0x1fc03289a6810b 0x2143a180590056 0x111400e852100d2) (w 0x20200ec00f0016 0xe143e740598d4e 0x172034c01b0072 0x26d2042c03d0172)) (q (w 0x1ac2043c0031876 0x21404340898172 0x2fc18d4085842a 0xee2045c6a7063a) (w 0x1f40bc83e302da 0x1d4045811f022a 0x1a404d80850112 0x1a14007800b0006))))))))) (q (q (q (q (q (q (q (w 0x1f3a034c01d042a 0xe600d803907ce 0x15d42be81cf109d 0xd941b480db18be) (w 0xbdc14e828f019e 0x57c0fa80450f86 0x23c1dc82330082 0xc03a80b30186)) (q (w 0x22417982430136 0x21c10a86850006 0x12c04440858136 0x31f2043c6850006) (w 0x3d4358860909ca 0xc543568043046e 0x854342800300ea 0x21c4f081710112))) (q (q (w 0xc0348039010a 0x854342800f0016 0x16402a4069803a 0xa3a01ec03d1022) (w 0x7d40e783a106d2 0xee402283d50082 0x8cc62c8043011e 0x2e94408885100ea)) (q (w 0x139400188b90196 0x1234054878a8087 0x2b6c2bd87b5178e 0x2b3c27580630322) (w 0x20441bc80cf1622 0x12c051823d075e 0x2d7c01e88330086 0x13942a8824305e6)))) (q (q (q (w 0x236446d88e50e86 0x1a446888e1049a 0x3c00584450006 0xf600e82150d0a) (w 0x26c1c484530451 0x24ac01c80250186 0x4c011824f0bee 0x2c00e803d0b52)) (q (w 0x114c460401d801e 0x235c04180811032 0x3c00b89270d4a 0x24842fb891f0016) (w 0x89c0604023803a 0xbc1dc823302be 0x8c04480750042 0xc2fb891f0486))) (q (q (w 0x2d2c490869b11ae 0x74005800f002e 0x19401587128043 0x1484008807f134e) (w 0x2c22280170042 0x4600e8921001e 0x247c1f38b4b06e1 0x3c005891d0bee)) (q (w 0xd24008891b1242 0x4600e88d71182 0x8604780490465 0x7dc01082430e25) (w 0x248400884db0a4e 0x3c0058075003a 0x4402587128023 0x4600e8921001e))))) (q (q (q (q (w 0xc1f38b4b0d61 0x4405c869b0e26 0x3c00e88d71242 0x166c003400f8016) (w 0x7600980a68023 0x8634d869f1191 0x624003859b168d 0x1a940ac81c30456)) (q (w 0x1d429283b9136a 0x3c0ac800b101e 0x244411080068047 0x9635281590386) (w 0x8e0018a110045 0xee44ab807b0621 0x23140f380751196 0xa400d8a11101e))) (q (q (w 0xf84001802300a6 0x6e00781590016 0xee40cf806104bd 0x1a011c159016e) (w 0xf3c07e80370b06 0x6a015c6a50386 0x6e001802102ae 0x1d404a81230069)) (q (w 0x94504802f8d4e 0x5440f6403582b2 0x2541dc8bf1052a 0xf24200800900ea) (w 0x27c5a3403782b2 0x36c0ba85750986 0xeac0198a09103a 0x14c221809b006e)))) (q (q (q (w 0x70c1f08003006a 0xc9400580090642 0x1a9c07980ff1626 0x5641e4840103a2) (w 0x1922019c00f0036 0x137403980af01be 0xac01280a5044a 0x55a012c1590386)) (q (w 0xcc09e8025042a 0x3fc20083251626 0x1a9c1e4800901e6 0x56400580030036) (w 0x4026401b801e 0x2c222801b003a 0xec460401b801e 0x110c01b401d8036))) (q (q (w 0x20ec0708819005e 0x3fc48e8b13124e 0x2400080f3064a 0x6c00e86a70792) (w 0x2c0ac81c3088a 0x1b40114009801e 0x1114013815907f6 0x13742cf82248037)) (q (w 0x2be43238b61000e 0x57413d86331372 0x4ec01881c3021a 0x240ac801b020e) (w 0x289a004c00b001e 0x6fa005c00310fe 0x3ac209400f8aea 0x18f402f8a3f1856)))))) (q (q (q (q (q (w 0xa34124401b8a4a 0xd4c0cd401d85e6 0x22012c0030047 0x544a5402b9676) (w 0x8634d802112ee 0x210a017cc050011 0x252c00a8bad001e 0x17f449b892d001a)) (q (w 0xd5c1f080290006 0xf9c4a5400f8012 0x562fe802b005e 0x3e1d88009001e) (w 0x252c0068be710c1 0xa400485fd125a 0x5400783e10057 0x59c4a5400f8012))) (q (q (w 0x5600485fd005e 0x3e014800f00a6 0xa6128891507dd 0x1a1400181e50aa2) (w 0x241ab89f106fe 0x19ec035402f801e 0x16940fd8091035a 0x20844308b3b1086)) (q (w 0xc01440318bfa 0xc4006402986fe 0x250c017853b07c2 0xc1bf8717019e) (w 0x3c00483570aa2 0x1b4c1188a72801b 0x195432880190342 0x24ac01f811b00e2)))) (q (q (q (w 0x206c41e885b121a 0x1b1434280030ffa 0xdfc004835707c2 0x2c1b889430aa2) (w 0x7e400686050c02 0x1c5c067802903a2 0x14ec1d886850aa2 0xdfc001800906ae)) (q (w 0x22005c02f001e 0x3012005c00b13e2 0x140c2fe882101e2 0x1ac2006c0090d4a) (w 0x6600183ef122a 0x23e40e380470b69 0x25ac3b387bb0912 0x1ca43978731137a))) (q (q (w 0x641c08925009e 0x1814464800d11f6 0xc1d981e50bfa 0x241ab83b10d0a) (w 0xa628180ad0aa2 0xed402081930039 0x4bc33982a3036e 0x21845c282790b4a)) (q (w 0x64602838106f6 0x17f446482f5003e 0x1a1428180ad0052 0x241ab86c50762) (w 0x2e00785510016 0xd5c34283710609 0x1e5b780068033 0x6200ec2590011))))) (q (q (q (q (w 0x244f880090016 0x208403c88428017 0x6cc614401991be 0x6f40ef85511912) (w 0x742fe801901b2 0x2400183530a76 0x71c068401d8d0a 0x77c0278afd0912)) (q (w 0x237a014c79d0006 0x1814017c8c9004e 0x2400e80318bfa 0x237c0808842803b) (w 0xd4c29d85fd10c2 0x2c00e80090006 0x2c0048031001e 0xbc34e8024801f))) (q (q (w 0x3c02985fd0c0a 0x244f8800b0012 0xb9c08980108017 0x22007c6a5175a) (w 0x1a7c00186850566 0x1b04003400b8016 0x301459d86610ce2 0x2435285910de6)) (q (w 0x242fe824f18f6 0x2e1d8800b000f 0x46131837f07d1 0x79439283791391) (w 0x44015894b0042 0xf8400586850006 0x17f449b8c0506ae 0x161a00ec6550012)))) (q (q (q (w 0x1442da84a90372 0x22942d984f70052 0x25ac3d4872b0f6e 0x1d943b38551137a) (w 0x7c141894b0ec6 0x194c00e800d001e 0x2c34280030ca2 0x181430088c906ae)) (q (w 0x23ec49b8503015a 0xc35880090bfa 0x3600483570d0a 0x252a007c0110059) (w 0xbcc12081a900ae 0x2874007801705ea 0xfb435887630caa 0x2cec49b886103ca))) (q (q (w 0x2c3428003180a 0x241ab83e10bfa 0x232400683db0e82 0x1ba005c0090bfa) (w 0x2e004800b06ae 0x194c5278ad101cd 0xde409386b11002 0x210c00c80d902fa)) (q (w 0x9c00a83530a76 0x24dc46488df0792 0x18142fe86850006 0x8c013400d8012) (w 0x17f400188c911be 0x14c34e80090c0a 0xc4c005800d801a 0x2e00486850006))))))) (q (q (q (q (w 0x1f4111806710e1 0xf6c6158a3f0222 0x1fc29089a70002 0x301459d88c90b22) (w 0x2430285fd049e 0x172000c00b000e 0x1a7c005800900ee 0x49417740018002)) (q (w 0x24c03e40078246 0x7f41e88143177a 0x1cfa005c4dd067a 0x210a007cbf3009e) (w 0xc29d805b000e 0x2f3c08586ce800f 0x194c328896b0f52 0x3c00588608023))) (q (q (w 0x6c05e882113da 0x16cc2548575019a 0x1d8c39487b50b6a 0x23ec4a382c30006) (w 0xb3440082c9058a 0x7c2a880010012 0xc00886b08017 0x2a007c5510d0a)) (q (w 0x3c3588215000e 0x200426e8a431296 0x232416682c50592 0x301459d800d126e) (w 0x17f4302860104ca 0xb0c34280090006 0x2400183130002 0x1404e40078d0a)))) (q (q (w 0x18044a5824f127e 0x1600380090bfa 0x7fa005c6210389 0x1dec0e289ed0a92) (w 0x2004489814700fe 0xc2c885fd0c0a 0x1400380770586 0x2ec0008009059a)) (q (w 0xcb2001c0070012 0x301459d88df0016 0xc02985910bfa 0x416180070026) (w 0x16f400440018012 0x2 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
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
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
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
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  intro h44 h52 h60 h81 h92 h106 h115 h120 h127 h128 h188
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2079870 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3911 u115 115),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z807,(R (R Z1657 u92 92) u128 128),(R u60 (R u52 Z2662 52) 60)⟩,⟨⟨Z288,Z4013,Z288,Z288⟩,(R u85 Z1066 85),(R u101 Z1896 101),(R u60 (R u57 Z2947 57) 60)⟩,⟨⟨Z519,Z4092,Z519,Z519⟩,Z1288,(R Z2143 u44 44),(R u60 Z3283 60)⟩,⟨(R Z665 u69 69),Z1515,Z2395,Z3663⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3933 u115 115),(R u65 Z64 65),(R u65 Z64 65)⟩,Z823,Z1750,(R u120 Z2792 120)⟩,⟨⟨(R Z349 u69 69),Z4035,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1128,(R u101 Z1938 101),(R u57 Z3013 57)⟩,⟨⟨Z547,(R (R Z4117 u106 106) u115 115),Z547,Z547⟩,Z1341,Z2254,Z3408⟩,⟨Z719,Z1543,(R u127 Z2425 127),Z3721⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3953,(R u65 Z126 65),(R u65 Z126 65)⟩,Z927,(R Z1815 u115 115),(R (R u120 (R Z2906 u116 116) 120) u128 128)⟩,⟨⟨(R u65 Z440 65),(R Z4054 u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1180,Z2009,(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨(R Z588 u44 44),Z4142,(R Z588 u44 44),(R Z588 u44 44)⟩,Z1395,(R u101 Z2317 101),Z3522⟩,⟨Z757,Z1582,Z2470,Z3810⟩⟩,⟨⟨⟨Z177,(R Z3974 u115 115),Z177,Z177⟩,Z989,Z1862,(R u121 Z2931 121)⟩,⟨⟨Z486,Z4073,Z486,Z486⟩,Z1222,Z2059,(R Z3207 u128 128)⟩,⟨(R Z615 u92 92),(R u21 Z1449 21),Z2365,Z3613⟩,⟨Z785,Z1606,Z2573,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3920,(R u65 Z25 65),(R u65 Z25 65)⟩,Z811,(R u37 (R u1 Z1672 1) 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R Z295 u69 69),Z4020,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1076,(R u37 Z1906 37),(R u57 Z2951 57)⟩,⟨⟨Z528,Z4100,Z528,Z528⟩,Z1311,(R Z2193 u44 44),Z3319⟩,⟨(R Z670 u69 69),Z1527,Z2409,Z3675⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3940,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 (R u1 Z836 1) 21),(R Z1763 u106 106),Z2796⟩,⟨⟨Z366,(R Z4039 u106 106),Z366,Z366⟩,(R u21 Z1141 21),(R u37 Z1960 37),(R u121 Z3041 121)⟩,⟨⟨Z554,Z4124,Z554,Z554⟩,Z1365,(R (R Z2270 u106 106) u124 124),Z3433⟩,⟨Z723,Z1547,Z2435,Z3746⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3961,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z934 u81 81),Z1822,(R (R u120 (R Z2911 u116 116) 120) u128 128)⟩,⟨⟨(R u65 Z449 65),(R Z4058 u115 115),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1193,(R Z2036 u56 56),Z3162⟩,⟨⟨Z592,(R Z4149 u115 115),Z592,Z592⟩,(R u60 Z1401 60),Z2329,Z3563⟩,⟨Z773,(R u127 Z1586 127),(R Z2482 u128 128),Z3833⟩⟩,⟨⟨⟨Z181,Z3983,Z181,Z181⟩,Z1027,(R Z1868 u116 116),(R u121 Z2935 121)⟩,⟨⟨Z497,Z4080,Z497,Z497⟩,(R u120 Z1226 120),(R u57 Z2074 57),(R u127 Z3254 127)⟩,⟨Z621,(R u85 Z1481 85),Z2375,Z3619⟩,⟨Z789,Z1628,(R Z2589 u116 116),Z3896⟩⟩⟩,⟨⟨⟨⟨Z35,Z3925,Z35,Z35⟩,Z815,(R u101 (R u65 Z1698 65) 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z309,Z4024,Z309,Z309⟩,(R u85 Z1104 85),(R u37 Z1911 37),(R u57 Z2956 57)⟩,⟨⟨Z533,Z4106,Z533,Z533⟩,Z1331,Z2201,Z3327⟩,⟨Z697,Z1533,(R u127 Z2414 127),Z3707⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3945,(R u1 Z91 1),(R u1 Z91 1)⟩,Z883,Z1782,(R u127 (R u120 Z2840 120) 127)⟩,⟨⟨Z403,(R Z4043 u115 115),Z403,Z403⟩,(R u85 Z1157 85),(R u101 Z1987 101),(R (R u60 (R Z3075 u44 44) 60) u188 188)⟩,⟨⟨Z558,Z4128,Z558,Z558⟩,Z1384,Z2276,Z3439⟩,⟨Z737,Z1553,(R Z2457 u44 44),Z3757⟩⟩,⟨⟨⟨Z155,Z3966,Z155,Z155⟩,Z959,(R u52 Z1834 52),(R u57 Z2919 57)⟩,⟨⟨Z463,Z4065,Z463,Z463⟩,Z1214,Z2048,Z3180⟩,⟨Z598,(R u60 Z1407 60),Z2341,Z3570⟩,⟨Z777,Z1591,(R Z2486 u128 128),Z3866⟩⟩,⟨⟨⟨Z185,Z3990,Z185,Z185⟩,(R (R Z1039 u92 92) u116 116),(R u37 Z1879 37),(R u121 Z2939 121)⟩,⟨⟨(R Z509 u106 106),Z4084,(R Z509 u106 106),(R Z509 u106 106)⟩,(R u57 Z1239 57),(R u121 Z2106 121),(R (R u127 Z3259 127) u128 128)⟩,⟨Z645,(R u85 Z1488 85),(R Z2380 u106 106),Z3637⟩,⟨Z793,Z1634,(R u52 Z2597 52),Z3901⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z3929 u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,Z819,Z1726,Z2770⟩,⟨⟨Z335,Z4028,Z335,Z335⟩,(R u85 Z1109 85),(R u101 Z1933 101),(R (R Z2998 u106 106) u124 124)⟩,⟨⟨Z543,Z4112,Z543,Z543⟩,(R Z1337 u92 92),Z2219,Z3337⟩,⟨Z703,Z1539,(R u127 Z2418 127),Z3713⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3949,(R u1 Z104 1),(R u1 Z104 1)⟩,Z923,Z1798,(R u120 Z2888 120)⟩,⟨⟨(R u1 Z408 1),Z4050,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1168 85),(R u101 Z1997 101),(R Z3129 u63 63)⟩,⟨⟨Z563,Z4135,Z563,Z563⟩,(R Z1390 u92 92),(R u101 Z2307 101),Z3467⟩,⟨Z748,Z1570,Z2463,Z3763⟩⟩,⟨⟨⟨Z172,(R Z3970 u106 106),Z172,Z172⟩,Z979,Z1849,(R u57 Z2925 57)⟩,⟨⟨Z475,Z4069,Z475,Z475⟩,(R u120 Z1218 120),(R u120 Z2053 120),Z3184⟩,⟨Z609,(R u60 Z1413 60),Z2348,Z3579⟩,⟨Z781,(R u127 Z1597 127),Z2541,Z3874⟩⟩,⟨⟨⟨Z261,Z3999,Z261,Z261⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1890 101),(R u121 Z2943 121)⟩,⟨⟨Z515,Z4088,Z515,Z515⟩,(R u121 Z1268 121),(R Z2139 u44 44),(R u127 Z3263 127)⟩,⟨Z654,Z1500,Z2386,Z3652⟩,⟨Z797,(R Z1653 u92 92),(R u52 Z2651 52),Z3905⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3916,(R u65 Z19 65),(R u65 Z19 65)⟩,Z808,(R (R Z1658 u92 92) u128 128),(R u52 Z2663 52)⟩,⟨⟨Z290,Z4017,Z290,Z290⟩,(R u85 Z1068 85),(R u101 Z1898 101),(R u60 (R u57 Z2948 57) 60)⟩,⟨⟨Z521,Z4093,Z521,Z521⟩,Z1300,Z2170,(R (R Z3288 u56 56) u63 63)⟩,⟨(R Z666 u69 69),Z1516,Z2400,Z3665⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3934,(R u65 Z65 65),(R u65 Z65 65)⟩,Z824,Z1751,(R u120 Z2793 120)⟩,⟨⟨(R Z350 u69 69),Z4036,(R Z350 u69 69),(R Z350 u69 69)⟩,Z1129,(R u101 Z1939 101),(R u57 Z3015 57)⟩,⟨⟨Z548,(R Z4118 u106 106),Z548,Z548⟩,Z1362,Z2256,Z3412⟩,⟨Z720,Z1544,Z2426,Z3722⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3954 u115 115),(R u65 Z127 65),(R u65 Z127 65)⟩,Z929,(R Z1817 u115 115),(R (R u120 (R Z2907 u116 116) 120) u128 128)⟩,⟨⟨(R u65 Z441 65),Z4055,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1182,Z2011,(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨(R Z589 u44 44),Z4143,(R Z589 u44 44),(R Z589 u44 44)⟩,Z1397,(R u101 Z2320 101),Z3524⟩,⟨Z766,(R u127 Z1583 127),Z2472,Z3816⟩⟩,⟨⟨⟨Z178,Z3975,Z178,Z178⟩,(R u52 Z999 52),(R Z1865 u116 116),(R u121 Z2932 121)⟩,⟨⟨Z488,Z4074,Z488,Z488⟩,(R u120 Z1223 120),Z2064,(R Z3208 u128 128)⟩,⟨(R Z616 u92 92),(R u21 Z1461 21),Z2369,Z3615⟩,⟨Z786,Z1610,Z2584,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3922,(R u65 Z27 65),(R u65 Z27 65)⟩,Z812,(R u37 (R u1 Z1677 1) 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R Z296 u69 69),Z4021,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1079 21),(R u37 Z1908 37),(R u57 Z2952 57)⟩,⟨⟨Z530,(R Z4103 u106 106),Z530,Z530⟩,Z1312,(R Z2194 u44 44),Z3321⟩,⟨Z671,Z1529,(R u127 Z2411 127),Z3689⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3941,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 (R u1 Z842 1) 21),Z1765,Z2797⟩,⟨⟨Z400,Z4040,Z400,Z400⟩,(R u21 Z1143 21),(R u37 Z1969 37),(R u60 (R u52 Z3057 52) 60)⟩,⟨⟨Z555,Z4125,Z555,Z555⟩,Z1366,(R (R Z2272 u106 106) u124 124),Z3434⟩,⟨Z724,Z1548,Z2438,Z3752⟩⟩,⟨⟨⟨Z139,Z3963,Z139,Z139⟩,Z936,(R u52 Z1824 52),(R u57 Z2915 57)⟩,⟨⟨(R u65 Z450 65),Z4059,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1196,Z2042,Z3173⟩,⟨⟨Z593,(R Z4152 u115 115),Z593,Z593⟩,(R u60 Z1403 60),Z2330,Z3564⟩,⟨Z774,Z1587,Z2483,Z3835⟩⟩,⟨⟨⟨Z182,Z3985,Z182,Z182⟩,(R Z1036 u92 92),(R Z1869 u116 116),(R u121 Z2936 121)⟩,⟨⟨Z499,(R Z4081 u106 106),Z499,Z499⟩,(R u120 Z1227 120),(R u57 Z2076 57),(R u127 Z3255 127)⟩,⟨Z622,(R u85 Z1482 85),(R Z2376 u106 106),Z3620⟩,⟨Z790,Z1629,(R Z2590 u116 116),Z3897⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3926,(R u1 Z36 1),(R u1 Z36 1)⟩,Z816,(R u101 (R u65 Z1703 65) 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z331,Z4025,Z331,Z331⟩,(R u85 Z1106 85),(R u37 Z1915 37),(R u121 Z2977 121)⟩,⟨⟨Z539,(R Z4107 u115 115),Z539,Z539⟩,Z1334,Z2211,Z3328⟩,⟨Z698,Z1536,Z2415,Z3708⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3946,(R u1 Z92 1),(R u1 Z92 1)⟩,Z920,Z1785,(R u127 (R u120 Z2841 120) 127)⟩,⟨⟨Z404,Z4044,Z404,Z404⟩,(R u85 Z1159 85),(R u101 Z1988 101),Z3105⟩,⟨⟨Z559,Z4131,Z559,Z559⟩,Z1387,(R u37 Z2278 37),Z3443⟩,⟨Z743,Z1556,(R Z2458 u44 44),Z3758⟩⟩,⟨⟨⟨Z158,Z3967,Z158,Z158⟩,Z967,(R Z1840 u44 44),(R u57 Z2921 57)⟩,⟨⟨Z471,Z4066,Z471,Z471⟩,(R u120 Z1215 120),(R u120 Z2049 120),Z3181⟩,⟨Z602,(R u60 Z1409 60),Z2342,Z3572⟩,⟨Z778,(R u127 Z1592 127),(R Z2487 u128 128),Z3868⟩⟩,⟨⟨⟨Z186,Z3993,Z186,Z186⟩,(R (R Z1040 u92 92) u116 116),(R u37 Z1882 37),(R u121 Z2940 121)⟩,⟨⟨(R Z510 u106 106),Z4085,(R Z510 u106 106),(R Z510 u106 106)⟩,(R u57 Z1248 57),(R u121 Z2109 121),(R (R u127 Z3260 127) u128 128)⟩,⟨Z647,(R u85 Z1490 85),(R Z2381 u106 106),Z3639⟩,⟨Z794,Z1635,(R u52 Z2604 52),Z3902⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3930,(R u1 Z45 1),(R u1 Z45 1)⟩,Z820,Z1729,(R Z2776 u56 56)⟩,⟨⟨Z343,Z4029,Z343,Z343⟩,(R u85 Z1110 85),(R u101 Z1934 101),(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨Z544,(R Z4114 u106 106),Z544,Z544⟩,(R Z1338 u92 92),Z2220,Z3339⟩,⟨Z704,Z1540,(R u127 Z2420 127),Z3715⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3950 u106 106),(R u65 Z116 65),(R u65 Z116 65)⟩,Z924,Z1800,(R u120 Z2889 120)⟩,⟨⟨Z429,Z4051,Z429,Z429⟩,(R u85 Z1169 85),(R u101 Z1998 101),(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨Z564,Z4136,Z564,Z564⟩,(R Z1391 u92 92),(R u101 Z2310 101),Z3505⟩,⟨Z751,(R Z1577 u63 63),Z2465,Z3764⟩⟩,⟨⟨⟨Z173,Z3971,Z173,Z173⟩,(R Z983 u81 81),Z1855,(R u57 Z2928 57)⟩,⟨⟨Z477,Z4070,Z477,Z477⟩,Z1219,(R u120 Z2054 120),Z3204⟩,⟨(R Z612 u92 92),(R u60 Z1414 60),Z2353,Z3582⟩,⟨Z782,(R u127 Z1598 127),(R u52 Z2553 52),Z3875⟩⟩,⟨⟨⟨Z262,Z4001,Z262,Z262⟩,(R u85 Z1060 85),(R u101 Z1891 101),(R u121 Z2944 121)⟩,⟨⟨Z516,(R Z4089 u115 115),Z516,Z516⟩,(R u121 Z1271 121),(R Z2140 u44 44),(R u60 Z3276 60)⟩,⟨Z656,Z1504,Z2387,Z3653⟩,⟨Z804,(R (R Z1654 u92 92) u128 128),(R u60 (R u52 Z2655 52) 60),Z3906⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3918,(R u65 Z21 65),(R u65 Z21 65)⟩,Z809,Z1659,(R u60 (R u52 Z2667 52) 60)⟩,⟨⟨Z291,Z4018,Z291,Z291⟩,(R u85 Z1073 85),(R u101 (R Z1904 u69 69) 101),(R u60 (R u57 Z2949 57) 60)⟩,⟨⟨Z522,Z4094,Z522,Z522⟩,Z1309,(R Z2191 u44 44),Z3317⟩,⟨(R Z668 u69 69),Z1517,(R Z2406 u63 63),Z3668⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3935,(R u65 Z67 65),(R u65 Z67 65)⟩,Z825,Z1754,(R u120 Z2794 120)⟩,⟨⟨(R Z352 u69 69),Z4037,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u21 Z1131 21),(R u101 Z1941 101),(R u127 (R u121 Z3037 121) 127)⟩,⟨⟨Z550,(R Z4119 u106 106),Z550,Z550⟩,Z1363,Z2258,Z3424⟩,⟨Z721,Z1545,(R u127 Z2427 127),Z3724⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3955,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z930 u81 81),Z1818,(R (R u120 Z2909 120) u128 128)⟩,⟨⟨(R u65 Z443 65),Z4056,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1187,Z2029,Z3158⟩,⟨⟨(R Z590 u44 44),Z4146,(R Z590 u44 44),(R Z590 u44 44)⟩,(R u60 Z1398 60),(R u101 Z2322 101),Z3525⟩,⟨Z771,Z1584,Z2474,Z3823⟩⟩,⟨⟨⟨Z179,Z3979,Z179,Z179⟩,(R u52 Z1007 52),Z1866,(R u121 Z2933 121)⟩,⟨⟨Z491,Z4077,Z491,Z491⟩,(R u120 Z1224 120),(R u57 Z2067 57),Z3209⟩,⟨(R Z617 u92 92),(R u85 Z1475 85),Z2370,Z3616⟩,⟨Z787,Z1616,Z2586,Z3888⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3923,(R u65 Z32 65),(R u65 Z32 65)⟩,Z813,(R u37 (R u1 Z1678 1) 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R Z298 u69 69),Z4022,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1081 21),(R u37 Z1909 37),(R u57 Z2953 57)⟩,⟨⟨Z531,Z4104,Z531,Z531⟩,Z1313,(R Z2195 u44 44),Z3322⟩,⟨Z694,Z1530,Z2412,Z3692⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3943,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 (R u1 Z847 1) 21),Z1770,Z2804⟩,⟨⟨Z401,Z4041,Z401,Z401⟩,Z1154,(R u101 Z1985 101),(R u60 (R u52 Z3061 52) 60)⟩,⟨⟨Z556,(R Z4126 u115 115),Z556,Z556⟩,Z1367,(R (R Z2273 u106 106) u124 124),Z3436⟩,⟨Z734,Z1550,Z2445,Z3754⟩⟩,⟨⟨⟨Z141,Z3964,Z141,Z141⟩,Z941,(R u52 Z1828 52),(R u57 Z2917 57)⟩,⟨⟨Z455,Z4060,Z455,Z455⟩,Z1199,(R u120 Z2043 120),Z3174⟩,⟨⟨Z595,Z4158,Z595,Z595⟩,(R u60 Z1404 60),Z2332,Z3566⟩,⟨Z775,(R u127 Z1588 127),(R Z2484 u128 128),Z3854⟩⟩,⟨⟨⟨Z183,Z3987,Z183,Z183⟩,(R (R Z1037 u92 92) u116 116),(R Z1870 u116 116),(R u121 Z2937 121)⟩,⟨⟨Z502,(R Z4082 u106 106),Z502,Z502⟩,(R u120 Z1228 120),(R u57 Z2080 57),(R u127 Z3257 127)⟩,⟨(R Z642 u5 5),(R u85 Z1484 85),(R Z2377 u106 106),Z3632⟩,⟨Z791,Z1631,(R Z2591 u116 116),Z3898⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3927,(R u1 Z37 1),(R u1 Z37 1)⟩,Z817,(R u101 (R u65 Z1704 65) 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z332,Z4026,Z332,Z332⟩,(R u85 Z1107 85),Z1931,(R u121 Z2979 121)⟩,⟨⟨Z541,Z4108,Z541,Z541⟩,(R Z1335 u92 92),Z2217,Z3331⟩,⟨Z700,Z1537,(R u127 Z2416 127),Z3710⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3947,(R u1 Z99 1),(R u1 Z99 1)⟩,Z921,Z1788,(R u120 Z2842 120)⟩,⟨⟨Z405,Z4045,Z405,Z405⟩,(R u85 Z1166 85),(R u101 Z1995 101),(R u57 Z3111 57)⟩,⟨⟨Z560,Z4133,Z560,Z560⟩,(R Z1388 u92 92),(R u37 Z2287 37),Z3449⟩,⟨Z746,Z1559,(R Z2461 u44 44),Z3759⟩⟩,⟨⟨⟨Z159,Z3968,Z159,Z159⟩,Z968,Z1845,(R u57 Z2922 57)⟩,⟨⟨Z472,Z4067,Z472,Z472⟩,Z1216,Z2050,Z3182⟩,⟨Z604,(R u60 Z1410 60),Z2345,Z3574⟩,⟨Z779,(R u127 Z1595 127),Z2488,Z3872⟩⟩,⟨⟨⟨Z187,(R Z3995 u106 106),Z187,Z187⟩,(R (R Z1041 u92 92) u116 116),(R u37 (R Z1888 u5 5) 37),(R u121 Z2941 121)⟩,⟨⟨Z512,Z4086,Z512,Z512⟩,(R u57 Z1251 57),Z2135,(R (R u127 Z3261 127) u128 128)⟩,⟨Z648,(R u85 Z1493 85),Z2382,Z3641⟩,⟨Z795,Z1640,Z2620,Z3903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3931,(R u65 Z62 65),(R u65 Z62 65)⟩,Z821,Z1732,(R u120 Z2790 120)⟩,⟨⟨Z344,Z4032,Z344,Z344⟩,(R u85 Z1111 85),(R u101 Z1936 101),(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨Z545,(R Z4115 u106 106),Z545,Z545⟩,Z1339,Z2221,Z3341⟩,⟨Z707,Z1541,Z2421,Z3716⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3951,(R u65 Z117 65),(R u65 Z117 65)⟩,Z925,Z1809,(R u120 Z2895 120)⟩,⟨⟨(R u65 Z434 65),Z4052,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1170 85),(R u101 Z1999 101),(R u121 Z3137 121)⟩,⟨⟨Z565,Z4139,Z565,Z565⟩,(R Z1392 u92 92),(R u101 Z2311 101),Z3517⟩,⟨Z752,(R Z1579 u63 63),Z2466,Z3784⟩⟩,⟨⟨⟨Z175,Z3972,Z175,Z175⟩,(R (R Z985 u81 81) u115 115),Z1857,(R u57 Z2929 57)⟩,⟨⟨Z478,Z4071,Z478,Z478⟩,Z1220,(R u120 Z2056 120),(R Z3205 u128 128)⟩,⟨Z613,Z1415,Z2358,Z3610⟩,⟨Z783,(R u127 Z1599 127),(R u52 Z2554 52),Z3876⟩⟩,⟨⟨⟨Z284,(R Z4003 u115 115),Z284,Z284⟩,(R u85 Z1062 85),(R u101 Z1894 101),(R u121 Z2945 121)⟩,⟨⟨Z517,(R Z4090 u115 115),Z517,Z517⟩,(R u121 Z1274 121),(R Z2141 u44 44),(R u60 Z3277 60)⟩,⟨Z660,Z1512,Z2389,Z3656⟩,⟨Z805,(R (R Z1655 u92 92) u128 128),(R u60 (R u52 Z2656 52) 60),Z3908⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3919,(R u65 Z23 65),(R u65 Z23 65)⟩,Z810,(R u37 (R u1 Z1666 1) 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R Z294 u69 69),Z4019,(R Z294 u69 69),(R Z294 u69 69)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),Z1905,(R u60 (R u57 Z2950 57) 60)⟩,⟨⟨Z525,Z4099,Z525,Z525⟩,Z1310,(R Z2192 u44 44),Z3318⟩,⟨(R Z669 u69 69),Z1519,(R Z2408 u63 63),Z3670⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3938,(R u65 Z68 65),(R u65 Z68 65)⟩,Z827,(R Z1760 u106 106),(R u120 Z2795 120)⟩,⟨⟨Z353,Z4038,Z353,Z353⟩,(R u21 Z1140 21),Z1957,(R u127 (R u121 Z3038 121) 127)⟩,⟨⟨Z551,(R Z4122 u106 106),Z551,Z551⟩,Z1364,Z2267,Z3432⟩,⟨Z722,Z1546,(R u127 Z2428 127),Z3742⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3959,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z932 u81 81),(R u52 Z1821 52),(R (R u120 (R Z2910 u116 116) 120) u128 128)⟩,⟨⟨(R u65 Z446 65),Z4057,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1190,(R Z2034 u56 56),Z3161⟩,⟨⟨(R Z591 u44 44),(R Z4148 u115 115),(R Z591 u44 44),(R Z591 u44 44)⟩,Z1400,Z2325,Z3536⟩,⟨Z772,Z1585,Z2476,Z3830⟩⟩,⟨⟨⟨Z180,Z3981,Z180,Z180⟩,Z1016,(R Z1867 u116 116),(R u121 Z2934 121)⟩,⟨⟨Z496,Z4079,Z496,Z496⟩,Z1225,(R u57 Z2070 57),(R Z3210 u128 128)⟩,⟨Z618,(R u85 Z1478 85),Z2371,Z3618⟩,⟨Z788,Z1627,(R Z2588 u116 116),Z3895⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3924,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z814,(R u101 (R u65 Z1692 65) 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z308,(R Z4023 u106 106),Z308,Z308⟩,(R u85 Z1103 85),(R u37 Z1910 37),(R u57 Z2954 57)⟩,⟨⟨Z532,Z4105,Z532,Z532⟩,Z1314,Z2196,Z3325⟩,⟨Z696,Z1532,Z2413,Z3694⟩⟩,⟨⟨⟨Z88,Z3944,Z88,Z88⟩,(R u21 (R u1 Z849 1) 21),Z1773,Z2806⟩,⟨⟨Z402,Z4042,Z402,Z402⟩,(R u85 Z1156 85),(R u101 Z1986 101),(R u60 (R u52 Z3070 52) 60)⟩,⟨⟨Z557,Z4127,Z557,Z557⟩,Z1379,(R (R Z2275 u106 106) u124 124),Z3437⟩,⟨Z736,Z1551,(R Z2456 u44 44),Z3756⟩⟩,⟨⟨⟨Z149,Z3965,Z149,Z149⟩,Z956,(R u52 Z1830 52),(R u57 Z2918 57)⟩,⟨⟨Z459,Z4063,Z459,Z459⟩,Z1213,(R u120 Z2045 120),Z3179⟩,⟨Z596,Z1406,Z2335,Z3569⟩,⟨Z776,(R u127 Z1589 127),(R Z2485 u128 128),Z3861⟩⟩,⟨⟨⟨Z184,Z3989,Z184,Z184⟩,(R Z1038 u116 116),(R u37 Z1875 37),(R u121 Z2938 121)⟩,⟨⟨(R Z507 u106 106),Z4083,(R Z507 u106 106),(R Z507 u106 106)⟩,Z1229,(R u121 Z2102 121),(R (R u127 Z3258 127) u128 128)⟩,⟨(R Z644 u5 5),(R u85 Z1487 85),(R Z2378 u106 106),Z3635⟩,⟨Z792,Z1632,(R Z2593 u116 116),Z3900⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3928,(R u1 Z39 1),(R u1 Z39 1)⟩,Z818,Z1712,Z2753⟩,⟨⟨Z334,(R Z4027 u115 115),Z334,Z334⟩,(R u85 Z1108 85),(R u101 Z1932 101),(R u121 Z2981 121)⟩,⟨⟨Z542,Z4109,Z542,Z542⟩,(R Z1336 u92 92),Z2218,Z3333⟩,⟨Z702,Z1538,Z2417,Z3712⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3948,(R u1 Z103 1),(R u1 Z103 1)⟩,Z922,Z1796,(R u127 Z2852 127)⟩,⟨⟨Z406,Z4048,Z406,Z406⟩,(R u85 Z1167 85),(R u101 Z1996 101),(R u57 Z3112 57)⟩,⟨⟨Z561,(R Z4134 u115 115),Z561,Z561⟩,(R Z1389 u92 92),(R u101 Z2304 101),Z3458⟩,⟨Z747,Z1561,Z2462,Z3762⟩⟩,⟨⟨⟨Z164,Z3969,Z164,Z164⟩,Z970,Z1848,(R u57 Z2924 57)⟩,⟨⟨Z474,(R Z4068 u106 106),Z474,Z474⟩,(R u120 Z1217 120),(R u120 Z2051 120),Z3183⟩,⟨Z606,(R u60 Z1412 60),Z2346,Z3578⟩,⟨Z780,Z1596,(R (R Z2537 u81 81) u115 115),Z3873⟩⟩,⟨⟨⟨Z190,Z3997,Z190,Z190⟩,(R u21 Z1052 21),(R u101 Z1889 101),(R u121 Z2942 121)⟩,⟨⟨Z513,Z4087,Z513,Z513⟩,(R u121 Z1265 121),(R Z2138 u44 44),(R (R u127 Z3262 127) u128 128)⟩,⟨Z651,Z1496,Z2383,Z3649⟩,⟨Z796,Z1646,(R u60 (R u52 Z2649 52) 60),Z3904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3932,(R u65 Z63 65),(R u65 Z63 65)⟩,Z822,Z1735,(R u120 Z2791 120)⟩,⟨⟨(R Z347 u69 69),Z4034,(R Z347 u69 69),(R Z347 u69 69)⟩,(R u85 Z1112 85),(R u101 Z1937 101),(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨Z546,(R Z4116 u106 106),Z546,Z546⟩,(R Z1340 u92 92),Z2222,Z3359⟩,⟨Z718,Z1542,(R u127 Z2424 127),Z3718⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3952,(R u65 Z118 65),(R u65 Z118 65)⟩,Z926,(R Z1814 u115 115),(R u120 Z2901 120)⟩,⟨⟨(R u65 Z437 65),Z4053,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1171 85),(R u101 Z2000 101),(R u121 Z3138 121)⟩,⟨⟨(R Z587 u44 44),(R Z4141 u115 115),(R Z587 u44 44),(R Z587 u44 44)⟩,Z1393,(R u101 Z2313 101),Z3521⟩,⟨Z753,Z1580,Z2468,Z3789⟩⟩,⟨⟨⟨Z176,Z3973,Z176,Z176⟩,(R (R Z988 u81 81) u115 115),Z1859,(R u121 Z2930 121)⟩,⟨⟨Z480,(R Z4072 u115 115),Z480,Z480⟩,(R u120 Z1221 120),(R u120 Z2057 120),(R Z3206 u128 128)⟩,⟨(R Z614 u92 92),Z1447,Z2359,Z3612⟩,⟨Z784,Z1600,(R u52 Z2557 52),Z3878⟩⟩,⟨⟨⟨Z287,Z4006,Z287,Z287⟩,(R u85 Z1064 85),(R u101 Z1895 101),Z2946⟩,⟨⟨Z518,Z4091,Z518,Z518⟩,(R u121 Z1277 121),Z2142,Z3280⟩,⟨Z663,Z1513,Z2391,Z3661⟩,⟨Z806,(R Z1656 u128 128),(R u60 (R u52 Z2661 52) 60),Z3909⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
