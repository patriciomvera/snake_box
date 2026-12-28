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
private def s2080701 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 11745419399) (lf 14966972615) (lf 3506487)) (node (lf 87420906365063) (lf 12550856883) (lf 68725718556701) (lf 100065759117336)) (node (lf 118208171532435) (lf 106115557187765) (lf 827433) (lf 13087703092)) (node (lf 18144022437905) (lf 811075) (lf 8389615675) (lf 18144022437905))) (node (node (lf 13221601413) (lf 1925295) (lf 1728595) (lf 3375445)) (node (lf 10134659219) (lf 9002857884217955877012) (lf 15101321435) (lf 10469531676)) (node (lf 84122774184073) (lf 7084401006900703232156) (lf 139104127590573) (lf 125356540198966)) (node (lf 106113677910173) (lf 1630279) (lf 1139548161054703836) (lf 106113677910173))) (node (node (lf 13356032135) (lf 15906218125) (lf 12617996332616565440534) (lf 3482023)) (node (lf 46732801187861) (lf 3825655861) (lf 12986944728738600452128) (lf 117658348077086)) (node (lf 102815008792731) (lf 12953575583) (lf 679987) (lf 14362001475)) (node (lf 123708011454617) (lf 110514274869385) (lf 3195139) (lf 123708011454617))) (node (node (lf 110511187370117) (lf 106114751766697) (lf 123159866687688) (lf 9663963152)) (node (lf 47832447000599) (lf 12819341499) (lf 1876195) (lf 98967321215016)) (node (lf 8117288054694580748428) (lf 96718788228421268019740704) (lf 958549) (lf 14362001492)) (node (lf 125906229502117) (lf 1925339) (lf 3408153) (lf 125906229502117)))) (node (node (node (lf 1204359) (lf 3288670245) (lf 53331750363153) (lf 3326269)) (node (lf 96217938911367) (lf 33538930286613) (lf 139103322218701) (lf 109961363914776)) (node (lf 118209782210711) (lf 139100906021045) (lf 1007723) (lf 123157382692916)) (node (lf 53328528793617) (lf 1859779) (lf 16980598971) (lf 53328528793617))) (node (node (lf 7231862348606289805445) (lf 4094042157) (lf 14430134419) (lf 3490133)) (node (lf 10403111059) (lf 93696104730989123407855654) (lf 15101321423) (lf 117658213859356)) (node (lf 119307817394325) (lf 1564735) (lf 15839396016) (lf 13087801408)) (node (lf 123705863954585) (lf 118210990497927) (lf 1139544861982818492) (lf 123705863954585))) (node (node (lf 22541666230281) (lf 12819226791) (lf 103367511432038389123694614) (lf 3449251)) (node (lf 99516339626131) (lf 3825655849) (lf 123710025212121) (lf 11274616867)) (node (lf 102815008776339) (lf 105015642808479) (lf 2007251) (lf 15301640259)) (node (lf 319523) (lf 7969930299079227113608) (lf 3326211) (lf 319523))) (node (node (lf 110512261243017) (lf 12953460909) (lf 6376104027) (lf 9664225296)) (node (lf 47832446984199) (lf 16845889723) (lf 6778560549) (lf 13087604776)) (node (lf 1302559) (lf 106115691323553) (lf 8389566517) (lf 16912449620)) (node (lf 1026915284316102788) (lf 14027432133) (lf 3326235) (lf 1026915284316102788)))) (node (node (node (lf 1089541) (lf 92919873962120) (lf 123709085556937) (lf 3522881)) (node (lf 114910844690577) (lf 93091568007182266614972436) (lf 1135030266232520908) (lf 125354526933016)) (node (lf 7896026205551489900678) (lf 139101174472885) (lf 1941613) (lf 138550545711156)) (node (lf 53328528777241) (lf 55531042021381) (lf 2072701) (lf 53328528777241))) (node (node (lf 4764917767) (lf 12685025453) (lf 12544308438262509879364) (lf 3490135)) (node (lf 7748434236364146507923) (lf 105015642841239) (lf 14967070879) (lf 10603487262)) (node (lf 7969714099905612644488) (lf 106115691405495) (lf 1007733) (lf 123158187999296)) (node (lf 88521223381137) (lf 14430036103) (lf 1818814) (lf 88521223381137))) (node (node (lf 84122371432583) (lf 1450033) (lf 999917878962176150) (lf 3342715)) (node (lf 99516339626117) (lf 3825639465) (lf 123709890961617) (lf 1597475)) (node (lf 981886983818403986) (lf 7084410014100092207262) (lf 2056371) (lf 16912449603)) (node (lf 55528894341157) (lf 972891882211803272) (lf 3514795) (lf 55528894341157))) (node (node (lf 95118293082253) (lf 12953460881) (lf 14967070875) (lf 123154966773776)) (node (lf 118207768879251) (lf 1548349) (lf 1099004218327990436) (lf 123156577386536)) (node (lf 7010483411371519295630) (lf 106115624304800) (lf 16980549813) (lf 138552827412566)) (node (lf 100617059377319) (lf 15906480325) (lf 3309867) (lf 100617059377319)))) (node (node (node (lf 10000343173) (lf 1433773) (lf 15101206729) (lf 3457353)) (node (lf 7674638256168252833928) (lf 846776247694688404) (lf 1135030266232406172) (lf 92369446043676)) (node (lf 10330428896601853558792) (lf 103915996946589) (lf 15906676909) (lf 109963377180726)) (node (lf 53328528744465) (lf 125907571875973) (lf 114852675792889672658419772) (lf 53328528744465))) (node (node (lf 11208351879) (lf 11611185293) (lf 102762974726246480931749908) (lf 3408225)) (node (lf 46731190542357) (lf 100617260679318) (lf 8265145767599913156766) (lf 105563719991326)) (node (lf 972865490711117960) (lf 106115691372703) (lf 974931) (lf 13422362691)) (node (lf 123705863938193) (lf 40136939708425) (lf 70926889394241) (lf 123705863938193))) (node (node (lf 110512261111943) (lf 11879702697) (lf 123709622509769) (lf 3506557)) (node (lf 30238247673875) (lf 3825541145) (lf 1013431976714764448) (lf 15033172003)) (node (lf 85837127663781805736280084) (lf 96716463925156082222497824) (lf 1126034062429536434) (lf 123158724870216)) (node (lf 99517145063557) (lf 1794253) (lf 3490067) (lf 99517145063557))) (node (node (lf 918828892453732493) (lf 3691405331) (lf 1810525) (lf 86871619387416)) (node (lf 100615582834823) (lf 68723839311917) (lf 1851558) (lf 138549740404776)) (node (lf 1318945) (lf 1597507) (lf 7986667575) (lf 15301697636)) (node (lf 12282306727) (lf 15906480269) (lf 3506485) (lf 12282306727))))) (node (node (node (node (lf 1106053) (lf 12282290311) (lf 13893165199) (lf 3522871)) (node (lf 96216999387271) (lf 12282388627) (lf 139103322218715) (lf 105563317338136)) (node (lf 118209782145171) (lf 106115557187741) (lf 6778593321) (lf 109963242962996)) (node (lf 35736342749209) (lf 1614019) (lf 13946297033705294348346) (lf 35736342749209))) (node (node (lf 11074183301) (lf 1925307) (lf 5839167571) (lf 3391829)) (node (lf 10403094675) (lf 1098981675319459988) (lf 123710025162959) (lf 13087506460)) (node (lf 119307280507029) (lf 9298023808194401697964) (lf 9298226494919463764140) (lf 15772074038)) (node (lf 123705863954589) (lf 118211393167559) (lf 1139548161054703804) (lf 123705863954589))) (node (node (lf 1122313) (lf 8707709976289488437388) (lf 12618104422856248672278) (lf 3359091)) (node (lf 83417800140907063963435012) (lf 35737953558553) (lf 12987084341976450695200) (lf 123155906297886)) (node (lf 120407194837147) (lf 105015911309471) (lf 111830139851395718072385586) (lf 14362894422)) (node (lf 123708011454609) (lf 119311039013063) (lf 3227907) (lf 123708011454609))) (node (node (lf 110512261111941) (lf 97318390276241) (lf 123159866687640) (lf 92368640737296)) (node (lf 47830836371475) (lf 12685107355) (lf 1876069) (lf 100066832859176)) (node (lf 8117414157133615939732) (lf 96718788228420168508112928) (lf 958517) (lf 15033172052)) (node (lf 125905692565637) (lf 1053962173398220994) (lf 3473689) (lf 125905692565637)))) (node (node (node (lf 1597575) (lf 3825606697) (lf 123709085573321) (lf 3350935)) (node (lf 113810124955783) (lf 93089501971846011145191444) (lf 123709890863261) (lf 10201235480)) (node (lf 118209782145159) (lf 139100906021021) (lf 1941739) (lf 125356405981236)) (node (lf 53330676293663) (lf 1613893) (lf 2056411) (lf 53330676293663))) (node (node (lf 2617319431) (lf 7315267629) (lf 14698569875) (lf 3539285)) (node (lf 14161207443) (lf 93696104730989123407855638) (lf 123710025097375) (lf 123155772080156)) (node (lf 119307280490633) (lf 35738356244511) (lf 15839396016) (lf 109964048269376)) (node (lf 106113677910161) (lf 13490512007) (lf 2048222) (lf 106113677910161))) (node (node (lf 40133852274697) (lf 11745419407) (lf 122610110881991) (lf 3162491)) (node (lf 86321931657349) (lf 3825655833) (lf 123710025212113) (lf 12080021539)) (node (lf 837756402579759250) (lf 12819292335) (lf 2007219) (lf 15302418532)) (node (lf 417827) (lf 936859236700815496) (lf 3350935) (lf 417827))) (node (node (lf 7379382255801213173892) (lf 11879686289) (lf 6376087635) (lf 109960827043856)) (node (lf 84022336846697872777953286) (lf 12550824091) (lf 1099008066820260036) (lf 109962437656616)) (node (lf 86441664369572614550798358) (lf 106115557105825) (lf 7852564565) (lf 123159664394326)) (node (lf 1026919682362613892) (lf 14832771277) (lf 3522845) (lf 1026919682362613892)))) (node (node (node (lf 4630585349) (lf 96768366002312) (lf 14027432137) (lf 3547567)) (node (lf 7674566190327676371080) (lf 93091568025196665124454420) (lf 1008927827197264028) (lf 15771828248)) (node (lf 1253401) (lf 106115557073053) (lf 68726792429645) (lf 105565330604086)) (node (lf 53328528777233) (lf 97926681079912863791333380) (lf 70926889607261) (lf 53328528777233))) (node (node (lf 10134560903) (lf 11879686285) (lf 12544200348022960848916) (lf 3539287)) (node (lf 1220629) (lf 105015642742935) (lf 14967038159) (lf 92369580261406)) (node (lf 972865490711134356) (lf 106115691405471) (lf 958547) (lf 125357211287616)) (node (lf 106113677893785) (lf 7896134315035445444742) (lf 16779034814) (lf 106113677893785))) (node (node (lf 110510650499207) (lf 35737416622121) (lf 972895731106496662) (lf 3391869)) (node (lf 810733705035423876) (lf 3825639449) (lf 123709890896033) (lf 13422362659)) (node (lf 981886983952621714) (lf 1581121) (lf 1859795) (lf 16913031292)) (node (lf 99517413531813) (lf 745539) (lf 3547567) (lf 99517413531813))) (node (node (lf 112710479126669) (lf 7084346957107568115856) (lf 14698569883) (lf 125353990062096)) (node (lf 87421443301511) (lf 68723839311931) (lf 9003074083391570215076) (lf 125355600674856)) (node (lf 8191075032088930599054) (lf 869299194305052832) (lf 16443547829) (lf 125359358771296)) (node (lf 96218610196615) (lf 13758931085) (lf 3375413) (lf 96218610196615)))) (node (node (node (lf 11074084997) (lf 1532077) (lf 14027399313) (lf 3244363)) (node (lf 1204243) (lf 1098981675319574692) (lf 1826911) (lf 98966515908636)) (node (lf 10330428900450345598984) (lf 139100905971885) (lf 16980484301) (lf 12214501430)) (node (lf 53330676293657) (lf 125907840311429) (lf 114852675792889672658288700) (lf 53330676293657))) (node (node (lf 13355835527) (lf 15906218149) (lf 12544308438262509764628) (lf 3490145)) (node (lf 46730922074117) (lf 104465886920854) (lf 1843297) (lf 10603749406)) (node (lf 1269787) (lf 12953575607) (lf 974899) (lf 13423370312)) (node (lf 123708011454621) (lf 5436416069) (lf 8657838145) (lf 123708011454621))) (node (node (lf 84122371432581) (lf 106114751783057) (lf 123709622509721) (lf 3539325)) (node (lf 17044108140551) (lf 94298575369917379513745432) (lf 1013431976714698912) (lf 15301640227)) (node (lf 103914654638235) (lf 96718788228421268288241712) (lf 2007157) (lf 125357748158536)) (node (lf 125906229469349) (lf 1925325) (lf 3178773) (lf 125906229469349))) (node (node (lf 918828892453707908) (lf 12282405043) (lf 68725987057749) (lf 10200834072)) (node (lf 118207768879239) (lf 68723839311901) (lf 15168225446) (lf 100067638165556)) (node (lf 18144022470681) (lf 565315) (lf 1056825) (lf 15772450916)) (node (lf 11342766215) (lf 6375989319) (lf 3522869) (lf 11342766215))))) (node (node (node (node (lf 1204357) (lf 819750800968704134) (lf 14966972559) (lf 3211577)) (node (lf 96217938927759) (lf 12550824083) (lf 123709890977949) (lf 10201096216)) (node (lf 100615985488007) (lf 139101174472891) (lf 598057) (lf 12080283700)) (node (lf 53328528793625) (lf 1630403) (lf 2072827) (lf 53328528793625))) (node (node (lf 13221666949) (lf 128655344124076) (lf 6107603027) (lf 3424597)) (node (lf 12013707411) (lf 1499191) (lf 15101321431) (lf 109961632350236)) (node (lf 88520954929289) (lf 9298023808194401632412) (lf 1933520) (lf 138550679928886)) (node (lf 88521357598865) (lf 13893181639) (lf 1139548161054572732) (lf 88521357598865))) (node (node (lf 22541666164743) (lf 11879702695) (lf 12618104419007622332438) (lf 3391859)) (node (lf 86321931657363) (lf 4362543159) (lf 12987084341976450596896) (lf 125354929586206)) (node (lf 102814874558611) (lf 12819325111) (lf 2056437) (lf 15033172035)) (node (lf 8265006124671624773776) (lf 119310502125705) (lf 3252619) (lf 8265006124671624773776))) (node (node (lf 92919001391241) (lf 11879686313) (lf 119311374549144) (lf 100065222246416)) (node (lf 47830836371463) (lf 16845873339) (lf 7315693637) (lf 105564391079976)) (node (lf 8117414155484147122316) (lf 106115691421873) (lf 8389566565) (lf 15301640276)) (node (lf 125906229436549) (lf 6241755205) (lf 3490073) (lf 125906229436549)))) (node (node (node (lf 1597587) (lf 97318121824421) (lf 14027448521) (lf 3375425)) (node (lf 927837190414786694) (lf 93091568025198314593337380) (lf 139103322218653) (lf 117657945423896)) (node (lf 7895918115861830975622) (lf 106115557138605) (lf 1925347) (lf 12080472116)) (node (lf 18143888220177) (lf 55531042054213) (lf 2056379) (lf 18143888220177))) (node (node (lf 4764803079) (lf 4094009381) (lf 981902380672499858) (lf 3359063)) (node (lf 12013756563) (lf 93696104703966975552176150) (lf 15101321375) (lf 125354795368476)) (node (lf 119307817394313) (lf 35738356211743) (lf 1704112) (lf 12885590080)) (node (lf 123705863954577) (lf 14430101703) (lf 2048190) (lf 123705863954577))) (node (node (lf 40134926082057) (lf 12819226767) (lf 122609976533143) (lf 3187075)) (node (lf 99516339658901) (lf 35737953542169) (lf 123710025179345) (lf 12214255651)) (node (lf 981871590655615122) (lf 12819292319) (lf 2056419) (lf 1925187)) (node (lf 811043) (lf 972888033719779464) (lf 3416479) (lf 811043))) (node (node (lf 7379454313395251101828) (lf 12953460905) (lf 14967087323) (lf 9664364560)) (node (lf 87421443301523) (lf 16845856923) (lf 1099008066820260004) (lf 11274977320)) (node (lf 86441664369572614550798350) (lf 869299194305052832) (lf 7852433461) (lf 125358687682646)) (node (lf 1026919682631049348) (lf 15906513101) (lf 3522847) (lf 1026919682631049348)))) (node (node (node (lf 4630683653) (lf 96768365985928) (lf 15101206733) (lf 3178821)) (node (lf 7674638256168252850316) (lf 93091568025198314593222676) (lf 1135030266232520860) (lf 138548666662936)) (node (lf 10330320810210796666888) (lf 139101174472877) (lf 16980484325) (lf 12214362166)) (node (lf 53330676293661) (lf 125907840344261) (lf 70926889607229) (lf 53330676293661))) (node (node (lf 11208302727) (lf 15906250925) (lf 12544308438262509879316) (lf 3318163)) (node (lf 46730922074131) (lf 104465887019174) (lf 14967038111) (lf 98966650126366)) (node (lf 972861642219094152) (lf 12953575611) (lf 958515) (lf 15772155968)) (node (lf 123705863938201) (lf 1646665) (lf 8658067553) (lf 123705863938201))) (node (node (lf 92919001325703) (lf 35737416572945) (lf 999917878962077846) (lf 3416479)) (node (lf 1237015) (lf 4362543145) (lf 1013431976714764496) (lf 688163)) (node (lf 1286173) (lf 70922862583869) (lf 1859763) (lf 13422461000)) (node (lf 95119098552453) (lf 12175328519692063703106) (lf 3383707) (lf 95119098552453))) (node (node (lf 112710479093893) (lf 1466419) (lf 16846119067) (lf 138548129792016)) (node (lf 100615985504407) (lf 35738221977629) (lf 1099008066820014244) (lf 11275165736)) (node (lf 8191210140627843104918) (lf 106115624206496) (lf 974935) (lf 15772418144)) (node (lf 11745435815) (lf 15906611405) (lf 3391797) (lf 11745435815)))) (node (node (node (lf 13221568645) (lf 1925293) (lf 15101206673) (lf 3293515)) (node (lf 1543675923) (lf 1098981675319574676) (lf 53332690001951) (lf 100066027552796)) (node (lf 10330428900450345582600) (lf 139100905971869) (lf 16980484269) (lf 117659958689846)) (node (lf 53330676293649) (lf 918844288368394372) (lf 114852675792889672121417788) (lf 53330676293649))) (node (node (lf 11208417415) (lf 12684992653) (lf 1761367) (lf 3514795)) (node (lf 46732801155093) (lf 35737953558581) (lf 70925010329693) (lf 13087522846)) (node (lf 10404369013426501156891) (lf 106115691307167) (lf 1007699) (lf 688195)) (node (lf 106113677861009) (lf 12101424440460528091144) (lf 3162371) (lf 106113677861009))) (node (node (lf 110510650499205) (lf 12953460911) (lf 119311441666201) (lf 3383707)) (node (lf 30238650343447) (lf 8254890043) (lf 1013431976446263456) (lf 1925155)) (node (lf 121506572230805) (lf 96718788228421268288241696) (lf 1024117) (lf 15772221512)) (node (lf 125905424130181) (lf 1794255) (lf 3211543) (lf 125905424130181))) (node (node (lf 25840603766799) (lf 12550840499) (lf 53332555767837) (lf 92369177608216)) (node (lf 118209782161559) (lf 68723570810909) (lf 1622182) (lf 105565196386356)) (node (lf 35736342749213) (lf 581699) (lf 70376663973944) (lf 138553766936676)) (node (lf 100617059360903) (lf 14027448519) (lf 3359031) (lf 100617059360903))))) (node (node (node (node (lf 1597573) (lf 1384489) (lf 1712209) (lf 3178813)) (node (lf 113810124972175) (lf 1482805) (lf 139103053766813) (lf 13087473688)) (node (lf 118208171532423) (lf 103916399665309) (lf 876643) (lf 117659824472116)) (node (lf 35736342749201) (lf 1728707) (lf 16980599003) (lf 35736342749201))) (node (node (lf 13221798021) (lf 1417261) (lf 14698602707) (lf 3473749)) (node (lf 14161191059) (lf 93694038668630720082395158) (lf 123710025162911) (lf 10469670940)) (node (lf 88520954912905) (lf 9298010295745849426076) (lf 1933488) (lf 12885450816)) (node (lf 106113677910169) (lf 14430052551) (lf 1139548160517701820) (lf 106113677910169))) (node (node (lf 22541666164741) (lf 12819243183) (lf 12618104422856248573974) (lf 3252619)) (node (lf 99516071190675) (lf 31339772715033) (lf 12987084341976316379168) (lf 138549069316126)) (node (lf 120407060603027) (lf 12819325087) (lf 2007267) (lf 15033983072)) (node (lf 303139) (lf 972891882211819716) (lf 3293443) (lf 303139))) (node (node (lf 110511187435657) (lf 106114751766673) (lf 123159866572952) (lf 105562780467216)) (node (lf 47832447049751) (lf 12819325083) (lf 7315693605) (lf 11274838056)) (node (lf 8117414157133615890572) (lf 106115691421857) (lf 8389566549) (lf 1925204)) (node (lf 810742502202318980) (lf 7315497029) (lf 3522841) (lf 810742502202318980)))) (node (node (node (lf 106662426886276) (lf 96768366002340) (lf 15101206735) (lf 3408193)) (node (lf 927837191354310790) (lf 93091568025198314593337364) (lf 139103053652125) (lf 123155503644696)) (node (lf 7896026205551489900690) (lf 106115557138589) (lf 2056427) (lf 15772057652)) (node (lf 35736342732825) (lf 55531042086981) (lf 16846119099) (lf 35736342732825))) (node (node (lf 1543626759) (lf 11879686309) (lf 51132995510293) (lf 3408215)) (node (lf 14161240211) (lf 93696104730989123407757334) (lf 14967070935) (lf 138548935098396)) (node (lf 720660063086346376) (lf 35738356146207) (lf 15839396016) (lf 117660629778496)) (node (lf 123708011454623) (lf 118211393151111) (lf 16779034814) (lf 123708011454623))) (node (node (lf 79791760605864921497911300) (lf 855780697969049742) (lf 999917878962176198) (lf 3219847)) (node (lf 99516071190661) (lf 4362543157) (lf 123710025179297) (lf 12885426211)) (node (lf 981886983952629915) (lf 12819226783) (lf 2056403) (lf 1925315)) (node (lf 1351717) (lf 972891882211819656) (lf 3449251) (lf 1351717))) (node (node (lf 86321394720901) (lf 11879653521) (lf 14832853147) (lf 117657408552976)) (node (lf 100615582834835) (lf 9224227824150620029082) (lf 1062975421309026468) (lf 117659019165736)) (node (lf 88521357615255) (lf 106115624304816) (lf 16980549861) (lf 15772336214)) (node (lf 1368103) (lf 14832738501) (lf 3244331) (lf 1368103)))) (node (node (node (lf 9463472261) (lf 10994736881380318609442) (lf 14027432081) (lf 3227973)) (node (lf 7674638256168252850312) (lf 103915996881045) (lf 1135028616763637916) (lf 10469269532)) (node (lf 10330428900450345598996) (lf 139101174472861) (lf 15906676941) (lf 13087719478)) (node (lf 35736342700049) (lf 112713432342661) (lf 114852675792889672658419804) (lf 35736342700049))) (node (node (lf 13355786375) (lf 12684992677) (lf 12544308434414017740820) (lf 3375457)) (node (lf 29139004497941) (lf 104465887019158) (lf 14966972575) (lf 100066161770526)) (node (lf 972865490711134344) (lf 106115691372719) (lf 1007735) (lf 138551351017536)) (node (lf 106113677893777) (lf 4899528773) (lf 8658067521) (lf 106113677893777))) (node (node (lf 110511187370119) (lf 106114751783081) (lf 999917328870719638) (lf 3441021)) (node (lf 17044108140563) (lf 4362543129) (lf 8302034753247350751392) (lf 14362001443)) (node (lf 33537319477269) (lf 35738222010401) (lf 1728691) (lf 117661166649416)) (node (lf 125905692598437) (lf 1679555) (lf 3326217) (lf 125905692598437))) (node (node (lf 918828891648401540) (lf 3691421747) (lf 9224371956933029675162) (lf 85772107743256)) (node (lf 118208171548823) (lf 68723839311925) (lf 1851590) (lf 15771959336)) (node (lf 8191210140627843072142) (lf 106115489988768) (lf 974903) (lf 138553498501216)) (node (lf 100616656707719) (lf 14832738445) (lf 3424565) (lf 100616656707719)))) (node (node (node (lf 11074117765) (lf 1532079) (lf 8265082710607389065360) (lf 3342667)) (node (lf 82814444134824463330082835) (lf 1098977826827436180) (lf 123710025195735) (lf 105563585773596)) (node (lf 88520954929301) (lf 139100905906333) (lf 15906480301) (lf 123157516910646)) (node (lf 88521357631641) (lf 1026932878448541828) (lf 114852675792886373586534460) (lf 88521357631641))) (node (node (lf 13355901063) (lf 15906349229) (lf 12618104422856248672326) (lf 3539297)) (node (lf 46731190509573) (lf 31339772813337) (lf 12987084341976450695248) (lf 109961766567966)) (node (lf 87421711769747) (lf 12953575599) (lf 1007667) (lf 1597524)) (node (lf 123705863905425) (lf 114912455614661) (lf 3187075) (lf 123705863905425))) (node (node (lf 92919001325701) (lf 11879702673) (lf 123709622395033) (lf 86871082516496)) (node (lf 47830836387863) (lf 4228341787) (lf 1013430876934635680) (lf 16912449571)) (node (lf 6936696433977169445004) (lf 96718788228421268288176160) (lf 958565) (lf 138551887888456)) (node (lf 99517413499013) (lf 1925327) (lf 3375385) (lf 99517413499013))) (node (node (lf 43432789811215) (lf 12148170899) (lf 68725987057693) (lf 98966247473176)) (node (lf 100615985488019) (lf 95509714830349899919622172) (lf 827465) (lf 12080144436)) (node (lf 53328528793629) (lf 680003) (lf 2056315) (lf 16913358972)) (node (lf 12282355879) (lf 14966989007) (lf 3408183) (lf 12282355879))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd722c1c5090b05 0x5f60be8781865a 0x1e0e16a82c50dc5 0x1e16028805b001d) (w 0xa6614c854b0545 0xa623c3c27b056d 0x110a3c4c0d103b2 0x8e40af478b8846)) (q (w 0x14f4218478d846e 0xcfc112478f8b2e 0x1840074791866a 0x14e4220479380ae) (w 0xfcc03b4441888e 0x1e562b9839e888f 0x169e2d485450b4d 0x9dc2b680bd051d))) (q (q (w 0x1e5e187829c8b53 0x18b23ccc4b3089d 0x19742fe479b8cba 0xaac3cec5df0bfb) (w 0x1e7e05e8277022e 0x18e43d0c6550ca5 0x1e9626185970f47 0x13be277854709e9)) (q (w 0x45a27ac55509f1 0x153c2d547a781c2 0x59c17181528f53 0x1e6c2ef47ab82c2) (w 0x14ec2a084428f5b 0x1ec613b82aa8f5f 0x16142d047b381ce 0x1ede21184348f6b)))) (q (q (q (w 0x1ee606380cf001d 0x15e43ddc0e70889 0x14543b247bd8846 0xcf411247bf8ed2) (w 0x69c09b43338666 0x1f062c285a4867b 0x1f0e316865d0c41 0x1b0a3e2c6550c1d)) (q (w 0x1f1e09b81c1034e 0x1f023e4c41909a9 0x1f3618887cb8ae2 0x10da32ec65d0c6d) (w 0x158421f87cf8f86 0x190c2a147d18846 0x19242fb45d58baa 0x1d6422e876a8c87))) (q (q (w 0x116c22f87568fa7 0x1f1c39847d38fa6 0x7040d486b88f8f 0x17ca3e3c1370f8e) (w 0x1f5e15487d58bfa 0x16143ecc33b0b59 0x1f761a682ba8fb7 0x188a3efc34d056d)) (q (w 0x1f8e31c87e18caa 0xa42316c65d0c59 0x18b421f465d8582 0x1f9e0fc84fa8fcb) (w 0x114a31dc63d0c75 0x192431247e9874e 0x1fae25384508c93 0x1fb6395845f0e61))))) (q (q (q (q (w 0x8923f7c5850b45 0x1fc60e981db0ef6 0x1f423f9c3a908a9 0x12943f947d18aea) (w 0x1fde20c83ce8feb 0x5c221cc5610871 0x98411247f9833e 0x1ff613683768ff7)) (q (w 0x137a0b9c19f02e5 0x9dc32e47ff8832 0xa5429a828a8cbb 0xa5628a85a68517) (w 0x187229ac3110b4d 0x85c1ea85f10c6a 0x20060fb82b88c3b 0xdba401c79106e9))) (q (q (w 0xea4007480584da 0x202628a8526900f 0x1692405c55f0af9 0x14cc21d480d8622) (w 0xd041ba44338866 0x1f5c32e443b834e 0x14ce13b85770582 0x19762bb82c10af9)) (q (w 0xdc23ebc34102ed 0x15c42d2480f8676 0xca41b04811863a 0x20562b1865c9027) (w 0x205e1e683e9079d 0x17d240cc22f0449 0x146c2d345f58caa 0x18f42fc481b891e)))) (q (q (q (w 0xa0c007481d8c52 0x20860fc84fc903f 0x208e2b182cf0af9 0x892412c31d0539) (w 0x18f43144827868a 0x1c240e086fc9053 0x201e1c288069057 0x20b63b581c10e5d)) (q (w 0x76c417c26d0429 0x6d40d987309063 0x20d62b0857c9067 0x20d241bc2350449) (w 0x17c410b48398aea 0x6a425684dc8be3 0x20f623784d89077 0x204241fc1fb0425))) (q (q (w 0xfc42924841891a 0xeac40f82b89087 0xfbc1f1481f83f2 0x137426f840108da) (w 0x9840e98214908b 0x21261368374908f 0x1f5e0d784ad0fad 0x212e0d980cd0271)) (q (w 0x149a35ec6bd001d 0x2092426c2150476 0x3a427c27b0ae2 0x84a428c0f901de) (w 0xc5c1bb485384da 0xe943ab48558366 0x190c32b4857875a 0x4c242cc59b0c87)))))) (q (q (q (q (q (w 0x1f14329485b80ce 0x190e321828c8f8b 0x18ca42ec0cb0271 0x217e30184490ba6) (w 0xa322c7c58f0ab1 0xbf423f885990b2 0x150414748618ad2 0x21960c5867890c7)) (q (w 0x170a433c5850b55 0x21a600085ef0c8e 0x21ae184831b0449 0x194c2cd486d853a) (w 0x1e8c2cd486f8b9a 0x186a439c4c710e3 0x9dc154461b8c8e 0xc7c1124647857a))) (q (q (w 0x172c2e448758616 0x172e31e86308b93 0x10d2318c2810449 0x21de2b6847d0182) (w 0xdc23d1c7a3098d 0x1f9426148798662 0x108c2bc843e8fcb 0xff428f83e290f7)) (q (w 0x21f61c2852d0a4e 0x1492438c8710985 0x1eca43fc52d046a 0x21fc29147b38af2) (w 0x163411248818a4a 0x16663e285989107 0x179a3e2c0b302c9 0x2e434d45e78ba6)))) (q (q (q (w 0x221e3248656910b 0x18a42cd853d0869 0x17e42e785d10cae 0x170c00045d18bee) (w 0x159c2e845c38b8a 0x173c31284348b8b 0x166c14786570a82 0x148a2e7c5670b8a)) (q (w 0x1746293852d07da 0x46a2fbc14102e9 0x109c2c746258092 0x222617b85ce8c53) (w 0x222e0ff8631056d 0x2222446c27b0535 0x180a444c0bd059a 0x9fc00746038ba6))) (q (q (w 0x22460fa8224911f 0x2f415f82770521 0x174e2e985fa9127 0x22322fdc869042d) (w 0x1714147486983c2 0xb3417b853f112b 0xb3605e85671112 0x85a444c5671129)) (q (w 0x221c21a42178bde 0x14dc29c85970bdf 0x7e438c48978ace 0xc0411248998dd6) (w 0xc6418382249137 0xc6639a869f060f 0x194c218853d0b35 0xa722e6c5cd0c46))))) (q (q (q (q (w 0x2f41484623846e 0x190430c46538ada 0x190605e88848c33 0x10dc442c7e10bc1) (w 0x244fc11d113b 0x11122dec5bf0b7a 0x15e407087a70f5a 0x11f426145bf8846)) (q (w 0x220e28788829143 0x228e21a8885022d 0x194a452c8850869 0x16ca329c1c70396) (w 0x10c2453c58b0962 0x16142d648a98716 0xabc29d82a69157 0xabe23e869c854f))) (q (q (w 0x21b2456c0df0d6d 0x16ca436c20504f6 0x7e437248af868e 0x62c35948b18e26) (w 0x22d603280969167 0x15a417e80c11129 0x22de2e28292912b 0x15a417e817f10e1)) (q (w 0xc8e17183229173 0x163410283450b65 0x163445748bb843e 0x236125808c917b) (w 0x226a45fc0690271 0x8dc192489b861a 0x22d613788b49183 0x2252461c3fd09ad)))) (q (q (q (w 0xfb429348958902 0x8bc14d48c58a5a 0x8d42d18551118f 0x232e24084349193) (w 0x23361bb822f0531 0x233e19d84a50b5d 0x23463c587c30869 0x234e18183130449)) (q (w 0x54a46ac49b0b5d 0x8cc0af8167090a 0x452119c1bb06ee 0x17bc2cd4115914a) (w 0x9f40f4829a8bdf 0x10415c48a58436 0x138427c48d7807e 0x4e400d829e91b3))) (q (q (w 0x9741ba48db819e 0xddc19b88d291bb 0x234c43c48df86ea 0x237c134825d044a) (w 0x122420884de91bf 0xddc134833291c3 0x128c26e48e386e2 0x18442e48e5881e)) (q (w 0xd400c806c90bb 0x239e09b81330572 0x23a609b80190265 0xa7c14e82e11181) (w 0x4cc06387849183 0xdd23c2c1bf026e 0xc3444d8333048a 0xddc133833291d7))))))) (q (q (q (q (q (q (w 0x21412748ed86e2 0x226c475833304b6 0x892042c8ed061a 0xddc198833704d2) (w 0x7fc15a424f86e2 0x9ec349889b066e 0xb4433f82c90d02 0x23b6198822491d7)) (q (w 0xad2477c14105dd 0x23ce13d88f18676 0xb4433f82c90d02 0xb2419d868091eb) (w 0x6400d829891ef 0x15cc280869091f3 0x1e1a47dc2d10cfe 0x1e1a47ec00f0142))) (q (q (w 0xa7401188fd007a 0x23d447b88fb111a 0x19fc340827b11d6 0x1a1c34182d10592) (w 0x7041b848eb85b2 0x15742b0876891eb 0x23ee44185ac91ef 0xc340e08375048a)) (q (w 0xf410248f591ea 0x168a47ec2490566 0x141438c48ff8a2a 0xd409b845f1203) (w 0x23f412481c1040a 0x23d4164833b040e 0xb2439148f391e6 0x2066123881891eb)))) (q (q (q (w 0x240e22f82c91201 0xa8a482c03709f5 0x241e1868377045e 0xa74151827d1031) (w 0x2240bb42a386ee 0x240e47989029213 0x89417488ff1149 0xddc06782471192)) (q (w 0x1c9418883710546 0x23d410382c90382 0x243616487249217 0x223e14e88f9111d) (w 0xc3c066884b0066 0x10c44438596921f 0x11b41f784969223 0x106426e84df0792))) (q (q (w 0x151c2aa829a8793 0x151c2aa829e9227 0x245e1f684de922b 0x7448cc91509e1) (w 0x14b248dc5730036 0xfe403d491d8832 0x1b420e80950a56 0x9741ba824d123a)) (q (w 0x17262e48000812b 0x240248fc5010e41 0x4e43dc803f0792 0x16440e081371096) (w 0x25444d43c98e2e 0xcc487891b111e 0x7041038133120e 0x247c2b983c90e2e))))) (q (q (q (q (w 0x223e12e889a812b 0x25406387931201 0xb2448187170792 0x15c4486409591ea) (w 0x25647980951216 0xae21e4c5450fb1 0x20404b47d98406 0x23d617285ac91e7)) (q (w 0xd2c4134901868a 0x15cc0f2829e904f 0x16141a585ac9207 0x1e1c12482b8920f) (w 0x1404399490b84f6 0x21443dc8903121b 0x1c4c13d872901f2 0x214604a82d50592))) (q (q (w 0x243e20c83ab079d 0xa7a48dc5050e56 0x246c3dc46238c46 0x9ec3948623024e) (w 0x1ee639a8787104e 0x243248dc4a508a1 0xb2438987b90ae6 0x1ee6428809505aa)) (q (w 0x4dc063879311cd 0x21443c287b90266 0xb24394871304f6 0x1e1604a820705aa) (w 0x1c4a172c2e50ab1 0x18423c9c2d50592 0x209c3c346118c26 0x1fbc091823b0f73)))) (q (q (q (w 0x241c435829d0536 0x1fb2428c27b0ae2 0x2543c284bb0a0a 0xcec3c3409585aa) (w 0x239e44d836e8f0b 0x21aa04ac09511d5 0x2408748eb920e 0xccc1ba410f8222)) (q (w 0xb5404a4111835e 0x157421188ca812b 0x145c1ca84ea920f 0x97448082249243) (w 0xc1411249018462 0x24041ba4923862a 0x12ec41586fd0676 0x254168870f05aa))) (q (q (w 0x20ac40786fc9203 0x25416882d50976 0x304465480f9202 0x87c193482b8ada) (w 0x15442d643278432 0x249627084f69203 0x17b2468c42311a1 0x3d409945ed8c26)) (q (w 0xb4416486fa924f 0x203e04a880f1253 0x203c16882d90cfd 0xbec34e4095812a) (w 0xca42d7480f8e4a 0x24ae29f857f0556 0xe4c1ea861b0c2d 0x9ec07a87de8c2f)))))) (q (q (q (q (q (w 0xc3413483768c37 0x220c4578224925b 0x154428585a2915f 0xc441b8829d0546) (w 0x7c11c81e88547 0x860108446925f 0x10b21d9c3850765 0xe0c1cf442d870e)) (q (w 0x111e1c18794873f 0x148a1cec3830739 0x3343cb45238a16 0xe4e1bd83928f2b) (w 0x1fd22d4c2bf0b51 0x16441f479788b2 0x224e2b688928feb 0x232a299c5630a65))) (q (q (w 0xc6c46448cb8ace 0x2136132884c9193 0x21f2422c3831089 0xafc3cf487d843a) (w 0x207e1c2881e8f3f 0x21b245cc47f1171 0x6ac042486d8ae2 0x24ae29b892a810b)) (q (w 0x2119c21b0465 0x170400045c78b8e 0x27e2ec809e8003 0x150a1eac61f07a9) (w 0x19442c145438c8a 0x160e32585828b83 0x17922a1c6550a85 0x18f404f45d98c7a)))) (q (q (q (w 0x179630985ea813f 0x22c1c64d0b05 0x18d42e340018c9e 0x17a630585e88b8f) (w 0x18222ebc60b0bad 0x1d3c00745eb8c16 0xe1e1c3800e8c13 0x3a1c1c383001d)) (q (w 0xde4007460b8da2 0xe161c2800e86f3 0x3a1c4c389001d 0x1ba400743d787ae) (w 0x187e3a5800e8c27 0x3a31ac73b001d 0x1ca4007463d8e7e 0x192e3a9800e8c8b))) (q (q (w 0x3a326c743001d 0x1a1c007464f8e2e 0x19563a3800e8ca3 0x3a343c701001d) (w 0x341f1400f8d46 0x1e00383e2801b 0x2322005c00b07c5 0x222c15d43e38ae2)) (q (w 0x1b461b288aa8d47 0x243a119c3130465 0x14043ad46e980ae 0x6c0f447018a0a) (w 0xf4238bc29f0c46 0x3bc1c147298732 0x39c155473b81f2 0x180c155473f865a))))) (q (q (q (q (w 0x162413283208e87 0x14542d385a10a5e 0x146419247478ade 0xa6414f84ed04fa) (w 0x1d2e0ed8573122a 0x145c3a7c4150a49 0x1284254800a8ea7 0x84411781ec8eb7)) (q (w 0xa7a0f6c1fb0fea 0xada445c1db04fe 0x15142d648c9904e 0x15842af8764921f) (w 0xb1416786fa9263 0x1cec1c283cc9267 0xa7a39dc0ef01f2 0x24d62b8827b03b2))) (q (q (w 0x24de36284ff0d7d 0x18d414188990571 0x1c6244cc2a509fe 0x1d5249cc72109fe) (w 0x1e2a49dc76509fe 0x157c3be493d8aea 0x103c26a493f8aba 0x158c38549418952)) (q (w 0x13fc38549438abe 0x13fc3af49458e06 0xd1440c49478efa 0x13d41098211056a) (w 0x3bc309494983f2 0x16dc2be494b81f2 0x3e40778686929b 0x14640fa8882929f)))) (q (q (q (w 0x138429385ad09f2 0x254e0fc84f892a3 0xcfc1ba495589c2 0x1b4649186d112af) (w 0xdc412d826711d9 0xcdc1ba48ed86ee 0x23b6476892304b6 0xa6a368c6d106e1)) (q (w 0x229413e80238046 0xf8c1238225114b 0x2566151837706e2 0x24be14c892f02cd) (w 0x2222442c8850865 0x16ba2e7c5cf0a7e 0x15c44ac48898b0a 0x229414e49598622))) (q (q (w 0x96c11248a584fa 0x153c229495b84ce 0x23be13e88ee92bb 0x2c24afc3f50925) (w 0x4fc13f84290202 0x9e415541018192 0x12d444440d981b2 0xcec1a086b692c3)) (q (w 0x2d406b811692c7 0x150429c82aa816b 0x177c3f085fd086a 0x35e06e81170bc2) (w 0x1ea2f0c5410555 0x46a03dc3f304ce 0x34322426781ba 0x2621f9c0070016)))))))) (q (q (q (q (q (q (q (w 0x23ca02ec06f00ba 0xd041b9405380a6 0x259623c87c091e7 0x11602280db0235) (w 0x166a06dc1070fe5 0xdec21845818b02 0x14743f7496786fe 0xa724b5c79112d3)) (q (w 0xd34444496d84f6 0x8a6114859e92df 0x23ca2c0c2f30b01 0x2ec08e41a18342) (w 0xc3c3574047808e 0x16d43b440bb8622 0xa842a885a492e3 0xe9c27b49738ae2))) (q (q (w 0x25de013838292eb 0xbce179832b06b9 0x1c006800b0c3d 0x8a6115822892f3) (w 0x1cda115c73507e5 0x13f21f9c5bb0b6a 0x374156497b874e 0x25fe2dd872c92fb)) (q (w 0x26062b8831b12d1 0x16c24c1c00d0709 0x14c30f49858682 0x115a029c41b00ba) (w 0x14b202ec5b311fa 0x954339841b04a2 0x14043808733130f 0xcbc17c85fa9313)))) (q (q (q (w 0xbcc0238045016a 0x18442f3836106c6 0x17ee23d84c30c7e 0x1f2c455824910d5) (w 0x12d436285fb0efa 0x15342a9805d0936 0x1dec10384fd09ee 0x26243a486db0ef2)) (q (w 0x16ec38083a70eca 0x261a2fdc5010e66 0x16b23bcc7010a02 0x18441b089878652) (w 0x17424d84c30c7e 0x13f427b854d0aa6 0x17ec23c8779040e 0x14041d387330b76))) (q (q (w 0x2c10245fb8e02 0x8ec02e888d095e 0x154c2068219061a 0x23142e8854d0a8e) (w 0x1f3429384f70a5a 0x16b23bcc3a709fa 0x13dc134854d0f22 0x1dec10383a70ef2)) (q (w 0x260446284908ef3 0x16ac3c8846d04d2 0x1de427b854d0b5a 0xe9c3bd84bb0bf6) (w 0x14a2fdc7010a02 0x1b14339810104e2 0x6140cc86ad0e66 0x17ec0bc81910336))))) (q (q (q (q (w 0x13e2029c7010a02 0x14043b6410183fe 0x1932029c0530bf7 0x1dbc00680070016) (w 0x115c2a984f68ef3 0x15342d94989874e 0x262427b88fd1317 0x10c24c6c3a709fa)) (q (w 0x1e442d84425884a 0x26463c888fa931f 0xdca4c9c26904ba 0x23120d5c2710356) (w 0xe9c1e749959326 0x26662c485a2932f 0x1e8421884e50b2d 0x14742d145978fc2))) (q (q (w 0x170a4cdc22510d6 0x11602280b5008e 0xd72023c00b12ed 0x1e7415340b58b32) (w 0x12d435d45998236 0x1e7623d84c28b87 0x8924cec47f0985 0x16aa4cfc26904ba)) (q (w 0x26043c849a18a1e 0x26962a8829e9347 0x1c924d3c99f06dd 0xea44c149a988f6) (w 0xe5c1e849838746 0x26ae1d38454872f 0x26b640b839f0799 0xf1a4d7c7e30865)))) (q (q (q (w 0xf1a4d8c3cf003a 0x1f8c21a49b3873e 0x8c14e47e38986 0x11f4408869c8047) (w 0xd3c2d649b588f2 0x229645289a6936f 0x8924dcc9670e79 0x14a445e826504b2)) (q (w 0x144c1c7878e9377 0xe3e3d087e10aca 0x144e0f8834b0569 0x167a3c7c1f10569) (w 0x11fc35349bd8a22 0xe9c41046a788f6 0x2706257844e937f 0x15f429b85390b2d))) (q (q (w 0x18e24e1c60f0b2f 0x158446845978b2e 0x100422683b2938b 0x2a40a9444d807e) (w 0x12641ec8494938f 0x126624e86b287b3 0x13724e4c1951141 0x1b8a4e5c4ab0816)) (q (w 0x256437082c10676 0x15c30949cd8dee 0x4cc09b80c7139f 0x15c446d894b13a3) (w 0xb3c3c186e104f6 0x145417485a293a7 0xddc12383e3044a 0xba62b786f70622)))))) (q (q (q (q (q (w 0x8bc2d1854d09d9 0x248c11283770a42 0xb0437183370662 0x27342b782e90dc2) (w 0x117c37b89d30dca 0x4dc06289ce87c7 0x148642e894b0266 0xb3c371833b0dc9)) (q (w 0x33c09c485d8582 0x273e4e889cd80c2 0xf344d6844709d9 0xddc11a822f1226) (w 0x1e4426e830d0822 0xfc37788d10936 0x1a64309848101f6 0x1bb406680c70242))) (q (q (w 0x3542ae86f70166 0x273c4a586e30aee 0x48622f86e1139a 0x111e3c8830d1199) (w 0x252c3c186e50242 0x217437089cd139e 0x117c37b83e30df2 0xa8e2b882a28243)) (q (w 0x1b841b8888f06e9 0x1b8c3c182c10dca 0x4cc09c80611296 0xf8e090845f0dee) (w 0x1bbc4e2849b0b61 0x1b8c24080fb0aee 0x252c06a86990c26 0x27344e780cd018e)))) (q (q (q (w 0x48422f86e10dda 0x8921f1c3e30166 0xdd4193823111ea 0x14842c886f706e2) (w 0xb0416786e30dca 0x48422f83e3050e 0x217645586f887c7 0x232090c12107c6)) (q (w 0x5c415d8175080a 0xb3c05186e50672 0x15c03386e10c26 0x23a40998137139e) (w 0x13942e6408d81ea 0x16dc30787a10b3e 0x12040e086e505f6 0x24720b8c1b50d32))) (q (q (w 0x261c0b8835f04a2 0x1bcc37685b705f6 0x156c2b885730df2 0x1a640e086e50a8a) (w 0x23aa0b8c179036a 0x9ec0b8829d0dee 0x23d4192435f823e 0x188c14e835f1182)) (q (w 0x9ec0da81c1023e 0x235c3fb435f82e2 0x49c06380cf0c26 0x9ec37b88c90c46) (w 0x117c370835f02e2 0x7043728783059e 0x8ec3f741218242 0x15c4446827b1192))))) (q (q (q (q (w 0x1bdc14e811f02e3 0x1bdc475857104f6 0xf8e01a861286bf 0x5c637b88eb02e1) (w 0x5c44a5885111b5 0x1bdc13d857106be 0xd7e28a85a082e3 0x704202c33b0da1)) (q (w 0x5c437082cf0dca 0xba41b841718dee 0xba637b831112b2 0xba4368c2c10dc1) (w 0x1b92174c1710dc6 0x5c417488518f06 0xba40e0885085d3 0x252c464417182e2))) (q (q (w 0x1e1a174c6231206 0x9ec46089031296 0x1f6430948518ae6 0x2144063811f019e) (w 0x1b8413d84ff0de6 0x48437582cf0f06 0x5c40da81c10dca 0x223e27f86f2823f)) (q (w 0x33417448c18dd6 0x1b842b9827b0dee 0x184c4a587d885d3 0xba442880c7019e) (w 0x1e0c370827b1182 0xd4c0b88121059e 0x13e447e83748243 0x1e420b8c6f71326)))) (q (q (q (w 0xba629383750a32 0x1b92466c2c10dc5 0x236e37b81211326 0xcfc44d86d10dc5) (w 0x23ae1ba83770676 0x1b9408f86f711b6 0x3dc3f5411f8242 0xa0c1f1412188b6)) (q (w 0x23a415b82bb07c7 0x241246dc0fd0fd7 0x145c29748f5806a 0x23ae37b88ea91fb) (w 0x252c15c80350269 0x130c3168442920b 0x256622986ee8c5b 0x127437780fd08a1))) (q (q (w 0x102437549878936 0x20ac29e88b8939f 0x6cc0d386990d66 0xbf429e88709173) (w 0x18e43f0856d1056 0x4da438c47b0986 0x10c246dc0fd11b6 0x108c2ba843f076e)) (q (w 0x148437588db0dde 0x1e6c45c88710d32 0x130c31c86370fc2 0x249a1dbc47b0ada) (w 0x127421a86b30166 0x148646d86ef0846 0x1acc4158421130d 0x14840d981a70d32))))))) (q (q (q (q (q (q (w 0x1bba290c47b0ada 0x69c359849d131a 0x126437748b98936 0x22e446d808d0933) (w 0x18e426384090dd6 0x11ec1db85210fc2 0x2174376811f0de2 0x6f437b88ec811b)) (q (w 0x4dc47483e28a43 0x1acc07a87df0fba 0x148437c83b7093a 0x198c0de88db0dde) (w 0x1bb408f86f1011a 0x32c02d8138811b 0x5fc0c486990cc6 0x5e44a580f50d66))) (q (q (w 0xedc3f58136876f 0x16d442e43e382f2 0x47c37883e3011a 0xb3c372408d8676) (w 0x7a2046c8cd011a 0x2a43ca878d0ae6 0x23e414c861304fe 0x212c18781330066)) (q (w 0x18b21f1c0cd0366 0x1acc2118575093a 0x3f407a83b70dde 0xe4421243b781aa) (w 0x1fc2f8861d0b8e 0x5ac2c0802f00fa 0x1f843d0838f02da 0x18fc31c813b0bda)))) (q (q (q (w 0x130c04d80b1044e 0xa644c3861303d2 0xc1c359866311f2 0x67c0d88329006a) (w 0xae4485813502f2 0x1e0c1db8133056e 0x15c437c847b0b6a 0x1b2437b85490a96)) (q (w 0x47c37886f50dce 0x1b841f186e5019a 0xbe379856b011a 0x126c24e84510ddd) (w 0x1c5c13d878280fb 0xf8c37280cd026a 0x1bb4017808d0dc2 0xedc23d86f8805f))) (q (q (w 0xbc3c185bb109e 0x334376811f0de2 0x23437083e30dca 0x9ec481894a805f) (w 0xf8c37280cd0f06 0x1fe017808d0dc2 0x1e0c13d86230f71 0x1b9406686f700fe)) (q (w 0x1b84017857307c6 0x10a4377402f811a 0x184a03fc49d00fa 0x3b4079816b80b6) (w 0x5b60d281330272 0x1440d280f3026d 0x33c0638612844f 0x4d2113c22702da))))) (q (q (q (q (w 0x23a406781c500b6 0xe1c46b8454871f 0x127403e807f0dde 0x108c4ac407d8936) (w 0x235c05984350842 0x226437943e3920a 0x21b40e2806710a2 0x184c0638133026a)) (q (w 0x228431c87e107c6 0x1bdc15c890b00fa 0x1acc13d8561032a 0x1a6423e83b7071e) (w 0x1e0c30d83530de2 0x47c376808d0dc2 0x47c37885bb005e 0x1fbc28a88a480fb))) (q (q (w 0xe3e2b883111346 0x1bdc2da83b78df2 0x109628a87ee87c7 0x16aa1c7c6f7071d) (w 0x1e4411d829b0aa2 0x16aa290c6f7114a 0x148a290c5210a8a 0x2cc14c823b132a)) (q (w 0x18e429e87e1086a 0x148424d88a10f4a 0x158423e86f702f2 0xdc2290c5110df2) (w 0x1606496853d8f22 0x171e37b899306dd 0x14842e383690a4d 0x1742290c6f70b02)))) (q (q (q (w 0x148444d830d04ba 0x148608f86f10dee 0x89c33145c78dc2 0x89e0bf81930d66) (w 0x1bbc02880fb026d 0x33c06389070c26 0x127449e45ed8166 0x184c07885f18dde)) (q (w 0x354019805b0d66 0x17b4099813902da 0x1e6c31c87e1037a 0x17c4359416d8c6e) (w 0x35407680f10bdb 0x1876073893c8be3 0x1bbc37ac4290fd1 0x69c359807f0c3a))) (q (q (w 0x4d409986e300da 0x1c5e30985f10f0a 0xa6427682f11379 0x15cc48181e50aaa) (w 0x1a6423e85c70f1b 0xe3c37c86ed0ac2 0x1f437286f107c6 0x47c017808d0dc2)) (q (w 0x17b23d2c6390f42 0x17b606a80f301f6 0x4d42e384e111e9 0x1e6c3d287170bda) (w 0xe3c37c816d0c6e 0x1a6403e86e507c6 0x23437086ed005e 0x114a0b6c11f0de2)))))) (q (q (q (q (q (w 0x10842f687178762 0x241c46586130dde 0x5b405980cf018e 0x18e431b87e10f36) (w 0xe3c37c86ed0d32 0xbc03e86e50de2 0x5b608f808d0dc2 0x102437787f30dd5)) (q (w 0x6f43598663093a 0x1e9624d8137067a 0x15c3eec9cf0cc5 0x17b43d2c7a500a2) (w 0x4cc0d386b28fd7 0x1f7203fc0c700fe 0x23a409a81bd00c2 0x1fe03f8613019e))) (q (q (w 0x102437587290a41 0xe3c0de81250cc6 0x1fc2f88613080e 0x228423e84c70fd6) (w 0xbc34c822702da 0x1b9404686e107c6 0x47c37886ed00fa 0x273402d87dc824b)) (q (w 0x184c06781250272 0x22843f5807f0be2 0x89c23e816d098e 0xf8c376802f0d32) (w 0x234370807d0dca 0x1e3202dc11f0de2 0x3c424c4125819e 0x3ec24c45f181da)))) (q (q (q (w 0x4942f8861301e6 0x1be42b0847d0b8e 0x1bb40b688a1071e 0xf8c0178699044e) (w 0x234370807d0dca 0x18bc3d0811f0de2 0x1e9403f405b80b6 0x5b445084c700b6)) (q (w 0x1f437283e308fa 0x1b840178699044e 0x1bb408f86f1011a 0x1b9430d8782805f) (w 0x1f941d084f680b7 0x10ea03ec5b50aea 0x1b9437b889b04ba 0x1274359861b0f06))) (q (q (w 0x117408f86f10dde 0x1b941a08371005e 0x1274359861b0f06 0x1174377811f0de2) (w 0x1bdc29e407f805e 0x18b407a88b2811b 0x47c37885bb0f06 0x1bbc2ba86ed0846)) (q (w 0x49606a802f08ba 0x23614c81df0119 0xbc4188859f0df1 0x1e8437984e5011a) (w 0x110c31787e10862 0x23621185610aea 0x2342b981e51231 0x18bc3f084310716))))) (q (q (q (q (w 0x108c2b085750886 0x1be41888580811b 0x494372808d0b6a 0x1bdc09780d500fe) (w 0x1bbc376811f0de2 0x1fe030802f08ba 0x16ec2da83b70dc9 0x1874359408d8dee)) (q (w 0x44c1a981a705b6 0xbc22e86ef0dda 0x5b620d81c4824b 0x1b9416280eb02d2) (w 0x176c0618155024a 0x16f41e585dd0c0a 0x10d41c5809d0002 0xc43f0879b0862))) (q (q (w 0x1f9431c86370742 0x1b9c364862d0986 0x1bb421185610226 0xa1c22e86ef0aea) (w 0x47c378802f011a 0x1fc0bc80610022 0x1acc0d3805a8023 0x1bc403f8011093a)) (q (w 0xbc22e86ef023e 0x7940d9892e8023 0xc743c182990dca 0x11f437c8699109e) (w 0x1bc4008847908f6 0x1b92008c6ed023e 0x1a6442787830f9a 0x11e423d847d0df2)))) (q (q (q (w 0x16e08f86f10dda 0x12fc1c584070795 0x12743f086370862 0x17b4359862f0f36) (w 0x15c09780f3007e 0x198a03fc4230ac2 0x5fc0c986b3010a 0x15d421186f70c5a)) (q (w 0x18541c94125811a 0x167c05f83e70b7a 0x1f843d085cd086a 0x198c0c984c30c72) (w 0x354074812f00ce 0xed437386c9024a 0xbc404684230ac2 0x167a05fc3110df2))) (q (q (w 0x126c4c740e98f46 0x188c34c80bf024b 0x138c2b9829d0f2a 0x184c13f809b0dee) (w 0x1174377808d00fe 0x13da04dc6f10dda 0x5c409740bf878a 0x2fe0178547017e)) (q (w 0x2fc14f862303d1 0x184c13f86e30136 0x1bbc046805b00fe 0x1bc401786ed08ba) (w 0x1e1204dc011023e 0x1fc309809b01de 0x23422e86ef0dda 0x4408f86f1005e))))))))) (q (q (q (q (q (q (q (q (w 0x54000409b80b6 0x1f843028431086a 0x38c072863905b6 0x127431684c301ce) (w 0x26c0bc81a70d66 0x44c37386c906a6 0x15d437684230ac2 0x234143845d0dde)) (q (w 0x16c08f86f1005e 0x5a40aa816c8137 0x17742ed80eb0186 0x27400085bd0796) (w 0x10c421a838b002a 0x18e41d080310fc2 0x1b2431684c30fca 0x108c2b086f10dce))) (q (q (w 0x1aca000c1790aea 0x56377849d0c36 0x1bb4089812d0001 0x1be2000c45d0dde) (w 0x188c436854700fa 0x1bdc3dc890b0572 0x19c331819d04f6 0x54000807f025e)) (q (w 0x1b943c182c51296 0x108c008805b0136 0xa1c22e86ef0dda 0x47c378802f011a) (w 0x65400a84c28003 0x1f8431c808d0f06 0x33434c847d086a 0x108c2b0811f0de2)))) (q (q (q (w 0x2cc376845d0dde 0x24a008c02f0002 0xf2c040809700f6 0x5fc20386630d66) (w 0x130c25f83a10326 0xdc200ac699087e 0xd040bb80891136 0x5424d849d0d66)) (q (w 0x1e6c31c80110dca 0x11f421a86210fc2 0x33406386990c26 0x4a4091812b019e) (w 0x1bdc04680010166 0x108c2b0811f0de2 0x117437785750dda 0x15442d94001805e))) (q (q (w 0x258c35980f50fbe 0x1bbc378849b093a 0xada008c6e308ba 0x1a640bf86b30672) (w 0xc630980c5014a 0x234c0a0899f06d9 0xaec01c81fd0ff2 0x25a02dc6f70672)) (q (w 0x1c404c407b84e2 0xaec198822512b6 0x198c03d80390106 0x5402d86b30312) (w 0x101c1e580250062 0x10fc26184bf0742 0x18843f0879b0c72 0x2cc091812b086a))))) (q (q (q (q (w 0x1bb421185610dee 0x5622e86ef0aea 0xa0c018c33b056d 0x5403f894b0c26) (w 0xe6376845d0dde 0xf2c12d8403011d 0xe2c20380930132 0x198c21884bf00de)) (q (w 0x6243f086370d32 0x1acc317879b0182 0x3d422189c50c5a 0xe4030812f01aa) (w 0x108c2b0801500fe 0x117437785750dda 0x1f8443b40158dc2 0x6cc26186990c72))) (q (q (w 0x1bc4008801502f2 0x1bb422e86ef0846 0x1be2008c6e30dc2 0xdc200ac5b50fb6) (w 0xcec18b80398366 0x11ec23e86f90d32 0x1b9437180150022 0x437082cf0582)) (q (w 0xbc08f86f10dda 0x4607e84608003 0x47c017800108c1 0x184c0f184ec802b) (w 0x1bcc35182030a32 0xa0c15d86f709fe 0xcec15b890f0aaa 0x4375801501fa)))) (q (q (q (w 0x1a640f08520802b 0x260409481b30532 0x1b84475808d1136 0x263c160821904d2) (w 0x47c37886f70dda 0x126c00a86e3005e 0x14640f084ec80b7 0x1e444cf837480f7)) (q (w 0x1b44180830d0dee 0x233203ec0150dc6 0x1444293407f802a 0x1e84046855d0b3e) (w 0x1be423f84c10c72 0x102403f86e10622 0x6f41b586990cc6 0xbc403e81790366))) (q (q (w 0x4375811f0de2 0x1bdc4d3405b80b6 0x264203ec33f043e 0x13fc14c86f303c2) (w 0x1f437b85810252 0x16c01780010dd6 0x5600a86e30da2 0x15cc02dc4e109d9)) (q (w 0x8fc11b84ff0de6 0x1f637b82e1044a 0x8c06382030c25 0x223a03fc27b053a) (w 0xae403e807f0ae6 0x1b8413d890b0f0e 0xbc16787830022 0x5437280010dd6)))))) (q (q (q (q (q (w 0xb4c3704001823e 0x564d188aa8023 0x23c2017c2cb0dc5 0x184a03ec1ff1202) (w 0xadc15a80a1007a 0x20e16b86e480ff 0x9ec011807f12d9 0xb2c1e486e280ff)) (q (w 0x1f2046c0010cfa 0x19f416586e3066e 0x1f637b889b0002 0x26e2a888c71105) (w 0x19f4017833b00fd 0xbe03e808d0002 0x4203ec4190a5d 0x20c000867d005e))) (q (q (w 0xd8a008c0010cfa 0x1372017c2f90452 0x10d203fc4590832 0xaa2041c46908d6) (w 0x1112046c1c90396 0x12c334409d81c2 0xdf4203841d077a 0xb2c2be40bf86f6)) (q (w 0x15f2071c5750187 0x2062072c56105a6 0x3ae1bb837105ce 0x1aec024818104cd) (w 0x267c13881410cd2 0x221408b411f8e9a 0x2e40c8847d0247 0x11ec2b389668253)))) (q (q (q (w 0xa7413f89768257 0x2dc08b41418532 0x2e423e843282ab 0xdfc1be809c82db) (w 0x207414741718af2 0x158c06088770313 0x7f619f85b083bf 0xc5c35081df0e79)) (q (w 0x33c1bc422785e2 0x169c28e898e8453 0x18ac2e9828f05e2 0xdec1bf874d086e) (w 0x99e2ae857c84b7 0x1bfc16082a98b6a 0x12740bf862c85b7 0x4ca19cc0e705f3))) (q (q (w 0x27341bc80a30152 0xe4e2bb857c871f 0x10c37388310e91 0xdf41de850509fe) (w 0x5ec06b43b786f6 0x16bc19483410d76 0x2e42b082cb0902 0x106422c84d4877b)) (q (w 0x15bc3a484ff0e72 0x5c417887410b4a 0x18842e9879b0b52 0xdfc05e84370c56) (w 0x1cf21e2c56306f6 0x2dc35043c981ca 0x15dc1e443e3851e 0x100e2bb82a887cf))))) (q (q (q (q (w 0x1f343a844338596 0x11ae41a873c88d3 0x16ec16284998aee 0x16ce27f87488a43) (w 0x16ec23545bd8a2a 0x176e23a85aa8b8f 0x158439e45dd88e2 0x17c616283928bdb)) (q (w 0x1ce2302c4ff0e71 0x1ef43a046158832 0x99a351c37d08b6 0x15742f842678b6e) (w 0xdf43dd46d18b6e 0xaa43a2472986fe 0x1e361d284f68f07 0x1e5637385010e91))) (q (q (w 0x1d123d1c1db0531 0x15f2290c7270a42 0x148438a47a5858a 0x1eee2de85a08a43) (w 0x1eaa3dec4a31185 0xde40a6800700ea 0x2a43de80758e9a 0x116c252891b089e)) (q (w 0x2a448d444f8242 0x48422781b5029a 0x6a40a6412188b6 0x103c26b444f836a) (w 0x136226bc0750946 0x113c26b87ab894e 0x48622d81210852 0x113c06587ab0299)))) (q (q (q (w 0x116c09080a306f2 0x1bfc3e587508243 0x5f43d982fb09af 0x5f619686110c06) (w 0x5f43d985b709ad 0x5f619682c50c06 0x39c0be86330889 0x1a840a786bb05c6)) (q (w 0xdfc1be81b50352 0x5f609087410aee 0x1b9a03ac00d00e9 0x1eae02f84d78a0a) (w 0x1ef620a840f000d 0x1f7639382c51071 0x126c3a687bd09b5 0x5f41bf837d087e))) (q (q (w 0x148439381210e82 0x1ef62ee87150aee 0x136c20a840f0019 0x1d341be843f0936) (w 0x1ef41bc857706fe 0x14840be81210e82 0x48638a85dd0e4e 0x2504256841500e9)) (q (w 0x1d63a684d909be 0x16f43a4856f0b41 0x1ef622f873909fe 0x16dc3a8858500ea) (w 0x158421b857d0166 0x48431787e10e7a 0x17741bd837f02fa 0x1c5439382c50aee))))))) (q (q (q (q (q (q (w 0x16f44dd40758a42 0x16dc28287510dce 0x1e6c351857d0d76 0x1ce42b089670c42) (w 0x117c26484d10e7a 0x11e416285770e9a 0x5f610684f88243 0x15bc270852709da)) (q (w 0x14143a486e70993 0x16c2268c5bd09fe 0x3417387df8952 0x20ec3f5c14d029e) (w 0x122426887390832 0x1d342db8751091a 0x123424487ea8fe7 0x1ca43e189668fd7))) (q (q (w 0x11423e1c5610aee 0x137422780af0152 0x1aec3e18741094a 0x1c1bc47f99076) (w 0x2146207884f801a 0x10e6147881d0871 0x1fce09087f30af9 0x1c9c162852100ea)) (q (w 0x17b42ee87150aee 0x1486173837080eb 0x57442ec15105c6 0x23fa436c1c10146) (w 0x223e3a488858ade 0xa6242ec1c110b9 0x35409740eb81d6 0x1e6c22287ab1133)))) (q (q (q (w 0x259c39c87410c42 0xdfc1be845f08b6 0x1fe2459c1c10ac2 0x122c00388b3081e) (w 0x15dc3a6837910ba 0x1aea42ec86d08f2 0x4ca459c7410f86 0x134424b48b98382)) (q (w 0x1a8c39c86bb027e 0x2a439e88b908be 0x1a8e060828e892f 0x122c3a886a105fa) (w 0x174c3cd84970912 0x1cf42b0862b0c42 0xdfc21882c104ee 0x1cf42b0847906f6))) (q (q (w 0x22e62b9888a892f 0x21427f806d0e92 0x1ce43a087c30d76 0x4bc099845f08b6) (w 0x1405484970dfe 0x1d340e0886d10ba 0x135a002c73d08f2 0x19a40de812f00ca)) (q (w 0x12521dbc3b70812 0x1aec0d3813f0546 0x28c39e84790f86 0x15c4182829c8547) (w 0x6cc0d38495029e 0xa8c3a0845d071e 0x189c30c83b70e72 0x11e4002874512ce))))) (q (q (q (q (w 0x2a4051873d0ac2 0xfac29242a3815a 0x6cc24983f5060b 0xede22e87e8871f) (w 0x7f44cf892311e5 0x10fc35d849b0292 0xe3c1db87410f86 0xaa43a884d10e72)) (q (w 0x2a415186ff0582 0xdfc3a6837d015e 0x259c310879b0aee 0x158423c80050e8a) (w 0x226422241fd8e7a 0x1a151c37f06fa 0x24ac0a684b3091e 0x117409880d501ee))) (q (q (w 0x15dc3a682a30e82 0xbc447142a380c2 0x2cc0ae828f029a 0x1d4426887390546) (w 0xb041c785d50552 0xe041bf874d04ee 0x18ac2e986030aee 0x1d144b386210f36)) (q (w 0x57639e856108f2 0xa8e171830f02a1 0xa640f281d90f29 0x57437f80cf0546) (w 0x1600281fd06f2 0x5760d981a70299 0x1d240fec3a71249 0x1b9c28285010e72)))) (q (q (q (w 0x1c542ee8004871f 0x9b442a400580ea 0x10ea24bc6a1092b 0x2a40ae479584da) (w 0x4d242ec1350272 0x1a442e486d80d2 0x574030813890bb 0x1eac39c489986f2)) (q (w 0x4e405483791132 0x125c3a847ab8266 0x1eea095c12b08fa 0x1d443a4856f0b0a) (w 0x1d1439c82a909fe 0x53224bc45b08ba 0xde406588e901ee 0x177424b87ab0146))) (q (q (w 0x1403a87150aee 0xb8c402838e8f77 0x17740d9814f05ce 0xe3e03a87bb034e) (w 0x14b23d5c1c10f55 0x105442844cd899a 0x9b426684db0f77 0x117c39c85050dce)) (q (w 0x1f42266c1c10e9a 0x13643d5849b0166 0xdec1be81c1099a 0x1f4424d825a899b) (w 0x1f3437f837b06fa 0x14f212dc5b50ea2 0x6cc18b85a70a3a 0x9dc12d80c10d42)))))) (q (q (q (q (q (w 0x16d43a887cd0dfe 0x1cf42be84cd0e8a 0x17743a6838f0e82 0x1403a87150aee) (w 0x96e2da8468800b 0x442114c0a30451 0xc3444d814f04ae 0x1d3407582e3061e)) (q (w 0x15cc44582a28223 0x1a4302438f8f46 0x53c05481a7025e 0x1d24171830f0546) (w 0x11ec3e14469871e 0x69c3a087450d76 0x2174097845d08be 0xde4054860500d2))) (q (q (w 0x1cf4234829903b2 0xe3e114838f0e92 0xa6413f81d906f1 0x15c41888469853a) (w 0x1bfc114838f0ea2 0x1416480010582 0x17b403a85dd0e2a 0x1618882988003)) (q (w 0x76403ac5010dcd 0x2b414e422986f2 0xc442b887490452 0x15c41888005084a) (w 0x10644c9852c800b 0x1d1428287390453 0x1d340ed86e70866 0x1d4438a80010d0a)))) (q (q (q (w 0x1204091438f800a 0x1aec35080dd0172 0x4440bc81af0376 0x1b9c39e82a90e8a) (w 0xb2c2bb837b0a02 0x4342838f0e92 0x143a887150bba 0x48e15182988223)) (q (w 0x15dc3f484590f05 0x8a43a2438f8ea2 0xe3c3a080e30b6a 0xb2c3a685b30e72) (w 0x2bc054838f8ea2 0x682057c5ed0246 0x5440a9899f0546 0x15cc14f827d04fe))) (q (q (w 0x1d340028111015e 0x1c542ee80010d0a 0x15cc0b7838e800b 0x8c1b885490ae2) (w 0x5440a682eb05ce 0x28c1bc82a301a2 0x1a142ee85ed000a 0xdc2002c7150002)) (q (w 0x2be2da8745035e 0x1a12068c4b70b61 0x1bfc38a800107ce 0x26c44d94111800a) (w 0x1f420c84590a36 0x3742e189888247 0x4a417f416f81aa 0x160c30382a382de))))) (q (q (q (q (w 0x9b41d381230e8a 0x1b9c27f87510e72 0x74416e85950e82 0x224c2d481710a02) (w 0x18842e9879b0baa 0x1cf405e84370c56 0xdec1bf87490222 0xb2c2bb83d30702)) (q (w 0x9dc1a980010d0a 0x1437f85630e2a 0x248c4db814e8223 0x161421282e3062e) (w 0x1d342da87510ade 0x161418a85a28247 0x12942d541d18ade 0x37419482aa85d7))) (q (q (w 0x6840dd86bb06e6 0x53c1a080ae85ff 0x1a14165857705fe 0x2be38a86ff04ee) (w 0x2bc178831307c5 0x150c2ea85ff0be6 0x7443a882eb0afe 0x263c10d82690a32)) (q (w 0xe041bf874d094a 0x434282cb0aee 0x1bfc2b1871504ee 0x4440918745000a) (w 0x164c4dc40af8bba 0x16a439e41d18ac6 0xbfc178842485ff 0x150c0e887510ade)))) (q (q (q (w 0x18cc31785d30fc2 0xdf40578741013a 0x1a142bb838106fe 0x158c38a82770002) (w 0xf2408880050dfe 0x1a142bb80050dfe 0xe4a002c7150002 0x2fc30a40af8596)) (q (w 0x141338726817f 0x15dc00086850596 0xe4a088c7510e2a 0x28c41241d18abe) (w 0x1f02051c571015a 0x2b60a787eb05c6 0x266c17fc34f0b61 0x16140568149095a))) (q (q (w 0x15c43a685bb0e8a 0x5261658498815b 0x1c521c7c7430c65 0x2b40a4c6850292) (w 0x1c9c08880010146 0x1cf2051c5dd000a 0xcb40c180dd0f3e 0x1cf2056c13f0d76)) (q (w 0x17e441483c9886e 0x1a8417a80b7051e 0x9dc1bd837f015a 0x15dc05186ff0ac6) (w 0x1c5400086850596 0x1ce2051c0050e4e 0x1a82056c45909a2 0x2f405c86ff1082)))))))) (q (q (q (q (q (q (q (w 0x27431787e1086e 0xdf42c280ad0e82 0x15842bb837b06fe 0x2be2b080ae815b) (w 0x53417384ad1111 0x56c26f43e382a2 0x250400384151036 0x1cf405683e3091a)) (q (w 0x434285dd0e9a 0x28c1bc81110e2a 0x2b62dd88348147 0x1a1416585770e4e) (w 0x1405187450e7a 0x4c2000c7150002 0x160658167002e 0xdc41bb8247106d))) (q (q (w 0x15e422240178e9a 0x16fa051c37f06fa 0xafc15540cb8172 0x5da088c27701ba) (w 0x30421c4131869e 0x11f41bd837f0ada 0x16e40c584c282b7 0xf9e3a687ba87c7)) (q (w 0xbb617682e70b5d 0x39c3d9857910bd 0x129435d8741065a 0x126c1bf837d095a) (w 0x16bc1a08152884b 0x10e6176854f084e 0x2c08383af08a9 0x242468489029a)))) (q (q (q (w 0x126628a84ec875f 0x10da01ec03d08a5 0xdec1bf856d017a 0xffc20a800a899b) (w 0x14f626c84df08e2 0x2422780f302ed 0x16ce23c89b88b07 0x15f22dfc26f0a59)) (q (w 0x542303c5770a62 0xdb230ac58908ea 0x7cc47347438666 0x9b442382130f22) (w 0xb0437386ff00aa 0x15dc3a682a90592 0xb0400a86fe83e7 0x1d442be87838e9a))) (q (q (w 0x7ce2b0857703e6 0x140418b82950e91 0x4ac23e86e70d42 0x15843f0896708f2) (w 0x1ce2095c5b50ea2 0x15242de84530752 0x3ec24b85a50b4e 0xe7c20683d0852b)) (q (w 0x205a24bc0030016 0x117402b84970752 0x11bc26881230e72 0x48e2da87510e9a) (w 0xc5c13b81df0d41 0x96c14a86ff05e2 0x1d442c287830246 0x15dc1bf81f30b6a))))) (q (q (q (q (w 0x9b441f41238e7a 0xb2437381f380aa 0x171a14ac5770afa 0x40918727058a) (w 0x17c2091c7150aee 0xb0437f44978ac2 0x125c39383110afa 0x77a24bc5610aee)) (q (w 0x1bfc35082770582 0x16ec3938311062e 0x77e1bf82f1092e 0x14743178125087d) (w 0xdf42dd87270256 0x4962d3837f0e9a 0xb04095c7cd0dfd 0x15dc09285610afa))) (q (q (w 0x15dc0ef81250fba 0x10fc24d886683bf 0x11e44dc86210f36 0x15dc1bf837d03be) (w 0xa5439341df8ac2 0x1d442da82a9058a 0x15843a0857703be 0x1c5400081230e7a)) (q (w 0xc5c4b289668247 0x4a431786a10fc2 0x15841bd80e102e2 0xb2c2bb82a90ea2) (w 0x2c259898e8253 0x1f043f7846f0a3a 0x1d4418b874d1036 0x1d0416585770552)))) (q (q (q (w 0x11bc4af41298252 0x56417885a50b46 0x11f405c862b0bca 0x1a8430a816d0322) (w 0x2409d837b0252 0x1cf415487510976 0x1ce2094c2cb0aee 0x5c43a084ff12ea)) (q (w 0x1d2426686210f36 0x151c2b8856f0dfe 0x1cf415487510252 0x4a634282cb0aee) (w 0x4a439385bb0291 0x48e00087150246 0xdfc05c87cf02e1 0x15bc1af412986f6))) (q (q (w 0x7043de84d88277 0xb9c04585828293 0x11bc24481510016 0x1e6c39486bb0292) (w 0x10dc3e886210936 0xdec1bf874d06fa 0x1a1400486150aee 0x22e35085610252)) (q (w 0x30437f831101d5 0x1d340e0808b0166 0x1a842b081290d0a 0x15dc23787f28117) (w 0x4c2075c2c50ac2 0x22423881a901e6 0xb8c43581510296 0x30437f80090e9a)))))) (q (q (q (q (q (w 0x15c43e086a10e7a 0x1c9c07580c10dfe 0x158409486850116 0x2263a2873d0d42) (w 0x103c20a85dd0015 0x1ca435d81a909b6 0x1f44310849b0f36 0x1c9c0758089086e)) (q (w 0x158409486850116 0x1d341be86a10e7a 0x15dc000837b06fe 0x22609187450e2a) (w 0xe4a045c4250b55 0x22c37f40eb8ac2 0x1d1404485851082 0x22e38a82c50246))) (q (q (w 0xeac27081fb09f5 0x169c29080168263 0x12340458727062e 0x48c3a28089036a) (w 0x1bfc266873c8117 0x18bc3f085851082 0x15dc1be837f013a 0x22404586850293)) (q (w 0x22609187450e2a 0x22e23884a70299 0x246a0a5c3c50dfd 0x22c433415188e6) (w 0x21040a541598012 0x1a1439e848d0b0a 0x4044874102b2 0x129409187450e2a)))) (q (q (q (w 0x2243a081230e8a 0x56648b85a68297 0x1d3422783af09b1 0x12940a8845b0012) (w 0x1d040a5845b01f6 0x48c3a280010112 0x52e2ae83928113 0x1c5404486d10ea1)) (q (w 0x5b613b828e82a3 0x135a0efc5b70725 0x28c3a0435f80aa 0x2542051c0d501f6) (w 0x13fc13687490682 0x18843cd87290d76 0x15dc1bd837f086e 0x1d042ae85050dce))) (q (q (w 0x234a1d7c73d08b6 0x1e441b8837504ae 0x1f0c24086a10466 0x2cc09780f30d76) (w 0x116c3a0873d075e 0x1b9c0e080090e9a 0xf22119c35f0a0a 0x28c059862f0fc2)) (q (w 0xd7c11981370272 0x7042ae837b06fe 0x8ce238883c8147 0x137c26c84110eb5) (w 0x1fe4205800a86bf 0x8cc1af84790916 0x1ce422f81c10e9a 0x22ca1afc73d0146))))) (q (q (q (q (w 0x120409b80fb01e6 0x117c39e835f0d42 0x704051873900ae 0x11c423787c88147) (w 0x1574094873c86bf 0x1d0404580da875f 0x1a841af814d075e 0x1c9c05186850012)) (q (w 0x1d14044875102a2 0x22e38a80010246 0x272c005848b0a79 0x47c37340db8e9a) (w 0xdcc319826d0bce 0x15dc1bf837d013a 0x47e17382e30596 0x54c08f87970e81))) (q (q (w 0x1a14004835f01b6 0x1fa171c1bb0146 0x28c08781bb094a 0x544393808b05c6) (w 0x48c3a280890ea2 0x36a171c0010e2a 0x22c0dd82e30286 0x48c3a281510e4e)) (q (w 0x12b44c2408b8002 0x186405f84d481b7 0x19a4025811b0bc6 0x11c423782330386) (w 0x1ce4350814d02f6 0x129417641c38d76 0x54c08f874105c7 0x3740e181bb0466)))) (q (q (q (w 0x2404580db0d76 0x1c9c05186850596 0x1d14044875102a2 0x22e38a80010246) (w 0x54c08f84a50e81 0x36e23884cf029a 0x119417185db02a5 0x136a08fc68501b6)) (q (w 0x1cf43e184790832 0x6ec08f84590e82 0x47e34280db0d76 0x11d434283bd0e79) (w 0x36c08f86a1029a 0x115a06dc6850ea2 0x41c3eb84390076 0x36c0b484650b86))) (q (q (w 0xee00487510146 0x106425685b309b5 0x1d0404e862f0fc2 0x36c0d7803b08b2) (w 0x1c9c05186850116 0x2243a8855d02a2 0x242bb81230e8a 0x1c541bf837d0002)) (q (w 0x6ec18781628003 0x16dc0a487508077 0x2cc37f803b0e4e 0x1f842d98437099a) (w 0x4a431780e30d42 0x1d0439e809d0ac2 0xdec1bf837d08b2 0x22638a85770002))))))) (q (q (q (q (w 0x11ac2db84d10ea1 0x1ce438a82cb0aee 0xec350408b8112 0x11e405980b90dfe) (w 0xdfc4dc8437099a 0x14b201dc73d06f6 0x141437380a384da 0xec3138619017e)) (q (w 0x1c9c04487390002 0xba201dc5ed0116 0x1d24373826d0e9a 0x1ce40e084ff0a0a) (w 0x15840ef408988be 0x1cf40448727058a 0x22e38a803b0d0a 0x15bc05fc5150f69))) (q (q (w 0x36c045875081b7 0x1c9c27f87490242 0x1a1422f87390112 0x1fda01dc7150076) (w 0xde41ce82110082 0x1d2c06380cf024e 0x13b427883f10a2a 0x7040da857303b6)) (q (w 0x1c9c16281de8113 0x22e2b087150382 0x1d44083c5150a49 0x22e20c808b023f) (w 0x1b9c04585050e71 0x22601d80890e7a 0xdec1bf889d022d 0x2e4024889e8117)))) (q (q (w 0x68c0d686a10cd2 0x1260bc837b06fe 0x15f42db80bf0ea1 0x2e435081bb0e4e) (w 0x12435d80dd0116 0x5e42bb873d0ac2 0xbc405a40498596 0xcb42db81650c0e)) (w 0x6ec0dc87270042 0x22c05980b90d42 0xb2c0bc800101ba 0x10c55d0e2a))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,12215083075),(2,544758906216522944908151144581),(3,1053962173398220933),(5,1053962173398220935),(6,1053962173398220947),(7,702641815212294172),(8,11274756136),(10,139103925969077),(11,8744625989032986542147),(16,2509133316053516749922071440183645195051720729),(17,1098981675319574661),(23,63144820487807105766445798023833690144),(24,106115154460822),(28,869299194304897177),(29,123709622239299),(30,7969961829224420794503),(34,65968618575985228681328421245043335193),(35,70730204155725630730969234),(36,4949474987839194933440733730119705),(41,68915449876284992429301785),(45,134156258156708),(46,75566055048672432354558119),(58,11275116611),(61,1099004218327867565),(62,129757473218736),(63,1013431976379097248),(65,12544308439912179998740),(66,1053948427824783505),(68,567044850603366980270257545283),(69,287227781259990959696635936788),(70,11437512784544570728483),(74,15099961385),(77,9261364506677514477742),(78,103367511400510442147602457),(79,129660319644891343849947155),(81,13960224937),(86,531478088048451640),(87,70374448881689),(93,869298644079050780),(97,576525631274541081),(101,215427259092119380839597580313),(104,13893091487),(107,19275672131033363205785930835484155924),(108,93696104730989123407650835),(109,16980418780),(113,576524529816756249),(114,576525629194149913),(116,2596457949340068861777887034310688),(117,70374448889911),(128,15168102575),(131,16980418768),(135,963870386419859607),(136,93696104730988573517668377),(138,2352987320683521356116354364768264),(143,125908041039939),(146,42041297962322468791770858709899190339),(149,1139531664956350516),(152,125907571646599),(157,139105000005852),(160,9002898420463094104198),(165,70377133244471),(170,84626873647068672082255894),(172,76472860116369143634559136),(173,240186059767164536844997509149),(174,8043649699386536173714),(181,50780529785106249844572200),(182,93091568025198314727579668),(183,7933005212057539387415),(184,1540278905813262361),(185,67101249760377172994998414),(190,124256693592229),(196,103065206037019005284663316),(208,869298093987979421),(213,869299194304913553),(232,70375522631735),(246,68916188119892344985149572),(249,106114214731911),(254,15369691337),(267,14610298719827390726178),(275,5131927531704360788518300637634610),(276,128657961590977),(277,981897982156210240),(295,1053948428294742176),(301,8117436686674745368643),(307,68727396114488),(325,11363464596172608667668),(330,58336316108148739026739255),(332,103366241058964),(337,1937235264116217999973646104662037055640757877754307117081),(339,11437260579666835849238),(340,68727396376632),(343,6715317457704702353462),(358,38690238328064460303278105),(365,6641390881366556041271),(370,9003029036947452944562),(373,16779059415),(377,792320315380849828911548465183),(380,2596440612436530882432694040633366),(383,14899601567),(386,15839502541),(387,1053946228801650845),(396,7084401004151520624668),(401,9298023808193998979227),(403,1135011022027219100),(409,1053948428495978655),(412,2596440612436530882432695651262493),(414,7969862721992052097160),(444,80273342496835),(449,108311694327940),(450,109411205955716),(451,116008275722372),(452,124804368744580),(455,103669742742809814099181590),(457,70376529264695),(459,7969930301278451204229),(462,112163609419908),(463,125358017388676),(473,963883583378350214),(475,968389382095708310),(490,15053020595190753755202),(491,112709740839044),(492,138553499295900),(497,106390084249006641838039071),(499,1013429776952639555),(505,138551351058529),(513,68725986754615),(514,1139539361538695328),(530,68010304902956678457516085),(534,119861130453138),(537,68725986746393),(541,106114684543129),(544,1540282755446259734),(547,8633945526239661129876),(550,122608969900183),(564,73751411787508545668300867),(586,1139516819939500185),(588,1139544861513105572),(612,139104060481705),(614,1531270607046877209),(631,129757741613220),(634,1466534),(649,100617260753065),(657,1135037413527748780),(665,2287643992259098345492),(666,1139540462862344373),(673,126035018231867610875183154),(704,1053948428294725792),(711,9003029041896664555698),(715,874024357973914633728047095864),(716,153521491862174761383691993096),(723,139104060407996),(724,11363577188362450542617),(729,186931808731203),(735,13960028305),(736,1837536825943212090),(738,93394242494713510052200468),(740,15089733908562725355524),(741,3514711),(742,1032480683002443303966862770236),(743,316950432383504056055876722708),(744,1135035764260077740),(745,3547445),(746,124826092412252981700476978),(747,3350793),(748,3514649),(752,93696104825568014184669206),(755,3547417),(756,3350811),(757,3350845),(758,958531),(759,2596457951153752716583163855863828),(762,3416373),(763,67102393593621030745907350),(765,125358687567913),(766,3383607),(769,3547447),(770,13422600259),(772,129202415255684),(773,80273342496803),(776,3547457),(777,756685010740740136),(779,2150183033198643116711202311913476),(781,100617461948569),(782,12617996332616766644255),(783,1026900988382969956),(785,1098977826827509908),(786,84626873593025476285349905),(788,9003029041897000100018),(790,2596440612436604691929739217338390),(792,1053942930132549804),(794,900800198816596040),(797,3514721),(798,80273342496852),(800,810733700538114069),(801,115154464233165297031725092),(802,864771401797632064),(803,93696104744503220824875046),(804,3449173),(805,1134987379439861884),(806,963850593599782998),(807,819735405523927094),(808,684627416702812184),(809,11363577186163292921881),(810,1008886589873487968),(814,70376529256501),(835,810728206269186100),(849,762606126184779812882075762717),(851,85770296369245),(862,711649014467035166),(872,8389140535),(884,1013428676904296583),(890,972895730502123667),(896,15302459433),(907,972895731106103431),(916,12618104419006615576607),(925,65289410674550461256761476),(927,767558490878640635589368889375),(929,70729281737441757120168095),(931,626466878999079603339101806748),(933,76170776109298042581254292),(935,15839535309),(937,15369773261),(941,1053966022829768839),(956,981902380337037398),(960,792320313167218020418930868255),(962,106115154485398),(963,104465887043734),(964,846776247090651269),(965,12618104422856248696854),(966,15168299209),(967,855784546461147305),(968,128655814025388),(969,105565330546729),(970,106114214781081),(972,972895731106570438),(973,3383639),(974,106390195055573523063545888),(975,292179541232660548004851425302),(976,3416445),(977,1031427680908943508),(978,576525631274623031),(979,84628017358724685541613588),(980,1818835),(982,2810137),(983,1540282755446104086),(984,93696104730989123407880214),(987,12544308438262644121620),(988,1053942930266751126),(991,130300450209876),(993,3394592769463879655455),(994,8117414155484147056661),(995,65287639638491247896166430),(997,139102986404021),(998,139102986444981),(1001,977365238222078024),(1002,2548021),(1004,100617260548231),(1005,16980123831),(1007,15101190334),(1008,3416405),(1009,2596435660676447550407540109213716),(1010,2596440612436604691929739217649696),(1011,124258102993065),(1012,972895731106521238),(1014,8006751703237483102272),(1015,139104597409980),(1016,6863004042621361627236),(1018,110512731136135),(1019,1013428676904665224),(1021,8633945523490613739689),(1022,106115489931424),(1023,1013430876934578336),(1024,824256599686299783),(1025,1053948427489345696),(1026,106115624304809),(1027,968384434159108228),(1028,16980418736),(1029,70376663851064),(1030,9335178535359059861685),(1031,9297978754048064987190),(1032,1139548159443640477),(1033,96721112801902981215027232),(1034,8590385205),(1035,972890232944377992),(1036,1053947328648847525),(1037,139101979771037),(1038,2793781),(1039,7416487434573743046788),(1040,13289054377),(1041,70376663556149),(1043,128655679742124),(1044,3514709),(1045,12544348966810663952413),(1046,7895931627206777421888),(1047,106114214822024),(1048,1031430429688012936),(1049,725165861937872960),(1052,70374583345208),(1053,1013428677374107801),(1056,1139548159779184797),(1057,13960323269),(1058,70730462455180858096132256),(1059,869294245496037512),(1060,106115624149152),(1061,7969862734086948462728),(1062,11611218056),(1063,8634058124478225891395),(1065,106114214838408),(1066,1139516820409262233),(1067,113812808843336),(1068,21270183535851542254136674022431539236),(1069,65289410570967669760229521),(1072,2596457951153051578161181973839901),(1073,93091568128783305247465492),(1074,5829855727766254919704),(1075,2072798),(1076,9003042535651304448173),(1077,1139539361270243502),(1078,7969898756286629200020),(1079,126035239624324992524320828),(1080,316950432568012042933312421917),(1081,2596457951153752739105010149195808),(1082,1139539361270186141),(1083,12544222866021097578525),(1084,869298094726373536),(1085,12617996332616766767159),(1086,119860123533485),(1087,1704109),(1088,1135035764260339916),(1089,16845750444),(1090,139105000005820),(1091,3121493),(1092,16980361406),(1093,9003042531802073956499),(1094,1098981675453816996),(1095,1139548157295493187),(1096,1053944578930188455),(1097,11363577185613537116185),(1098,38690238296523319187750941),(1099,38690238449674296438202388),(1101,1053948428361834670),(1104,106390194929471083625316381),(1105,2352987320683521464206593913700372),(1106,604185469744297626763353563304),(1107,14698397855),(1108,12544673243026936209490),(1109,2072766),(1110,6715326459403781218327),(1111,1053964370273730719),(1112,864782941971464232),(1114,7674606730971398152334),(1115,21270183520989007969540004267191205908),(1116,1031423831812767891),(1117,999901932889104518),(1118,14899699871),(1119,7969898756287098986644),(1120,125357748715560),(1122,1679536),(1124,1053942930065424534),(1125,12544348966810663755796),(1127,1126023616330735799),(1128,292188911588520833979833827348),(1129,1053948428361777309),(1130,16778772575),(1131,109413689344135),(1132,1876134),(1134,106115624198304),(1135,1053948427959009437),(1136,9335065929974206242976),(1138,1013428677844263072),(1143,75564874335441879479607453),(1144,106115154460838),(1146,15167725703),(1147,2064501),(1148,103366240837765),(1149,12752109740),(1150,125908041703600),(1152,1556659),(1153,1031423832416747653),(1155,12544348967910376710164),(1156,67102393539577835217404039),(1157,100617462079638),(1158,125357210992681),(1160,2596457951153752788644606385995844),(1161,124807187701924),(1162,124806717800596),(1166,15101141168),(1167,125356539822121),(1168,1099004218328064201),(1169,1139539361538744494),(1170,1876166),(1172,100067638190121),(1174,106115020202144),(1176,1867893),(1177,100067638255673),(1178,9334876759545986842757),(1179,125357748633630),(1180,125357748830262),(1181,15302459476),(1182,1540282755446382614),(1183,16913301621),(1185,15302295669),(1186,125357748813876),(1187,138553767559292),(1188,128655142756488),(1190,563014832392511544),(1191,6752319063033396625460),(1192,125906833506473),(1193,15168102569),(1194,15369429161),(1195,106114684674208),(1198,1130522268155822230),(1200,139102650876063),(1204,139104597016749),(1205,9335151508261925544124),(1206,1098981675453816980),(1207,139103120580767),(1208,138547122937940),(1209,9335043396581295685780),(1210,15168364745),(1211,108312969494662),(1212,8634103167071704154212),(1213,14430052518),(1214,767558489734897463723427094553),(1215,105561774104660),(1216,16980025517),(1217,70730204196258027646017668),(1220,122060220735638),(1221,15235530942),(1222,122060220735656),(1223,128657760198828),(1225,15705055409),(1226,15705153729),(1227,972895730972303496),(1228,1139544861982556347),(1229,76473782561669114498556078),(1230,106390195055573523063111709),(1231,128655813984433),(1232,1925342),(1233,1139539361538760885),(1234,1130537659036631188),(1236,9297978721614351212598),(1237,999917878962102422),(1238,8412688185645274824836),(1239,1589821251701473300),(1240,972891882211819653),(1242,626473224457558381117762609206),(1243,16778649759),(1244,186924762103875),(1247,118210990366889),(1248,986407080080064710),(1249,794796195459650296134503145528),(1250,35666780080896418227863572),(1251,981886983952621719),(1252,106390194929471083625586717),(1254,7969898762884168753285)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2080701,get4 s2080701 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2080701 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1aec0d7894d0e4d 0x1c5416585770042 0x1444278873d0aba 0x13b428a87510a32) (w 0x1a1402486e703b6 0x862b987150112 0x1284024c00b07cd 0x137c26c8415081e)) (q (w 0x138401d80210e9a 0x9fc21480b08043 0x1aea044c0f1018e 0x27439486850352) (w 0x1f2a05ac37f06fa 0x1c9c2db875110d6 0x2fe3a6826d04b2 0x9b405f87a50e4d))) (q (q (w 0x1d42af891d0aee 0x181438a80210e92 0x1a12010c0210e92 0xb1416587270382) (w 0x48626980a2817f 0x32c045816f0e81 0x1234350873d0172 0x2fc0bc85ed06fa)) (q (w 0x25343a8408b8e2a 0x17b42bb808b0197 0x1cf2045c715017e 0x265c091c7410f86) (w 0x1a140d480690d76 0x1b9c09087270116 0xec27f85010e72 0x1c5401084d308f2)))) (q (q (q (w 0x22c08387488117 0x15dc065802109a6 0x2fe38a80bf0bda 0xda404d827d05dd) (w 0x1d3412e836b133e 0x2fc39385730a5a 0x4269808b0e92 0x1e44177408b8042)) (q (w 0x267c44d827d1106 0x43a6825d04d2 0x2fe005884e8137 0x84265809b0a59) (w 0x83c12483748137 0x76c3fe889b04b2 0x106439c85050dce 0xec3a6809b09ba))) (q (q (w 0x14544cc409b8116 0x103c3a680488243 0x17b424180ca8093 0x4a61f580488197) (w 0x4a42be85b7023d 0x26c39382c50196 0x842f687150aee 0x12a43ad884e8137)) (q (w 0x16dc39c875111c2 0x4a426e857d09fe 0x15dc3a682c50196 0x24b440140cb8bda) (w 0x1c9c03a874d04da 0x22c04d87490196 0x86010803b0e2a 0x1d0435d80e70891))))) (q (q (q (q (w 0xdfc1be88e50956 0x1d3405f40758936 0x22c03a84dc8117 0x91c29540758252) (w 0x2fe27084f08137 0x2112065c4ff111d 0x265c1e88741016a 0x140437380690fee)) (q (w 0x1d3444284190e92 0x2d606587390aee 0xf1c069881b073d 0x1d044cb83a70032) (w 0x106405a8685013a 0x1d440658739110a 0x15fc2be82f10b2a 0x174c3cd85d5051e))) (q (q (w 0x2cc21b862b0c42 0xe041bd837f06fa 0x158c16082770aee 0x2382069c73d0dfe) (w 0xf1c08e839f02f2 0x265c1d3804300c6 0x2d4342809d0e82 0xdf421b862b0bce)) (q (w 0xb042bb837b06fe 0x1404373873d0ac6 0x1ce420c88850e92 0x12340b140b58196) (w 0x1a14350811f836a 0x2d2094c0bd0182 0x10dc310879b0b0a 0x41bd837f0252)))) (q (q (q (w 0x34c39e86ff0ac6 0x2d638a803b0042 0xdec1bf8189086d 0x1364212872681a7) (w 0x1a840da848d062e 0x34c05e80c10d0a 0x9dc01d80b505e2 0x1bfc2b187150582)) (q (w 0x137a05ac73d0042 0x122094c4150916 0x12626f84d90942 0x1214310879b00e9) (w 0x70409480490b66 0x2f406086850d42 0x1752024c5630aee 0x10dc06986210b2a))) (q (q (w 0x1d442db87270092 0xe041bd837f016a 0xb0413b803b0aee 0x8437f85630e2a) (w 0xb042bb857d0e7a 0x1c5401086ff0ac6 0xee1ff85b08043 0x262024c069079d)) (q (w 0x221203ac41700e6 0xa8a05ac585063a 0x1d042e087390bd6 0x5c416e80cb045a) (w 0x1e6c2ea82f11126 0x188406985bb0ba6 0x2f407285850c56 0xdec1bf8277099a)))))) (q (q (q (q (q (w 0x1d442b083d30702 0x1c5416585770552 0x52069c0210e8a 0x1d4406986ff0e9a) (w 0x1c5416585770552 0x15f2069c0210e8a 0x15dc05640e58b76 0x843a287150596)) (q (w 0x2b40698726815b 0x34e206852c815b 0x13ba056c0ad0e79 0x6541ae4129839e) (w 0x15402f83788293 0x54624e84c2829b 0x149a0a9c49d0fc9 0x9b41b787910a3a))) (q (q (w 0x22143a485010dce 0x16142dd87270e9a 0x843a285b50ea2 0x9dc160815a82d3) (w 0xc5c18886a10dfe 0x1c9c3a8816905e2 0x1d1438a85bb0b6a 0x22220adc73d0042)) (q (w 0x1a423688470f22 0x32c1fa87390926 0x2b4342874d0fde 0xc442b882c90dce) (w 0xb0437f82c50e4e 0x1cf42b0815b0afa 0x32e38a85770042 0x31c0b4c29506f1)))) (q (q (q (w 0x2b4342829d0046 0xb1439383110ae2 0x56c2be82c10dfe 0x1c542bb873d0ac2) (w 0x168c0d9801682df 0x5bc2a8827d0196 0x2b434285710622 0xb0437f82c50e4e)) (q (w 0x1cf42b0815b0afa 0x22d200bc7150aee 0x106c0fa8333011e 0x1ce414a885306da) (w 0x13fc1ee827100ca 0x8e43a4849100ee 0x57c14c87a307ee 0x6cc1878789019a))) (q (q (w 0x1c9c37f801707b2 0xb2416282c10dce 0x1cf42b0815b0afa 0x15dc01080010e9a) (w 0x5e05686850e2a 0x1de0d980cd02c5 0xccc22e81230d75 0x9b4034836d0272)) (q (w 0x74c3a484ff0e72 0x1c543a682990f46 0x5a2047c0ad0d0a 0x157438a80c7019e) (w 0x843a287510b6a 0x48a065c0ad0d0a 0x9b43fa83790112 0x69c27f86bb0e72))))) (q (q (q (q (w 0x1e8c04781d90e92 0x1a8423f80cb0532 0x1d14000871500ee 0x1a143a880170042) (w 0x222c0a6408f815a 0x48e0ed8573042a 0x1ce403481f510a5 0x32c091874909fe)) (q (w 0x1d34047889b04ae 0xaa2047c0ad0d0a 0x1d140478727058a 0x1d4438a85770042) (w 0x1b9c16482a8811f 0x15dc0108745011e 0x15dc16d87510e2a 0x843a287510e2a))) (q (q (w 0x32e1c98714811f 0x4ac39341238bda 0x1c5409182c50582 0x1cf2091c08f002e) (w 0x1a1438a8577024a 0x48c0478017015a 0xb0411380210e8a 0x1c9c12d86ff04ee)) (q (w 0x1d141bf81230b76 0x23c00b87150042 0x109c25784768247 0x11744cb840d0116) (w 0x13fc39c851b00d2 0x150c280857f0dce 0x15dc000838106fe 0x23c00b80ad0d0a)))) (q (q (q (w 0x9dc2af81230e82 0x354156408b8e2a 0x13f42a981ef0fd2 0x1ce422e83a709ee) (w 0x2b4342857709fe 0x1d0438a82c104ee 0x22e04585ff0246 0x1c9c18a87911155)) (q (w 0x1d143a685bb0b4e 0x49604780170042 0x22c092865d0e29 0xb140e8408b8abe) (w 0x843a285bb0e2a 0xb142dd8780824b 0x1aec17883110e4e 0x5e407d80f708d2))) (q (q (w 0x1b9c0a68139026a 0x1c5431586110a02 0x23c2b880010112 0x48c3a0808b0dfe) (w 0x843a280ad0d0a 0x49403b87268257 0x2b43428001063a 0x22c37f808f002e)) (q (w 0xde41d489ac80ef 0x1ce422e812b019e 0x1404373814d09fe 0x1dc350847d1372) (w 0x22c37f80890e7a 0x1d1400087490abe 0x1d0405686850042 0x14d437f40018246))))))) (q (q (q (q (q (q (w 0x1c5416282c10e4e 0x23c0008515002e 0x40ad80ca8003 0x12bc22840018bda) (w 0xa0c15c4017884e 0x1de20c83d08043 0x842045c5751045 0x15c09b408f83f2)) (q (w 0x32e2b1857c815b 0xaea091c5750af9 0x7e415c41258676 0x9ec2b9829e8257) (w 0x76c063829e829b 0x12a4433415b8ae6 0x5be11c81e682d3 0x5320b8c2d70af9))) (q (q (w 0x18c108414d83b6 0x149c12e89228313 0xab20d1c515110a 0x3431e41ad8f5e) (w 0x6e63b3800b000e 0x23ea0e1c34711dd 0x18f20e8c265104e 0xad20efc0c7019e)) (q (w 0xc1c44d832505c2 0x89e13d82990462 0x8b60ed827d0535 0x149a119c2570ff5) (w 0x8e62d3887504b2 0x96e0fa82590425 0x1a7a0f3c02703cd 0x914108428f863a)))) (q (q (q (w 0xa564358297042a 0x197a151c4e10fcd 0x219216dc19d0316 0x11ec2e642dd8336) (w 0x2c006865085c7 0x22aa174c693000e 0x1ebc15542ed904e 0x1e6c2fe80e10af2)) (q (w 0xcce1708224864b 0xd7e2d285a1047e 0x27020aac17b02a9 0x33c481417b884e) (w 0x3e4077860b06db 0xcdc3c7437984f6 0xdf61c584ee86f7 0x20021bfc0fd08a5))) (q (q (w 0x7dc30543818216 0x3e4077860a875f 0x76402f808e877b 0x9ec09583bd078b) (w 0x31c067860a877b 0x16dc4e1835c8793 0x158416b818f05f6 0x9ec09542fb8902)) (q (w 0x76400c821086bb 0x8440e988268033 0xacc00c860b0066 0xad200cc0a10dba) (w 0xd7400c82b383f2 0x13fc369401984f6 0x9ec1a682b287a7 0x21ac4a686de87b3))))) (q (q (q (q (w 0x53436d855f0dba 0x19ec2ba82d70032 0x2a408643e7877a 0x89415a82ef03ee) (w 0x15140e987b9104e 0x1b741f3829d0532 0xf6421e801904f6 0xef613d8513077a)) (q (w 0x91c30581d9041d 0x7c448582b50206 0x83a1ecc27b0702 0x182c0ec8935044e) (w 0x6436e82b90206 0x7e41ec827b0702 0xeba113c3bd0dae 0xbbc3c382b50152))) (q (q (w 0x7640e982250662 0x226c14e82990a8a 0x1b3c00c827b0dba 0x89c367837b044e) (w 0x7fc46c401984f6 0x89e2b086d48153 0x1b2428080a90db5 0x25d436b43af8032)) (q (w 0x15f21ecc575077b 0x13841ec8227844e 0x141436985010db6 0x8921ecc0190d92) (w 0x145409084ed03c2 0x15cc1d786dd10d6 0x1b2428086db09c2 0x8a436c43e78032)))) (q (q (q (w 0x16dc2da86cf0453 0x1b4c36e83e70dbe 0xf9e00c86c90a0a 0x25b415c82030791) (w 0x19ec36783791136 0xf9c1ec82d905aa 0x1b7428086db0ae6 0xebc00c86c904f6)) (q (w 0x93e0e0824e8033 0x1b621bcc8830ab1 0x16dc2da86cf049e 0x145402d424f8dba) (w 0x15c427f86db03b6 0xca42528888875f 0xf661628577011a 0xf4443583c90281))) (q (q (w 0x1064034825b0dd2 0x15c436e84ff0da6 0x244c03482948283 0xebc27686d3122a) (w 0x76c2b886dd0a2a 0x41a0a0c1410db6 0x140436986db0832 0x41e0a086c90a0a)) (q (w 0x506005800d0c15 0xebc3644295800e 0x117c36983af8a0a 0x38436b4107820e) (w 0x72c0e483d9055a 0x219a1e4c2cb0aee 0x1e9c36b83d9894a 0x210434b818f0172)))))) (q (q (q (q (q (w 0x18042ec82cb0b0a 0x1b34083867b0792 0x24720c7c6d50032 0x1b7428086c90466) (w 0x20342c483af0da6 0xf260c786cf0ae2 0x169c1e485150db5 0xf260c786cf0622)) (q (w 0x784112825d00f9 0x168c2a6858909da 0xc442b886dd0a2a 0xebc369818f0d9e) (w 0xca406b86b080fb 0x1ff41b78179035e 0x1b6c28086c904da 0x123434b80b900fa))) (q (q (w 0x1b542b083c908f2 0xb2c0c786cf0622 0x41c33d80190d9a 0x35e07082ac80fb) (w 0x234358832912c1 0x15dc113410792fa 0x41a0c7c0190d9a 0x63a083c1cb0392)) (q (w 0x1f603e86d90b76 0xdbc442826d1149 0x268c2b886dd0622 0x1f20c7c5850dba) (w 0x1b340c786cf058a 0x74c107407d8032 0x89e1f8839c831f 0x72c2b384230a85)))) (q (q (q (w 0x11ec3db43af839a 0x1b7c2db814a8793 0x6436682c500fa 0x226c116822487cf) (w 0x13b40fa85190817 0x15cc27081db041e 0x141436d86c904da 0xf9c36786dd09fe)) (q (w 0x83c0fa840a882f 0x1b3c36e826d0a32 0x15cc0ed84ed07ce 0x1024263440b89c2) (w 0x10a60fa84fc884b 0x1b742be85b50451 0x157400c86cd0aee 0xf9c367807d0dbe))) (q (q (w 0x1d0a114c4170da6 0x102c2e84439834e 0x211c03e86dd04da 0x1b4c165867b00d2) (w 0x1b241f386cf082e 0x6436682290592 0x15cc180822c8033 0x226c3c888dc80fb)) (q (w 0x1b62114c581125a 0xcec424422d8b6a 0xf9e2da86d90382 0x89402f81d50429) (w 0x7dc0f882330c16 0xadc15d82830502 0x20ea205c33b0dba 0x16d42be44178832))))) (q (q (q (q (w 0x103c0fd83b28893 0x264c29684f709f2 0x15f427085b70d9e 0x141427f86c90db6) (w 0x1b6421e86dd0da6 0x6436585690892 0x72415f80d6889f 0x35e00c86cb0396)) (q (w 0x6436585690af9 0x1b6422f8416857f 0x39c35882bf0b6a 0x6436582c1055a) (w 0xb0422781cb0392 0xa3215fc0190d96 0xebc160857d0b2a 0x72c15f85ff0bea))) (q (q (w 0x643658569038e 0xa0415a42bf8daa 0xbc4127857c875f 0x15a40e381cb051a) (w 0xafc36680190d96 0x20cc46f86ce849f 0x15f422486970b6e 0x93c2fc88291056)) (q (w 0x6436585690dba 0x1b5415f86cd0846 0x16bc2c68232849f 0x3543c5849b06ea) (w 0x1b5436e862f0816 0x1b3c19d82d10d92 0x64365824f059e 0x1a5a20bc2bf0d9a)))) (q (q (q (w 0x105c3f0882b11be 0x1b3c36a84230dba 0x1b3400c86cb059e 0x21c220bc24f057e) (w 0x1b643588697093a 0x5e40e081a70366 0x1b2436783e7082e 0x1b2c12782d1059e)) (q (w 0xafc36686d50032 0x30424088b6849f 0x15a40e381cb05fa 0x15f215fc0190d96) (w 0x175441484350b26 0xb4c32985f30bf2 0x108c127867b017a 0x7340e585690daa))) (q (q (w 0x1b3a127c0190d96 0x14b21f3c5bb0fb6 0x1b74455834b03a2 0x1b4c1f386d90832) (w 0x1b3412786df09fe 0xb4c2be85fd01ae 0x35e00c86cb0ada 0x15fc36f813b0db5)) (q (w 0x35c28086c883a3 0x2f421a847903a2 0x7340e585d5049e 0x108c00c86cb0ada) (w 0x13ac23c88a881af 0x15bc28a84e10b42 0x1b2c2b685010db6 0xca404644178032)))))))) (q (q (q (q (q (q (q (w 0x105c36f44498d9a 0x72c2ea857f049e 0x64365856d039a 0xe4367444f8846) (w 0xe6178832906aa 0x6cc1aac8790465 0xdda22bc6dd10aa 0x1b640e0835586aa)) (q (w 0x115c21a869708fa 0x15b436e82f10512 0x1012144c0190d96 0x1b3c16086cd0dba) (w 0x101600c86cb059e 0x6cc36c88770d2d 0xb3c36784050382 0x1a5a232c0190d96))) (q (q (w 0x643658877092a 0x115c224837088d3 0x117c3ff4449862e 0x13fc237c6d308d7) (w 0x30421a847903a2 0x1b640e084490d2e 0x64365856d08d2 0x1da224c6df08ca)) (q (w 0x1b4c03bc06908be 0x11e41c581d109fe 0x1b2c2b68435086e 0x145411c41d18032) (w 0x11ac36984ff0db6 0x30434b81b5091a 0x1b3c2dd86d903a2 0x1b7422786c90892)))) (q (q (q (w 0x17542fe824f0dbe 0x1b2c2b681cd0396 0x35c33d84230032 0x70441186ce83a3) (w 0x1b6a224c0190d96 0x113e23583d387a6 0x1a5a224c4490276 0x11e424684350182)) (q (w 0x11ae00c86cb0ada 0x1b7c2bf84490cf5 0x7340e585d5049e 0x35c00c86cb0ada) (w 0x1b7c211846b03a2 0xc5c22b4449849e 0xb3c36486cd0d9e 0x6436582d10582))) (q (q (w 0x11ce22f88be862f 0x21dc34b83170af9 0x19ec0e884490db2 0x108c12786df01ae) (w 0x35e00c86cb0ada 0x71c0e582890525 0x1b24367856d0dbe 0x19ec16086cd05a2)) (q (w 0x74600c86cb05a6 0x74406083170d2d 0x15f441182d30cf6 0x15b4211824f0dbe) (w 0x19ea0e8c0190d96 0x6436582d308ca 0x1b242c284168513 0x1414237444988d2))))) (q (q (q (q (w 0xdc4173823288cb 0x58c23286c910aa 0x6cc22486d908d6 0x6d422744498dba) (w 0x1b642c2888508d6 0x1124367444f8b76 0xbc434b844f0166 0xa44146867b0182)) (q (w 0x17cc0e882890ca6 0x1b7c0e381cb01ae 0x1b2c2b68423049e 0x221436d40d78032) (w 0x11cc1e941d18a02 0x16ec36c8885036a 0x23436684570d9e 0x1a5c0e886c90072))) (q (q (w 0x19ec05980c105e2 0x72c3298291051a 0x64365856d038e 0x9b4178836e8073) (w 0x1a5c06082930676 0x1b34367867b0366 0xb3c16984050d92 0x72c01c82d10582)) (q (w 0x64365856d038e 0x1ac424e88a08073 0x5e40e081a70db2 0x1b7418b869706aa) (w 0xb0436682d10d92 0x6436582d30cf6 0xbc40608292811b 0x19ec18b808d0d2e)))) (q (q (q (w 0x15f441182d30d9e 0x175431c857f0072 0x18843f086030ba6 0x71c0e580d70c56) (w 0x108c12786df039a 0xe600c86cb0ada 0xbc434b848d0b49 0x72c148828d0182)) (q (w 0x64365856d038e 0x1b742c281a2811b 0x15d401c86d481af 0x127c00281408073) (w 0x1b5c36e848d036a 0x1b7414a40058072 0x1b4c01c83bc8283 0x15bc36d854709fe))) (q (q (w 0x1b5c07e840a8347 0x1b2416786cf0072 0x1b2c16086cd05a2 0x3c437a41cd8032) (w 0xe40fe86d683a3 0x1b342bb82ac849f 0x72c0e480d501fa 0x12144c0390dae)) (q (w 0x12340da84a302b2 0x3042a7869708a2 0xe436b86d5011a 0x71c14682f10522) (w 0x72c00c86cb0ac6 0x56606086d4800b 0x141436d824f0da5 0xca4455424f8a02)))))) (q (q (q (q (q (w 0xa540ac8532852b 0x1b2413688550d2e 0x1b2c0e381c9049e 0x5663ed86cd0032) (w 0x1b62127c51b0fdd 0x17fc2fa800501ca 0x158c0e485770c8e 0x502002c0190d96)) (q (w 0xd2c259835f07d6 0xbb42d584af10fe 0x1b5c36e85851156 0x1436683178072) (w 0x56436781cd0346 0x25ac4554005852a 0x56636e85bb0d9e 0x161c34b89c7023d))) (q (q (w 0x1b5404680c10b12 0xbc42be81590db2 0x17d4148828d0166 0xa2436685ff0aee) (w 0x73400280fd01ee 0x1b5c0e381cb0346 0x6436585630072 0x35c27f86da800b)) (q (w 0x116c36c85bb0d9e 0x1b5c002845d0da6 0x112c27b408d8072 0x1b5c18b85470b56) (w 0x16142bb86cd0072 0x9c1ce4005800a 0x140e6857c81af 0x643658563011a)))) (q (q (q (w 0x23616980ca800b 0x19ec08fc0190d96 0x194c36a4159800a 0x68e00c86cb05a6) (w 0x168436e851d05d9 0x158c05e843508f2 0x14e436a80190d96 0x16140d185f91052)) (q (w 0x1433d85770d9a 0x7342a38952839b 0x20a436a84170d92 0x1b342c281a30bf2) (w 0x19ec0ac85390aee 0x26fc3644159800a 0x1b5c27f85010da6 0x14742d341cd8072))) (q (q (w 0x22241a5882710ea 0x1b5c36e848d094a 0xf9c36c42898072 0x68a0acc1590512) (w 0x1b342bb81070faa 0xb4c01c86d702b2 0x6436580050cf6 0xe417586d6820f)) (q (w 0x202436d41598b0a 0x1984364826f09fe 0x64408e804b009a 0x158c14885f90bb2) (w 0x2dc16981c70396 0x6436581070d2e 0x1433d81590db2 0x14cc0e686cc8097))))) (q (q (q (q (w 0x22ac0fe83290db6 0x1b4c01c86d70392 0x41c34b80b70096 0x19ec0e380190d96) (w 0x1b4a002c6df000a 0x7f4025c6c90a0a 0x1b340e686db12aa 0xe436b88230aee)) (q (w 0x142db80190d96 0x6440a86ca809b 0xadc140899e820f 0x1b3419d80fd06ea) (w 0x13436786dd020e 0x1b5208ec0390dae 0x4740d98697057e 0x47602686cf000a))) (q (q (w 0x10540a0858b0b55 0x70422d84dd11ca 0x4742da86d9094a 0x1b5c02686cf000a) (w 0xca4299411d8072 0x72446785af0d9a 0x129400c86cb038e 0x13b20acc0390dae)) (q (w 0x14641348373046e 0x13436786dd131e 0xcec29986cc8347 0x15142a681a30652) (w 0x2f427f86db02b2 0x129403f86d30daa 0xe436b81c70392 0x47433d804d0d9e)))) (q (q (q (w 0x1a5a03fc0190d96 0x15fc1b9886111a6 0x263c2d7821904d2 0xb4c0e386dd0396) (w 0x64365811d0cf6 0x16d408386cd0676 0x1b3c002807f0db2 0x267c4624159809a)) (q (w 0x13436786dd0b1a 0x56425784b30282 0xcec2d680390dae 0x1b642da81070d9a) (w 0x134367800500fe 0x15f40dd822c80ff 0x15dc29980b70d2e 0x724194833b0d9a))) (q (q (w 0x1b2c1698563038e 0x12942d840198032 0x1fc00c80390dae 0x1b3c002811d0cf6) (w 0x254c0254107809a 0x1b5c2bb86cd12ea 0x1b642da811f0072 0x642d6854d020e)) (q (w 0x1408e867b00fe 0x742002c04d0d9e 0x117c374401988ba 0x12e2b781208073) (w 0x272026c5790e7d 0x15d4072407f8af2 0x41e00181ec813b 0x271208ec5670b99))))))) (q (q (q (q (q (q (w 0x15c44cd411f8aea 0x5062b285968243 0x420acc5790359 0x9fc0ad41a385aa) (w 0x41e02c810682b7 0x26b20d6c3db1329 0x15f20e3c3cd004a 0x3402341c99262)) (q (w 0xac446a878a808f 0xa2a0e5c55101aa 0x11e41788435103a 0x20420e6c5a10b46) (w 0x5620e8c587090e 0x35a0acc5fd0f36 0x1eb43c541ed87de 0x221c465422d822e))) (q (q (w 0x159c29f85410b36 0xb2c07081188513 0xa463bd89788517 0xa5602a81f70421) (w 0x4ce07880c70265 0xac62ba85770e39 0x58c126823d0665 0x58e0ba817302c2)) (q (w 0x5ce019803708a9 0x85a11ec0050b91 0x140224217800a 0x11623684b8800b) (w 0x93602a81f70425 0x8b215fc4f50571 0x1952175c57901c2 0x1dd400680070016)))) (q (q (q (w 0x146c2098524862f 0xd2e0ca899c8667 0x13f21aac6930029 0x78c27743739122) (w 0x60c06f822c83c7 0xf4e22e885a877b 0xaec46481f10c61 0xf9e120807883e3)) (q (w 0x10162b682f50d45 0x14a1f1c47b07c5 0x9b437b440b858e 0x106429244178a02) (w 0x168a225c50b0893 0x113e285850f0ade 0x35e27580d709d9 0x1d7413685050ded))) (q (q (w 0x35a225c44b08a3 0x35e286850b07b6 0xb0437b89550e45 0x1dfc2da857d05a2) (w 0x1dec3b7844f0aea 0xd94286841712ea 0x112c18b84510ac6 0x112e1f083df07b6)) (q (w 0x5f201bc0370765 0x10427b417d8a1a 0x1146286844f89f2 0x182222bc49b1341) (w 0x8c14e8559014e 0xa42232c50d0a1e 0x112c3878573082e 0x11941ef83db07c2))))) (q (q (q (q (w 0x112c387836508a2 0x25d406b877a87b7 0xf6c2a5850d082e 0x172c22b893c81af) (w 0xb2c07082ab0c02 0x81427c43e18aee 0x1a4c067829902fa 0x182406b876f07c2)) (q (w 0x9fc13d872308a2 0x1c3c3b383db04ea 0xca428682210896 0x3f415c40d786ca) (w 0x35c28785ac82fb 0xab42a0807e81af 0x15f42b08766855b 0x13b40f384ea86cb))) (q (q (w 0xf6e04a801083cf 0x14921f0c5050eb9 0x1bdc28583e10836 0x35c110821d04e6) (w 0xd442568774843b 0x1dec3f884ec84e7 0x143428582230442 0x105e286895287c3)) (q (w 0x202c387855b07c1 0x1fa1f0c8230afa 0x105c391444b8bc2 0x143402084f888a3) (w 0x1dd42dd83e088af 0xb144d0821d094a 0x11442bb80d70e6a 0x8741ef84570766)))) (q (q (q (w 0xf8628684f687bf 0xb143b7857906c9 0xf7c20b8723074e 0x35c39a821d07c2) (w 0x16ec13985ac86cb 0x88c110850f06ca 0x105c4d080d70e6a 0x9ec15a40d7843a)) (q (w 0x17c0ec8210843b 0x117403383ce8443 0x9ce0cd83608447 0xb3201ec0410079) (w 0x142c293436188f6 0xac15640d781ae 0x4f2015c0e1005a 0xf04277402d85be))) (q (q (w 0x39c3d7804c827b 0x741ce404d893a 0xb7e22e886c855b 0x1f84202854110ed) (w 0x106423143658ba6 0xa3a1efc3cd0796 0x1e1434f428f8622 0xb404f43e18d3a)) (q (w 0x36413c818d0302 0x17a42eb823d009e 0xe341c8802b07aa 0x1e9c145808307ca) (w 0xfec2b08435086e 0x3843c5842300fe 0x25bc35c402b8aea 0xee430b402d8e26)))))) (q (q (q (q (q (w 0x111408c83fb0026 0x10dc1f2878b0106 0x1a52009c423086a 0xba2027c67f06aa) (w 0x1e14392407f8942 0x27e10184fa8107 0x175206cc27b0571 0xbb208cc5090a0e)) (q (w 0x35c413418d81ae 0xcac1978216847b 0x1cdc06d873284f3 0x15840d1809c8517) (w 0x7e00f816e85db 0x1c2a0b7c0f90c95 0x111c1b8432b91b2 0x13aa197c0d70382))) (q (q (w 0x35c3c8435589c2 0x89606b8224871b 0x17421c8c0d71089 0x35c43a43b981ae) (w 0xc1e06b830687ab 0x234a1f2c0d71135 0x35c44043fb81ae 0x105e06b8818880b)) (q (w 0x22ba228c0d710d5 0x35c4a4445781ae 0x1e06b800688c7 0x32005c0d70015) (w 0x35c3ad400d81ae 0x11a606b899288cb 0x263a090c0d70241 0x35c223446b81ae)))) (q (q (q (w 0x5606b8014888f 0x267a042c0d70109 0x35c114446f81ae 0x11d606b89a28453) (w 0xd7a23bc0d71305 0x35c119435f81ae 0x8e606b82388467 0x10e20b1c0d702c5)) (q (w 0x35c023443981ae 0xdce06b8372808f 0x7c2246c0d71121 0x1c34340d781ae) (w 0x1c006864e83e3 0x1256006864a8923 0x2cc05c83190531 0xdc412b83fa8633))) (q (q (w 0x125e0dd833b06ea 0xe3224fc7950d69 0x128e1ba8377061a 0x9841f2838d06e1) (w 0x7c2130c4a304ae 0x13b20f8c00d0016 0x13ba1b8c1d70a32 0x852251c1d70a32)) (q (w 0x2012253c39d00be 0x34309447588ea 0x8cc1ba44ab800e 0xc4423a44cb871a) (w 0x115e4db845688eb 0x167a266c06f0051 0x14fc14644cf85ee 0x1c005849489a3))))) (q (q (q (q (w 0x6d60da8472892b 0x1fda239c4d10b35 0x19fa268c45f00d2 0x134e32086770182) (w 0x1a0226bc0bd0d21 0x242226cc2d7058a 0x98226dc225069e 0xc4c26544dd8376)) (q (w 0x892181c7fd0606 0x4a189c25904ca 0x15d42b0802b01c2 0xae06f81548027) (w 0x22320aac1af0d6d 0x8920d7c57303b6 0x1c421a1c3490686 0x8f406b40838106))) (q (q (w 0x12c425b822a81af 0xc24189852a8693 0x146c2d085a307d6 0x8f2265c5710b0a) (w 0x4fc0b144df90fe 0x58e13d8800827f 0xc5a27dc2511025 0x1c92283c4b1096e)) (q (w 0xa0c095416f82de 0x142e13285268a13 0x1242255c00b0955 0xcc411244918016) (w 0x143e05c89068a1b 0x144e09585550fcd 0x1c7a009c2cb0025 0x3b409f415582aa)))) (q (q (q (w 0x4fe19b850c81db 0x1caa286c4d10e55 0x207c289452180ee 0x6d606681b48a27) (w 0xdee13d837b07c9 0x70e11288830385 0x18b2212c19d0849 0x39c299c49d0316)) (q (w 0x33418382988a6b 0xce62bc83388a7b 0x13c42768025044d 0x9f40e98224844f) (w 0x18b22a1c29d0532 0x32434e454f830a 0x12742a740c98c9e 0x145c1ca84ee8a9f))) (q (q (w 0x1e8c48982268ab7 0x7e427a812a8abf 0x160646b83848acb 0x1064268839100ed) (w 0x160e1a385f68723 0x18d21b0c5b906c1 0xc0a2c9c0ef01f2 0xfec3fe41bb8376)) (q (w 0x6cc1fd83768607 0xc0e0d983028b2b 0xc0c19f825706e9 0x13d415a42578366) (w 0xe3e1c7878a8607 0x149a1a7c34f1155 0x45a185c30b0626 0x66431241178bbe))))))))) (q (q (q (q (q (q (q (q (w 0x16ce28e838c8b2f 0x1f8444984e9086d 0x1e2c319862f0ba6 0x2f42b6842301c2) (w 0x22ac28e823c886f 0x16f612284fc89d3 0x11a445585b30a4d 0x170603488468b67)) (q (w 0x170e1cc81e509e1 0xe54023840d0a5d 0x13b4275858708de 0x1bc42808772808f) (w 0x17262b784988b8f 0x2214025854d008d 0xe3a023c5150ade 0x12e160827701ce))) (q (q (w 0x1c2c2e6c5010dc1 0xe640ee80be8ba3 0x17561f5852e817f 0xc542ebc38d1155) (w 0x1c0058634862b 0x158407145db801a 0x38406f815481c7 0x1764414801282ab)) (q (w 0x17e42fe879b0232 0x108c13b85a90be6 0x149a009c5610aea 0x76c2af411984da) (w 0xa9400080128abf 0x8bc2934001817a 0x145427084ed03ce 0x140439980138ade)))) (q (q (q (w 0xe9427e41e7840e 0xfbc11c87468b53 0x13ac0ee839d07d2 0x14542b784e10932) (w 0x1b941da84ff0e66 0x15d402541dd83ce 0x12c23187128097 0xccc19483490d72)) (q (w 0x1bf42d588ab0936 0x1b9434180690b0a 0x16cc0ee872b03ce 0x5b6160816c8473) (w 0xed60c6851d0a15 0x16ac24d84370e26 0x79c37286fd0aea 0x10de11c85b30b0a))) (q (q (w 0xac35c83490059 0x1a7c315855b0bce 0xc2c21a81cf0002 0x221423c81cd05e2) (w 0x1ccc145856f0a2a 0x8e416980bd086e 0x1bf42b085910846 0x161439581e70dca)) (q (w 0x13e2000c5b303ba 0x7ec27e402b891a 0x33c06386450756 0x1a0c034825b0a86) (w 0xc62016c6e50ae2 0x16a429681f5041a 0x74440d822b081a 0x14ba0e6c0b90d3e))))) (q (q (q (q (w 0x34c11584130a36 0x7762c385890626 0x16940e68479023d 0x1b940ee8571005a) (w 0x11f40bf84c0805b 0x24742968731080e 0xb4228828f04b2 0x39c30e879b0c6e)) (q (w 0xd240c686b90e26 0xccc4c085ab0936 0x13fc372872b03ba 0xb600085b30a02) (w 0x161c115840d0a49 0x16f208fc515110a 0x11442928527077e 0x13842758395023e))) (q (q (w 0x14542b885050e56 0x1b940ed805a823f 0xb43998515023e 0x600085710b66) (w 0xd6a016c31f0319 0x12c4255411f8c1e 0x7360cd82ea831b 0xf9a0eec2e10641)) (q (w 0x9ec1b641e787f2 0xa2e2b985c28473 0x219a0b6c56302d9 0x16e41a5428f896a) (w 0x70e18381c285d7 0xe42185c569099d 0x159c171431988be 0xa26240828885c7)))) (q (q (q (w 0xe3a18fc5730abd 0x15e429a43218af2 0xaa62ba82a88693 0x153a076c0c501d9) (w 0x204433b40df81be 0x4821a5c47908fa 0x76c2e44121868e 0x73616181cc868f)) (q (w 0xcb407382bd0641 0x1d3c1ce427784ee 0x138402d84eb03ca 0x22aa15ec5150ae2) (w 0x4862c2834f0242 0x25ca0a1c14302e9 0xe7c218802708f2 0x92446c40278716))) (q (q (w 0x91c23685b082eb 0x145419985270926 0x221422880b50276 0x2e434c40b58b0a) (w 0x30434e413b8cfa 0xc8622885428587 0x23021a7c7010dd5 0x1414379436d8e02)) (q (w 0x112405a438f89fe 0xbb400043918a2a 0xa4428084aa85db 0xbb42e381690942) (w 0xd3c2c285ab0666 0x247c37142ed871e 0x4e00982ec869f 0x1bc405a85050eb1)))))) (q (q (q (q (q (w 0x68c2b08013013a 0xada05ac2ed0002 0xe4415e438f8aaa 0x4e05a82ed0026) (w 0x2d6189887d0055 0x1b0a15ec3b51265 0x1c7c19982770a0e 0x16ac1da87590936)) (q (w 0x1c243b984ff0b0a 0x4c15e88390b76 0x12c34342778002 0x1194003800d0d7a) (w 0x1284256849b0922 0x105428d85248097 0x5a419483b50096 0x9dc2c288ab0b56))) (q (q (w 0xb5c33f404b8026 0xaf628a84c884ef 0x1ada025c0130096 0x48436142ed8242) (w 0x15d41de82ed039a 0x16ac24d804b0002 0x48433c41cd8b0a 0xd2c34085bb0692)) (q (w 0x108c26c81cd0d1e 0x7362c2804b0002 0x1adc4da818b0fc5 0x15842be82c50e3e) (w 0x11e412d835e85db 0x39c3ac88d100d2 0x1dcc38f86c309fe 0x108c09082ed0b76)))) (q (q (q (w 0x15c400085610aea 0x16142d5849b1156 0xed40258013039a 0x15d43d241cd8026) (w 0xd7e2b082ed8b76 0x1c7c35b89b501bd 0xe462ba842301c6 0x12e402183a507bd)) (q (w 0x177c310811b004e 0x60c18e81d10eb2 0x1aac27f832501c2 0x16ec3b9871f0d86) (w 0x108c21e80b90722 0x126c059804b0ac2 0xd22013c00109b2 0xd2c34086790b76))) (q (q (w 0x421180270d1e 0x15c419040018096 0x1a42008036804f 0x4013825b0852) (w 0x4c21e84cb0242 0x16142d580b30096 0xed40e688ab0652 0xc4c40440018026)) (q (w 0x17242a688850612 0x4c000804b03b6 0xe241c284f68003 0x34090c007004f) (w 0x132c25084a908ca 0x12c00985850b56 0xdc1b940018002 0xe22009c21f04b6))))) (q (q (q (q (w 0x12e005800d000e 0xad42aa82810055 0x9da0e6c1f9047a 0x158c38241d1859e) (w 0x21e043817684ef 0x5de24184890371 0x1f9a123c2470449 0x23a184c389070a)) (q (w 0x3fc184834303aa 0x15d4046431d820a 0xc8607088ac811b 0x24a192c0ef0a11) (w 0x15bc02d40818102 0xd2620083b28127 0xa6a1a5c06910a5 0x1e6c026437383a6))) (q (q (w 0xbd434e404d8bfa 0x86c1a843918e26 0x56408b43518432 0x56625085aa822f) (w 0x5b2068c34101a1 0xb5c37e40b7816e 0x1414376416d85a6 0xe7e000893a873b)) (q (w 0x17f43cd83a10895 0x46c0f785df09fa 0xef607085790b32 0x1bb400085050ea9) (w 0x1efc08c43bf8002 0x138c2c885bb0e5a 0xe7c0008763077e 0x5dc20785248233)))) (q (q (q (w 0x42c887bf01b6 0x46608c839f09c6 0x25fa0bbc5010ec9 0xe7e00087630b66) (w 0x16ac25083330371 0xe7c08c858502d2 0x70418c41198002 0x5460c581508373)) (q (w 0x892026c04d0c6e 0xb04065425f84be 0xe7e27f87328633 0xefe1f683e909d5) (w 0xf7e39984ff0e55 0xf9e2068413000d 0x195210ec1f90439 0x3f41db43e980aa))) (q (q (w 0x13dc43e8224876f 0x15342c5858d0202 0x103619d84690b5a 0x10d221bc9b10705) (w 0xbbc237444990c6 0x67426242ef86de 0x13dc02082048897 0x13fc3b6446589f2)) (q (w 0xb04340446d8eae 0xb2c37d448385a6 0x892249c4830cfe 0x13fc34841018202) (w 0x13fc3ab44998d12 0xb5c16587128983 0x65c0c1865e8993 0x1ae40c08666832f))))))) (q (q (q (q (q (q (w 0x43834197832e 0x17ec37744cb8e0a 0x9de2b08276899f 0x13ae2ce85310b3d) (w 0x2da283c3ad09ed 0x8842c940b785fa 0x2362284c35d03f2 0x13aa020c9250082)) (q (w 0x284086450b8a22 0xa5402f8308821b 0x147619281f90422 0x1d8a1f4c05f07d1) (w 0x12bc0f845318002 0xf421b45358966 0xe9c00c845d078e 0x24e28a8092807b))) (q (q (w 0x12fa1e3c5851109 0xb043d84437935e 0x157444b857c8a87 0x156e0b6857c8a9f) (w 0x6ba029c2d900a5 0x193c309868706f6 0x6be16582d905a6 0x162c2c680b509ed)) (q (w 0x1fa05ac5ab0a9a 0x165a03fc3ff082a 0xf1432643ff81ba 0x1c1c1ae832501f2) (w 0x1a34162871d059e 0x58a1e2c1a305ae 0x15042f7416381f2 0x159c2e282930a7e)))) (q (q (q (w 0x17d43d084728527 0x14fe1d6892488e7 0x59a076c19f01d9 0x83a0b0c1610646) (w 0xd9431c432384da 0x94c13943658c7e 0xbc002821704f2 0x18442f387a105e6)) (q (w 0x1e7435a863f0c72 0x1c3437f849b096a 0x1623d85b90336 0xbe23b83a3000d) (w 0x165210bc47b0e09 0x16b2129c1b312ae 0x9e619f82738b16 0x1e34462820503e2))) (q (q (w 0x103419584690082 0x1744282870309c2 0x1c0a179c2070a02 0x14dc437432b8a0a) (w 0x145c1aa43a38c1e 0x249402083b288ef 0x157e36886fa8a83 0xff42bcc7a90f31)) (q (w 0xccc29a85aa8b0f 0xf32199c4cb0b0a 0x106c2df458992ee 0x165625988668b27) (w 0x1c0a028c0510101 0x206385833309fe 0x1666235831512d1 0x167614181030571))))) (q (q (q (q (w 0x37a2cfc4230e09 0x1a2206fc47b0846 0x16a638186a5019a 0x117400c83a70b11) (w 0xcf607b833c8b13 0x91e1708231048d 0x27a2dec54709f1 0x10ac2c745bf8756)) (q (w 0x9ec170829c8857 0x163c05587868b1f 0x9ec1bc8573014e 0x86c10f857309c2) (w 0x1e342c5800c8157 0xa8405382270ab2 0x13c427683f1047e 0x13840ff822503c2))) (q (q (w 0x13e4055857304f6 0x8fc15040a789c2 0x2ae2b981e109da 0xa84112842d05c9) (w 0xecc113851907ba 0xc0f2828b09da 0x2a410183850ae6 0x9ec27084f909ee)) (q (w 0x16fc1c14003814e 0x2ac2788025044e 0x15cc13d84e103c2 0x15cc03d40ab814e) (w 0x27e1d8809e80f7 0xe6c00386290201 0x2ac1c281e509e2 0x27c053857304f6)))) (q (q (q (w 0xc49283ad09c2 0x7941cd84f28007 0xf94434409f8ae6 0x1a0a053c573027e) (w 0x3e43ec40ab8346 0x19c40c386c281f3 0x225406082888203 0x19fc287869a830f)) (q (w 0x105a0ffc7110e0a 0x4ac15d82130502 0xf32101c51d00d2 0x80a10dc3850706) (w 0x7b4049420383f2 0xc1a0f6c51506aa 0x1e8c3a584f903ea 0x13842b981db044e))) (q (q (w 0x15342c6802a843f 0xa0605a86e48057 0x161a144c30d06e5 0xcdc053428b8966) (w 0xa86123852c814f 0x61a15dc4b30af1 0x16dc411418785fa 0xb1e16383fe85cb)) (q (w 0x4a19bc56908e5 0x38408b40138432 0x8662848702822f 0x251411081630c3d) (w 0x13fc15181f9064a 0x89c3a541638432 0x76c21484e10a7a 0x58c37d89390ae6)))))) (q (q (q (q (q (w 0x1bec0ed893882c7 0x11340fd82110aca 0xde0b183b3006e 0x80e034873b0405) (w 0x80c0038411072d 0xdc22f80690942 0xd4c16282cf0952 0x80e21e800107b6)) (q (w 0xe2c21f811d0c5d 0x104440b83d10742 0x1a7424084a10922 0x1c9437d81b5101e) (w 0xdc034845f0406 0x108c0008575087a 0xb3c162857b07b6 0xde254849b06a6))) (q (q (w 0x73405085bd0c45 0x18c1eb851303f2 0x1284174846300b2 0x74413d82d707b6) (w 0x18e01b84a909b2 0x1a2427f80030d21 0xdc0e884d900c6 0x2fc10d403785ae)) (q (w 0xdc05a40638262 0xa541c2403787b6 0x2fe11c815b03b6 0xc34246411d89a2) (w 0x23e405281ae8263 0x4c42b982990536 0x8cc1078215006a 0xd61ed81db00fa)))) (q (q (q (w 0xcc409f8233031d 0x83a052c1f9043a 0x8f40e982651162 0x1a0c26482cb043a) (w 0xf82098c3db012a 0x55408a87250902 0x108c2b080010596 0x1fc296411582f2)) (q (w 0x2cc08a807f816a 0x211c08782990086 0xd041b3836903a6 0xcec26e8261071a) (w 0x10f401b81310976 0x11a403f410f87b6 0x1fe01b813107b6 0x24e408ac26d1239))) (q (q (w 0x4c403f82cb006a 0x201201ac3db006e 0x4c4087803506f6 0xdc201ac03707b6) (w 0x35c15b838f0a96 0x16bc24d893d01aa 0x166c273857f0d22 0xa4c3cd865909d6)) (q (w 0x120417e86211052 0x134c33b833b1196 0x1a5433f81bb0906 0x15ec21185610002) (w 0x49203fc3db006a 0xcec0fc82b30396 0x125c0ff86210f36 0x1fc16582d30df6))))) (q (q (q (q (w 0xd41ed80010aea 0x1fc0b6868280ff 0x25da01ac037006a 0x1484395850d0756) (w 0x1ccc28e832509fe 0x14740eb81cc80ff 0x1bf4160871300fe 0x43e01b803507b6)) (q (w 0x1fc08e80bf02c5 0x18a03fc287054a 0x15cc10f806908be 0x39c3e3406382b6) (w 0x18843cd844501aa 0x6d434f84810862 0x1fb41c583a10782 0x13fc290850d0e56))) (q (q (w 0x1fc38980630e66 0x15d425d8737021e 0xf6c21185610002 0xf6a01bc035006e) (w 0x147449c40638372 0x8944a282370582 0xb84207801307ca 0x9b41ba83770542)) (q (w 0x18e1ed81c100c6 0x1fe0eb84a70945 0x105403f80130449 0xddc15082e1081e) (w 0xf6c0e0826d06ea 0xd401b81b900c6 0x20e4009c43d07b6 0x1a5405e8710806b)))) (q (q (q (w 0xcdc2888128806f 0x1e841c5842f0616 0x8dc0b3406385ee 0xc8a00fc01f02c2) (w 0x1ec0ed807d091a 0xe5423b407d89c2 0x2fe1c2892480ff 0x43e006800b000e)) (q (w 0x1e3408785170a49 0x56208ec4e10832 0x47608e81258b16 0x1be2094c23d075d) (w 0x1b92098c77d0a02 0x16dc2968469121a 0x210c202413f8262 0x1de20c813f00ee))) (q (q (w 0x1a0c0aac4690a59 0xd403b86950b6e 0xd608e84190002 0x59435785b70d3d) (w 0xc8411680b30172 0x16b411e82a105ce 0xfe41fa81970056 0x21fc189849b095a)) (q (w 0x2d420285930a4a 0x15d409f81150a5a 0x47420c80130002 0x91427c402b806a) (w 0x15f201ac54d1106 0x4c2ba85610056 0x43c27f82908057 0x21fc20784150bb6)))))))) (q (q (q (q (q (q (q (w 0x16dc1ef4077824a 0x251c1dc84690afa 0x15d421e84a90a82 0x1dc00985610002) (w 0x5d444140138056 0x2d42d585b106da 0x4e01580770026 0xae3af85050df1)) (q (w 0x43e38c80030e05 0x45637180030dc1 0x87a087c10f0a0a 0xdfc327411d80fa) (w 0x1cba09fc385070e 0x13c20acc72d0026 0x3ec32a415b8732 0x3c4058416381e2))) (q (q (w 0x16dc0c340b1828e 0x67c0a14147859e 0x92c23241438962 0x81c09884e111b2) (w 0x1da4009877082cb 0x94410a416788b6 0xa9c2fe860d06b2 0x88414c81ef05e2)) (q (w 0xcb416280cf03b2 0x4c20b6c7370e4a 0x17f415582751206 0xa6417883590c1a) (w 0x5d619682c50aee 0x9540ba81e50261 0x3f4392816d0df2 0x5e406a80130ee2)))) (q (q (q (w 0x6a436381bf0cea 0x33c09c81c10e6e 0x11744d5416782ce 0x1c420b6c4b501ee) (w 0x443928737014a 0xb6416582d705a6 0x70a0bac839014b 0x1b1c17f81a104d2)) (q (w 0x20a0c7c49b093a 0xe32041c0d501c2 0xaa0cbc805108e 0x9c40b280970836) (w 0x15cc33a896d036e 0x65c37c81310b2e 0x18cc2f3811b0086 0x2ec0c78083127a))) (q (q (w 0x2f405c80370d5e 0x44c00987770166 0x12f44514037814a 0x1c92041c423045a) (w 0x20c0708097881a 0x2940ba83f3006e 0x15d42b080130eee 0x23142588494806f)) (q (w 0x9c406883fb05fe 0x66433a83410356 0x644357819b0e6e 0x1ddc01b81850d8e) (w 0x8bc06b40378026 0x192c0b78295049a 0xd7c39b4083854a 0x20a052c0130eee))))) (q (q (q (q (w 0x73428e81d5064a 0xdc34a80a50e4a 0x254428c838c8107 0x20c052c26d0a4e) (w 0x1a442683b88173 0x1a5405c894704da 0x125201bc083006e 0x10340d6820504f2)) (q (w 0xfcc0d1857c8107 0x23643c680830e6e 0x4c401584e10082 0x1ddc2b08575006e) (w 0x5140af40378026 0xdc4ba87708107 0x4c4270802b0ed2 0x2e61d382228057))) (q (q (w 0x2ee3b880370ed1 0x34607d80f10c95 0x9ec06780c70b01 0x38608e894681af) (w 0x101c1c583f3086d 0xf3c1e6847d04da 0x1a43fb8777042a 0x126c06686af0166)) (q (w 0x31c32583a908aa 0x1dc406780d108ba 0x71a08dc769006e 0x192c1d4811b03b6) (w 0x1a422e80cf018e 0x46e3b480370ee2 0xdac29e80910389 0xa641d381f50092)))) (q (q (q (w 0x59c0ec8221042a 0xb7c09c80f701a2 0x1dc422e80690236 0x2692024c769006e) (w 0x12407040918a8a 0x3ec22e80ac8093 0xae024802a815b 0x12612083f90a45)) (q (w 0x3462c283150b49 0x16643f783f50a69 0x1c22068c0d1062a 0x9ac12f40e1842e) (w 0x4760ea81888237 0x78a098c1d70a39 0x8d409e806b003a 0x4c4107808f04c6))) (q (q (w 0xa8c01f81cd03ae 0x15944a2801d83f2 0x1bf42db855a80d7 0xa0c38388f10aea) (w 0x253c343867f0206 0x41c38881cd023a 0x744a1806b0666 0x173400ec1f90aca)) (q (w 0x4943a981f080d7 0x1c2416a809c811f 0x1e34206808f0dfa 0x1574383801d0dc2) (w 0x1c2c27084cb0e22 0x1ac385810f00d6 0x19fa035c01d054a 0x1bf41db82d5000a)))))) (q (q (q (q (q (w 0x129420685530e12 0x74370898d12ea 0xccc38882770e0a 0x1ac00e86e10656) (w 0x7617986e0800b 0x15dc00e80e50df9 0x1b8449487090df6 0x34200ec277000a)) (q (w 0x124c0a5406b8ade 0x1437d87090b6a 0x23e21e84cb0e22 0x10f426580e10e21) (w 0x1417686fa81a3 0x10f426587110aba 0x127c37e40e18e12 0x386047801d01c2))) (q (q (w 0x95c34d859f05f1 0x1c442da801d0aee 0x344047843d0996 0x38400286fb01ce) (w 0x24cc026408f8e12 0x1bec070808f0dfa 0x132c38885b5000a 0x1360688709087a)) (q (w 0x1bf40f98589105d 0x1c442da814b058a 0x1437d833300d2 0x134383801d0e12) (w 0x1c44499814a811f 0x251405282bd0dfa 0x23c00e80050df6 0x1c440358080803b)))) (q (q (q (w 0x16ec2da86fd00d7 0x1343838709003a 0x1c242da806a803b 0x15dc2be804d0e0e) (w 0x7424982770df6 0x3ac37d404d800a 0x1bf438285bb000a 0x1400e8493009a)) (q (w 0x157c37e401d8e12 0xf642654005800a 0x14388404d803a 0x129405a4005809a) (w 0x7438280130e0e 0x1600282f30dc2 0x5fc33780850d81 0x2724261872f0326))) (q (q (w 0x1dac354847d0c76 0xa640938214803b 0x1ff4136838d03a6 0x1964285404d900a) (w 0x16c424d801d0a4e 0xd9c23f85b50ec2 0x9b41a981c1105a 0x13418786a905e2)) (q (w 0x7611480150056 0x146c2d382470a55 0x5a43bc84150912 0x12026c8ab024a) (w 0x1064260406b8452 0x1cbc3b684cf0146 0x20602687710b6e 0x1042d8891d0691))))) (q (q (q (q (w 0x1192042c469124a 0x21419f808f89c2 0x1bba042c2a5040e 0x1c72042c085014a) (w 0x1cbc0408085081a 0x13602687710b6e 0x1dc2040c3e50009 0x16ec2da872f0b66)) (q (w 0x552026c04d0ed6 0xc4400240858832 0x12842548778816b 0x38608c897081a3) (w 0x1da203dc4e100f5 0x15d43b640e588fa 0x140018732820f 0x31c07882de823b))) (q (q (w 0x4c60158694824f 0x1a0209ec5310ed5 0x10ac006414586c2 0x8c411b820e82ab) (w 0x5961d684fc82bf 0x401b85670791 0x5a611f852282cf 0x552028c1a500a1)) (q (w 0x11ec2184155850a 0xc3414d416f8846 0x44201417583c2 0x63c2d986f8831f) (w 0x64e20686e28323 0x120c6c4b70319 0x12dc04340238046 0x6460c88192810f)))) (q (q (q (w 0x1bbc252807708d5 0x64437886ed0026 0x6460c886f1010a 0x2de08887d5016d) (w 0x1b92088c0130ddd 0x65e2db81938322 0x1be408c83d90ddd 0x16ec0c94197832e)) (q (w 0x16b20cbc1970de2 0x334002409b8136 0x67e17b85ce819b 0x120d0c27f0009) (w 0xa7c00241a383a6 0x6ae14e80048353 0x120d7c3010009 0xa6400241b5861a))) (q (q (w 0x31e0638004836f 0x12067c0cf0009 0x15cc00241b98ae2 0x6fe0ec80048377) (w 0x120e2c27b0009 0x76c00241c784fa 0x7360f080048397 0x7aa0e8c1e50009)) (q (w 0xa5c00241d3850e 0x75e18d800483ab 0x120ecc84b0009 0x223400241db908e) (w 0x78e183800483c3 0x120f2c8f90009 0x188c00241eb8c36 0x7fe228800483e3))))))) (q (q (q (w 0x12101c9030009 0xa1c1934217922a 0x87e45c80048433 0x12110c7870009) (w 0x111c00242238f9a 0x5600a80048453 0x12044c0890009 0x53400241df83be)) (q (w 0x4ce0998004829b 0x12116c9cd0009 0x3640024231865e 0x8ce418800481b3) (w 0x1211ac35d0009 0x98400241c38386 0x8e623a8004846f 0x1211fc53d0009))) (w 0xc98192 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16979255381),(1,15369429173),(2,1474612),(3,119860593524869),(5,119860593524871),(6,119860593524883),(7,702641815212294172),(8,11274756136),(9,15100207189),(10,16980123700),(11,120411020517526),(12,118210990121107),(14,7896075757792915562582),(15,5111711971772587440219856609452180),(16,100616455241875),(17,1098981675117879348),(19,9798992004),(21,138550613057660),(22,139100905988253),(23,981902929958609095),(24,106115154460822),(26,16845775020),(27,138546787311701),(28,123708548259975),(29,14027448510),(30,7933045821979554537625),(32,1876103),(34,8265145769249180598430),(35,1139536613296578748),(36,138554371768461),(37,124809201172684),(38,14362353750),(39,869278299288141848),(40,7674561691126296838279),(41,8412530502476195242009),(45,134156258156708),(46,75566055048672432354558119),(49,69290654269038408232815611116341600277),(53,12953321524),(58,7563957791726800871560),(59,15101132973),(61,15369412781),(62,125907034874025),(63,134155788198089),(64,106115557081140),(65,56826413324833400558870668),(66,15101141185),(67,7637807818416556523665),(68,968358592548855860),(69,70374583181365),(70,70374583083033),(71,125906296619176),(72,138000857333908),(73,16980418724),(74,15099961385),(75,138551418126390),(77,137454792868015),(78,522470888927928376),(79,8707894651364148945029),(81,13960224937),(82,15369511081),(83,1031430430359216309),(84,15369429167),(85,864783497632882712),(86,968384431541919879),(87,70374448881689),(88,542282724718235084737572143251),(90,139101174472756),(91,309520675420667692544063414297),(92,968388282584080529),(93,16913186940),(95,125903880372356),(97,576525631274541081),(99,84122639949876),(100,55011622525754514354896924),(101,70376663482421),(102,86321931657268),(103,84122639835188),(104,1013432526067826774),(105,13893181616),(107,896316943308628117),(108,100616455241780),(109,16980418780),(111,316950433342788805929654804505),(112,70925010264148),(113,576508586763935769),(114,1134975282328608797),(116,2596457949340068861777887034310688),(117,70374448889911),(118,8191345248066774179987),(124,100617260572807),(128,8264852992934283845665),(131,125358687838308),(134,7895918115861831000198),(135,1031434277105352756),(136,1013427575177519144),(138,1031416677268881448),(139,232759023588511164993428987924),(140,16979599447),(141,12483698833),(142,864791740480487476),(143,125733007899172368481189936),(144,981897982155833478),(145,70376529518648),(146,1843419),(147,7933005274737353629843),(148,102816619528358),(149,100617260703894),(152,138550612819992),(153,7969961801733610037300),(157,6198808653876867432469),(158,139103255052384),(159,65289927048272686871511094),(160,106692426510479379246260280),(161,8080529675635695755414),(162,450656118093146690296769593397),(163,562996687028002845),(164,792320314347832162433349648413),(165,70377133244471),(166,1031424931324395572),(168,106390194929469984248176671),(169,2596440612436530882432696657903647),(170,9003029034749436321939),(172,123709420994624),(173,9003042556543233196165),(174,8043649699386536173714),(175,103915460042918),(176,5111711971772587458231506138464396),(177,8265109703064537825376),(178,14430101670),(179,1531277205459083284),(180,1135037413527748797),(181,50780529785106249844572200),(182,118210990170265),(183,102763306875732796166021188),(184,576525631274623001),(185,999917878961578119),(186,9003042538399949275309),(187,15301509161),(189,120411020517574),(190,968374537145335961),(195,4722929479556069236765),(196,905316444975431813),(198,1004414878365245480),(199,756673463384989736),(200,12953387048),(201,11274813480),(203,11275345960),(207,316950432383504058804655792148),(208,12013690932),(209,95119098552372),(212,1098976176620339252),(213,1098981675118002228),(214,1679553),(215,106115557187636),(218,106115557072948),(219,103365100077108),(220,16980549684),(221,16443547700),(223,92919806599220),(225,783720903834050612),(226,12282388532),(227,12550823988),(228,125352916467768),(229,125905424130100),(230,125905692565556),(232,125905155432500),(233,1026913085091250229),(234,103914923008052),(235,139100905906228),(236,7969862720892540354612),(237,869289847180820532),(238,7084410015749225414812),(239,689132665597231156),(240,1098981675453677620),(241,103915527053364),(242,103363288014900),(243,130302598054029),(245,100615985504308),(246,1139544861513064648),(248,1098976177224319028),(249,106114214731911),(254,15369691337),(255,139100905914420),(257,1031422181135917108),(267,124805576818740),(268,1135011021691519029),(269,7969898743641104498820),(270,104465887043753),(271,1031417233333706804),(272,104465886789684),(273,139102986444852),(274,12483674284),(275,9003042556543166087317),(276,869299742181589044),(277,981897982156210240),(278,7969898751338826735668),(280,8301904131261742612532),(281,1031430428882436148),(282,100616656568372),(283,106114214789172),(284,139101174308916),(286,12819292332),(287,783716505653289012),(291,12819341489),(295,139104597156028),(297,106114684526745),(299,106114214764697),(301,11745435784),(307,68727396114488),(313,1794238),(320,122058676109352),(324,9002880402216092803241),(325,118761685917903),(327,16980304031),(329,316950432383504056055675256852),(340,68725987008568),(342,112163609419913),(343,6715317457704702353462),(344,14362787959),(349,118761685901510),(351,12282282134),(353,6715317451105015078933),(355,84628386289094863456772113),(358,38690238328064460303278105),(365,711647912471830561),(366,711652310518341665),(367,7933005268139210096788),(369,126035239624311246548402236),(370,68727396114485),(373,12987070831177568362525),(374,522470888927928375),(375,9224241336049080877210),(381,37782658488101757654376473),(385,12752183462),(386,15839502541),(388,824251650340339844),(394,16980123837),(395,1008926177124515936),(396,70376663474229),(398,7047480487808261611656),(399,1031434278448570537),(402,100616656593043),(412,316941969902775772945469136925),(414,7969961819875954598024),(417,105015642783903),(419,1139536614974202025),(421,905329639316308121),(423,125356540756022),(424,864796144030818462),(432,4612122914324849532953),(434,106691282632183030533759005),(438,15302459560),(446,129757741350981),(448,968374537145360519),(449,108311694327940),(452,124804368744580),(454,12953575596),(456,7084369465202650300469),(457,70376529264695),(462,11274977353),(463,125357211066432),(465,97021019953572243063930940),(474,16980041897),(475,968389382095954073),(478,26296424225115142384459784),(479,1099004218328096973),(482,117653516066873),(483,16980418748),(489,64987179116064012466552977),(490,139100905914525),(492,16980386007),(495,125357748912192),(497,106390084249006641368277023),(499,119860794826885),(500,8264902537481343279200),(505,138551351058529),(513,68725986754615),(517,68915449876284992362192921),(518,1581239),(530,106390194929469983308652561),(537,68725986746393),(540,7121289985950399848601),(541,106114684543129),(544,1540282755446259734),(548,6896781871368011090964169355599892),(549,106390194929471083290042385),(551,1851527),(555,137453853048991),(561,12282306696),(564,1581233),(565,14899749036),(566,125358688501846),(567,12953534641),(586,1135026966690889852),(588,125357748584472),(593,125907236135081),(597,981897982156013608),(612,105565330546713),(614,59243416400319521383055493),(615,125358688239702),(619,8412399899736201928725),(620,100065759207481),(621,67102245952114446658879623),(623,13960208567),(628,16980484279),(629,14020102025498287898684),(631,129757741613220),(634,1466534),(637,96721113022613998176501792),(643,15168364751),(665,2596440612436530882432696322351126),(671,15369691343),(672,125908444365000),(673,11437512784544503603222),(679,38690238400125903974105108),(705,8191196629828961018006),(714,16980304079),(718,118209782268051),(723,139104060407996),(724,7379368705414207340568),(729,2072769),(734,2007206),(736,7416460411876735787161),(739,125359359328352),(741,3514711),(743,316950432383504056055876722708),(745,3547445),(746,129757204816048),(747,16980123820),(755,3547417),(762,3416373),(777,756685010740740136),(783,1026900988382969956),(794,900800198816596040),(801,115154464233165297031725092),(802,864771401797632064),(804,3449173),(807,819735405523927094),(808,684627416702812184),(810,1008886589873487968),(851,85770296369245),(862,711649014467035166),(872,8389140535),(896,15302459433),(907,972895731106103431),(937,15369773261),(956,981902380337037398),(966,15168299209),(969,105565330546729),(974,106390195055573523063545888),(975,292179541232660548004851425302),(976,3416445),(978,576525631274623031),(991,130300450209876),(994,8117414155484147056661),(1001,977365238222078024),(1007,15101190334),(1008,3416405),(1009,2596435660676447550407540109213716),(1010,2596440612436604691929739217649696),(1015,139104597409980),(1026,106115624304809),(1027,968384434159108228),(1031,9297978754048064987190),(1034,8590385205),(1037,139101979771037),(1040,13289054377),(1041,70376663556149),(1047,106114214822024),(1049,725165861937872960),(1052,70374583345208),(1067,113812808843336),(1068,21270183535851542254136674022431539236),(1075,2072798),(1081,2596457951153752739105010149195808),(1085,12617996332616766767159),(1086,119860123533485),(1087,1704109),(1092,16980361406),(1107,14698397855),(1109,2072766),(1112,864782941971464232),(1117,999901932889104518),(1118,14899699871),(1122,1679536),(1132,1876134),(1146,15167725703),(1147,2064501),(1149,12752109740),(1150,125908041703600),(1152,1556659),(1160,2596457951153752788644606385995844),(1166,15101141168),(1168,1099004218328064201),(1170,1876166),(1179,125357748633630),(1180,125357748830262),(1181,15302459476),(1183,16913301621),(1187,138553767559292),(1194,15369429161),(1198,1130522268155822230),(1208,138547122937940),(1210,15168364745),(1213,14430052518),(1220,122060220735638),(1221,15235530942),(1222,122060220735656),(1236,9297978721614351212598),(1238,8412688185645274824836),(1247,118210990366889),(1252,106390194929471083625586717)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2080701 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x12120c31f0009 0xa1c0ee4245868e 0x92e144800483bb 0x58210ec21d0009) (w 0x14c0024161850e 0xe001800480a7 0x7a053c0a70009 0x1f4002401f850e)) (q (w 0x27e04f800480fb 0x12015c02b0009 0x35c00240918122 0x936205800481af) (w 0x12098c1310009 0x49c002401d803a 0x97e2e08004824f 0x1203dc07b0009))) (q (q (w 0xac42be400582ea 0x986165804d02eb 0x13f20adc4e102b5 0x20842a6855300ba) (w 0x1761d684b30a0e 0x98e27c88c50095 0x169c138c2470a4d 0x57c0f242759156)) (q (w 0x4141a1831d0612 0x7e411a821d01fe 0x168c27f87be81ff 0x9141ce41058b22) (w 0x4142a684ff0eca 0x8e400841058372 0x11c3b281c90a02 0x15dc05a81050eaa)))) (q (q (q (w 0x79c04f8078808f 0x85c0d981bd036a 0x1841cc81b70052 0x1aa014c1d1045a) (w 0x12bc2d54079837a 0xda082c58b013f 0xc02940018002 0x17d43f08448806f)) (q (w 0x9741b740538ada 0x6f60e7829282bf 0x5820f3c2711155 0x1cc13584ef07de) (w 0xb8a039c0750a2e 0x11ec0cf82f700c6 0x23c26740638b72 0x6aa10bc25d02c3))) (q (q (w 0x1034397421d8342 0x23142c58778845b 0xcfc12e88570b5a 0x133c0b08505124a) (w 0xc6211ac72f0dde 0x1c7400e82b1009a 0x76397822d046a 0x1dc42ae82610e39)) (q (w 0x1cbc065868d0472 0x1c7416582b1009a 0xb1a11ac01d0d1a 0x1314360863f0bce) (w 0x19bc3bc81990962 0x126c203841b0826 0x66428287568333 0x3420ccc03b009a))))) (q (q (q (q (w 0x16c40cc876b082a 0x66419f81608333 0x14b4377868d0e3a 0x743978235042e) (w 0xbf4392401d845a 0x205439241618d3a 0x85e16c80108333 0x115a116c38d1009)) (q (w 0x2aa0c6c6b3031a 0x8f42d640ab842e 0x8d6204844a842f 0x146028816b0131) (w 0x1bc03884db0c25 0x3b42c1811b00a2 0x1b8a028c4b501ee 0x4416680030806))) (q (q (w 0x64c376847b032e 0x4943a984aa80df 0x1bb400986ef0a7e 0x1bc04cc6f100e3) (w 0x1be33e80db0df2 0x100c31c8063021d 0x1bac0cb8011046a 0x101c02840ed8dda)) (q (w 0x2740d886b30dde 0x18e434c83e3097e 0x1b8c0018063030e 0x11ec0768663031e) (w 0x1c437286f90de2 0x65c008819101b6 0x14603786ed0ac2 0x65c00881230ddd)))) (q (q (q (w 0x7f4376806f8ac2 0x1b8a028c05101db 0xdf421840f78296 0x195c11286490a32) (w 0x6c42cd88bb003e 0x15f433185370a72 0x18e434c80b3084a 0x61c17b819f0cfa)) (q (w 0xc054836100c6 0x14424d81970022 0x1be423d86eb0ac2 0x1b9427c844f0dda) (w 0x65c00880f709c2 0x36c0c886f903fa 0x44091401f8132 0x1460008567032e))) (q (q (w 0x7e376801f00dd 0x62c1fa85190319 0x13c443984ef0a8a 0x10c40e783bb0716) (w 0x13842e98649051a 0x14e42cd865b0cae 0xbdc2b3853b0a6e 0x1c437886ed0dd6)) (q (w 0x440cb801f08f2 0x1bc2b3857c80df 0x65c00881910dca 0x15dc08a406f8dda) (w 0x159c03780998afa 0x1be0cb86ed0022 0x65c00885610131 0xca444440998dda)))))) (q (q (q (q (q (w 0x130c307849b0292 0x30417a836500a6 0x1bb40cb8011032a 0x12aa054c1910dca) (w 0x1a64243848f0b2a 0x7c23c80990152 0x1bbc37c80710de2 0x3b4376806f0002)) (q (w 0x12c209803c803f 0x13f44ba84b30aa6 0xe9c22e898d02f6 0x206c04d83d48097) (w 0x12ac037c4130a36 0x2632038c5950b0a 0x5043ce80998936 0x66c00f86f308f6))) (q (q (w 0x65c37681910dca 0x12bc4c640a98022 0x19f405486f900e2 0xbc15d40718096) (w 0x135424584850956 0x1bc422c8419094a 0x7c1b6402f80e2 0x444017c02f00e3)) (q (w 0xaa437840a98dda 0xbc37780010152 0x1bb2017c6ed0022 0x12944c6405180a2) (w 0x2a603880510dde 0x14e421a804b0275 0x15ac0cb80110afa 0x144377801f0de6)))) (q (q (q (w 0x1bb4017869908fa 0x4605486f100e2 0x65c31c80991391 0x144377802f0d32) (w 0x4200fc0710dda 0x2a4378801f0fc2 0x6fc0db40118326 0x71409580aa803f)) (q (w 0xbe34184d9059e 0x11ec07f85330cf1 0x4c21185b70d1e 0x622025c5750002) (w 0x1a4427f868903f2 0xe040818651037e 0x714055804b078a 0x35434184d9059e))) (q (q (w 0x842025c68b005e 0x85a019c1f70066 0x9425184f10a9a 0x72c05080330ca2) (w 0xbc02581bb029a 0x1a0c16780ab09b2 0xbe23d854e804b 0x1aba019c9a90e35)) (q (w 0x1c6a025c6a701ca 0x14e44884051855e 0x562038c5610a6e 0x12941404099894a) (w 0x14c30740a18e62 0x2a61a9801c80a7 0x16b2055c1bf0b8d 0x6dc04880c186ce))))) (q (q (q (q (w 0x2ae06781390156 0x6da072c2150021 0x80c0e885510182 0x2ae06781390156) (w 0x6d4076c38d0b59 0x2ac00d81e50122 0xb242be40ab819e 0x4207fc57701ef)) (q (w 0x2442d641038a0a 0x6d41c68103037e 0x14040084103819e 0x6dc0e88773003e) (w 0x2ac3e98103019e 0x129411485ae803f 0x116c09c801b0122 0x2a4067801f0382))) (q (q (w 0x4403e861e803f 0x1aa03ec50509fe 0x87c3b940918382 0x1f4c28284ff0022) (w 0x24432a80c70266 0x11aa055c0a9003e 0x6d40d7814f08e2 0x43e27f87588207)) (q (w 0x6dc0b181e905be 0x68c2e341118ee6 0x6dc0d581bb0222 0x2ac41981a70206) (w 0x31c0d0808906a6 0x7c05480910caa 0x88c1fa87ee803f 0x92c2e340ab816a)))) (q (q (q (w 0x304177838d000a 0x257422985490aae 0x2407d801702ba 0x260dc80aa800b) (w 0x2a400f83b10009 0x441208772800b 0x6aa055c50509fe 0x20205ac5470aaa)) (q (w 0x2ac00880c184b6 0x11743e9812d0a0a 0x1d62002c0a9000a 0x13f2055c0ad0156) (w 0xec405580810402 0x2ae0e580108103 0x7c05480050101 0x4dc2528172800b))) (q (q (w 0x3ec00281c108b6 0xab2002c0a9003e 0x138402d84f10a2e 0x13da00fc7010376) (w 0x15c00c83a70712 0x4400f806100af 0x7c00d8056803f 0x23d403c806c80af)) (q (w 0x6c02b870109c2 0x6e00880a9003e 0x7e282840d0e31 0x29c06780d71359) (w 0x117407e8221026a 0x108438b40578152 0xea422a849b0fc6 0x33c063871b027e))))))) (q (q (q (q (q (q (w 0x16e22e81350166 0x4fc0678029069d 0x5fc02d80f101f6 0x16d434e86b708fe) (w 0x117419e81d90aba 0xa416484028053 0x4400280a900ae 0xb240a5401b8036)) (q (w 0x4400285b5003e 0x5401540058036 0x201c4d64005800a 0x1a44178233037e) (w 0x8b200dc12708ba 0x1441781a30182 0xa603e8634803f 0x53c19a858d0b59))) (q (q (w 0x1ac12b812d002e 0x15401480f10112 0x6c136843b003e 0x20ba00bc0a9000a) (w 0x1400b81bf00be 0x1d5423e86a4800b 0x6e063821c802f 0x6aa00fc16f0001)) (q (w 0x8b202bc5450aa2 0x1404008805b8346 0xce4206872080c3 0x108c03581a70d8a) (w 0x16d403087650d5a 0x12e01580050096 0x734025805b0b8d 0x5403581b301da)))) (q (q (q (w 0x12e0db823100ae 0x2314296803b083d 0x6d41c6807908de 0x15e048804b035e) (w 0x10f42d882730971 0xe34069843b000a 0x6bc02b846f036a 0xaa025c0910096)) (q (w 0x38416480470806 0x1f40f980108057 0x12c06380cf0a0a 0x15e0fd834a808f) (w 0x15f41648925069d 0x15d400085670b6a 0x24942e3405b8022 0x10341d5805700b6))) (q (q (w 0x4202dc0050026 0x4dc164805580aa 0x1afc0d380f30afa 0x5c38c85b50672) (w 0x16c23085a90eb2 0x12c066843d0226 0x15d400085670846 0x140098047081a)) (q (w 0x8540ea8438802f 0x44136825f00d2 0xce435e857d0592 0xa432786a70b6a) (w 0x103400b8655001e 0x33406780130aea 0x159c211804b018e 0x3e2007c0050002))))) (q (q (q (q (w 0x11c3aa4017838a 0xac3b14029801e 0xa402b80390022 0x3c0ef80170e36) (w 0x42002c04b000a 0x6410d400f8422 0xff4296401788ba 0x66492854108d2)) (q (w 0xa629f88c5062d 0x12cc283854d0b55 0x28c1f683170057 0xe608284690a4e) (w 0xe408280290b8d 0xb2c1de402988d2 0x8dc347804302f2 0xe34194800503b6))) (q (q (w 0x1aaa01cc33b0e3e 0x2dc0c081170f8a 0x4f43bb876b0aea 0x1a441740438582) (w 0x13f40f780430d1e 0x18042e584410742 0x140400880390a86 0x1b0c07383290aea)) (q (w 0x12419d871f0ed6 0x8ec271813d02d2 0x106c338838d0a4e 0xd04022849b0a5a) (w 0x162c2d584710052 0x6b423480d3062e 0x23a014c4ff0eb2 0xcec0148773014a)))) (q (q (q (w 0xec18b4029867e 0x162c23488c50a5a 0x1dda014c0290b5a 0xb142bb813d04ce) (w 0xa436887308073 0x146c18282748077 0xc5c01d87770087 0x1cc401c84af0966)) (q (w 0x1b443bb40398052 0xa4398803910ce 0x26fc08740398e3e 0xee01c89550ee6) (w 0xe419283e908c5 0x1140b8868e808b 0x16dc01d876b0aea 0xed44aa8777127e))) (q (q (w 0xe601487310072 0xee2d684fb1189 0xe601c84e10b8d 0x1a3a022c2690485) (w 0x42416e86c30306 0x4c336404781fa 0xb6c080404b8cde 0x16e062808280af)) (q (w 0x342027c005009d 0xcfc0af4061894a 0x1e63ce800080db 0x203ec56f03d9) (w 0x994008408181be 0x2260d180108107 0x42047c26d0021 0x834008409184de)))))) (q (q (q (q (q (w 0x29612c80108147 0x42032c0650021 0x17c008406980d2 0x16602c801080bf) (w 0x42053c1bf0021 0x7ec00840a983ea 0x2de0fc8010815b 0x42060c1f70021)) (q (w 0x84c00840c5841e 0x33610382048023 0x332068c20703a5 0x13fc30f40d78492) (w 0x16d401740bf817e 0x37e46c8946805f 0x2ea070c069001d 0x37e05b80df12f6))) (q (q (w 0x13da073c5050ebd 0x892076c5ab0a9a 0x14ba078c083014a 0xa439840f3811e) (w 0x5f207dc5b701f3 0x2b427e4101816e 0x24402b41038756 0x33c05381b6821f)) (q (w 0x45604180e48223 0xb1416080050e61 0x9c0778020822f 0x15f2010c05500be) (w 0x2dc008412785aa 0x4b605b84f88257 0x42099c0b7057d 0x52a010c0b70042)))) (q (q (q (w 0x4d638f8117822e 0xa439885b70042 0x8621e813d0eee 0xa439885b7022d) (w 0x45e21e813d0eee 0x45e08b80b70e3d 0x1cc42db81290269 0x10f409e87770052)) (q (w 0x8404180f1022e 0x16dc2ae8575024e 0x4f43bb80290e62 0x16dc0454021887a) (w 0xad412380c4822f 0x12bc0218316824f 0x4f42ca85850b56 0x26a021c0fb0eee))) (q (q (w 0x93c2d081ff07d6 0x26e0dc85850a36 0x79a07dc4af10cd 0xc12094c3c70a2a) (w 0x1654082822b0a36 0x8ac28d8274826b 0x4d409bc595020a 0x34402285d6826b)) (q (w 0x146c2d383f70012 0x146c2d383eb01e6 0x2609a83150252 0x9c004809f0019) (w 0x98a004c5950b0a 0xd1428088b101e2 0x169a022c8ab054a 0x27e28d81dd060a))))) (q (q (q (q (w 0xd4404f848f026d 0x22ac2ca8733008a 0x11604d8105051e 0xc5423485d50b4d) (w 0x1c022c51b008a 0x4a42ca8009020a 0x10c2dd8119009a 0x414022800a800f)) (q (w 0x13409480070b2a 0x1e02185bb0232 0x2a004c0890719 0x98a022c1ad020a) (w 0x23c056810502ca 0x14043be409f8176 0x1d7c282809e815b 0x34602080ac813f))) (q (q (w 0x34404780d30089 0xfcc2da80bb013e 0x25c2022c043000e 0xc204fc043000e) (w 0xc619d80fd1202 0x16b42a6897501cd 0x236405640d18176 0xc4068833f019a)) (q (w 0x1252018c0bb0d2a 0x4142d884b3118a 0x932056c0bb08d2 0x3743af879f03fa) (w 0xd043638505030a 0x42bb80ad0652 0x27c01880970176 0x10c00383f30b6a)))) (q (q (q (w 0x119c1454031808a 0x414462849501a6 0x11605d808f0a5a 0x11204bc0890189) (w 0x240db409f8226 0x16d404f400986de 0x10c00383f30062 0x1b610c806c813f)) (q (w 0x94c036838d11f5 0x12cc076406d811e 0x2314082887d092a 0x13c34a80bb00da) (w 0xfcc018808f013e 0x1e02185b5000e 0x132018c0a909f1 0x10e003811907b2))) (q (q (w 0x6e088801b0c89 0x251c29f87530929 0x1c09285b70176 0x129405d404f8086) (w 0x247443f80350b56 0x1c2db804f0832 0x141405040438086 0x10c0ac872b0976)) (q (w 0x21fc01a404f800e 0x16aa036c52d006b 0x13c20c806d0132 0xe32021c0070086) (w 0x2c090404f80ee 0x2314207800b801a 0x36092808f0a5a 0x1342a080131275)))))))) (q (q (q (q (q (q (q (w 0x1c2d887df094a 0x1de25280ec809b 0x26620a851f0a55 0x1de03b83ad0016) (w 0x1c021804f0099 0x1340428042809b 0x17c0134007800e 0x2240f0404380aa)) (q (w 0x13e1698024809b 0x156060810b01b1 0x1360dc81d70099 0x92010c0210ed5) (w 0x22411f402585ae 0x216003857c80bf 0x17c0e1409f8ac2 0x286003881480bf))) (q (q (w 0x165407d806f0015 0xb41e3406f8b0a 0x1aa438e82e50176 0xf1c3b6402d8eda) (w 0xbc417b80010176 0x50c043800a815b 0x22408a4087834a 0x1a7424084ea8183)) (q (w 0x2bc39240c5901e 0x13240a540af800e 0x15f2066c0070e26 0x23dc2be40d1804a) (w 0xb0c0b081bc81a7 0xcc034825301ca 0x1a3a06cc6810e3e 0x1c0cc40dd8042)))) (q (q (q (w 0x39e158882281cb 0x8f418140ed800e 0x1a40708011045e 0x1f406d40e1816e) (w 0x2fc2a580b080fb 0x2c26684f1084e 0x10c403a81cf0716 0x19404881b1051a)) (q (w 0x195c33285d30c92 0x166c05984250cb6 0x14dc29c819f0c72 0xb9401980630a76) (w 0x1c38c871f0d3a 0xbdc0a382cf0ac2 0x10400380e5102a 0x236405b84e10a7e))) (q (q (w 0x52c340406580fa 0x2dc03e80650d2a 0x196167800711b2 0x1d605b84f502f9) (w 0x2c462810f0075 0x16142ca8105051e 0x1d440a89388077 0x1960328499000e)) (q (w 0x3941b080eb0e3d 0x1c46c807d016e 0x79c3f74075859e 0x151c4a3809189d2) (w 0x3ac49c80b709f2 0x4b2058c2cf000e 0xd8407589390072 0xb3c03280750162))))) (q (q (q (q (w 0x20544584039800e 0x1cac1cf800711b2 0x14a01cc03900cb 0xec1c882c300a2) (w 0x2054392871f00de 0xe44bd80b7000e 0x5ec1f3403b859e 0x1a422e803d002e)) (q (w 0x154c1d3897b0206 0x51438f401792ea 0x1c167803b01d6 0xe400b897b016e) (w 0xec05088b08077 0x11b201cc03912f6 0xee00080bb00fa 0x236417280b70561))) (q (q (w 0x10c078812a807b 0xafc15a80ef068a 0x135a021c0b709ea 0x24e4021868909fe) (w 0xd8423d819f007a 0xee167803b000e 0x37403a84ff0ee5 0x28401d403d8eb2)) (q (w 0x24201dc039007a 0x2ec07380b70b7a 0xaa4346403d800e 0xb3c1b080ed01c2) (w 0x1dac04680dc80a3 0xec01e8051000e 0x13c0e4403b8072 0x1c4c45880e111b2)))) (q (q (q (w 0x1943978575000e 0x1c40a80390076 0x141c20a800a8073 0x12942d5854d00da) (w 0x20c04c403b824a 0x15342d5821700c2 0x3b401ec0b709f2 0x56401c803b0026)) (q (w 0x2a01cc0390076 0x24e2015c1050056 0x2f401740198032 0x36400c402f85a6) (w 0x2ec017840d000e 0x14442d988c50056 0xe4014808f0a4e 0xe40068007102a))) (q (q (w 0xbe0e281008033 0x14441c580710af9 0x2ac0dd84ed09e2 0xe62b0800709c2) (w 0x165404d81050015 0x14e06f872480a3 0x89c11281c70351 0x1ec05581bb0062)) (q (w 0xbc49c806189c2 0x24e2017c019002e 0x1c7c01280330072 0x49c0f040398e26) (w 0x13e40138547014e 0x71405b859d00aa 0x6ac01180c880ab 0xca417d869d03c6)))))) (q (q (q (q (q (w 0x5043ce849b0b5e 0x15342a385550e42 0x25ec4ba81fd0152 0x940cd80330206) (w 0x1c4c38f86810072 0x144029802f00aa 0x4c2011c019000e 0x1c3d2402f815e)) (q (w 0x1cc2019c5770ac2 0xa9401740398f4a 0x1841cf402f80a2 0x10cc34140538e56) (w 0xbc0198053002e 0x2d200bc0230032 0x13f427b80a903c6 0x2940548010805f))) (q (q (w 0x15dc00b80388023 0x5e2b080070046 0x2dc026823d0569 0x1cbc1e28175038a) (w 0x158400380010176 0x432011c0170032 0x49c00781b700b2 0xad411e834d0112)) (q (w 0x71405b80e10572 0x1dac0128122801f 0x24da010c7310042 0x4cc0f580d50a66) (w 0x1c2ba84231272 0x6423d806108da 0x151c08681f0804b 0x13e411e834d007e)))) (q (q (q (w 0x2dc09982b509fa 0x1840128939038a 0x55401340258032 0x56c018878d044a) (w 0x1ec05581bb00fe 0x1ada018c10309c2 0x17c1ab83a102a6 0x2cc06284eb005e)) (q (w 0x1e8400f816709ca 0x108c23d85910fc2 0x126c175869c805f 0x54435b88bd00be) (w 0xbc0a0403388f6 0x4411280330c72 0x158400380690182 0x344018872108f6))) (q (q (w 0x9400782b10e3a 0x5c00c8561000e 0x9601186d10046 0x3e001800f07bd) (w 0x126c24e88bd0d71 0x16c0248528805f 0x55c09c869f0786 0x28c1d087e502f2)) (q (w 0x2d401385bd09ee 0xbc4088801b036e 0x59c27280b309d6 0x16443f087a1003e) (w 0x1ccc081842308f6 0xe0a00dc02f00d2 0x4bc1e580cf018e 0xe8406a8179080e))))) (q (q (q (q (w 0x21ec2218079097e 0xbc00d862f0c72 0x1a40608011044a 0xc4081842308f6) (w 0x4406686828023 0x15d4007871300a6 0x1c01180250e5e 0x8400b80190ac2)) (q (w 0x3e2b08007002e 0x4604788c50055 0x2cc0b34017801e 0x18e417887e10012) (w 0x144423d84c701d2 0x149c0bc8045080e 0x1ac00a801d0a5a 0x1400b808f0052))) (q (q (w 0x1584003800f06a6 0xc403040098032 0x5641e2800f8392 0x1c01e803b0562) (w 0x3400480130032 0x205438d40098012 0x23644bd893a802b 0x1c00a8009016e)) (q (w 0x13c04e40178012 0x158c20680430e5a 0x2400b87610ec6 0x560048007002a) (w 0x343b0808b0e59 0x2400380150076 0x23dc061868a801b 0x14447b8084802b)))) (q (q (q (w 0x15dc008872d058a 0x2400680550e36 0x8f407880968023 0x71405b82b5068a) (w 0x6647b82ec802f 0x15d400382c5001d 0x5c38d80110ec2 0x52007c009001a)) (q (w 0x3c39680050b66 0x443b08575000e 0x2400680170e36 0x1c16880ca8013) (w 0x3e2ba8009001b 0x1d7a008c8ab0175 0x5600485051156 0x2428088ab0ef9))) (q (q (w 0x5c0fe8010802f 0xd8a008c329002a 0x11ec00ac2e50746 0xbdc2b080070316) (w 0x1d640fe8772802f 0x5c28285010037 0x7e008800905aa 0x5c00f81170ed5)) (q (w 0x7e00482d50022 0x8638c81fd0e41 0x5617b80070029 0x5e402b83d30d7d) (w 0x46c1df88fc8047 0x2c380866b0a8a 0x26242d788bd1316 0x2428284b5114e))))))) (q (q (q (q (q (q (w 0x940118678804b 0x1404010805d008e 0xd8400f83290a0a 0x1c17b85cf0166) (w 0xb5423d8015033a 0x8e2b080110012 0x1cc2cd81cf0c85 0x19c29d8537010e)) (q (w 0x1d5c3b6802d01ea 0x19bc34686a90d82 0xd4c2c88561000e 0x11ec17b800905aa) (w 0x1404076809d06c2 0x5e40ce80230a0a 0x11ec2e780b3002a 0xb540c383290ac2))) (q (q (w 0x4417b80070012 0x26243ac4015803e 0x2425a81090a0a 0x7c00a86c30e3e) (w 0x7c41c876a803f 0x2416a8007002a 0x25d42a983b6802b 0xc00fc7010d22)) (q (w 0x8401b80090a02 0x10f400485050a02 0xc3b64023802a 0x158404e871d0a02) (w 0x2484005402585aa 0x13840dd88a7074a 0x140438c8721124a 0x9e00486b70a0a)))) (q (q (q (w 0x5400480230049 0x140400187728047 0x54011871f004b 0x140401040158012) (w 0x1caa011c0090a0a 0x1404206873303fa 0x8e00480230a0a 0xa63c980050d01)) (q (w 0x472015c0150045 0xb44014802d881a 0x15d400380810552 0x15d400640298a02) (w 0x340168026801b 0xac00e85010052 0x5400883290012 0x22006c01501f2))) (q (q (w 0x15dc003856101ee 0x38c06e400d801a 0x1d643b981fd0ed6 0x2400385050a02) (w 0x16b401a891c8023 0x141401d87570832 0x3400980158012 0x10406b400d8652)) (q (w 0x162c005402791b2 0x18c17b811e8053 0x135c0b686c48057 0xac00b819f0e02) (w 0x11ec16a8501000e 0x7f403e875e802f 0x25d42a380908057 0x141401587010efa))))) (q (q (q (q (w 0x7a015c0090a02 0xac00b8003006e 0x3421e80210036 0x5e00485010a0a) (w 0x73c03180930175 0x15d4146876b0eda 0x183c2fa857d0a76 0x158400380ad06b6)) (q (w 0x2416a8501001a 0x1c7c04e871c801b 0x15f200fc00905aa 0x7c0038003020e) (w 0x158416a8017001a 0xa2006c0090a02 0x6b449285ad0802 0x5e38987210b62))) (q (q (w 0x72014c0270e41 0x5a007c023001e 0x3c0168721004e 0x24280800d001f) (w 0x242b0800701fe 0x1d5c20c84de801b 0x1404282803b0052 0x3400980150012)) (q (w 0x2404a809e802b 0x3600a8577001a 0x8200ac56f0121 0x2428085050056) (w 0x2ec00a876c802f 0x2428080170e3a 0x158400380010726 0x6004800d0416)))) (q (q (q (w 0x2e200ac2f710b1 0x1c0433986910836 0x14dc00a8003006e 0x8412a857d0a76) (w 0x1584003843d0046 0x82410585010a0a 0x423d8009001a 0x14ec29b8014802f)) (q (w 0x11ec2b0800705ca 0x54001801e802b 0x34104820b0ac2 0x5600b80010012) (w 0x158400a809d0ed9 0x24006820b0a02 0x24280800f002e 0x82c00380010296))) (q (q (w 0x92000c009001a 0x1c7c3b580dd011a 0x140400080110036 0x600480070a0a) (w 0x2007c12500ed 0x107429640118076 0x2412a80110096 0x46000800d04a2)) (q (w 0x3e252800f08d5 0x247400785050e55 0x74004800d04a2 0x600080130022) (w 0xb5400380cb0005 0x1d940fe87610aea 0x2428287550a02 0x22ac00c40038002)))))) (q (q (q (w 0x1d84001871b004e 0x1d54280876503fa 0xe00080090a0a 0x3609287530015) (w 0xe9400680030ec5 0x14043aa8765124a 0xe00080090a0a 0xb4416c80050d15)) (q (w 0x12cc0d6800a800b 0x140c3aa400b820a 0x153401389750eca 0x2400585ab0b62) (w 0x103400080030e5a 0x2e00080030e5a 0x4004802702ed 0x3445580d2801b))) (w 0xc3968005000e 0x2c3b085750012 0xc396840d0002 0x2)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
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
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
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
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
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
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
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
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  intro h44 h52 h60 h81 h92 h106 h115 h120 h127 h128 h188
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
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
  have u119 := (R u127 (R u120 (R u115 Z2837 115) 120) 127)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u127 (R u121 (R u115 Z3036 115) 121) 127)
  have u124 := (R u60 Z3052 60)
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2080701 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u115 Z981 115),(R u101 Z1995 101),Z3578⟩,⟨Z331,(R u121 Z1274 121),Z2348,Z3924⟩,⟨Z551,Z1527,(R u60 (R u52 Z2662 52) 60),Z4037⟩,⟨Z782,(R u37 (R u1 Z1678 1) 37),(R u57 Z3112 57),Z782⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1068 85),Z2064,Z3707⟩,⟨(R u65 Z434 65),Z1339,(R u127 Z2411 127),Z3947⟩,⟨Z593,Z1547,Z2797,Z4057⟩,⟨Z806,Z1765,(R Z3205 u128 128),Z806⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1112 85),(R Z2192 u44 44),Z3830⟩,⟨Z478,(R u60 Z1398 60),(R Z2457 u44 44),Z3971⟩,⟨Z647,(R u127 Z1589 127),(R u57 Z2928 57),Z4083⟩,⟨Z822,Z1848,Z3319,Z822⟩⟩,⟨⟨Z182,Z1219,(R (R Z2270 u106 106) u124 124),Z3898⟩,⟨Z522,(R u85 Z1475 85),(R u121 (R u115 Z2516 115) 121),Z4017⟩,⟨Z719,Z1631,(R u60 (R u57 Z2949 57) 60),(R Z4114 u106 106)⟩,⟨Z927,(R u101 Z1901 101),Z3433,Z927⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u52 Z1002 52),Z2029,Z3604⟩,⟨Z343,Z1300,Z2369,Z3928⟩,⟨Z557,Z1533,(R u37 (R u21 Z2720 21) 37),Z4041⟩,⟨Z786,(R u101 (R u65 Z1704 65) 101),(R u121 Z3138 121),Z786⟩⟩,⟨⟨Z87,(R u21 Z1078 21),(R u121 Z2106 121),Z3713⟩,⟨(R u65 Z443 65),Z1363,(R u127 Z2416 127),Z3951⟩,⟨Z604,Z1553,(R u120 (R (R Z2908 u116 116) u119 119) 120),Z4066⟩,⟨Z810,Z1800,(R Z3210 u128 128),Z810⟩⟩,⟨⟨Z158,(R u85 Z1166 85),Z2196,Z3861⟩,⟨Z491,(R u60 Z1403 60),Z2462,Z3981⟩,⟨Z656,Z1596,(R u121 Z2933 121),Z4087⟩,⟨(R u21 (R u1 Z842 1) 21),Z1866,Z3327,(R u21 (R u1 Z842 1) 21)⟩⟩,⟨⟨Z187,(R u120 Z1223 120),(R u37 Z2278 37),Z3904⟩,⟨Z532,(R u85 Z1488 85),(R u52 Z2557 52),Z4021⟩,⟨Z724,Z1640,(R u57 Z2953 57),(R Z4122 u106 106)⟩,⟨(R Z932 u81 81),(R u101 Z1932 101),Z3449,(R Z932 u81 81)⟩⟩⟩,⟨⟨⟨Z35,(R (R Z1039 u92 92) u116 116),Z2048,Z3619⟩,⟨Z399,Z1312,(R Z2376 u106 106),Z3932⟩,⟨Z563,Z1539,Z2753,Z4048⟩,⟨Z790,Z1732,Z3158,Z790⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1104 85),(R Z2138 u44 44),Z3722⟩,⟨Z455,Z1379,(R u127 Z2424 127),Z3961⟩,⟨Z613,Z1580,(R u57 Z2915 57),Z4070⟩,⟨Z814,(R u115 Z1811 115),(R (R u127 (R (R Z3262 u119 119) u123 123) 127) u128 128),Z814⟩⟩,⟨⟨Z172,Z1182,(R Z2219 u123 123),Z3872⟩,⟨Z502,(R u60 Z1409 60),Z2472,Z3990⟩,⟨(R Z669 u69 69),Z1600,(R u121 Z2941 121),Z4099⟩,⟨Z901,(R Z1870 u116 116),Z3337,Z901⟩⟩,⟨⟨Z287,(R u120 Z1228 120),(R u101 Z2317 101),Z3909⟩,⟨Z542,Z1500,(R Z2591 u116 116),Z4025⟩,⟨Z771,(R (R Z1655 u92 92) u128 128),(R u121 Z2979 121),Z4131⟩,⟨Z967,(R u101 Z1937 101),Z3524,Z967⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u85 Z1060 85),(R u120 Z2054 120),Z3656⟩,⟨Z405,(R Z1335 u92 92),(R Z2381 u106 106),Z3943⟩,⟨(R Z589 u44 44),Z1543,(R u120 Z2792 120),Z4053⟩,⟨Z795,Z1754,Z3180,Z795⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1108 85),Z2142,Z3759⟩,⟨Z472,(R (R Z1391 u92 92) u123 123),Z2430,Z3966⟩,⟨(R Z617 u92 92),Z1585,(R u57 Z2921 57),Z4079⟩,⟨Z818,Z1822,Z3280,Z818⟩⟩,⟨⟨Z177,(R u120 Z1215 120),Z2254,Z3878⟩,⟨Z515,(R u60 Z1414 60),(R Z2484 u128 128),Z3999⟩,⟨Z694,Z1627,(R (R u121 Z2945 121) u123 123),Z4105⟩,⟨Z923,(R u101 Z1891 101),Z3408,Z923⟩⟩,⟨⟨(R Z297 u69 69),(R u57 Z1251 57),Z2329,Z3919⟩,⟨Z546,Z1515,(R (R (R (R u115 Z2642 115) u116 116) u119 119) u123 123),Z4032⟩,⟨Z777,Z1659,(R u57 Z3015 57),Z4142⟩,⟨(R u115 Z971 115),(R u101 Z1941 101),Z3569,(R u115 Z971 115)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u115 Z982 115),(R u101 Z1997 101),Z3579⟩,⟨Z332,(R u121 Z1277 121),Z2358,Z3925⟩,⟨Z554,Z1529,(R u52 Z2663 52),Z4038⟩,⟨Z783,(R u101 (R u65 Z1692 65) 101),(R Z3129 u63 63),Z783⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1073 85),(R u57 Z2067 57),Z3708⟩,⟨(R u65 Z437 65),(R Z1340 u92 92),Z2413,Z3948⟩,⟨Z595,Z1548,Z2804,Z4060⟩,⟨Z807,Z1796,(R Z3206 u128 128),Z807⟩⟩,⟨⟨Z141,Z1128,(R Z2193 u44 44),Z3833⟩,⟨Z480,Z1400,(R Z2458 u44 44),Z3972⟩,⟨Z648,Z1591,(R u57 Z2929 57),Z4084⟩,⟨Z823,Z1849,Z3321,Z823⟩⟩,⟨⟨Z183,Z1220,(R (R Z2272 u106 106) u124 124),Z3900⟩,⟨Z525,(R u85 Z1481 85),Z2541,Z4018⟩,⟨Z720,Z1632,(R u60 (R u57 Z2950 57) 60),(R Z4115 u106 106)⟩,⟨Z928,(R u101 (R Z1904 u69 69) 101),Z3436,Z928⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u52 Z1007 52),Z2042,Z3613⟩,⟨Z344,Z1309,Z2370,(R Z3929 u106 106)⟩,⟨Z558,Z1536,(R u101 (R u85 Z2736 85) 101),Z4042⟩,⟨Z787,Z1712,(R u127 (R u121 Z3143 121) 127),Z787⟩⟩,⟨⟨(R u1 Z91 1),(R u21 Z1080 21),(R u121 Z2109 121),Z3715⟩,⟨(R u65 Z447 65),Z1364,Z2417,Z3952⟩,⟨Z606,Z1556,(R (R u120 (R Z2909 u119 119) 120) u128 128),Z4067⟩,⟨Z811,(R u115 Z1801 115),(R (R u127 (R (R Z3258 u119 119) u123 123) 127) u128 128),Z811⟩⟩,⟨⟨Z159,(R u85 Z1167 85),Z2201,Z3865⟩,⟨Z496,(R u60 Z1404 60),Z2463,Z3983⟩,⟨(R Z665 u69 69),(R u127 Z1597 127),(R u121 Z2934 121),Z4088⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z1867 u116 116),Z3328,(R u21 (R u1 Z847 1) 21)⟩⟩,⟨⟨Z189,(R u120 Z1224 120),(R u37 Z2287 37),Z3906⟩,⟨Z533,(R u85 Z1490 85),(R Z2588 u116 116),Z4022⟩,⟨Z747,Z1646,(R u57 Z2954 57),Z4124⟩,⟨(R Z933 u81 81),(R u101 Z1933 101),Z3458,(R Z933 u81 81)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z1040 u92 92) u116 116),(R u120 Z2049 120),Z3620⟩,⟨Z401,Z1313,(R Z2377 u106 106),Z3935⟩,⟨Z565,Z1540,Z2770,Z4050⟩,⟨Z792,Z1735,Z3161,Z792⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1105 85),(R Z2139 u44 44),Z3724⟩,⟨Z459,Z1384,(R u127 Z2425 127),Z3963⟩,⟨(R Z614 u92 92),Z1582,(R u57 Z2917 57),Z4071⟩,⟨Z815,Z1813,(R u127 (R (R Z3263 u119 119) u123 123) 127),Z815⟩⟩,⟨⟨Z174,Z1187,(R Z2220 u123 123),Z3874⟩,⟨(R Z511 u106 106),(R u60 Z1410 60),Z2476,Z3993⟩,⟨(R Z670 u69 69),Z1606,(R u121 Z2942 121),Z4100⟩,⟨Z920,(R u37 Z1882 37),Z3339,Z920⟩⟩,⟨⟨Z288,Z1229,(R u101 Z2320 101),Z3910⟩,⟨Z543,Z1504,Z2592,Z4026⟩,⟨Z772,(R Z1656 u128 128),(R u121 Z2981 121),Z4133⟩,⟨Z968,(R u101 Z1938 101),Z3563,Z968⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u85 Z1062 85),(R u120 Z2056 120),Z3665⟩,⟨Z406,(R Z1336 u92 92),Z2382,Z3944⟩,⟨(R Z590 u44 44),Z1544,(R u120 Z2793 120),(R Z4054 u106 106)⟩,⟨Z796,Z1757,Z3181,Z796⟩⟩,⟨⟨(R u65 Z127 65),(R u85 Z1109 85),(R Z2143 u44 44),Z3762⟩,⟨Z474,(R (R Z1392 u92 92) u123 123),Z2435,Z3967⟩,⟨Z618,(R u127 Z1586 127),(R u57 Z2922 57),Z4080⟩,⟨Z819,(R u52 Z1830 52),(R u60 Z3283 60),Z819⟩⟩,⟨⟨Z178,Z1216,Z2256,Z3879⟩,⟨Z517,Z1415,(R Z2485 u128 128),Z4001⟩,⟨Z700,Z1628,Z2946,Z4106⟩,⟨Z924,(R u101 Z1892 101),Z3412,Z924⟩⟩,⟨⟨(R Z298 u69 69),(R u121 Z1265 121),Z2341,Z3920⟩,⟨Z547,Z1516,(R (R (R u115 Z2644 115) u116 116) u123 123),Z4034⟩,⟨Z778,(R u37 (R u1 Z1666 1) 37),(R u60 (R u52 Z3070 52) 60),Z4143⟩,⟨(R u115 Z972 115),(R u37 Z1969 37),Z3570,(R u115 Z972 115)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z983 u81 81),(R u101 Z1999 101),Z3582⟩,⟨Z334,(R u121 Z1280 121),Z2359,Z3926⟩,⟨Z555,Z1530,(R u60 (R u52 Z2667 52) 60),(R Z4039 u106 106)⟩,⟨Z784,(R u101 (R u65 Z1698 65) 101),(R u127 (R u121 Z3132 121) 127),Z784⟩⟩,⟨⟨(R u65 Z70 65),(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u57 Z2070 57),Z3710⟩,⟨(R u65 Z440 65),Z1341,(R u127 Z2414 127),Z3949⟩,⟨Z596,Z1550,(R (R u120 (R (R Z2906 u116 116) u119 119) 120) u128 128),Z4063⟩,⟨Z808,(R u115 Z1797 115),(R Z3207 u128 128),Z808⟩⟩,⟨⟨Z149,(R u85 Z1156 85),(R Z2194 u44 44),Z3835⟩,⟨Z486,(R u60 Z1401 60),(R Z2460 u44 44),Z3973⟩,⟨Z650,(R u127 Z1592 127),(R u121 Z2931 121),Z4085⟩,⟨Z827,Z1853,Z3322,Z827⟩⟩,⟨⟨Z184,(R u120 Z1221 120),(R (R Z2273 u106 106) u124 124),Z3902⟩,⟨Z530,(R u85 Z1482 85),(R u52 Z2553 52),Z4019⟩,⟨Z722,Z1634,(R u57 Z2951 57),(R Z4116 u106 106)⟩,⟨Z929,(R u37 Z1910 37),Z3437,Z929⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1016,(R u120 Z2043 120),Z3614⟩,⟨(R Z349 u69 69),Z1310,Z2371,Z3930⟩,⟨Z560,Z1537,(R u101 (R u85 Z2745 85) 101),Z4044⟩,⟨Z788,Z1726,(R u127 (R u121 Z3144 121) 127),Z788⟩⟩,⟨⟨(R u1 Z92 1),(R u21 Z1081 21),(R Z2112 u106 106),Z3716⟩,⟨(R u65 Z449 65),Z1365,(R u127 Z2418 127),Z3953⟩,⟨Z609,Z1559,(R (R u120 (R (R Z2910 u116 116) u119 119) 120) u128 128),(R Z4068 u106 106)⟩,⟨Z812,(R u115 Z1808 115),(R (R u127 (R (R Z3259 u119 119) u123 123) 127) u128 128),Z812⟩⟩,⟨⟨Z161,(R u85 Z1169 85),Z2214,Z3866⟩,⟨Z497,Z1406,Z2466,Z3985⟩,⟨(R Z666 u69 69),(R u127 Z1598 127),(R u121 Z2939 121),Z4092⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z1868 u116 116),Z3331,(R u21 (R u1 Z849 1) 21)⟩⟩,⟨⟨Z190,(R u120 Z1226 120),(R u101 Z2304 101),(R Z3907 u106 106)⟩,⟨Z539,(R u85 Z1493 85),(R Z2589 u116 116),(R Z4023 u106 106)⟩,⟨Z748,(R Z1653 u92 92),(R u57 Z2956 57),Z4125⟩,⟨(R Z934 u81 81),(R u101 Z1934 101),Z3467,(R Z934 u81 81)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z1041 u92 92) u116 116),(R u120 Z2051 120),Z3632⟩,⟨Z403,Z1314,(R Z2378 u106 106),Z3938⟩,⟨(R Z587 u44 44),Z1541,(R u120 Z2790 120),Z4051⟩,⟨Z793,Z1750,Z3162,Z793⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1106 85),(R Z2140 u44 44),Z3756⟩,⟨Z463,(R (R Z1389 u92 92) u123 123),(R u127 Z2427 127),Z3964⟩,⟨(R Z615 u92 92),(R u127 Z1583 127),(R u57 Z2918 57),Z4074⟩,⟨Z816,Z1818,(R u60 Z3276 60),Z816⟩⟩,⟨⟨Z175,Z1199,(R Z2221 u123 123),Z3875⟩,⟨Z512,(R u60 Z1412 60),(R Z2482 u128 128),(R Z3995 u106 106)⟩,⟨Z671,Z1610,(R u121 Z2943 121),(R Z4103 u106 106)⟩,⟨Z921,(R u37 (R Z1888 u5 5) 37),Z3341,Z921⟩⟩,⟨⟨Z291,Z1235,(R u101 Z2322 101),Z3916⟩,⟨Z544,Z1512,(R Z2593 u116 116),Z4028⟩,⟨Z773,(R (R Z1657 u92 92) u128 128),(R u60 (R u57 Z3002 57) 60),Z4136⟩,⟨(R u115 Z969 115),(R u101 Z1939 101),Z3564,(R u115 Z969 115)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u85 Z1064 85),(R u120 Z2057 120),Z3668⟩,⟨(R u1 Z408 1),(R Z1337 u92 92),Z2389,Z3945⟩,⟨(R Z591 u44 44),Z1545,(R u120 Z2794 120),Z4055⟩,⟨Z797,(R Z1760 u106 106),Z3182,Z797⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1110 85),Z2170,Z3763⟩,⟨Z475,Z1395,Z2438,Z3968⟩,⟨(R Z642 u5 5),Z1587,(R u57 Z2924 57),(R Z4081 u106 106)⟩,⟨Z820,(R Z1840 u44 44),Z3317,Z820⟩⟩,⟨⟨Z180,(R u120 Z1217 120),Z2258,Z3881⟩,⟨Z518,(R u21 Z1456 21),(R Z2486 u128 128),Z4006⟩,⟨Z704,Z1629,(R u60 (R u57 Z2947 57) 60),Z4109⟩,⟨Z925,(R u101 Z1895 101),Z3424,Z925⟩⟩,⟨⟨Z308,(R u121 Z1268 121),Z2342,Z3922⟩,⟨Z548,Z1519,(R (R (R (R u115 Z2645 115) u116 116) u119 119) u123 123),Z4035⟩,⟨Z780,(R u37 (R u1 Z1672 1) 37),(R (R u60 (R Z3075 u44 44) 60) u188 188),Z4146⟩,⟨Z979,(R u101 Z1985 101),Z3572,Z979⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z989,Z2011,Z3598⟩,⟨Z335,Z1288,Z2365,Z3927⟩,⟨Z556,Z1532,(R u37 (R u21 Z2719 21) 37),Z4040⟩,⟨Z785,(R u101 (R u65 Z1703 65) 101),(R u121 Z3137 121),Z785⟩⟩,⟨⟨(R u65 Z71 65),Z1076,(R u121 Z2102 121),Z3712⟩,⟨(R u65 Z441 65),Z1362,Z2415,(R Z3950 u106 106)⟩,⟨Z602,Z1551,(R (R u120 (R (R Z2907 u116 116) u119 119) 120) u128 128),Z4065⟩,⟨Z809,(R u115 Z1799 115),(R Z3208 u128 128),Z809⟩⟩,⟨⟨Z155,(R u85 Z1157 85),(R Z2195 u44 44),Z3854⟩,⟨Z488,Z1402,(R Z2461 u44 44),Z3979⟩,⟨Z651,(R u127 Z1595 127),(R u121 Z2932 121),Z4086⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1865 u116 116),Z3325,(R u21 (R u1 Z836 1) 21)⟩⟩,⟨⟨Z185,Z1222,(R (R Z2275 u106 106) u124 124),Z3903⟩,⟨Z531,(R u85 Z1487 85),(R u52 Z2554 52),Z4020⟩,⟨Z723,Z1635,(R u57 Z2952 57),(R Z4119 u106 106)⟩,⟨(R Z930 u81 81),(R u37 Z1911 37),Z3439,(R Z930 u81 81)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R (R Z1037 u92 92) u116 116),(R u120 Z2045 120),Z3615⟩,⟨(R Z352 u69 69),Z1311,Z2375,Z3931⟩,⟨Z561,Z1538,(R u101 (R u85 Z2746 85) 101),Z4045⟩,⟨Z789,Z1729,(R u121 Z3150 121),Z789⟩⟩,⟨⟨(R u1 Z99 1),(R u85 Z1103 85),Z2135,Z3718⟩,⟨(R u65 Z450 65),Z1366,(R u127 Z2420 127),Z3959⟩,⟨(R Z612 u92 92),Z1561,(R (R u120 (R Z2911 u116 116) 120) u128 128),Z4069⟩,⟨Z813,Z1809,(R (R u127 (R Z3260 u123 123) 127) u128 128),Z813⟩⟩,⟨⟨Z164,(R Z1180 u119 119),(R Z2217 u123 123),Z3868⟩,⟨Z499,(R u60 Z1407 60),Z2468,Z3987⟩,⟨(R Z668 u69 69),(R u127 Z1599 127),(R u121 Z2940 121),Z4094⟩,⟨Z883,(R Z1869 u116 116),Z3333,Z883⟩⟩,⟨⟨Z284,(R u120 Z1227 120),(R u101 Z2311 101),Z3908⟩,⟨Z541,Z1496,(R Z2590 u116 116),Z4024⟩,⟨Z751,(R (R Z1654 u92 92) u128 128),(R u121 Z2977 121),Z4128⟩,⟨Z936,(R u101 Z1936 101),Z3521,Z936⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u21 (R Z1059 u5 5) 21),(R u120 Z2053 120),Z3635⟩,⟨Z404,Z1331,(R Z2380 u106 106),Z3941⟩,⟨(R Z588 u44 44),Z1542,(R u120 Z2791 120),Z4052⟩,⟨Z794,Z1751,Z3179,Z794⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1107 85),(R Z2141 u44 44),Z3758⟩,⟨Z471,(R (R Z1390 u92 92) u123 123),(R u127 Z2428 127),Z3965⟩,⟨(R Z616 u92 92),Z1584,(R u57 Z2919 57),Z4077⟩,⟨Z817,(R u52 Z1821 52),(R u60 Z3277 60),Z817⟩⟩,⟨⟨Z176,Z1213,(R Z2222 u123 123),Z3876⟩,⟨Z513,(R u60 Z1413 60),Z2483,Z3997⟩,⟨Z683,Z1618,(R u121 Z2944 121),Z4104⟩,⟨Z922,(R u101 Z1890 101),Z3359,Z922⟩⟩,⟨⟨(R Z296 u69 69),(R u57 Z1239 57),Z2325,Z3918⟩,⟨Z545,Z1513,(R (R (R (R u115 Z2641 115) u116 116) u119 119) u123 123),Z4029⟩,⟨Z775,(R (R Z1658 u92 92) u128 128),(R u60 (R u57 Z3003 57) 60),Z4139⟩,⟨Z970,(R u101 Z1940 101),Z3566,Z970⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u85 Z1066 85),Z2059,Z3670⟩,⟨Z429,(R Z1338 u92 92),Z2409,Z3946⟩,⟨Z592,Z1546,(R u120 Z2795 120),Z4056⟩,⟨Z804,(R Z1763 u106 106),Z3184,Z804⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1111 85),(R Z2191 u44 44),Z3764⟩,⟨Z477,Z1397,(R Z2456 u44 44),Z3969⟩,⟨Z645,(R u127 Z1588 127),(R u57 Z2925 57),(R Z4082 u106 106)⟩,⟨Z821,Z1845,Z3318,Z821⟩⟩,⟨⟨Z181,(R u120 Z1218 120),Z2267,Z3897⟩,⟨Z519,(R u21 Z1461 21),(R Z2487 u128 128),Z4013⟩,⟨Z718,Z1630,(R u60 (R u57 Z2948 57) 60),Z4112⟩,⟨Z926,(R u101 Z1896 101),Z3432,Z926⟩⟩,⟨⟨Z309,(R u121 Z1271 121),Z2345,Z3923⟩,⟨Z550,Z1524,(R u60 (R u52 Z2661 52) 60),Z4036⟩,⟨Z781,(R u37 (R u1 Z1677 1) 37),Z3105,Z4159⟩,⟨(R u115 Z980 115),(R u101 Z1986 101),Z3574,(R u115 Z980 115)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
