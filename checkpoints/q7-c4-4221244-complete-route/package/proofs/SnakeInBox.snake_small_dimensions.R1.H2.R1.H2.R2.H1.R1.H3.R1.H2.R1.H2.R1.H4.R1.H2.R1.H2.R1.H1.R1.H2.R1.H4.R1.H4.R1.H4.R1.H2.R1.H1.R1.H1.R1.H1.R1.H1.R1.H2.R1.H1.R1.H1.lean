import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2076024 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227927) (lf 57349) (lf 57349)) (lf 53328528744465) (lf 292768064666468384) (lf 14967070935)) (node (node (lf 79791760605864921497911300) (lf 3342691) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 97318121808009) (lf 44535120453701) (lf 7047274569)) (node (node (lf 10403111059) (lf 123157382692916) (lf 10403111059) (lf 10403111059)) (lf 62125695672361) (lf 53331750412361) (lf 16040714415)) (node (lf 7969822186296669536392) (lf 8254873627) (lf 9076770979996205891734) (lf 16846119099))) (node (node (node (lf 4630814725) (lf 3162411) (lf 4630814725) (lf 4630814725)) (lf 1008911880453062800) (lf 141300197630113) (lf 9445746397716005126304)) (node (node (lf 7379382255801213173892) (lf 83572547584016) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1417261) (lf 8560262142083443769480) (lf 132506789404873)) (node (node (lf 3557007381) (lf 125357211287616) (lf 3557007381) (lf 3557007381)) (lf 106114751766673) (lf 114912858284177) (lf 9445818464107209818288)) (node (lf 33537051025429) (lf 68723570860085) (lf 8255168603) (lf 9445872513900345131196))) (node (node (node (lf 2617319431) (lf 3244351) (lf 2617319431) (lf 2617319431)) (lf 125905424130181) (lf 112713432342661) (lf 486445941139456036)) (node (node (lf 113811198713999) (lf 105563317338136) (lf 113811198713999) (lf 113811198713999)) (lf 15906349229) (lf 5167947789) (lf 68726792429645)) (node (node (lf 1677910023) (lf 131956428636256) (lf 1677910023) (lf 1677910023)) (lf 33538661834789) (lf 1728595) (lf 2007251)) (node (lf 8117414155484147122316) (lf 106115557187741) (lf 8389402717) (lf 17249050817))) (node (node (node (lf 7305658333200028598407) (lf 3293515) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 126455515504774) (lf 56630687883271) (lf 4353900032388126785574)) (node (node (lf 7674566190327676371080) (lf 126454307012636) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 11879702671) (lf 7449747535) (lf 1135039063399170220)) (node (lf 13745371906056) (lf 9002857885867424645268) (lf 6174572564) (lf 974951)) (node (lf 2214830105) (lf 9298023808194401697964) (lf 1135030266232520860) (lf 3326211)))) (node (node (node (node (lf 1106053) (lf 3244321) (lf 1106053) (lf 1106053)) (lf 88521223381137) (lf 35738289045536) (lf 53332690051153)) (node (node (lf 110511187370119) (lf 3260781) (lf 110511187370119) (lf 110511187370119)) (lf 8560081976655523119240) (lf 44535120437257) (lf 62129454227529)) (node (node (lf 7748434236364146507923) (lf 138550545711156) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 62126769446953) (lf 53331750395977) (lf 62129722499121)) (node (lf 3959660571) (lf 12685107355) (lf 123709622509721) (lf 68727731888189))) (node (node (node (lf 11074084997) (lf 3309867) (lf 11074084997) (lf 11074084997)) (lf 29139809902597) (lf 9445602264933595480224) (lf 6913040483)) (node (node (lf 86321394720901) (lf 1179664) (lf 86321394720901) (lf 86321394720901)) (lf 4094009381) (lf 745551) (lf 132506789388457)) (node (node (lf 99516071190675) (lf 117661166649416) (lf 99516071190675) (lf 99516071190675)) (lf 132503030800529) (lf 132505178579145) (lf 974931)) (node (lf 51131384602653) (lf 68723839311925) (lf 14832853147) (lf 9445872510601273245884))) (node (node (node (lf 2617434119) (lf 3227973) (lf 2617434119) (lf 2617434119)) (lf 810742502202318980) (lf 112163609419908) (lf 9003074085041039229124)) (node (node (lf 44531361898505) (lf 125354526933016) (lf 44531361898505) (lf 44531361898505)) (lf 3288719399) (lf 14832771277) (lf 13429788193594314162220)) (node (node (lf 5838659591) (lf 138553766936676) (lf 5838659591) (lf 5838659591)) (lf 32988906012708) (lf 14698602707) (lf 2023635)) (node (lf 2214780943) (lf 139100906021021) (lf 6241755165) (lf 141304224686305))) (node (node (node (lf 22541666164743) (lf 3244369) (lf 22541666164743) (lf 22541666164743)) (lf 26940786663433) (lf 127007486189767) (lf 131407143297191)) (node (node (lf 7674638256168252833928) (lf 1376296) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16040452263) (lf 5302181903) (lf 62129856897071)) (node (lf 101715094462613) (lf 106115288604825) (lf 531476438915366934) (lf 2023639)) (node (lf 2214797329) (lf 9298023808193998979228) (lf 53332690034775) (lf 3227913)))) (node (node (node (node (lf 1089541) (lf 3260709) (lf 1089541) (lf 1089541)) (lf 123705863938193) (lf 106115691389089) (lf 436900847076114464)) (node (node (lf 110510650499205) (lf 3309935) (lf 110510650499205) (lf 110510650499205)) (lf 385069) (lf 468418346611146760) (lf 57731139051561)) (node (node (lf 1946329107) (lf 1835104) (lf 1946329107) (lf 1946329107)) (lf 106114751783081) (lf 62127843385361) (lf 508967238012370992)) (node (lf 102814874558611) (lf 12550824091) (lf 123159866687640) (lf 68727664771132))) (node (node (node (lf 13221601413) (lf 3326257) (lf 13221601413) (lf 13221601413)) (lf 55528894275589) (lf 5167980613) (lf 1876069)) (node (node (lf 112710479093893) (lf 123154966773776) (lf 112710479093893) (lf 112710479093893)) (lf 3984766962290204639244) (lf 1794255) (lf 1080992019110461608)) (node (node (lf 99516071190661) (lf 131954818023496) (lf 99516071190661) (lf 99516071190661)) (lf 3557187603) (lf 132505178579089) (lf 1007667)) (node (lf 3394471143134332092428) (lf 33538661785629) (lf 16846119067) (lf 1153058960071049438))) (node (node (node (lf 10134560903) (lf 3211591) (lf 10134560903) (lf 10134560903)) (lf 56628003282983) (lf 47834058006599) (lf 9003074083391570215076)) (node (node (lf 26940249612297) (lf 92369446043676) (lf 26940249612297) (lf 26940249612297)) (lf 4228243495) (lf 15906480325) (lf 132507057823917)) (node (lf 83573018345606) (lf 32988905898004) (lf 6241804357) (lf 2056371)) (node (lf 6375858209) (lf 106115557073053) (lf 123709890977949) (lf 1157563658807279808))) (node (node (node (lf 22541666164741) (lf 3195229) (lf 22541666164741) (lf 22541666164741)) (lf 468396903785332744) (lf 127007083520135) (lf 9076870068535266164902)) (node (node (lf 3422724115) (lf 125355600674856) (lf 3422724115) (lf 3422724115)) (lf 1450033) (lf 16040730831) (lf 1648378493358686254)) (node (lf 119307280507017) (lf 1531963) (lf 122610110881943) (lf 8389615675)) (node (lf 6509830161) (lf 1432179870104240174) (lf 6510338127) (lf 3244303)))) (node (node (node (node (lf 4630585349) (lf 3211559) (lf 4630585349) (lf 4630585349)) (lf 123708011454617) (lf 106115557105825) (lf 123709890896033)) (node (node (lf 92919001391241) (lf 3219847) (lf 92919001391241) (lf 92919001391241)) (lf 1433773) (lf 8560262142083443769540) (lf 7047028777)) (node (node (lf 29138736029701) (lf 2064508) (lf 29138736029701) (lf 29138736029701)) (lf 132504104607919) (lf 101553901283135817486237712) (lf 132507192107185)) (node (lf 119857237680274) (lf 35738222026805) (lf 6376104027) (lf 141304224653533))) (node (node (node (lf 7231862348606289805445) (lf 3195197) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 99517413531813) (lf 6778626117) (lf 59930430971973)) (node (node (lf 3154255887) (lf 85772107743256) (lf 3154255887) (lf 3154255887)) (lf 15906250925) (lf 6241787981) (lf 68727060930661)) (node (node (lf 810733704834072708) (lf 126458199326806) (lf 810733704834072708) (lf 810733704834072708)) (lf 12148170899) (lf 132506252353681) (lf 549504032302579762)) (node (lf 6936696433977169445004) (lf 95507501207548606221221916) (lf 68725987057755) (lf 1153056760510791870))) (node (node (node (lf 11208351879) (lf 3162443) (lf 11208351879) (lf 11208351879)) (lf 96218610196615) (lf 47833655336967) (lf 56631493189671)) (node (node (lf 2951695233922430500872) (lf 109961632350236) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 7449468943) (lf 8707854109071898083468) (lf 139104127590605)) (node (lf 13745439023113) (lf 9002857885867424759972) (lf 6174687300) (lf 9224480056518695862450)) (node (lf 279240770828025870) (lf 139100905971885) (lf 139103322218653) (lf 3227907))) (node (node (node (lf 40134926016521) (lf 3318163) (lf 40134926016521) (lf 40134926016521)) (lf 101716168335525) (lf 963883583378350214) (lf 7047274597)) (node (node (lf 3025491222364862709779) (lf 1474612) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 35737416622097) (lf 13893165199) (lf 16175194287)) (node (lf 119307817394313) (lf 8254890043) (lf 122609976533143) (lf 16980599003)) (node (lf 53328528777241) (lf 1581121) (lf 15101321435) (lf 3227925))))) (node (node (node (node (node (lf 155653) (lf 3244315) (lf 155653) (lf 155653)) (lf 53330676293657) (lf 35738289143856) (lf 14967038159)) (node (node (lf 84122371432583) (lf 3178861) (lf 84122371432583) (lf 84122371432583)) (lf 128104984289445) (lf 57729259987013) (lf 7047274537)) (node (node (lf 14161207443) (lf 125356405981236) (lf 14161207443) (lf 14161207443)) (lf 35737416605713) (lf 62127843434569) (lf 1080995317645164718)) (node (lf 7969822190145161576584) (lf 4501284810151336230938) (lf 9076798002144061472918) (lf 2072701))) (node (node (node (lf 2508919334607006007301) (lf 3195179) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 1351717) (lf 7121298999747529801888) (lf 9445746397715736690848)) (node (node (lf 7379454313395251101828) (lf 85771570872336) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 3288703013) (lf 8560262142083443753096) (lf 132506789404841)) (node (node (lf 3556941829) (lf 126456722931776) (lf 3556941829) (lf 3556941829)) (lf 132504104607917) (lf 132506252353743) (lf 9445818464106941382832)) (node (lf 51129237069845) (lf 68723570860061) (lf 8255135771) (lf 9445872513900345000124))) (node (node (node (lf 4764803079) (lf 3277119) (lf 4764803079) (lf 4764803079)) (lf 99517413499013) (lf 125907571875973) (lf 468429893160960036)) (node (node (lf 113261375774854) (lf 109961363914776) (lf 113261375774854) (lf 113261375774854)) (lf 15906218125) (lf 7315628109) (lf 68726792429613)) (node (node (lf 5838675991) (lf 138553498501216) (lf 5838675991) (lf 5838675991)) (lf 33538661834773) (lf 712787) (lf 2007219)) (node (lf 8117414157133615890572) (lf 139101174472891) (lf 6510321693) (lf 17248952545))) (node (node (node (lf 1122313) (lf 3342667) (lf 1122313) (lf 1122313)) (lf 1384489) (lf 12027664488512367419398) (lf 4353927054535982366758)) (node (node (lf 7674638247921714299016) (lf 131951865233436) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 16040468655) (lf 5436465167) (lf 1135037413527748780)) (node (lf 17593863946248) (lf 106115288703145) (lf 1761367) (lf 974935)) (node (lf 2214830097) (lf 9298023808194401697948) (lf 1135028616763637916) (lf 3350935)))) (node (node (node (node (lf 1204357) (lf 3326241) (lf 1204357) (lf 1204357)) (lf 106113677893785) (lf 35738154827808) (lf 53332690051105)) (node (node (lf 110512261111943) (lf 3309933) (lf 110512261111943) (lf 110512261111943)) (lf 8560118005452542083208) (lf 468418346611163204) (lf 62129454227497)) (node (node (lf 1220629) (lf 1572928) (lf 1220629) (lf 1220629)) (lf 62125695639569) (lf 62128917192781) (lf 508967238281003088)) (node (lf 6107144219) (lf 16845873339) (lf 119311441666201) (lf 68726792364093))) (node (node (node (lf 13221568645) (lf 3326251) (lf 13221568645) (lf 13221568645)) (lf 55528894308389) (lf 9445602264933327044768) (lf 194620404039779)) (node (node (lf 95117487743109) (lf 105562780467216) (lf 95117487743109) (lf 95117487743109)) (lf 3020201997) (lf 181425459019852) (lf 128108474212521)) (node (node (lf 99516339626131) (lf 123158724870216) (lf 99516339626131) (lf 99516339626131)) (lf 132504104607889) (lf 114912724066449) (lf 974899)) (node (lf 51129237020685) (lf 35738221912093) (lf 14967070931) (lf 17248936127))) (node (node (node (lf 4764917767) (lf 3260741) (lf 4764917767) (lf 4764917767)) (lf 1026915284316102788) (lf 125357748953220) (lf 9003074085041039229092)) (node (node (lf 44533509398543) (lf 126454038577176) (lf 44533509398543) (lf 44533509398543)) (lf 4228259887) (lf 15906513101) (lf 13429788191944442740780)) (node (node (lf 10256777027746147745798) (lf 131956831289446) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 32988906012692) (lf 14430134419) (lf 2023603)) (node (lf 4228128791) (lf 106115557138605) (lf 8389369885) (lf 141304224686273))) (node (node (node (lf 40133852209159) (lf 3293521) (lf 40133852209159) (lf 40133852209159)) (lf 26940786647049) (lf 113812943986823) (lf 9076870068535266394310)) (node (node (lf 1204243) (lf 105564391079976) (lf 1204243) (lf 1204243)) (lf 12819226767) (lf 7449862223) (lf 62129856700463)) (node (lf 88520954929289) (lf 105565532881064) (lf 531472590289027094) (lf 16577781975)) (node (lf 4362346521) (lf 1564735) (lf 6510338139) (lf 3326217)))) (node (node (node (node (lf 872488965) (lf 3309861) (lf 872488965) (lf 872488965)) (lf 123708011454621) (lf 141300197744817) (lf 53332622934048)) (node (node (lf 92919001325701) (lf 3342703) (lf 92919001325701) (lf 92919001325701)) (lf 483373) (lf 114912455614661) (lf 7584161865)) (node (node (lf 3556941843) (lf 1867876) (lf 3556941843) (lf 3556941843)) (lf 97318524493969) (lf 62128917192721) (lf 508966138500743216)) (node (lf 120407060603027) (lf 16845856923) (lf 119311374549144) (lf 563017030879117372))) (node (node (node (lf 11074183301) (lf 3162419) (lf 11074183301) (lf 11074183301)) (lf 10773132750418941878276) (lf 55530505183301) (lf 59930162520133)) (node (node (lf 112711552966797) (lf 125353990062096) (lf 112711552966797) (lf 112711552966797)) (lf 11879686309) (lf 14631420108) (lf 1049465172316979368)) (node (node (lf 99516339626117) (lf 138551887888456) (lf 99516339626117) (lf 99516339626117)) (lf 3959840787) (lf 132506252353737) (lf 811091)) (node (lf 88521223397525) (lf 68723570810925) (lf 9224371956933029675162) (lf 1153058960071049406))) (node (node (node (lf 11208302727) (lf 3227975) (lf 11208302727) (lf 11208302727)) (lf 56627600613383) (lf 56630151028807) (lf 9003074085041038983332)) (node (node (lf 44532435656713) (lf 98966515908636) (lf 44532435656713) (lf 44532435656713)) (lf 3154436111) (lf 13758931085) (lf 139104396091597)) (node (lf 117657878806662) (lf 101716973625493) (lf 6241804309) (lf 1859795)) (node (lf 1812127759) (lf 139101174472877) (lf 139103053766813) (lf 3162371))) (node (node (node (lf 40133852209157) (lf 3277149) (lf 40133852209157) (lf 40133852209157)) (lf 468400752277372936) (lf 127008023109831) (lf 9076870067985174806694)) (node (node (lf 5570207763) (lf 126455112319016) (lf 5570207763) (lf 5570207763)) (lf 35737416622121) (lf 14027448463) (lf 16175194343)) (node (lf 119309428007063) (lf 4228358203) (lf 135804250415303) (lf 8255135803)) (node (lf 6510092321) (lf 12953575611) (lf 6376087639) (lf 3293455)))) (node (node (node (node (lf 4630618117) (lf 3227943) (lf 4630618117) (lf 4630618117)) (lf 123708011454609) (lf 141300197728433) (lf 9445746397716005191888)) (node (node (lf 110511187435657) (lf 3277179) (lf 110511187435657) (lf 110511187435657)) (lf 1532077) (lf 7969930299079227113608) (lf 132506789404901)) (node (node (lf 1677893637) (lf 109964048269376) (lf 1677893637) (lf 1677893637)) (lf 106114751766697) (lf 101553901350691461298487312) (lf 9445818464107210014928)) (node (lf 119859250954395) (lf 35738222026781) (lf 8255152219) (lf 141304224653501))) (node (node (node (lf 1105927) (lf 3244349) (lf 1105927) (lf 1105927)) (lf 125905692598437) (lf 6778560517) (lf 57731139018789)) (node (node (lf 3154239495) (lf 92369177608216) (lf 3154239495) (lf 3154239495)) (lf 12684992677) (lf 7315529805) (lf 62129722662989)) (node (node (lf 1237015) (lf 131955757547606) (lf 1237015) (lf 1237015)) (lf 12550824083) (lf 8855446076609906966728) (lf 2023669)) (node (lf 8117288054694580748428) (lf 95509714830349899919622172) (lf 8389369947) (lf 1126035162746568894))) (node (node (node (lf 11208417415) (lf 3195211) (lf 11208417415) (lf 11208417415)) (lf 127005338443943) (lf 56629748359175) (lf 61029808136231)) (node (node (lf 2951695242168969052172) (lf 117658213859356) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 4058562945784431820814) (lf 1695823) (lf 139104127590573)) (node (lf 18143619751945) (lf 9002857885867424759956) (lf 6174687252) (lf 16980549861)) (node (lf 423355958903881742) (lf 139100905971869) (lf 139103053652125) (lf 3252619))) (node (node (node (lf 40134926082057) (lf 3162467) (lf 40134926082057) (lf 40134926082057)) (lf 128104447402149) (lf 1035941177416278150) (lf 57731273498697)) (node (node (lf 10134659219) (lf 105565196386356) (lf 10134659219) (lf 10134659219)) (lf 62126769446959) (lf 16040845519) (lf 132507191861423)) (node (lf 6789122479188201341064) (lf 4228341811) (lf 9076798002144061571270) (lf 16980598971)) (node (lf 53328528777233) (lf 35738356260913) (lf 123710025162959) (lf 3277077))))) (node (node (node (node (node (lf 155655) (lf 3293467) (lf 155655) (lf 155655)) (lf 53330676293649) (lf 35738289143840) (lf 1008928926708973774)) (node (node (lf 110510650499207) (lf 3195245) (lf 110510650499207) (lf 110510650499207)) (lf 6789194545579406164104) (lf 40136939708425) (lf 57731273269289)) (node (node (lf 12013756563) (lf 126455917625396) (lf 12013756563) (lf 12013756563)) (lf 62126769446957) (lf 62128917192783) (lf 1974385)) (node (lf 7969822190145161560200) (lf 12819341499) (lf 9076798001593970114710) (lf 68727732019293))) (node (node (node (lf 9463472261) (lf 3244331) (lf 9463472261) (lf 9463472261)) (lf 29140078370853) (lf 9445602264933595545776) (lf 9445746396616225063072)) (node (node (lf 9887797121271134814221) (lf 92368640737296) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 4094042157) (lf 647245) (lf 128108608430249)) (node (node (lf 83417800140907063963435012) (lf 131954281152576) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 106114751733905) (lf 123709085573265) (lf 9445818463007429755056)) (node (lf 33537319477269) (lf 35738221977645) (lf 4501428942933745877018) (lf 9445872513899808129212))) (node (node (node (lf 2617368583) (lf 3350935) (lf 2617368583) (lf 2617368583)) (lf 125906229502117) (lf 125907840311429) (lf 486445941139210276)) (node (node (lf 9346855575561) (lf 117657945423896) (lf 9346855575561) (lf 9346855575561)) (lf 8707709976289488437388) (lf 6241755149) (lf 13429788193594314358860)) (node (node (lf 47830433718279) (lf 126459138850916) (lf 47830433718279) (lf 47830433718279)) (lf 29140480991253) (lf 745555) (lf 2056439)) (node (lf 2214813719) (lf 103916399665309) (lf 68725987057693) (lf 17248952513))) (node (node (node (lf 13745036271623) (lf 3178833) (lf 13745036271623) (lf 13745036271623)) (lf 26940786663461) (lf 12027736546106405347334) (lf 131407277777063)) (node (node (lf 7674638256168252850316) (lf 138548935098396) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12819226791) (lf 6375989319) (lf 1957999)) (node (lf 17593863929864) (lf 106115288703129) (lf 52232641372183) (lf 7986798679)) (node (lf 4362346525) (lf 9298023808194401632412) (lf 1135030266232406172) (lf 3178761)))) (node (node (node (node (lf 1204359) (lf 3178789) (lf 1204359) (lf 1204359)) (lf 123705863938201) (lf 106115691421857) (lf 53332689952801)) (node (node (lf 84122371432581) (lf 3342701) (lf 84122371432581) (lf 84122371432581)) (lf 8560118009301034123400) (lf 468414498119122952) (lf 7047258185)) (node (node (lf 29138736029715) (lf 1638472) (lf 29138736029715) (lf 29138736029715)) (lf 62126769446929) (lf 62128917192777) (lf 508967238281003056)) (node (lf 6107389979) (lf 12819325107) (lf 123709622395033) (lf 68727664902236))) (node (node (node (lf 10000375941) (lf 3178801) (lf 10000375941) (lf 10000375941)) (lf 55528088969221) (lf 9445602263833815416992) (lf 15504023779)) (node (node (lf 95118293082253) (lf 109960827043856) (lf 95118293082253) (lf 95118293082253)) (lf 7315234853) (lf 1695949) (lf 132506789159081)) (node (node (lf 86321931657349) (lf 125357748158536) (lf 86321931657349) (lf 86321931657349)) (lf 8855301943827497320616) (lf 132506252353741) (lf 1007715)) (node (lf 2213753419977885646860) (lf 68723839311917) (lf 14967070875) (lf 17248805055))) (node (node (node (lf 4765048839) (lf 3293509) (lf 4765048839) (lf 4765048839)) (lf 1368103) (lf 125358017388676) (lf 8707908163813707907236)) (node (node (lf 18143082815497) (lf 131951596797976) (lf 18143082815497) (lf 18143082815497)) (lf 3288719375) (lf 14027432077) (lf 139104396091621)) (node (node (lf 118207768879251) (lf 138553901154406) (lf 118207768879251) (lf 118207768879251)) (lf 29140413874196) (lf 14698569875) (lf 2056419)) (node (lf 6375612439) (lf 106115557138589) (lf 105181121531399715726917660) (lf 141304224555201))) (node (node (node (lf 40134925950983) (lf 3342673) (lf 40134925950983) (lf 40134925950983)) (lf 216195324652584968) (lf 127008023060679) (lf 9076870068535266394278)) (node (node (lf 1543675923) (lf 109962437656616) (lf 1543675923) (lf 1543675923)) (lf 16040583343) (lf 14027448519) (lf 1648379043718676558)) (node (lf 101715631349911) (lf 101716906541208) (lf 119311441748167) (lf 2056315)) (node (lf 6509830169) (lf 4362592315) (lf 53332690001999) (lf 3244301)))) (node (node (node (node (lf 1409359877) (lf 3326245) (lf 1409359877) (lf 1409359877)) (lf 106113677861009) (lf 141300197744801) (lf 53332622835744)) (node (node (lf 110511187370117) (lf 3252619) (lf 110511187370117) (lf 110511187370117)) (lf 483375) (lf 114912455614601) (lf 7584161833)) (node (node (lf 29139004497941) (lf 1884262) (lf 29139004497941) (lf 29139004497941)) (lf 132503030849705) (lf 101553901350691461298487368) (lf 132507192107241)) (node (lf 120409073885339) (lf 9224227824150620029082) (lf 123159866572952) (lf 68726725247036))) (node (node (node (lf 13221666949) (lf 3309875) (lf 13221666949) (lf 13221666949)) (lf 10773348923201055662084) (lf 6778593349) (lf 59930162520101)) (node (node (lf 918828891648401540) (lf 131951059927056) (lf 918828891648401540) (lf 918828891648401540)) (lf 12685025453) (lf 1679437) (lf 1080992019110232232)) (node (node (lf 702645114753925252) (lf 123159664394326) (lf 702645114753925252) (lf 702645114753925252)) (lf 1378133375302656018) (lf 123709085524113) (lf 811059)) (node (lf 103914654638235) (lf 68723570810909) (lf 1810525) (lf 1153058960070918334))) (node (node (node (lf 13355786375) (lf 3293511) (lf 13355786375) (lf 13355786375)) (lf 1324083581899038726) (lf 43435608825863) (lf 1892455)) (node (node (lf 44533509529617) (lf 1277980) (lf 44533509529617) (lf 44533509529617)) (lf 7449468967) (lf 15906611405) (lf 139104396091565)) (node (lf 1253401) (lf 103915996881045) (lf 5570600981) (lf 1859763)) (node (lf 4228046863) (lf 139101174472861) (lf 139103322218701) (lf 3187075))) (node (node (node (lf 22541666230281) (lf 3293533) (lf 22541666230281) (lf 22541666230281)) (lf 468400752277356552) (lf 118211393151111) (lf 1908841)) (node (node (lf 3422740499) (lf 131952670539816) (lf 3422740499) (lf 3422740499)) (lf 26941189333009) (lf 14966972615) (lf 132507192058031)) (node (lf 88520954912905) (lf 4094124083) (lf 122609976631495) (lf 1702428837122097210)) (node (lf 18143888220177) (lf 12953575599) (lf 6376054863) (lf 3326223)))) (node (node (node (node (lf 2483200005) (lf 3309863) (lf 2483200005) (lf 2483200005)) (lf 864779649611399312) (lf 141300197728417) (lf 8302034753247350751392)) (node (node (lf 110512261177481) (lf 3309947) (lf 110512261177481) (lf 110512261177481)) (lf 1532079) (lf 8560226109437932765320) (lf 128108608659657)) (node (node (lf 3556974613) (lf 117660629778496) (lf 3556974613) (lf 3556974613)) (lf 97318390276241) (lf 123709085573321) (lf 9445818464107210014896)) (node (lf 119859250946194) (lf 68723839311931) (lf 6241869851) (lf 139104127525053))) (node (node (node (lf 1006706695) (lf 3277117) (lf 1006706695) (lf 1006706695)) (lf 99517145063557) (lf 11953940561512800755716) (lf 59930162274341)) (node (node (lf 9961593105863934074886) (lf 98966247473176) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 11611185293) (lf 6241755205) (lf 68727060930637)) (node (node (lf 1677910035) (lf 125359358771296) (lf 1677910035) (lf 1677910035)) (lf 102266662445202) (lf 8265082710607389065360) (lf 2056437)) (node (lf 8117414157133615939732) (lf 95509714816837451367415836) (lf 6241869853) (lf 17249050865))) (node (node (node (lf 13355901063) (lf 3244363) (lf 13355901063) (lf 13355901063)) (lf 127004935774343) (lf 56630687948871) (lf 4353927054535982596166)) (node (node (lf 2951695242168969035784) (lf 123155772080156) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 11879702695) (lf 5436465223) (lf 130307497500845)) (node (lf 144128933447761928) (lf 9002839869819446395028) (lf 5503483924) (lf 16980549813)) (node (lf 423372451980984334) (lf 139100905906333) (lf 1135030266232520908) (lf 3260675))) (node (node (node (lf 79790579942186610048679940) (lf 3228003) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 101716705222823) (lf 1035945575865442438) (lf 7584161895)) (node (node (lf 10403094675) (lf 109963242962996) (lf 10403094675) (lf 10403094675)) (lf 35737416605737) (lf 16040714383) (lf 16040911055)) (node (lf 7969714099905612644488) (lf 8254906427) (lf 8191327264458147414166) (lf 2056411)) (node (lf 53330676293661) (lf 35738356260897) (lf 15101321431) (lf 3293461))))) (node (node (node (node (node (lf 141838207991812) (lf 3326235) (lf 141838207991812) (lf 141838207991812)) (lf 87046201075363972785569808) (lf 292768064666468384) (lf 1843297)) (node (node (lf 92919001325703) (lf 3244397) (lf 92919001325703) (lf 92919001325703)) (lf 8560118009301034123428) (lf 44535120453641) (lf 7584161893)) (node (node (lf 14161240211) (lf 131953475846196) (lf 14161240211) (lf 14161240211)) (lf 35737416572945) (lf 53331750412305) (lf 62129856716849)) (node (lf 1946378259) (lf 12685107379) (lf 123709622509769) (lf 68727732019261))) (node (node (node (lf 10000343173) (lf 3260715) (lf 10000343173) (lf 10000343173)) (lf 55528357437477) (lf 9445602264933595545760) (lf 1859683)) (node (node (lf 9887797121271134789636) (lf 98965710602256) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 7315267629) (lf 745549) (lf 132506789388489)) (node (node (lf 86321931657363) (lf 138551351017536) (lf 86321931657363) (lf 86321931657363)) (lf 132504104607913) (lf 123709085556937) (lf 1007735)) (node (lf 51129505521685) (lf 35738221977629) (lf 14967087323) (lf 9335178535360133824700))) (node (node (node (lf 4764852231) (lf 3178821) (lf 4764852231) (lf 4764852231)) (lf 125906229436549) (lf 125358017413317) (lf 130307766132933)) (node (node (lf 26939175854089) (lf 123155503644696) (lf 26939175854089) (lf 26939175854089)) (lf 1433647) (lf 14027432133) (lf 13429734148748914294828)) (node (node (lf 5838659603) (lf 131956697071716) (lf 5838659603) (lf 5838659603)) (lf 33538661720085) (lf 679955) (lf 2023651)) (node (lf 6375612443) (lf 139100906021045) (lf 8389369933) (lf 17248821441))) (node (node (node (lf 22541129293831) (lf 3211601) (lf 22541129293831) (lf 22541129293831)) (lf 22542605918217) (lf 118211393167559) (lf 131407143526599)) (node (node (lf 7674638256168252850312) (lf 98967321215016) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 11745419407) (lf 7449731143) (lf 62129856897103)) (node (lf 88520954929301) (lf 101716973658265) (lf 531476438915366982) (lf 2023655)) (node (lf 6509830173) (lf 9298010295745849426076) (lf 1826911) (lf 3211529)))) (node (node (node (node (lf 9798992004) (lf 3227941) (lf 9798992004) (lf 9798992004)) (lf 106113677893777) (lf 141300197744829) (lf 53332622934096)) (node (node (lf 92918464454789) (lf 3285391) (lf 92918464454789) (lf 92918464454789)) (lf 8560118009301034107016) (lf 468418346611163144) (lf 7047258153)) (node (node (lf 1677893651) (lf 1753174) (lf 1677893651) (lf 1677893651)) (lf 91882494649641645491191824) (lf 53331750363153) (lf 4169459615997977296944)) (node (lf 10404369013426366930962) (lf 12819325083) (lf 123159866687688) (lf 68727664902204))) (node (node (node (lf 11074117765) (lf 3244337) (lf 11074117765) (lf 11074117765)) (lf 55528894341157) (lf 1613893) (lf 15436906723)) (node (node (lf 112710479126669) (lf 117657408552976) (lf 112710479126669) (lf 112710479126669)) (lf 7315365933) (lf 1794253) (lf 1080992019110461640)) (node (node (lf 99516339658901) (lf 126457259802696) (lf 99516339658901) (lf 99516339658901)) (lf 3959857203) (lf 123709085556881) (lf 1007699)) (node (lf 3394471143134332141580) (lf 68723839311901) (lf 14698569883) (lf 16040845503))) (node (node (node (lf 9597689991) (lf 3342661) (lf 9597689991) (lf 9597689991)) (lf 25841275035655) (lf 1630279) (lf 9003056068993060733092)) (node (node (lf 44533509398541) (lf 138548666662936) (lf 44533509398541) (lf 44533509398541)) (lf 7449485359) (lf 14832738501) (lf 132507057823949)) (node (node (lf 118207768879239) (lf 138554572243056) (lf 118207768879239) (lf 118207768879239)) (lf 270245118056103956) (lf 119861130453138) (lf 2056403)) (node (lf 6375612431) (lf 139101174472885) (lf 139103322218715) (lf 141303419248833))) (node (node (node (lf 13745036271621) (lf 3178845) (lf 13745036271621) (lf 13745036271621)) (lf 468400752277372964) (lf 118210990497927) (lf 9076843046387410583718)) (node (node (lf 1812111379) (lf 123156577386536) (lf 1812111379) (lf 1812111379)) (lf 16040452239) (lf 14966989007) (lf 1648379043718479918)) (node (lf 101715094462601) (lf 105565532782744) (lf 122610110881991) (lf 8389615707)) (node (lf 4362346513) (lf 4362592303) (lf 6510338135) (lf 3326221)))) (node (node (node (node (lf 2483101701) (lf 3162407) (lf 2483101701) (lf 2483101701)) (lf 123705863905425) (lf 141300197728441) (lf 53332488618016)) (node (node (lf 110512261111941) (lf 3187075) (lf 110512261111941) (lf 110512261111941)) (lf 163831125229612) (lf 119310502109321) (lf 62129453998121)) (node (node (lf 1946361877) (lf 1966192) (lf 1946361877) (lf 1946361877)) (lf 106114751783057) (lf 101553310987325458780586000) (lf 132507192107217)) (node (lf 102265051635858) (lf 1548349) (lf 1794139) (lf 139105067180221))) (node (node (node (lf 13221798021) (lf 3178813) (lf 13221798021) (lf 13221798021)) (lf 10773348927599370608644) (lf 4899512325) (lf 55531981545509)) (node (node (lf 918828892453732493) (lf 138548129792016) (lf 918828892453732493) (lf 918828892453732493)) (lf 11879686285) (lf 5436448837) (lf 1941613)) (node (node (lf 810731505810817156) (lf 125358687682646) (lf 810731505810817156) (lf 810731505810817156)) (lf 12550840499) (lf 132505178546321) (lf 679987)) (node (lf 121506840682645) (lf 68723570745373) (lf 6510321755) (lf 1153058959534047422))) (node (node (node (lf 10134610055) (lf 3342663) (lf 10134610055) (lf 10134610055)) (lf 1324114368627269638) (lf 56630687899719) (lf 61029808365639)) (node (node (lf 2951623176328392572936) (lf 105563585773596) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 7449600047) (lf 15906480269) (lf 132507057627309)) (node (lf 18143619768341) (lf 6936804533563976614036) (lf 6241689621) (lf 1728691)) (node (lf 6375858199) (lf 103915996946589) (lf 123709890863261) (lf 3195139))) (node (node (node (lf 40133852274697) (lf 3342685) (lf 40133852274697) (lf 40133852274697)) (lf 97318121824421) (lf 127008023044231) (lf 62129454243941)) (node (node (lf 5570224147) (lf 138549740404776) (lf 5570224147) (lf 5570224147)) (lf 62125695688745) (lf 16040714439) (lf 16175194319)) (node (lf 119307817394325) (lf 4094124059) (lf 118211661586583) (lf 2072827)) (node (lf 35736342732825) (lf 105565935583406) (lf 123710025195735) (lf 3178773)))) (node (node (node (node (lf 4630683653) (lf 3326247) (lf 4630683653) (lf 4630683653)) (lf 1008894837687255184) (lf 141300197695665) (lf 9445746397716005191840)) (node (node (lf 110512261243017) (lf 3342715) (lf 110512261243017) (lf 110512261243017)) (lf 12483674284) (lf 8560262138234951729288) (lf 128108608659625)) (node (node (lf 1946329093) (lf 123158187999296) (lf 1946329093) (lf 1946329093)) (lf 132503030833321) (lf 132505178595529) (lf 8892402629997261095088)) (node (lf 1286173) (lf 33539064504349) (lf 6376087635) (lf 9445872513900345131228))) (node (node (node (lf 1543577607) (lf 3326269) (lf 1543577607) (lf 1543577607)) (lf 125906229469349) (lf 125907840344261) (lf 486445941139456068)) (node (node (lf 113809185431687) (lf 1245208) (lf 113809185431687) (lf 113809185431687)) (lf 15906218149) (lf 7315497029) (lf 68727060930605)) (node (node (lf 47830433718291) (lf 126458870415456) (lf 47830433718291) (lf 47830433718291)) (lf 1482805) (lf 8855378520966094717072) (lf 2007267)) (node (lf 8117414157133615939724) (lf 106115557187765) (lf 6510321741) (lf 17249050849))) (node (node (node (lf 13356032135) (lf 3260747) (lf 13356032135) (lf 13356032135)) (lf 95668787273862) (lf 56630151012359) (lf 4353927054535982596134)) (node (node (lf 6493974569610265067656) (lf 125354795368476) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12819243183) (lf 6376005711) (lf 1080994217999302828)) (node (lf 17593863946260) (lf 9002857884217955877012) (lf 50583038361620) (lf 16443547829)) (node (lf 1318945) (lf 7084401006900703232156) (lf 1008927827197264028) (lf 3293443))) (node (node (node (lf 79791760533807327459983364) (lf 3309923) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 97318121824393) (lf 1646665) (lf 62129454243913)) (node (node (lf 14161191059) (lf 117659824472116) (lf 14161191059) (lf 14161191059)) (lf 26941055115281) (lf 1712209) (lf 16040911023)) (node (lf 7969822190145161576596) (lf 3959840795) (lf 9076798002144061571222) (lf 2056379)) (node (lf 35736342700049) (lf 35738221944865) (lf 15101321423) (lf 3326229))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x159a4a8c4570acd 0x245a4a9c45d0bda 0xd824aac9150cfa 0x8f41abc3570e86) (w 0x150c2b449578266 0xaec15e81b892b3 0x1e34397855892b7 0xfcc1fa829e92bb)) (q (w 0x25863e3862492bf 0x1e924b1c4d30169 0xd2a3d2c7a90e7a 0xd941ad47a9823a) (w 0x180c2bd4965879a 0x4740af49678ed2 0x193439f865292d3 0x1d2c3aa866c8c9b))) (q (q (w 0x1d243a787b08ca7 0x6cc07e819692d7 0x70c1c4819c81fb 0x1ddc3cf41b38376) (w 0x25be2a1855a92db 0x160a4b8c7690afd 0x119c2bec57d0e92 0x1b3448145838bf6)) (q (w 0x23aa4b9c9071212 0x19724bac36706ca 0x1f043d149778c52 0x223c44449798eee) (w 0x25ee3bb87a29113 0x25f61e7875d12f1 0x1e8a4bfc7c70c3d 0x26063df877707b2)))) (q (q (q (w 0x24d24c1c67d0e21 0x24a24c2c92b0b16 0x26164c285890b1a 0x190a4c3c46f00c1) (w 0xda447449898e66 0x22fc4c6c90b1317 0x2646236866e931f 0x23024c9c46d0b01)) (q (w 0x26564ba88bb06c6 0x265e48d858d123d 0x15f24ccc7770f41 0x1efc4bd499b88de) (w 0x267e3a5835a933b 0x10b24d0c31b053d 0x135c3d349a3864e 0x269e2998624934b))) (q (q (w 0x26a646c858d11b9 0x26ae2da86b70f4d 0x239a4d6c6cd0f49 0x26be4ba88fb06d2) (w 0x12ac414887910c1 0x1be414f49b1852e 0x26d619c835a9367 0x3a4dbc3270849)) (q (w 0x1be438e49b988de 0x20aa4dec6cd1377 0x1092415c2970fc6 0xf3c11c89bf92be) (w 0x270e39a86429383 0x27161ed875d0f45 0x20024e3c3eb0811 0xd9c4744801912a))))) (q (q (q (q (w 0x131c25049c991f2 0xacc14f49cb893e 0x273e36987a4939b 0x150c2ae49d18bb6) (w 0x233434388c893a7 0x275e3bb89c493ab 0x2766480821911f5 0x247a4edc327051d)) (q (w 0x1e924eec20d0416 0x17dc4cd49df8d6e 0x27863bc85b29337 0x15724f1c5d50c35) (w 0x20a414b49e58e6e 0x1a9412e828c9053 0x27a62ec89c493cf 0x13d42d384cf0965))) (q (q (w 0x16ca4f5c6230c4a 0xa3a0c9c54d0326 0x6124f6c31b0472 0xa324f7c20b025e) (w 0x10b24f8c6ad064e 0x5f24f9c20b07aa 0x26c0c149f58136 0x27e6186840a93ef)) (q (w 0x1d624fdc12d0309 0x1cdc1a547818f02 0x27fe3bb87b093fb 0x1f62500c0791141) (w 0x1c4128a03912a 0x193c15f86e0940b 0xafc1474a078c92 0xa7a504c6e10572)))) (q (q (q (w 0x2172505c3c707b2 0x280e25580071406 0x1902506c89510b9 0x1b643244a0f8e5a) (w 0x284e36c864a9423 0x285619d877b0eb1 0x285e1e483dd053d 0x18fa3f0c7e30fc1)) (q (w 0x28662ac87e38e66 0x286e2ac842f0c91 0x9ba4dac12b1369 0x1a2e3458a1d8456) (w 0x1d6250fc7330ab9 0x4842ad4a218ef2 0x190a512c5c31447 0x246a513c22b0d22))) (q (q (w 0x10a2514c921086a 0x1ae448b4a2b872e 0x1b5c2594a2d9226 0x28be391871d09da) (w 0x28c639182b90e35 0xa7a519c71b0dc6 0xea42054a358efe 0x28e635f878e946f)) (q (w 0x156251dc5130c29 0x45c4694a3d886a 0x290627f8616947f 0x1a521c6b70f19) (w 0x156a3ecc7db0fb2 0x1b8a3edc34d0e6e 0x291638e87230996 0x1e42523c6910919)))))) (q (q (q (q (q (w 0x15243c04a49872e 0x291e03d8a469497 0x293647e84351205 0x2432527c3a90f21) (w 0x1e32528c913086a 0x42c2b04a53897e 0x295e12d829e94ab 0x1a5e2868697091d)) (q (w 0xd2a502ca05052d 0xea408e8a598e62 0xea452c4a5b949e 0x209414b4a4f949e) (w 0x29661f587ba904b 0x29762ad872f0f19 0x12aa52fc72d0c7d 0xefc14f485d90ba))) (q (q (w 0xf5c1e2829e94c3 0x2996397879094c7 0x1b743254a678ab2 0x1a2e184868a94d3) (w 0xd32535c9e50699 0x47451f4a6d823a 0x416082833c947f 0xcf628685131159)) (q (w 0x235a537c6db0c95 0x1562538c20303f2 0x1f4c0034a738b7e 0x170c30947d38faa) (w 0x29d62f386128fab 0x235253bc7770f65 0x4640b24a798b86 0x29ee39887908233)))) (q (q (q (w 0x179c4b84a7d8696 0x2a062e188e494ff 0x2892541c08d01c1 0x42c2ad4a858a86) (w 0x2a260f38612950f 0x2a2e1c983910eb1 0x2a3635f83b30f1d 0xf82541c0a91505)) (q (w 0x27c0c243e18712 0x2a4609d856a951f 0xfa2530c3cb14c1 0x18821f1c3e30536) (w 0x19021f4c5b503be 0x1c72549c34d0e6a 0x30a54ac7230996 0xc5c53042e785ce))) (q (q (w 0x235254bc42b084e 0xc844af4a99822e 0x156a54dc427085a 0x62c4d84a9d8b96) (w 0x1bfc14f4a9f8312 0x2a8e2fd857a9543 0x2a962a485f70af5 0x2a9e21682b306ad)) (q (w 0x22b603d80751159 0x2aa61e083d1053d 0xd62555ca290ab9 0x2ab614d83370496) (w 0xd5a557c2130859 0x178c30d4ab18446 0x2ad602981829567 0x189255bc3190855))))) (q (q (q (q (w 0x188a55cc5d50a4e 0x27ea55dc5230bf6 0x1ae43c74abd812a 0x2b062278672957f) (w 0x1242561c12f06ad 0xb742154ac58a22 0x9c0148356958f 0x19a633487ba9593)) (q (w 0x24ba565c10b1561 0x97a566c6990d06 0x25ba567c2e500b6 0x1b343d04ad18b96) (w 0x2b5622b856a95a7 0x273256bc7cd13d1 0xd8419b89cd85be 0x25621b0c42d06b6))) (q (q (w 0x19cc35a4ad98ec6 0x19cc3a687b295b7 0x1d541ac4add8ece 0x1d9c3374adf8e7e) (w 0x1cfc3aa835c95c3 0x2b9617187b295c7 0x2b9e35385330e45 0x15f23f0c7e1000d)) (q (w 0x1e42484ae98bfa 0x2bb6288871295d7 0x2bbe34a868f128d 0x2bc63af824706b9) (w 0x25c2579c6290cbd 0x240a949718bfa 0xe5c5584af58016 0x2bde37287ba9563)))) (q (q (q (w 0x2be618483071169 0x1eca57dc6290cc1 0x2409a4afd946a 0xf0c14f4aff801a) (w 0x48454e4b0187a6 0xa6414e83e69607 0x22ac185892487cf 0x24641d788d4960b)) (q (w 0x1ed437c8a34960f 0xebc46c4b098f72 0x28344244b0b9266 0x1af4506c43d0956) (w 0x1a544984b0d8d72 0xc8c2164b0f8d32 0x1d343284b118796 0x109a58ac79f1627))) (q (q (w 0x1ee21b0c3cf06c2 0x25223dbc7b70e8a 0x92a3dcc933086a 0x258a58bc02f057a) (w 0x16417349638062 0xb9e2c3858280b3 0x2592082c3910209 0x1d744c04391825e)) (q (w 0x25961b289ee8b07 0x27b24c0c08b13cd 0x1d6c50949e786c6 0x27be3ad8a6e93db) (w 0x2542509c2091505 0x1d944a949518eca 0x29be3ad8b1492a7 0x1a541c76515a9))))))) (q (q (q (q (q (q (w 0x1f5c00347df8fbe 0x1e3ee80068faf 0xa5a3eec821052d 0x209c14b48219046) (w 0x208e41a8334852f 0x12aa19ac8330669 0x216c255482790b2 0x20d642f84aa9067)) (q (w 0x12aa42cc8610955 0x21f431544ab90c6 0x217e440862a90b7 0x18aa430c87f0c55) (w 0x226c3ba462b90f6 0x21ee44f877490c7 0x205a3bac89d0ee9 0x225c3ee4817912e))) (q (q (w 0xcd644b83348fbb 0x18aa413c897104d 0x226441c462b912e 0x21c644c88709073) (w 0x1f5a43ec8991109 0x226441047d79132 0x20ce44c88329043 0x1fe23f4c8950fd1)) (q (w 0x225440747f9912a 0x206e44a881a901f 0x214a424c8951091 0x225442d4853912a) (w 0x2046447881090b7 0x1a425c88f1095 0x223c14b4007911e 0x20d64478834852f)))) (q (q (q (w 0x1ff23f9c8790fe5 0x21e440247fd90f2 0x213643c884c900b 0x21aa42ac87910a9) (w 0x21e443a486b90f2 0x1f7e43c87de90eb 0x1fd242cc87910b1 0x211440a47f5908a)) (q (w 0x201e4228806902b 0x1faa40fc845103d 0x21143ff47eb908a 0x20fe422883e8fff) (w 0x202a3f7c8450fdd 0x2114418480b908a 0x21161b189c09063 0x194243cc22b1525))) (q (q (w 0x191243fc7950d6e 0x270c1a448818456 0xea447248858456 0x1a3c496488f874e) (w 0xcbc50248958d32 0xc7c1ef48978662 0x1e943cf87250ef6 0x2266354875b0d9a)) (q (w 0x192c19b86d107c9 0x1d7c571835706ba 0x12ca1f2c6a9047e 0xd7244dc5f90bfe) (w 0x102a44ec23f0672 0x1ae4576489f874e 0x1ab425049c1861a 0x1bcc38e49c38a66))))) (q (q (q (q (w 0xfda56ac6a31527 0x1ddc4ff87b505da 0x17d42f98858962b 0x2c6e18684089633) (w 0x2c7648386871205 0x2c7e4898687122d 0x2c8634386931259 0x2c8e489868d1219)) (q (w 0x2c964a48687129d 0x2c9e33c86871295 0x2ca62ff85230c35 0x28d2576c69315d9) (w 0x1ecc33686d104b6 0x18b43b386f315aa 0x1d413a4b2b8d52 0x8ac1a44b2d8616))) (q (q (w 0x2cc61fa842a965f 0x2cce16f82eb01bd 0xcdc59ac03306b1 0x2c5c0e14aad955a) (w 0x1cb43c64b3786ae 0x15145014b398c82 0x45c2b04b3b8a8e 0x1ec2868490967b)) (q (w 0x2d062858616967f 0x1ccc1ab82230c85 0x2d0e2b085590216 0x2cea5a2c2bf0dbd) (w 0x13545a24b4780d2 0x1e843d18359168b 0x16125a4c7450e96 0x27941a54b4b8bce)))) (q (q (q (w 0x9441298a04969b 0x2d3e3bb87b4940b 0xd6c01982bf0495 0x1e943d1875106b2) (w 0x88c126826e96a3 0xcdc556835a96a7 0xc8418b829e955b 0x141428584aa862f)) (q (w 0x1b7c3a887a696ab 0x2c5c05680af06be 0x1c4a5abc75d0386 0x184a4d5c6171356) (w 0x9ac3204b598bd6 0x2d76184840a96b7 0x2d1a5afc1170ab5 0x45c0b2855b00e2))) (q (q (w 0x83c46a4b618b86 0x2d965b08b639152 0x2d9e42c888b0d95 0x43c5b4c1410fc1) (w 0x2dae0b281630236 0x9ba5b6c5b70ab1 0x1da45a74b6f84ae 0x2dce2da89de96e3)) (q (w 0x43c5bac13d02bd 0x1a45bcc7e116ef 0x2d625bdcb6b00e2 0x2dec5aa4b7d8b6e) (w 0x135436f4b7b96fa 0x2e06372871096ff 0x1ddc0f68b7b1355 0x20f24d5c6950eba)))))) (q (q (q (q (q (w 0x2d025c1c3bd052e 0x2de45aa4b418b7e 0xeac2054b7996fa 0x2e1e26a87a2970b) (w 0x185a5c4c46712cd 0x2d042e18b610a0a 0x29c41cb840b11ae 0x26ae4d583cf07b6)) (q (w 0x1ec538c4350921 0x2a404880e89717 0x2e3e2da855a971b 0x2cfe4868a51167d) (w 0x1d745c8c5b512f1 0x21427e80c29727 0x257c05680e901ca 0x27fc46a842905da))) (q (q (w 0x2cfc5b087690f82 0x141428585e71152 0x2e4c30b861309fe 0x2d6a042c30b05e2) (w 0x42c37881650c52 0x1adc4488b570e16 0x17c43d3885911ae 0x18542da85bf0b86)) (q (w 0x1d7438282630c2e 0x248418588ab05ee 0x2cfe5be83090eee 0x1c408d843b0045) (w 0x5040b14023845a 0x8c5bc8b5780d2 0x2d545b087ef014a 0x2df459f85050a16)))) (q (q (q (w 0xc2418580851242 0x2d92042c6950602 0x2e4430b85050a16 0x214485875d0616) (w 0x243c0f689ab0612 0x13042828b46810b 0x5942ad85610026 0x170c08b81b10c2e)) (q (w 0xe5c1e783db11ae 0x26ac18481ed010a 0x21635c863e8027 0xee2052c5c10c2d) (w 0x26ae3ee81b1906e 0x170459c4b3f86f2 0x17c430a4b478d72 0x185a5b2cb5516b7))) (q (q (w 0x7b448c85c116f6 0x18a412b40138026 0x2cfc3c64b798c82 0x1dc43c84b3f8f2a) (w 0x1eea5c8c3a316f7 0x1f044cc4b938ed2 0x1f4a5cbc6b7172b 0x18f40b182710092)) (q (w 0x156403a811b021e 0x21ac2a285190ab6 0x1b24441888b104e 0x185c30984bb09be) (w 0x11fc15381ed1733 0x21945be88269737 0x5045014b9d8a32 0x2dc25d0cb7d173f))))) (q (q (q (q (w 0x2e8e5ca86d512be 0x43c5d04ba58f96 0x1d40b281631743 0x137c21d8439173a) (w 0x2ea64198866974f 0x9c25d5c36f06ad 0x2eb603481630092 0x2e6c50c847f174d)) (q (w 0x4c0f686170c26 0x209c44186c89737 0x2ec615384bb175f 0x185c50c8435174d) (w 0x1d741e78b970c26 0x2e642a28a3c972f 0x184c26f82a71762 0xc1c5ce4b998c2e))) (q (q (w 0x137c21c8b971452 0x286421a86170c26 0x2e6450c87b91732 0x28a60098b9b03da) (w 0x2eba5cbc07104e1 0x1f744164b99854e 0x7c3224b9b861e 0x2e9e5d48518973b)) (q (w 0x27fa5d9c2a70d91 0x7c0b24bb58f7a 0x2e965d28916976f 0x1ce25dcc7bd16e1) (w 0xa943ca4bbb8c52 0x28625dfc6c3177b 0x299a5e0c6c10872 0x146414a84350772)))) (q (q (q (w 0x20b441b8865061e 0x2efc5b08b7d104e 0x20b65e0861709be 0x26c25b0c39d16f5) (w 0x185c26f8bc396fa 0x2efc41682f316c2 0x8c5d0482d9782 0x1d4067816502c6)) (q (w 0x185c26f8bc1105a 0x28a4009833f03da 0x33e1118baa8047 0x8e01181ed0c25) (w 0x2bca416c04b0cc1 0x592514c2cf0592 0x19025d0c0710236 0x10e459d4bab8c52))) (q (q (w 0x2e8a5dfc55b0ac2 0x19725d1c75d079e 0x2f1e2728bc589d6 0x1f825dbc071176d) (w 0x8b40b2816301da 0xf344724bc984d6 0x1244164bcb879e 0x2f3625d8bb2905b)) (q (w 0x18fa5e7c6f30e45 0x63c0ee4bd18c52 0x2e761168b9c97a7 0x22343e98bc9172d) (w 0x2d5c5e44b979106 0x135430184b29793 0x25e44cc8ba50b4e 0x2464485875d079e)))))))) (q (q (q (q (q (q (q (w 0x242c3e58916974b 0x130c3224bd59232 0x43c3ec4bd7897a 0x1d443d14bd990ba) (w 0x130c5cc4bdb86be 0x2f7e415888c97bb 0x2e745cf4be19766 0x2f76076859917ba)) (q (w 0x12ac5ec8b750fc1 0x2e925f1c59916eb 0x130c31f4be597aa 0x2f6e3ae8bda97cf) (w 0x2f925f4c6f30f6d 0x2f740b24beb8026 0x11b43354bdd82c6 0x2fbe37986a117db))) (q (q (w 0x2fc63b086291059 0x8c00985f117b9 0x2f765f5820304d6 0x146443385b71065) (w 0x2f242db84aa97e7 0xddc0ee4bc98406 0x1f6441283ed080a 0x2f242718bf596ae)) (q (w 0xbcc0118bdd0c2a 0x594076822d05fa 0x2fac101826b02c6 0x2f8a5e4c0230b7e) (w 0x43c5cb4bdd97ae 0x9a42ab86451766 0x2f5c5d6816302be 0x2e5e5eb8bf284d3)))) (q (q (q (w 0x223440c8bb316f1 0x59407687e10fae 0x2e5c30a4b7984e2 0xe6c0d64b9797ba) (w 0x2bee3b08afa97bb 0x1854271813d17e9 0x2de403d8b970be2 0x9a45eb8bad05fa)) (q (w 0x9a6101830705e6 0x205e441881704ad 0x19143218bb30c52 0x9a40388bb704e2) (w 0x4c5e48bad17ae 0x2fac17982030046 0x2de603d848e84d3 0x2e5e36182a50f1d))) (q (q (w 0x2ede3c286350e71 0x185252fca5f0f1d 0xdc0074bc989c6 0x2fae3c5864497c7) (w 0x10125f9c07b02c9 0x2f4a5fac39d07da 0xb340ec4bd3859a 0x283c5cb4bf78596)) (q (w 0x17041344a0f8d86 0x156a011c9130046 0x2eb207bc10f01ee 0x20943ef880f046e) (w 0xa9c5de42699052 0x1eec37987d0972f 0x1c413a4bbd8f6a 0x1d845794bf9845a))))) (q (q (q (q (w 0x2ff61f7840897f7 0x95c40c813d0fad 0x2eac2ab815f175a 0x89c157826f0c8a) (w 0x17045fc83731706 0x10241f7833f0b86 0x19c25d6c0230816 0x275a5fcc7690de6)) (q (w 0x33a4ebc92717aa 0x2ffe0b282750216 0x16d400989d711ad 0xa7a4ebc5c30b82) (w 0x1b54073842905d6 0x1e9429b832b0ef6 0x24344548b63138a 0x245c5ea891911aa))) (q (q (w 0x18c03d80751796 0x2f545ed89189803 0x88c13a4bdb9796 0x30040b2810b17b6) (w 0x8c00989d70b6a 0x7b42e185c1175a 0x98c0aa8bfe93af 0x2f6e1118644975b)) (q (w 0x146408787d910d1 0x2ffe0348075177e 0x3b43c8876f173d 0x2eb40b28163072e) (w 0x137c5d08bc117fe 0x12dc25d8a18973f 0x235c1ed89269803 0x2ffc5d683970816)))) (q (q (q (w 0x21a428c4bad9742 0x151c03480750fb2 0x2eb408b855b02ca 0x184c26f8b9f1802) (w 0x21a60098ba10c2e 0x15642d0863d0f19 0x1243ec8b3b10ba 0x58c13a827301ee)) (q (w 0x3de26f8ba117fe 0x2cea5cfc3f91749 0x58c13985590092 0x46c2488c010a02) (w 0x2e9603d843502ca 0x2eb648b832b1151 0x177a5ffc6f713fd 0x2e944344c038b4e))) (q (q (w 0xf6436a899890d3 0x8c43443d98eba 0x2f545cf486993ae 0x184c60080f707f2) (w 0x8c0098ba50c2e 0x3de0f6886913ae 0x2e845bb83ef04d1 0x10241b9833f075a)) (q (w 0x25ea134c2030816 0x2522434c75d0f7a 0x102c1cb886904d2 0x2ee44a4497b8406) (w 0x16d430985e704d2 0xfac009894712f6 0x248401182030812 0x12ec4ae402381ee)))))) (q (q (q (q (q (w 0x2d5c5ba4269896e 0x9a44bdcba116fa 0x170430b861309be 0x2dd64be894913af) (w 0x179c4eb8ba31291 0x1f145ba85b50c26 0x216444586c696eb 0x7b45ba8946973f)) (q (w 0x4e00980f70046 0x8e3dd8acf0b09 0x184a07bc6b70e49 0xb945054b758b82) (w 0x25243de886914ee 0x1d4c01185e716ea 0x2fe4379866b0e9a 0x2bbc33a876b04c6))) (q (q (w 0x2254341894508da 0x8a5d1c0130d1e 0x19ac3a6875314ea 0x1dac1318bf90de6) (w 0x2bbc33a8ba30b6a 0x1a3c341894508da 0x4e0f68013112a 0x20a2011c76f0f21)) (q (w 0x243a5d1c2f305fa 0x1d343dd40138026 0x2fe60d085a4974b 0x2c22602c5450ab1) (w 0x2bf2603c7c512be 0x1f14191831912be 0x1a843798a9495fb 0x1f143798afd1813)))) (q (q (q (w 0x2ab61c58aac9817 0x184a606c77b0f41 0x1bd43384c0f89be 0x15ec02e81509823) (w 0x2ddc5d087d89827 0x15145b64b5796ae 0x30562278a4696db 0x305e1918319053d)) (q (w 0xd721ecc3d912bd 0x6dc09a4c198ea2 0x4ec22785849837 0x307e2e08918983b) (w 0x30865a1839714cd 0x1704611c6b91431 0x309e1e68356984b 0x102a614c4670965))) (q (q (w 0x113424f4c2b875a 0xba412f4c2d9396 0x1262617c66f0cd6 0x1262618c4a10056) (w 0x2cd41ad4c33889a 0x30d61768702966b 0x126a61bcb7113fe 0x24604884410a56)) (q (w 0x28ca61cc54b001d 0xce41af4c3b8dee 0x122c2728614987b 0x1db45244c3f8a02) (w 0xbe617c8bfc9493 0x10225fec1171539 0x2f1c30a4c419452 0x310e0268462978f))))) (q (q (q (q (w 0x1b1c21e884d1115 0x156c157801f188b 0x1b0421c895c988f 0x303e60786168d83) (w 0x1972624c2610511 0x2f1c625c4e109ba 0x3136227848a978f 0x2fba627c6010af5)) (q (w 0x46c2b04bef8ed2 0x1b9432f4c518876 0x1e443b6872d0f76 0xea43c74c538ec2) (w 0x315e27b847a98ab 0x17862f284af0bc1 0x3a2f2c1fd0fa9 0x4c40c24c598112))) (q (q (w 0xf2c5534c5b812a 0xd82553c7c712be 0x179c2b343618eba 0x317e366879e98bb) (w 0x297a610c4351841 0x1bcc57e4c618d72 0x10d42464c638ece 0x1c92633c45718cb)) (q (w 0x1a1c47a4c698d9e 0x1c645ca4c6b91e2 0x29dc37c8b01084a 0x31be3e08a7698db) (w 0x612638c50d0c29 0x1c4a639c12d011a 0x17bc3094c758a26 0x31e6289861698ef)))) (q (q (q (w 0x31ee37384530cb9 0x2c4463ec95f084d 0x23b434088f298ff 0x5fc02881849903) (w 0x61420e83569907 0x10f2642c02b006e 0x25ba643c7d3108e 0x17bc3074c898216)) (q (w 0x1b44122864a9917 0x323e34988f4991b 0x3246093812d001d 0x324e0f985ef0c29) (w 0x308264ac62d0c95 0x1ffc2554c218d1a 0x4ac0074c978a02 0x1d963b289589933))) (q (q (w 0x2cf2636c3d918d9 0xab45d74b3d886a 0x3276407885c9937 0x2cf264fc5330e49) (w 0xc343884ca18b96 0x329621a85609947 0x19de31486770c81 0x102a64cc1331931)) (q (w 0x188a653c3ad172e 0x32ae2c38ca98a66 0x167e2cc859f0ab5 0x27324d1c3631345) (w 0x32b62168427071e 0x28ea657c6f90f6d 0x17bc5444cb183e2 0x14cc2c3861a9513))))))) (q (q (q (q (q (q (w 0x32d63de879e9967 0x19aa65bc5390c41 0x32e63b386fd08d2 0x32ee1b3823f06ad) (w 0x32f63b386f30f61 0x2fb2058c0b10365 0x17fc3db41b38ed6 0xe9c1a54bed8dee)) (q (w 0x1d7c44e4cbf8242 0x330634c848c913b 0x1e92661c7c70c41 0x27c0c04cc587aa) (w 0x264e3b58992998f 0xd5a656ccad06ad 0x30ca664c23f06c6 0xf4c3d04c339862))) (q (q (w 0x332e36d875b0eee 0x2672666c7c30c41 0x33461ed8ccf8bb2 0x5f2669c3db1339) (w 0x9609681c3004a 0x33562bf84f50b01 0x102266bc1f30c25 0xe3c3da4cd9860e)) (q (w 0x84c31043938726 0xe4c2a4819c99b7 0x15ec02e857e99bb 0x337e23a857c80bb) (w 0x192a670c1f30811 0x16c2c04ce38d9a 0x1ec461a87b499cb 0x339e1948722986b)))) (q (q (q (w 0x317a51dc2011475 0x9745704c5f8eb6 0x172674c4710c5a 0x187a675c7450e9e) (w 0x1012676c7cd0432 0xd9409c4cef83ee 0x57a678c18302fa 0x33d608b8cf383c2)) (q (w 0x126a67bc5270c39 0x332267cc527087e 0x1b344b64cfb879a 0x1d40b2496d8eb6) (w 0x33fe2fe861e99fb 0x4a419c854b0211 0x266c2594109829a 0x17f430d42e785ce))) (q (q (w 0x30363668c0c9337 0x337a680c2df0e41 0x33e41734cdf829e 0xb9e044814f08de) (w 0x193a67cc2c30dc1 0x3fc4b84d038c5a 0x17dc4f040ff81f6 0x2b4e3ad8ad29a0b)) (q (w 0x16ce2fc877d0b65 0x341e27784f10f6d 0x126a684c7770f4d 0x11b43384d0b812a) (w 0xeb451c4d0d8ed6 0x343e16086e09473 0x1c42688c54900b9 0x152c4c94d138612))))) (q (q (q (q (w 0x1ddc1ed8ad29a2b 0x346628f87229a2f 0x1aca68dc2230c99 0x7f42024d1d84c6) (w 0x348637b87229a3f 0x6f2691c47b0af5 0x1562692c20b025e 0x18042bf4d278b82)) (q (w 0x15242bf4d298a92 0x2c6e1028b1a9a57 0x60a696c5330945 0x1b3465a4d2f8112) (w 0x60265ac75b0eee 0x1e92698c02b006a 0x152c4b84d33870a 0x8fc094835c9a6b))) (q (q (w 0x17fc5ff4d378ebe 0x34e61be840297ff 0x207269dc1f30815 0xe5269ec51b10d6) (w 0x134422641918322 0x30ea69fc4991862 0x30ee3e184ad0a46 0x15f42bf84771871)) (q (w 0xcdc1ac4c398ed6 0xc444d04d41847e 0x350e2a1856a9343 0x12aa6a2c7670cd5) (w 0x19c26a3c4c30b32 0x352637986718ece 0x235a124c0370491 0xb5412a4d4b87b6)))) (q (q (q (w 0x31ea6a6c65d0cc2 0x48c3f0467f8cfe 0x17045334c7b8226 0x173c2a48d049a9f) (w 0x147429384b29a0b 0x1a04349894a9aa3 0xb041c2829e9aa7 0xd2a6aac7a30f3e)) (q (w 0x15246274897912e 0x50c2b44c4f8ed2 0x19426abc5430ec6 0xab43ca46dd8dba) (w 0xbbc27e87029ab3 0xecc6ac83489ab7 0x357626e84649ab3 0x10126afc8590ee9))) (q (q (w 0x2ce26b0c1f7075e 0x45c5684d638d72 0x359e3168bee9acb 0x29da6b4c75706b9) (w 0x1e9a6b5c6f30ece 0x102c2da86b7072e 0x144c10286170e26 0x199c2c24d6d861a)) (q (w 0xb8c32946678eb2 0x35be26884488ca7 0x35c628785c50c2d 0x1e3a6b9c5c112dd) (w 0x143c30b4d758d8e 0x304612d8c109aef 0x30ba6bcc6f31489 0x1f146bc4d7b8ece)))))) (q (q (q (q (q (w 0x1d7c1df8d409af3 0x12043074d4186c6 0x29844af8ab69afb 0x31da55bcc7f1622) (w 0x1bdc68c4b1183da 0x974238866e98ef 0x269e2c689a698ff 0x1b7a68cc39713bd)) (q (w 0x2a3a6bfc4d70586 0x27c2c74a8f8b1a 0x2c026c0c17f02f6 0x27c0be4d838df2) (w 0x361e27786249b0b 0x102a6c4c2b90dbd 0x113c24f4d8b8406 0xda404981849b1b))) (q (q (w 0x2dce1cb8b729b1f 0x112268ac14d1a29 0x14b43924d91806e 0x162c4c94d938da6) (w 0x85c29c86229327 0x365e1ea89d09b2b 0x2e326ccc76d0f69 0x33e26cdc2110a6a)) (q (w 0x1c245e64cf989ae 0x332e3e08cca979b 0x34526b5c7bd1ad5 0x1f2c6cb4d158b16) (w 0x2ca63e18b289b2f 0x2fea57dc67915f5 0x19e45f84bfb8cf2 0x30363ad8c0c97e3)))) (q (q (q (w 0x349268bc7bd1a2d 0xd9c69b4d25879a 0x30463518c109a6f 0x2eaa4e0c6891381) (w 0x1c245d84bab8cf2 0x1b062e386c09763 0xb9a17cc1ef05f1 0x1f0442242e78b16)) (q (w 0x2d2639d8b48908b 0x302a5c5c6911715 0x1da461b4c0b8ece 0x2d463ae8b50986f) (w 0x2ada642c0351909 0x1f141ec4ab78f8a 0x33763a48cdc87b3 0x350a042c6870109))) (q (q (w 0xa8c5074d438ec6 0x30ae1828c2a941f 0x2ef2333c76b0ccd 0x1f146364bbd8ece) (w 0x34de19c8d3698db 0x30025e0c5c71781 0xd946424c018972 0x33760838cdc990b)) (q (w 0x31b2134c5c704d1 0xd46164c6d8eba 0x1a3c4a24d9d893e 0x3460d4d9f8d06) (w 0x16fc2554c1b8012 0x8ac3214da18b6e 0x2b346404da38c52 0x22b450088c29903))))) (q (q (q (q (w 0x280633c8da2915b 0x221451e8b731101 0x35fc0e14da58d1a 0x17fc3d84da78f4a) (w 0x36a639e873b0dfa 0x27fa118c2310699 0x1f0c65b4dab8f7e 0x36b65c7879e996f)) (q (w 0x1e926d7c5d911ad 0x133c6c84db189a2 0x157463d8da09b67 0x14cc2c94db5947a) (w 0x12ca6dbc61f0c42 0x36ee2e78db98baa 0x36562fe85891b29 0x156a662c7c11989))) (q (q (w 0x1cd41a64dbd8e66 0x6340ea83829b7f 0x2409c418d8ee6 0x11745014dc1801a) (w 0x1d963b28567027e 0x10cc6e1c6bb0c7d 0x15242c244338e66 0x16ec2ac4dc58ed2)) (q (w 0x1f846438dc78956 0x171c52985589b93 0x373616a86f09b97 0x373e3e987f70249) (w 0x8da6e8c3671b01 0x4a40bf4dd38546 0xba41424dd5829a 0x251c34689309baf)))) (q (q (q (w 0x1bfc3384b219642 0x79c0f888a29bb3 0x1d9c55086729bb7 0x144c28789309543) (w 0x361e6c3861e9bbb 0x377e3b485fd0b09 0x378629685d70c41 0x378e16482d50e21)) (q (w 0x379628e85ff0c41 0x15f26f3c11d10f1 0x15f26f4c05b00be 0x2a926f5c05100aa) (w 0x15a2552c76b08da 0x11926f6c1430be6 0xcbc3d44def90ae 0x50c0f581628f53))) (q (q (w 0x185425c86129be3 0x37d604c88a89be7 0x244c6fbc6791229 0x37ee22d86609bf3) (w 0x15a26fec0bd03b9 0x12fc3644dff8292 0x8ac3148da30c82 0x380e3e987e49c03)) (q (w 0x200c5e94e058102 0x2f4e3ef87d91052 0x956412881b04a9 0x1ce45df859b1abd) (w 0x381e43187389abf 0x382636985290e35 0x2aba705c4dd1405 0x83c2144aaf9552))))))))) (q (q (q (q (q (q (q (q (w 0x383e0f387d49c1b 0xd326d8c4cf1b61 0x360c6374e118456 0x1ae432888c89b07) (w 0x384e3aa87430d6e 0x385616182c10385 0x385e0a78deb02f9 0x53c6f48deb130d)) (q (w 0xc5c05580de930f 0xd9462d4e19811a 0x116463d885e9c37 0x50c0af4e1d88ae) (w 0xf7a710c1eb1c3f 0x1f6214ec299053a 0x11dc33743df8282 0x373a711c76b04ba))) (q (q (w 0x17a442e4e2581da 0x48453e4e278bda 0xb0c05b4e298b96 0x38b62188a029c57) (w 0x2b02717c5c119ad 0x17042ad4ac1849a 0x38ce35c86449c63 0x192a71ac69b0cd9)) (q (w 0x17c3354e378d3e 0x214c2324e398cda 0x3ec0c24e3b90ba 0x7c430b4e3d8306) (w 0x39060f481649c7f 0x582721c1e902c5 0x10bc2b04e45823a 0x392635f89b09c8f)))) (q (q (q (w 0x37ba725c7670f65 0x9243244def8fc2 0x1d9c6374e4d8c96 0x2ad602d8ab49c9f) (w 0x39461048c9102f9 0x1f82729c3470ac1 0x102272ac4ab028e 0xabc3204e5783d6)) (q (w 0xe944154e598552 0x1746914e5b8732 0x397e1d689b09cbb 0x9d2730c4351b45) (w 0x380c03f4e638452 0x3996154840a9c07 0x2092733c2030811 0x16ec3c64e69901e))) (q (q (w 0x179c6ab4e6b8ede 0x39be0ef84089cdb 0x9ba738c07b04e9 0x17c6724e73940a) (w 0x101e1f5840699cb 0x26c272bc3eb1cad 0xd1c2054e758dd2 0x39e62e08a5a9cef)) (q (w 0x19de35c822b0ced 0x2d3273dc22306a1 0x15042ad4e7d823a 0x3a062e08c209cff) (w 0x2d32741c32f0691 0x3012742c11d086a 0x3a2621a8e878b76 0x3a2e11382fd04e9))))) (q (q (q (q (w 0x5825d4cba90a35 0x190a746c13f021e 0x2bea747c22d0876 0x1242748c25308c2) (w 0x14d430e4e9380f6 0x3a5e18484029d2b 0x3a663b785990f19 0x3a6e09f81450fc1)) (q (w 0x21631484350109 0xe0a74ec42f13a5 0x16fc30b4e9f865e 0x3a8e25c87129d43) (w 0x372a752c6b90e15 0x4bc6e84ea78a86 0x3aae21a88849d53 0x123a756c72d0cbd))) (q (q (w 0x7f430b4eaf80f2 0xb4416b865e9d63 0x3ad61298dfa9d67 0x289a663c58b198d) (w 0x289e11584351b7e 0x26226dfc4351685 0x81466c4989886a 0x32fc39b8a2499b3)) (q (w 0x3ae6237849a9d6f 0x1c4275dc1230fb1 0x5140b04ebd89ce 0x1341394ebf80d2) (w 0x3b0e23280431d83 0x12ac4288e9b0ad6 0x137c3884ec59066 0x12c7124ec789d6)))) (q (q (q (w 0x1d8c56c85671d93 0x3b46a14ecb8a86 0x1ffc42981251d86 0x9d23ffc4ab10ba) (w 0x37c2766c015045a 0x8413a4ecf8086 0x3b0c6ae8ebc9da3 0x159c02587e110ae)) (q (w 0x3af62a1876315b2 0x3b4e20481a50805 0x3b564ac84e50ad5 0x20a276bc7bf169d) (w 0x1f7c16883730552 0x1024205827304ea 0x3b660ab8159028a 0x9bc0ad8e65046d))) (q (q (w 0x11842b5415b84e6 0x1c4a732ce9b0fc2 0x350a76dc2690d7a 0x94c2308273007e) (w 0xdec1ba840284a7 0x351c31f4edd9046 0x168442e84390ab2 0x3b644ac856b09ca)) (q (w 0x43c08d85430ec6 0x1f7c3ec8edd0e72 0x46c2a187631cca 0x94e3148253021e) (w 0x156276fc37f0b49 0x1bba5f3c43917ce 0x9945798afb09ce 0x22344498bb31756)))))) (q (q (q (q (q (w 0x1d8c7328afb9452 0x10140ab8ed49dc3 0x1ce42dd837b10ba 0x20a43b88b61073a) (w 0x46c2a187df0fb2 0x10f46e3437b821e 0x11745e24dc7909e 0x150c3ec885d0eca)) (q (w 0x20d443985cc8ecb 0x167c43b85cc978b 0x12f42b585671d36 0x3b562a1855b0aba) (w 0x127c24e85330b21 0x3b8e25485cc8b23 0x202772cd5d0acd 0x1ec6334ee78fd6))) (q (q (w 0xbcc1bd8ee098cf 0x2f9c129830905fa 0x150c3b186291d22 0x43c08d833f04a7) (w 0x1a47604ee19c42 0x3b0674d87e10ad6 0xa5416883bd0801 0x564745827304ae)) (q (w 0x13942324e8b82ae 0x13947614ee98ad6 0x3b642a189590ad6 0x150c3b18ec110ae) (w 0x2562775c10f0236 0x20642dd85991d16 0x1f643eb84ab1076 0x3004523845908a2)))) (q (q (q (w 0x3bac5c58435147a 0xcfc2a187631d82 0x3a2e087811b022e 0x215c6ab81431dd1) (w 0x46c2a187630fc2 0x1a46f84ee9821e 0x1e3a774cee91ddb 0x9c43968635073a)) (q (w 0x206412b837b104a 0x5640a287d90fae 0xbcc17e810f0236 0x20942dd8b6086f7) (w 0x16ec011463590ba 0x1f84436851a8047 0x3004523845908a2 0x46c7748b8b086a))) (q (q (w 0x3a2c1838705021e 0x30042cc8bd8948f 0x150c5c58a3d08b2 0x33a5c5c4e50236) (w 0x238c4a7827107b6 0x37bc1848069009a 0x15ac2728b8b1dd6 0x5542a187630286)) (q (w 0x43c08d810b07f2 0x3b8452381171aae 0xdec76c40cf9c42 0x2f04087811b0ec6) (w 0x3b0474484aa86f7 0x46c2a187631dd6 0x1f62523cbc1021e 0xbf417986351dda))))) (q (q (q (q (w 0xdec2b584e5148e 0x150c3b180cf1782 0x3b846ab810f0236 0x46c12940cf9c42) (w 0x16dc42e4253821e 0x159c6f9861309ba 0xdee2a187630c2a 0x18d66d08c010c2d)) (q (w 0x1f641bd85ed1c4e 0x291e10181451d36 0x17b4034807b1bdd 0x291c4ac856b02c6) (w 0x94c10185430ec6 0x43c08d833f019e 0x37b425540cf9c42 0x2f9c0a1856b08ba))) (q (q (w 0x150c3b186291cca 0x12ac744846484a7 0x1d746684bd990ae 0x3b3c3f08bd89803) (w 0x139460088f71782 0x94c0a189590ad6 0x46c2a1876311de 0x388408b88d1021e)) (q (w 0x10e42ac40cf819e 0x17a43f08da10956 0x25642b580430bda 0x33c1018a4702c6) (w 0x1d8c710811b021e 0x2e2c6f740cf8a86 0x94e087811b09ca 0x352a523c6b10939)))) (q (q (q (w 0x3b7c4114b8b879e 0xb2412b4cd18e62 0x12ca6a5c27104ea 0x3a2e2e88e658bae) (w 0x1ac276cc5350c41 0x14d4310849d0f86 0x16d455588ab123e 0x150c2ae842f0ab6)) (q (w 0x1f3c5234aab83be 0x244429a8cc2948f 0x179c661c90d1152 0x3b7e30581df0b6a) (w 0x291e29a8a470c41 0x113c3058edf1555 0x15ac0af806300ea 0x167c3b2813f1d1a))) (q (q (w 0x33c31887630ab6 0x3a4432a8d570bce 0x18a45f38e8f18ce 0x37b43b24aab8a86) (w 0x3a3c5f38aab021e 0x150c3b186291d22 0x21bc27288268ecb 0x12f42cf85cd1daa)) (q (w 0x2aae2a1855b0aba 0x3a6c3f0806902c1 0x15ac002846497cf 0x20cc74d8be710a2) (w 0x1d8c2fa8c678956 0x10d42ad84bd0b3e 0x3a362a1855d0876 0x15ac76ac04d04e1))))))) (q (q (q (q (q (q (w 0x352a76fc14500d2 0x1f5c2b5881902b2 0x46c2a18edf04a6 0xcd40d84159821e) (w 0x18dc3c9873906ea 0x16642d085590c7a 0x94e067890a8363 0x2b5c19ac5ef1221)) (q (w 0x2e2c46a835f0ea2 0x77c6614ad78eba 0x9ac22c816303d2 0x3a6c76087e10ad6) (w 0x17d4661c5e70956 0x43c08d85430b6a 0x12cc6d4835e9dc3 0x1f1c5c6800f0672))) (q (q (w 0x14d41e685d70ba2 0x245446a8911121a 0x58c0f481df1152 0x1f84178826b0076) (w 0x330c2558ec51d36 0x3b8451e85f50446 0x24640d88bc10236 0x89c085822315ae)) (q (w 0x3a3408b810f02b2 0x330e3b18543067e 0x1e543c687710771 0x1564255863d107e) (w 0x6c466185c10bda 0x94c56b89191782 0x43c0ac8223044e 0x1d94746810b022e)))) (q (q (q (w 0xcfc2a187631aae 0x1f345a840cf819e 0x33c4744159879e 0x6c643785cc819f) (w 0x94e11b82931045 0x244c46a8d17122d 0x2b5e3b88d748ecb 0x16ec41389b11106)) (q (w 0x330e3b8878e96a3 0x8dc139829104ad 0x352a6bacd4b1ba6 0x1f1c4884da9903e) (w 0x2de426f84aa9d1b 0x159409f8e9b190e 0x209c5a881b0827f 0x1ec0388a0c8363))) (q (q (w 0x50c2b5816109ca 0x156c2ae859f097a 0x355c06785430ec6 0x2b5e1ce8ad68acb) (w 0x3b7a762c5d9124d 0x205476087e11ba6 0x3b861ba87389d83 0x247c493875f19a5)) (q (w 0x762669c92111ae 0x2f41f6840506ee 0x1ce2774c2f31746 0xdcc32c8eeb8eea) (w 0x102c204815b1dba 0x1f7c6f788131dd2 0x2d5c03480750fe2 0x3a4c66981eb1be2))))) (q (q (q (q (w 0x45c25585c70972 0x46c0878ec10ad6 0x16d43b18543067e 0x13942cc85ef0aae) (w 0x15940a18d570ad6 0x3a4e3b18543019e 0x1f7c40c88131ae9 0xa9413a4eed8fae)) (q (w 0x1e543b883b90552 0x374c7614eef9b96 0x1f4c40884611dbe 0x3b0442b8837107a) (w 0x235c7628cd2907b 0x12fc7774cd3923e 0x1c4a762c5430ab2 0x1dc41dc8925054a))) (q (q (w 0x12746e587950d4e 0x18c03a88ab0a6a 0x246c41e8cd31d8a 0x12ac21884b7097e) (w 0x15ac2278921123e 0x1564217833f1d82 0x20f62a187631bda 0x21ea2c8c6a70b21)) (q (w 0x19645028739194e 0x10240ad8edd06e6 0x1d46f68ee90816 0x3b040f58b570fe2) (w 0x1a46f787df1026 0x46c2a187630ad6 0x37c403d833f021e 0x33c74985ef107a)))) (q (q (q (w 0x1594087811b022e 0x1d8c0a1856b09ca 0x24620adcd570a86 0x12ac2e3883d92fa) (w 0x1d8c6f6833f1d82 0x43c08d85b50a86 0x24442ec891899a7 0x9ca749c83d11aa)) (q (w 0x2cfa762c2711ba6 0x2cfe38982f7172e 0x2eb476fcc770965 0x1744031816303d2) (w 0x1f1c6db85910d4e 0x244448689170426 0x3a4c4898b3f11aa 0x113c19f81550ac6))) (q (q (w 0x10bc1fc87630ad6 0x12dc25f85430ab2 0x3b04427843d096a 0x150c2ac8763067e) (w 0x164421884aa8b23 0x179c6f68cd30ab2 0x3b042b584e5022e 0x150c19f811b021e)) (q (w 0x50c0ad85ef0ec6 0x33e0678d570aca 0x56e00c8485190d 0x139400c84851419) (w 0x167c2b2c56b02c2 0x156c2ae84bd12b2 0x33c47445918a86 0x8ac3c58350819f)))))) (q (q (q (q (q (w 0xe9c1a849599bce 0x387a5d6c22b167f 0x8ac1a88aab0352 0x6a62a1855b0ec6) (w 0x6a4669ce2111f5 0x3afc09f85648353 0x167c75f813e8acb 0x150c2ad855d097a)) (q (w 0x6a42b2413f8b22 0x157425e859f0ec6 0x334a0d4c5430ab6 0x6a42a1855b12b2) (w 0x229a0d4c0cf1aae 0x57c03a81df1db2 0x29343e6814302c2 0x16d42f389011212))) (q (q (w 0x18c42a1855b0aba 0x3b1a2b2c763027e 0x223425586c905ee 0x39645f387df1052) (w 0x29b41a88331065e 0x15946f3822b0c66 0x157425e859f1d7e 0x1d8c09f85430ab6)) (q (w 0x229c32a8a468acb 0x1394031807518ce 0x50c2b58161089e 0x234c4808a4d0426) (w 0x6a42b28ad112b2 0x12f409f8631086a 0x15742cf85b5085e 0x33c2a187630ab6)))) (q (q (q (w 0x208a09fcd570bce 0x47447c41a98fbe 0x33e09f80cf0acb 0x352a09fc51d0965) (w 0x208427588190cba 0x9c413a82c91362 0x2e840e6816092b3 0x355c067811b00e2)) (q (w 0x291e1ea8978819f 0x80c30b4be78eb6 0x33c2f78d5698cf 0xe941178350819f) (w 0x334e06788e8845f 0x22458b8c3d001d 0x2e2c012817d0386 0x265c106812f0eba))) (q (q (w 0x247c48d88d7124e 0x2c5e3e489a6804b 0x231c45c8c01119d 0xc2457d4b8b917a) (w 0x3d43ef87e11dba 0x100a600c6290e72 0xa5414882d1077a 0x1fc183826f04ae)) (q (w 0x207c3f586371a96 0x214442b87391072 0x30046f7846501ea 0x1d8c2b387eb8096) (w 0x16d409d8025097a 0x12ca012cb8b0c62 0x1efc1068d871572 0x293448488d30b1a))))) (q (q (q (q (w 0x16ec5c580251202 0x12a42cb859b0b7a 0x16d456c8cd30a86 0x9621a843b0c62) (w 0x2bca41cccd3117d 0x2e643778bab04ca 0x12f472a4b8b8612 0x157421d804b0ab6)) (q (w 0x14cc24c4b998a86 0x24542c68c018d42 0x344c61eca51122e 0x159c227890b085e) (w 0x137431885430ec6 0x20e45cc845d09ce 0x2b642ad855d004a 0x24442a187630ace))) (q (q (w 0x60c0948c58804b 0x1ee42c68e1b02fe 0x5661b2821902b2 0x4ec0ac897d1285) (w 0x12ca0acc63115b2 0x2e666c387b98bf2 0x16343e68ced1572 0x2404526890913b2)) (q (w 0x18c466988bf02b2 0xf3459b415987f2 0x361e1b28b37825e 0x2cda6dbc21911aa) (w 0xd946db88dd13ba 0x149c3dc4b3787f2 0x1f1c6f289610c3e 0x240452689d90b1a)))) (q (q (q (w 0x56456888bf166e 0x16d4669802507f2 0x150c2ae86310ab6 0x203440d8d74804b) (w 0x1c920acc82710ba 0x321a59bc6cd0d4e 0x207c6ba4db7828e 0x379e315885f101a)) (q (w 0x36de02584bd1b6d 0x379c39c859b02b1 0x115c0acceed01ea 0x36de6db8451090a) (w 0x379e02584bd0a86 0x25b26f6c7651231 0x242448189070f7e 0x37b62de8dec9c3f))) (q (q (w 0x79454f83ed03b9 0x21bc3fa85cd017a 0x3a4e41384ab1362 0x217a70fce1f1201) (w 0x217e13886591b52 0x7941f6818903b9 0x206443888210b9a 0x3a4c274845d1a96)) (q (w 0x9c4164804b1bda 0x9d418482fd060e 0x250434e8d4890e3 0x36a649e892b127e) (w 0x242c18488711c3d 0x379c00c802104ea 0x159c25e85b515b2 0x6c2438c5430ec6)))))))) (q (q (q (q (q (q (q (w 0x6c62dd89b1073a 0x20826f3c39d1985 0x352c40c887d15ae 0xbf418481b108ba) (w 0x8413a82710592 0x242c6db84bd0032 0x12c25e85430ec6 0x10dc2288a029043)) (q (w 0x21c4568882090fb 0x1d8c2b3855b0aba 0x960128ad90a86 0x23e228bc30b0a2d) (w 0x21c62da8821907a 0x34941e68e8d1959 0xd9446a89dd025e 0x2b8256bc8f907f2))) (q (q (w 0x2b5a6dbc69d0c5a 0x944388ad10b6a 0x150c2ad8cd3117e 0x117412889b0804b) (w 0x38ec4488b8a90e3 0x324a5c5c2f310b2 0x1d8c5c58ded89ba 0x1dd41bc8d389717)) (q (w 0x2e2c6f688590fd6 0x1dd602587631216 0x1dd23f5c3790e71 0x150c3b18567097a) (w 0x170c2e085b715b2 0x1dd666984350876 0x10dc228848502b1 0x12c25e854312a2)))) (q (q (q (w 0xc1c184851882b3 0x640108c9304ea 0x12f44138a0d10ca 0x34e66f68b8b8b6e) (w 0x251c4988db71295 0x56469c890a9b6f 0x150c3b185670eea 0x82c6c3415995b2)) (q (w 0x1dd44be88e48eeb 0x334c31888bf11f2 0x5642e185c10b6a 0x17042da883c9a73) (w 0x240c5f388d29b0f 0x56469c8d871212 0x942e185c10b6a 0x962a1855b0aba))) (q (q (w 0x280a0acc7e11b41 0x2f9e08f85bd0b92 0x34e600a801d04e9 0x244446a87bf13d1) (w 0x2ea42484d878eee 0x269c4868ba988a2 0x235448b820d0f86 0x24642e385bb1222)) (q (w 0xc1c1848d87117e 0x16d476580151a72 0x150c3b185670aae 0x9cc06d807e9bdb) (w 0xfbc1f682571746 0x13a4228845d03ba 0x1f9c40c8be709ba 0x6ac0d187d70fbe))))) (q (q (q (q (w 0x3b46f6811f034e 0x150c3b185670096 0x1a846a441a395b2 0x2ec45ce8764834f) (w 0x24641848c9309ba 0x8643e683608357 0xd8645f891106ca 0xd425d8c2f51049)) (q (w 0xd426f6c225074a 0xeea70fc225054a 0x3a4e3228885055e 0x3bb25e6cbcd04e9) (w 0x126275fc01f086a 0x12662c685330d4e 0x21e41a882af0d91 0x16345284ec18456))) (q (q (w 0x221276cc21902fa 0x2dce2ac888116e6 0x3b7624284571a95 0x352a776c0db1c05) (w 0x9c441288711036 0x254c4a88a0c9ddf 0x3bc64b6891692a3 0xb543874ef394a2)) (q (w 0x3512387c2f704e6 0x3bd634d86f30c5a 0x20945d183ef0805 0x166c39c832f0682) (w 0x321c22b887d10c2 0x8a411587d90fbe 0x3bde02584bd0a86 0xbe476e8e0304e9)))) (q (q (q (w 0x1f7c41288191746 0x3be602587d90fae 0x1fcc254859d1bf9 0xc1c1fd83ff1dde) (w 0x9c413a82c91746 0xd441978ef90032 0x12f46f68ef7069a 0x3bcc48c47f38096)) (q (w 0xcbc412870f17aa 0x166c2dd87390d96 0x115c43e848110c2 0x56c643888d08fe) (w 0x8943f087d90fbe 0x16d42a182290456 0x21c475e470f897a 0xeec17b85bd04de))) (q (q (w 0x39643c586c9104a 0x206476e8c8710f2 0x1f643eb888d1076 0x156c2ae84bd0fc2) (w 0x150c3b185670096 0xcbc39a835115b2 0x16ec1dd4ef7869a 0x1f7477788370b7a)) (q (w 0x9c413a8e1f0592 0xd441978ef70032 0x12f43f9870f069a 0x159c025855b0aba) (w 0x1c3e56c85430ec6 0x209c42584510879 0x12f42e6886f10e6 0x115c42c886090df)))))) (q (q (q (q (q (w 0x11743154ef788a2 0x3bdc21e8a0d108e 0x12f443787890e72 0x1fc28a80da90df) (w 0x3baa77dc2730e1a 0x3bae2288ef710b2 0x9456c81470e1d 0x7bc200470f99a6)) (q (w 0x209413983ef1c06 0x3bf63ef87d91746 0x196477e83ed0705 0x167439c8e1d10c2) (w 0x44c3ef85430b36 0xd14112822b0246 0x281477e4eff868e 0x24b458b89469dfb))) (q (q (w 0x237c106893d1192 0x25b64b6893d1192 0x1ce41cc859b10f5 0xf544854b178692) (w 0xbdc4124f0191aa 0x130c36543018602 0x171c2dd885c9e07 0xbfe17f8bb09e0b)) (q (w 0x2ec649e85d911bd 0x3c1e49585d911b1 0x3c2636686a70c99 0x3c2e4a085d911c5) (w 0xd0c5d182b11df9 0x2482786c7df065e 0x3c3e49e88c91db2 0x37f26d7cdaf123d)))) (q (q (q (w 0x3b644854f11840e 0x9c276cc8bf1222 0x209417f82c91c06 0xe847414f138fb2) (w 0xde45dd82569d07 0x380c6a54bbb852a 0xfb41f788249e2b 0xb4c70182729e2f)) (q (w 0x68441281dd0172 0x3c5c0f284010736 0x12644894f198fb2 0x3afa78dc90d122e) (w 0x242a75fc457090a 0xe8c4124f1d9042 0x36c0e981af076e 0x9bc701825103c6))) (q (q (w 0x1e4a78fc7d904ea 0x30021d1c7710746 0x249448d8923132e 0x2442600c91f1182) (w 0x30f645f842f187a 0x100c25c826b0921 0xd1c77f8f170b9a 0x31ec43b8121044a)) (q (w 0xfbc12b4f218aae 0xd0c5d1826f0806 0x3c8458b8f23865e 0x387422b8c7b0a86) (w 0x1bbc7568382962f 0x2e8c0e28def1e43 0x1014252826505e6 0x3bfc78b85cd0806))))) (q (q (q (q (w 0x1f641128345068e 0x224c07681230fbe 0x4840258c7b10ee 0x3b8e2528ee29dff) (w 0x7bc39c83430815 0x9d41378e030cb2 0x3c5c1cc8e9e9e4b 0x167479282fd1746)) (q (w 0x3c9e3ef87d90b36 0xe941cc8ba31ce5 0x13142618f0d0692 0x37bc3ef8f270b9a) (w 0x3c5c74b4e739dc6 0x39cc11283471dfe 0x4843b18543162e 0x31ec43b87df0fb2))) (q (q (w 0x12c09187d71032 0x330c5d14b1781da 0x3bfe78b86c70806 0x3bfc1128f230691) (w 0x1374273845d1a26 0xea401185c70956 0x22343ef87d9162e 0x48c3eb881918f6)) (q (w 0x1a2a58bc0ed0096 0x1b2441284871bc6 0xea41d283991ce6 0x368c4428bd71a96) (w 0x155c58b822b1102 0x1f6409087630a86 0x206463d888d10ee 0x3b402581230fae)))) (q (q (q (w 0x1dcc5d184028d17 0xd1c39c887d1e2e 0x10c476e8225068a 0x1f7c3ec85431c3a) (w 0x2c5e09187d71032 0x99418481c51e41 0x3bf42018405052a 0x8941a283471e2e)) (q (w 0x3be2739c0ed0fb2 0xd2477cc3a50732 0x13046f78e731e1a 0x2c5c64384a5097e) (w 0x31ec44980ed0246 0x2e8c7924b178096 0xd24398832f1e46 0x2c5c1158a3d1df2))) (q (q (w 0x1d8c2a1868b0ab2 0x48c3eb88190fbe 0x3c42345c0ed0096 0xdf425c849100f2) (w 0x21ec1c085cd052a 0x77258bc8770b36 0x772739c2d105a6 0x39cc13782cd0596)) (q (w 0x3be41f88dfc9df3 0x37f42ce818e9bfb 0xd146a58079040e 0x3c1458b8739065e) (w 0x159c22884571c3a 0x1fc44208c7b0a86 0x20643ec88091006 0x155c09081230fae))))))) (q (q (q (q (q (q (w 0x3bec0e582da962f 0x1f9c1398e030172 0x81c0ee4efd8fae 0xb3617f82cd0596) (w 0x29c40488251dfa 0xc3a77ec7d90fda 0x1c2a77fc51501ae 0x3bec1358eff0a2e)) (q (w 0xa540c683830396 0x1ce432c86571dfa 0x1b2c053859b0b3a 0x1f6441787ed0b9a) (w 0x3b8c6f787d70fce 0x72c06d418d8096 0x9cc70180b905b6 0x1ce432b82cd0173))) (q (q (w 0x21ec5028825031e 0x12c3ec88091006 0x71477682728d97 0x1ce41c1865903a6) (w 0x72406c4eed8096 0x37405e40d9840e 0x197c13380d903ba 0x1fc4776872d0702)) (q (w 0x12c6f787d91012 0x196413940dd852a 0xdf406d87391c06 0x1bbc06e81cb03aa) (w 0xa540258def0e26 0x1bbc1858f1081bb 0x1ce432f838106fa 0x7141c141c9852a)))) (q (q (q (w 0x74c1c14eed8396 0xc3c77680d703aa 0x72439686570e16 0xa5406e826504d6) (w 0x130c25c80d78d96 0xd1c0c684a7098a 0x22344368225068a 0x20bc40487f11126)) (q (w 0x21dc7718def0fb2 0x9ba06ec0ed0096 0xac20c6ca051e26 0x3340e4c7110d8a) (w 0x3240e440cd81a6 0x196c06681dd018a 0x31613a826f1c06 0x32617f82071bf9))) (q (q (w 0x63414883f1018a 0x1fc4420832f0686 0x3166f787d91012 0x31c17f837303b9) (w 0x1964701826f01a2 0x3141a4873910be 0x1f642e6859b0b3a 0xac2062cee31bde)) (q (w 0xd0c0c7818d0192 0x200c3f88841065e 0x9ba064c7d91012 0x21ec15287390cb2) (w 0x31c0ee40cd8776 0x380c13780d181a2 0xddc39c885f0cb2 0x334069c37906e6))))) (q (q (q (q (w 0x131426180c90692 0x37bc06e80c5094e 0x20ec44688771dc6 0x31602580ed0fb2) (w 0x99c06cc0d91ce5 0x2e63ec88090172 0xbfc165820717a5 0x1dc40c788250172)) (q (w 0x8941a280a70e72 0x1f6440488030fda 0x352446540b981da 0x1f0c48689a70d4e) (w 0x39cc6d48db703be 0x9bc75e824d04ae 0x200c227818f05fe 0x352c70189130fb2))) (q (q (w 0x159c02587d71032 0x3a0c56c85430ec6 0x139c22e88610172 0x171c2dd8f0509ba) (w 0x31ec2da8b17018a 0x3b409187df0fb2 0x1d8c2b3868b0096 0x2e60908ad90a86)) (q (w 0x209416680d904e5 0x29c39c85a30ee6 0x3b7443e8225068a 0x12142408e1d0862) (w 0x20243f681210a86 0x48c3eb88190fb2 0x35a062c0ed0096 0x8941a283470f2a)))) (q (q (q (w 0x20bc40487f11126 0x3b40258def0fb2 0x6341d980cc81af 0xd2406987d91076) (w 0x13046f780d70192 0x129425384b7097e 0x2e42ac80c5190e 0x3b4025812318f6)) (q (w 0x150c3b185670d16 0x3c4205cc12115b2 0x1e42ce829506e6 0x352c5eb85cd1d26) (w 0x10d451e8eab1e0a 0x1fc42a1845108ae 0x316115883b1012 0x22146f7878b1dc5))) (q (q (w 0x4842ab88811b46 0x32663d88770246 0x352c066c0631db1 0x42c09d822b0c62) (w 0x1a2c06280c90ab2 0x31ec43b87d71032 0x2e409081230fb2 0x2b6407685670096)) (q (w 0x150c3b18cd30e1e 0xa9c066827481a7 0x8ac3188bab031a 0x3242ac810b0276) (w 0x1f5c40c868b018a 0x48c3ec8c7b10ee 0x159c02580b90242 0x334c3878ad901da)))))) (q (q (q (q (q (w 0x32606985430ec6 0x287413880d11c05 0xd245dd837306ee 0x8ac06280c9065e) (w 0x21dc40c868b0172 0x48c63d87d90fae 0x1c3c0768cd30242 0x150c3b185670096)) (q (w 0x12e469e40b995b2 0x12446a583070612 0x3b2c00a801d1a72 0x115c75f855917ce) (w 0x1012062c54308a2 0x3c6478b8ba30736 0x3260f287df0fb2 0x79406482fd1709))) (q (q (w 0x159c02580ed1d96 0x32656c85430ec6 0x229c2c6821713e9 0x68c48088bd11fa) (w 0x7c69c8559060e 0x42c66980c50192 0x12c38780ed0276 0x2b642a187630ace)) (q (w 0x2f9c2ac40c58172 0x3262a184511d7e 0x2082066c70b061d 0x3b2c2da890b0b96) (w 0x36c0e981ae81a3 0x19641398e0303c6 0x1e546f7887b0e72 0x129425384b71046)))) (q (q (q (w 0xa4c15482ad0556 0x204c3f08237190e 0x772069c04b0fbe 0x380c16b82d903c6) (w 0x37bc502827315e6 0x1f6441284a90316 0x11743898c3c81af 0x1ce206cc44f09ba)) (q (w 0x334406b80dd8ee6 0x10e431e80d90956 0x34c31882270c6e 0x150c02587df0fc2) (w 0xe5c4b9899881a7 0x24640d783610eb6 0x36c78f8bd503a6 0x12fc2608def0e26))) (q (q (w 0x321c78784a5096e 0x9d470181e300c6 0x35e09d890b0096 0x18c06b86311db1) (w 0x34e09d80d304ea 0x28a466880dd1049 0x1f643f08def0956 0x1c2c61e40d78fbe)) (q (w 0x35c26e84e708ba 0x18c431b84390c7a 0x113c2a182a31ba6 0x1ce206cc7df1026) (w 0x2e5c701887b10be 0x1f844118f1305fe 0x1c2a06ec7df0fb2 0x380c1878ec50cb6))))) (q (q (q (q (w 0x1f7c40987d9105e 0x1ce4063885e8317 0xdcc1ba837903ba 0x6240c581e3035e) (w 0x37bc06e8293052a 0x129c25b84bf0982 0x30f2063cc87094a 0x3c4c1808a0f15f6)) (q (w 0x10e431887d90fc2 0x352c1858e0281bb 0x1f5c40c8c3d0313 0x117431480d68317) (w 0x10e406e82930316 0x34c06c80c70c62 0x3b2c06480d10ab2 0x12c22780ed0216))) (q (q (w 0x2b642a187630ace 0x12ac40f8256818f 0x22fa064c45108ae 0x16d448580d195ae) (w 0x31c08f801f0ab2 0x2e42a1870f19a6 0x12f464340b9818a 0x1e52062c55b0aba)) (q (w 0x1dbc5fc40c7897e 0x34e2e585430046 0xd2a06bcd7d0ab1 0x21f41988eeb0fd6) (w 0x157406cc5431dee 0x16dc2df8da118f6 0x35c06ec4510a86 0x2b643b185670096)))) (q (w 0x170406b418b8a86 0x150c3b185670316 0xe643158e0681af 0x10f41a588471096) (w 0x2e2c001833112a6 0x150c3b185670fe6 0x155c2df85b715b2 0x18b81ae))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(9,8412530502476195242009),(17,8389353532),(18,50778721769967954143027220),(44,13825794191),(46,9076798002144061571207),(66,563012082741321801),(72,7969916788280344584325),(82,68725986951200),(88,544759511306622050728527675525),(92,6198574435910522953769),(98,30226171080663987229081604),(99,563000536124137532),(100,222855504012178968678792224774),(102,50512895172309688362810731335849967632),(103,756661917841694745),(104,8117436639940333240344),(105,4612109406825978503189),(107,3689785715588650836021),(108,1382806832203260897330285427127923772699607046),(110,20605427506616754666806995961805971462),(123,9445818460806795624557),(126,102265387180181),(127,1013428677843787923),(130,12081062043),(132,968373436022988947),(140,238708374114467845),(159,1013429776953213129),(172,3579087227947159961604),(173,30225949715258441121996806),(196,3278363369095882795252891360714798322866503684),(197,1382787776390855318979856041071385912608628760),(198,141574579910033237399801658761354114285572),(200,75564874335441879278264467),(201,9224371956933029240979),(211,1085494517279801510),(212,2140056527769685770244),(213,16534620060081731515005540146676241121751347666949),(216,170159794680888893517021132847169688403996),(217,8781695141208057897161),(279,454899300049461268),(280,454892702778163205),(292,887308094182588581),(297,1000343807017002160010809196548),(298,2140029502325107515398),(308,8389271629),(331,220455974060076),(334,864795044384989340),(371,8449622213886123122823),(380,4362461201),(383,1783457341564592145),(384,1783487578738401321),(395,106115355779217),(410,15033163863),(414,900799097895395409),(427,846777897163456660),(432,9334921795540850835480),(445,1783478785061609504),(456,9002880402216092672153),(457,1153056759436763291),(465,563009333223710749),(492,1139543209829458101),(495,1787942797505085444),(496,9298023808193998979227),(497,1135012671898681500),(498,5111763976437244051550882002862228),(499,1135011022027219100),(500,9445746397715198877729),(515,860223266982592544),(537,4169432590550513066057),(588,72846230253987597116801177),(597,224306412503116),(651,6815169430293048153002001983479849),(690,12079800341),(702,999917878962077846),(705,1139534415548293293),(712,4353882009188624941076),(719,6376087572),(729,1013430877135978650),(752,138553499295900),(754,53332622712861),(789,213861857525859),(794,123314270978376401320255520),(806,1062977070777794724),(809,8560329680133324923046),(819,5071206587893929989214439466221718),(820,75566940564452161588019367),(824,1071984270166769830),(827,4612194981816908029993),(831,4353940564784773193801),(843,4169401049959085973512),(864,8389435469),(878,73752924623204367514050724),(946,1139510219044061212),(954,68916889154720540321357977),(960,74357940935341590908985522),(978,1153060608667254972),(980,32989308690457),(987,140753462083774),(988,123710025089228),(1001,213856219611140),(1002,53332622442525),(1003,216055242866692),(1004,218254266122244),(1005,50581091942420),(1006,213858904293420),(1007,222652312633348),(1008,224851335888900),(1009,486445941139333188),(1012,3252489),(1015,3350797),(1018,3350799),(1020,3252501),(1022,3318037),(1023,77831357261185868253694486729568532753634574913937412),(1024,3252503),(1026,3318043),(1027,3350811),(1029,3350817),(1031,3252517),(1032,3285285),(1034,3350821),(1035,1643869942170574854),(1037,3252519),(1039,3350823),(1040,120959232081972),(1041,1819486138784964626),(1042,217707194990636),(1043,213861052039244),(1044,222105241501740),(1045,224854020571180),(1046,4353900032388126400519),(1048,3350833),(1049,216060075294796),(1050,220458121805900),(1052,92369178132567),(1054,120959232548988),(1055,3350845),(1058,9334921795542730481829),(1060,3252549),(1062,3318085),(1065,3252551),(1066,3318087),(1068,222657145061452),(1069,218259904036963),(1070,217709342736460),(1072,222108194734179),(1073,1801508028924248122),(1076,1139543211641372853),(1077,3318097),(1079,10779689743259218551632912725239620562275203776516),(1080,2089311044680134223620899460161575),(1082,3318109),(1084,3984965149811403989012),(1085,1837536825943212090),(1086,222855504012178968680335556614),(1087,604183958513249628683049336892),(1088,3984965149812410720297),(1090,3837377668281373466665),(1092,3285357),(1095,1134992872366907445),(1098,125357748199465),(1099,18135842856281024290144260),(1100,42540427911503349861769561325069213852),(1101,15101321420),(1102,8449437547607555735699),(1103,292763116058705949),(1110,900803498021822473),(1192,17115838926879937729609419262651834372),(1193,463924093772251215),(1194,16108011625),(1195,6936804533563372576901),(1196,10779734347472206855218411425229923513378938093574),(1197,6383316631413488566420),(1198,68726725247044),(1199,12953575596),(1200,8302025743848535761056),(1201,108313439240333),(1202,7969862734086948462728),(1203,972895731106570438),(1204,29139205824534),(1205,140753462083795),(1206,42540427911500625793692266944599916568),(1207,6174728212),(1208,1013428677844287638),(1209,8744567407048492089396),(1210,833265447134036008),(1211,4353927054535982620742),(1212,1139544860908855484),(1213,3579019672854781493273),(1214,139102986444981),(1215,8302034753247350628512),(1216,8523301086745796616327),(1217,508967237945262128),(1218,977365238222078024),(1219,67103352950436192794558599),(1220,468429892154368036),(1221,106115288473640),(1222,101715093749800),(1223,101709120864280),(1224,74357498236005668642955430),(1225,8523364151435908554902),(1226,833265441161150488),(1227,8006751703237483102272),(1228,1153060609204256956),(1229,9445746396616225120464),(1230,1139544861244620988),(1231,9113790554088039424148),(1232,106115355779241),(1233,77380144655277889508679840),(1234,76473782561661419192287373),(1235,77380144799410671112683673),(1236,8006589573650897764380),(1237,19345063877848428137775132),(1238,9445872508951536042172),(1239,833250047998459944),(1240,3320765255823988736044),(1241,132507191689388),(1242,9002857885867424587923),(1243,77380144655278989490192553),(1244,968384434159108228),(1245,9445818463007429492911),(1246,77380587593332633128796335),(1247,9445602263833815417004),(1248,4612194980715517452305),(1249,72846082639502610793832584),(1250,9445872513898734067869),(1251,105007722922016),(1252,101715093651496),(1253,8560262140434176327816),(1254,105015844151461),(1255,9445872508950931939516),(1256,9445872508949925167261),(1257,5839028244),(1258,1080989265095893016),(1259,563003282486984729),(1260,6641553030194527731764),(1261,72846340790327503502999688),(1262,725165861937872960),(1263,1153060607593250925),(1264,9335052421375286984858),(1265,77380587521269540660576461),(1266,4563820564),(1267,8560158544446727987336),(1268,9445872513899069612189),(1269,77379554463061318557016224),(1270,9335097462319832735908),(1271,9335097462319832473764),(1272,72845197092194933510815880),(1273,77380587377133459179020441),(1274,65289410570967669760229521),(1275,65289410679057909309161617),(1276,508942496047562769),(1277,65288783381671362859958405),(1278,45633759518740),(1279,1153060609338491102),(1280,463926291520200745),(1281,3320765255821304053764),(1282,31131979875570177766735876),(1283,623995533130310267332200071364),(1284,623994324093810174514053849224),(1285,139100905971886),(1286,30226466255621554296102916),(1288,76473561146694288360972484),(1289,7674552683927042113669),(1290,76473634987712128386293907),(1291,139100905914525),(1292,486445941139406916),(1293,73753182904656193364131922),(1294,3837377660034230853670),(1295,6644334612),(1296,76473634987712128990462130),(1297,50583038238749),(1298,53331817308189),(1299,454903698095939604),(1300,4353900032388327940143),(1301,9445602264932790042685),(1302,131956697178221),(1303,633898146676441616215547707565),(1304,9445818464106941382829),(1305,633901471333153050184327495884),(1306,16845750444),(1307,562985691106377760),(1308,563017031214440493),(1309,508960090515251217),(1310,55531511889993),(1311,98966515687445),(1312,114905475416096),(1313,130300517498972),(1314,633901471333153050184327233708),(1315,1139544860908855453),(1316,138001393885276),(1317,74357940935341591244529842),(1318,1026930678283411508),(1319,563000535318700052),(1320,15302459461),(1321,563017029805252677),(1322,9999974468),(1323,1040433780048076967),(1324,1126035162746568767),(1325,563000535318700057),(1326,68726725246996),(1327,4612172464368527114300),(1328,106115557138606),(1329,103915996954781),(1330,68725651431484),(1331,68725651308604),(1332,73753035317191154129543332),(1333,37386952409108),(1334,29140413874201),(1335,77380587570812985120686244),(1336,468429891953041416),(1337,53331817504836),(1338,122602056810528),(1339,1153060609338491070),(1340,10469777501),(1341,68725651243059),(1342,563000534983155732),(1343,972895731106103391),(1344,1134992876326625373),(1345,463918595878494230),(1346,53332152852509),(1347,9999974482),(1348,53332488675357),(1349,9076897086833086128283),(1350,563017031214342189),(1351,68009493773195773224362132),(1352,680108420758126662),(1353,9445818463007429943472),(1354,9445818464106941358256),(1355,77378373754333815486283921),(1356,10469187605),(1357,9445602263833815285905),(1358,68724979900436),(1359,2878034374362090676251),(1360,8523413684433733386406),(1361,74357239914028594649227462),(1362,8523409192380991725769),(1363,68009198656824039009681556),(1364,106115557081245),(1365,2515310973719803426268002782445572),(1366,75869098218849482701185192),(1367,77379554359465331444269213),(1368,828761847171096613),(1369,5192920848324896149784143588851868),(1370,7969822193993922060423),(1371,1085473625417883808),(1372,77380587521266241387438240),(1373,77380144799408473029337248),(1374,65289410679057909577621637),(1375,563017031214735420),(1376,9076870067985173766183),(1377,6936804533563037032601),(1378,4169432575156343152648),(1379,77378373754333815083688096),(1380,846777897163235461),(1381,846777897162416149),(1382,126457259827241),(1383,105014636109975),(1384,68725315444756),(1385,9445872513900143747260),(1386,9445818463007362384041),(1388,6308945942),(1389,4990067045656851374555240179499174),(1390,9445804949457486725286),(1391,1022420481855627428),(1392,1044962122311188646),(1393,1022418282630906004),(1394,9445859000898815402159),(1395,77380144857962415681773744),(1396,1013428677844189334),(1397,3837283095438514528273),(1398,508966136420106257),(1399,131956697014313),(1400,8449437547608159715461),(1401,4353927054535982620710),(1402,14362534021),(1403,1126035161672564847),(1404,1080943079768596521),(1405,67793143096009265356912377650185904169),(1406,1108018015457779889),(1407,85772108734599),(1408,139101174472878),(1409,68724980097053),(1410,8855301925678172479529),(1411,138548934615101),(1412,9445840983753674440876),(1413,9298059818841827450941),(1414,309519165997544756919897989124),(1415,131954817966121),(1416,53332488675353),(1417,9261364533069014925476),(1418,9445872511699845120186),(1420,222657480679500),(1421,508960088569397265),(1422,1080989266974941236),(1423,16107995241),(1424,131956697792617),(1425,15302459497),(1426,1135039062794535017),(1427,131956831232101),(1428,1085491220020134095),(1429,77380144826437215941165225),(1430,4169432557562009690129),(1431,454896551270432809),(1432,9445602261634255282336),(1433,7047444454062500708488),(1434,9002857885867424759941),(1435,77380587593330982452273328),(1436,4612172464368527310884),(1437,373841655125557252),(1438,454914144798482457),(1439,292763115253374996),(1440,62128917159968),(1441,56826302738915410263638084),(1442,1080994217999442085),(1443,4612194982366664204324),(1444,633901773785977887723682726069),(1445,9076766473646993752159),(1446,37387422310420),(1447,1153060609338359998),(1448,2535578529251835664260979562496044),(1449,752191854459879465),(1450,1837530776884428881),(1451,218255809839129),(1452,53332488708128),(1453,53331683303456),(1454,508942496047636512),(1455,50583038042137),(1456,68725651284027),(1457,106113676836880),(1458,15053052124237241376800),(1459,37480722248671019093557292),(1460,1841985993033531396),(1461,224852275568648),(1462,6510305348),(1463,727940178934465571109608914950),(1464,1153060607727689918),(1465,633901768509583002022143500329),(1466,68725987065888),(1467,2147688467),(1468,3837283095438648746009),(1469,68725651243067),(1470,6510305312),(1471,1080994217999442092),(1472,1076422440328495152),(1473,37478951172067865758367772),(1475,77380587633871627382005948),(1476,972895731106570441),(1478,62871559003799854209179781),(1479,14831730708),(1480,68725651234845),(1481,1126030763626258622),(1482,1139544861982597308),(1483,68725651152941),(1484,77379554494593114159284384),(1485,33852284393686771224117264),(1486,3984965149810598518789),(1487,33853944789827131569438764),(1488,22542136057861),(1489,1819489987478298665),(1490,1108016365452378302),(1491,33853243727977340482420752),(1492,152463782291859812992512113288832195100680),(1493,59380540940324),(1494,3726535066004918345748),(1495,37480832969667857997201452),(1496,9335079443514820132892),(1497,13429788193594314162225),(1498,1139545961830138078),(1499,309520677154868823049275588645),(1500,1139543211775811774),(1501,5963320607851264940434859317583878),(1502,76171551048213166906933438),(1503,3726656676937343221764),(1504,68726456885325),(1505,29319329160035716781408288),(1506,37480242601799905253621788),(1507,35667149065323536439697440),(1508,436900846203305999),(1509,869298644079050780),(1510,901257829322023520593879793672),(1511,9445818460808339390640),(1512,486445941273698372),(1514,141295566585920),(1515,468429892825489444),(1516,1010196854752323958964562223110),(1517,743153319124181060),(1518,19647221428669554555518988),(1519,200664764760108),(1520,307042983687456031321362907180),(1521,108312969494662),(1522,968373434009387072),(1523,3431445694425239535622),(1524,1153054011261960382),(1525,37782769240639187515318308),(1526,1153054010859184318),(1527,1085494518957662409),(1528,56631627014151),(1529,328785314934104084),(1530,68723839295520),(1531,220702222412103702),(1533,60480052568102),(1534,68724979900441),(1535,9445872511701120458959),(1536,4016402432051002484603970919071768),(1537,1008928926910218396),(1538,6174761028),(1539,1108018014384038060),(1540,9445818460256838688944),(1541,1085494517548261569),(1542,9445872508951535780027),(1543,53332488609824),(1544,9076883578782177681577),(1545,609133602681357536390898966674),(1546,7342259045035504115737),(1547,132504104681649),(1548,9261364504478491115668),(1549,995384038536683655),(1550,9076798001593969074199),(1551,16912228445),(1552,6789217039383924539465),(1553,4612194982366664163396),(1554,4612194982366664204356),(1555,7121271974300132548756),(1556,981902929958609095),(1557,563012080190726176),(1558,70126110225834137407783044),(1559,74357498236005667501834374),(1560,8560262142083443769477),(1561,70126110225837986101665990),(1562,77380476935390587122335950),(1563,77380587588827933520355534),(1564,8523395679932774531204),(1565,9298244508218461790415),(1567,3837359659931050475552),(1568,292185285143143903719556767776),(1569,12027664488512367419431),(1570,277331515718200808123054522372),(1571,2271899776764091360994267796906045),(1572,574473697957081921931403395206),(1573,4353900032388126875727),(1574,896273505820680260),(1575,120411020517574),(1576,55531511422981),(1577,4990022465304342219277384483831846),(1578,563017030878896181),(1579,1076486768202145926),(1580,905307647540011140),(1581,65289410679069454651039877),(1582,1004367593928802374),(1583,9445872513900143747292),(1584,4612194982366663966780),(1585,132506654875825),(1586,468429891483254792),(1587,436899746759057433),(1588,77380144830940816776732848),(1589,1080989266169634856),(1590,9335160519309470924981),(1591,1139545961628442814),(1592,508960090515644448),(1593,65288783381671362860032133),(1594,4169450606599229276177),(1595,9445818460806728720560),(1596,508960090381090833),(1597,224853684822022),(1598,9445602263833815384224),(1599,74357498236005667703169159),(1600,126457260343401),(1601,7969822190145161560199),(1602,77681453790995008613195909),(1603,30225949719762040749342724),(1604,9999974487),(1605,53332488675408),(1606,73753367372096930460377261),(1607,1080956276592681000),(1608,86321931657350),(1609,53332153073729),(1610,9003074085041173471396),(1611,10219933115482406223945),(1612,99516339626118),(1613,37480832969667857997201445),(1614,161084493905996),(1615,77380144848956865694474416),(1616,563005483657699353),(1617,4169459613797343305745),(1618,55531511816212),(1619,563000535318634528),(1620,77380144799411771631280288),(1621,77380144799411771564171424),(1622,633883637721715640168799756436),(1623,1153054010657718447),(1624,62128917299217),(1625,77380144799411771899830473),(1626,139104396026076),(1627,8892344075504718184593),(1628,1044962122311262409),(1629,8449455562006065258644),(1630,1153058959735447774),(1631,35737685082141),(1632,328801260268757000),(1633,68726724984891),(1634,1139540462862344349),(1635,64987179224159199817810068),(1636,8449478083853298245780),(1637,139103590424749),(1638,8892344075504718577824),(1639,1139544861244358813),(1641,92365956767769),(1642,9076770979996205965462),(1643,53332622934081),(1644,436884902143926289),(1645,77379554490089513994952861),(1646,1153043564827664539),(1647,8191327264457945718919),(1648,53330676531248),(1649,76473561187228334476247204),(1650,9076770979996205637767),(1651,77380144857964063808102545),(1652,8560329707622726180999),(1653,1130525566757953671),(1654,76472860125378542650794137),(1655,292768064666312729),(1656,4381478367606713826228097866858628),(1657,15944596504596),(1658,1946361878),(1659,68010268698602297154412704),(1660,138554573168781),(1661,8449478080004202143892),(1662,184665178586120209),(1663,9445746396616225120416),(1664,77380144857966262831538351),(1665,9003056070092773687460),(1666,1139534415481462938),(1667,140751515803838),(1668,1139544861982818492),(1669,65289669010057028514816133),(1670,8781695141207319584934),(1671,1135039063399170237),(1672,9076798003793396162695),(1673,4169459613797343305769),(1674,1040449724912705683),(1675,1139543212245295261),(1676,1153060607592603709),(1677,1062977070777794597),(1678,1049465172316979241),(1679,436884902144081949),(1680,9445818460806795878576),(1681,4990042282019735149658621567631494),(1682,8117436686676624883865),(1683,68725986967620),(1684,1108005919353659542),(1685,9076798003793396162710),(1686,72846340934460285912645768),(1687,65289410679057909309161607),(1688,7969880750134456926341),(1689,9445872506202152755387),(1690,1013428677843796115),(1691,1031423831812808851),(1692,468400752277233669),(1693,53330676514864),(1695,71637415128356456089854150),(1696,1031430430090764457),(1697,5839044630),(1698,1071984270166999238),(1699,1837528577726980174),(1700,1085495069048881318),(1701,88859885123832280323784710),(1702,727944410248868925175312482310),(1703,68725986852924),(1704,123709689569481),(1705,131956831232073),(1706,77380587633871626241040558),(1707,6308945945),(1708,563000534513369133),(1709,131957436235919),(1710,12027736547755672788998),(1711,1382806832369576643701433305282202998367371268),(1712,562985691710201881),(1713,4612194982366664163364),(1714,68725315444761),(1715,1085494519158989001),(1716,9002961468658854166676),(1717,139104396042430),(1718,626473226744648405331644784657),(1719,130305551278212),(1720,4612122907725564977169),(1721,68725987008532),(1722,48855051566222284086320996748709904388),(1723,436899746289025041),(1724,623994626140793147029368209580),(1725,8560329705973257404550),(1727,131957302001805),(1728,554661821920362761248994148500),(1729,9335160519309470974141),(1730,65289410611503914898604180),(1731,139100368404508),(1732,1080994217999302833),(1733,436884902009765913),(1734,8560262138234817019975),(1735,65289115463598735545761925),(1736,112163609419941),(1737,77380587593332632860598448),(1738,9445818456958974501009),(1739,1139543210634780829),(1740,1153056759436787835),(1741,8301940153461960220805),(1742,70126110225834137407889544),(1743,126459138875433),(1744,224306882388046),(1745,3837386693623106936873),(1746,633901768398816964239163826217),(1747,5192923328738667914020240177209492),(1749,1139545961628704990),(1750,77380587633871627313889300),(1751,9335047902374241239068),(1752,1153060606586691772),(1753,121509458256037),(1754,250093207412389819283149332486),(1756,1139534415615705294),(1757,139103322218702),(1758,6644531220),(1759,56826302738915410263638089),(1760,98966516703367),(1761,4169432590551519699012),(1762,999919528229519510),(1763,1010196854678451414276803985412),(1764,2535548813250173215536938313891844),(1765,68727664689229),(1766,1648378493358686247),(1767,15717068780756244143063044),(1768,554661821809682296806736838804),(1769,10773348927599706152964),(1770,65289927187903518518485139),(1771,72240106916522971331068040),(1772,1044962120431952038),(1773,85771571437601),(1774,1080973868241920017),(1775,1013428127752831126),(1776,77380144799411770892746909),(1777,508963937866604583),(1778,9445746396615621025952),(1779,68726725025851),(1780,999917878961823879),(1781,999917878961578119),(1782,292763115857453076),(1783,30830486416546749686530052),(1784,47833118089224),(1785,53332622811168),(1786,92919001325584),(1787,15435898981),(1788,15436906601),(1789,35667149065323534828748807),(1791,531476438915366919),(1792,7383104138712711144528213442920489),(1793,21761550277852453192908804),(1794,21762140573662811898560516),(1795,990389512482585277066178412594),(1796,77380587593335931865243849),(1797,27203819656181702929203204),(1798,77378373754336014173970577),(1799,6510329885),(1800,454892702778335252),(1801,485326600881513494463178973208),(1802,8744747577974843482260),(1803,67103352950413652806238343),(1804,477901076598062975933941399685),(1805,65289410719601851297374341),(1807,238717721305751572),(1808,47833118089236),(1809,8560329705974398263431),(1810,15717068780757343856017412),(1811,1783478785128718412),(1812,68723503702045),(1813,1067465272343003277),(1814,27203708962205362278154244),(1815,68725987065921),(1816,68725986967572),(1817,4612194982366663966756),(1818,74357830308926942525276326),(1819,73753182900152593737392292),(1820,9076870068535266394247),(1821,30830929165428868883472390),(1822,7969822190145161552008),(1823,53332488618001),(1824,13745237663752),(1825,13745371881480),(1826,29138736037896),(1827,13221199892),(1828,309519165997544756920166334510),(1829,1153058959534121150),(1830,604186074354943536044875022504),(1831,1139541563112169662),(1832,65287787225962336325009542),(1833,414368553207504933),(1834,27204041026120535813177348),(1835,105007722922009),(1836,468429893160902701),(1837,1842007985816510510),(1838,609136020754362200886062203080),(1839,309512213530320782689804173358),(1840,3837386693623442481193),(1841,3837161484502867968005),(1842,1013431426824650909),(1843,436884902143983641),(1844,161082346160172),(1845,8389492827),(1846,14965989401),(1847,88515048620080),(1848,3837251556495415607321),(1850,279808000370424894123485380652),(1851,2398315446753254703125),(1852,563003284097769497),(1853,90713736257556),(1854,37387422310425),(1855,14160723988),(1856,6789217039383924580425),(1857,68723436593188),(1858,454903698565799961),(1859,8389353540),(1860,68726255476809),(1861,123709890871453),(1862,17248559200),(1863,468429893160738821),(1864,463926292795170823),(1866,68010268698602296885641361),(1867,508942496182009897),(1868,68726725271643),(1869,1842020078028251140),(1870,13221158932),(1871,4501284810151336255514),(1872,53331683287072),(1873,4169450606598961078320),(1874,4612194985665400447056),(1875,68727664730189),(1876,554661821809682296807005298838),(1878,4538430527368699109414),(1879,3837283095438648746001),(1880,436899746759057437),(1881,4353900032388126728239),(1882,35667149065323534828773383),(1883,53330676457501),(1884,65289927296000907107434631),(1885,1787958190533656582),(1887,17281728695600130757924946891568726022),(1888,7383104138712711135507270292807700),(1889,807168341448865030987638505513),(1890,722988418703555085364703068164),(1891,508963938873499696),(1892,21460351885657318893985796),(1893,28412966728615186464415748),(1894,3837377657284981858309),(1895,391852204606300167),(1896,3837233542096905895941),(1897,292768063861006357),(1898,3837242545447534395399),(1899,1139545960756265150),(1901,563012082808234032),(1903,77380144830934769194311856),(1904,4501537032622733500475),(1905,12839492374438441771036),(1906,6612357715470792687868834457649158),(1907,123615321566895229081010180),(1908,67131490230869530513710367312277798918),(1911,1159761266432580034302558510024558872509874182),(1912,1153060608197492848),(1913,9445872497404716908613),(1914,132506655170758),(1916,31435539509557940829028378),(1920,139100905013276),(1921,13429788191944442880044),(1922,217711691669582),(1923,9335047906772287815708),(1924,9335137994714801275044),(1925,9335133486711153885212),(1929,141569428867573553478963633728785825710084),(1930,400189345531952892270221690553292030001156),(1931,217707664891948),(1933,68009383146765727180816456),(1934,120954601078836)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2076024,get4 s2076024 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2076024 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x68e643815b1cc5 0xde439c895110c1 0x2134112883f0776 0x10f41a5834d109e) (w 0x3bba0d7c0030662 0xd34138832f0592 0x56c0d182291c3e 0x155c0c581af190e)) (q (w 0x1d8c2b3804b144a 0x16dc06b8ad90a86 0x7cc1bd418b8b7e 0x3b409181a38fb2) (w 0x150c3b185670096 0x62c2ae8ad9035f 0x3be412b41c98a86 0xcbc1a2818f04de))) (q (q (w 0xe041be81dc83a7 0x74e0e9873910f6 0x95c1a282951c0d 0x7c4701827304ea) (w 0x1f64401800703a6 0x218407687d71032 0x3b43ef895309d2 0x1e3b185670096)) (q (w 0xcbc1a282ff1e29 0x74e3eb88190fb2 0x77478181f10199 0xe041be8293052a) (w 0x22340e9873910f6 0x1f7c43087d9105e 0x139c274800701da 0x7246d0895309ba)))) (q (q (q (w 0x62c2ae812318f6 0x159c0258a250b6e 0x35c56c85430ec6 0x321c25b860e800f) (w 0x156c2ac80ed0246 0x1d8c2b3804b000e 0x2e406b8ad90a86 0x12dc6e3400799a6)) (q (w 0x183c0918c7b09ba 0x1c2e0855b0ab2 0x2b642b3804b01ae 0x1e05c85430ec6) (w 0x240c4848cb5120d 0x159c18481ab019b 0x3b2c00a801d04ea 0x16d466985430ec6))) (q (q (w 0x2e42e185c10b6e 0x3c7206bc007004a 0x17042da80d7000e 0x12dc30840d78172) (w 0x3b475f8c8703ce 0x7c765804b003e 0x1d8c56c85590ace 0x9405c8cd30a86)) (q (w 0x3b22003c0d7000e 0x2b642ac8567003e 0x3b0206bc5430ec6 0x223450e8d5d1bc6) (w 0x6344148f1310ae 0xcc419787e10fbe 0x170421d8435055e 0x21e41a683510b7e))))) (q (q (q (q (w 0x62e115855b0aba 0x1d8c2b3804b0345 0x1c420d1cad90a86 0x114415786c90312) (w 0x368c44284dd09ce 0x16fc2ab8da11102 0x1f5c40c8c7b111a 0x12c0c581230226)) (q (w 0x150c3b1856715b2 0x2bec6a541898456 0x1bdc3d941ab84ea 0x1e8439d84b312be) (w 0x235448b8f011b2e 0xa8448589190eee 0x2eac70085970d6e 0x184426e8d5d0956))) (q (q (w 0x8ac0d58e0303e2 0x1f5c40c888d10ae 0x31ec5128bd50096 0x62c09181130346) (w 0x1d8c2b38ad90096 0x6242ac8439147a 0x1c2a18cd30172 0x380c5e68baa8347)) (q (w 0x68c30785131aba 0x48c1158189147a 0x31ec44688570226 0x334c05c80070316) (w 0x150c3b185670096 0xe84011418995b2 0x13746ae818d0956 0x2ce451e860f0d86)))) (q (q (q (w 0x215c0c485c10d82 0x62c0918c7b0226 0x8ac56c85670096 0x2e466985430ec6) (w 0x205c5d94189800e 0x24620c5c2c90096 0xc2446a890b198a 0x9c431486b70316)) (q (w 0x747668e8f173a 0x16fc2e18ecb002a 0x1c05c8cd30b6a 0x159c56c8189004a) (w 0xd5a0c5c5430ec6 0x383c76541a386ca 0x334c0c585590876 0x62401280070172))) (q (q (w 0x34c705418b8a86 0x156406b860f0876 0x12c0c585c10d82 0x1d8c56c80ed0ace) (w 0x1c05c8cd30a86 0x1732003c189004a 0x1f844398229167e 0x51c0a484ab106a)) (q (w 0x1ef44a040258bea 0x34e77880b98f7e 0x22dc49984ff1d5d 0x1f0c65b89a70c42) (w 0x16d406989128313 0x36622c80d881a7 0x253c24c818b9266 0x34c4a188cf1292)))))) (q (q (q (q (q (w 0x1d8c012856b089e 0x10bc2ad84bd0b3e 0x962f785430aba 0x26b41cb8e7b14dd) (w 0x17bc06941ab8d9a 0x3c1c1118f088393 0x12ac19784310692 0x10043f087df1746)) (q (w 0x48c0e681d70292 0x17d4090842f0226 0x116443e41d38be6 0xe144d941d58862) (w 0xaec3a38b0913fe 0x1d6c3538f090c92 0x78e3bb8ad30d9a 0x17cc0e981d50ad5))) (q (q (w 0x78c78381130a86 0x1ddc2f38ad3072e 0x3bc47858121085e 0x17bc09080b91226) (w 0x7262a181c90ab2 0x12ac2b5814918f5 0x44c2a1843103aa 0x9962c68ca883a7)) (q (w 0xa462fa85f303a5 0x188445b84ff15d5 0xa442ac85b5196e 0x1f0c10682651266) (w 0x48447285e70a86 0xa4c2f789428527 0x724152c8cf129e 0x334c00380250ec6)))) (q (q (q (w 0x17b443a8ee2804b 0x1b245d783a71116 0x167c6f6835117ae 0x8ac2a1855b10f2) (w 0x15ac0218ed48393 0x12ac63d82ab8292 0xac62a185f50be6 0x2e45b982bb8872)) (q (w 0x1d8c2f7822b0a86 0x7243b182a5854a 0x960128cd3000e 0x6220d5c1ab1225) (w 0x250c10c82650316 0x2f540d58927119e 0x3bc44a34189885e 0x17bc0c4418b929e))) (q (q (w 0x167c2da84bd0316 0x179c2a1855b0aba 0x78c783418997aa 0x179c148896d1762) (w 0x250a0c5c42f0242 0x62c0d5c8cf0526 0x3bc4489418b97aa 0x62c2ac85b50356)) (q (w 0x17bc5ea8543122e 0x1f6444341898312 0x2f5c21d83311d82 0x8ac2ad855d069a) (w 0x62411582ab054a 0x334c3b18007004a 0x74420140258a86 0x18245e283a7113e))))) (q (q (q (q (w 0x37b425e8b670e26 0x3b1c2ad855d0b3e 0x12fc38941898612 0x28340d5c4b70317) (w 0x17cc0918ec70522 0x2f142618ea28393 0x17cc0e485590527 0x7260908ec70a86)) (q (w 0xa4e76385990525 0x12aa0e4c3090391 0x2d9a0c5cb550316 0x102c3068713097e) (w 0x31ec1558225068e 0x6241848ec70316 0x62e2f487630a86 0x31ec20583470555))) (q (q (w 0x62c2ac8da10c16 0x150c0c483091d8e 0x1d8c0c481c90ec6 0x62601280070a86) (w 0x3640c5c1490ad5 0x8a41988a0d0fc2 0x12ac2a183510696 0x244c3ad87a281b3)) (q (w 0xd0439c41c98eee 0x1ba416a886104de 0x218c5b382f70e1a 0x20d41cf83b11056) (w 0x2c6406c84ab178a 0x167c25e85430bea 0x3662a1855b0aba 0x23540e485d91221)))) (q (q (q (w 0x1efc48f41c99e02 0x48448c81c90f82 0x1c3b185ef01b2 0x123a012c189004a) (w 0xcc43f040d980da 0x21e41a6843b1a8e 0x17d4115855b0aba 0xaac15d81898a86)) (q (w 0x7263b185430456 0x2f5c2cc8e270b99 0x1f6443b81c90ab2 0x484091811318f6) (w 0x9411582ab0312 0x9600385430ec6 0x12aa0e4c6f31c95 0xcc43f082a58bea))) (q (q (w 0x9ac13382da8577 0x15ac2fa8e54859b 0x1d8c15d834b10de 0x156c2e385c11606) (w 0xaee2a1855d0b3e 0x9cc17b82f50a35 0x1b4433824f091e 0x283441989b108b2)) (q (w 0x89419785f505ab 0x218216dc7630556 0x123c331843d109a 0x137c275803f0092) (w 0x21bc16a87390ad6 0xb6c1a583a10f12 0x1d8c15d82ab044a 0x156c2e385c11606))))))) (q (q (q (q (q (q (w 0xaee2a1855d0b3e 0xecc1648eef12b1 0x9c413a8735065e 0x8a400c834d06a2) (w 0x167c2e382bb0002 0x150c3b1855b0aba 0x1e4c25f82b08577 0xd141a187310aae)) (q (w 0xb6e2e382b085ab 0x1d8c1a282d50ab2 0x38d216ac2bb0a86 0xbfe3b3862d0de6) (w 0x36a1a0c3470f29 0x1fc2b582d3039a 0x3c4c6a5846504de 0xe841d98829031a))) (q (q (w 0x1f7c3b183410692 0x1f5c40c87d30fca 0x129425b84bf0982 0x213c42b8291087a) (w 0xb54089812318f6 0xaec2ab87630a86 0x48c1488a0c831b 0xc043638794868b)) (q (w 0x18ac44587390ee2 0x10f4423884d1092 0x12424782730cc6 0x137c275856b007e) (w 0x155c091834509ca 0x150c1558347044a 0xaac1a38023018e 0x150c16a8557031a)))) (q (q (q (w 0x1c01282bb0ec6 0x31ec15240c799a6 0x1164036848c831b 0xbcc1848b50854b) (w 0x74420543778b8e 0xdde1bb83798806 0x81c0ec437d8bea 0x26c40c782f50596)) (q (w 0x9cc42d87390ee2 0x10c0268461008e 0x202c40381490ad6 0x1d8c2a18f050956) (w 0x17d42e385990b82 0x8941a3818d06fa 0x15642cc85c705b6 0xaec08982d5018e))) (q (q (w 0x2c0c0038cd30ec6 0x622023c543004a 0x8ac5e082ab0562 0x1c2a18763008e) (w 0x17d47824025804a 0x2a0c2428d74808f 0x1f8407a80c78ad6 0x79478e4189887a)) (q (w 0x21cc2da85cd035a 0xdfc1ba85ef106a 0x624001801b1046 0x12ac409881d108e) (w 0x167c3b18859104e 0x150c2ad855d097a 0x204c12941ad8bea 0x139426f80d884a7))))) (q (q (q (q (w 0x94c4268859087a 0x6b400280010556 0x156c2ae859f097a 0x9400385430ec6) (w 0x61c0a380f881b3 0x2e8c54f8bdc830f 0x9c413a825105fa 0x8400c801b1a96)) (q (w 0x20740f281870fc2 0x12f442c84ab178a 0x1c2cf80d90bea 0x6e2a1855b0aba) (w 0x450684590315 0x61e426881281b3 0x1242478ec5087a 0x139426f856b007e))) (q (q (w 0x1242b5418b8002 0x204c22c806d1d8a 0x40c58859141a 0x6b62da8f1c8317) (w 0x156c25e818b0036 0x1c012855d0b3e 0x1c2f787630a86 0x15ac2308ec28037)) (q (w 0xaac15281491ba6 0x2144088811f17ce 0x21644198bc51026 0xa4a129c5570a86) (w 0x34c18482530b92 0x34e3b185990bea 0x17cc2fa818b1405 0x204c40e80c684a7)))) (q (q (q (w 0x2c640c58a0d01da 0x17cc2fa801f04a6 0x24340f18916818f 0x1c6a05cc0b91226) (w 0x10c405c42a589ee 0x24642f38543018e 0x6ac06340b9885e 0x15643b180b90612)) (q (w 0x2e62a1891901a6 0x2e447c83611215 0x243205cc10b1232 0x4445f340d384ca) (w 0x1c66980b88357 0x1c2f7801b004a 0x1d9c37f8daa8037 0xac634d86488173))) (q (q (w 0xd9410c8aa7084d 0xb5618487128577 0x1d9c6d586fd0965 0xac631682b085b7) (w 0x8da17ac265120d 0x17bc0034375855a 0xfc762437d84c6 0x7621bfc56b0092)) (q (w 0x22fa0d0c1a1034a 0x13941bf41a586ca 0x1fdc3fd88271022 0xdfe0028001024a) (w 0x1c2c37882f70e25 0x10ac1718a608703 0x1f1c1b282190576 0x1f1c0698916873f)))))) (q (q (q (q (q (w 0xaaa069c9110432 0xc0440787d9046e 0x1d8c2a18edb172e 0x22fa180c263004a) (w 0xe8c180890b01a6 0x1d8c0638431097e 0x1c2f380cf004a 0x47c088837d04c6)) (q (w 0x34e2a185cb0ab2 0xc06105821911b9 0x2a9c1d1c39f0f6d 0x22fc3e383010777) (w 0x23e448581a51222 0x179c01280cf01a6 0xdf40858263000e 0x2352069c2630036))) (q (q (w 0x16d406841a5825e 0x33c2a1855b15a2 0x35cc4858263004a 0x346131801b01a6) (w 0x31a069c75f0721 0xebc2ac8795097e 0x1c3b185430b96 0xe460688263004a)) (q (w 0x2442200c1491c49 0xb5421788bf1e36 0x12fc200856b089e 0x1d8c06384b70862) (w 0xdf40678025000e 0x3442ac801f0722 0xde2063c54304c6 0x21821bbc37705fa)))) (q (q (q (w 0x8dc39c826f0cb2 0xe741d687891746 0x3c1442c880f06ee 0x3894078856b09ca) (w 0x943b185431b9e 0x1c2cc80d1019e 0x6c211bc5c704c6 0xbcc17e83090bea)) (q (w 0xdfc11b8d390363 0x150c06385990b8e 0x33c01280070ec6 0xe441be80d104c6) (w 0x624437856a818f 0x204c40e81471092 0x2c64129885d0956 0x6263b1818b0bea))) (q (q (w 0x940c485f506ed 0x35cc003859f0aba 0x31c2ad85c715a2 0x62613180d10a86) (w 0x8400c81b104e9 0x171c2ae8ad11ae6 0x1c06880c70ab6 0x6c0c4854304c6)) (q (w 0xfc2b5401b84c6 0x2ac43ca40c784e6 0x62635c8b3901a3 0x6842b582cb1d85) (w 0x1f6405d8e910292 0x1d8c42e89b110a6 0xaac0d487388177 0x168474c863d0c66))))) (q (q (q (q (w 0x18f405d87948317 0x21743ec82ab044e 0x62c2fa87631722 0x4441318007004a) (w 0x6c51e8bc1023e 0x1d8c5c885430ab2 0x29344ec82f48177 0x39641dc418b917a)) (q (w 0x6a6514826e8343 0x6a20d8c8711362 0x6c471d41a990e2 0xaac712856b09ca) (w 0x1e543b8863d0d86 0x9400380230f22 0x28f45e08263019e 0x150c3b185590876))) (q (q (w 0x1dc40d041b18036 0x3c471d86290e72 0x20fc2b58125000a 0x217425584010ff2) (w 0x1ce40788dce846f 0x3a6431e86330556 0x17d411b42538b42 0x9406781b104a6)) (q (w 0x2f0405d8263000e 0x1d8c2ac843b147a 0x150c2ad801b0a86 0x247c3ba88dc8177) (w 0x76211bc8c71202 0x2fdc13782d305a2 0xb4c1878b6e85a7 0x352c71d8079040e)))) (q (q (q (w 0x3bc39c8bb70c52 0x15ac092800501e2 0x1fe440d880b1062 0x166442e84ab0802) (w 0x17d435c86c30f0a 0x352c58c881c85a7 0x5400e8e8f0c52 0x150c52f82d30002)) (q (w 0x172c2e380070ec6 0x33c012801b0b82 0xb4e05d855704c6 0x2f610380bd03b1) (w 0x9cc06580d503b1 0x2eec05e8aeb00f2 0x202c1dc829506e6 0x38ec3fa881f107e))) (q (q (w 0x3bc2b584e517b2 0x1d8c2a1800501da 0x1cd42e380070b32 0x1914113863f0c52) (w 0x17042e585570f16 0x98c06780250176 0x17d441340bd8036 0x2e7405e81250fee)) (q (w 0x1c2cc82d30f16 0x9400d85cb0b8e 0x2f605d8263019e 0x32e13984870e25) (w 0x7474786291a95 0x3560928001002a 0x1ce419981a91051 0x18a432087850d86)))))))) (q (q (q (q (q (q (q (w 0x3e40e380da8353 0x1ba416c87310a2a 0x9cc579878f00fe 0xa5451482510342) (w 0x330a06dc629000a 0x36c4d887711dc2 0x6a4113863d014e 0x21942b58e3b0c52)) (q (w 0x51c3f4883f0fde 0x21742558859104e 0x62a053c0050b32 0x29a06dc8fb0f9e) (w 0x171c00387630bea 0x2f42ae84350876 0x2ec2e085cb0a86 0x6c13180cf004a))) (q (q (w 0x9943ba88d8814f 0x36c3e188bf0602 0x18c411b89171802 0xe0207cc435085e) (w 0x113c76180f90a2e 0xaac0a4863d0ad6 0x1f6444888651d22 0x217442c882710a6)) (q (w 0x1c2f387630a86 0x10ec13180cf004a 0x29c2fa801b086a 0x15742e380070b32) (w 0x17042e58543017a 0x29e13180bb0b6a 0x9cc16b8cd900fd 0x20ac002825115e6)))) (q (q (q (w 0x2e8c1d681250ffe 0x10ec0d887e90ff2 0x12ac42c8a3d16c2 0x17046938d731c4e) (w 0x1d8c2a185ed0bd2 0x2f040678025000e 0x9ca05dc2630036 0x1fa45d182f900fe)) (q (w 0x21c442e88591362 0x15ac272807f9c76 0x31a05ec00501da 0x1f745d184e5049e) (w 0x373c3fb87fd104e 0xeb412980bd024a 0x15645b081b10876 0x1d8c2a1896f147a))) (q (q (w 0x2f040128007019e 0x1fa05ec2630036 0x6a4113863d1bce 0x21640a3856b1c76) (w 0x150c2fa80050b32 0x2f0400380cf0ec6 0x10ec05380bd04c6 0x2e8a03fc01b086a)) (q (w 0x15ac31e8ec31bce 0x1f640a48e910556 0x1d8c42e885910a6 0x10ec21a807f0bea) (w 0x166400d8bc10a86 0x98c00380a7017a 0x6a45db863e80ff 0xb4406440c78c52))))) (q (q (q (q (w 0xe0a064c26f0806 0x3247748ba303a2 0x352c3c2878b00f2 0x217440d88590c8a) (w 0x139471d84ab0fea 0x32c37640c98b32 0x1c32065c267059a 0x32c1398ba91b9a)) (q (w 0xfbc17c8409039e 0x297c1ce89b11746 0x38ec0648227176e 0x139442c8891018e) (w 0x3b407880ef0ad6 0x162cc8763000a 0x11c3fc881b01a9 0x150c03f855d000a))) (q (q (w 0x6c5e080cf004a 0x1c05380bd0176 0xb44412400584c6 0x3c4c3ec8ed304de) (w 0x47c31e86c30556 0x28f42ac87950222 0x172c1d78b9115a2 0x33c3b18543000a)) (q (w 0x1613180a70036 0x23e2023c5cb0f29 0x17bc485891906c2 0x942a1855b0216) (w 0x141318007019e 0x98c0128005035a 0x29e0d5855c80ff 0x1b7a002c0051231)))) (q (q (q (w 0x186c3cf85330a4e 0x1d743df87770b06 0x175416d89148177 0x1f6405d8e910b9e) (w 0x361c48681110b1a 0x156c1be86310bce 0x17d442e843b147a 0x6c2a185590872)) (q (w 0x244413180070be6 0x98c1be80cf117e 0x98c01288f9000a 0x29442c680ba817b) (w 0x1d9c48a86290c7e 0x1e7c1e386b7162a 0x179c3df8777133a 0x1d742da83f90c62))) (q (q (w 0x1fc00d80051222 0x1c1be80bd117e 0x9447c8263019e 0x1be4530400584c6) (w 0x6e1118c26800f 0x963e387c51281 0x1fe1e682131345 0x245c03f8b5f11a9)) (q (w 0x2f62a18911004a 0x45c59c801b11a9 0x2464516896f0216 0x22fc31880bd0e0a) (w 0x17bc485883906c6 0x2f6227856a8037 0x31e45f85650ab5 0xe8a00dc5430036)))))) (q (q (q (q (q (w 0x3264778aa70f8e 0x122a065cab71281 0x246a067c4e509be 0x2a1c06440d5947a) (w 0x142a188ef0432 0x35e437c82608193 0xec4f389f1148a 0x24ac3f0809f0d5a)) (q (w 0x18c45e08a3d0956 0x1c21240ef864e 0x47c08880ee800f 0x150c10c83011282) (w 0x25d40c480250192 0x32a064c10b000a 0x62401280c90776 0x326085800512ea))) (q (q (w 0x32e3e382190775 0x25d408580c91286 0xf2c4af40c9800a 0x3e6215842d01df) (w 0xc4418d8a6118f9 0x3244b740f981f2 0x44600288e88193 0x150c4ec8b030601)) (q (w 0xf444af41478bde 0x2504193842b085a 0xd0459c418b804a 0x48446e818b0d72) (w 0x62e2a189010ab6 0x15620d0ca3d1261 0x236206dc54301b6 0x2abc06d8121147a)))) (q (q (q (w 0xc9c3e386310a86 0x684193842b07ea 0x36e0c587c70a86 0x28643ca83471499) (w 0x2a3c06d86b91672 0x62c0aa86310216 0x179c2a181470ab6 0x28f449940db8bde)) (q (w 0x156c4a1810b151e 0x150c06d89430432 0x17cc2f380c90222 0xda400d85ef0bea) (w 0x34b2064c01b0222 0x10bc06dc09f0d5a 0x28f42ac891b132e 0x113c5484147923e))) (q (q (w 0x163404f89c30302 0x6240a389248317 0x25d449388eb0a86 0x51e2a18a87000a) (w 0x2a3a06ac54301a9 0x235c4ee80d5131e 0x23ac0aa810b0242 0x23ec2ad891f000a)) (q (w 0x6c2f780c9028e 0xf34471401b8a86 0x251c4668cc9022e 0x384c3ca40c98216) (w 0x8fc3af839706ba 0x2f2a06ac8c91992 0x25244678cc9022e 0x24f467d88dc828f))))) (q (q (q (q (w 0x6a63e380f88343 0x42c46381170341 0x3561b180d48343 0x2e5c16787711355) (w 0x3b6c75387950e16 0x7545068b0d096e 0x50c08b810f0ad6 0x1564217801f01aa)) (q (w 0xcfc41c87630a86 0x1d2c60340d58216 0x1d7c664835d0796 0xd8c46481ab847e) (w 0x45c0d588de835b 0x354064807f035a 0x179c2fa85f30f8e 0x20e40d0810b06c6))) (q (q (w 0x20e400d810b028e 0x1fe2a1855b0bde 0x257a064c6d112bd 0x356213842d0636) (w 0x1fc0a3c565117d 0x21fa03fc5430ab6 0x2b8c1cb8559085e 0x250c11f875f1992)) (q (w 0x32c2a185ef127a 0x32e2f383690216 0x2a3c49882910ab1 0x238c10585ef1282) (w 0x1d8c2a189070242 0xc020d0c10b06d2 0x9820d5c9d90242 0xa3c1438ad5010e)))) (q (q (q (w 0x257c11d86d1035b 0x1f141b489030d52 0x6b20d8c3f5064e 0x237c11d86d10d52) (w 0x1f141b48aa912be 0x6c409083f5064e 0x17bc0d5842d0856 0xda40d087c5064e)) (q (w 0x6c03f81110196 0xe5c74680d48343 0x15640e98b0d0f2a 0x17d409187630a86) (w 0x74c2ac41ad8be6 0x6b44a18a8f1266 0x1d8c2a185f50be6 0x17bc0d588f906d2))) (q (q (w 0x42c00d80cb0342 0x193200dc07f0222 0x1fe354823b0da2 0x32e571839710fd) (w 0xd5a00dc01b12dd 0x242a065c75f0196 0x8fc065401b8036 0x45c6c385648197)) (q (w 0x150c2f7855b117e 0xcdc4d041a18036 0xf3c1ab835b108a 0xf644db41ad8eba) (w 0x188c2e7813e8363 0x23b42c68ced1572 0x150c4778219147a 0x2684215413f800a))))))) (q (q (q (q (q (q (w 0xf4c1e181cf92be 0x6ac0e9c7c101aa 0xda408581ad0357 0xf3c3e081b083b3) (w 0x1c0c33282848363 0xa6418d823913ce 0x6c45a486df0f62 0x8640ba85df0962)) (q (w 0x2e5409780d509aa 0x1d741e7897d035a 0x81e1b487c10eee 0x17bc09f81d90ab5) (w 0x6c3e081a10a86 0x17644bc413f8bce 0x239c09088d107aa 0x1edc2ad810b073e))) (q (q (w 0x23bc3ad8ccb12be 0x1f04002854311e2 0x332c4d089be83b3 0x1f041e782071a82) (w 0xda40d5420786d2 0x17bc0ec82070ab6 0x6c2f38543027e 0x2c5200dc90b0342)) (q (w 0x126a09fc74b066e 0x1c5c6d340bd817a 0x1e9439d875b1b56 0x68631087770f46) (w 0x22fa0d5c73b133d 0x329c41441d9823a 0x2a401c420796c2 0x102c1658404844f)))) (q (q (q (w 0xea43ca4207840e 0x93e47c8919046f 0x94e3f080430ad5 0x80c0878e9b02c6) (w 0x244a133c7630a86 0xd22065c9190196 0x12dc25542958e62 0x156400f8c6704ce)) (q (w 0x37c2133c96f0a86 0x150c087814304a6 0x12ac45f82538ec6 0x6c2ac801f0bea) (w 0xaae2f9896f0a86 0x624528818b122d 0x23a448880cb0c62 0x10bc4b7810b000a))) (q (q (w 0x17bc2a187630ab2 0x32a0c5c2ab1232 0x156421c842f0216 0x140c588e90a86) (w 0x272415540cb92de 0x32e065833f000a 0xe5c1af87550c9d 0x23a411f875f0d56)) (q (w 0x12fc489890d0f2a 0x1406584390862 0x1564217896f0216 0x1a7c68140cb8a86) (w 0x32e06589188317 0x193432e869f1229 0xd1448984e509d6 0x1cb41a482230c7a))))) (q (q (q (q (w 0x1adc3c880230e62 0x23a447c824f0752 0x1564217855b000a 0x150c3b1801b0196) (w 0xaac25f824e8557 0x150c00d80cb0ab2 0x93e2c68d848197 0xaae1cc83a51051)) (q (w 0x12aa065c0cb1231 0x834547425384a6 0xb4e14a8790859b 0xb5e2c6809f1385) (w 0x99e2f685e904cd 0x156c08b8d870195 0x6c45f82670a86 0x1aa4366864c84cf))) (q (q (w 0x186409d80bc85b3 0x27c54780bb0302 0x150c4888a510b1a 0x2ee1b3842f0ec6) (w 0x17bc06585e70216 0x2f613386310222 0x156a06dc58d01b5 0x190a05ec543017a)) (q (w 0x2f42ac42db8c52 0x4fc1ae40bd8a86 0x322417ac23f0eba 0x24444e489130f7e) (w 0xcfc1fc800511d2 0x6c2f385ef017a 0x78a00dc2670196 0x48445e40bd8f7a)))) (q (q (q (w 0x31a0f1ca3f1172 0x1b7a063c5430036 0x70c3d380ad015e 0x5cc6c6856a84cf) (w 0xa44486430f8276 0x8342ec861f0b1a 0x244409087bf11aa 0x15642f3876311f2)) (q (w 0x31c2a1801b0ab6 0x228200dc5ef0196 0x2e02063c6170a26 0x285c0d040cb85e2) (w 0x388408d82528343 0x94e2fa801b0b32 0xd8c3e3821301f1 0x2444129890b0523))) (q (q (w 0x6c2e38839117e 0x2462199c91911aa 0xcce00d83330b96 0x361c48585c904a5) (w 0x16d4199897d117e 0x10ec2ae42538036 0x94e2f782528667 0x32b21a0c367151d)) (q (w 0x4bc69283cd0f8e 0x244c5168bda868b 0x1eea1b0ccbb06ae 0x2a84073874d05d6) (w 0x298c52b83130dfe 0x5c41b083c507ae 0x1444240861d1152 0x4bc547890d09fe)))))) (q (q (q (q (q (w 0x245c3b3844f041a 0x32ec528836082e3 0x1a7c752891286c3 0x295c1638dd90de2) (w 0xd841e283d714c6 0x4bc547891702e2 0x5c648a844f041a 0x1edc0de838f07ed)) (q (w 0x1f0c60886f314c6 0x113c48a876702e2 0x150c09d856b1506 0x23a40978a8f121a) (w 0x1d8c1068345000a 0x245c27f8ccc82e3 0x244c52889c10922 0x21c454800f1a6e))) (q (q (w 0x5ec03180930132 0x2a3c485890d02e2 0x2354097820d068a 0x5c600288e91392) (w 0x6f63af823f0315 0x171c58c889102e1 0x6c2da85e70b96 0x5c619a85f504a6)) (q (w 0xa1425982df1a0d 0xd162d982590996 0xd5407e800f0c36 0x4a4098817502ee) (w 0x2ec11182da81fb 0x23a417a835d1226 0x1d9c48a813f000a 0x1d744ce83c7162a)))) (q (q (q (w 0x1efc2f3801b0b6a 0x188404383448177 0xd5407e800f032e 0x1d2405d81290262) (w 0x1e7c1e38a0b162a 0x361c3df899d033e 0x246441e87770eba 0x179c00288e91392)) (q (w 0x94c2f7801b0b6a 0x350a05dc171066a 0x16340c040fd8276 0xf440e74171813e) (w 0x5d63e380d50782 0x23e20cfc7bf0341 0x10c04040bb8176 0x5840f484350876))) (q (q (w 0x50c0af85910ad6 0x150c2ae8f050fd2 0x36631e80d88343 0x73e18a831f053d) (w 0xcc41a583991abd 0x157421d86290fb2 0xa8c1f789b084a7 0xd442058405065e)) (q (w 0x7941d38121197e 0x6841998aaa85eb 0x150c08e81430b22 0x2ec00d80050ec6) (w 0x22fc2fa83350c0e 0x22fc0a18cf28343 0x68605d81a10242 0x23a446a81751215))))) (q (q (q (q (w 0x263430388d513ba 0x86410688d68667 0xcce0028332868b 0x23521b0c1a1066a) (w 0x16cc2594377841a 0x272c28e81010206 0x93c35284a102a6 0x243448a809f0b1a)) (q (w 0x15ac227845908c2 0x42c0c6803b0292 0x40e3b185430ac6 0x843c780d90fc1) (w 0xd2c1a887310662 0x17d425581030aba 0x1d8c2a185c70752 0xd841bb85990b6a))) (q (q (w 0x6c05d83350342 0x1c2a06cc00511d2 0x13ac18288891e06 0x17345e2829310e6) (w 0x16d425e8ef3086a 0x40e48689190b32 0x115c0cf80b91229 0x40c2ae848b0216)) (q (w 0x18842c684ff121a 0x36448c87bf0c3e 0x181c2da85e70a86 0xcd40d0836106ee) (w 0x242a05cc8d50036 0x68419a80d98432 0x6362fa82f48207 0x172405d85990206)))) (q (q (q (w 0x2462081c01b0172 0x23a40cfc90b03a6 0x172c0d08005131a 0x634081801b0172) (w 0x6c2cc80b90b92 0x18a46a6401b8176 0x1d4411f82668173 0x1d741ed835b06ae)) (q (w 0x6c6ab88be8177 0x1d8c21a80dc8207 0x68610588d4831b 0x3602133c4f70f61) (w 0x25bc085861303be 0x12ca149c6070ac6 0xa4c08842f58ba6 0x144c78ad90276))) (q (q (w 0x6840e9429382aa 0x23a40aa898f1232 0x17042e1890b000a 0x68600d81030526) (w 0x374228818d1b69 0x1c941718a0a81bb 0x1b4c2948e090f42 0x150c06e418d8eba)) (q (w 0x22a206ec5c10ec6 0x82448b86150a26 0x271475487bd03be 0x23e43bb86070ac6) (w 0x246447488d50276 0x17042da8ad9000a 0x40c0d08cd70b86 0x94c48942938036))))))))) (q (q (q (q (q (q (q (q (w 0x137424e8e3b0d56 0x113c30a837b09fe 0x157421787630ace 0x7cc486809f0a86) (w 0x16fc2e085b7035e 0x159c56c804b01ba 0x40c66b82930a86 0x6c0d087630222)) (q (w 0x68654c88be81bb 0x242c47c82190351 0x144d781111222 0x16920d4c0dd0206) (w 0x79410341af8ede 0xebc076811f0fbe 0x156c06b85430ab6 0x1d8c2b3804b02aa))) (q (q (w 0x1c8a06bcad90a86 0x1a8c3798d4904fe 0x83448a84ff02f6 0x243446a84570922) (w 0x81e3e18171089e 0x245c0bd85111be9 0x23541038491041a 0x544748171121a)) (q (w 0x55408585571c4a 0x144e485cb0096 0x1a7c33542078276 0x2b8c53187670dfe) (w 0x115c11f8cbb122a 0x5c44868a5111aa 0x69400288e9089e 0x150c4e482070aba)))) (q (q (q (w 0x6962e5813b000a 0x2442103c2f1138d 0x150c3b18567034a 0x35e47c80d715b2) (w 0x2454571869f0c9d 0x29443ae8457047e 0x6962178919121a 0x1d8c2a185590ace)) (q (w 0x4ec00289c902e2 0x2b642a18111150e 0x6a408180d71222 0x94e47c801b01ba) (w 0x159c22881a5014d 0x24646c3890d0292 0x4443b1854302e2 0x94c4888ad90276))) (q (q (w 0x6c06e81a901ae 0x29e00281031392 0x1840a4c44f0acd 0x21c12c828505c2) (w 0x26741aa8a0b001e 0x4a409889190eba 0x44456c813b014e 0x143b185431392)) (q (w 0x35c12989110b6a 0x6c06e81a90206 0x8406240a791f2 0x69678b840481af) (w 0x7543c7863d0189 0x157439883310042 0x8c2a1834b06a2 0x94e06e89108353))))) (q (q (q (q (w 0x1b94149c5111945 0x150c5818332866b 0xcce0818253014e 0x263447480d9033d) (w 0x40c1298333000a 0x67e782855881b3 0xcce2a1845103aa 0x102c20283031e2d)) (q (w 0x16344fa430383de 0x234447688a5041a 0x83410b88a286c3 0xde4127890c86f3) (w 0x42c09d830306c2 0x44c09187d90666 0x2c0c1d480230352 0x6a602580050a86))) (q (q (w 0xc0e17c82ab0605 0x2674337825b142d 0x17643ad869f0c5a 0xbac07343338ece) (w 0x295c37f831315ba 0x369c1e48a1707ba 0x12e427f851b0e0a 0x1f445480990922)) (q (w 0x294451e830302aa 0x114448a83331226 0x24343df85d908ae 0x142a1891911aa) (w 0x1f7c090810b089e 0x1f9c63d886d0fb2 0x93c08981230fae 0x4ec00288e906ee)))) (q (q (q (w 0x12c090810b0352 0x2b642a187630ace 0x94c08180d90036 0x692002c0dd014e) (w 0x843ec80c5045e 0x16f4198835103aa 0x77c1bb8cbf074e 0x150c2ae855b0096)) (q (w 0x187c55c87b8818b 0x24343df858d1bca 0x156c2da80dd9232 0xccc48a41a58a86) (w 0x115c48c88d514a2 0x157422781a508fe 0x75406e41a58a86 0x69465f85bd0662))) (q (q (w 0x159c0d480c50222 0x40c00d8ad90ec6 0x15742ad85b504a6 0x29c06c8543000a) (w 0x2d43a889a4800b 0x70c1ad80bb0472 0x6e4ab875d06ae 0x350435589a1051d)) (q (w 0x21c14240a7847e 0x1aa438e40bb84b2 0x316483890312e6 0x1f8206cc4371c59) (w 0xa2a06ec10f0236 0x1882081c25d0d3e 0x4bc16641118a46 0x6a667c8038834b)))))) (q (q (q (q (q (w 0x45c46341d58c9a 0x179c57b422f91ba 0xb3611d89ee84a7 0x35da181c6f50cd9) (w 0x17bc66b4313840a 0xc9c00387b68667 0x1bec39040078f8a 0xd86505879d062a)) (q (w 0x317a1bbc42f14cd 0x1aa4325437b8f92 0xf6c561437d8d9a 0xe0e36d829e86ff) (w 0xe4635284711b39 0x3a1cfc20f0845 0x192a1d1c093010e 0x298c1ab43b99ade))) (q (q (w 0xd46b743bb825e 0xd7401ac64f0c96 0xa7a1ecc7470e96 0xd6c1ab83370472) (w 0x10de35e8e4887bb 0x4ae007812b11a9 0x114655e8e3d001d 0x115e38984e10e19)) (q (w 0x285a22cc449140d 0x148c1b0446585da 0x121e57a8d3086c3 0x129637e87671b55) (w 0x12a637c831515cd 0x1306367843f0c99 0xf3c0d6817701a9 0x138637c8a44898b)))) (q (q (q (w 0x312274c46b0965 0xf2450b81cf0df2 0x1932062c7050f06 0x145635582410886) (w 0x145e12084430352 0x98228dc0211699 0x13e424d456585ba 0x171c2dd89b089f3)) (q (w 0x164631b855c8b07 0x31e22cbcbdf0d8d 0x1f6478b42018402 0x1676772860e8b37) (w 0x1c922cfc1ff13f1 0x84c0ba45a18a52 0x35655480d482eb 0x168e1058aa90859))) (q (q (w 0x10aa06ac20b01a9 0x82c06a83f50622 0x16963558ce881ab 0xd2c1a683a50469) (w 0x17361868c74869b 0x17a62ec8a171339 0x1d6c1bd874d06f9 0x17ce29684b28bdb)) (q (w 0x22643bc85f58a46 0x35c1a8460986f6 0x5c1a840d7969a 0xbd62ed82f48c17) (w 0x257a306c7350cb9 0x18663da86119996 0x1ddc3d984fb169d 0x18ce2d384b28c57))))) (q (q (q (q (w 0x18de1a88d1910f1 0x266421382b912bd 0x190e1ea820b13e6 0x127232bc2e90e05) (w 0x1b544af4659889a 0x11241e98db08cb7 0x192432580370492 0x18b43ad86cd0d36)) (q (w 0x35ac32d871c8493 0x193a32dcc630de6 0x1122332c443048e 0x1b0e123868b9b62) (w 0x156c2ce8c7b10ad 0x1c922cec7630a86 0x305c21f84b30a3e 0x24f2362c6490ef2))) (q (q (w 0x338a364c8ef0d1e 0x2bbc63546cb8eb6 0x1bc658788ec8ddb 0x1bee468869511c5) (w 0x1b12387c9a10519 0x1d6c5698c0d0e9a 0x19d432d46c58d9a 0x2d3c31586328e93)) (q (w 0x25e44cc84d50c22 0x1bb4319c75b0ece 0x1bfc72747738e92 0x1bb43088b010eeb) (w 0x24f23a4c7730e92 0x19b23b9c9410d0e 0x305c4dd47858dfe 0x1b3456983c31602)))) (q (q (q (w 0x19d46cf86951296 0x1a3c46447938eee 0x241c34a88e68f3b 0x1d243c988f28fcb) (w 0x19241e786c28e93 0x18b436682490c96 0x320447a88f10eb6 0x1a2c32442498cea)) (q (w 0x18b41be86cd0482 0x1a544a5468b8eb6 0x9040c546c391e6 0x295c38747938886) (w 0x286a3f4c369013e 0x26b456985b50e9a 0x196a3f5c75b0d9a 0x257c3ba47ed8d42))) (q (q (w 0x1b123bacb0107a6 0x14cc59b46c58d4e 0x245c36289128fdf 0x1a0c3a446c5921a) (w 0x24523a4c00504c6 0x19e43f6c90d0fda 0x6c2362c6c5000a 0x1b1448b41b186c6)) (q (w 0x25543198b1e8d8b 0x1436287050c67 0x19e43f68b1e8d8b 0x25523f6c0050c62) (w 0x268448989bd0eea 0x19d458087ed11d2 0x1b141e18749000a 0x251c33e89448787))))))) (q (q (q (q (q (q (w 0xf0e3e083c28d8b 0x1a2c38e86f51601 0xc9c48989150d9a 0x9243408675122e) (w 0x1a643c18bd50d1a 0x141e1847f0d26 0x295c3c242499216 0x28421e1c767053e)) (q (w 0x1534259868b887e 0xf0c007833b0eb2 0x1ddc3b385a51972 0xe4604583908e93) (w 0x1e1617482dd0e39 0x192a3f6c1f711b9 0x12323f8ce4d0566 0x13bc38d47f3915a))) (q (q (w 0x174c58a86f90966 0x235450b83c90bb6 0x1a6c64a43c98d9a 0x1fd63818a7689df) (w 0x1e7a1c1c77b0705 0x1e923bdc6d90bb6 0xe0e50b87a30706 0x1a5a3fac62b0fe9)) (q (w 0xbec15547f780da 0xe0e2ec83828ff3 0x13623fdc6e71ce9 0x10fc2ed852b015e) (w 0x8941a445db8db2 0x1ffe2d6819c8ffb 0x41e08385af0a9d 0x2a922a7c4d71c55)))) (q (q (q (w 0x18046e245af8b0e 0x130635384c09007 0x3652403c7bf17fd 0x1a2421948098f86) (w 0x202e3e48d928867 0x692408c58b130d 0xd8c0d641a586ce 0xdf63ad837c835b)) (q (w 0x1fba332c75f0cc9 0x1d6c3bd47ef8f92 0x205e1538be08ef7 0x29a348c6911cc1) (w 0xd8c07c40a786c6 0x10060a1840081f3 0x145a06ac36901a9 0x1f0c2544517812e))) (q (q (w 0x196e3e2865a8953 0xe0a3f4c6a50fd1 0x1f1c15d43838eb6 0x1e1b180068577) (w 0xf62321c7c10c85 0xf6c00d43d98e76 0x13161b484c48037 0xd82062c7bd0189)) (q (w 0x5bc18743618f92 0xc3e59d8dc882df 0x20663ae83db1369 0x38620adc04302b5) (w 0xed4714481f842a 0x13163e084c49047 0x622062c3db0189 0x10d46d241898d0e))))) (q (q (q (q (w 0x20c621a855c905f 0x20d64038dbb1969 0x7fc41cc07702c9 0x1e846c4842c9077) (w 0x20fe157870c907b 0x36c438d86f51415 0x192412384490a5a 0x1d7434d862d09de)) (q (w 0x266237ac6cd0f92 0x17e46a84841970e 0x1b34152847c908b 0xa9635589c30a66) (w 0x211e0fe82031171 0x1eda425c2e505fd 0x1c742ef82df0b4e 0x317c36686a7031a))) (q (q (w 0x2b4c50586f91a2e 0x5f20c6c7bd0eee 0x48446a4851811a 0x236409088fc90af) (w 0x1fd41c283f690b7 0xbec415429d853a 0x2254476485f860a 0x23c433c88f290c3)) (q (w 0x1a0c49f48639b3e 0x1e7445d486591de 0x19f434188f48f3b 0x218434688f090cf) (w 0x323c378486d912a 0x1a6447846f1961e 0x131c224486f8d1a 0x1be438d44938926)))) (q (q (q (w 0x63456985331416 0x63636687770f7a 0x5262f381491a89 0x21c64748695122d) (w 0x3b40fe81571b9d 0x156c2ce8613003e 0x1cfc6aa85b50ab2 0x12c0d38d4505ca)) (q (w 0x150c2b48567089e 0x195412486750ec6 0x1bcc6b5886f10c2 0x1ddc3de8cbd0bce) (w 0x1ee20abc00510c6 0x38240ab86c9100e 0x1ef43798cbd0ece 0x218443186750eee))) (q (q (w 0x2a4a0abc00510de 0x1d6c00286750fe2 0x1ef40ab862d0d9a 0x317c3a28302834f) (w 0x156450585b50f0a 0x18b4324842f0fd6 0x69c3de86cd0eb6 0x55c00286750a86)) (q (w 0x12c25b8c868b3b 0x15a42b3860f01da 0x7c21780bd0bce 0x32d42da855b0ab2) (w 0x1674640886508fe 0x18c400287630a86 0x1bdc25940bd82ae 0x1c6c2cec5cf0baa)))))) (q (q (q (q (q (w 0x19d46408533196a 0x1bd23a2c7c90d9a 0x19d43a281a7031a 0x21c405e8157000a) (w 0x28bc1e140bd800a 0x52465e4157839e 0x150c3bb87bd0de6 0x5263b180050cea)) (q (w 0x120c00f84db1bdd 0x156c2ac860501da 0x30446aa85b50b4e 0x15a42b3844f0096) (w 0x1ef46b58cbd0bce 0x5243a3874d0e7e 0x2f400285430ac6 0x3552025c7630caa))) (q (q (w 0x3514608873f1b76 0x201c2f38567089e 0x35ac3798cbd0ece 0x150c02587c90eee) (w 0x2f400286750ec6 0x37cc26e8e3a8097 0x324c5be85671bfe 0x19e449f85ef03e6)) (q (w 0x143b185430d1a 0x3b6124804b1226 0x5264898df70009 0x16d465a41a78096) (w 0x69c0e7c5430ab2 0x32d41e489988907 0x10bc32487470f7a 0x1433a8a850906)))) (q (q (q (w 0x69c366875b07f2 0x1c921e4c9110492 0x120e20582f11482 0x16d41cb88d303fa) (w 0x24043de8999018a 0x9243c183c9019a 0x1d6c31880050cea 0x2f438281a70d9a)) (q (w 0x1d6c3bb8dac818b 0xa92066c7c90d9a 0x26a416b809f09d2 0x33409081e310b6) (w 0x32d42e785d50bb2 0x150c2b189150d02 0x12c0d380bd000a 0x33606287c90c0e))) (q (q (w 0xc541c1859d0c11 0x23f429987ef0e36 0x1f2406689050d02 0x69c366804b018a) (w 0x9241fc80050cea 0x10bc0e7404b817a 0x3b4025823f05b2 0x19e449740c5817a)) (q (w 0x1a044a240cd8d1a 0x12ca066c0cd125a 0x17543a68ad306c2 0x8fc2f6837d0b9e) (w 0x12c06287c9034e 0x2c7c002404b817a 0x1b12076c04b018b 0x1a1c47141a7964e))))) (q (q (q (q (w 0x19f448241cf91be 0x1e4c3a441fd920e 0x12c48b8693121a 0x2f431682cd0eb6) (w 0x2554002867501da 0x24ba025c04b000a 0x18da05ec9310cfa 0x10412b40ed8456)) (q (w 0xa963ba89788493 0x2e8a16cc7e116a9 0x1fe420443618732 0x1a3c43c4383880a) (w 0xb7e16f829e8793 0x20a2274c8170c81 0xd2a1cdc39b0756 0xa8c20543ab865e))) (q (q (w 0x9d22b4c3a506a2 0x64c259459d9cee 0x12b425786048b4f 0xc401580e08bdb) (w 0x131c27884b28c13 0x1b163ad84ee8c6f 0x1bd61b4809f13e1 0xd62076c10b01d9)) (q (w 0x360a3a2c3630472 0x23523a4c3d312be 0x22ca3c2c90b074e 0xa6c1fb47e18a26) (w 0x17e465e47eb8532 0x1fc628f84a08fdf 0x186a05ecd530179 0x17fc25247f98a3a)))) (q (q (q (w 0x22e40fd88a0894b 0xa5e14b8842902f 0x1c3208cc0710231 0x18b435a484395ee) (w 0x88c42dc6510c9a 0x1c4c13a842f0d6e 0x11fc185807915d6 0x21be178840a90c3)) (q (w 0x1912439c3a70809 0x120a43ac0170032 0x32d456985b5072e 0x2432241c7770d9a) (w 0x233243bc9170d26 0x238a43cc8cb0cfa 0x248a43dc8e10cfa 0x59243ec9250cfa))) (q (q (w 0x1a1c490460b8c16 0x14a42594881924a 0x7dc439451f8a3e 0x22261088e9490e7) (w 0xa2244ace591705 0x10d4612489985c6 0x16a42ee48a38d12 0x17f42c3857a8bbb)) (q (w 0x229e1088620914b 0x1e42468c1ed02bd 0x1f3c66d48e58b82 0x23b63a0857a91cf) (w 0x156a477cc31001d 0x1adc62a48f193fa 0x23d625f86c691e7 0x97a102c2050c29)))))))) (q (q (q (q (q (q (w 0x23ee336866b00be 0x30da480c2e5158d 0x6d40cb49038f7e 0x102a482c1010712) (w 0x12c4874907872e 0x24b42d78c36925b 0x173c30d85330962 0x15f4006847a9263)) (q (w 0xe261c48905032e 0x39724a8c05d08f5 0xe261c487a30e76 0x8342a48d05197a) (w 0x186c30f82170a7e 0x12bc2e787790962 0xe9c5a649579262 0x2f4449c49598242))) (q (q (w 0x1adc1bd8937197a 0x256447f875d0f3e 0x236c49b868d086a 0xdec4ab891d1252) (w 0x33b410682170a7e 0x186c3bc84af0962 0x24c402585cf0c3e 0x1cec6098d2a842f)) (q (w 0x152468281b50f46 0x173c3bc81930c3e 0x24a441c88ae836b 0x12c46288ff023a) (w 0x77c10e89c5036a 0x1de410b89310c3e 0x6d62e7861b0a72 0xe243b58c4d0af5)))) (q (q (q (w 0x1524682868d086a 0x12c446188c51192 0x24c4025861b09fe 0x6d4109877906f6) (w 0x87610b85cf0c3e 0x34ac02e810102a1 0x152468283890ed6 0x187c10987790962)) (q (w 0x1a3453848ff8b9e 0x22bc49b892900ee 0x14e40da821d11fe 0x186c27f877906f6) (w 0x24c410b804b0b9e 0xa6c3ad86de836b 0x24140cb87a30f4a 0xe243b58d2b0202))) (q (q (w 0x84449685491a0a 0x12c449881b50a7e 0x187c30d8779095e 0x307424741978b9e) (w 0x4f45b441b582c6 0xcc406b42178956 0x7a445540d78e6e 0xf4c3d2421d83d6)) (q (w 0x119c2bd43898daa 0x1b7e2fd87f887a7 0xf4a3bcc43517a1 0x2b6a1e9c5fb0b0e) (w 0x390a3fcc44f0dca 0x1d4c339407580ea 0x15ea47fc76b0af6 0x1da46d549058ea6))))) (q (q (q (q (w 0x17ec31184f11263 0x162410c87cd0966 0x86467f85cf0baa 0x65a3e6c7cd0b12) (w 0x1cec47649578bee 0x22963b488a491db 0x35124b6c00902a1 0x20924b7c6fd08e6)) (q (w 0x3b5a4b9cca716c2 0x2efa4bac7690bfa 0x31440af8165007e 0x3bd402f82fe92f3) (w 0x1ff61d987fc930f 0x2cea4c6c6b70f29 0x15842ad803f0032 0x19824cbc15f02ca))) (q (q (w 0x2fc40b180410086 0x1d2c3ab857a933f 0x2696002891c9347 0x70a430c51110c1) (w 0x1dbc21b49a99552 0x23cc32649ab8ee2 0xd441a582230e62 0x180425948f38752)) (q (w 0x23ba4d9c603135f 0x1dac68a858b19ca 0xea420148ef88da 0x1b1636686c49377) (w 0x24c24dec5890c45 0x114c24549318bfa 0x27064d889bf9896 0x270e3bb87bd15a5)))) (q (q (q (w 0x3aea4e2c5d719ed 0x151c2ad49d98226 0x183c0e8861693df 0x27c6532855a83a3) (w 0x26f24f9c5f10c1d 0x289a4dec7c70bfa 0x1af44ae49f5823a 0x137c4cb49fd8862)) (q (w 0x197c621865c9407 0x1cc43c4834a940f 0x283e2e08a5c8f13 0x2a72508c11713e1) (w 0x297a50dc5cb14ca 0x18fa514c6b9086a 0x171c4fe4a2f93be 0x43c08d87de93fb))) (q (q (w 0x293603d8e44947f 0x109e21389cd0859 0x183a537c1ed12d1 0x1ae41e44a718b82) (w 0x2a0e2fd805c8793 0x25fa542c5f700b9 0x55c6a2497f8432 0x1a8c3a6877d0efe)) (q (w 0x55e3e18cbd0de6 0x28f20cbc7bf032d 0x172c6104a878e5e 0x18a47598c409523) (w 0xd3e53d834e9527 0x102a53dca7b165d 0x156254fc30703de 0x194c1ee49899312)))))) (q (q (q (q (q (w 0x13cc06f43dd86b6 0x2a96107865381d2 0x2afa555c3091375 0x13ec2be4ab18e62) (w 0x11cc55144fb89ee 0xa9c2054aa38ed6 0x4040dc42a7855e 0x16a40ce4ab981f6)) (q (w 0xedc35f8794833b 0x2af634c8e70876f 0x185c30984df0a31 0x6ec1f081c28a33) (w 0x7ee0fd8d708377 0x15741cb8733145d 0x17dc69543e19cfa 0xd8c19382868bef))) (q (q (w 0x128c2938a08945f 0x343a28ac4430a2a 0x1f0c5e74527879e 0x2afe78b84089413) (w 0x2b0e2e082690c2d 0x16022d0c6d70b41 0x13242594ac7829a 0x12bc2eb80b095af)) (q (w 0x2b6e096817c8163 0x3a177c2ef0185 0x284a56ec14f029a 0x13e604a852109f2) (w 0x1c8c16082ed053d 0x2a2a160c3850e4a 0x2cc42d14107820e 0x2a1c3c64a8b8416)))) (q (q (q (w 0x1c9437986b2950f 0x2bae6ed86128d67 0xac2577c52918d1 0x344423d4af38d9e) (w 0x13f41774af5989e 0x1cc03587d885df 0x2bee0f3861695ef 0x11e677a898708f1)) (q (w 0x185a580c7c51979 0x313c2594b0f83e6 0x2c664b58966962f 0x3ac2276c4f109da) (w 0x2d4c3254b278a1a 0x2cde00f8a0c9663 0x18ae3b486110c55 0x18663e087690c31))) (q (q (w 0x2cde2ac8b370ab5 0x197259fc7c10c55 0x1504399857b089e 0x2d46044849a9693) (w 0x240a5a9cbe3093d 0x2e2425949038bfa 0x2d9e2f38c3696bf 0x339a5b4c7691769)) (q (w 0x38325b7c5370d5a 0x180c5b4432b8656 0x10c45394b698dee 0x17162e28a8894e7) (w 0x21164b0884512fd 0x19125b9c769180d 0x1df461a46458552 0x2e163e28be89703))))) (q (q (w 0x399c20583ef1cbd 0x27fa5c3c20317ea 0x1ddc3da8d5505da 0x2e76108861c9717) (w 0x30a5d4c50116b5 0x15cc3dd42eb85d6 0x4b4058456f8ade 0xb322b9c20d0016)) (w 0x11225d5c62d0d3e 0x5d7c03109a6 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,852055),(3,8892330548760904376489),(9,8412530502476195242009),(13,5132043907440438895658787904135316),(17,8389353532),(18,141300197097568),(26,73753035317191153793925269),(35,68726724984861),(37,2072663),(44,13825794191),(46,9076798002144061571207),(58,22541666271249),(63,1085493417432424617),(66,563012082741321801),(72,7969916788280344584325),(82,68725986951200),(83,8449514115399096279176),(88,68009641239055373968752773),(92,727944410248868926824579923974),(93,55617081744409742328144007),(94,131956832010345),(98,16107995223),(99,45944494316609227370790936),(100,1085497817693692095),(101,1076457625304760400),(102,126459139653737),(103,468426593351049284),(104,55617266090229096470249509),(105,8449478080004806123673),(106,1153027618821611673),(107,30225802091757461666168838),(108,3320765254175459262470),(109,8892344063958235553945),(110,224851805773830),(118,633901772789443812001715757097),(119,106115691421877),(123,9445818460806795624557),(124,1153027619627016352),(126,10134151238),(127,1013428677843787923),(129,69823915520285844989608071),(130,12081062043),(131,9076897086833354563739),(132,968373436022988947),(136,77380144799411771899764896),(140,238713322386694149),(149,815233455163998236),(159,9445872498503692230835),(163,12080840725),(164,15436906583),(171,1085494518890610857),(172,3579087227947159961604),(173,3689691127350883926025),(183,4706016739187171406784137876136018),(184,68009493773195772754575508),(186,1013416031379857565),(195,2662693),(196,55617266090229096805867612),(197,9003051565391419875492),(198,9335137996365947805877),(200,75564874335441879278264467),(201,9224371956933029240979),(203,1139534415682822360),(206,121508518387858),(207,1783494177419018308),(208,10470227989),(209,7121289988698641997972),(210,8301940156211544694937),(211,131956832239721),(212,623994324093648022934819766405),(213,1112492474403037332),(214,1139516820744904852),(215,4612109407376003186714),(216,1139543209829376169),(217,8781695141208057897161),(218,40878264097695863098152565067800059912),(221,5111711971772587458231506138464396),(222,1040457421158785193),(228,1153058959735447742),(231,1080989265364328476),(232,53332488618047),(233,1139516820946231456),(234,5111761501465224958596606862622853),(236,10200981525),(241,98966516727829),(253,563003284634443793),(254,1080990366486569012),(256,508960090381033489),(258,436900846270685201),(259,105015239254048),(267,3320765255821773955076),(270,105562780213273),(275,59243416400319521383055493),(279,1008892088639291413),(280,454892702778163205),(283,563009333223759925),(292,1324114368627269641),(295,68009493705636830541693076),(297,1126035159524434015),(298,2140029502325107515398),(306,77380144799411770624311449),(307,9445859000900963131591),(308,8389271629),(328,1013416031178530973),(329,4169459613796873543697),(330,67623992074276),(331,175375997321260),(334,5192923330552499410338150211813532),(338,1139544861647274177),(339,59927746158624),(341,1819489987679658030),(344,9003096605238333579460),(349,8301904131263621701780),(352,77380144830929270763659440),(358,9335097462319832473769),(361,563000534983155748),(362,4169450606598088564777),(363,8892344063958369771673),(364,34155733477832071730741252),(365,468430992873914404),(367,105015844151468),(371,8449622213886123122823),(373,113262516625542),(375,16040190086),(378,139103053660317),(380,4362461201),(383,132506655170726),(384,869283249036984348),(385,74357830281905344559308966),(391,309515235844869823108145528836),(393,436899746289295377),(395,106115355779217),(405,77380144655278989489971345),(409,53332488675393),(410,8818052631170562662417),(414,900799097895395409),(416,68009493759684974342250644),(418,1013398437112578076),(422,722987208486467894123423760388),(423,4612100382582011887636),(427,846777897163456660),(432,14905261979071758606377),(442,10773389486384832880644),(443,108310284697660),(444,1013398437112283152),(445,9335178533710396661980),(446,9335137994716478775460),(447,9334881263145278742681),(448,906206264896267624863316426793),(449,14905478154053499658272),(452,9445872508950931841197),(456,69823878770930478168055943),(457,1153056759436763291),(461,1819489987679600669),(463,58337681405931764137042065),(465,92919001399433),(469,32989308690452),(475,563012082002665501),(476,604184865318429931882050519172),(477,6789217066326187810969),(481,8560329705972452130985),(484,4612194980714175078420),(489,9076811512392852299977),(492,74659729681887830950191268),(494,40546159962453105763689113651246317716),(495,1787942797505085444),(496,5192923322689463487422480798392340),(497,1135012671898681500),(498,5111763976437244051550882002862228),(499,1135011022027219100),(500,9445746397715198877729),(512,3209967671400791711748),(515,860223266982592544),(531,77378373745327715944538272),(537,508962288800735305),(539,37783101318059662709833774),(552,534850852282842395259876475014),(555,508966138500735024),(556,5111771407403501709985382984646788),(562,1139542110183596189),(572,8892371100950370828488),(577,633901773564580930585797074976),(579,7969957318477028204677),(585,114912321380484),(588,72846230253987597116801177),(594,139103724904655),(596,8892362091551220162729),(597,224306412503116),(608,1085493418036633764),(610,9335029888531192684697),(624,633901471333126026384050086060),(628,20605305822063862181305002000046735396),(630,9445732883618252595407),(631,9003096605238333579428),(636,534852666298923245296348700805),(637,1076479072627450006),(650,343044507402265591242496213112121981993093),(651,76171182104311845520310405),(652,831929559901807477600748306448),(653,270245117183557637),(655,132505782591689),(659,8855504620655411175605),(679,130302598054029),(690,126455716831366),(692,292763115857379348),(695,9224444012877531635902),(697,1013422626637553797),(702,999917878962077846),(705,4612104896077579534380),(712,454917993693224980),(715,33853944789819433645621292),(717,2398360480549229871108),(718,257511175171498902040569094152),(719,508942496047505425),(720,77380144830927622167199917),(721,77378373727307819205763225),(722,1040457421494231175),(723,75566055071188231870718099),(727,1040455223679312073),(729,1013430877135978650),(738,68725987008541),(742,4169450606599229415441),(749,9335083938325132976273),(750,1135030266232406171),(752,138553499295900),(754,53332622712861),(756,1139544861244244125),(758,123160269340877),(761,1085491219885859022),(762,132506252427473),(763,9076811514592278274198),(772,7674732831760427630725),(773,2213847997219260760069),(774,4353927054535982366771),(776,139103590424767),(780,9335178527112857051329),(789,9445872502353526644929),(793,9445872508399364046953),(794,123314270978376401320255520),(795,131406270963909),(801,9335151485721332916377),(802,3984965149812410785837),(806,1062977070777794724),(809,7637744768020833730696),(811,1080995317645164711),(812,574473094674898860917516206212),(813,1139543212447031489),(818,8560320698774204096645),(819,5071206587893929989214439466221718),(820,75566940564452161588019367),(824,1071984270166769830),(827,4612194981816908029993),(831,4353940564784773193801),(837,76473561146694288360972489),(840,463926291855745065),(843,4169401049959085973512),(857,5192893617875788793934959477129384),(864,8389435469),(865,1080990365681262694),(866,1139543212379906212),(868,1026943871617933408),(869,9335137996365948010660),(878,73752924623204367514050724),(879,77379554481080116186833097),(886,131956697530473),(888,131954818482281),(890,8892235973167320187033),(893,1080956280015495196),(903,70124818818631641123307656),(930,73751596286481079238762665),(932,1139545961829769405),(946,1139510219044061212),(953,1080989269927731296),(954,139103724642493),(956,486445941273698377),(957,9445872513899338244253),(960,74357940935341590908985522),(962,105563585749045),(964,563017579627978772),(969,9003051565391755419781),(974,1026913084218613784),(978,1153060608667254972),(980,32989308690457),(987,140753462083774),(988,123710025089228),(998,1139534415212847257),(1001,213856219611140),(1002,53332622442525),(1003,216055242866692),(1004,218254266122244),(1005,50581091942420),(1006,213858904293420),(1007,222652312633348),(1008,8412363878087015538769),(1009,486445941139333188),(1010,1080962877890568244),(1012,69822882543159460287029401),(1013,12886466733),(1014,8264843959344669401113),(1015,9445858998152788189403),(1016,72846340893922941464002696),(1017,495221960208428173594758512681),(1018,77380587615855029379383470),(1019,4169401049959085973511),(1020,4990067044145435728508737131765831),(1021,34156250045217882449068076),(1022,562979093835259945),(1023,122608030015634),(1024,3252503),(1025,120410953269398),(1026,3318043),(1027,1139545961830031567),(1028,1085491219684073617),(1029,9335137996365679403184),(1031,3252517),(1032,8191322753158112985223),(1034,3350821),(1035,5756068777312087449624),(1036,1139511872942481555),(1037,3252519),(1039,58337533764408135539343493),(1040,120959232081972),(1041,8389042205),(1042,217707194990636),(1043,213861052039244),(1044,222105241501740),(1045,224854020571180),(1046,4353900032388126400519),(1047,77380586962746211454853161),(1048,55530840727572),(1049,216060075294796),(1050,1139545961830064353),(1052,328780366661976081),(1053,328798508603834385),(1054,348491185633614272747026863485177120096416),(1055,4169459613796068098093),(1056,9445872513900344877244),(1057,619044376771806551929703432240),(1058,68010194893603356663873689),(1059,702645111263600673),(1060,3252549),(1061,1085494519158792367),(1062,3318085),(1064,65287897906426778783719557),(1065,3252551),(1066,3318087),(1067,10469416981),(1068,222657145061452),(1069,604187283428337088971148689572),(1070,217709342736460),(1071,1842034374364053553),(1072,4949502223727066353885304951480337),(1073,126459139391593),(1074,1035951070872674400),(1075,131952670482535),(1076,1139543211641372853),(1077,3318097),(1078,125357748715625),(1079,97311141625888),(1080,16107503721),(1081,292768064196550681),(1082,486445941138726917),(1083,16107765865),(1084,1080990364607520792),(1085,1080990364875956252),(1086,1080990367291875392),(1087,604183958513249628683049336892),(1088,1080989267780247616),(1090,3837377668281373466665),(1092,68010268698602296885616785),(1095,1134992872366907445),(1098,2515276312909971273525938507595804),(1099,18135842856281024290144260),(1100,72241877799447149084442760),(1101,15101321420),(1102,8449437547607555735699),(1103,292763116058705949),(1105,563012082607071305),(1106,1013428127752855750),(1107,77379554490089513994657937),(1110,900803498021822473),(1128,53327991848980),(1138,68727664812092),(1139,72846082666534654589804701),(1142,1103503968993730758),(1143,574474001627545014367587459225),(1144,50581561843732),(1145,70126147029208501911461908),(1146,13429734148748914237484),(1149,74357719601440902301991080),(1151,71939609662750368669941926),(1152,9445602261634188107936),(1153,9335133491666540486862),(1154,9076820523440800456902),(1155,103908211294240),(1174,2072790),(1176,139104194666711),(1192,4990042282019735149658621567631559),(1193,463924093772251215),(1194,16108011625),(1195,9445872500154771898583),(1196,37387757854749),(1197,6383316631413488566420),(1198,68726725247044),(1199,12953575596),(1200,8302025743848535761056),(1201,108313439240333),(1202,7969862734086948462728),(1203,972895731106570438),(1204,29139205824534),(1205,140753462083795),(1206,83573018345605),(1207,1044962122311327951),(1208,1013428677844287638),(1209,14610384306913283522592),(1210,139103322169534),(1211,4353927054535982620742),(1212,3726656676938148683796),(1213,3579019672854781493273),(1214,139102986444981),(1215,8302034753247350628505),(1216,8523301086745796616327),(1217,508967237945262128),(1218,977365238222078024),(1219,132506655170695),(1220,3837377681476385538084),(1221,106115288473640),(1222,130300517253180),(1223,101709120864280),(1224,74357498236005668642955430),(1225,8523364151435908554902),(1226,833265441161150488),(1227,3394552232117081939988),(1228,1153060609204256956),(1229,9445746396616225120464),(1230,1139544861244620988),(1231,292185285143143921859485179911),(1232,106115355779241),(1233,999917878962077875),(1234,117660629925952),(1235,77380144799410671112683673),(1236,66498041305731363125756044),(1237,4612240023311276949550),(1238,9445872508951536042172),(1239,122609976590540),(1240,3320765255823988736044),(1241,14967038156),(1242,9002857885867424587923),(1243,77380144655278989490192553),(1244,968384434159108228),(1245,562985691710398512),(1246,8302003221451345494169),(1247,35667149065323535231688772),(1248,160630559239959011288517727628545719910444),(1249,139104396026044),(1250,68010268680581851062206621),(1251,105007722922016),(1252,101715093651496),(1253,8560262140434176327816),(1254,105015844151461),(1255,9445872508950931939516),(1256,9445872508949925167261),(1257,5839028244),(1258,1080989265095893016),(1259,563003282486984729),(1260,218256615055366),(1261,72846340790327503502999688),(1262,725165861937872960),(1263,1153060607593250925),(1264,9335052421375286984858),(1265,77380587521269540660576461),(1266,4563820564),(1267,8560158544446727987336),(1268,9445872513899069612189),(1269,77379554463061318557016224),(1270,9335097462319832735908),(1271,6174179347),(1272,68725651243028),(1273,53332488618063),(1274,454903698095939609),(1275,65289410679057909309161617),(1276,508942496047562769),(1277,65288783381671362859958405),(1278,68727060668489),(1279,1153060609338491102),(1280,463926291520200745),(1281,28715382781590358863323156),(1282,31131979875570177766735876),(1283,6612357717889013334045957464637512),(1284,8892375605650248040624),(1285,139100905971886),(1286,30226466255621554296102916),(1287,68726725287956),(1288,563000534982959129),(1289,7674552683927042113669),(1290,76473634987712128386293907),(1291,139100905914525),(1292,486445941139406916),(1293,68723503505428),(1294,3837377660034230853670),(1295,6644334612),(1296,76473634987712128990462130),(1297,50583038238749),(1298,53331817308189),(1299,454903698095939604),(1300,4612194982366664007740),(1301,9445602264932790042685),(1302,131956697178221),(1303,72846340790325854235574436),(1304,9445818464106941382829),(1305,633901471333153050184327495884),(1306,16845750444),(1307,562985691106377760),(1308,563017031214440493),(1309,508960090515251217),(1310,55531511889993),(1311,222652782518278),(1312,114905475416096),(1313,130300517498972),(1314,633901471333153050184327233708),(1315,1139544860908855453),(1316,138001393885276),(1317,74357940935341591244529842),(1318,328791912607850518),(1319,563000535318700052),(1320,15302459461),(1321,563017029805252677),(1322,9999974468),(1323,1040433780048076967),(1324,1126035162746568767),(1325,563000535318700057),(1326,68726725246996),(1327,4612172464368527114300),(1328,106115557138606),(1329,103915996954781),(1330,68725651431484),(1331,68725651308604),(1332,73753035317191154129543332),(1333,37386952409108),(1334,29140413874201),(1335,53329870921750),(1336,68725987065936),(1337,53331817504841),(1338,122602056810528),(1339,1153060609338491070),(1340,10469777501),(1341,4612140932571314167849),(1342,563000534983155732),(1343,972895731106103391),(1344,1134992876326625373),(1345,74357239914028594649227399),(1346,74357239927539943622721671),(1347,563009333827960905),(1348,53332488675357),(1349,9445602261634255134873),(1350,563017031214342189),(1351,68009493773195773224362132),(1352,6789217039383924383773),(1353,35667149065325183559393312),(1354,9445818464106941358256),(1355,77378373754333815486283921),(1356,10469187605),(1357,9445602263833815285905),(1358,68724979900436),(1359,35738154770449),(1360,8523413684433733386406),(1361,8523409190731657134287),(1362,62569032400989367489888392),(1363,68009198656824039009681556),(1364,106115557081245),(1365,4612194960923569856553),(1366,75869098218849482701185192),(1367,77379554359465331444269213),(1368,563012082606768179),(1369,5192920848324896149784143588851868),(1370,7969822193993922060423),(1371,1085473625417883808),(1372,6936696433976968110220),(1373,77380144799408473029337248),(1374,328789163828871193),(1375,1783461189788205088),(1376,9076870067985173766183),(1377,68725986926624),(1378,4169432575156343152648),(1379,74356907868128918665109651),(1380,846777897163235461),(1381,846777897162416149),(1382,126457259827241),(1383,105014636109975),(1384,68725315444756),(1385,9445872513900143747260),(1386,9445818463007362384041),(1387,121510666313934),(1388,6308945942),(1389,65287897924442826694787205),(1390,118207768879236),(1391,1022420481855627428),(1392,1044962122311188646),(1393,1022418282630906004),(1394,9445859000898815402159),(1395,77380144857962415681773744),(1396,1013428677844189334),(1397,702640713217327196),(1398,508966136420106257),(1399,77380144830940816575373488),(1400,8449437547608159715461),(1401,9003096602489420095684),(1402,609136020754375712235035672776),(1403,1787969185918369801),(1404,1080943079768596521),(1405,53332488618013),(1406,1108018015457779889),(1407,85772108734599),(1408,1126032413497737409),(1409,68724980097053),(1410,8855301925678172479529),(1411,138548934615101),(1412,9445840983753674440876),(1413,9298059818841827450941),(1414,309519165997544756919897989124),(1415,53332488618049),(1416,53332488675353),(1417,9261364533069014925476),(1418,9445872511699845120186),(1419,972895730838110406),(1420,77380034105433231889916102),(1421,508960088569397265),(1422,1080989266974941236),(1423,16107995241),(1424,131956697792617),(1425,15302459497),(1426,1135039062794535017),(1427,4169401060404647960605),(1428,1085491220020134095),(1429,77380144826437215941165225),(1430,4169432557562009690129),(1431,454896551270432809),(1432,4949492321115697447272464794386473),(1433,7047444454062500708488),(1434,9002857885867424759941),(1435,30226540096644343600349256),(1436,4612172464368527310884),(1437,373841655125557252),(1438,454914144798482457),(1439,1139536614236217537),(1440,62128917159968),(1441,56826302738915410263638084),(1442,1080994217999442085),(1443,4612194982366664204324),(1444,4990022473165680523759985718255699),(1445,9076766473646993752159),(1446,37387422310420),(1447,1153060609338359998),(1448,65289669010057028514816135),(1449,574469467639158558605595181190),(1450,1837530776884428881),(1451,218255809839129),(1452,53332488708128),(1453,53331683303456),(1454,508942496047636512),(1455,8043753311868471050441),(1456,68725651284027),(1457,106113676836880),(1458,15053052124237241376800),(1459,77380587588827933050519647),(1460,139104395911375),(1461,224852275568648),(1462,6510305348),(1463,9445818464104860688529),(1464,1153060607727689918),(1465,1085489570416959660),(1466,68725987065888),(1467,2147688467),(1468,3837283095438648746009),(1469,68725651243067),(1470,6510305312),(1471,1080994217999442092),(1472,77380329334410901586665678),(1473,37478951172067865758367772),(1474,1085494518689046718),(1475,309514329593235979306726195225),(1476,972895731106570441),(1477,9445872511701321760988),(1478,62871559003799854209179781),(1479,14831730708),(1480,68725651234845),(1481,1126030763626258622),(1482,1139544861982597308),(1483,68725651152941),(1484,77379554494593114159284384),(1485,33852284393686771224117264),(1486,68010268698602297355378833),(1487,33853944789827131569438764),(1488,22542136057861),(1489,1819489987478298665),(1490,1108016365452378302),(1491,33853243727977340482420752),(1492,53331616145440),(1493,1139537714687090857),(1494,3726535066004918345748),(1495,13423386765),(1500,1139543211775811774),(1502,76171551048213166906933438),(1504,68726456885325),(1505,29319329160035716781408288),(1507,35667149065323536439697440),(1508,436900846203305999),(1511,9445818460808339390640),(1512,486445941273698372),(1514,141295566585920),(1521,108312969494662),(1522,968373434009387072),(1525,37782769240639187515318308),(1526,1153054010859184318),(1527,1085494518957662409),(1529,328785314934104084),(1530,68723839295520),(1533,60480052568102),(1534,68724979900441),(1537,1008928926910218396),(1538,6174761028),(1539,1108018014384038060),(1540,9445818460256838688944),(1541,1085494517548261569),(1543,53332488609824),(1546,7342259045035504115737),(1547,132504104681649),(1548,9261364504478491115668),(1549,995384038536683655),(1551,16912228445),(1552,6789217039383924539465),(1553,4612194982366664163396),(1554,4612194982366664204356),(1556,981902929958609095),(1557,563012080190726176),(1558,70126110225834137407783044),(1559,74357498236005667501834374),(1560,8560262142083443769477),(1561,70126110225837986101665990),(1562,77380476935390587122335950),(1563,77380587588827933520355534),(1564,8523395679932774531204),(1565,9298244508218461790415),(1567,3837359659931050475552),(1570,277331515718200808123054522372),(1571,2271899776764091360994267796906045),(1572,574473697957081921931403395206),(1575,120411020517574),(1576,55531511422981),(1577,4990022465304342219277384483831846),(1578,563017030878896181),(1579,1076486768202145926),(1580,905307647540011140),(1581,65289410679069454651039877),(1582,1004367593928802374),(1583,9445872513900143747292),(1584,4612194982366663966780),(1585,132506654875825),(1586,468429891483254792),(1587,436899746759057433),(1590,9335160519309470924981),(1591,1139545961628442814),(1592,508960090515644448),(1593,65288783381671362860032133),(1595,9445818460806728720560),(1598,9445602263833815384224),(1599,74357498236005667703169159),(1600,126457260343401),(1601,7969822190145161560199),(1602,77681453790995008613195909),(1605,53332488675408),(1606,73753367372096930460377261),(1608,86321931657350),(1610,9003074085041173471396),(1611,10219933115482406223945),(1612,99516339626118),(1613,37480832969667857997201445),(1614,161084493905996),(1615,77380144848956865694474416),(1616,563005483657699353),(1618,55531511816212),(1619,563000535318634528),(1621,77380144799411771564171424),(1622,633883637721715640168799756436),(1623,1153054010657718447),(1624,62128917299217),(1625,77380144799411771899830473),(1626,139104396026076),(1627,8892344075504718184593),(1628,1044962122311262409),(1629,8449455562006065258644),(1630,1153058959735447774),(1631,35737685082141),(1632,328801260268757000),(1635,64987179224159199817810068),(1636,8449478083853298245780),(1639,1139544861244358813),(1642,9076770979996205965462),(1645,77379554490089513994952861),(1646,1153043564827664539),(1647,8191327264457945718919),(1648,53330676531248),(1653,1130525566757953671),(1655,292768064666312729),(1656,4381478367606713826228097866858628),(1658,1946361878),(1660,138554573168781),(1662,184665178586120209),(1664,77380144857966262831538351),(1666,1139534415481462938),(1667,140751515803838),(1668,1139544861982818492),(1669,65289669010057028514816133),(1670,8781695141207319584934),(1671,1135039063399170237),(1673,4169459613797343305769),(1674,1040449724912705683),(1675,1139543212245295261),(1676,1153060607592603709),(1677,1062977070777794597),(1678,1049465172316979241),(1679,436884902144081949),(1680,9445818460806795878576),(1681,4990042282019735149658621567631494),(1683,68725986967620),(1684,1108005919353659542),(1685,9076798003793396162710),(1686,72846340934460285912645768),(1687,65289410679057909309161607),(1689,9445872506202152755387),(1690,1013428677843796115),(1691,1031423831812808851),(1692,468400752277233669),(1693,53330676514864),(1695,71637415128356456089854150),(1696,1031430430090764457),(1697,5839044630),(1702,727944410248868925175312482310),(1703,68725986852924),(1704,123709689569481),(1708,563000534513369133),(1709,131957436235919),(1712,562985691710201881),(1713,4612194982366664163364),(1714,68725315444761),(1715,1085494519158989001),(1716,9002961468658854166676),(1717,139104396042430),(1718,626473226744648405331644784657),(1721,68725987008532),(1725,8560329705973257404550),(1727,131957302001805),(1731,139100368404508),(1733,436884902009765913),(1735,65289115463598735545761925),(1736,112163609419941),(1739,1139543210634780829),(1740,1153056759436787835),(1741,8301940153461960220805),(1743,126459138875433),(1744,224306882388046),(1747,5192923328738667914020240177209492),(1749,1139545961628704990),(1751,9335047902374241239068),(1752,1153060606586691772),(1753,121509458256037),(1756,1139534415615705294),(1757,139103322218702),(1758,6644531220),(1759,56826302738915410263638089),(1760,98966516703367),(1761,4169432590551519699012),(1765,68727664689229),(1767,15717068780756244143063044),(1768,554661821809682296806736838804),(1770,65289927187903518518485139),(1771,72240106916522971331068040),(1773,85771571437601),(1774,1080973868241920017),(1775,1013428127752831126),(1776,77380144799411770892746909),(1779,68726725025851),(1780,999917878961823879),(1781,999917878961578119),(1782,292763115857453076),(1785,53332622811168),(1788,15436906601),(1789,35667149065323534828748807),(1794,21762140573662811898560516),(1799,6510329885),(1800,454892702778335252),(1802,8744747577974843482260),(1803,67103352950413652806238343),(1805,65289410719601851297374341),(1809,8560329705974398263431),(1815,68725987065921),(1816,68725986967572),(1817,4612194982366663966756),(1819,73753182900152593737392292),(1820,9076870068535266394247),(1822,7969822190145161552008),(1823,53332488618001),(1824,13745237663752),(1827,13221199892),(1829,1153058959534121150),(1831,1139541563112169662),(1832,65287787225962336325009542),(1833,414368553207504933),(1835,105007722922009),(1837,1842007985816510510),(1842,1013431426824650909),(1843,436884902143983641),(1844,161082346160172),(1845,8389492827),(1846,14965989401),(1847,88515048620080),(1852,563003284097769497),(1854,37387422310425),(1855,14160723988),(1856,6789217039383924580425),(1857,68723436593188),(1858,454903698565799961),(1859,8389353540),(1860,68726255476809),(1861,123709890871453),(1867,508942496182009897),(1868,68726725271643),(1870,13221158932),(1871,4501284810151336255514),(1872,53331683287072),(1878,4538430527368699109414),(1881,4353900032388126728239),(1882,35667149065323534828773383),(1883,53330676457501),(1884,65289927296000907107434631),(1891,508963938873499696),(1895,391852204606300167),(1896,3837233542096905895941),(1903,77380144830934769194311856),(1907,123615321566895229081010180),(1914,132506655170758),(1920,139100905013276),(1931,217707664891948)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2076024 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23f446c812f1185 0x1ae43f1883091b3 0x11b45a948fd886a 0xb7a5a9c58b1a2a) (w 0x54215ac385056a 0x17f42bd8ae90a96 0x1cc43fe42df8ed2 0x5042cd47fd9472)) (q (w 0x4f41ef459b827a 0xfbc1f687dc87bf 0x15362a687809473 0x33023c0c75f1919) (w 0x15245104bb180f6 0x91c22286509443 0x7945ae46518ebe 0x1d7c12286dc9767))) (q (q (w 0x28462e58a108dbb 0x286257ccaf91609 0x16ec0d74a19886a 0x14a425141af8a8a) (w 0xb2c25d89b0960b 0x2d8420584050f2a 0x36cc36244bb994e 0x298a362c6cd0562)) (q (w 0x32ec1f2866d04b6 0x1d7c11f803507b2 0xf6635183670c5a 0xf963a6877f0785) (w 0x32da453c539114d 0x151c4184bb58422 0x203440987d3147e 0x2e2a035c06b00e6)))) (q (q (q (w 0x1f4e2ec875b0f7e 0x1b0a409cb57157d 0x17e40cb46c390ce 0x207e14d881e832f) (w 0x1d12345c75b0d15 0x8644de47458796 0x1b7e2c386de90cf 0x2bba4dec5491509)) (q (w 0x152c5634a858d4e 0x2ab639e8aac957f 0x3192276c60309d9 0x2c0584ac78d1a) (w 0xb0615a82c08163 0x632577c6031631 0x1a1c514418d8d4e 0x262621a89889633))) (q (q (w 0x14525a4c7291691 0xa741f14515812e 0xf8e33c899e853b 0x21821f0c11d07c1) (w 0xb84061486184c6 0x1282070c0e901c2 0x2532170c09f0b1a 0x28224cfc9330d02)) (q (w 0x1a0448a4bb78a66 0x5d409c4bbb921a 0x2c7458181ce8273 0x4e428a812d164a) (w 0x27c1b48e3d030a 0x1433a85430096 0x253a09cc2190b1a 0x3f228ac8f70d2a))))) (q (q (q (q (w 0x12544b048f7889e 0x49c74588f702fa 0x16342348471001e 0x2c0c37d86c30432) (w 0x1f9402585150a86 0x35ea234c139000a 0x1bb43168675001a 0x211224ac0050d86)) (q (w 0x2242508d510ba2 0x19d42348495001e 0x2c0c37d82190b1a 0x1f9402585150a86) (w 0x5f2234c139000a 0x2404a812d02a6 0x2c0c37d84690016 0x158c09c87e50a2a))) (q (q (w 0x163400285430096 0x3f40bf41398432 0x113c238800f0252 0x3f600286c30b1a) (w 0x12540078ab515c1 0x1bb4361862d01fa 0x3f62c680050cea 0x38f40d38391001d)) (q (w 0x3f404f8a8f014e 0x86409c83651c36 0x4d207ec0050b1a 0x19ba09ac0fd02ea) (w 0x4d41ee81ab0e7e 0x9744c0870f077e 0x22c05381a708e2 0xd8c0028675001e)))) (q (q (q (w 0xa445fe81ce826b 0x150c02589d5164a 0x19f44a64139800a 0xa1c12d895482eb) (w 0x35043a289a1053e 0xce409c875f047e 0x3f40028675026a 0x29c09c413586c6)) (q (w 0x4d607e8135012e 0x12f40b0815b1a85 0x4e64e985430ab6 0x2832148c04b1231) (w 0x4e456c800309ca 0xe460a181399a86 0x11fc0028b1f0c62 0xa442dd855d097a))) (q (q (w 0x3f445f85430ab6 0x233c08e890887bb 0x3f40a383dc88d3 0x3f60028871026a) (w 0x1209ace9d11e5 0x19d409a43dd90e2 0x1adc68d4135800a 0x10bc2ab823705a6)) (q (w 0x38540dd44958752 0x258c0dd451599f2 0x1bee65c87b88377 0x16943f587030f75) (w 0x1cec39e85a7001e 0x2554002470f8532 0x8ec3878c948e8b 0x6ec3a28b1f0a2e)))))) (q (q (q (q (q (w 0x16d428e85350a2a 0x179c2ac82e11396 0x350c56c842f089e 0x2a3c127813b02de) (w 0x3f400286750a86 0x27c2c687630096 0x253a0ddc3dd034a 0x69c09a817582ea)) (q (w 0x127c238887d03fa 0x4b44e9800f085e 0x6940dd810b024e 0x12c07e80050cea) (w 0x6961ee809f0b1a 0x2b440fe810b0681 0x1443d81751606 0x6941ee804b0a86))) (q (q (w 0x93c217816e8377 0x172c0858559151e 0x1433a854315a2 0x3a0b7c3dd0ec6) (w 0x8fc69b86650206 0x19d4469810386ce 0x24220fec62d013e 0x12c0fe816f0206)) (q (w 0xf7404f80050cea 0x40e0dd862d034a 0x24640ddc82311a9 0x40e0d2804b0206) (w 0x40c592816f039d 0x40e0258005034a 0x15ac09d89c902e1 0x1564217849f089e)))) (q (q (q (w 0x208c56885cb0216 0x1d8c00286750a86 0xf7404f858d04c6 0xde444789f882df) (w 0x21ec0e788e303fa 0x5c610681df11ae 0x40c0b8816f1231 0xf7402580fd000a)) (q (w 0x16ec1c888c08207 0x274c2ad8135097a 0x11fc0ec86310a86 0x5be07e81030522) (w 0x18ec06b81450271 0xd441a589d3097a 0xea408e8a5b0046 0x140b7888113aa))) (q (q (w 0x3f4081829108fe 0x171c767830e81af 0x274c2ac811b021e 0x350c56c84e50a86) (w 0x5160de88f88273 0x242c3188139085e 0x35c1ee829108fe 0x50c3a280fd018a)) (q (w 0x31408188be818b 0x350452b8a2e818b 0x35e3168781047e 0x18b426086fb02ad) (w 0x3f60028675018a 0x3f4504827705fd 0x1406285330cea 0x1f3c10c826481fb))))) (q (q (q (q (w 0x4e621f8af28207 0x8c7358c471809 0x5be2a184a70b76 0x1433a8cb90965) (w 0xb7447d41718c5a 0x1bcc0d2c71f0cda 0x5c436781390e76 0x31429980050cea)) (q (w 0x1fba07ec0fd0c5a 0x3f40b8c7c30efa 0x174447340fd818a 0xa7c6a088bc83fb) (w 0xc9c39286d11606 0x22e434188bb0952 0x19d408181fd1196 0x93e2fc87c30a66))) (q (q (w 0x2ddc21787d9033d 0x58c031806f093a 0x239c5da88a9043a 0x150c6b288d50ba2) (w 0x31429980050cea 0x350c227804b1232 0x350c22e84610bf2 0x1be0a180fd122a)) (q (w 0x10bc2da8b0714cd 0x99406d861b041a 0x93c45f890b0b1a 0x245434188e900de) (w 0x143e185f91232 0x31429985430096 0x1a0c475406f81fa 0x4d448541439246)))) (q (q (q (w 0x8fc193814711f2 0x1f0c06241358982 0x2a140378ede833f 0x67c06280050cea) (w 0x7fc4e387b6849f 0x12cc45486f70bfe 0x7fe062806f1216 0x1edc1f581ef0811)) (q (w 0x230445086f70bfe 0xca409a81ff0966 0x31412782f1064e 0x23a40cf829100de) (w 0x67e3418914826b 0x4d607e8005026a 0x1564227842f0931 0x269c2f385b50ace))) (q (q (w 0x150c3e782190206 0x12cc2da8b288207 0x1264217843f0ab2 0x3142a18567089e) (w 0x1d8c09a858d00de 0x16d43e1861a80df 0x4d42c680c50a66 0xebc20041ff8bce)) (q (w 0x136c59b84bf0f2a 0x22424a8d4308fa 0x12646968143089e 0x1564217801f01b6) (w 0x40c03781ff0ab6 0x150c3b1856302de 0x314382847f0cea 0x163414880fd0c62))))))) (q (q (q (q (q (q (w 0x524037c005026a 0x5bc31c8c0481b7 0x3f600285bb1cd6 0x113c2b385e702ad) (w 0x36c062854305ae 0x271c72541038ec6 0x22841f288c103de 0x2dbc51882f118c6)) (q (w 0x14cc37987c31412 0x31400286750206 0x317430d410381b6 0x1c6c69f84d5089e) (w 0x163437987c31466 0x12c3b181030f3a 0x14cc00286750a86 0x1be06d806f018a))) (q (q (w 0x19b2081cc631411 0x1d9c3a68a3505ba 0x4d47368cbc826b 0x19d437987c31412) (w 0x1bc0628533000a 0x1f0c518406f81b6 0x14cc06d806f0de6 0x1be0028675018a)) (q (w 0x1bcc0b885f51461 0x3122062c7c30cea 0x14b422480090056 0x1b4403f823b0e4a) (w 0x31464080cd063e 0x1fe3e186750532 0x1bc062cbbb0009 0x36c23c8b2281b7)))) (q (q (q (w 0x1403785630bfe 0x21b44258a3481b7 0x1bcc0ab8cbd0f6e 0x1fc06d8bbb0f86) (w 0x336a03fc06f000a 0x1fc43b40db8f8e 0xee2037c06f000a 0x18b43af81bd047e)) (q (w 0xac38c828e80ff 0x8fc03f83d90c96 0x35c316875f037a 0x16643c840d786ce) (w 0x12c49b41438ede 0x55e2848ea08293 0x193a0b7c06f1239 0x3a0dec69d0886))) (q (q (w 0x1a744c841ff829e 0x68a127c76b0c5a 0x2b40df42658262 0x1da42fe805c85af) (w 0x8fc24981a480bb 0x18b43b5866b048e 0x1d7c34d82b109de 0x14942fd861c834b)) (q (w 0xb8602589388563 0x188a1a0c11d1075 0x1324311436789da 0x254447643798c3e) (w 0xee608e88308723 0x2b6a1ecc6ff1469 0x27ac69643dd812a 0x11764e28c288803))))) (q (q (q (q (w 0x8fc6a089a1050d 0x324595446186c6 0x32619387c515aa 0x216223cc7c5179d) (w 0x1cf460c447d8be2 0x12663a08d688927 0x156c2a2854701b1 0x162c697449d8ac2)) (q (w 0x375400744a7829e 0xd9470d84a9894e 0x53469a44e58b16 0x11ac25044ef8b12) (w 0x142633c8bd088d7 0x158441884c31675 0x7840b24515886a 0x135c371456780f6))) (q (q (w 0x144c71f42c38586 0x183c129871089af 0x162c253845084a7 0x129e10a89f688a3) (w 0x2922b5cadd1871 0x94432f45998406 0x160c3c642518dd2 0x17ee0f48b568beb)) (q (w 0x18e609d85410afd 0xe4231dc73d0f61 0x26c72843918e82 0x39aa37dc57d08de) (w 0x1c3e44684ab0d8e 0x25d238cc2f70b05 0x19a42c2471f9cae 0x217457b8b6a8cd3)))) (q (q (q (w 0x1e323a2cb770956 0x1b1c16482cf1d5a 0x26c41f78a930812 0x222c3b08bf5194e) (w 0x1704199479d90b2 0x1bee2c586fa8f73 0x2df40ab8ba90e89 0x3c607887388e8b)) (q (w 0x22523e7c12d10a1 0xbec5c347e58c52 0x12ee25d86168fdf 0x20c616482cf0cc5) (w 0x2af23a2c1ed0e89 0x1434587483b85e2 0x212e00c8ed0908b 0x3a428c7c501a9))) (q (q (w 0x24140d9402d805a 0x6d60f481b490db 0x1172440c4b11701 0xd9455b445d8b0e) (w 0x1edc15a87209117 0x12cc2ff86f70a46 0x1b3456985cf0baa 0x23e215ac77706f6)) (q (w 0x17fc088437b9116 0x17fe4c489848223 0x24e2445ca6111f1 0x1a84081488f9ad6) (w 0x350447c41038a66 0x22ee1e788f8912b 0x12ca25ec4bd14a5 0x2a8245ec9bd1506)))))) (q (q (q (q (q (w 0x1a6c3c048d388ee 0xc8421447818c5a 0x1df43da48e78796 0x161c43648eb8ece) (w 0x278a436c76b08da 0x180444048f78f92 0x242608e8d7291f7 0x31124a7c2e504c1)) (q (w 0x2d440074951897e 0x25862c58d1508da 0x258e1ee8c5902f9 0x12a24c0c7691a51) (w 0x303c4bc44a998b6 0x4a40a68cc692f3 0x25f45a283569323 0x29a1e7c3cf172a))) (q (q (w 0x17c44cb49a7813e 0x4742e08b751586 0x1b0c00249c783da 0x1b8e26a86e28d87) (w 0x12b425885e30dbd 0x1d8c3b089388dbf 0x168619185a08ec7 0x346a4e9c11d0fb5)) (q (w 0x236a4f1c6b7085e 0x1a9c64f49eb80de 0x27e6037893893ef 0x24d2132c24304c9) (w 0x39e44854a2f8096 0x294e73c88be9467 0x12ca3d4c3990f51 0x13c429d454d8a9a)))) (q (q (q (w 0x111622284b28a77 0x2a1a530c73118a9 0x2abc46a4a838d72 0x51c528855c950b) (w 0x244c52887e3028f 0x14ee266853a8fc7 0x20aa312c52f0c49 0x29841a54a8f875a)) (q (w 0x24844fa891a94c3 0x4e00988f893eb 0x6e24d4c0311351 0x27d44604aaf833a) (w 0x1006299840093eb 0x26c255ace790025 0x35cc48c4abd84d2 0x17740dc4ad18096))) (q (q (w 0x96c18882868bbb 0x2b5664288f895a7 0x127c33886370941 0x18de3448dbe893f) (w 0x295c14f88990cd9 0x15fe0a6857e9133 0x235c1a28e8b0c3d 0x2a6c0778a9695b7)) (q (w 0x1ae40688b4681df 0xe5c6a740d18b82 0x30c254bc5c11686 0x16c24f4ae19aa2) (w 0xebc46d449f80a2 0x84431248db923a 0x2bce2978b9c8c4b 0x2b2a581c04b1239))))) (q (q (q (q (w 0x28a447e8e33072e 0x27fa514c689086a 0x22d2565c6fd0c06 0xcec2a648b59bba) (w 0x18945cc861e8a9b 0x23b413383908c3f 0xe462fe82678e7a 0x1ec425684f11565)) (q (w 0x952312c881186a 0x956386804d0592 0x297c1a585570f29 0x1c4c25c87fa9567) (w 0x10bc47944b98e1a 0x188c10685e2961f 0x2c7625884ad0c36 0x2ac635c8ab11565))) (q (q (w 0x167e48b859f1151 0x11ae2598d5108d5 0x2202559c5431a4d 0xf3447c4b238ed2) (w 0x2e242fe8c34879b 0xd62592c7410e7a 0x27fa595c2450796 0x1da4301896709ee)) (q (w 0x1c843b68a4292cf 0xbbc06f4a438f62 0x2cd659a88f8966f 0x23e25a1c6a11a19) (w 0x16445364995932a 0x164608e87350e66 0x2d165aa85131dcd 0x23da5a3c6a1176d)))) (q (q (q (w 0x1eca47bc4b30a5a 0x2c225a8c6f91a02 0x4bc47c4b558542 0x12c43008af4825f) (w 0xce619c88f895eb 0xe22589c73d1625 0xd9447c43898f96 0x7dc08a856886cb)) (q (w 0x315415182948f97 0xa561d282a70816 0xa8e43387c709d9 0xa9e14483530519) (w 0x23e21a9c3d711f1 0x8e447c42438486 0xd661ac88f88473 0x23e21aec35d11f1))) (q (q (w 0xefc47c435b86b6 0xf2e1e588f8877f 0x23e21afc35f11f1 0xcfc09b435786ae) (w 0x4ce09988f8826f 0x23e2094c12911f1 0x1d7447c41318262 0x1d763af88f887af)) (q (w 0x23e21b1c36311f1 0xcdc47c423d847a 0xf161e288f8866f 0x23e21e3c3c711f1) (w 0x91447c423f847e 0x91e12388f8848b 0xdaa1b6c33f06d9 0xd5447c436b867e)))))))) (q (q (q (q (q (q (q (w 0xf6e1ed88f886ab 0x23e23afc96511f1 0x298c47c496593ce 0x41619f810493cf) (w 0x23e2531cac911f1 0x2bc447c4a0b9416 0x2b7e56f88f89593 0xf9a571cae311f1)) (q (w 0x227447c43e7867e 0x2bc65f288f8913b 0x23e2434c86911f1 0x2a9c47c497d92fa) (w 0x27a64f488f8954f 0x23e25b5cc6d11f1 0x326447c4ab7956e 0x2e0666488f896df))) (q (q (w 0x23e25c3ccad11f1 0x345c47c41098212 0x2e766e888f89733 0x23e25dbcdd511f1) (w 0xcfc6e04bbf9842 0x2f2e70d88f8978b 0x23e25e6ce8111f1 0xaec47c47658eca)) (q (w 0x2f3e6c388f88577 0x23e20c4c18911f1 0x4fc47c4007800e 0x34e06988f8827f) (w 0x78a053c0a711f1 0x3e447c41e3867e 0x6e00d88f881f3 0x23e20d5c1ab11f1)))) (q (q (q (w 0x6c447c41ad835a 0x131626288f88363 0x23e21ddc3bb11f1 0x4ac47c437f86fe) (w 0x26d64da88f88257 0x23e240cc81911f1 0xcfc14e46658cca 0x6360c688f8853b)) (q (w 0x23e20d1c1a311f1 0x2ab447c45278a4e 0x11a619f8468955b 0x23e2328c65111f1) (w 0x1fc47c46dd8dba 0x35e06b88f880ff 0x23e20d2c1a511f1 0x124c47c446188c2))) (q (q (w 0x126624c88f88927 0x23e2548ca9111f1 0x12a447c44e589ca 0x51e19f81468953) (w 0x23e2473c8e711f1 0x264447c426584ca 0x269e4d388f89323 0x23e23c0c78111f1)) (q (w 0xcfc3f143cf879e 0x18de31b88f8867f 0x23e2077c0ef11f1 0x2a5c47c40d181a2) (w 0x28a651488f88fc7 0x23e254bcb2b11f1 0x279411842a7854e 0x1cdc53642318876))))) (q (q (q (q (w 0x5e00c80170aba 0x9d200cc58915e9 0x320a21dc6950616 0x18b40de48f9978a) (w 0x123c22a87de837b 0x1dc44d587091052 0xd42384c7910f2a 0x193228dc1230a36)) (q (w 0x123c39f824d0ff2 0x10bc11186b70e22 0x2bb4288886104e6 0xc2c03c8ac50876) (w 0x98c349847f0e0a 0x9cc560848e80f3 0x89e0968226849b 0x1b3c39284c70c99))) (q (q (w 0x1e8435b87788617 0x23344ea8c608877 0xa7450544c79192 0x1134323862b1332) (w 0x246f5846b0936 0x12b44ab85fd05be 0x17a448184f70a3a 0x1efc3b48587164a)) (q (w 0xa764ba893105da 0xb7e3bf83370eb1 0x160c4d884391845 0xd7a226c6b91cd6) (w 0x2c8a1e2c337078a 0x188c6558d510b5e 0x2b8c327446b8bfa 0x14763938eac8a23)))) (q (q (q (w 0x2582315c39d151d 0x1eea323c46d1a16 0x1bf435288ff159e 0x1d4c3a7857d1972) (w 0x1a4e236876b0af6 0x1ae435f8e6906e9 0x1afe085816086eb 0x17e62fc85d11769)) (q (w 0x160207dc0fb02a1 0x22f40a885f71852 0x175461445f78b0e 0x1d7471b45cf8b9e) (w 0x10543dd47278c5a 0x194405b44158f62 0x82c10a83cb0a9e 0x110c0d1803915c6))) (q (q (w 0xd941238bcb012a 0x194610a837a8a9f 0x1da43be86010f61 0x1d5c19c85f68ff3) (w 0x16d444445f78e96 0x15f40b6835c917b 0xd72466c8ed1346 0xd9a47fc73b0e96)) (q (w 0x1fc425943678bfa 0x2abc0e147f19852 0x275614d83d112c3 0x17f443384c912fd) (w 0x10d45f5898892ff 0x1b3c353864893cb 0xbc05a4a6d887e 0x315426186c6816b)))))) (q (q (q (q (q (w 0x1092547c3a90f22 0xd3a18cc7c50632 0x12546a7434f8446 0x12562e08a4f0752) (w 0x2abe1ed812f06b5 0xee2560c33906b5 0xed448c4ac59676 0x94444b4acf91aa)) (q (w 0xd2c11282290e6a 0x257c4db425186a2 0x29b425949b78f8a 0x2e92576c74d0efa) (w 0x263432647478e8e 0x2c8e64e8234931b 0xd7a595c7c317d9 0xd7a59dc3530486))) (q (q (w 0x143c1024ba5848a 0x2ed617880e2840b 0x15725e2cd510c35 0x2c3c73e4bd18a82) (w 0x70a587c3a9023a 0x29c25e9c0a90266 0x25bc2594a718a1a 0x2f66281870a97af)) (q (w 0x19825edc12111e1 0x1940208ba70cfa 0x15640b187330086 0x46c06e8a0d07be) (w 0x1d84255885d132e 0x3760f9879c80cb 0x8d42a284311939 0x274c2ad85610042)))) (q (q (q (w 0xbec7634021823a 0x223428086c70c1e 0x203440a87dd104e 0x29cc11b8675046a) (w 0x1dbc3b8849505a6 0xea431888e50e5e 0x3562218ca4f0246 0xea447284310e62)) (q (w 0x2ebc26785dc8863 0x17c406e45dd8bc2 0x276424e45e18bd6 0x12dc08d8a0c8edf) (w 0x265a3cec5590ab6 0xd7a25bc561096e 0x110c685499794aa 0x18f41694a4f801e))) (q (q (w 0x17041d482371a9e 0x27445a88a1694ab 0x14a625985290da6 0x14a24e8c6ef140d) (w 0x1da45b487bd0eee 0x27840ca8b148a53 0x14a42e985490c02 0x1bdc57745298f7a)) (q (w 0x175c2e884b31852 0x14cc2fe87c30c36 0x13ac41945d38b0e 0x2d143f386150e16) (w 0xfc43a85b70102 0x2d040af816512f2 0x33c102807c8103 0x27643eb885d0fce))))) (q (q (q (q (w 0xffc388407d8226 0x14545a684e7187e 0x33e344850d0916 0x2db4067811d00f9) (w 0x1e9203ec6bb0d12 0x1efc498897508ca 0x10c03e40cf8bb2 0x1f6344850d0916)) (q (w 0x1912102c1230461 0x394c4c44231855e 0x124426e8ac6855f 0x13763c5856088cb) (w 0x139e2af8737197d 0x2e2c3178a4b1b71 0xf5c09f86f3162a 0x17f43b488071262))) (q (q (w 0x1efc0cb8bc489d7 0x273a0cbc5870bfa 0x2c4b645158baa 0x17563b58aca8abf) (w 0xd5a31fc5910c7d 0x1612322c363047a 0x1e8a0b9c57b02e6 0x14fa344c7a116fe)) (q (w 0x21b2257c4b1095e 0x379c2fa46bb8d42 0x1cde1d48ab08beb 0xeaa3d1c5871111) (w 0x1f5e1ce8b610aae 0x8d422f860d0691 0xd26407812313b2 0x8a41288a051bf5)))) (q (q (q (w 0x1cac39a832f0662 0x946342834b06a2 0x373a22fc67b0ef1 0x124424580150086) (w 0x183651a8252802b 0xf0c1f2833b0321 0x208c45c419192be 0x225452b84608677)) (q (w 0xda44ed43e58d3e 0x18b41be891888c3 0x199406b46858482 0x904316837d0d3e) (w 0x118424a890a81af 0x1a1434f82410126 0x170454040d781ae 0x2b4c4d481d486fb))) (q (q (w 0x1a7c1b4820b08c2 0xda609680930482 0xb343a583371131 0x62c015869f0c5a) (w 0xf0a342c2410eb6 0xb34342835f078e 0x18b43c9869f006a 0x1112342c2410eb6)) (q (w 0x29dc5a786fd0b56 0x22641c383850eb2 0xb343cd87970ece 0xac316869f0c96) (w 0x90460f875b0316 0x6545eb8106870f 0x16d444c8a790382 0x1a7c01a89ed059a))))))) (q (q (q (q (q (q (w 0xc4015862d0f26 0x307c120875b0316 0x2d3a018c767070e 0x4141c689e10f32) (w 0x111451085490c02 0x24b43ad862d12de 0x62c325802b1132 0x1a7c316875b059a)) (q (w 0x1932082c7670482 0x47452e86b71c8e 0x106c2ee41078482 0x82c147851703aa) (w 0x24c09680d506d2 0x235408388bf131e 0x90434f82631046 0x41448c80310c0e))) (q (q (w 0x1a7c24a890b0e0a 0x22fa06ac1051232 0x245c06b80c91466 0x326082891901aa) (w 0x1a14018895d1231 0x90439386b7085e 0x243a018c0c9028a 0x35648880c980de)) (q (w 0x229206bc58915b5 0x11140ea410588da 0x12b425885de820f 0x62e09084e6828b) (w 0x111a0cac7c90569 0x2c6449541c196be 0x70437c84411282 0x1ed449e87b30c02)))) (q (q (q (w 0xba43d941c19232 0x10340e042b5850a 0x23fc1cb88bb1116 0x2b541ab84990926) (w 0x4c41b28185006e 0xf5c5b583ce806f 0xb3628f849a8383 0x180416689891255)) (q (w 0x358c4a08b730af2 0x90c11e893d0d92 0x21449542438446 0x25042bc893f0936) (w 0x1ecc37c87b50dfe 0x2dc266841d0ed2 0xe41e5888b081a 0x172c12183570926))) (q (q (w 0xdc3b481c11232 0xc0410a875f127a 0x4c41b28181030a 0xa1435a8106806f) (w 0xba437f86f90c02 0xe63d987b50e02 0xe205bc28f11d1 0x222c20c840d083a)) (q (w 0x1d2c3a883571176 0xdc2a78ac9048e 0xde0988365030a 0x2a0c083c0791279) (w 0x5ac2c04243804a 0x1bfc171847b0856 0x257c12187b30e02 0x22c448c88dd0b96))))) (q (q (q (q (w 0xf341e5888b1256 0x126424988ff1176 0x298c04a808d11d2 0xd9401b83a30052) (w 0x41a005c1310016 0xdec45889411522 0x23741b28179011a 0x6a442d4037879a)) (q (w 0x24f4217875d048e 0xd941bd8a9114ce 0x23742e583970262 0xe2083c919079a) (w 0x1e4449e876d048e 0x10742e587691522 0x23a401b81070832 0x1da42c5813106ca))) (q (q (w 0xf2c4af888b072e 0xde48c83cd11ba 0x1eec20e857102f5 0xa1424982e90f66) (w 0xdc11e80930622 0xd941e5888b12be 0x250201bc7690262 0x24f41b2837b1452)) (q (w 0xe609881a3048e 0xe418085cb1311 0x88c123893d0d92 0x246401b81a30c8a) (w 0x91c0d140378262 0x1da401b88bb0382 0x2c4c2813106ca 0x2a9c3da400b921e)))) (q (q (q (w 0x124c47f85fd0f8e 0x8642c481850052 0x243c1b281310016 0x8645db800e8017) (w 0x24f201bc58906ca 0x1a6434688e9113a 0xf5c45d835a8073 0x24f45148024820f)) (q (w 0x4245c3835b0eba 0x261419c81071232 0xdc0078129176e 0x961b2890f0016) (w 0xedc111870904e9 0x1d7444e835d11d2 0x62450d893d023e 0xb1c2e5837b1282))) (q (q (w 0xe5c1e6888b11ba 0x26140318039004a 0x3ac56e8bb702f6 0x4a419c81071232) (w 0x2c01b8365001e 0x23ac4404025921e 0x16b401cc76916e6 0xefc206841d0336)) (q (w 0x2efc49540eb8796 0x2b741b2824b198e 0x260208fc93d0346 0x8e40cd86c90bfe) (w 0x1d7449e811f0536 0x3ac0d1835b0446 0x944ee83010b96 0x24640848add07f2)))))) (q (q (q (q (q (w 0x3c0948339020e 0xd94005890f006e 0x25f426a8b948017 0xd6a012c3d71176) (w 0x23a201bc73f0eaa 0x17f46f540eb847e 0x244410c85890306 0x243c1b2800b029e)) (q (w 0x1d043ab835a8017 0x5342a58b4a823f 0x1a5c007860f089e 0xf340d1416b8a1a) (w 0xce41ae41a9825e 0x194405142438252 0x92e34c890c8147 0x6a445481fb11a9))) (q (q (w 0x5aa147c029011a 0x28c60f89170ed2 0x18c3c1890d051e 0x2efc489406391d2) (w 0x1d5c5a540a3921a 0x4bc069860f0356 0x143c1b281fb11aa 0x7ec1e688d481a7)) (q (w 0x307c45480a301a6 0x53c0418055121a 0x18e3c1836500c6 0x82c46a8a7f0fa9) (w 0x5342a58bb703be 0x2542c58365001e 0x2c48780630112 0x20e1e5826480c7)))) (q (q (q (w 0x245c06887e10c2d 0x2240418b728113 0x218c5e581df042a 0x4c42c5854f0b82) (w 0x29d41b2800b121e 0x162c5e585c103be 0x534007890f0016 0x2b8a051c90f029e)) (q (w 0x11b43b58c2f16a6 0x19d4350808881a7 0x17040ef821501a6 0x3c098854f1796) (w 0xd940a6814f0146 0x243c00580630b16 0x26e453a857c8113 0x4c409485c10147))) (q (q (w 0x22425381811bb6 0x243c1b2858b0ebe 0x3a044c0630016 0x2bea069c1290262) (w 0xec46a849d0a02 0x2c09785c10216 0x34e04480d3121a 0x6742868aad04a5)) (q (w 0xbc40dc81c3128e 0x6a4211802f048e 0xd944af837b079a 0xcf445a402f8106) (w 0x91415f86b282d7 0xf2c19183571486 0x179c27f8b730f8a 0xdec0ef86130c2e))))) (q (q (q (q (w 0x245a0fdc76906ca 0x2352123c90d0a1a 0x3c0f388a3005e 0x5340a7890d122e) (w 0x91c30b81df02f6 0x1da42e0836503f6 0x22406988e90496 0xbe005890f00c6)) (q (w 0x20f404181770ad5 0x2dc430c895f0382 0x5142598c0311f6 0x25f43bb80250c86) (w 0x22ec3b48b6b0f82 0xd94017891907ae 0xbe0058607121e 0x5142598c031a55))) (q (q (w 0x25f4012864302ce 0xf5c0d681d3098a 0x7fa031c76906ca 0x1dfc1ca817b0202) (w 0x108c4d08281066e 0x6a4322823912be 0xd9409783cd0416 0x106c6eb87ba8113)) (q (w 0x257c24985711116 0x8f40498d8f0c8a 0x5340a7800f0106 0x34e07c876906ca) (w 0x161437f870108f5 0x2baa080c7690f76 0x16c40cd41458bce 0x222c20781450202)))) (q (q (q (w 0x3c084854b077e 0x257c211410189ca 0x4041ab82390502 0x5ec04380930132) (w 0x2242e0836501a6 0x181c07c80631232 0xb7c333862e81a7 0x4063bf83370ed2)) (q (w 0x15b47118d5b00c1 0x1da43dd81010ea6 0x18040cc40618efe 0x9dc14180608203) (w 0x1c0a030c33706b2 0x1d042c2847508ee 0xe5408087bb00c2 0xc4444a83370efe))) (q (q (w 0x1863b484231342 0x16143ae8757152d 0xa1412e805f0d5e 0x1eb4209823912ca) (w 0x2ea02fc76912be 0x18444583550836 0x53c0438cf100be 0x34c0988129001e)) (q (w 0x2241b284e501f2 0x77c0b5861680bf 0x2260b380a280c3 0x103411c80830346) (w 0x162c4c881df12be 0x170402f821500c2 0xd9430380631232 0x77c09880888147))))))))) (q (q (q (q (q (q (q (q (w 0x2262c583651322 0x222c20e84190569 0x3c11e86450926 0x28c0448cc7029e) (w 0x8540308991013e 0x18c48c85c100be 0x17e3b4860706ca 0x29c11e89b91859)) (q (w 0x162c04f86ad08c2 0x512030c3651322 0x19444288b730b82 0x6c448c823900c7) (w 0x5dc6f4408980be 0x1c206894f06ae 0xdec0ef86130bce 0x118414286a30b82))) (q (q (w 0x246419383650112 0xbc487805f0362 0x1dfc0e440078016 0x33540cd847b07e6) (w 0x21440bc8abf1302 0x5342a5810906f6 0x1da40038087001e 0x2c02f80610f8a)) (q (w 0x18a003c90f005e 0x6c448c80070106 0x2c017890f00be 0x2e097801a800f) (w 0x160200dc1291581 0x47c2c0402f9372 0x1560a7818100aa 0xd6a02fcab30521)))) (q (q (q (w 0x2a22030c73d0ea2 0x143b981cf06fa 0x64463f800e80c7 0x2c8437682390c8a) (w 0xdec0028675034e 0x68c01b81ab0416 0x1c1b2835b0eba 0x22611c89b68107)) (q (w 0x14347891711d2 0x237a051c00706ca 0x1c1be80a31512 0x1404486c88147) (w 0x1c1b280a31282 0x22438280628113 0x68c15d80070106 0xd941ad875d020e))) (q (q (w 0xa7c57284248107 0x91404440a392be 0xdec3e2820b0146 0x1840d5870516d6) (w 0xcdc0d182bb06ca 0x171447140a78106 0x91403140d39282 0x12083c7830203)) (q (w 0x2e0403141098d2a 0x1c15d80a70f06 0x23a40848006823f 0xaec00380d3023e) (w 0xc5c05a4145814e 0x1ffc21181b912b6 0x2d621387ad0bda 0x1eec4af82bd13a9))))) (q (q (q (q (w 0x1c2b1820b016a 0xaec1b280610356 0x20c19c83370346 0xf3c3088c6e816b) (w 0x246405a814482d7 0x20c3a180a702d6 0x22a205ac3650356 0x1b0a0a2c91109ae)) (q (w 0x108c48c820b023e 0x28c37f82e30f82 0xd9403081ab053e 0x29c0418337000e) (w 0x82c08340a3816a 0xacc0e084231232 0x6ac00380a3048a 0x29c0d182bb06ca))) (q (q (w 0x168c0e081008147 0xfd44e687ab048a 0x29c05a80a312be 0x1c15d8083066e) (w 0x20e0d183650356 0x2c82051c06f000d 0x3a053c67509c2 0x227428884870176)) (q (w 0x19d4053875d047e 0x1c2b18365000a 0x222c04183cb1176 0x163c04180f90832) (w 0x29e00385630146 0x2a543918d070a79 0x1bc43288c170df2 0x144af888b0cea)))) (q (q (q (w 0xefc1e58007014e 0x12053c0a30106 0x1c4d387e9034e 0x23a205ac3bf0796) (w 0x1c48b80b50212 0x21942e08794816b 0x269c35b877d1c96 0x32bc522871d0c0a)) (q (w 0x24641cb888b0df2 0x31dc00385631176 0x305c1e5895f0cea 0x1c05380b5000a) (w 0x29e0518083077e 0x8fc44e80bb02a5 0x158c1b28b9d00c6 0x28c45d83cd000e))) (q (q (w 0x1f14445841d0836 0x34a031c083014e 0xf3403188e90212 0x1c05188bb1232) (w 0x18e04180a70f8a 0x23a400386830009 0xd5402580888107 0x1c48b86ad08c2)) (q (w 0x27c0518063025e 0x12041c083134e 0x20e04180070cfa 0x3204043823f08c1) (w 0x1433a80bd019a 0x4a40988007001e 0x20e041865500c6 0xa9c11f825d1289)))))) (q (q (q (q (q (w 0x20c031832708c2 0x1fc5904089810e 0x3c4748089017a 0x4c423f868d0d32) (w 0x1fe33a80630252 0x42c1f28a9d11bd 0xa442a18063025e 0x424474808712ca)) (q (w 0x269c4a24089800e 0x1a1c4748089017a 0x4c400789170212 0x19d404180630252) (w 0x17144704089800e 0x20c031812f127e 0x20e003806f0522 0x1b22051c25d0de9))) (q (q (w 0x11c40518ad11dea 0x1c03780630216 0x23a2041c0890106 0x2a7446c4087810e) (w 0x18c08581550106 0x1c03f82910a86 0x18c0948131001e 0x30a003c007000a)) (q (w 0xc8440f80e909e6 0x18e04682150532 0xbac06183e70845 0x1fe06f80e909e6) (w 0x23a2041c6d10e41 0x1d3458040898516 0x28e259860312de 0x1d9c5f7846d1209)))) (q (q (q (w 0x1ecc1038a94814f 0x154c1578884816b 0x2ee4178435144e 0x2a9407485a915ad) (w 0x105c20f81c30372 0xc8c16240c38152 0x3e62c482a281a7 0x8ac50e824904e9)) (q (w 0x1f2c16588968203 0x57c205803f080a 0x41e08a83a702ca 0xd4c0568ab912c1) (w 0x2dbc0e1411f8536 0x7940f588b88253 0x7cc0f588c682a7 0x211c3f688c682d7))) (q (q (w 0x5e603788ae82ef 0x5ee1ed83d7199d 0x3a0c8c7c90a29 0x32e41e181998a9a) (w 0x18b45d585a50d16 0x2c7c43887670eb6 0x21020cdc67512aa 0x8c45c141a38eee)) (q (w 0x184c2f280810aae 0x1e0c0098c711476 0x244c4ba89110ac6 0x24542f287e48103) (w 0x31c4486858b0c8e 0x245c3c18081117e 0x134435b89751222 0x1b644898b1f0996))))) (q (q (q (q (w 0x2042f388428103 0xfbc35b86d9163e 0xfec1fe877707da 0x2061f58769122e) (w 0x21c443b80310335 0x20fa018c955163e 0x17ac3dd89b10dca 0x141428586130bce)) (q (w 0x1ddc3b4819b8c2e 0x24b401889170b6a 0x1e9c3df87bd1222 0x6a61cb87771332) (w 0x1c3437289b30f75 0x24b43b487770102 0xfac48b83fb0062 0x2d944d840818d6e))) (q (q (w 0x7cc1d28e5b0357 0xf5c04081a8835b 0x66c2df85b7035a 0x1ddc1f683ef07f6) (w 0xc448b81f30ed2 0xfac49689751222 0xc1441581aa8103 0xfbc2df85b70816)) (q (w 0x7cc48b808107da 0xfac49689751222 0x142c1f68bc28337 0x7cc30b84050a0a) (w 0x2a0d4c30505f6 0x23a44e488a90412 0x342435b82d50b9a 0x1c1eb83db1216)))) (q (q (q (w 0x319c45f400b8e0a 0x6c63e1899a8357 0x21a20e7c6ad11d1 0x15c17541d38b6a) (w 0x7ee00388be80af 0x23ea0ffc2090f9d 0x1f0c08842078ed2 0x85648482908223)) (q (w 0x2bca11fc76915e9 0x1d7454b42458bae 0x9263018692848f 0x11aa113c08d044d) (w 0xf5c557424b8b0e 0x9962c4897e84a7 0xa4213ac3f50631 0x1d6c362427796ea))) (q (q (w 0xa0e3bb86188503 0x62145c58b0951 0x162c32340198ed2 0x18e0048062851f) (w 0xa42151c68d1431 0x84430f40fd81fa 0x99e39d8266854f 0x2982157c7690721)) (q (w 0x257c01c42b38752 0xad63b386688073 0x13aa15dc68d08c9 0x46c00b42c78f7e) (w 0xb2e31483e2802f 0x23a2166c31b11d1 0xc7c47442d5863a 0x8e611c88e885bf))))))) (q (q (q (q (q (q (w 0x23a2171c31111d1 0xc9c47442eb864a 0xc4635488e88603 0x23a218bc69f11d1) (w 0x1a8c47443198d56 0xc7635288e88637 0x23a218fc36311d1 0xc5447443218652)) (q (w 0x9f613e88e8862b 0x23a213fc27f11d1 0x27447440998132 0x27e04f88e8813b) (w 0x23a2049c09311d1 0x22c474408f811e 0x8f611e88e88117 0x23a212cc25911d1))) (q (q (w 0x974474425b84b6 0x8ee11d88e884bb 0x23a2120c24111d1 0x9e44744097812e) (w 0x9ee13d88e884f3 0x23a2143c28711d1 0xa344744285850a 0xa2614488e8851b)) (q (w 0xdba12fc26304bd 0x98c196432584c6 0xca613186b4864f 0xdb2196c2630d61) (w 0x98c1b5433d84c6 0xd5633d843a84c7 0x2d621b1c70510c1 0x3ac32743658b72)))) (q (q (q (w 0x170452043698eba 0xdb60f8861286d7 0x205408e80130465 0x27941188c51194a) (w 0x2f046a785c10956 0x8c634686311d0e 0x97a1b7c98b1515 0x1ccc320437b85ca)) (q (w 0xe361888368870f 0xebc0928c970029 0x28f46a7822d01e6 0x10d44c48e89194a) (w 0x329200ac6c10b82 0x17044c48d4f068e 0x137474240f3886a 0x49608e843508be))) (q (q (w 0x185c26f81430975 0x2a4c3ec89728287 0x50c309422d8596 0xe9c30581068723) (w 0xc6a083c1f7022a 0x1d34335867304be 0x2cea08accbd0de6 0x97e3a8873d0266)) (q (w 0x156a1cac31f0849 0x15543ed4387870e 0xe8e1158a010aa2 0xefe16f8315053d) (w 0x27a1e1c5c1046d 0x5f60bf817d04c6 0xf3e120844303a9 0xf8e04f81cf0941))))) (q (q (q (q (w 0x3921f2c6e717b1 0x1ed2027c0e9009e 0x3422072c7b707b2 0x379c22643d985ea) (w 0x97433843e78d72 0x134c07143f388e2 0xc8414684a300b2 0x38e29584ad039e)) (q (w 0x1d5c017440f8442 0xd5c1ac813102ce 0x195c142401b8036 0x30d401984150842) (w 0x26e42ba81810306 0x1da44c5857708ce 0x2eb2017c54b0e9e 0x1a9c58240338242))) (q (q (w 0x8f41ab4413887e 0x21c64844158262 0x2220bfc17f0306 0x287220bc0b70aca) (w 0x2ac03144198d1e 0x2ae1d083aa80c7 0x2d421d5c7690e91 0x68c3cf8a0b0992)) (q (w 0x106e1eb87770da6 0x1fe220ec9c30c5d 0x106c50584b30df2 0x2f6a20fcb690ed2) (w 0xbd446b83970b6a 0x107c1d58b69196a 0xe4c1fb44219386 0x170c3ed43938df2)))) (q (q (q (w 0x326a090c22b0242 0x18a422f82db137e 0x109e11c895e85b7 0x2dcc02886d10cb1) (w 0x26e425986011006 0x1c5c38a800d0012 0x73c37983f2801b 0xa7c11c80b687e7)) (q (w 0x12ca029c25900a6 0x109c1ab42598ff2 0xc0a215c31f072a 0x1a22181c31b04b6) (w 0x10ee1fb87eb070a 0x111e2a58811149d 0x244c45f8a5107c1 0x1b2c4058d9087c3))) (q (q (w 0xe2c3a683bf0c92 0x1d6c36689ad18be 0x1ccc416438b8622 0x156c24e8a4d089b) (w 0x132c69944618042 0x255c30d84b3162a 0x36ec4ba85890f9a 0x11962fe87690baa)) (q (w 0x11ae004808f166d 0x1ddc07c84470875 0x13f44b384ed05da 0x17f447689311b76) (w 0x25d40cb85cf0b0e 0xec459e8460888f 0xec608b868111e2 0x11362ad844d0939)))))) (q (q (q (q (q (w 0x586340807b02c2 0x640d88b290be5 0xb7c39244618b12 0x2c7216fc3110da2) (w 0x17469144718a46 0x8202ec7690bfa 0x235c74584db02c2 0x23c41da83b3024a)) (q (w 0x5863b085b5023a 0x178c695816d082d 0x26e46968be30882 0x73c1f1809f08de) (w 0x14cc2c387690bfa 0x18ea1dac20d09de 0x28c409a44418e76 0x11be3798a09026b))) (q (q (w 0x12ca050c0270141 0x91a23ac20704ca 0x86c0774247863e 0xa7c11d8a6881df) (w 0x1cf43bf84b30dfe 0x18b43da88eb0f6e 0x14fc031803888f7 0x219c132856b0966)) (q (w 0xe62fe80f90b12 0x11d2031c21b11cd 0x494489448781f2 0x84c6f04493922a) (w 0x3e400c84b28933 0x2d341cb80d2894f 0x1b44326842f175e 0x76424983110476)))) (q (q (q (w 0x12c613284a68953 0x1ed425dc77d0965 0x1da42fe84c59656 0x22a427f81b48993) (w 0x17f42fc81fd0a92 0x20c68e41b58ed2 0x20e29186f70e46 0x7f60d0856711a9)) (q (w 0xa1a265c96b1bbd 0x148c259405380a6 0xc6c1808479152a 0x377a269c6f302e2) (w 0x1d9c08a867300b6 0x32f43a686f312d6 0x1b5c390405b8bfa 0x11cc259852d022b))) (q (q (w 0xcec46744d780b6 0x98420882868677 0x168415f800d0992 0x327c08185fd16e6) (w 0xc0439186f918ee 0x22a2006c1cf0a66 0x40e45f81a119fa 0xbc4073853b01bd)) (q (w 0x10463728d5b1306 0x21642f38a590705 0x55c5be8ba918e2 0xb5416244c983e6) (w 0x132226ec23b015a 0x35b445480990822 0x242c48689170a1a 0x1ddc3b480bd1222))))) (q (q (q (q (w 0x2352208c7d10eb6 0x243448b8a79164e 0x1242270c9111216 0x244c284820500fa) (w 0x245c2088a510a1a 0x2f4488890b121a 0x1b6c11d864a80fb 0x24c00744118eb6)) (q (w 0x2da043c0870127 0x37a15fc2b9057e 0xa3415e865300b2 0xaf604c82d5016e) (w 0x82445483350991 0x245c48a807d09c2 0x2f4488890b121a 0x24b43b487d10eee))) (q (q (w 0x18dc489407d8fa2 0xdfc00580eb0b6a 0x245c28684e107b6 0x272405e8911121a) (w 0x1f63e8807d0017 0xb564868745117d 0xee44a243359222 0x1ca43b0892f1196)) (q (w 0x24bc3a288ca8773 0x132653788c08923 0xcd2272c7451251 0xfac1c1407d80fa) (w 0x2df42f3885916e2 0x7cc5d48c7102ae 0x1f4485890d122e 0x244a03ec92d1222)))) (q (q (q (w 0x245c60f88a30862 0x1f4485890d1232 0x203c39a834c80fb 0x26c4412867f0692) (w 0x1f448843498ff6 0x307c422400b8016 0x2c485890d122e 0x14487400b9222)) (q (w 0xd3642f84aa80fb 0x15ea005c00b0669 0x1edc3a78ceb18ae 0x1072218c7690f6a) (w 0x4fc58a8759078e 0x106c25986010a92 0x1ddc5b483d70f7a 0x26405b43c78ed2))) (q (q (w 0x22a418880eb0642 0x2db416d40999226 0x32d44898a5105b7 0x1c1448a88d505ea) (w 0x24340ab83218f06 0x24b45b489150ec2 0x17041c8441d9d6e 0xe4620e89190752)) (q (w 0x2621e3c3c71259 0x10d43f140999392 0x17044e483130132 0x2642f0892e8133) (w 0x24642e08ac30c26 0x2c3828391078e 0x120a04ccbbb03e6 0xb6a189c7bd0622)))))))) (q (q (q (q (q (q (q (w 0x2da419042db886a 0x1dec4704321896a 0x243419087610772 0x1ddc5b4823f0966) (w 0x139446243218f7a 0x2c75b80050642 0x12ca190c0990b2a 0x2da411f83918836)) (q (w 0x5221dcc7bd0ed2 0x80c189815705b6 0x1d8c46289391252 0x1c143c183210772) (w 0x26400285950016 0x1c142f084908293 0xb6e2e086131586 0x246416d8203117d))) (q (q (w 0x46c116895085b7 0xc4e7438e6b021e 0x264005814905b5 0x24c05b400b9776) (w 0xeec1e2831500a6 0x1d741218311025e 0x242a029c0eb1392 0x14044f9400b8016)) (q (w 0x283c4f185608133 0x2c488414993a6 0x77c3c284048017 0x25d43e9836707d6) (w 0x1da42fe87bf1206 0x1c0421d42438b12 0x24c412182db84ce 0x1efc3bb890312ea)))) (q (q (q (w 0x90e2fe85891232 0x1efc3e9877b1135 0x90c06a43158eee 0x24c2121c00b0c0e) (w 0x1ddc481897505b6 0xb6e2c485fd0f7e 0x16d46d785411445 0x240c1338b8b12ce)) (q (w 0x17f43b485890f7e 0x181c121816f124e 0x2fd41a442438016 0x146c51b829505f6) (w 0x27f43b083a90046 0x89a133c0bd122e 0x3c2da824106ee 0x9142598cdf0562))) (q (q (w 0x22a2113c20d0b12 0xea4113826703de 0x18c427780190bfa 0x245c5588912844f) (w 0x235448a822704cf 0x1f405e88230752 0x242c121800b017a 0x176418a83e0844f)) (q (w 0x25d41f5887311aa 0x1da448c88bf0f7e 0x15742a08dde8487 0x5940af84850276) (w 0x13c43104295889e 0x1efc48189310bb2 0x89c12142b18bfa 0xa9a190c00b017a))))) (q (q (q (q (w 0x27aa153c7bf0bb2 0xd040bc82a7020e 0xc842c988c51232 0x41e113800b00de) (w 0x209c446867f151d 0x1cd411a880d102a 0xd2c1a885c7055a 0x47452d82b30f12)) (q (w 0xea4011851b117e 0x49426341798ec2 0xea40bc8631086a 0xbec375871082f3) (w 0x203441387dd0a06 0xacc1a882ad046a 0x2c644fe811d0f52 0xea4011894b1196))) (q (q (w 0x41c1d4851b02f2 0x244a083c0bd044e 0x33c18a86b708be 0xb2c05c41798ed2) (w 0x77c40d8913052a 0x2e2c310885d0eb6 0xec42da85c90b7a 0x136c278817911ae)) (q (w 0x17f43df89031262 0x47449187610ed2 0x2a3433f8b228173 0xd2c1a887310e6a) (w 0xa564fe851b0046 0x36f214bc29707e1 0x1d8433f83e50f16 0x120450f865e854f)))) (q (q (q (w 0x12e438582c91062 0x16ec3c585830ff6 0xa541d982a70042 0x249c04289fd0156) (w 0x23043b0811d0172 0x41c0b78923124a 0x243405e800b044e 0x3ac0b388cc8173)) (q (w 0xb6c1b384f709f6 0x24643df89031262 0x2f3a083c5fd0b12 0x181c4ba83eb19de) (w 0x1c2a0b3c8bf1232 0x68435b81f7096e 0x1b943d085b5179e 0xf5c4ce89e909b6))) (q (q (w 0x1efc3bb89031262 0xe5c45f89190c0e 0x245c05e810702ce 0x2e400580bd00fa) (w 0x385c0498184820f 0x27242c4812f041a 0x10bc571887e8127 0x299c08580eb0eba)) (q (w 0x2142e58a1b1226 0x245c48a8b0711aa 0x13bc4e480930f06 0x2c2fe81070172) (w 0x2bc05f84b28173 0x166a027c04f01ce 0x5940af830500e6 0x1ce0f584050816)))))) (q (q (q (q (q (w 0x166c4128af702c5 0x2fd408d83ef060a 0x2ddc03984050816 0x1ce45f891703d6) (w 0x5940b18141147d 0x20a405fcb7715ee 0x39e0f583ef1e2e 0xbec41480bf1049)) (q (w 0xeb40f580e70812 0x22fc0398917073a 0x2c06481070172 0x2e6153849c80e7) (w 0x1ce48680731215 0x201c2c4801911ed 0x1da42fe89190486 0x41e4038dba817f))) (q (q (w 0x2fe00580bf00e5 0x3344cf81070715 0x1da400580730f86 0x2c037890f017e) (w 0x1b546dd87a4817f 0x3412066c7c316d2 0x1be4259829f071e 0x24c45b48191019a)) (q (w 0x11c473240cd92ea 0x1f0c2c4801908c2 0x33448c41078bfa 0xc444794163872e) (w 0x76473e8493085e 0x2c46a8107117e 0x208c1d4878300e6 0x181c06a890d017e)))) (q (q (q (w 0x20d416340bf8016 0x39a0b3c7691232 0x59c00540e787da 0x286a0c8c0bf00e6) (w 0x237a0fbc8d5160e 0x10141d78b0b177e 0x77c2da84cf071a 0x1d4c29683790362)) (q (w 0x11c41f5805d0966 0x644e481070862 0x2fc03987c30b12 0x6443c1800b0bfa) (w 0xfac5aa80e680bb 0x17f43e181eb080a 0x2cc16241078ed2 0x8e43be84b30dae))) (q (q (w 0x1f0c5958b090f6a 0x16ca059c7690bfa 0x15242e887f90726 0x6c63b485fd0f86) (w 0xc2c25985231a41 0x89e3e1831101d6 0x3a243148a931381 0x89c4898a510d82)) (q (w 0x102417880b30362 0xe5c3b081eb01ce 0xe741d68783160e 0x1cc48a88bf020e) (w 0x1740058191017e 0x290a02ecbbb121a 0x17406440738dee 0x36ec5c5400b8016))))) (q (q (q (q (w 0x2e005890a80bb 0x229c455821d1071 0x208c08e816111ae 0x2fe1668c7c8167) (w 0x262c1b783d50416 0x2bec46a40e78f82 0x244448b850d14f2 0x2434005891901ce)) (q (w 0x35641d0882a820f 0x1cd439686e90f22 0x123c02086610cc6 0x2174255876f08b6) (w 0x29c44fe80990bd6 0x244448b85c10a1a 0x243448a80070ec2 0xb8c3064041817a))) (q (q (w 0x58621182f1059a 0xcd40058041020d 0x184465289128083 0x1c212891910ae) (w 0x2462083c7c51516 0x2a2c53c81070756 0x1043e283011316 0x41e488890d0016)) (q (w 0x262c54581bb000d 0x2c02087c50602 0x271c45f4041820e 0x244402082d4820f) (w 0xb2c2198ac48083 0x244c0a381e1040a 0x5e430884db11aa 0x245c48c890312ea)))) (q (q (q (w 0x1d843e38487117e 0x1c2a0c8c915028f 0x1e2c06d87fb09fe 0xa9c01085b50b76) (w 0x23544fe82950766 0x4943b08823122e 0x24542fe811d0156 0x121c05e8191117e)) (q (w 0xd5448940218f8e 0x25d430888bb07ae 0x1f1c48c89150eee 0xf3405f842c824b) (w 0x2fe18f87c70426 0x7d40ae82a70899 0x68403b8a110b96 0x1d8448b88a911aa))) (q (q (w 0x49405f8915117e 0x2f4010831f01de 0x3662010c7c7090e 0xe5c1e5879112be) (w 0x2c0108040817b 0xeac0664021921a 0x22fc2548918824b 0x8409285fd16e6)) (q (w 0x57600580410962 0x2bfc4a780a10509 0x8e407784250856 0x1c18f80bf0796) (w 0x28600583010f8e 0x2dcc050815d1219 0x2c02085fd0042 0x8610589fa8017))))))) (q (q (q (q (w 0x2e00580c5121d 0x2c6c2058081183d 0x8244548145061a 0x10648b891103be) (w 0x185445484ff009d 0x26e42be85e71962 0x26041ee8127001e 0x7cc48b858b02fa)) (q (w 0x204205404f9216 0x2860f9830d1636 0x185402b85e71725 0x13fc29080df08d6) (w 0x5340078b8d0152 0x7cc04f804f029e 0x204204404f9216 0x13c178840b00af))) (q (q (w 0x23540f980a11152 0x1ddc48b890b1d6e 0x28b418c8494809f 0x13c60f8919046e) (w 0x242c75b88d50082 0x125448940419222 0x14a448c404f94aa 0x235402081cf009e)) (q (w 0x2c48589111d6e 0x3adc46a40418ed2 0x24645b48cb505ea 0x24446fc8955092a) (w 0x14a2050c6751216 0x14145ad40c58ed2 0x6b41a6840a81df 0x21641c183ef07da)))) (q (q (q (w 0x49e5be8b4101de 0x1f7c70282f91051 0x5942b48141002e 0x5763d4896916ee) (w 0x59442e801707bd 0x7b45be80ef1682 0x5e460811d0992 0x22fc0aec11d02b9)) (q (w 0x2c485847f02d6 0x7ac0ae40418082 0x5f63df844682bb 0x3c0c8c12d079d) (w 0x235413382e70632 0x246441183a9013e 0x23520d6c4ef02fa 0x188c217820d12b2))) (w 0x14cc0e787c31a5a 0x27c2c385fd035a 0x35b 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,852055),(3,12953264180),(5,15436677160),(6,633898146196749699759182454824),(9,8412152194057900466201),(10,2535558722513586104508782158880792),(11,7084234333576745189429),(12,8486515704233505390745),(13,334878394885607737343196945078344387600436),(16,65289115531151080688779397),(17,8389353532),(18,139101979811892),(22,81923415318662),(23,326709291930512593640092604790052637179944),(24,139104327901281),(25,454899300049428509),(26,73753035317191153793925269),(27,1022420481855356980),(28,633897844186700768679728521369),(32,8486511198433310056488),(35,68726724984861),(37,2072663),(39,1044903839536783413),(41,8892362054164602585128),(42,4990007617581981817374267178803252),(43,9335133400945823973408),(44,13825794191),(45,77380144826435018595811502),(46,77380587615857228067356878),(47,6510272580),(48,1130506872912248884),(49,77379554359468629777588276),(50,17115838914499328078854072862264000537),(53,1319610221055909897),(55,1843287),(57,5192905997880127958638415274025052),(58,22541666271249),(60,9076829470707073490961),(62,1753192),(63,343036697214103452595040042334695627735093),(64,1139542651482660925),(65,5192893615155299776852430391975977),(66,563012082741321801),(67,84122438541352),(68,8560118003803140194344),(69,110510113611816),(71,79723788017704),(72,7969916788280344584325),(73,557140120994216836582844301352),(75,110510113595432),(76,53332488609865),(78,110510650499112),(79,110511187370024),(80,8486511198433310482485),(81,72846340961482984128086209),(82,68725986951200),(83,8892371097102214422729),(85,68723436593172),(88,8301958159064376705157),(89,348489191284505871409286870859534207197209),(90,5192915902912300627595436560490528),(91,8560118009300698333224),(92,2535581006341209052566378309124102),(93,77380586976267455697428521),(94,633899657243244667809957642292),(95,1013416029566959656),(97,5213057168912366278167256118657157),(98,9335137987018219847837),(99,45944494316609227370790936),(100,1843414),(101,1076457625304760400),(102,1139543211977138364),(103,1139540463198068893),(104,455606669324540664809006047284),(105,72846488364282292471103628),(106,1753184),(107,5192853998655822066064901861277724),(108,3320765254175459262470),(109,8302034753246813757597),(110,20771459321537581091506372237920403521),(112,62871743399174749788635270),(113,596752388493882877387631296552),(114,9445840978256116301996),(115,1139516819134160936),(117,125905154768936),(118,633901772789443812001715757097),(119,62128917176352),(120,4501537032622733172755),(121,4612154448320481796149),(123,9445818460806795624557),(124,1013428127551463577),(125,83573018370182),(126,61578758774856),(127,1013428677843787923),(128,727940178934704265738620092457),(129,702645114417520672),(130,1040455223410835657),(131,83571273113653),(132,7584014377),(136,1085491220020060320),(138,77380144857950869467300013),(140,238713322386694149),(143,52291945363584463420923956),(144,454916892235472925),(146,1139543211977138369),(147,508960088569323552),(148,66497856775238580838645812),(149,671110020616060956),(151,86321931657268),(152,84122639835188),(153,86321663090740),(154,633901169101698146527235145905),(155,684629066775560245),(156,9003096602489420095689),(159,9445872498503692214324),(161,37782510959200007860224032),(162,123154966913116),(163,39881505384894320892104022087489364021),(164,574473393843712303245780262932),(169,85772108046369),(171,53331481927712),(172,3579087227947159961604),(173,3689691127350883926025),(174,324294910855675929),(176,2743254388979508059410221227474920237154566184),(177,1085491219683835965),(179,8892344071654548144180),(181,123155503390753),(183,123709420994624),(184,132506655138011),(185,74357129229057803179991193),(186,1135039062928752745),(187,1008892088639037473),(188,9335065929421228400713),(189,139103321694260),(190,9335133488917090214041),(191,65288783381671362860073000),(195,2662693),(196,55616048501530842670792756),(197,414368553475940381),(198,1139543212245458996),(200,41875550220003123045259321707089403944),(201,9224371956933029240979),(202,139104396026081),(203,1139534415548571849),(204,609140252142259762632718336132),(205,1139542653361725503),(206,121508518387858),(207,15435898921),(208,10470227989),(209,1153060609204003004),(210,72846562344937014544752692),(211,131956832239721),(212,4169401060404111048753),(213,684600475848933441),(214,557138004857505635575940948008),(215,68725785714714),(216,72846082653021105854865565),(217,8781695141208057897161),(218,40047557457464136388023757319329488904),(221,10470006837),(222,9003051565391755378821),(224,76473634915636390661357620),(228,1153058959735447742),(231,132506789158952),(232,53332488618047),(233,1139543209493110836),(234,5111761501465224958596606862622853),(236,10200981525),(241,85772107948053),(251,1134992876393472020),(253,12952436760),(254,702645109652791321),(255,7969700589106730508421),(256,508960090381033489),(258,6778429445),(259,1153053461439013079),(266,53332152852505),(267,3320765255821773955076),(275,72846230253996941488062504),(278,170160791683032704197450586227685455970308),(279,1008892088639291413),(280,309515538777346040864902250521),(284,95118829191208),(285,125905692565544),(286,90718635196456),(287,1035948325315731656),(288,125905155432488),(289,557138004820607654826628096053),(290,8302034751047588880529),(291,8449478078355202277416),(292,1040450275608486089),(293,1153045214095024288),(294,40878588655868438485289975538365308936),(295,1040457422434017446),(296,279805581411845898707698786324),(297,9334881261495541506100),(298,2292184664666115913716298840080423),(300,1153052360920645836),(301,127005338427432),(302,127004801294376),(303,1130498624762978356),(305,105565531840553),(306,1013428127417245849),(308,8389271629),(314,1085473625686343855),(315,53332622893088),(316,101716034101288),(317,128104313167912),(318,101716705206312),(319,97317987360808),(320,9335137995816192155848),(321,1139536614706045121),(323,8560118009300832780328),(324,8560081975006121230376),(325,7933005276386017091636),(326,8560118009300832550952),(327,8523364150336397279385),(328,1015895),(329,4169459613796873543697),(331,288265014660677676),(334,76473413563732299668332696),(337,59380406648905),(338,1139544861647274177),(339,309519165813135863527781146644),(341,1819489987679658030),(343,77380292395884008712102088),(344,76473413563732299667996829),(345,563009331411722260),(346,619039843300095640392799936662),(349,454906997973221384),(350,70124486718678323982114856),(351,8744801627218558124072),(352,9445818460806795747517),(353,138554371768461),(357,4353895527684558233607),(358,106114751766568),(361,563000534983155748),(363,66497856833787026402918545),(364,34155733477832071730741252),(367,9445818459157528158248),(368,139103657705574),(369,106114751782952),(371,8449622213886123122823),(373,106114751537192),(375,16040190086),(378,139103053660317),(380,4362461201),(383,132506655170726),(384,132504104607784),(385,9076883578784056729640),(391,309515235844869823108145528836),(393,11419297438078174789073271549983204740350032945173),(395,128108608659496),(396,128108474212392),(397,132506789404712),(398,128108608430120),(399,106115287646248),(402,105565532651561),(403,8855301943827497320489),(404,1080992019110232105),(405,77380144655278989489971345),(406,1080992019110461481),(409,53332488675393),(410,15034024088),(411,12550823988),(412,12013690932),(413,1134992878205313048),(414,101715026550825),(415,8412616101107161956405),(418,1013398437112578076),(422,34155475169369098644045873),(423,6087988544859135189012),(425,103915459944500),(427,846777896022474804),(428,9002857885867223318580),(429,9002857885867223187508),(430,9002839868169239298100),(431,9002857882567748780084),(432,14905261979071758606377),(433,73752924114242076028510225),(434,68725987041312),(435,9445746394417134690464),(436,8560320698773867495464),(437,114907354505248),(438,53332622934033),(439,9445602257234933522472),(442,309519165997400627436425879556),(444,9445746397715736666272),(445,105014568730665),(446,138548934877277),(447,9334881253798960111668),(448,906206264896267624863316426793),(451,3984965149814021193748),(452,1139543211641413805),(456,77380587615855578330021940),(458,77378373754336014173110312),(461,1819489987679600669),(463,58337681405931764137042065),(465,463926292526833705),(474,41875570497459758352099608042295992360),(475,563012082002665501),(479,132503634845736),(481,563009333559304245),(484,4612194980714175078420),(485,106115557072948),(486,106115556941876),(487,5111761501465224981105808101122088),(489,9076811512392852299977),(491,16980549684),(492,9335151509362309562525),(493,139100905775156),(497,72845750562080487002808360),(499,309519165813126855778233597996),(500,9445746397715198877729),(505,1085494517279285288),(512,5192893615759762727192692924874888),(515,860223266982592544),(519,328069424477174746983609059757500413313064),(520,9335097462319832473640),(521,8892362086603686486152),(522,6936804518167793008680),(523,70126183868674899044253736),(524,454892702644117542),(525,9445872511701120294964),(527,9445872508950596263988),(528,9445872508951536001088),(531,869299742516346920),(539,37783101318059662709833774),(544,140753931976926),(546,1031444175261311109),(552,64987179224154252283945096),(555,508966138500735024),(556,5111771407403501709985382984646788),(558,557140121105158536195325821085),(559,59380540940361),(560,72846267147486191037251737),(562,9445872503453709426841),(564,1134990677303009301),(567,77380513806356338425209040),(568,633901471333094497890808225945),(570,633897844149807280532712071321),(572,8892375605649107067056),(573,5192905995160377000482666928652328),(574,1824011181775077452),(579,77380107928443271549296793),(586,8560320643241886621749),(588,77380144799411770893017245),(591,574474001738252496559116836999),(594,139103724904655),(595,69521536631060430337876121),(599,1080984321119551632),(603,3394565744015475679252),(604,2292179711696996158189207577559084),(605,16846012620),(606,68727664648261),(608,1085493418036633764),(610,77380329338911752434843838),(613,77380034118947329306837142),(617,9445818460258180800552),(619,42540184515161070453434489000730935469),(622,71335072812820728521039912),(624,1080987069294575772),(628,20605305822063862181305002000046735396),(631,123709487784083),(636,534852666298923245296348700805),(652,831929559901807477600748306448),(653,4026966021),(654,554003234286264358),(655,132505782591689),(659,8855504620655411175476),(687,10201784453),(691,328785314732777492),(692,292763115857379348),(693,8523395679932774555780),(695,9224444012877531635902),(697,1013422626637553797),(702,999917878962077846),(703,74357129233564152391475347),(712,55531981414425),(715,33853944789819433645621292),(716,563003285104500761),(718,257511175171498902040569094152),(719,1080943079768686617),(721,77378373727307819205763225),(723,75566055071188231870718099),(727,1040455223679312073),(743,9335065932723656401095),(745,1085491219684466845),(746,1153060608331669711),(749,9335083938325132976273),(754,53332622712861),(756,1139544861244244125),(761,1085491219885859022),(762,37783433354942791912112172),(763,68010010372119423100321844),(764,1085491219952541841),(765,218255809781777),(772,7674732831760427630725),(776,139103590424767),(786,42540407651381805589938204784939696284),(789,1842040971433844782),(793,9445872508399364046953),(794,123314270978376401320255520),(796,9076798002144060530711),(799,3984965149812410720281),(806,1062977070777794724),(813,1139543212447031489),(818,8560320698774203703348),(824,1071984270166769830),(827,4612194981816908029993),(837,9335097462319832735945),(840,463926291855745065),(843,4169401049959085973512),(861,72846562322415717403254985),(863,81915294171144),(864,8389435469),(878,8449626711987856973876),(879,77380550627777544346738844),(881,1135037413527888044),(893,67103315993873461336522897),(903,123315045791168742289932332),(908,309519165407194892369003905065),(911,9335065929415053934617),(923,4612194982366663942197),(930,6510157849),(931,130857119236286),(942,16443547700),(946,1139472285087203356),(951,14647129168576954933254),(953,1080989269927731296),(954,139103724642493),(960,1085494519158644788),(964,563017579627978772),(974,247615816471710464423462764569),(977,68010268698601747129802897),(978,1153060608667254972),(987,140753462083774),(988,68725987008577),(1002,53332622442525),(1003,562987890935029813),(1004,218254266122244),(1005,50581091942420),(1006,213858904293420),(1007,222652312633348),(1015,2535581004225109189846115557957657),(1016,596757224676844252861579206792),(1017,495221960208428173594758512681),(1018,77380587615855029379383470),(1019,4169401049959085973511),(1020,140753462059223),(1021,34156250045217882449068076),(1022,4612194960922965811241),(1024,3252503),(1025,120410953269398),(1026,3318043),(1027,1139545961830031567),(1028,1085491219684073617),(1033,2398292926556363030553),(1035,5756068777312087449624),(1036,1139511871331786804),(1037,3252519),(1040,120959232081972),(1041,8389042205),(1042,217707194990636),(1043,213861052039244),(1044,222105241501740),(1045,224854020571180),(1048,4353900032386247565359),(1050,1139545961830064353),(1053,797177268970749977),(1054,348491185633614272747026863485177120096416),(1060,3252549),(1061,468412297619251205),(1062,3318085),(1065,3252551),(1066,3318087),(1067,10469416981),(1068,222657145061452),(1070,217709342736460),(1077,3318097),(1079,97311141625888),(1082,486445941138726917),(1083,16107765865),(1084,1080990364607520792),(1085,1080990364875956252),(1086,1080990367291875392),(1090,3837377668281373466665),(1092,68010268698602296885616785),(1093,106115557081140),(1095,9335137986467725099094),(1099,18135842856281024290144260),(1101,15101321420),(1103,292763116058705949),(1106,1013428127752855750),(1107,77380144799411771899355281),(1110,900803498021822473),(1117,139101174472756),(1118,68010268680579649086038109),(1128,53327991848980),(1129,69823804979442337566736519),(1133,7896071240446439505981),(1138,68727664812092),(1142,1103503968993730758),(1143,574474001627545014367587459225),(1146,13429734148748914237484),(1148,65288783381670813104136245),(1150,4612194982366664007700),(1152,9445602261634188107936),(1153,9335133491666540486862),(1155,103908211294240),(1174,2072790),(1176,139104194666711),(1192,33853944789817235360546820),(1193,463924093772251215),(1194,16108011625),(1198,68726725247044),(1199,12953575596),(1201,534850851397385166723711402130),(1204,29139205824534),(1205,140753462083795),(1207,1044962122311327951),(1208,1013428677844287638),(1210,139103322169534),(1211,4353927054535982620742),(1212,3726679202632866930708),(1213,3579019672854781493273),(1214,139102986444852),(1216,120411020517526),(1219,132506655170695),(1221,106115288473640),(1222,70126147029229946415054908),(1223,101709120864280),(1225,8523364151435908554902),(1226,833201118925619224),(1227,73751411773994994248482868),(1233,999917878962077875),(1234,117660629925952),(1237,4612240023311276949550),(1239,122609976590540),(1241,14967038156),(1242,9002857885865813893172),(1244,968384434159108228),(1245,562985691710398512),(1246,9076811514592278274183),(1249,139104396026044),(1250,68010268680581851062206621),(1252,101715093651496),(1253,8560262140434176327816),(1254,105015844151461),(1256,498227553606683809067770071284758568566830),(1259,563003282486984729),(1260,218256615055366),(1263,1153060607593250925),(1266,4612154448318871085092),(1267,103915527053364),(1269,123709420699676),(1271,6174179347),(1272,68725651243028),(1274,68916151280438042413146153),(1275,77380144848955216427032752),(1276,126458938441830),(1278,68727060668489),(1279,1153060609338491102),(1281,28715382781590358863323156),(1282,31131979875570177766735876),(1283,6612357717889013334045957464637512),(1285,139100905914420),(1286,30226466255621554296102916),(1287,68726725287956),(1288,68723503505433),(1289,7674552683927042113669),(1290,76473634987712128386293907),(1293,68723503505428),(1296,76473634987712128990503090),(1298,53331817308189),(1301,9445602264932790042685),(1302,131956697178221),(1303,139103255052384),(1304,9445818464106941382829),(1306,16845750444),(1308,213859374194732),(1313,5192905997880718317499718518677596),(1314,633901471333153050184327233708),(1315,1139544860908855453),(1316,138001393885276),(1318,328791912607850518),(1320,15302459461),(1321,684615869347143733),(1322,563005485268607029),(1325,563000535318700057),(1326,68726725246996),(1327,4612172464368527114300),(1330,68725651431484),(1331,68725651308604),(1333,37386952409108),(1334,9003096601389707141321),(1336,563012082338611273),(1340,10469777501),(1341,4612140932571314167849),(1342,563000534983155732),(1346,77379554359465331444269084),(1347,563009333827960905),(1350,563017031214342189),(1353,35667149065325183559393312),(1354,9445818464106941358256),(1356,10469187605),(1357,9445602263833815285905),(1359,35738154770449),(1360,8523413684433733386406),(1361,8523409190731657134287),(1364,106115557081245),(1365,4612194960923569856553),(1370,68913383840948737563500569),(1371,1085473625417711668),(1373,77380144799408473029337248),(1374,37782252641724884092043308),(1377,68725986926624),(1382,126457259827241),(1383,138548934582325),(1384,6510272532),(1388,6308945942),(1389,5192853998655858959553049280380956),(1390,118207768879236),(1391,1022420481855488052),(1392,70125999554385140944257157),(1395,77380144857962415681773744),(1396,1013428677844189334),(1398,9261364535817794076873),(1400,968342097122295860),(1404,1080969473349263401),(1406,1108018015457779889),(1408,1126032413497737409),(1409,139102583783488),(1411,138548934615101),(1412,9445840983753674440876),(1414,309519165997544756919897989124),(1415,8560320643239739039769),(1416,53332488675353),(1417,1130533264211607716),(1419,972895730838110406),(1423,16107995241),(1424,131956697792617),(1426,5192905999089717960128788084482249),(1429,132506252337342),(1430,4169432557562009690129),(1431,454896551270432809),(1432,4949492321115697447272464794386473),(1433,7047444454062500708488),(1434,9002857885867223064628),(1436,4612172464368527310884),(1439,1139536614236217537),(1440,62128917159968),(1441,8892402627247341117606),(1443,1085494518890438832),(1444,609133602681357481412095959123),(1446,37387422310420),(1451,218255809839129),(1454,508942496047636512),(1456,68725651284027),(1457,106113676836880),(1459,77380587588827933050519647),(1460,139104395911375),(1461,9335160519309470924852),(1463,86321663098932),(1465,1085489570416959660),(1466,68725987065888),(1467,2147688467),(1468,3837283095438648746009),(1469,68725651243067),(1470,6510305312),(1474,1085494518689046718),(1476,972895731106570441),(1477,9445872511701321760988),(1479,14831730708),(1480,68725651234845),(1481,1126030763626258622),(1483,68725651152941),(1484,1139543212245098548),(1485,33852284393686771224117264),(1487,33853944789827131569438764),(1488,22542136057861),(1489,1819489987478298665),(1490,73752924452052736723288116),(1492,53331616145440),(1495,13423386765),(1496,328801260268757017),(1497,508942496047636509),(1498,7674498634683864121393),(1500,1139543211775811774),(1502,76171551048213166906933438),(1507,35667149065323536439697440),(1508,436900846203305999),(1510,6788964824610383667252),(1512,14160527380),(1513,66497856775238581174181940),(1514,141295566585920),(1527,1085494518957662409),(1529,328785314934104084),(1530,68723839295520),(1533,60480052568102),(1534,68724979900441),(1539,1108018014384038060),(1540,9445818460256838688944),(1541,1085494517548261569),(1546,7342259045035504115737),(1549,995384038536683655),(1551,16912228445),(1554,4612194982366664204356),(1556,981902929958609095),(1557,563012080190726176),(1561,70126110225837986101665990),(1562,77380476935390587122335950),(1563,77380587588827933520355534),(1565,9298244508218461790415),(1575,120411020517574),(1577,4990022465304342219277384483831846),(1578,563017030878896181),(1585,132506654875825),(1593,65288783381671362860032133),(1595,9445818460806728720560),(1605,53332488675408),(1616,563005483657699353),(1619,563000535318634528),(1624,62128917299217),(1625,77380144799411771899830473),(1626,139104396026076),(1628,1044962122311262409),(1630,1153058959735447774),(1646,1153043564827664539),(1648,53330676531248),(1653,1130525566757953671),(1658,1946361878),(1662,184665178586120209),(1668,1139544861982818492),(1671,1135039063399170237),(1673,4169459613797343305769),(1676,1153060607592603709),(1678,1049465172316979241),(1679,436884902144081949),(1686,72846340934460285912645768),(1692,468400752277233669),(1693,53330676514864),(1702,727944410248868925175312482310),(1703,68725986852924),(1704,123709689569481),(1712,562985691710201881),(1715,1085494519158989001),(1717,139104396042430),(1718,626473226744648405331644784657),(1727,131957302001805),(1733,436884902009765913),(1739,1139543210634780829),(1741,8301940153461960220805),(1743,126459138875433),(1744,224306882388046),(1747,5192923328738667914020240177209492),(1749,1139545961628704990),(1752,1153060606586691772),(1757,139103322218702),(1761,4169432590551519699012),(1765,68727664689229),(1773,85771571437601),(1775,1013428127752831126),(1776,77380144799411770892746909),(1779,68726725025851),(1782,292763115857453076),(1785,53332622811168),(1788,15436906601),(1799,6510329885),(1800,454892702778335252),(1803,67103352950413652806238343),(1815,68725987065921),(1816,68725986967572),(1820,9076870068535266394247),(1822,7969822190145161552008),(1824,13745237663752),(1831,1139541563112169662),(1837,1842007985816510510),(1843,436884902143983641),(1845,8389492827),(1847,88515048620080),(1855,14160723988),(1857,68723436593188),(1861,123709890871453),(1867,508942496182009897),(1868,68726725271643),(1871,4501284810151336255514),(1881,4353900032388126728239),(1882,35667149065323534828773383),(1883,53330676457501),(1884,65289927296000907107434631),(1914,132506655170758),(1920,139100905013276),(1931,217707664891948)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2076024 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x208c007819110f5 0x5f40d3817505ce 0x5d633a84ef013e 0x188c1f185cf0769) (w 0x5d429987c31966 0x1042c385fd035a 0x78c73f40418016 0x65c2ec83d30b6a)) (q (w 0x5720bac7691206 0x61c11a415d88fe 0x171c156863d087a 0xacc28d8351169a) (w 0x61e08e83a914b6 0x36ea0aec15d117d 0x1040ae419196d2 0x15041e940418016))) (q (q (w 0x5762da8e8b0ab6 0x188a020c0411215 0x6442c38533076a 0x6b62fe87c31966) (w 0x24ec093c1f3024d 0x7d6002893503c3 0x250449d84950521 0xb8424a894c843b)) (q (w 0x69c10e867d127e 0x27420fac1f50cea 0xaac72d88551126 0x8d63148a93178e) (w 0xa4413b85c10285 0x24da11bc1f3121e 0xea414889191386 0x19e411b8267872e)))) (q (q (q (w 0x295424a8944846f 0x244411b82e1129a 0x2c0fa81cf00fa 0x16d40c541f58082) (w 0x226c106861b13d6 0x34b42098401085e 0x14cc2c6809f07c6 0x61c462418b8f86)) (q (w 0x24dc0ca89190316 0x19d433e86791276 0x7d44fc806f00fa 0x61e020800b08fe) (w 0x7c50682691915 0x3f402f8ad112a6 0x24642e0854308fe 0x247448f867d0cf2))) (q (q (w 0x248c0b789a51606 0x106020800b030e 0x282a02fc6db09b9 0x2dc00d808905ba) (w 0x27c1eb831901d6 0x3a0c3c9c90b16 0xf6c40c841500aa 0x101a02ac9c9025e)) (q (w 0x1ba43838b930736 0x21744298a070dca 0x185c2f38b7d10b2 0x15446a8a790bca) (w 0x61c4898629178e 0xa2c48881df1682 0x1da423f858b1392 0x6a202ac777000a))))) (q (q (q (q (w 0x1c14202840b0336 0xba44d98b92830f 0x176c02f829f05ca 0x1ddc18c80eb0512) (w 0x118c6a6405f813a 0x17c48986290596 0xd341cd837111aa 0x20473382f105f6)) (q (w 0x20744298187072e 0x3bc454885910ba 0x24446b68b4116fa 0x1c14002847f117e) (w 0x1540b583d70eee 0x179450181aa80ab 0x80c46a8a790342 0x154005405f917e))) (q (q (w 0x2c3202ac9190082 0x8c50d8795003e 0x82458388d51a9e 0x185c26f85131152) (w 0x1e0c4888c1f0c26 0x11fc4e4828b03be 0xd7c19c800e803f 0x3ac3ae803b079e)) (q (w 0x8b4489830f0632 0x274085810f0236 0x50c45484b7072e 0x2dd45a0820109be) (w 0x244460f8203014a 0x1e0c382847f117e 0x1040058055003e 0x1d8448a401f922a)))) (q (q (q (w 0x288200fc01f00ab 0x12cc3008081827e 0x1ef40c6841b0c5e 0x2963b483d716d2) (w 0x10400589171232 0x8f4007410f803e 0x27240a7814d082e 0x4bc58389f08237)) (q (w 0x272408d81810216 0x4fe3c1809f0b16 0x329c25b831301b9 0x80c5ba84df04d2) (w 0x307c09f88bf0356 0x73c3c1847f1222 0x104005810f122e 0x242c02a8915003e))) (q (q (w 0x77c1cb886e803f 0x2724145801b016e 0x60a00dc09f0b16 0x27c2c589c90236) (w 0x43e21c8dc281bb 0x1fc2032cb7d00c9 0x6044c0812f081e 0x27c2c580dd0236)) (q (w 0x5ae0e788c1132a 0x1f20c3c10b141d 0x5f414e401f803e 0x172c09f418b8016) (w 0x24c48988d50632 0x24642fe88bf09de 0x2c1c02388d4827f 0x17f427780930337)))))) (q (q (q (q (q (w 0x246409f86b9117e 0x12842e8845c827f 0x14d404e88890422 0x4fc00541a98b0e) (w 0x10400f87050316 0x16ec3c584b8827f 0x115c55e871283eb 0x1d544cb42099cd6)) (q (w 0x1d74326864b085e 0x1c343748208845b 0xc340fa822d0d6e 0x22a41cb83ad073a) (w 0xc6438281a90b3e 0x6840fb41a981d6 0x17f448a81a90343 0x1e520d4c91902aa))) (q (q (w 0x197a0fbc59f117a 0xeb43fd865d04aa 0x18a47358de703ee 0x68451687610d82) (w 0x55438289151226 0x161c2fe89190352 0x7de35b822c8353 0x62c00581a9027d)) (q (w 0x4fe020801f0e0a 0x2e441db84bd0ff5 0x158439785451692 0x6a608b8bfd0b96) (w 0x62a09fc13f1215 0x8b6020800b014a 0x2c48b81ad117d 0x242c0d08166846f)))) (q (q (q (w 0x55448b85d30343 0x2c09f822d046e 0x11a00fc01f0082 0x1b82023c9eb11b6) (w 0x192c21f8497057e 0x1d74075831906d2 0x7e00f807c827f 0x1da433a801b0015)) (q (w 0x69c3ae80eb10fa 0x7c43c8041003e 0x4bc08d81808037 0x22fc04f858b1392) (w 0x104005801f0cea 0x38c61483e28303 0x46c4c082210a6e 0x27c2c589c901ba))) (q (q (w 0xebc0a185e481bb 0x231c0bb88b90b82 0x7c33a818101ba 0x2c00d80a51232) (w 0x2c00d816b0082 0x137c25b401b8082 0x2dd426f806481bb 0x80c33c8ac30b32)) (q (w 0x11fc4888915183e 0x255405289190016 0x6c0058041003e 0x17045328e308037) (w 0x6e00d890a80cb 0x26f44c080fb06bd 0x2c242fb85e30582 0x3ac3ae82df0982))))) (q (q (q (q (w 0x174c29985870ed2 0x37e42fe87c31966 0x19d40208955035a 0x6c116800b003e) (w 0x299c217898c8037 0x38e4aa801e814b 0x2e6408dc679126d 0x22fa0a1c04b05c2)) (q (w 0x137c3ce405380a6 0x16642a180fd16ea 0x244448785c10406 0x37e4318805301fb) (w 0x50c48c870508fe 0x6c00f80410016 0x63408d405381c6 0x29208dc04b05c2))) (q (q (w 0xefc19b8359072e 0x24444e480b706fa 0x1d740758919013e 0x29407e88be814b) (w 0x1c1433a847f0c62 0x14c08d8df91232 0x7c020800b01c6 0x6c064890b0036)) (q (w 0x8456e817e8037 0x162c4c5809f0416 0x1f542f38282803f 0x244441181e71232) (w 0xba4146402191aa 0x18443fa87b305c6 0x26e2020c7c10eee 0x1284221802f0afe)))) (q (q (q (w 0x184c27f85e70946 0x1042c5837d0c2e 0x27c4c583190ed2 0x1fa017c01b0016) (w 0x61471e82eb005a 0xbc0ef8ddb11f2 0x162c00f80411222 0xc644c5809f0ed2)) (q (w 0x19f403e800b0036 0x2d9a016c915122e 0x150430987c11712 0x208c51281e71232) (w 0xbe46a891114f2 0x2c00d801f0b16 0x7e01681a700fa 0x1f1c0378487121d))) (q (q (w 0x52200fc01b003e 0x291a016c919183e 0xb459f875b05ea 0x233a020c1d9117e) (w 0x7c020405383da 0x2444005801b0632 0x81c0d184b280ff 0x2963e08b3f0eb6)) (q (w 0x8603f80210035 0x25a40778b7d042d 0x814087807f83da 0x244448988bf0b22) (w 0x245c01081a701c7 0x255403e4021803e 0x1922010c02101fb 0x57c19d410f8632))))))) (q (q (q (q (q (q (w 0x18943a789710276 0x92c0ef821303c6 0x1da414e85fd0b0e 0x843e3806f121e) (w 0x7e00d800b003e 0x562010c2eb073d 0x18a44bc8205178e 0x7b44688b770282)) (q (w 0x50e45d80a48237 0x10fc4dc8b89162d 0xda4332813f0eae 0xf3456f89b506b2) (w 0x1d740758319063e 0xbac04e80b68293 0x31e40b80c682b3 0xdf406382011151))) (q (q (w 0x29741cb81f6818f 0x8bc4a185cb1422 0x56406388dd118e 0xc6407581430292) (w 0xc7c003800b122e 0x177a063c01b003e 0x704103883d036e 0x944be88bb07ae)) (q (w 0x50e3b487c10eee 0x344397810b1c61 0x170451689130f1a 0xc7c48b891901a3) (w 0x50c488801b003e 0x6c00f831f018e 0x25dc4a440c792aa 0x1edc37280bd129a)))) (q (q (q (w 0x3fc0d38061081a 0x133c2278151021e 0x25c402a85b509aa 0x33ac259861b114a) (w 0x1b7c6a8874d0e9e 0x81c1258625164a 0x2fc2fe85870316 0x2c3b480c70f8e)) (q (w 0x6c00f831f000e 0x1804603401f81fa 0x31dc209823b0966 0x1da43e281cf0602) (w 0x13fc07b838680c3 0x1846fc89130c2e 0x235453c822303ce 0xdbc2c580b710ae))) (q (q (w 0x22fc488898f013e 0xc0400581cf07f2 0x18600d801f0f8a 0x2dc42b8acf069d) (w 0x263c60f809f06de 0x12c1fc88bf1222 0x73c030890f0522 0x7c3e283010016)) (q (w 0x46c48940618036 0x4740aa80411bf2 0x184a05ec91500aa 0x29e40fc861701ba) (w 0x47448880bd11aa 0xa1c0458260817b 0xc040e78275016e 0x2c0e780bc816f))))) (q (q (q (q (w 0x2f6030801b003e 0x2f4487821501a9 0x34125406180c2 0x1f1400580610192) (w 0x2da006c01b003e 0x1f141808395084e 0x14dc10f4061863e 0x1be4522872315ce)) (q (w 0x1c3e28ab71116 0x1841e583cd1176 0x340e78301063e 0x2e005801b003e) (w 0x246c49080f3124d 0x245c0938910801b 0xbba00fc90b0037 0x164336866f08ee))) (q (q (w 0x18643b807c80b3 0x78205bc1270439 0x111432740bd800a 0x31e4b889810e82) (w 0x13fc35b86090c99 0xa4c388870d1152 0xa24372816d05e2 0xc5c316866d0112)) (q (w 0x1efc23240898482 0x9f45d780de81bb 0x6140ea84b3095e 0x3a2c09685730c3a) (w 0x246441188d5041a 0x16427780870112 0x17f42b58241018e 0xc5c316896f0b12)))) (q (q (q (w 0x243400580dd0ece 0x245c43b801f117e 0x246439b8912810f 0x245c59088bf01ba) (w 0x21e00f800b010e 0x21dc0aa8b0f0485 0x1cdc1214089862e 0x22459081551226)) (q (w 0x7c0058087122e 0x6f2043c0611216 0x152450a800f0482 0x1d6c20884b3053e) (w 0x974316831d0d16 0x12ca044c24f04b6 0x162c62782491396 0x31e236831d013e))) (q (q (w 0x6c4928017123d 0x3de0058087018e 0x2444005831d016d 0x2f205bc0f7010e) (w 0x3dc48880b7163e 0x127c00740b79216 0x4145748ae10a96 0x2f62c385af08da)) (q (w 0x2c043831d0192 0xa0465a4087816e 0x246424a8910816f 0x2c04380b70636) (w 0x1fe405a84b281ef 0x7cc3bb8b690f7a 0x1bcc3b389111232 0x43e00580ff8636)))))) (q (q (q (q (q (w 0x24445288c1f14cd 0x3dc08783a90f06 0x21a07bc90b010e 0x147a07fc00b01fe) (w 0xc6c2c588ef189e 0x1d4c23686f31686 0x294c488410f97de 0x21c07b810f01fe)) (q (w 0x243a07bc90b0016 0xc6c02740ff8522 0x21c00580ff1222 0x17ca027c90b01ee) (w 0x32f43a6846f12de 0x3de0b887c30bfa 0x21c18d804f0192 0x29e42b0404f8016))) (q (q (w 0x22fc48c80e710ae 0x24343a2804f14a2 0x393c0658424810f 0x262c3e086110eea) (w 0xcd448c80870a1a 0x2c48b890d10ee 0x244a043c911009e 0x24342e08a2d0546)) (q (w 0x15bc2bc81828197 0xb3413f8a350f76 0x512073c98b0846 0x262c2e0895f057a) (w 0x46e00583170416 0x19ac12d8aa901cd 0x39e10587670cda 0x39c37f8aa902c1)))) (q (q (q (w 0x32c31683170236 0x208c4c588d50416 0x243443b83350a1a 0x13c0058767122e) (w 0x21e48880870b82 0x68c30082f50bbd 0x1dd43ad8283054a 0x2464065c7c10baa)) (q (w 0x39c58f80e281cf 0x13c0438917018e 0x104516411b8016 0x208c0ec88d5141e) (w 0x2c063804f063a 0x10648880870236 0xdb4454408781fe 0x46e2f7828d05d6))) (q (q (w 0x257a096c5ef06d9 0x4b44548021057a 0x262c08d825b1552 0x192010c09f0416) (w 0x19d40108857159e 0x243c03e80610b82 0x104027800b1222 0x2c7a010c0870f06)) (q (w 0x1f40ec88bf005a 0x1e0c0058061063a 0x21c02080211222 0x1f143fc80a28043) (w 0x179c580402d8de6 0x17043c6860f0eda 0x196c27f86b71232 0xc6c48884790e3a))))) (q (q (q (q (w 0x8418087c50de6 0xe2010c04f0016 0x1063e384d3018e 0x12943ba8dbb13bd) (w 0x1963e38919067e 0x1e9452886b70c7d 0xa0c4898633032e 0x1f1c25287751b76)) (q (w 0x64c09b40878bfa 0x12cc0e1808f0efa 0x3a2c29780ad01be 0x22a403b8e40811f) (w 0xb341e88059011e 0x3a2c23d80db12be 0x244c316831712de 0x92c43b890d11fa))) (q (q (w 0x246441188d50426 0x245c0ec88bf010e 0x17f43e384d30ece 0x13c01080c90082) (w 0xc7405e40218016 0x9ec469800e8083 0x105401b83370472 0x4bc129881906fe)) (q (w 0x2c27089c907b6 0x1bfc71c404f8042 0xcdc11c800f053e 0x20641bf8415006e) (w 0x1d9c1ed812f04a6 0x246402784e11392 0x13e19a80210016 0x1d9c3168cb90111)))) (q (q (q (w 0x13fc5da4077863a 0x35fc385870d00b2 0x1b9417a8d090d6e 0xc743b381b31972) (w 0x1dc04e83db07ae 0x2ddc43a82d880b3 0x34242f386b70c2a 0xfc2da85b70b0a)) (q (w 0x57c0b289790276 0x21e488890b0406 0x19c435b86fd07b1 0xd7c11182790c82) (w 0x189c043810b006e 0x244c02c87550ea6 0x17c45483db00ee 0xc41018b411ada))) (q (q (w 0xf5c4858911117e 0x8448b87670eee 0x13c063846d063a 0x244a018c9190016) (w 0x24444868037979a 0x13446878356809f 0x1d74325864f006a 0x13c316831701d6)) (q (w 0x2c19a87831392 0x2572027c0310042 0x192c32786b7085e 0x16631680eb0eba) (w 0x2dd41f38e990fdd 0x244c30b85050a16 0x30ac02c8b1f145a 0x244445f8203183e)))))))) (q (q (q (q (q (q (q (w 0x31c3c189171216 0x2c018804f063a 0x106c12c40318042 0xd72027cb690f7a) (w 0xc0c01a829f066e 0x18b43c080eb0eba 0x243401b805f8636 0x24644e4810f1222)) (q (w 0xc43b386f3009e 0x8c201bc00b0042 0x294448981ab0a02 0x22fc4868c1f00b2) (w 0x4aa02cc90b1222 0x4aa03bc35b166a 0x1dc13c835f0266 0xfac6b088d513ce))) (q (q (w 0x1d545ba85e7177a 0x2fbc12d874d0e7e 0x16410183f31686 0xdc4858911117e) (w 0x1bcc18d804f1232 0x8400587670062 0x25c00740318ac6 0xc407f40378116)) (q (w 0x1ae40c3818880b3 0x66414f40778b82 0x4e40de83031972 0x18b43c080eb0eba) (w 0x21e1f9831b0ece 0x16401887b9121d 0xcd2018c9111216 0x1660108031000e)))) (q (q (q (w 0xd4268852706ad 0x3ac3ae864b0c9e 0xd618f862d062e 0x22601880e70015) (w 0x12cc60d80fb1005 0xf5c0e0883d0baa 0x1f043bb80251176 0x1c3b389191042)) (q (w 0x11b4010831f0112 0x9601880590016 0x4fc65c84d1162d 0x3ac3ae864b0c9e) (w 0x226236831d0c5a 0x1e0c0448b1f01a1 0xc7c02c8917004a 0x9600580210062))) (q (q (w 0x1bcc18d8a950059 0x244202cc3010f8a 0x2c0188059004a 0xda02cc061004b) (w 0x1b8412382bf0672 0x1d74325864f09a2 0xc7418f862d01d6 0x24dc58888c8806f)) (q (w 0x1e0c2e08077006e 0x1c02c891701fe 0x2c0108031063e 0xdc01a4059804a) (w 0x24d451780050ee6 0xc4010800b00b2 0xdac48c4025804a 0x2adc5b5847903be))))) (q (q (q (q (w 0x94180831b1222 0x2c3b38031063e 0x1efc02e40258042 0x129402e40318bfa) (w 0x17f43b387bf07ae 0x840128919006f 0x157c15a40598016 0x152414489c907ee)) (q (w 0xa6c15c82bf0efa 0x112401584450532 0x193c4b784d10dc2 0xc5c075875d0c96) (w 0xdc02085fd0c5a 0xae0058021004a 0x1762fe84ef0125 0x203403582bb104d))) (q (q (w 0x279447e801d0466 0x17445f8a5f075a 0x39ac0cd8a870b8e 0x29444868a2d1226) (w 0xdc59089171216 0x94010802b0082 0x9406480590016 0x1f0c4038390803b)) (q (w 0x21c13e805e8057 0x5c43b382ff044e 0x77c0df804680b3 0x1adc037816f016a) (w 0xe143e1852d0e36 0x1b8c0e482c3071e 0x28c4237871b077e 0x30ec259852d152a)))) (q (q (q (w 0x3dc015891900b2 0x1bcc18d81710f86 0x840058767003a 0x3284489401d804a) (w 0x246445f890d11aa 0x134c0208037006a 0x1c3e380bf0192 0x2c0108025003a)) (q (w 0x10241b084048017 0x2943488912803b 0x383c4858f01121a 0x116c3fb40218bce) (w 0xa0c05d8912804b 0x242c00587c1121a 0x84005801b0d2a 0x1fa010c00b0036))) (q (q (w 0x30ca015c1ed1742 0x12b423384f10b16 0x30dc4ff832d01c6 0x1da400586950506) (w 0xcb425140358f82 0x2946d8809b0a56 0x162c3e08f011152 0x1063e082070966)) (q (w 0x10478080a501c5 0x179c3018e0f1962 0x6c010890b006a 0x243c48a800b0d2a) (w 0x217200dc9170096 0x9404c85eb0ede 0x24642e08a7113fa 0x8600d890d0016)))))) (q (q (q (q (q (w 0x81c259852b01c1 0x30c22184f90152 0x5340a78169001e 0x26c37d891308a2) (w 0xbc0a28677041e 0x2c00d8c1f1232 0x96010858b003e 0x244c070843f1d71)) (q (w 0x19dc04d80af0a56 0x246401788a916c6 0x12cc707858b0016 0x179c30186011962) (w 0x8400f801b004a 0x860838918803f 0x14c4678b410055 0x6c00f8020804b))) (q (q (w 0x27ba00dc91501fa 0x6c48b401f8226 0xa9c38c81f48037 0x1a0c3c48a8d04a2) (w 0x2e453e402b8156 0x1a0c52681410056 0xbe0f48cfc8057 0x2e3a00dc01b1221)) (q (w 0x17a45c58b4910ae 0x5f415786e505da 0x1da43df8dab12ea 0x227a01ac5890bfa) (w 0xd448c404183ca 0xd600d800b0d06 0x12cc74587a30031 0x824122843709b6)))) (q (q (q (w 0x8c1f683ef1152 0xea43fe8aab153e 0x17f448588d50612 0x6c34188230b12) (w 0x11d201ac00b006a 0x6c01a80f90f8e 0x1adc0678152806b 0x1b941f5870d0812)) (q (w 0x17f43b48dab12ea 0x7ac6f68812808f 0xc2402388cf08d2 0x235a023c00b0d06) (w 0x47448d81790ace 0x11c49388c102ea 0x11e01a801b0016 0x3a2c28187a31185))) (q (q (w 0x10dc3fd84db1a26 0x54c10488a10d7a 0x2a7c1f683ef03d6 0x2aac0118b5d0612) (w 0x12e2fe83a90ffa 0x246c2c3815d1111 0x235c017802b1156 0x12c460811d1046)) (q (w 0x1a0c2fe8769008e 0xbe01a801b0016 0x246414e81471219 0x92c48640478036) (w 0x22fc46a802b0426 0x11c41187c703b2 0x6c0058035005e 0x6e07e8915122e))))) (q (q (q (q (w 0xae3df83671205 0xbe48881271215 0x82c17a80ed1b4d 0x244c2ea812111aa) (w 0xbc3ba80cb0f82 0x244400586950036 0x26ac1d08e9e805f 0x13413982f7086e)) (q (w 0x1dbc1c0806d0d2e 0x71c42c885d1122 0x27f404c81d10bd6 0x1a54286861714e2) (w 0x244460f8655121a 0x2c01789190036 0x12cc0488144806b 0x162c62782490ad6))) (q (q (w 0x244460f803508da 0x244a01ac01b005e 0xa3c217843f184a 0x183c259890d09fe) (w 0x179c301860114e2 0xbc48c8c1f006a 0x2c34a801b1222 0xd64ec8896805f)) (q (w 0x140c0368455091d 0x200c23b800e808f 0x12cc3be84b30b4e 0xe843b888e48097) (w 0x5c06580e2809b 0x1a5400d8127004a 0xbc083802f0016 0x140c06c40179222)))) (q (q (q (w 0x9634a8b791762 0x7200bc017122d 0x1f643ef85691e2e 0x59409e814100e2) (w 0xe2017c1ed02be 0xe63e382190496 0x98c46a8c731151 0x208c5ae8a9f03be)) (q (w 0x14e48c83a90b12 0x244c486869d0179 0x242c029800a80b3 0x3742c4856b0072) (w 0xe600b85fd0036 0xc2474b8d190e19 0x14c03289f480a7 0x1b941f581970eb6))) (q (q (w 0x24c44ba8dbb0062 0x6c3b387bf094a 0xe40058695002e 0x11c46140319232) (w 0x10dc26d8e8b0f46 0x54c4508209006a 0xfbc1f68f1703d6 0x26ec5ae8a9f0046)) (q (w 0xc2434a87fd0a36 0x2c00b85fd0752 0x2a82023c0310072 0x2aa41e0844f1202) (w 0x6bc54d802507a2 0x5040e281cd1152 0x2fcc52681e9027a 0x84c48980590c5a))))))) (q (q (q (q (q (q (w 0x242c46a83c90f8e 0x208c45f833d03b2 0xe400b801b0016 0x243c48b80470062) (w 0x5e48b800b0212 0xc240f9805716b9 0x6e00589191222 0x6c018c0071215)) (q (w 0x3bc4bd401b802e 0x7b400580399682 0x6e488801b117e 0x1e345be83ef086d) (w 0x179c26f87b50eda 0x1024309861707d6 0x17045b083090ed2 0x2c1fc87d103e6))) (q (q (w 0xc200dc01b0f06 0x22fa00dc01b002e 0x7b445f40398072 0x2444005801b0072) (w 0xac1f58e6e8037 0x242c48c803712ea 0xc9a01cc589000e 0x3a408f80478182)) (q (w 0x2340ff8a130152 0x244c03c88a90a4a 0x6448684b3010a 0x15cc48a80070ed2) (w 0x16240978e17001e 0x281200cc4ef0bfa 0x10f413785590a8e 0x213c35c86bd06ea)))) (q (q (q (w 0xeb40fa862b0412 0x7bc17c8a9f17ea 0x11c07040538612 0x284c0548d9b023e) (w 0x25402988a90a6a 0x4400c847f12c6 0x1a540978e17001e 0x1c48584ef0bfa)) (q (w 0x2352008c589122a 0x4400ccb071766 0x242c18480390f06 0x5c005801b000e) (w 0xe43c18019041a 0x2c003890b0612 0x2e4a008c0170036 0x67437e877f071e))) (q (q (w 0x17f409481b91d16 0x12ca004c0a90012 0x11e3a7877d1546 0x279c37f8b331725) (w 0x17f404680a90012 0x15cc023813109de 0x1d741b140098b12 0x82435c8a2d00b2)) (q (w 0xbe454f8bf5075a 0x2c18480390d2a 0x1c48581ef0022 0x2445480170036) (w 0x17f4008856b002e 0x62004c01b0b12 0x83400440118f06 0x242c18480390022))))) (q (q (q (q (w 0x5c00d800b000e 0x2601b802a800f 0x2d7420483ad1e2d 0x4618481eb16ae) (w 0xae48c8019917e 0x114c6ef80d917a1 0x4f40d78025089e 0x2fcc01d81c5039a)) (q (w 0x1ec0858b6f0d7e 0x1d741a98ba4804b 0xee015890a8073 0x6c158800b000e) (w 0x30d4256845880a7 0x10a202bc7510eaa 0xd7c4af82231076 0xe63ae83cd0072))) (q (q (w 0x30d43d884f71bbd 0x244c01c87510eae 0x24544868085004a 0x1da402987c7117e) (w 0x1c2c389190bfa 0x5c00d82b10016 0x1d7402b8038804b 0x21403d89130d7e)) (q (w 0x22fc48a890d0abe 0x9409d80530f8e 0x5c2c383291232 0x1c2fe800b0ed2) (w 0x12ca012c01b0562 0x242c3e3837906ce 0x17f4005823f0056 0x9400d82b1000e)))) (q (q (q (w 0x92c3e3803a804b 0x6c00582b1004a 0x16d416b4025800e 0x33743da855b12be) (w 0x377c454874f0a82 0x2dbc5f9847703d2 0x1f1c2fe87690216 0x13340e1402b879a)) (q (w 0x17f474580db0096 0x1bf423984ca8073 0x2f4c29f404b8bfa 0x3a2c01c80db0162) (w 0x17f4486802b0096 0x392015c3cd0f8e 0x1afc08f403992be 0x4ec48688a900f6))) (q (q (w 0xac09d80750072 0x6448587c7117e 0x17f400587691232 0x6c0128037000e) (w 0x9242594019802e 0x642c389c50b5e 0x6600d85fd004a 0x96184871f1231)) (q (w 0x235c48d81170acd 0x2c45f80250057 0xaa012c0070036 0x1c01288bf0022) (w 0x7f448640258016 0x1c00588bf0057 0x6a449140378032 0x246401cc01111ae)))))) (q (q (q (q (q (w 0x92c00487c7117e 0x1da400b80370b0e 0x6c2fe800b0d2a 0xd7a004c019000e) (w 0x3c0148027120e 0x54c267849b00a2 0x12cc485861d0612 0x2ba4476854b1aa2)) (q (w 0x16bc12487c71346 0x161c125846d020a 0x5c00c8009006e 0x1c00d85fd0016) (w 0x940bd803a8013 0x2c00b801b000e 0x7ec54c8164801f 0x3c109821b115a))) (q (q (w 0x1c005801b002e 0x22fa007c00903be 0xaa478b4019800e 0x2d7420485fb165a) (w 0x242a012c927116e 0x5ec57c80250022 0x4634a81df0422 0x961f589751231)) (q (w 0x77c48583090812 0xe4005801b0012 0x17f43b480170022 0x6400785870012) (w 0x46005801b0d2a 0x57c085832506b5 0x268c47683970276 0x242c2368b5d0afa)))) (q (q (q (w 0x1c2fe80170022 0x3c2c3800903be 0x3e005801b0032 0x84c10d81030015) (w 0x1c00481df001e 0x42448789170036 0x1f62003c9170016 0x3c5c086859d00d2)) (q (w 0x80c08c8e67005e 0x2162004cd8b074a 0x3e5be81571752 0x3d42ae8e110879) (w 0x52c4ec80030a8e 0x20040eb80491be6 0x16fc21e40119092 0x7c198855d1c22))) (q (q (w 0xe00181130a8e 0x5e5dc80a71299 0x281402281db0bce 0x212c53540198fbe) (w 0x6200dc2290246 0xa4400783eb0022 0x1bbc331894c8023 0x179c2f88bb9014e)) (q (w 0xfc021803d03b6 0x24342c5801104e6 0x224c1f580070e0a 0x1045be818f1056) (w 0xc00d87df100a 0xfbc41481f3001e 0x2c78b884907da 0x99c11a81008033))))) (q (q (q (q (w 0x7cc205800f0032 0x20a400387051222 0x3c5c40d83ed07de 0x95a00cc00b0522) (w 0x206c41480110002 0x13044c98d9e8023 0x136c2ae84b30a82 0x368421e8223068e)) (q (w 0x26043098df304da 0x1c09d81d7007e 0x162c005868f0d32 0x138c0ed814b0002) (w 0x179c30986151b42 0x63c2c58011002e 0xc2058b7d121a 0xfac00381f31d6e))) (q (q (w 0x3c5c42488011056 0xfb41f78829100a 0x2c34c86830522 0x250c6b5893e8003) (w 0x9c000890e804f 0xfac00380190d06 0x1572000c00b0522 0x8a41a38df3087a)) (q (w 0x5c20c826f0bce 0x1c486858b0022 0x3c001818f07d6 0xe9c5be8f171092) (w 0x201400581f30816 0x461f683ef1052 0x24ca00bc88f1231 0x1a640038acd1ad6)))) (q (q (q (w 0x35ac4a440198016 0x2c34780071b3e 0xa46b380548053 0x9c00b80110032) (w 0x1c00087290ec2 0x24b2000c29107d6 0xef2008c0071772 0x24440f9840b0bca)) (q (w 0x9e48c80110bce 0x20dc0138001117d 0x61f683eb1472 0x9e1d28d3b1221) (w 0x102c309839703a5 0x179c003891103e6 0x401389190022 0x24488400187d6))) (q (q (w 0x359c05040098016 0x1a0c00c8029002e 0xfe414880070012 0x270c48c40098016) (w 0x4400989108023 0xa44003840b072e 0x400481eb0016 0x365c46a400187d6)) (q (w 0x180470784b31216 0x2ee45b480098bce 0x24641488007121e 0xfac00080119222) (w 0xa44578890e8003 0x244a00bc0070e0a 0xd9423e40199ace 0xeb44148ac31c5e))))))))) (q (q (q (q (q (q (q (w 0x2452013c1f30816 0x9a00cc90d0032 0x244400083ed07de 0x8947598296804f) (w 0xa63c882d30e5a 0x141c0338419061d 0x281445482730a1e 0xa41cb83b30656)) (q (w 0x6c02681d104d2 0x242c1f5891500aa 0x170400f882311aa 0x72452484288053) (w 0x82c014802f98c6 0x17043c183eb0042 0x1f14005882311aa 0x62014c0071216))) (q (q (w 0xa434186990d1e 0x2e7a014c0070016 0x12fc11289510132 0x353c011879505a6) (w 0x275a01bc5c10a36 0x7ec485403983da 0x2c01cc0390077 0x40138029007b)) (q (w 0x2b640e582768003 0x2444000890f0bde 0x2da420d89ae8003 0x9e3b487bd1772) (w 0x1e52014c4bf0b2d 0xfe2e08d4f11ea 0x1064258d390ac1 0x170450789510ac1)))) (q (q (q (w 0x1e3c2e385968087 0x9400040458f22 0x96000806f121e 0x114c453842f0fe5) (w 0x232c46188b90dba 0x16245ab85f51192 0xff42da861b1966 0x1143c68c55075e)) (q (w 0xfb41f78f170b2e 0x12629684b50e0a 0x12e20583e90f21 0x2c2401280490015) (w 0x1edc379876d0e9a 0x1da43da877d0966 0xfac59587c30bfa 0x230a024c0070002))) (q (q (w 0x16245ab88cb08be 0x16d43c5861b1966 0x151c07889ee80a3 0x1d843148bfb140a) (w 0x3c5c02889150082 0x14b402583fd073a 0x1b9437984b30092 0x1ed43db876d0efa)) (q (w 0x2c3e187690bfa 0xfac00380011656 0x4037890f004a 0x2d1c3508134804b) (w 0x14cc3e186f30392 0x230424c88b88083 0x221c2c481df16ae 0x172c363861b0c42))))) (q (q (q (q (w 0x1c143c8878f0b6a 0x34a024c52d096a 0x242c5368b13175e 0x1b5c3a6873d1226) (w 0x7ec24c833a8097 0x14600387c31182 0xb4413782230095 0x1241cb8373052e)) (q (w 0x1ed43be84b30eda 0x17f458489191656 0xfac4ba87c30ed2 0x940378007121e) (w 0x112a024c00b0002 0x27d446b84d904be 0x34743928323056e 0x172c30d8cb30b12))) (q (q (w 0x12e36b852d0b6a 0xa5c1688bfb1229 0x18c4025879106e6 0x1db4372800b0092) (w 0x2cac3da877d0966 0x2c243db86f31232 0x25d43e187690bfa 0x1bc003890f07d6)) (q (w 0x2bb2012c001004a 0x1ed46cf8acd0e7a 0x2c3b485fd01ee 0x19d40038b2b0f86) (w 0x27e402089288093 0x2c34186990092 0x17f45844041800e 0x243c024c7c30ed2)))) (q (q (q (w 0x1bc02080250542 0x600383eb0002 0x4012cce11221 0x12f40ad86608097) (w 0x156c2b0872f0e66 0x9bc1398c53068e 0x6c0268a050832 0x14e3b085c1003e)) (q (w 0x15e3b4800b007a 0x1a6c17f86b71661 0x1c005800d0f1a 0x2fbc01e85c10f06) (w 0x2ef43a3873d0eda 0x247c02b89230de6 0x12c0088783000e 0x2c0298914801b))) (q (q (w 0x244401e8007170a 0x12c0088769001a 0x15842448042801b 0x9bc1398037068e) (w 0x6c0268a050832 0x242a021c5c1003e 0x10c48a40538096 0x1c142f385c10c1e)) (q (w 0x77c017800b000e 0x1c3e285e70c26 0x14c488803d0b82 0x360258011001a) (w 0x2dcc46a82f50711 0x1084489890b0242 0x1c145ea800b16d2 0x2da40048017000e)))))) (q (q (q (q (q (w 0x2444004c0071232 0x34a00bc04b0023 0x88c45486d1015a 0x106413781f11226) (w 0x1340218a050c2e 0x7c38289150036 0x208c46a83d10b82 0x93403680d88037)) (q (w 0x24342f885eb0916 0x5cc5f7860f089e 0x290c4b5874d09fe 0x168c00d86f3197a) (w 0xfd446a83230042 0x7c48587c516e6 0x1da4003800b1046 0x2c01c85c10f06))) (q (q (w 0x257c57e81148037 0x1c30784ff1216 0x1ebc3d685e70ed2 0x6c30086030966) (w 0x5c01289110b82 0xdea006c00d0002 0x246200bc2ff130e 0x34487401b809e)) (q (w 0x24487400d800a 0xecc1694009800a 0x2c11280090b82 0x12c4888009007a) (w 0x58c2014009801a 0x243c0048001000e 0x1f0c262400d800a 0xd62012c5fd0ed2)))) (q (q (q (w 0x1dfc5218325139a 0x11042da85890ea2 0x1bdc0888abb0f62 0x940d884b30a46) (w 0x77c1cb8b071bc2 0x1c3e184090806 0x1da43c183f90016 0x2400689bb0bfa)) (q (w 0x2430380d50002 0x11844fa841e8003 0x33465e8cb51966 0x1f0c3bb81250322) (w 0x1c48c800d8bfa 0x99406b402f8016 0x2cc48d40398bfa 0x248c021c8d70ba6))) (q (q (w 0x17f43e187b70de6 0x14c24c88d480a7 0x34411803900a2 0x94595802f0016) (w 0x14600385fd0f86 0x40a029c0011215 0xf2c031842903be 0xc402983230932)) (q (w 0x94024800b00a2 0x448785fd0f86 0x960038009000a 0xd1456d824b094d) (w 0x1f0c2c484710072 0x10c46040498bfa 0x10e2fe87c31246 0xc8c02bc33d1509))))) (q (q (q (q (w 0x124021895f07ea 0x2c003800d0f86 0xe40234043805e 0x17f465e858908e2) (w 0xfd402b40398f86 0x1a6c01c89f518c6 0x10c37980f70d76 0x342fe87c31046)) (q (w 0x36017800b000e 0x20c03d81b50965 0x1f0c2e98499121a 0x18e201cc3230bfa) (w 0xac5fe8cf50b0e 0x257c0fd803911aa 0xbc2fe876900a6 0x94005800d0062))) (q (q (w 0x40028007121e 0x305448940438012 0xfd402d890d14a2 0x1aec34d890b03f6) (w 0x3402186f301ee 0x243c2fe800b0f86 0x2400280070002 0x640034001804a)) (q (w 0x1a3c34c86830013 0x243c60f83328033 0x2a012c7831222 0x67c00540198032) (w 0x72427a84ba8087 0x1f145c28c0b1dea 0x11e485890d1226 0x11c024c0171225)))) (q (q (q (w 0x1c005868f0d32 0x402580478086 0xb6367802c8097 0x1a3c02480430001) (w 0x1bc02080070016 0x32d2000c04b0002 0x353a020cb6905ea 0xea402683c30052)) (q (w 0x3adc46a80411232 0xa631887051222 0x3e005800f0039 0x2e7c13584530919) (w 0x2d843eb8e830986 0xea401182fd1bce 0xd43968eb4803b 0xbcc00e8825008a))) (q (q (w 0x761d4851b05fa 0xbf41798029000d 0x772011c00b0002 0x2462014c5f11792) (w 0xd60038023004e 0x270c3b283971a3d 0xfac31887051232 0x8c0038911006a)) (q (w 0x1464280870e8047 0xfc1ff8ac30c2e 0x1f74415886b1106 0xd62e08b611052) (w 0xbcc17e80231222 0x1c382800b060e 0x28aa011c6310002 0x1f1401080370416))))))) (q (q (q (q (q (q (w 0x1c38288d51216 0x2c3c1800105e2 0xfe1d08b7a8043 0x15641a3815b04e1) (w 0x20c43998e311b96 0x7c3b0865f0a3a 0x7e16782c90b82 0x185c5be850710b1)) (q (w 0x20a45cd81f11586 0x1c1448a8037003e 0xfc0008b97000e 0xf400fc5c10016) (w 0x244401180110c62 0x1a44062890c8047 0x2454489891911aa 0xcbc21c84e8806f))) (q (q (w 0x8ac59788850e6a 0xa431a8858807b 0xc4028b7d031e 0x3adc01b4003801e) (w 0x3e00583f9000e 0x13c25987af0101 0x2da401383d70836 0x244400789190f7a)) (q (w 0x8c3178769000e 0x7cc28c400f87f2 0x1b0400a8ba310d6 0x2ad401a8b6114aa) (w 0xbcc18380050b82 0x155c1a8401585fa 0x3c00a8910804f 0x400387050016)))) (q (q (q (w 0xe8c39c400f8046 0xd0c02a89150c52 0x2ce416987db0f0e 0x1704005801f0456) (w 0x4e009803a803f 0x2444002800b003e 0x1f4011800f0022 0x2dc48c400f8086)) (q (w 0x1f400780071ace 0x14c405d88b2803f 0x1b4c6048721121a 0x1ef45b487f90966) (w 0x1bcc00082f10016 0xfec0014023800e 0x213472d839907fe 0x8c4a4803d0556))) (q (q (w 0x7c00783071d6e 0x2c17980070e0a 0x1bcc3b3801b0002 0xe03e8007001e) (w 0x460028011121d 0xe00880031221 0xbf401a86310029 0x82008c30705e6)) (q (w 0x4441180170c62 0x1c1400580010006 0x242a00ac007001e 0x1a6c00a81a5005a) (w 0x44487800f0de6 0x1c1400580010006 0x243200ac005000e 0x242c3e2871d0d42))))) (q (q (q (q (w 0x3cc1158b390d6e 0x3c37982f11226 0x400180110b82 0x5400387050016) (w 0x2c00880150026 0x1400080070e0a 0x9c44240038006 0x161d4822b14f6)) (q (w 0x22001c0031221 0x2c34786990caa 0x3c1488009921e 0x64001400f8006) (w 0x44012800e8023 0x244a001c003008e 0x1c3b48919106a 0x65448c400f8006))) (q (q (w 0x1bc003800f126e 0xcc01b400f8006 0x1c31883f902ce 0x3e001800f0016) (w 0x3c37989311231 0x3e03e80070006 0xc037802f121d 0x25140c88cb48023)) (q (w 0x1a3c004894d13f2 0x2c008800f0d06 0x26001806f000e 0x1f0c379817109ad) (w 0x174c486400f8532 0x15448a81bb003a 0x2400080070e0a 0x27da008c00b0006)))) (q (q (q (w 0x1cc25940138da2 0x229c2fc85d70b6a 0x22a440485390342 0x17f43b487830f86) (w 0xbc40038011002b 0x418383f90012 0x52008c0030016 0x1c1788005800a)) (q (w 0x2c18383f90012 0x4600880030002 0x1f0c37980490f6d 0xfe400480050bfa) (w 0x4178800b060e 0x1600880070006 0x19d434180f71229 0x1c001800b000a))) (q (q (w 0x142002c0030192 0xe40154009801a 0xec018890b16e6 0x17f4005800908fe) (w 0x14001806f121e 0x86c081400d800e 0x24342e9824b03be 0x243c00587c31216)) (q (w 0xc0378007000a 0x243c0048031001a 0x26001806f000a 0x242c2fe800f16e5) (w 0x14487800105e2 0x36001806f000e 0x2b34491801316e5 0x3400486831b3e)))))) (q (w 0x1f0c002890f0bfa 0x4178800300de 0x70016 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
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
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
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
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h15 h27 h28 h44 h60 h64 h81 h91 h106 h127 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u63 := (R u127 Z3211 127)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3985 u27 27) u91 91)
  have u33 := (R (R Z4051 u27 27) u91 91)
  have u97 := (R (R Z4052 u27 27) u91 91)
  have u42 := (R (R (R Z4054 u27 27) u91 91) u106 106)
  have u53 := (R (R Z4059 u27 27) u91 91)
  have u117 := (R (R Z4060 u27 27) u91 91)
  have u58 := (R u60 (R u57 (R u42 Z2949 42) 57) 60)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2076024 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3425,(R u1 Z3 1),(R u1 Z3 1)⟩,Z795,(R (R Z1627 u28 28) u160 160),(R u127 Z2420 127)⟩,⟨⟨Z164,Z3774,Z164,Z164⟩,Z1027,Z1819,(R u60 Z2655 60)⟩,⟨⟨(R u65 Z443 65),Z4041,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1195,Z2016,(R u127 Z2852 127)⟩,⟨Z615,(R u21 Z1467 21),Z2220,(R u121 Z3150 121)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3517,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z827 u79 79),Z1652,Z2485⟩,⟨⟨Z189,Z3895,Z189,Z189⟩,Z1076,Z1869,Z2679⟩,⟨⟨(R u42 Z478 42),Z4071,(R u42 Z478 42),(R u42 Z478 42)⟩,Z1222,Z2044,Z2909⟩,⟨Z677,Z1507,(R u37 Z2290 37),Z3206⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3609,(R u1 Z91 1),(R u1 Z91 1)⟩,Z925,Z1751,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨Z336,Z3925,Z336,Z336⟩,(R u85 Z1111 85),(R u37 Z1912 37),Z2770⟩,⟨⟨(R u15 Z517 15),Z4137,(R u15 Z517 15),(R u15 Z517 15)⟩,Z1293,Z2064,(R u121 Z2933 121)⟩,⟨Z722,Z1529,(R u42 Z2341 42),(R u127 Z3294 127)⟩⟩,⟨⟨⟨Z139,Z3668,Z139,Z139⟩,(R (R Z988 u81 81) u91 91),Z1785,(R Z2618 u179 179)⟩,⟨⟨Z401,Z3954,Z401,Z401⟩,(R u85 Z1158 85),(R u37 Z1961 37),(R Z2803 u117 117)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1340,(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170),(R u60 (R u57 Z3001 57) 60)⟩,⟨(R u15 Z778 15),Z1548,(R Z2378 u106 106),Z3327⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3471,(R u65 Z19 65),(R u65 Z19 65)⟩,Z814,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2437⟩,⟨⟨Z176,Z3814,Z176,Z176⟩,Z1038,Z1831,Z2659⟩,⟨⟨Z455,Z4048,Z455,Z455⟩,Z1200,Z2022,Z2875⟩,⟨(R u15 Z621 15),(R u85 Z1481 85),Z2256,Z3168⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3524,(R u65 Z64 65),(R u65 Z64 65)⟩,Z897,Z1656,(R u57 Z2490 57)⟩,⟨⟨Z284,(R (R Z3902 u27 27) u91 91),Z284,Z284⟩,(R u21 Z1081 21),(R u37 Z1879 37),Z2686⟩,⟨⟨Z488,Z4104,Z488,Z488⟩,Z1227,Z2049,(R u57 Z2921 57)⟩,⟨Z687,Z1513,(R u101 Z2311 101),Z3210⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3635,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z930 u81 81),(R (R Z1760 u97 97) u106 106),Z2588⟩,⟨⟨Z360,Z3932,Z360,Z360⟩,(R u21 Z1130 21),(R u101 Z1933 101),(R Z2777 u53 53)⟩,⟨⟨(R u15 Z530 15),Z4146,(R u15 Z530 15),(R u15 Z530 15)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u121 Z2102 121),(R u121 Z2937 121)⟩,⟨(R u15 Z729 15),Z1536,(R u42 Z2347 42),Z3304⟩⟩,⟨⟨⟨Z149,Z3691,Z149,Z149⟩,Z995,Z1797,Z2639⟩,⟨⟨Z405,(R (R Z4018 u27 27) u91 91),Z405,Z405⟩,(R u85 Z1168 85),(R u37 Z1971 37),Z2813⟩,⟨Z594,Z1437,(R (R Z2193 u44 44) u171 171),(R u127 (R u121 Z3037 121) 127)⟩,⟨(R u15 Z782 15),Z1552,Z2383,Z3353⟩⟩⟩,⟨⟨⟨⟨Z35,Z3493,Z35,Z35⟩,Z818,Z1638,(R (R Z2457 u44 44) u176 176)⟩,⟨⟨Z180,Z3824,Z180,Z180⟩,(R u21 Z1044 21),(R (R Z1844 u44 44) u164 164),Z2663⟩,⟨⟨(R u42 Z466 42),(R (R Z4056 u27 27) u91 91),(R u42 Z466 42),(R u42 Z466 42)⟩,Z1213,Z2030,(R (R Z2884 u64 64) u184 184)⟩,⟨Z650,(R u85 Z1490 85),(R (R Z2272 u106 106) u124 124),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3551,(R u65 Z68 65),(R u65 Z68 65)⟩,Z903,(R u42 Z1723 42),Z2541⟩,⟨⟨Z291,Z3909,Z291,Z291⟩,(R Z1102 u150 150),(R u101 Z1895 101),(R Z2695 u124 124)⟩,⟨⟨Z499,Z4110,Z499,Z499⟩,(R u57 Z1245 57),Z2053,(R u57 Z2925 57)⟩,⟨(R Z697 u142 142),Z1517,(R u101 Z2322 101),(R u127 Z3258 127)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3644,(R u65 Z116 65),(R u65 Z116 65)⟩,Z943,Z1770,Z2592⟩,⟨⟨Z370,Z3943,Z370,Z370⟩,(R u21 Z1140 21),(R u101 Z1937 101),Z2792⟩,⟨(R (R Z559 u79 79) u91 91),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u42 Z2122 42),(R u121 Z2941 121)⟩,⟨(R u15 Z734 15),Z1540,Z2359,(R Z3316 u124 124)⟩⟩,⟨⟨⟨Z155,Z3743,Z155,Z155⟩,(R (R Z1013 u28 28) u148 148),Z1801,Z2645⟩,⟨⟨(R u1 Z414 1),Z4026,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1182,(R u101 Z1987 101),(R (R Z2832 u53 53) u63 63)⟩,⟨Z600,Z1447,Z2203,(R u57 Z3112 57)⟩,⟨(R u15 Z786 15),(R (R Z1575 u27 27) u63 63),(R u15 Z2391 15),Z3385⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3500,(R u1 Z39 1),(R u1 Z39 1)⟩,Z822,Z1646,Z2476⟩,⟨⟨Z184,Z3868,Z184,Z184⟩,(R u85 Z1060 85),Z1865,(R u60 Z2667 60)⟩,⟨⟨Z473,(R (R Z4063 u27 27) u91 91),Z473,Z473⟩,Z1217,Z2034,Z2889⟩,⟨(R (R Z666 u69 69) u79 79),Z1501,(R u37 Z2278 37),Z3198⟩⟩,⟨⟨⟨Z87,Z3599,Z87,Z87⟩,Z920,(R u42 Z1729 42),Z2553⟩,⟨⟨(R u15 Z308 15),Z3918,(R u15 Z308 15),(R u15 Z308 15)⟩,(R u85 Z1106 85),(R u37 Z1907 37),Z2764⟩,⟨⟨(R Z510 u106 106),Z4126,(R Z510 u106 106),(R Z510 u106 106)⟩,(R u121 Z1271 121),Z2057,(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨Z718,Z1521,Z2332,(R u127 Z3262 127)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3661,(R u65 Z126 65),(R u65 Z126 65)⟩,Z968,Z1774,Z2610⟩,⟨⟨(R Z376 u136 136),Z3949,(R Z376 u136 136),(R Z376 u136 136)⟩,(R u21 Z1145 21),Z1957,Z2796⟩,⟨Z567,Z1336,(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),(R u121 Z2945 121)⟩,⟨(R (R u15 Z745 15) u143 143),Z1544,Z2371,Z3321⟩⟩,⟨⟨⟨Z160,Z3756,Z160,Z160⟩,Z1017,(R Z1813 u97 97),(R u60 Z2649 60)⟩,⟨⟨(R Z429 u137 137),(R (R Z4034 u27 27) u91 91),(R Z429 u137 137),(R Z429 u137 137)⟩,Z1190,(R u101 Z1997 101),(R u127 Z2841 127)⟩,⟨Z609,(R u21 Z1456 21),Z2214,(R u121 Z3137 121)⟩,⟨Z790,Z1606,(R u127 Z2411 127),Z3415⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3445,(R u1 Z5 1),(R u1 Z5 1)⟩,Z796,(R (R (R Z1628 u28 28) u64 64) u160 160),(R u127 Z2425 127)⟩,⟨⟨Z172,Z3810,Z172,Z172⟩,Z1028,Z1821,(R u60 Z2656 60)⟩,⟨⟨(R u65 Z447 65),Z4042,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1196,Z2017,(R Z2855 u117 117)⟩,⟨Z616,(R Z1470 u157 157),Z2221,Z3158⟩⟩,⟨⟨⟨(R Z61 u130 130),Z3519,(R Z61 u130 130),(R Z61 u130 130)⟩,Z883,Z1653,Z2486⟩,⟨⟨Z190,Z3896,Z190,Z190⟩,(R u21 Z1077 21),Z1870,Z2680⟩,⟨⟨(R u42 Z479 42),Z4072,(R u42 Z479 42),(R u42 Z479 42)⟩,Z1223,Z2045,Z2910⟩,⟨Z678,Z1510,(R u37 Z2296 37),Z3207⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3610,(R u1 Z92 1),(R u1 Z92 1)⟩,Z926,Z1754,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z3928,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u85 Z1112 85),(R u37 Z1913 37),Z2771⟩,⟨⟨(R u15 Z519 15),Z4139,(R u15 Z519 15),(R u15 Z519 15)⟩,Z1294,(R u57 (R u42 Z2067 42) 57),(R u121 Z2934 121)⟩,⟨Z723,Z1530,(R u42 Z2342 42),(R u127 Z3298 127)⟩⟩,⟨⟨⟨Z141,Z3670,Z141,Z141⟩,Z989,(R Z1787 u33 33),(R Z2619 u179 179)⟩,⟨⟨Z402,Z3957,Z402,Z402⟩,(R u85 Z1159 85),(R u37 Z1962 37),(R Z2804 u117 117)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1431,Z2170,(R u60 (R u57 Z3002 57) 60)⟩,⟨(R u15 Z779 15),Z1549,(R Z2380 u106 106),Z3328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3475,(R u65 Z21 65),(R u65 Z21 65)⟩,Z815,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2439⟩,⟨⟨Z177,Z3816,Z177,Z177⟩,Z1039,(R (R Z1839 u44 44) u164 164),Z2660⟩,⟨⟨Z459,(R (R Z4050 u27 27) u91 91),Z459,Z459⟩,Z1201,Z2025,(R (R Z2880 u64 64) u184 184)⟩,⟨(R u15 Z622 15),(R u85 Z1482 85),Z2258,Z3178⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3525,(R u65 Z65 65),(R u65 Z65 65)⟩,Z898,Z1657,(R (R (R Z2511 u17 17) u33 33) u53 53)⟩,⟨⟨Z285,Z3903,Z285,Z285⟩,(R u21 Z1082 21),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2689⟩,⟨⟨Z491,Z4105,Z491,Z491⟩,Z1228,Z2050,(R u57 Z2922 57)⟩,⟨Z689,Z1514,(R u101 Z2313 101),(R u127 Z3246 127)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3637,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z932 u81 81),(R (R Z1762 u97 97) u106 106),Z2589⟩,⟨⟨Z363,Z3933,Z363,Z363⟩,(R u21 Z1131 21),(R u101 Z1934 101),(R Z2778 u53 53)⟩,⟨⟨(R Z536 u27 27),Z4150,(R Z536 u27 27),(R Z536 u27 27)⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u121 Z2106 121),(R u121 Z2938 121)⟩,⟨(R u15 Z730 15),Z1537,(R u42 Z2348 42),Z3305⟩⟩,⟨⟨⟨Z150,Z3694,Z150,Z150⟩,Z1001,Z1798,Z2641⟩,⟨⟨Z406,Z4019,Z406,Z406⟩,(R u85 Z1169 85),(R u37 Z1972 37),Z2816⟩,⟨Z596,(R (R Z1442 u91 91) u124 124),(R (R Z2194 u44 44) u171 171),(R u121 Z3039 121)⟩,⟨(R u15 Z783 15),Z1553,(R u15 Z2386 15),Z3359⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3495,(R u1 Z36 1),(R u1 Z36 1)⟩,Z819,Z1641,(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨Z181,Z3825,Z181,Z181⟩,(R u21 Z1046 21),Z1845,(R u60 Z2664 60)⟩,⟨⟨(R u42 Z469 42),(R (R Z4057 u27 27) u91 91),(R u42 Z469 42),(R u42 Z469 42)⟩,Z1214,Z2031,(R (R Z2885 u64 64) u184 184)⟩,⟨Z651,(R u85 Z1493 85),(R (R Z2273 u106 106) u124 124),(R (R Z3183 u58 58) u190 190)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3553,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z904 u17 17),Z1724,Z2547⟩,⟨⟨Z293,Z3910,Z293,Z293⟩,(R u85 Z1103 85),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R Z2697 u124 124)⟩,⟨⟨Z502,Z4112,Z502,Z502⟩,(R u57 Z1254 57),Z2054,(R u57 Z2926 57)⟩,⟨Z698,Z1518,Z2325,(R u127 Z3259 127)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3645,(R u65 Z117 65),(R u65 Z117 65)⟩,Z946,Z1771,Z2593⟩,⟨⟨Z371,Z3944,Z371,Z371⟩,(R u21 Z1141 21),(R u101 Z1938 101),Z2793⟩,⟨(R (R Z564 u79 79) u91 91),Z1328,(R u42 Z2124 42),(R u121 Z2942 121)⟩,⟨(R u15 Z735 15),Z1541,Z2365,Z3317⟩⟩,⟨⟨⟨Z156,Z3746,Z156,Z156⟩,(R (R Z1014 u28 28) u148 148),Z1808,Z2646⟩,⟨⟨(R u1 Z415 1),Z4027,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1187,(R u101 Z1988 101),(R u127 Z2837 127)⟩,⟨Z601,(R u21 Z1449 21),Z2204,(R u57 Z3124 57)⟩,⟨(R u15 Z787 15),(R u127 Z1583 127),(R u15 Z2395 15),Z3388⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3501,(R u1 Z42 1),(R u1 Z42 1)⟩,Z823,Z1647,Z2482⟩,⟨⟨Z185,Z3870,Z185,Z185⟩,(R u85 Z1062 85),Z1866,Z2674⟩,⟨⟨(R u42 Z474 42),Z4067,(R u42 Z474 42),(R u42 Z474 42)⟩,Z1219,Z2035,Z2906⟩,⟨(R (R Z668 u69 69) u79 79),Z1503,(R u37 Z2284 37),Z3199⟩⟩,⟨⟨⟨Z88,Z3601,Z88,Z88⟩,Z922,(R u42 Z1732 42),Z2557⟩,⟨⟨(R u15 Z317 15),Z3922,(R u15 Z317 15),(R u15 Z317 15)⟩,(R u85 Z1107 85),(R u37 Z1908 37),Z2765⟩,⟨⟨Z512,Z4129,Z512,Z512⟩,(R u121 Z1280 121),Z2058,(R u121 Z2930 121)⟩,⟨Z719,Z1524,(R u42 Z2335 42),(R u127 Z3263 127)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3663,(R u65 Z128 65),(R u65 Z128 65)⟩,Z969,Z1775,Z2613⟩,⟨⟨(R Z377 u136 136),Z3951,(R Z377 u136 136),(R Z377 u136 136)⟩,(R Z1154 u151 151),Z1958,Z2797⟩,⟨Z576,Z1337,(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170),(R u121 Z2977 121)⟩,⟨(R (R u15 Z746 15) u143 143),Z1545,Z2375,Z3322⟩⟩,⟨⟨⟨Z161,Z3765,Z161,Z161⟩,Z1019,(R Z1814 u97 97),Z2650⟩,⟨⟨(R u65 Z434 65),Z4035,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1191,(R u101 Z1998 101),Z2842⟩,⟨Z612,(R u21 Z1458 21),Z2217,(R u121 Z3138 121)⟩,⟨Z792,Z1608,Z2413,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3447,(R u1 Z9 1),(R u1 Z9 1)⟩,Z797,(R (R (R Z1629 u28 28) u64 64) u160 160),(R Z2430 u79 79)⟩,⟨⟨Z174,Z3811,Z174,Z174⟩,Z1036,Z1822,Z2657⟩,⟨⟨(R u65 Z449 65),Z4043,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1197,Z2019,Z2859⟩,⟨Z617,(R u85 Z1475 85),Z2222,Z3166⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3521,(R u65 Z62 65),(R u65 Z62 65)⟩,Z894,Z1654,Z2487⟩,⟨⟨(R Z271 u5 5),Z3900,(R Z271 u5 5),(R Z271 u5 5)⟩,(R u21 Z1078 21),(R u37 Z1873 37),Z2683⟩,⟨⟨Z480,Z4075,Z480,Z480⟩,Z1225,Z2046,Z2911⟩,⟨Z683,Z1511,(R Z2299 u173 173),Z3208⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3613,(R u1 Z100 1),(R u1 Z100 1)⟩,Z927,Z1757,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨Z354,Z3930,Z354,Z354⟩,Z1128,(R u37 Z1914 37),(R Z2774 u53 53)⟩,⟨⟨Z521,Z4141,Z521,Z521⟩,Z1296,(R u57 (R u42 Z2070 42) 57),(R u121 Z2935 121)⟩,⟨(R u15 Z725 15),Z1532,Z2345,(R u127 Z3299 127)⟩⟩,⟨⟨⟨Z146,Z3689,Z146,Z146⟩,Z990,(R Z1788 u33 33),Z2627⟩,⟨⟨Z403,Z3959,Z403,Z403⟩,(R u85 Z1166 85),(R u37 Z1969 37),Z2806⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1432,Z2188,(R u57 Z3013 57)⟩,⟨(R u15 Z780 15),Z1550,(R Z2381 u106 106),Z3351⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3488,(R u65 Z25 65),(R u65 Z25 65)⟩,Z816,Z1635,Z2444⟩,⟨⟨Z178,Z3817,Z178,Z178⟩,Z1040,(R (R Z1842 u44 44) u164 164),(R u60 Z2661 60)⟩,⟨⟨Z462,(R (R Z4053 u27 27) u91 91),Z462,Z462⟩,Z1202,Z2028,(R (R Z2881 u64 64) u184 184)⟩,⟨(R u15 Z634 15),(R u85 Z1484 85),Z2267,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3545,(R u65 Z66 65),(R u65 Z66 65)⟩,Z899,Z1658,(R u121 Z2516 121)⟩,⟨⟨Z287,Z3906,Z287,Z287⟩,(R u21 Z1083 21),(R u101 Z1889 101),Z2692⟩,⟨⟨Z496,Z4106,Z496,Z496⟩,Z1230,Z2051,(R u57 Z2923 57)⟩,⟨(R Z692 u142 142),Z1515,(R u101 Z2317 101),(R u127 Z3247 127)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3639,(R u1 Z104 1),(R u1 Z104 1)⟩,Z936,(R (R Z1763 u97 97) u106 106),Z2590⟩,⟨⟨Z364,Z3936,Z364,Z364⟩,(R u21 Z1132 21),(R u101 Z1935 101),Z2790⟩,⟨⟨Z542,Z4152,Z542,Z542⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u121 Z2109 121),(R u121 Z2939 121)⟩,⟨(R u15 Z731 15),Z1538,Z2353,Z3306⟩⟩,⟨⟨⟨Z151,Z3696,Z151,Z151⟩,(R (R Z1010 u28 28) u148 148),Z1799,Z2642⟩,⟨⟨(R u1 Z408 1),Z4022,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1170 85),(R u101 Z1985 101),(R (R Z2827 u53 53) u63 63)⟩,⟨Z597,(R (R Z1444 u91 91) u124 124),Z2198,Z3105⟩,⟨(R u15 Z784 15),(R u15 Z1556 15),Z2387,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3496,(R u1 Z37 1),(R u1 Z37 1)⟩,Z820,Z1642,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨Z182,Z3854,Z182,Z182⟩,(R u21 Z1050 21),Z1851,(R u60 Z2665 60)⟩,⟨⟨Z471,(R (R Z4058 u27 27) u91 91),Z471,Z471⟩,Z1215,Z2032,Z2886⟩,⟨Z654,Z1496,(R (R Z2275 u106 106) u124 124),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3560,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z906 u17 17),(R u42 Z1726 42),Z2548⟩,⟨⟨(R Z296 u69 69),Z3914,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1104 85),Z1905,(R Z2698 u124 124)⟩,⟨⟨(R Z507 u106 106),Z4124,(R Z507 u106 106),(R Z507 u106 106)⟩,(R (R Z1256 u17 17) u27 27),Z2055,(R u57 Z2927 57)⟩,⟨Z700,Z1519,Z2329,(R u127 Z3260 127)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3649,(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R Z957 u17 17) u27 27),Z1772,Z2594⟩,⟨⟨Z373,(R (R Z3945 u27 27) u91 91),Z373,Z373⟩,(R u21 Z1142 21),(R u101 Z1939 101),Z2794⟩,⟨Z565,Z1331,(R u42 Z2126 42),(R u121 Z2943 121)⟩,⟨(R u15 Z741 15),Z1542,Z2369,Z3318⟩⟩,⟨⟨⟨Z158,Z3747,Z158,Z158⟩,(R (R Z1015 u28 28) u148 148),Z1809,Z2647⟩,⟨⟨(R u1 Z420 1),Z4030,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1188,(R u101 Z1995 101),Z2839⟩,⟨Z602,(R u21 Z1452 21),Z2207,(R (R Z3129 u53 53) u63 63)⟩,⟨Z788,(R u127 Z1588 127),(R u15 Z2400 15),Z3390⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3505,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z824 u79 79),Z1648,Z2483⟩,⟨⟨Z186,Z3871,Z186,Z186⟩,(R u85 Z1066 85),Z1867,Z2676⟩,⟨⟨(R u42 Z475 42),Z4069,(R u42 Z475 42),(R u42 Z475 42)⟩,Z1220,Z2042,Z2907⟩,⟨(R (R Z670 u69 69) u79 79),Z1504,(R u37 Z2285 37),Z3204⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3602,(R u1 Z89 1),(R u1 Z89 1)⟩,Z923,(R Z1735 u33 33),Z2560⟩,⟨⟨(R Z323 u5 5),Z3923,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1108 85),(R u37 Z1910 37),Z2767⟩,⟨⟨(R u15 Z513 15),Z4133,(R u15 Z513 15),(R u15 Z513 15)⟩,(R (R Z1282 u81 81) u91 91),Z2059,(R u121 Z2931 121)⟩,⟨Z720,Z1525,(R u42 Z2336 42),(R u127 Z3292 127)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3665,(R u65 Z129 65),(R u65 Z129 65)⟩,Z972,Z1782,(R Z2615 u179 179)⟩,⟨⟨(R Z379 u136 136),Z3952,(R Z379 u136 136),(R Z379 u136 136)⟩,(R u85 Z1156 85),(R u37 Z1959 37),Z2798⟩,⟨(R (R Z587 u44 44) u140 140),Z1338,(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),(R u121 Z2979 121)⟩,⟨(R (R u15 Z748 15) u143 143),Z1546,(R Z2376 u106 106),Z3323⟩⟩,⟨⟨⟨Z162,Z3769,Z162,Z162⟩,Z1020,(R Z1817 u97 97),(R u60 Z2652 60)⟩,⟨⟨(R u65 Z437 65),Z4038,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1193,(R u101 Z2000 101),(R u127 Z2849 127)⟩,⟨Z613,(R u21 Z1462 21),Z2218,(R u127 (R u121 Z3143 121) 127)⟩,⟨Z793,Z1609,(R u127 Z2414 127),Z3418⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3449,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z803,(R (R Z1630 u64 64) u160 160),Z2435⟩,⟨⟨Z175,Z3813,Z175,Z175⟩,Z1037,Z1825,(R u60 Z2658 60)⟩,⟨⟨(R u65 Z450 65),Z4046,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1199,Z2020,Z2869⟩,⟨(R u15 Z619 15),(R u85 Z1478 85),Z2254,Z3167⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3522,(R u65 Z63 65),(R u65 Z63 65)⟩,Z896,Z1655,Z2488⟩,⟨⟨(R Z272 u5 5),Z3901,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u21 Z1080 21),(R u37 Z1875 37),Z2685⟩,⟨⟨Z486,Z4077,Z486,Z486⟩,Z1226,Z2048,(R u57 Z2919 57)⟩,⟨Z684,Z1512,(R u101 Z2304 101),Z3209⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3632,(R u1 Z101 1),(R u1 Z101 1)⟩,Z929,(R (R Z1759 u97 97) u106 106),Z2579⟩,⟨⟨Z359,Z3931,Z359,Z359⟩,Z1129,(R u101 Z1932 101),(R Z2776 u53 53)⟩,⟨⟨(R u15 Z525 15),Z4144,(R u15 Z525 15),(R u15 Z525 15)⟩,Z1305,(R u57 (R u42 Z2074 42) 57),(R u121 Z2936 121)⟩,⟨(R u15 Z728 15),Z1533,(R u42 Z2346 42),(R u127 Z3300 127)⟩⟩,⟨⟨⟨Z147,Z3690,Z147,Z147⟩,Z992,Z1796,Z2632⟩,⟨⟨Z404,Z4017,Z404,Z404⟩,(R u85 Z1167 85),(R u37 Z1970 37),Z2812⟩,⟨Z592,Z1434,(R (R Z2191 u44 44) u171 171),(R u127 (R u121 Z3036 121) 127)⟩,⟨(R u15 Z781 15),Z1551,Z2382,Z3352⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3491,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z817,Z1636,(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨Z179,Z3823,Z179,Z179⟩,Z1041,(R (R Z1843 u44 44) u164 164),(R u60 Z2662 60)⟩,⟨⟨(R u42 Z463 42),(R (R Z4055 u27 27) u91 91),(R u42 Z463 42),(R u42 Z463 42)⟩,Z1206,Z2029,(R Z2882 u184 184)⟩,⟨(R Z643 u5 5),(R u85 Z1487 85),(R (R Z2270 u106 106) u124 124),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3547,(R u65 Z67 65),(R u65 Z67 65)⟩,Z901,Z1712,(R (R (R Z2537 u81 81) u97 97) u117 117)⟩,⟨⟨Z288,Z3908,Z288,Z288⟩,(R u21 Z1085 21),(R u101 Z1891 101),(R Z2694 u124 124)⟩,⟨⟨Z497,Z4107,Z497,Z497⟩,(R u57 Z1242 57),Z2052,(R u57 Z2924 57)⟩,⟨(R Z695 u142 142),Z1516,(R u101 Z2320 101),(R u127 Z3257 127)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3641,(R u65 Z115 65),(R u65 Z115 65)⟩,Z942,Z1765,Z2591⟩,⟨⟨Z369,Z3938,Z369,Z369⟩,(R u21 Z1133 21),(R u101 Z1936 101),Z2791⟩,⟨⟨Z547,Z4163,Z547,Z547⟩,(R (R Z1313 u58 58) u154 154),(R (R Z2112 u97 97) u106 106),(R u121 Z2940 121)⟩,⟨(R u15 Z733 15),Z1539,Z2358,Z3310⟩⟩,⟨⟨⟨Z152,Z3742,Z152,Z152⟩,(R (R Z1011 u28 28) u148 148),Z1800,Z2644⟩,⟨⟨(R u1 Z411 1),Z4025,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u85 Z1171 85),(R u101 Z1986 101),(R (R Z2830 u53 53) u63 63)⟩,⟨Z599,(R (R Z1445 u91 91) u124 124),Z2201,(R u57 Z3111 57)⟩,⟨(R u15 Z785 15),(R u15 Z1561 15),(R u15 Z2389 15),Z3380⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3498,(R u1 Z38 1),(R u1 Z38 1)⟩,Z821,Z1645,(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨Z183,Z3866,Z183,Z183⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z1859,Z2666⟩,⟨⟨(R u42 Z472 42),(R (R Z4061 u27 27) u91 91),(R u42 Z472 42),(R u42 Z472 42)⟩,Z1216,Z2033,Z2888⟩,⟨(R (R Z665 u69 69) u79 79),Z1500,Z2276,Z3193⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3598,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z908 u17 17),(R u42 Z1727 42),Z2551⟩,⟨⟨(R Z297 u69 69),Z3916,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u85 Z1105 85),(R u37 Z1906 37),Z2753⟩,⟨⟨(R Z509 u106 106),Z4125,(R Z509 u106 106),(R Z509 u106 106)⟩,(R u121 Z1268 121),Z2056,(R u57 Z2928 57)⟩,⟨Z710,Z1520,(R u42 Z2330 42),(R u127 Z3261 127)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3651,(R u65 Z125 65),(R u65 Z125 65)⟩,(R (R Z962 u17 17) u27 27),Z1773,Z2606⟩,⟨⟨(R Z375 u136 136),Z3946,(R Z375 u136 136),(R Z375 u136 136)⟩,(R u21 Z1144 21),(R u101 Z1941 101),Z2795⟩,⟨Z566,Z1335,(R u42 Z2135 42),(R u121 Z2944 121)⟩,⟨(R u15 Z743 15),Z1543,Z2370,Z3319⟩⟩,⟨⟨⟨Z159,Z3749,Z159,Z159⟩,Z1016,Z1811,Z2648⟩,⟨⟨(R u1 Z421 1),Z4032,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1189,(R u101 Z1996 101),(R u127 Z2840 127)⟩,⟨Z604,(R u21 Z1455 21),Z2211,(R u127 (R u121 Z3132 121) 127)⟩,⟨Z789,(R (R Z1600 u79 79) u91 91),Z2409,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3506,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z825 u79 79),Z1650,Z2484⟩,⟨⟨Z187,Z3872,Z187,Z187⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z1868,Z2677⟩,⟨⟨(R u42 Z477 42),Z4070,(R u42 Z477 42),(R u42 Z477 42)⟩,Z1221,Z2043,Z2908⟩,⟨Z671,Z1506,(R u37 Z2287 37),Z3205⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3604,(R u1 Z90 1),(R u1 Z90 1)⟩,Z924,Z1750,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨Z333,(R (R Z3924 u27 27) u91 91),Z333,Z333⟩,(R u85 Z1109 85),(R u37 Z1911 37),Z2768⟩,⟨⟨Z516,Z4134,Z516,Z516⟩,Z1288,Z2060,(R u121 Z2932 121)⟩,⟨Z721,Z1527,(R u42 Z2340 42),(R u127 Z3293 127)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3666,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R Z983 u81 81) u91 91),Z1784,(R Z2616 u179 179)⟩,⟨⟨Z400,Z3953,Z400,Z400⟩,(R u85 Z1157 85),(R u37 Z1960 37),(R Z2802 u117 117)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1339,(R (R (R u42 Z2142 42) u58 58) u170 170),(R u121 Z2981 121)⟩,⟨Z777,Z1547,(R Z2377 u106 106),Z3325⟩⟩,⟨⟨⟨Z163,Z3773,Z163,Z163⟩,Z1021,Z1818,Z2653⟩,⟨⟨(R u65 Z441 65),Z4040,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1194,Z2011,(R u127 Z2850 127)⟩,⟨Z614,(R u21 Z1464 21),Z2219,(R u127 (R u121 Z3144 121) 127)⟩,⟨Z794,Z1620,(R u127 Z2416 127),Z3420⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
