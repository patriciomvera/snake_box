import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s1884193 : Store4 := (node (node (node (node (node (lf 57349) (lf 62125695672361) (lf 8191327264458147414166) (lf 3162371)) (node (lf 29139004497941) (lf 4228341811) (lf 14967038159) (lf 3244351)) (node (lf 1302559) (lf 1613893) (lf 7047258153) (lf 83572547584016)) (node (lf 55528894341157) (lf 7315628109) (lf 1007715) (lf 98967321215016))) (node (node (lf 40133315338247) (lf 3959873587) (lf 8255168603) (lf 3326221)) (node (lf 118209782210711) (lf 68723839311917) (lf 9445746397716005191840) (lf 3244363)) (node (lf 35736342749213) (lf 56630687899719) (lf 132506789159081) (lf 1245208)) (node (lf 1384489) (lf 7449862223) (lf 2023607) (lf 131953475846196))) (node (node (lf 110512261177481) (lf 1098981675520925844) (lf 8389369933) (lf 3326241)) (node (lf 119309428007049) (lf 35738356244535) (lf 130307766132933) (lf 3211615)) (node (lf 53330676293649) (lf 40136939708425) (lf 132507057823949) (lf 100066027552796)) (node (lf 1044936280432255112) (lf 62127843385361) (lf 68727664902236) (lf 138551351017536))) (node (node (lf 44533509398543) (lf 101717107974297) (lf 53332689936415) (lf 3309867)) (node (lf 1286173) (lf 1581121) (lf 1108016365787996358) (lf 3309933)) (node (lf 88521223381137) (lf 8560262142083443753096) (lf 131957436235982) (lf 123155906297886)) (node (lf 7449485359) (lf 132505178546321) (lf 1153058960071049406) (lf 131956697071716)))) (node (node (node (lf 1409359877) (lf 62126769446953) (lf 9076798001593970114710) (lf 3252619)) (node (lf 3556974613) (lf 4501284810151336230938) (lf 1843297) (lf 3178821)) (node (lf 52231030448159) (lf 4899512325) (lf 62129453998121) (lf 92368640737296)) (node (lf 10773348927599370608644) (lf 14832738501) (lf 2023669) (lf 123156577386536))) (node (node (lf 13745036271621) (lf 1482805) (lf 14967070931) (lf 3178773)) (node (lf 18143619751945) (lf 68723570810909) (lf 6913040483) (lf 3178833)) (node (lf 53328528793625) (lf 56630687883271) (lf 1941613) (lf 105563317338136)) (node (lf 26940786647049) (lf 14966972615) (lf 2056315) (lf 117659958689846))) (node (node (lf 109962438312073) (lf 34638307680295) (lf 139103322218715) (lf 3260709)) (node (lf 7969822190145161576584) (lf 35738356146207) (lf 134155989721284) (lf 3318163)) (node (lf 87046201075363972919820304) (lf 468414498119122952) (lf 138554573168844) (lf 123155772080156)) (node (lf 163831125229612) (lf 101553901283135817486237712) (lf 68726725247036) (lf 126457259802696))) (node (node (lf 2951695233922430500872) (lf 106115288703145) (lf 12913148743045081579550) (lf 3309873)) (node (lf 51129505521685) (lf 292768064666468384) (lf 135255904018630) (lf 3244399)) (node (lf 123705863938193) (lf 181425459019852) (lf 508967238281003056) (lf 138549069316126)) (node (lf 7449600047) (lf 6241689621) (lf 1126035162746568894) (lf 138554572243056)))) (node (node (node (lf 2483200005) (lf 106114751733905) (lf 123709622395033) (lf 3350935)) (node (lf 83417800140907063963435012) (lf 68723839311931) (lf 53332555735073) (lf 3342661)) (node (lf 88521357615255) (lf 11953940561512800755716) (lf 128108608659657) (lf 109960827043856)) (node (lf 30239321546759) (lf 14832738445) (lf 2023635) (lf 138549740404776))) (node (node (lf 40133852274697) (lf 33538661720085) (lf 6510321755) (lf 3293461)) (node (lf 17593863929864) (lf 95509714816837451367415836) (lf 59930162520101) (lf 3293521)) (node (lf 35736342732825) (lf 118211393167559) (lf 68727060930637) (lf 125354526933016)) (node (lf 468400752277356552) (lf 16040714383) (lf 1702428837122097210) (lf 131953610063926))) (node (node (lf 13691486349) (lf 4161200166) (lf 139103322218653) (lf 3227943)) (node (lf 50029859676187) (lf 11732417495893935505438) (lf 61029808365607) (lf 3228003)) (node (lf 106113677910173) (lf 128107132035271) (lf 62129856897071) (lf 138548935098396)) (node (lf 4094009381) (lf 132505178595473) (lf 9445872513900345131228) (lf 125358687682646))) (node (node (lf 7674638256168252833928) (lf 864792845495992472) (lf 123710025162959) (lf 3277107)) (node (lf 2213753419977885646860) (lf 35738154827808) (lf 7584161895) (lf 3342703)) (node (lf 123708011454617) (lf 14631420108) (lf 132507192107217) (lf 1572928)) (node (lf 35737416622121) (lf 6174572564) (lf 17248952545) (lf 35737416622121)))) (node (node (node (lf 4764803079) (lf 131954281685160) (lf 123159866572952) (lf 3293449)) (node (lf 12080873621) (lf 35738221977645) (lf 53332488618016) (lf 3260743)) (node (lf 8191210140627843072142) (lf 15302492357) (lf 128108608430249) (lf 126453501706256)) (node (lf 56628540137479) (lf 6376005711) (lf 16980549813) (lf 117659824472116))) (node (node (lf 79791760533807327459983364) (lf 32988905898004) (lf 6510321741) (lf 3326235)) (node (lf 101715631349909) (lf 139100905971869) (lf 486445941139456068) (lf 3277149)) (node (lf 53330676293661) (lf 126457663258823) (lf 13429734148748914294828) (lf 86871887822876)) (node (lf 127555698294953) (lf 62128917192783) (lf 2072701) (lf 123158187999296))) (node (node (lf 113810124972175) (lf 135252279746710) (lf 53332690034775) (lf 3162411)) (node (lf 120407194837147) (lf 12953575607) (lf 495453140528414758) (lf 3342697)) (node (lf 123705863954585) (lf 7969930299079227113608) (lf 16175194343) (lf 100066161770526)) (node (lf 7315365933) (lf 123709085556881) (lf 9335178535360133824700) (lf 125359358771296))) (node (node (lf 1220629) (lf 4228358203) (lf 123710025097375) (lf 3244349)) (node (lf 121506572230805) (lf 9445602264933595545760) (lf 7584161893) (lf 3219847)) (node (lf 55528357437477) (lf 7315529805) (lf 9445818464107210014928) (lf 1867876)) (node (lf 62126769446959) (lf 712774) (lf 141304224686273) (lf 62126769446959))))) (node (node (node (node (lf 155653) (lf 35737416605713) (lf 9076798002144061571222) (lf 3187075)) (node (lf 1946361877) (lf 4228341787) (lf 122609976598687) (lf 3277119)) (node (lf 34636831121435) (lf 5167980613) (lf 57731139051561) (lf 85771570872336)) (node (lf 55528894275589) (lf 14027432133) (lf 1007667) (lf 100066832859176))) (node (node (lf 22541666164743) (lf 3691405331) (lf 549490837760466970) (lf 3211535)) (node (lf 100066162573463) (lf 68723839311901) (lf 9445746397716005126304) (lf 3260747)) (node (lf 53328528793629) (lf 47833655336967) (lf 1080992019110461608) (lf 92369177608216)) (node (lf 26940786663461) (lf 6375989263) (lf 16577781975) (lf 138550545711156))) (node (node (lf 110512261243017) (lf 134152768102548) (lf 6241755165) (lf 3178789)) (node (lf 6789122479188201341064) (lf 35738356244511) (lf 1099008067021611204) (lf 3244383)) (node (lf 87045020344130017658339344) (lf 44535120453641) (lf 139104396091597) (lf 105563585773596)) (node (lf 385069) (lf 62128917192721) (lf 68727664902204) (lf 117661166649416))) (node (node (lf 26940249612297) (lf 106115288719529) (lf 52232909938719) (lf 3326251)) (node (lf 33537051025429) (lf 35738356260897) (lf 135255904026855) (lf 3342701)) (node (lf 106113677893785) (lf 647245) (lf 1974385) (lf 125354929586206)) (node (lf 4228243495) (lf 132506252353681) (lf 1153058960070918334) (lf 138553766936676)))) (node (node (node (lf 2483101701) (lf 62125695639569) (lf 123709622509769) (lf 3260675)) (node (lf 1946329093) (lf 1548349) (lf 53332690051153) (lf 3227973)) (node (lf 52231030431759) (lf 6778626117) (lf 7047028777) (lf 98965710602256)) (node (lf 30239724216359) (lf 15906480325) (lf 2056437) (lf 125355600674856))) (node (node (lf 22541666164741) (lf 33538661834789) (lf 14698569883) (lf 3195157)) (node (lf 2147688468) (lf 68723570745373) (lf 194620404039779) (lf 3211601)) (node (lf 35736342749201) (lf 12027664488512367419398) (lf 68727060930661) (lf 109961363914776)) (node (lf 468400752277372964) (lf 16040714439) (lf 8389615707) (lf 123157516910646))) (node (node (lf 9887797121271134789636) (lf 34088551858214) (lf 123709890977949) (lf 3309861)) (node (lf 7969822190145161560200) (lf 34638576148511) (lf 134156258156740) (lf 3342687)) (node (lf 87046201075363972785569808) (lf 468418346611163144) (lf 138554371768524) (lf 125354795368476)) (node (lf 3288703013) (lf 101553901350691461298487312) (lf 139105067180221) (lf 131954818023496))) (node (node (lf 2951695242168969052172) (lf 106115288703129) (lf 123710025195735) (lf 3326257)) (node (lf 51131384602653) (lf 35738289143856) (lf 1908841) (lf 3260783)) (node (lf 123708011454621) (lf 1695949) (lf 4169459615997977296944) (lf 1376296)) (node (lf 7449468943) (lf 753732) (lf 17249050865) (lf 7449468943)))) (node (node (node (lf 4630683653) (lf 132504104607913) (lf 123159866687688) (lf 3178761)) (node (lf 99516339658901) (lf 33539064504349) (lf 53332622934096) (lf 3162439)) (node (lf 105014032031887) (lf 125907840344261) (lf 128108608659625) (lf 117657408552976)) (node (lf 56628540153895) (lf 15906480269) (lf 2056403) (lf 100067638165556))) (node (node (lf 40134926016521) (lf 32988906012708) (lf 53332555816989) (lf 3326229)) (node (lf 88520954929301) (lf 106115557138589) (lf 55531981545509) (lf 3342673)) (node (lf 53328528777241) (lf 127008023060679) (lf 68727060930605) (lf 126454038577176)) (node (lf 128105521225897) (lf 8781650092566125265038) (lf 2072827) (lf 138550679928886))) (node (node (lf 25840603750407) (lf 104465954168982) (lf 139103053652125) (lf 3260711)) (node (lf 10404368998033204142098) (lf 11732417495893667069982) (lf 56631493189671) (lf 3309923)) (node (lf 123705863954589) (lf 128107668971721) (lf 1648379043718676558) (lf 1294366)) (node (lf 3020201997) (lf 123709085556937) (lf 9445872513900345131196) (lf 126458199326806))) (node (node (lf 1812111379) (lf 833265998702641304) (lf 15101321431) (lf 3309875)) (node (lf 3394471143134332141580) (lf 141300197695665) (lf 7047274569) (lf 3252619)) (node (lf 123708011454609) (lf 1679437) (lf 141303419347177) (lf 1638472)) (node (lf 26941189333009) (lf 1761367) (lf 17248952513) (lf 26941189333009)))) (node (node (node (lf 4764852231) (lf 3691421747) (lf 1794139) (lf 3326217)) (node (lf 100615985504407) (lf 35738221977629) (lf 123710025212113) (lf 3342663)) (node (lf 8191210140077751713934) (lf 1630279) (lf 132506789388489) (lf 138548129792016)) (node (lf 10846928735012546469894) (lf 7449747535) (lf 16443547829) (lf 123157382692916))) (node (node (lf 79791760605864921497911300) (lf 134702859460757) (lf 8389402717) (lf 3178785)) (node (lf 101715094446217) (lf 138551351550132) (lf 486445941139456036) (lf 3293533)) (node (lf 35736342700049) (lf 126458200178887) (lf 13429788193594314162220) (lf 1277980)) (node (lf 127555161366664) (lf 62128917192781) (lf 68727732019293) (lf 125357211287616))) (node (node (lf 13825605775) (lf 135252682399894) (lf 53332690034719) (lf 3195179)) (node (lf 10604478619) (lf 12953575583) (lf 468430992672604198) (lf 3178861)) (node (lf 106113677910161) (lf 8560226109437932765320) (lf 132507192058063) (lf 105563719991326)) (node (lf 3288719399) (lf 132505178579089) (lf 9445872510601273245884) (lf 126458870415456))) (node (node (lf 1677893651) (lf 4094124083) (lf 15101321375) (lf 3277117)) (node (lf 6936696433977169445004) (lf 9445602264933595480224) (lf 62129454227529) (lf 3277179)) (node (lf 29139809902597) (lf 6241755205) (lf 9445818464107209818288) (lf 1884262)) (node (lf 62125695688721) (lf 119311441748119) (lf 141304224555201) (lf 62125695688721))))) (node (node (node (node (lf 155655) (lf 62126769446957) (lf 9076770979996205891734) (lf 3195139)) (node (lf 29138736029701) (lf 8254906427) (lf 14967038111) (lf 3326271)) (node (lf 52229017165851) (lf 55530505183301) (lf 7584161865) (lf 86871082516496)) (node (lf 10773132750418941878276) (lf 14832771277) (lf 811059) (lf 105564391079976))) (node (node (lf 40133852209159) (lf 3959840787) (lf 14967087323) (lf 3244303)) (node (lf 117658348617879) (lf 33538661785629) (lf 9445746397715736690848) (lf 3293515)) (node (lf 18144022437905) (lf 56629748359175) (lf 1080992019110232232) (lf 98966247473176)) (node (lf 22542605918217) (lf 14027448519) (lf 16577781943) (lf 105565330604086))) (node (node (lf 92369178460297) (lf 134153036538004) (lf 8389369885) (lf 3195173)) (node (lf 7969714099905612644488) (lf 35738356211759) (lf 134156258181349) (lf 3277151)) (node (lf 87046200935750735069642768) (lf 44535120437257) (lf 139104127590605) (lf 109961632350236)) (node (lf 483373) (lf 101553901350691461298487368) (lf 68727664771132) (lf 123158724870216))) (node (node (lf 44533509529617) (lf 106115288719513) (lf 52232641437727) (lf 3178801)) (node (lf 51131384569883) (lf 35738356162593) (lf 130857454854342) (lf 3162479)) (node (lf 123705863938201) (lf 745549) (lf 62129722499121) (lf 126454441230366)) (node (lf 3154436111) (lf 8855378520966094717072) (lf 1153058959534047422) (lf 131956831289446)))) (node (node (node (lf 4630585349) (lf 62126769446929) (lf 123709622509721) (lf 3293443)) (node (lf 3557007381) (lf 35738222026805) (lf 53332690051105) (lf 3260741)) (node (lf 279240771163602958) (lf 5167947781) (lf 108807456308923179341512744) (lf 100065222246416)) (node (lf 25841275035655) (lf 13758931085) (lf 2007251) (lf 126455112319016))) (node (node (lf 40133852209157) (lf 33538661834773) (lf 9224371956933029675162) (lf 3227925)) (node (lf 1677885448) (lf 95507501207548606221221916) (lf 1876069) (lf 3244369)) (node (lf 53330676293663) (lf 12027736546106405347334) (lf 62129722662989) (lf 117657945423896)) (node (lf 468396903785332744) (lf 13893165199) (lf 8389615675) (lf 125356540198966))) (node (node (lf 112710479126669) (lf 4161200178) (lf 139103322218701) (lf 3326245)) (node (lf 17044376608787) (lf 34638307647519) (lf 1892455) (lf 3162467)) (node (lf 88521357631641) (lf 468418346611146760) (lf 1957999) (lf 126454307012636)) (node (lf 4094042157) (lf 123709085573321) (lf 141304224653501) (lf 138551887888456))) (node (node (lf 7674638256168252850316) (lf 101716973658265) (lf 15101321435) (lf 3162419)) (node (lf 33537050976269) (lf 35738289143840) (lf 7047274597) (lf 3285391)) (node (lf 106113677861009) (lf 1794253) (lf 508967238012370992) (lf 1474612)) (node (lf 4058562945784431820814) (lf 753684) (lf 17249050849) (lf 4058562945784431820814)))) (node (node (node (lf 4630814725) (lf 132503030800529) (lf 123159866687640) (lf 3211529)) (node (lf 10470228117) (lf 68723570860085) (lf 53332622934048) (lf 3211591)) (node (lf 8191075032088930599054) (lf 13691846853) (lf 132506789404873) (lf 123154966773776)) (node (lf 56627600613383) (lf 1695823) (lf 137455464251602) (lf 105565196386356))) (node (node (lf 40134926082057) (lf 32988906012692) (lf 8389369947) (lf 3162395)) (node (lf 101715094462613) (lf 139101174472885) (lf 57731139018789) (lf 3178845)) (node (lf 35736342732817) (lf 127008023109831) (lf 68726792429645) (lf 131951596797976)) (node (lf 128105521160329) (lf 1712209) (lf 16980599003) (lf 109964048269376))) (node (node (lf 9961593105863934074886) (lf 135252682408119) (lf 1135028616763637916) (lf 3309863)) (node (lf 10404369013426501156891) (lf 11732412989545260630046) (lf 61029808136231) (lf 3342691)) (node (lf 88521357598865) (lf 119311039013001) (lf 1648379043718479918) (lf 92369580261406)) (node (lf 7315234853) (lf 132505178579145) (lf 9445872513900345000124) (lf 131955757547606))) (node (node (lf 3422724115) (lf 864792845495894168) (lf 123710025162911) (lf 3178813)) (node (lf 103914654638235) (lf 7121298999747529801888) (lf 7047274537) (lf 3187075)) (node (lf 7084274890716363292816) (lf 5436448837) (lf 132507057856721) (lf 1753174)) (node (lf 62125695688745) (lf 6308945990) (lf 17248821441) (lf 62125695688745)))) (node (node (node (lf 4765048839) (lf 3959857203) (lf 6376104027) (lf 3178765)) (node (lf 118208171548823) (lf 68723839311925) (lf 9445746397716005191888) (lf 3162443)) (node (lf 1318945) (lf 47834058006599) (lf 132506789388457) (lf 85772107743256)) (node (lf 10847144907794660253702) (lf 6375989319) (lf 2023655) (lf 125356405981236))) (node (node (lf 92919001391241) (lf 103366442524820) (lf 6510321693) (lf 3211553)) (node (lf 119307280490633) (lf 138551351550108) (lf 468429893160960036) (lf 3342685)) (node (lf 53328528744465) (lf 1646665) (lf 13429788191944442740780) (lf 92369446043676)) (node (lf 127555698237576) (lf 62128917192777) (lf 68727731888189) (lf 126456722931776))) (node (node (lf 13825720463) (lf 106115288719541) (lf 53332690001999) (lf 3244331)) (node (lf 14631010459) (lf 12819292319) (lf 495453140528185382) (lf 3195245)) (node (lf 123705863954577) (lf 8560262138234951729288) (lf 16175194319) (lf 109961766567966)) (node (lf 4228259887) (lf 132506252353737) (lf 16040845503) (lf 131956428636256))) (node (node (lf 1946329107) (lf 4094124059) (lf 14967070935) (lf 3326269)) (node (lf 8117414157133615939724) (lf 9445602264933327044768) (lf 62129454227497) (lf 3309947)) (node (lf 55528894308389) (lf 7315497029) (lf 9445818464106941382832) (lf 1966192)) (node (lf 35737416605737) (lf 122609976631447) (lf 141303419248833) (lf 35737416605737))))) (node (node (node (node (lf 141838207991812) (lf 35737416572945) (lf 9076798002144061472918) (lf 3227907)) (node (lf 1677893637) (lf 3959840795) (lf 8265145767599913156766) (lf 3350935)) (node (lf 52229017165839) (lf 6778593349) (lf 7584161833) (lf 1179664)) (node (lf 10773348923201055662084) (lf 15906513101) (lf 8188084274) (lf 109962437656616))) (node (node (lf 40134925950983) (lf 11289668611578937106450) (lf 16846135515) (lf 3326223)) (node (lf 1253401) (lf 68723570810925) (lf 9445746396616225063072) (lf 3342667)) (node (lf 35736342749209) (lf 56630687948871) (lf 1080992018976014504) (lf 100065759117336)) (node (lf 26940786663433) (lf 16040730831) (lf 16577650871) (lf 109963377180726))) (node (node (lf 109961364504713) (lf 1499191) (lf 105181121531399715726917660) (lf 3227941)) (node (lf 7969822190145161576596) (lf 35738356211743) (lf 129757943210180) (lf 3293535)) (node (lf 87046201075363972919820312) (lf 468418346611163204) (lf 131957302001868) (lf 117658213859356)) (node (lf 483375) (lf 101553310987325458780586000) (lf 563017030879117372) (lf 125357748158536))) (node (node (lf 2951623176328392572936) (lf 101717107875993) (lf 12913153249393756454942) (lf 3211569)) (node (lf 33537319477269) (lf 35738221944865) (lf 135255501365446) (lf 3211631)) (node (lf 106113677893777) (lf 745551) (lf 508967238281003088) (lf 131951999451166)) (node (lf 7449468967) (lf 14698602707) (lf 1153056760510791870) (lf 138553901154406)))) (node (node (node (lf 4630618117) (lf 91882494649641645491191824) (lf 119311441666201) (lf 3326211)) (node (lf 3556941829) (lf 35738222026781) (lf 53332689952801) (lf 3293509)) (node (lf 423372451981025294) (lf 6778560517) (lf 132506789404901) (lf 105562780467216)) (node (lf 56628003282983) (lf 15906611405) (lf 2056439) (lf 131952670539816))) (node (node (lf 22541666230281) (lf 29140480991253) (lf 1810525) (lf 3277077)) (node (lf 2147688456) (lf 95509714830349899919622172) (lf 59930162520133) (lf 3260753)) (node (lf 18143888220177) (lf 12027736550504854511622) (lf 62129722662957) (lf 123155503644696)) (node (lf 468400752277372936) (lf 16040845519) (lf 8255135803) (lf 126456051843126))) (node (node (lf 13691388045) (lf 3691397158) (lf 123709890863261) (lf 3211559)) (node (lf 32437673631771) (lf 11732417495893935570974) (lf 57731273252903) (lf 3195235)) (node (lf 88521357631633) (lf 114912455614661) (lf 62129856897103) (lf 131951865233436)) (node (lf 7315267629) (lf 132505178595529) (lf 139104127525053) (lf 123159664394326))) (node (node (lf 7674638256168252850312) (lf 106115288604825) (lf 123710025195679) (lf 3227955)) (node (lf 51131384569877) (lf 35738289045536) (lf 57731273498665) (lf 3309935)) (node (lf 123705863905425) (lf 1794255) (lf 508966138500743216) (lf 1490998)) (node (lf 1450033) (lf 557076) (lf 17249050817) (lf 1450033)))) (node (node (node (lf 2617319431) (lf 132504104607889) (lf 119311374549144) (lf 3227913)) (node (lf 12080840853) (lf 68723570860061) (lf 53332622835744) (lf 3227975)) (node (lf 8191210140627843104918) (lf 15302459589) (lf 132506789404841) (lf 125353990062096)) (node (lf 56628540203047) (lf 5436465223) (lf 16980549861) (lf 109963242962996))) (node (node (lf 79790579942186610048679940) (lf 29140413874196) (lf 6241869853) (lf 3195163)) (node (lf 119307280507029) (lf 139101174472861) (lf 59930162274341) (lf 3244381)) (node (lf 53328528777233) (lf 117661570236615) (lf 68726792429613) (lf 138548666662936)) (node (lf 101166882300040) (lf 53331750412361) (lf 2056411) (lf 117660629778496))) (node (node (lf 9961593105864873598982) (lf 1107989974287310998) (lf 1826911) (lf 3326247)) (node (lf 10404369013426366930962) (lf 106115691372703) (lf 495453140528414790) (lf 3228009)) (node (lf 106113677910169) (lf 8560262142083443769540) (lf 1648378493358686254) (lf 98966650126366)) (node (lf 4094009357) (lf 132506252353741) (lf 9445872513899808129212) (lf 138552827412566))) (node (node (lf 27489535688723) (lf 864792845361676440) (lf 15101321423) (lf 3195197)) (node (lf 103914386186389) (lf 9445602264933595545776) (lf 57731273269289) (lf 3195259)) (node (lf 29140078370853) (lf 6241787981) (lf 132507057660081) (lf 1835104)) (node (lf 35737416622097) (lf 770135) (lf 141304224686305) (lf 35737416622097)))) (node (node (node (lf 1122313) (lf 3557187603) (lf 8255152219) (lf 3244301)) (node (lf 118209782161559) (lf 35738221912093) (lf 8302034753247350751392) (lf 3195211)) (node (lf 18144022470681) (lf 56630151028807) (lf 128108474212521) (lf 86871619387416)) (node (lf 10847144912193109417990) (lf 7449731143) (lf 2023639) (lf 126455917625396))) (node (node (lf 110511187435657) (lf 134153036562613) (lf 68725987057741) (lf 3244321)) (node (lf 119309428007061) (lf 1564735) (lf 486445941139210276) (lf 3162463)) (node (lf 53330676293657) (lf 44535120453701) (lf 139104396091621) (lf 98966515908636)) (node (lf 1044936280432255112) (lf 53331750363153) (lf 68726792364093) (lf 131954281152576))) (node (node (lf 1187857) (lf 101717107974313) (lf 53332690001951) (lf 3260715)) (node (lf 14631026843) (lf 105565935550622) (lf 131407277777095) (lf 3244397)) (node (lf 123708011454623) (lf 8560262142083443769480) (lf 16040911055) (lf 117658348077086)) (node (lf 3288719375) (lf 123709085524113) (lf 1153058960071049438) (lf 138553498501216))) (node (node (lf 3556941843) (lf 8254890043) (lf 14967070879) (lf 3211583)) (node (lf 8117414157133615890572) (lf 9445602263833815416992) (lf 7047258185) (lf 3342715)) (node (lf 55528088969221) (lf 5167947789) (lf 9445818463007429755056) (lf 2064508)) (node (lf 26941055115281) (lf 9076798002144061571270) (lf 1157563658807279808) (lf 26941055115281))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fae09082c705d9 0x1fb6193845d07e9 0x1fbe3d784f10f61 0x10a412d83fd090d) (w 0x121e28c835a8853 0x175a3f8c5f5094d 0x8d22ebc5db0b16 0x1fce10d85db8112)) (q (w 0x1fd6159826b0481 0x1fde2cf848107fd 0xb7a3fcc0890155 0x1fee2ef85e50b42) (w 0x1ff62c885930bbd 0x17423ffc21b0499 0x167c20148018b66 0x101a402c09d1007))) (q (q (w 0x194a200c4010b22 0x14fc3ce44078dda 0x1da2329c7a10f46 0x201e3ef87c102be) (w 0x1e12404c1590191 0x135a405c26d04d6 0x17bc2ea480d8952 0x1be434f480f8b66)) (q (w 0x15c1b486231023 0x55c3b048138002 0x16cc2ea481582e2 0xad42cc880e902f) (w 0x206e2fa84a09033 0x15b240ec15f08f6 0x15642f0481f89e2 0x1d9c2d285b305b2)))) (q (q (q (w 0x20863ac87650ed2 0x1e92129c2dd04a5 0x1e0a411c78504ce 0x208e411826504de) (w 0x1c9c39182630e51 0x11d420148239046 0x1ed420887b8904b 0x20a62d985d2904f)) (q (w 0x18da415c5ed102d 0xf7425346378df2 0x1d142088748905b 0x20c610d8236905f) (w 0x20ce21785290bb1 0x1e0241ac4850801 0x20de405879504de 0xda433086c90d49))) (q (q (w 0xad42ea48398392 0xb6c17e483b8b32 0x1844331483d82ae 0x168412b46638392) (w 0x21062c284bc907f 0x210e15c85990ba9 0x1e4a402c4851009 0x1e0a422c78104ce)) (q (w 0x2116422826d04c2 0x211e22985430bad 0x902424c5b31085 0x5c43ca484b8572) (w 0x5c43db484d8f36 0x84c0e047cf8f9e 0x5940b187b88383 0x5940a68760909f))))) (q (q (q (q (w 0x214e29485d690a3 0x10b242ac59104b1 0x14843be48578b6a 0x113424e4859837a) (w 0x21762d0825890b7 0x129a330c6610391 0x11ec252485f88a2 0x1144421486182b2)) (q (w 0x10941c4837090c7 0xea625284a70752 0x1d4a212c21305f9 0x962432c775013a) (w 0x212a433c76f0b4e 0x14840e0484b8b32 0x21a60be82388383 0x312435c52b0b91))) (q (q (w 0x834178486d807e 0x21c6180834690df 0x181a439c5b30bbd 0x1c32e88758de6) (w 0x1c43a86a090ef 0x86c119487586d2 0x21ee37986a090f3 0x131243ec5810975)) (q (w 0x86c125487f8a8a 0x183e308860e9103 0x13f4308c17d0355 0x22162da85949107) (w 0x221e21e808d07d9 0x22260be85030979 0x222e3dd83070f69 0x22363d6852b0f61)))) (q (q (q (w 0x15e2447c3bd0931 0x14cc2e145798a96 0x224e18383ea9123 0xbe244ac0830e7d) (w 0x181c003489782a2 0x140c1a446078c12 0xc1c3ce4609806a 0xa742e248998f2e)) (q (w 0x1eb418387a69137 0x227e1be85c0913b 0x22861de85090695 0x722451c0891061) (w 0xc04264487790ee 0x197632e81c8914b 0x12e2453c5850495 0x47405848a98b02))) (q (q (w 0x1a8635083689157 0x22b618384fb068d 0x16dc23f80d90859 0x11fe104888281b3) (w 0x2252441c089046d 0xc041f748958112 0x4fc0998742915f 0x22ce21c83ea9163)) (q (w 0x18063018601000d 0xbd2301c43d07d9 0x125245ac1ef0516 0xb1c12848b7887a) (w 0x22ee2d985e09173 0x2ba45ec2bf04a1 0xb742f448bf803e 0x21604280b09183)))))) (q (q (q (q (q (w 0x8d231ac6f50c69 0x2202154c2a9011a 0x1e41f648c3858e 0x231e29585c0918b) (w 0x11a41b488110d81 0x232602180ca9023 0x1312465c475093d 0xbc21c5c4c90716)) (q (w 0x12ea466c2a30262 0xfb2467c2370b0a 0x34441c48d1888a 0xf7429140cf819e) (w 0x346205835906ba 0x234e1f3846b07fd 0xb6446ac4730bc5 0x15643d048d78b4e))) (q (q (w 0x236e23d85e291b3 0xfba46ec3010995 0xf4c25348df9116 0x22641f748e1889a) (w 0x27c43348e3867a 0x239616d875690cf 0x902473c52b0b85 0xc6c26d48e980f2)) (q (w 0x168416c825491d7 0x235e2fa88d691db 0x174a477c5f505f1 0xc841fc48f18a7e) (w 0x23d62fd886291e7 0x13a247bc59d09cd 0x183c00348f98b46 0x23ee2ce84e28c1f)))) (q (q (q (w 0x139a47ec4730801 0x240628788ff8b46 0x1f82481c0330699 0x1362482c5070a02) (w 0x11cc40149078952 0x242e145823c9213 0x136a486c54d0bd1 0xb6441f490f8952)) (q (w 0x1c6c10587e8907f 0x219e12388669223 0xdc2489c08d11a1 0x1a2a48ac5df0b6e) (w 0x21ee188836910f6 0x179a129c09b04a5 0x1f8a2c7c5e50b1e 0x16a2f2c7cd060e))) (q (q (w 0x97441f45e78762 0x245e1308252907f 0x21fa3fac0930fe9 0x1644214487f8b2e) (w 0x164630680068853 0x1a302c605000d 0x19640e440078c16 0x183632d81c88c17)) (q (w 0x89a0e4c65f0391 0x19c411346598cde 0x197e33982268cb7 0xda2113c66d044d) (w 0x1a7c1b4466d8d3a 0x19c635183688cdf 0xda2339c6a506d1 0x1b4425543698d4e))))) (q (q (q (q (w 0x1a7e36a84aa8d3b 0x12aa351c6cf0955 0x1b3425546a58da6 0x1a9e37d85b08957) (w 0x16c2366c6ff0b61 0x1bf42d846cf8dee 0x1a4e37a86928b63 0x1b9235fc6f50d7d)) (q (w 0x1bd430546d18dea 0x89e37a82268c17 0x12aa336c6f50cd9 0x1be431544ab8dea) (w 0x191637c86448c57 0x1b7233bc6f90ced 0x1be430246d38df2 0x183637c860c8c0b))) (q (q (w 0x1a8a337c6f90cdd 0x1be436746a38df2 0x185e37986168d9f 0x191a316c6f30c59) (w 0x1bcc32846478de6 0x1a2e379868a8ca3 0x1b5a34bc6f30d2d 0x1bcc32c46d58de6)) (q (w 0x1a76379869c8cb3 0x1baa324c6ed0c91 0x1bb434646d78dda 0x1a6637686988d1b) (w 0x1a357c6ed0d5d 0x1bb40e440078dda 0x19c637686708393 0x18c230cc6c90c31)))) (q (q (q (w 0x1b2434746318d92 0x1ac636486b08d1f 0x1b1a35dc6c90d75 0x1b242c846c78d92) (w 0x19ce36486728b23 0x189a342c6870d09 0x1a1c32646278d0e 0x18e634386388c9b)) (q (w 0x186a32bc6870cad 0x1a1c319461b8d0e 0x19f6343867c8c67 0x1902310c6870c41) (w 0x1a1c33546418d0e 0x1a1e0be88ce8cd7 0x1b262e485290995 0x8ca36ec17d097d))) (q (q (w 0x1d42372c17d1082 0x932375c29b053a 0x169427346ed858e 0x1bd610d82348de7) (w 0xd7a37bc29b05e1 0x1e7a37cc3dd0a42 0x178a37dc7970642 0x19ca37ec5b305be)) (q (w 0xbba37fc46508c6 0xa8c39f4841841a 0x151c2e848cf853a 0x246e28b81bc9233) (w 0x138a48ec2a30fd5 0x5f4119491f8ab2 0x223a490c8e70b06 0x16042e0488f827e))))))) (q (q (q (q (q (q (w 0x20c1f849238976 0x249e1de834c924b 0x1262494c0830161 0x1e411e492b8776) (w 0x63c0ca8876925b 0x24c62d985e2925f 0x24ce1dc83bb06d1 0x24d605681a704a1)) (q (w 0x15ba49bc193120d 0x1252419c4991066 0xb54219893988b6 0x24cc33a867f0562) (w 0x9e4331860b0c1a 0x96c1fe85948867 0x14bc2b4854d0bd2 0x88443b43fd8b4e))) (q (q (w 0x24f610482f09277 0xfb2248c49107d9 0x91249fc43d0106 0x1b8429e494180f2) (w 0x1ec05549438ce6 0xac011860e928b 0x9324a3c945015e 0xb5c12b49498446)) (q (w 0x252e2d3825d0142 0xfba069c0d30511 0x16640d884b71282 0x253e08e80aa929b) (w 0x1dba4a8c43107d5 0x254e08e82f904ba 0x24c24aac19f0355 0x167c4984957890a)))) (q (q (q (w 0x10c424a845712b3 0x10bc429495b9266 0x256e4a3895a92bb 0xb3e16781c705a5) (w 0x1d62169c9410921 0x254c248c2d905b6 0x10c449c49538252 0x24e44a389329273)) (q (w 0x258612e823e92bf 0x20a42ea838f0a8d 0x17bc2cc85630b66 0x259621783ec92c7) (w 0x14a44a685d90152 0x16cc2cc82d30ade 0x253616e825a85a7 0xb4e09f82d30f75))) (q (q (w 0x24cc21888e907d9 0x29c1238275128e 0xcac26b48e98342 0x195434a81e3033e) (w 0x12bc2c886050356 0xfb41f5807b096e 0x15a429485d9085e 0xbc41fe843292cf)) (q (w 0x17a4242875b0eb2 0x8c4b3854d03d2 0x16e411480af0056 0x16cc41983b9077a) (w 0x1de415f859f0b32 0x16cc169883312be 0xbbc3b843fd8b32 0x12521fec2d307fa))))) (q (q (q (q (w 0x19fc22b866f0862 0x15340f482d50bd2 0x168416e896704f2 0x1d7c3d482ef05e2) (w 0x8c1fe87d10f6e 0x23a44af80af0056 0x20cc1de83b90776 0x258c2cc85b305a6)) (q (w 0x72433d42d38a0e 0x24aa1fec2b105ab 0xb6c4ac44338872 0x136a3d4c5ef090a) (w 0x24fc3a148e98326 0x22c414582f11257 0xb4e16982b50572 0xd44afc3070699))) (q (q (w 0x259e0c8824e92c7 0x93404381911275 0x24d64a4893504a2 0x24c44b4c5ef0ee1) (w 0x17bc17d496b890a 0x24c24b7c75b12db 0x25b445849718bde 0x25041f6496d823a)) (q (w 0x25bc2cf896a9283 0x159a4b5c20903de 0xafc49a496f8a52 0x47410081f512d6) (w 0x1ce416d896c92d7 0x25b609481331162 0xbea4b5c12912d5 0x25d62f7897385b6)))) (q (q (q (w 0x4cc458894b0e81 0x1dc42f7895292ef 0x1d7a4a9c20912d6 0x7bc4a987b712ea) (w 0x4a408e82d30412 0xad415c88b08ebf 0x10bc407475f8ebe 0x25ae01180ae92a7)) (q (w 0x12624bcc0790155 0x256a4a9c59912a6 0x1d4a4adc5ef05b6 0x256c4a389331272) (w 0xe842b3495392a6 0x8244a9877092b7 0x1d7e3ba875f05a6 0x1d7c15a82b91255))) (q (q (w 0x2ba169c2d30412 0x14ac25c475f806a 0x4a44bb87389257 0x19d415649538266) (w 0x9fc4bdc60b12ef 0x10ec4bec5c90b82 0x9743d987ad0a56 0x4cc094849105ea)) (q (w 0x24ca4bfc229023a 0x12642d5827f0cc6 0x10ec4c0c5c90b82 0x260e3d987ad0a56) (w 0x248a4c2c2d905e9 0x1d424c3c52b0876 0x17020b3c91102ce 0x10ec2d684990aca)))))) (q (q (q (q (q (w 0x1ec303865d02ce 0x2ac01580230106 0x8040fa8563015e 0x25fc4c1825d130a) (w 0x7bc10481f50402 0x15942e4416785a6 0xa2c3bf843b0932 0xb4c0b382b312a6)) (q (w 0x24462c1824e82cf 0x261c29581a30b82 0x1ec303497f8876 0x19740c880871307) (w 0x160c2d6824f07da 0x171413c897a930b 0x1de249ac935130a 0x21aa4bfc77f12fe))) (q (q (w 0x25fc0b349858876 0x25ea0b3c2d30a0e 0x17044c0827f0266 0x1eec21d852b0b92) (w 0x7d410081670f82 0x59e16982290412 0x16ac13f866d12ed 0x17242e083b90776)) (q (w 0x261c29581790ade 0x724341497f8876 0x25fc3bc468385a2 0x141c11481330efe) (w 0x21c188498985c2 0x251c34883ed07d6 0xef41dd893f12fe 0x26243bf843b0932)))) (q (q (q (w 0x141c0b382d30452 0x25fc3dd43bb85c2 0x26024c4c133027e 0x5e42b482ef03d2) (w 0x10ec4c3852b12fe 0x262449f87791317 0x59c1dd82290efe 0x20420b3c50705a6)) (q (w 0x12621ddc5c50b56 0x161a2b2c9810aca 0x16b42e249818442 0x192a4c6c2971313) (w 0x26460c4898f8b22 0x25f24c9c59f0bd1 0x80421d85650266 0x14ac114820903ea))) (q (q (w 0x4fc4bf45658fa2 0x10ec1f680831316 0x59c3e887d70aca 0x59e16985070452) (w 0x25b2169c5ef1051 0x9322b2c8b1056a 0xae44ba47d78b06 0x1dc4094811d0ea6)) (q (w 0x1aca2b2c565027e 0x251e1e488b1928e 0x251c4b6c02f015d 0x1aaa4a3c3990616) (w 0xae44a049758cde 0x20c39d49418b32 0xf2401780b112ff 0xf22458c3991162))))) (q (q (q (q (w 0xb744ac498b92ea 0x12544a088b0932b 0xcf40f785650932 0x15960b383eb0616) (w 0x1dfa458c94b0ed1 0x1b4c33345658aca 0x1d724a0c20f0a76 0x4a41f583070f52)) (q (w 0x265c44583ea932f 0x17941f54997827e 0x1b6c29d4997932e 0xc1c4a349998cda) (w 0x265c24a849907d6 0x6b22b2c1670aca 0x73c4cc49478056 0x25ce2f98972932f))) (q (q (w 0x266e107860b0cc9 0x14ea4cec013097d 0x974120499f839e 0x268e2f588729343) (w 0x1ec43d785a30ab2 0x269e16e8930934b 0x93a4d4c55910e5 0x25624d5c0af034e)) (q (w 0x16cc2f449ad8bd6 0x156449b87bc935f 0x17ac2cf88730a9a 0x25cc3ac49b18f7e) (w 0xacc17a825d0f62 0x4744a987710922 0x94217ac129027e 0x24d44a9c1dd03b6)))) (q (q (q (w 0x7744be4935839e 0x17242e081cd0fae 0x7bc11482f5126a 0x161a49ac13f0266) (w 0x224c1e449b38952 0x1ac42e08535136b 0x83c4cd86690b5a 0x7342e449b78732)) (q (w 0xf224ddc5371373 0xfac33d83070d5e 0xe641dd893f055a 0xc2c1f546af8932) (w 0x26dc0e386ae937b 0x1abe4de84991376 0x24e433686a91369 0x26f424c83990d5e))) (q (q (w 0xc1c35883c88d5f 0xeec14883eb0cc2 0xa444c443bb8732 0xeec49c88388d63) (w 0x7c435884990732 0x25b44de89bb0d5e 0x56e0ad89728777 0xeea357c15112e5)) (q (w 0x15940b38229126a 0x25b6242875a8777 0x15941dd89350929 0x26943d943bb82ce) (w 0x20864a588208acb 0x20843e089950eb5 0x76c48345658aca 0x26c43e0482183c2)))))))) (q (q (q (q (q (q (q (w 0xac04380b0926b 0x25ce25484ba9297 0xd94483899f0346 0x262641084690aaa) (w 0xe744cac3a109ad 0x1afc3688989134b 0x83c33386650da6 0x2ba333c4a91042)) (q (w 0xacc3a846d18352 0xad44d04989856a 0x12142f149b18b32 0x1e942d982dd0b3e) (w 0x12ea4dac7c10eb6 0x12143b449b7933e 0x26fe15f824a9377 0x145447fc33311fd))) (q (q (w 0x270e16d87529383 0xa14168495992b2 0x271e25484b8938b 0x251a4cec17f1339) (w 0x251e36d86010da2 0x27262cc82b5047d 0xe0425f49cb84ba 0x260c35049cd86f6)) (q (w 0x25060e789409307 0x954050825d0eb5 0x1b8a4e7c5a704b6 0x1efa4e8c99f0cc6) (w 0x1b424e9c5eb0bde 0x260c05549d5891a 0x2aa4ecc41d13af 0x274c3bf49db87d2)))) (q (q (q (w 0x12fa2b2c56513a7 0xbc4a089db93b6 0x27544e6848d015e 0x16144a389b693bb) (w 0x199c2b2824b1292 0x6b401589d908c2 0x70c0f981dd03b6 0x27544b589cd13ba)) (q (w 0x93a2b2c48d08ae 0x68c4a9899b0442 0x7bc17a813d0396 0x69c1f480ac8ccf) (w 0x12ec2c284bf049e 0x199c4a989cd1282 0xeec0f7813d05ea 0x262411e466782ce))) (q (q (w 0x43a4eac25d136f 0x12e2087c1dd03be 0x10e41b449d98702 0x15642c749dd8862) (w 0x1fa43f389bb13bf 0x24d64b6893493c3 0x27842c7854d126d 0x25b63b489bb05b6)) (q (w 0x8c21884391305 0x26ee05780ab0056 0x22c64da89b11161 0xfa40878941097d) (w 0xbc03c83631162 0x1dbc05780ab1376 0x43e2b286d113a6 0x2ac2c283e90979))))) (q (q (q (q (w 0x199c368810f1356 0x96a087c1670776 0x4fc36845658b4e 0x1ec4a34667821e) (w 0x69c1f484bf133e 0x27344b580af0156 0x22c61f0835a8da3 0x1df24a0c28f01e1)) (q (w 0xa2c17649478bd6 0x199c09f86d09357 0x43e08783bb02ce 0x199e2cf85eb12ad) (w 0x1b462d985290ba1 0x170a4abc537097d 0x161a4dac537039a 0x170a258c5bb0962))) (q (q (w 0x16fc25f48a99152 0x278601a80b09377 0x77e0ee81df0219 0x21f629b887d1369) (w 0x1de41dd843b021d 0xeee00881ac821f 0x16644dac2b90489 0x26e60e789b893c7)) (q (w 0x27960bf802b0361 0xff40bc81d913b5 0x8a421e843b04f2 0x8c4a2860087fb) (w 0x70c15880af0cea 0xbbc13c822907fa 0x10f421d89e505e2 0xad43bf43fd821e)))) (q (q (q (w 0x1f044e9884893b7 0x1dfa424c42f0e86 0x1dfa4f2c989101e 0x10f442489e50b32) (w 0x10bc0b383fd0876 0x212609f877087fb 0x1dfc2cc813313c9 0x10bc1fe843b1092)) (q (w 0x1ec30386ac87fb 0x8c01783ed0792 0xe644a589bd015e 0x1ab61ba83ea8793) (w 0x59c24c83c90929 0x1c321e4c3fd0ebe 0x12444e787b1042e 0x279616e89ce9093))) (q (q (w 0x17224f3c0a907d9 0x273c3b749e9896e 0x12dc1f549cf8922 0x5e40d7818b12fa) (w 0x212417a49eb8362 0x27ac09e8129027e 0xbba17ac22913ce 0x12143a948498592)) (q (w 0x25664b6895913db 0x27aa4b6c9e50eb5 0x25b43d2893513ce 0x4fc09481330452) (w 0xf240b383fd021e 0xff40b382f4926b 0x24d41e4813f0266 0x25644e7410f821e)))))) (q (q (q (q (q (w 0x4fc0b3810f13a6 0x43e49a83c90252 0xf442ad83350765 0x205a02cc48300b2) (w 0x1de20b3c5990bd6 0x1a5c350410f821e 0xece150887685eb 0x43e08785010ef1)) (q (w 0x19821e4c5ab0b89 0x1dd21e8c1f103fa 0x85c357410f821e 0x64c0d643fd8566) (w 0x24dc1cf84da8ab7 0x1abe0c984a909de 0x25ac4a2894b0c0d 0x24d621d83ea902f))) (q (q (w 0x8fa4a5c2b30479 0xffa4acc73b0566 0xdc24b6c3310906 0x158443949cf910a) (w 0x279e02680fe93cb 0xedc1a3839d092d 0x21260fb884893d7 0x2ba4f7c95305dd)) (q (w 0x208417749f18686 0xc1429a84b893e7 0x14d64d28496860b 0x14e4188868f0dc1) (w 0x26961f681d90026 0x92a4fac01f0375 0x93a4fbc2c5032e 0xe5c26b49f98332)))) (q (q (q (w 0x14d629a89fb8736 0xffa4fec20305e1 0x145c48f49ff88fa 0xc3c04383f0923f) (w 0x280e14e85c29403 0x137c502c3ab0671 0x281e1e684a489bf 0x174208ac05b0229)) (q (w 0x14ac4544a098a7e 0x283618383489417 0x2744124a0f8642 0x14a42634825881a) (w 0x15fe2a0857e9423 0x1e3a505c29d1415 0x22ea509c78b09f2 0xef424b4a158bde))) (q (q (w 0x27c42a8404892f 0x285e22b849290ab 0x286630086890621 0xbe212bc2d904ad) (w 0xc1c4924a1b8bde 0x28760f78568924b 0x2241f64a1f8a9a 0x288e40c87909443)) (q (w 0x15b2492c4451249 0x26e41784a25841a 0x65c49d4a278542 0x24ee128824d1292) (w 0x102c514c3dd0949 0x28b620e83ec9457 0x24a2517c08907dd 0x20405541338266))))) (q (q (q (q (w 0xf74205849c8103 0x28c60e486a69253 0x128a519c5eb0ba1 0x28de2fb8a3587c6) (w 0x177a51cc26d0479 0x260251dc59d0ab2 0xf3424f4a3d84fe 0xa6c11a4a3f88e2)) (q (w 0x17d42514a41811a 0x291615b85d69487 0x206a523c2131079 0x1624407481b88e6) (w 0x292e134823c9493 0x84c13485210371 0x293e2d98862949b 0x10bc2a1c5430ba1))) (q (q (w 0xae4228882a94a3 0x295615c882a94a7 0x21b252bc17105f1 0x4b424a4a5982aa) (w 0x297610382ee94b7 0x131252fc16b0945 0x54c2504a618a7e 0x299610d858694c7)) (q (w 0x1ba533c26f0185 0x15742c74a6982da 0x28262cb8a0894d7 0x29b62fd81710941) (w 0x28aa537c3d3093d 0xacc5254a7188e6 0xb1c09382ec94e7 0x165c29f880094eb)))) (q (q (q (w 0x29de01780b09003 0x127a53cc4730941 0x11ac42b447988f2 0x23c62cb88f090af) (w 0x127a448c2a11121 0x15b253dc44f02a6 0xae44784a7d8412 0xf3c2be4a7f8b66)) (q (w 0x2a0609682ec879f 0x2a0e1f3847d0805 0x2102542c3e70805 0x16cc46b4a878282) (w 0x2a262c684c891af 0x15ba545c3dd06c1 0xafc1754a8d8a52 0x16cc29f8a32951f))) (q (q (w 0x79c2aa4a338b2e 0x2a4e2cd82429523 0xbaa064c0430191 0xa141764a95850a) (w 0x23062d088c0952f 0x2a4a4a6c5a11299 0x169412a4a9984be 0xd5c1d5833a9537)) (q (w 0x13862ce84e0953b 0x138c27285a3066d 0xe0420e8368953f 0x2a8e2ac84e09543) (w 0x2243a188430f29 0xae43a14aa58106 0x5040968704954f 0xadc2fc85d69553))))))) (q (q (q (q (q (q (w 0x1fc047860e8bf3 0x11241f388569557 0x13cc28287e490af 0x20608f8080955b) (w 0x27fe2cf83e713fd 0x30c063803f0825 0x27c2068400818f 0x1bce28986f2955f)) (q (w 0x16443238967030d 0x1b324b3c6610cba 0x8d41fb8aab0842 0x1722558c4d30b0e) (w 0x19842208ab383aa 0x1fc555859106d2 0x2ac411a8233011e 0x134c2c38421073a))) (q (q (w 0x28c2558c3f707f2 0x10845588299053a 0xfdc1fc84d30b0e 0x2ac61d885609463) (w 0x2ace1538ab30465 0x2ad6127801d07f1 0xbb2557c473155d 0x20c4684ab78546)) (q (w 0x2aee14587ea9573 0x22ea55ec15705f1 0x176255fc5590b3a 0xbc421785290516) (w 0x504560c4990ade 0x1022561c20d0786 0x2b1e2f48ac58b26 0x170a564c43b07d9)))) (q (q (q (w 0x16742f14acb8a72 0x2b3e2f982fc959b 0x139627283a5153d 0xcde27183ab066d) (w 0x2a721e7c55d079d 0xc6c3794a9d876a 0x20b6208882c953f 0x151a429c28b10a5)) (q (w 0x10444644ad18726 0x2af61378abc9193 0x2b4e0ac847b0941 0x2572062c0430189) (w 0xadc478495d8516 0x5bc1f184a495ab 0x2b662d485e295af 0x2afa56dc3930a91))) (q (q (w 0x13b44874abf8bd6 0x56e10b815a921f 0x28fa48fc59d123d 0x17ac53f4a3f8816) (w 0x2b76276897294ff 0x215256fc4411379 0x4ac42448558b4e 0x258e28189629093)) (q (w 0x24aa4f2c59f13c9 0x72c43e492b89f2 0x24de277893690fb 0x1ab2570c3770d59) (w 0x5f441846ad8882 0x12a40be84bc95c7 0x3fa573c4ed15cb 0x93a574c5d715a2))))) (q (q (q (q (w 0x1552575c1930436 0x1ba6374865d0a5e 0x28d2576c5ed10e5 0xf7420b4a358be2) (w 0x269a577c4a10946 0x9ec12549a78b42 0x229c26c4af184f2 0x2b32579c1e103ba)) (q (w 0x2b5a566c5b30bde 0x291257ac473081a 0x245c3b44af78bde 0x2be63d187370f66) (w 0x8da57dc26710cd 0xc9c43a4afd8b0a 0x2c06360846695ff 0xf9c2044b038cde))) (q (q (w 0x53406e4b058b3e 0xfaa08dc1190236 0x28641b48b07886a 0x88c1274b098c1e) (w 0x110444f83ea9617 0x171400983b2913f 0x155a1d9c3ed07d6 0x18a40484b0d83ce)) (q (w 0xe641a54b0f8c02 0x622588c31d07ea 0x7fc1e54b138396 0x1ec4c84b158402) (w 0x2b40e580870112 0x264601a81af035a 0xf5e1eb844f0945 0x2c5e0ed81e70ad9)))) (q (q (q (w 0x23b258cc2db11b5 0x2243434b1b84c6 0x1a1c1f486dc963b 0x5f4280852b1246) (w 0x15b40e789429247 0xa842e24b1f8ace 0x27f609d89fc9643 0x12ec1be852f1071)) (q (w 0xccc4694b23897a 0x118c1fb48d38b46 0x2c9e34d832c964b 0x640438b298c1e) (w 0x2cae4a280af0156 0x1814043830d07dd 0x7419686950cde 0x2cac08482511292))) (q (q (w 0xc361fb846307f2 0x2ba595c5ed134d 0x99c3d94b2d824e 0xf40db4b2f8e6e) (w 0x2cce55583689663 0x61a59ac6010c25 0xef42b6498f931e 0xbc416083d0966f)) (q (w 0xef443d4b3985da 0x93c2c284d89677 0x37621580dc967b 0x8cc11a8011131d) (w 0xc8c555869e8857 0x49c055498f8642 0x2d0612f823e967f 0x1a82436c40f10d9)))))) (q (q (q (q (q (w 0x127a5a1c45d08b2 0x296a1c7c38f070e 0x14ac25f4a5b8876 0x2d1e28784e2968b) (w 0x2d2635086970659 0x92a5a5c193035d 0x9425a6c21b0326 0x4940574b4f8326)) (q (w 0x2d4e145824496a3 0x16645aac2610485 0x7440ec84ba96af 0x103c01f835e96b3) (w 0x2b961838ae486bf 0xfe259acb350071 0x7441784b5b8652 0x2d7e09f82ee96bb))) (q (q (w 0x17025b0c6470cb9 0x3fa5b1c5ab086a 0x154441c4b65885e 0x2da621d889296cf) (w 0x2c1a5b5c64b0309 0x25d41e54b6d860e 0x2dbe03d80ac92eb 0x2dc60bf830f0979)) (q (w 0x6545b9c329121d 0x232e20588ca832b 0x127a5bac0350699 0x6443034b7787be) (w 0x10742e04b798cba 0xafc2c74b7b8b56 0x2dfe25b823296fb 0x2e0625483071255)))) (q (q (q (w 0x2e0e150820505d5 0xfe25c2c1f91071 0x743074b878032 0x2e2e14180d49713) (w 0x15ba5c6c077024a 0xafc1764b8f86ee 0x2e4e2fa858e9723 0x29162fd84511489)) (q (w 0xd2a5cac1931615 0x6445874b978066 0x78c0f484d89733 0xc1c57e88889737) (w 0x103c064488982fa 0x29760a08a5c8193 0x1312062c40f0189 0x8c0564afd8b2e))) (q (q (w 0x2e7e00e81ae973b 0xfe45d0c32d0032 0x2e9633786951747 0x2e9e1d083990ad9) (w 0x5fe004817f0361 0xbaa595c47b1655 0xfe25d4c2ef01ce 0x2eb61fb8bab873a)) (q (w 0x6225d7c5ed1261 0x6bc0d580a916ba 0x2ec650c83ea96bb 0x15ba5d9cb5b0c1d) (w 0xfaa5dac6ad0a62 0x1a441b48311083a 0xa0413d82ea976f 0x2a8425c4bb98cbe))))) (q (q (q (q (w 0x1084350830b07d6 0x161c1fb83f9073a 0x2ecc2c886071772 0x12a45ad807b010e) (w 0x1d3452787e69777 0x27641f54a4f8fb6 0xe7c2aa49d98616 0x2b740d18907121e)) (q (w 0x208437186f1133e 0x2eb43504bbd9766 0x181c33086b1086a 0x2eb603d80870b22) (w 0x1ad25dfc41f0b0d 0xe745e0c4470cda 0x26525e1c3f9145a 0x2ecc1b483f7064e))) (q (q (w 0x2f161ce8b02932b 0x10d41fb8bc787f2 0x2f2e09880aa9793 0xd6c03783ad0675) (w 0x2f3e23d8a34979b 0xf7420a4bd182ba 0x21ca5e9c35d06b6 0x26a25eac5590b3a)) (q (w 0xc6c1fc45a58b4a 0x2f5e1b384469353 0x2f661f783070ee5 0x119a5edc13f0155) (w 0x111a35fc39d0d7e 0x2cfc35f86b51792 0x2f6c1f783ed06f6 0x2ac09886bf945a)))) (q (q (q (w 0x2bba5e4c3f707f2 0xd45074bdd8be2 0x7c45d68bbc941f 0x27645dd820903fa) (w 0x8a45d6c4a9032a 0x2eee5e4807b010e 0x183c1fc8023173d 0xfe41ce832c973f)) (q (w 0xfe41ce8ba0977b 0x21c5cf869b07ee 0x10741fb4bdf80f6 0x2b84304831d06d2) (w 0x2f7c4b183071126 0x2f8603d8087173e 0x2f8e3a689e30fcd 0x11ec16e85f10b1d))) (q (q (w 0x2f963d987690ab2 0x1ce45f3c2dd157d 0x2f8c5f289e30e82 0x1f7c5f387da97c7) (w 0x2f8e5f187ab0ec2 0x183c34d8bbd07ed 0x2f8a5dec07b010e 0x1e45de8023165a)) (q (w 0x10d43584bbd8106 0xf225f1c6a10cba 0xb9c58183c9886a 0x2f960118b2d015e) (w 0xfdc1fc839d1652 0x1ec0438bbd15be 0x1acc1e54bbd97c2 0x1824191831d0c1e))))))))) (q (q (q (q (q (q (q (q (w 0x2ef44b1830715c2 0x81c2b1807b010e 0x10744c14bbd97c2 0x258c449832315c2) (w 0x1fa25f0c39d010e 0x2f7c104874f13c6 0xfdc03c83f917c2 0x2f245dd8bbd0106)) (q (w 0x2e7c5b6836893c7 0x2b7c03d808717be 0x2f8c5f28606977b 0xe745de81fd03e2) (w 0x21c4f18adf07f2 0x2f245dd83f700f6 0x1ec0438bac93c7 0x8c01a8b28975b))) (q (q (w 0xfdc1fc80af08ba 0x8a44f18bad027e 0x278e5e4807b010e 0x1a6c1b48b6d0659) (w 0x294e2cc8a52975b 0x1daa5ddc60f1759 0x26f41b449e393c6 0x64c5858874977b)) (q (w 0xc3c5c38b491793 0x2b4516837b060e 0xfe41ce83ed07de 0x5e456e4bdf87ee) (w 0xb0416286e90cba 0x6545a789370c0e 0xe745f08b288dd3 0x6ba5f0c07b010e)))) (q (q (q (w 0x644011825105ca 0x1ec3748be112d6 0xfe41ce8bdf010e 0xb1449d46e987ee) (w 0x278c374876a97c7 0x278e291835a8dd3 0x1d0a553c2b5154d 0x9125f2c741107e)) (q (w 0x1efa5f3c599154e 0x16cc0b385d912de 0x1664407896f8b32 0x2cac3ad4be9954e) (w 0x197a5f5c7b90f4a 0x76c0cf42818502 0x278a5f6c1ad0362 0x1c3c3dc8a3707be))) (q (q (w 0xf7c2514bef91be 0x1c343d585fb17e3 0x10bc5f789cb0f4e 0xd6c2f8852297df) (w 0x1c3c3dc83df0946 0xc041f6842f11be 0x278a46fc11d07de 0x29441f49e38bfa)) (q (w 0x1eac1ef8a42907f 0x40441f87a70e1a 0x10bc22b83f30292 0x128a521c48d023a) (w 0x1f7c4f1c3df13c6 0x290c46887cd0e36 0xda43208bef11be 0xc6c1ce811d091a))))) (q (q (q (q (w 0xfe4055801f005e 0x10bc180899516de 0x29c1f683ef145a 0xfdc22b86e9095a) (w 0x27645b88a0f099a 0x16cc47a48df8952 0x2fac4d087410f56 0x1f0247ac599154e)) (q (w 0x201c4774a0f8792 0x9744764a439312 0x290e52187de96df 0x12443b7825d0b8a) (w 0x197c13d88f5141e 0x2c9420e84210b0e 0x1ec4ca859108b2 0x276446f80790106))) (q (q (w 0x8a4254819516e2 0x2f0a46fc3f70dd2 0x23d61f683ef06f6 0x26561f6848d0155) (w 0xcb2507cb9d0c1d 0x283c34a83f9000a 0x2eac5e1c3690cde 0x28b41bd8307061e)) (q (w 0x6b25f7c3ed07de 0x8c1fc8bf3803a 0x2fd45f083f897eb 0x9ec113897697ef) (w 0x12dc25985c70b0e 0x89e20e842107d6 0x1eca4bbc6e90ee1 0x2945f249d593aa)))) (q (q (q (w 0x97411e82b317cb 0x1b1423381010ede 0x2eac05383f30ce2 0x2f9c4ea822715be) (w 0x1ec5fb817900f2 0x2fe61148bef0106 0x17242e085ad0559 0xda425b867d17f7)) (q (w 0x2fe421d845d07d6 0x2f9c4ea8adf044e 0x1ec5fb817912ee 0x237c5f780790106) (w 0x89e374822907ee 0x88433f8b2505a1 0x93c30281e906d2 0x2d3c49b8bb313b2))) (q (q (w 0xe742548193032a 0x1ec04383f707f2 0x77434148df97be 0x8840d78179061a) (w 0x8c5fa832304a2 0x237c5f08191156a 0xfdc1fc839d17be 0x1dac37482270d07)) (q (w 0x88c0978b8c844f 0x186c307803b1292 0xc3c5c383690c72 0x2b4516837b060e) (w 0xe741f683ef0156 0x2ba2374c3f707f2 0x5ac2fd845115de 0x25de16d8acc91bf)))))) (q (q (q (q (q (w 0x197a4eac6b5088d 0x2b2a566c189038a 0x20e436d8acb8b5a 0x170a36dc4350cda) (w 0x70c0cf4b8d8b5a 0x2fb45898189035e 0x19b436d89d497c3 0xd4015887a93ab)) (q (w 0xdec1fc80ad073a 0x89c1f683ef145a 0xa445654be787ee 0x2fbe22887c09597) (w 0x2fde3d289a70eb5 0x2fe61b2836308cd 0x2fd25fec3750931 0x19345cf860f1626))) (q (q (w 0x300613d858697ff 0x1ec5ff86cb08cd 0xe741148227010e 0x2f9c1fb841d07f2) (w 0xfdc1fc839d13ba 0x2f9c043807b17fe 0x2952601c229044e 0x1d0c3dc87c10b36)) (q (w 0x9f40864a558f76 0xf4402a82c305da 0x16c42c3427d83e2 0x2ee413c84d3180b) (w 0x9f417882ef16ba 0x18942c88b290c96 0x2cb440b8023005e 0xddc5ba8a55024e)))) (q (q (q (w 0xfe404183690882 0x8a4043807b17fe 0xda2603c3e9085e 0x30262178a550882) (w 0x25ac01a8b4f1651 0x30240938b2d058e 0x1074601845f180e 0xfdc1fc839d0106)) (q (w 0x2f9c043807b17fe 0x2f824b5c229044e 0x18142c8864f0c96 0xd419083231807) (w 0xe742338365176e 0x1ec5ff86cb07f2 0x166c2f24c07810e 0x74412185c70b32))) (q (q (w 0x19841e881b103aa 0x26442c3818b0442 0xc84191869f0b22 0x10845db833d006a) (w 0x91c13a846706ca 0x1e40538771180e 0x1b2c1fb83f9073a 0x2f9c043807b17fe)) (q (w 0x25ac1f58229044e 0x7440e681b0980f 0x1724604c5ad055a 0x2c4c5d04c0b913e) (w 0x1804324832917ea 0x2ffc34d86750cf6 0x2d2c58981ac8cf7 0x1644594864b0326))))) (q (q (q (q (w 0xd41ba8310981b 0x1dc409f80af0932 0x1ec5ff8691180e 0x8a41138be7010e) (w 0x2952603c96b07d6 0x29563dc874317de 0x2fbe1f5837d1815 0xab43df81cd0add)) (q (w 0x227c2e4851b0b5a 0xbc38783df06b6 0x19ec52a8bef003e 0xc0c1ba837d0f6a) (w 0xc6c3dd87b906d2 0xc041148bff07f2 0x1cea52acb2507d6 0x289c3664a7f94fe))) (q (q (w 0x9e4269892f0b0e 0xbc41778b5d1772 0x18940178b2504fa 0x192c5ff8127102e) (w 0xfe40118b290b22 0xd4114807b010e 0x64c45c4625965a 0xd40118b290c4a)) (q (w 0x301c22f8a55165a 0x21c041822712d6 0xfe41ce8be700f6 0x237c3f1462587ee) (w 0x119a4b5c74b0fb2 0x1b2c1fc839d083a 0x8a4043807b17fe 0xc441b2846694ab)))) (q (q (q (w 0x1b2c34883f9073a 0x2d761f5822917fe 0x7fc0d881d300d1 0x10842c382210cc2) (w 0x2f840c5805708ce 0x18f4327864b0292 0x18142c889910c46 0xcfc19180af0d3e)) (q (w 0xfac5ae80350642 0xfe41ce808314aa 0x21c03d8bff0d96 0x1eca034c2e10452) (w 0x166c12241499032 0x25ae4c4896b03a7 0x29c1f983690882 0x1e4592822917fe))) (q (q (w 0x264603d80870106 0x9740b582d911dd 0x1d2c3d687d90566 0x6b458981ae91df) (w 0x7d44dc897c94ab 0xb845f2497d8ade 0xacc4d0876e96bb 0xfcc477859b16ba)) (q (w 0x25aa477c101014e 0x161426c855512fa 0x64c5a7824f059a 0xdd41be88ef061a) (w 0x1a4405383f30622 0xb841148bff0de2 0xc0c1b448ef87d6 0x26441f588ef12d7))))))) (q (q (q (q (q (q (w 0x1e422b8069164a 0x2ffc1fc839d0106 0x1a6114808700f6 0x1de2477c1e905a1) (w 0x30224c8c98903a6 0x12642e085c90152 0x19ec1ba837d1322 0x1a441fc80790622)) (q (w 0x25ac170822917fe 0x1a422c89dd07d6 0xfe41ce8bff0c4a 0x2f9c041808700f6) (w 0x1a6113822907ee 0x89e00683411431 0xe74006834110f5 0x2c2312c3f9015a))) (q (q (w 0x28b4312467b801a 0xfb41f7837b07ee 0xe743028b009323 0xc4424683ea9343) (w 0x181c00c8323015e 0x1daa592cb430d16 0x16fc11c406980d2 0x2ee658e817d16bb)) (q (w 0x1d5c3d18b2b0f35 0xa6c11c4be58f26 0xb541574be782fa 0x2f7e5ef8be485ab) (w 0x8e447a80eb0155 0x2f7a075c3ed02fa 0x18940758795167e 0xfb41f7837b145a)))) (q (q (q (w 0x1e5435f83f881d7 0x3ac46883ed1772 0x1c2a075c06907ee 0x2ac017811d17e2) (w 0x1e8c44c85fb015a 0xfbc21784570f36 0x18964c884ad07da 0xda429d81f5174d)) (q (w 0x283c2c886610dc6 0x8e410f821d16b2 0x2c740be84af1106 0xdec5168b9d0c4a) (w 0x18964c883ed07de 0x2f0c38584cd13c5 0xc6c1ce801f005e 0x22640b583f9015a))) (q (q (w 0x23445dc873f0f36 0x12b418380eb0c4a 0x10bc180837b1322 0x1a41f683ef145a) (w 0x197a075c3f708ae 0xadc46f46258b22 0x237e044876c8d7f 0x13a075c0eb00d2)) (q (w 0x12842a2841707be 0x291415b84a301fe 0x278e0b585fb08a2 0xe8432784d717d9) (w 0x6c40ed88390c1a 0xac0564a0f835a 0x203a015c0eb010e 0x22ca075c597056e))))) (q (q (q (q (w 0x2fec3d148b38616 0x1e5425b849112e2 0x123409f83eb0d06 0x1e7c0e580af0b3a) (w 0x2ecc5cf802317ea 0x19b41b486070cea 0x117422f84571686 0x1ec043808308b2)) (q (w 0x8e45983f7132a 0x9ca341c13f0931 0xadc2f782f9134e 0x1c2a459c2db02a2) (w 0x1e84145813d02b6 0x1e8c4be85c90932 0xdf434187951166 0xda44ee83eb06ea))) (q (q (w 0x21c03d802317fe 0x1d5c4ca88950106 0x116422e845f08ae 0xac03480a707ee) (w 0x1a604489948047 0x8e01583f70046 0xae14c81810471 0x20b20adc0230ed5)) (q (w 0x294c39b48b38bee 0x2916392872f0e3a 0x2c763938b2b0e3d 0x241a5cec15b0e41) (w 0x265c2aa8add0346 0x245c3b049978412 0x98442e4b9f8f56 0x14541ee835690bb)))) (q (q (q (w 0x1d6c2f68ad29773 0x29f43d04ad3904e 0x2f7e0f489069787 0x2fbe3d389170eb9) (w 0x2fc613589c90efd 0x24c4a54bf58eda 0x212a5ffc26b17f7 0x2f82425c09304c2)) (q (w 0x12ac34f86430cae 0x1e842f68800980f 0x30263cd87a30f3a 0x2752605c5111545) (w 0x275621a88390522 0x1832607c2911719 0x2fb432786d31596 0x7f410489d5064e))) (q (q (w 0x540d881ad03b6 0x6b2369c37b001a 0xc840c98a19002a 0xc7443a4acb844e) (w 0x104452c4c118612 0x304e10583c694b3 0x256247bc51111ed 0x63c41c4c158b36)) (q (w 0x1bbc4cb4c17864e 0x265e0f886731692 0x30663d889170ecd 0x2a562d8827f1529) (w 0x25be3e08aa712dd 0x1d2a60dc27f0b0d 0x16cc2f588011086 0x1f2c47b87e4983b)))))) (q (q (q (q (q (w 0x99412b48f78fc2 0x2ffc40c875084af 0x2ffc3a54c1f8e42 0x10dc22188749843) (w 0x241dd44378116 0x2400881b08777 0x1cdc13087b29847 0x1d042f68862984b)) (q (w 0xd32613c5b30f56 0x2f3a614c31d12ea 0x1f7c38d87e902b2 0x14545514bcf8ed2) (w 0x1cd42f588429857 0x159a616c5b30e3a 0x8fa617c397073e 0x16643938c3184d6))) (q (q (w 0x1972619c9b1056a 0xa6411c4c3583e6 0x73c0d84c3782ee 0x4c1838c029873) (w 0xf7428d83569807 0x76429d4c3b8822 0x30f60be86870472 0xfac36e895d0dc9)) (q (w 0xd041908bec92bb 0x31060358b34987f 0x7340eb8c438362 0x305c3288bec83af) (w 0x15aa622c1ad0cba 0x311e0fa81af03ce 0x1eb43ec8b2b0ec5 0x1a3418e83109893)))) (q (q (q (w 0x111c35a86b90cda 0x19cc352468d86f6 0x12aa35ac31d0642 0xc4443d8689064e) (w 0x1a342de85870d6a 0x19cc6024c4b86f6 0x1f82626c31d0d6a 0x1f6439887c71166)) (q (w 0x1f64398874b02ca 0x20b2627c8011167 0xadc3d24c5182ca 0xb643b84c538e82) (w 0x8040fa865c98ab 0x110421a86a098af 0x7fe0ff8c3498b3 0x30d63ec84510e95))) (q (q (w 0x316e3e284510e89 0x317629f851b098d 0x317e3ee84510e9d 0x7fc0ed8b350359) (w 0x67a630c6070cba 0x26ce0e3827f1366 0x1e9c3d88c3b0f59 0xc841a08c0298c7)) (q (w 0x16b414b85c69807 0x1ef44138bb8852f 0x1ee439487bf0f6a 0x2f5e1b18bd698cb) (w 0xf14633c067041d 0x31a4609856698d3 0x310662081ae98d3 0x31ae4978c610355))))) (q (q (q (q (w 0x67a636c28f05d9 0xc7419083690cae 0x30443528bbe98df 0xfb41f7817d06f6) (w 0x2efe190821b1062 0x31c644081a50699 0x31ce0d5818b0cb9 0xfb41f7837b1431)) (q (w 0x31de0c9824e98eb 0x2ec61b18bd71761 0x107c63cc27f0d99 0x1ca456987c098f7) (w 0x1f042288ad38f72 0x132a63ec7b90e86 0x6aa2e7c5970b9e 0x1ce263fcaf118ae))) (q (q (w 0x6aa640c76908a2 0x31846394c838316 0x23c0bd8830990b 0xa341e88c72990f) (w 0x31ce10d82330532 0x31c2644c1a51101 0x111c3668377050a 0x23435e83e9083e)) (q (w 0x22040ee81ae883f 0xda42d789670316 0x107c1f583410606 0x107e18e821b02ee) (w 0xfac0e683410361 0x8cc13f8c7b055e 0x107e046821b083e 0x31642d5896b07d5)))) (q (q (q (w 0x86c4c78587083e 0x2ec218ec31d0cf2 0x31a220fc60f0d7a 0x2bc463045af8096) (w 0x69c63341cd839a 0x161c25785671886 0xb1432e427f84fe 0x81c2c382eb050a)) (q (w 0x2ce463b81450d4a 0x86c639829d02ee 0xdf42e441458c7e 0x2ec60ee865c92d7) (w 0x319e2cb853f0995 0x1d5c3cf859d1631 0xa142c34c698f36 0x3ca63dc24b18e3))) (q (q (w 0x884578824b0506 0x64c59a806303fe 0xd8c1bf8b29181a 0x18e30383e91432) (w 0x3ce13589db0479 0x92c141c5830b81 0x1eec40087be981b 0x306c11a48018f82)) (q (w 0x1ad4608821f189a 0x1e8c51987a09837 0x307447b4c8b8f3a 0x322c41d880091ef) (w 0x2b543d0480193a6 0x30ac3de4ad58e7e 0x8f2445c7bf1116 0x28243be4c2b84d6)))))))) (q (q (q (q (q (q (q (w 0x17ac3ee4c8d8b66 0x32466468c8f8bda 0x1c6c3e683b5172d 0x17c451a882d0946) (w 0xba410e83d0972f 0xafc14d8a410242 0x168435c8931088e 0x1eb42f686730ce2)) (q (w 0x10bc64887d91892 0x306e1918c1a9927 0x1fa461d8c958f9a 0x324c3ef87370fc6) (w 0x115c1fc831b073a 0xc041f6837b145a 0x17ac4d34c9787de 0x32663d687e10ec6))) (q (q (w 0x251e64c89471919 0x117c21784570efe 0x1c5a64bc3ed192e 0xd340b28033146a) (w 0x1cc43f088b30e96 0xddc6478c8d0fb2 0x251c22f84651926 0x115c21783e9083a)) (q (w 0x317462d48b3811a 0xc0c1918c109927 0x32761808c669937 0x323c3bc8c8d18be) (w 0x269c3d34c5f811a 0x32743be4c9f8eba 0xfac62f845f1932 0xfe2459c4571166)))) (q (q (q (w 0x28a262fc07f1936 0x118c62f4a298822 0x328604d894c98bf 0x128c38d83b51205) (w 0x317c1f5842f146a 0x28a43e68ca10ed2 0x1d4422b85f102ca 0x32843b44ca3811a)) (q (w 0x328c3ef845f194b 0x329e39b87b30fd2 0x56c1fb8c971166 0x117435d8bd69167) (w 0x14ec4cc829b0dc2 0x28b461b8239139a 0x14ee0be83ed0d0e 0x1d8235dc45118a1))) (q (q (w 0x1ce2628c7ab134e 0x28a435d8c9782b2 0x2fca35dcc9f18a2 0x2aac5f9c3f90032) (w 0x327e232846306d2 0x1aec39389a70e3d 0x115c183830b193e 0x1d9a654c08d02fa)) (q (w 0x327c655c7b1134e 0x323c4ae830b1952 0x1d9264fc17d08ae 0x16962f587590b4a) (w 0x16944d38bd50f5d 0xc2c5a18607032a 0x117c22b85eb12ba 0x1fc0478c9f0efa))))) (q (q (q (q (w 0x156428a84e292bb 0x2d0c30381950fce 0x1f7c256830b0bca 0x273414c899897ab) (w 0x2f541f586dd0dca 0x328c3ef845d08b2 0x1cdc3d987e90b42 0x1fc047817d12ba)) (q (w 0x22cc0ad83f70a76 0x1b7663387788a77 0x5c45148c95172d 0x1b743e087370fbe) (w 0x1f82459c30113a6 0x1eca5eac7e9191a 0x251c64ac737194a 0xdec5ea88b308be))) (q (q (w 0xfb41f78a2d085e 0x314a459c9d308ae 0x14fc49888290b42 0x2fac62484910b2e) (w 0x313c6498c349053 0x23422b882918be 0x328c3ef48298602 0x20a45eac7370f66)) (q (w 0x32343bc482993a6 0xfac2178bd5186b 0x20a64e9877d1052 0x10bc1f58c9d1955) (w 0x325422b89471932 0x274c459882908be 0x30f430386de9053 0x8dc4e6830f043e)))) (q (q (q (w 0x22ce0be83ed07de 0x2fcc459895d194d 0xfdc29d882902fa 0x424175453b82b6) (w 0x2f0414d86f708ce 0x19bc2b786c10916 0x28b461b837b1286 0x8245d383ed07de)) (q (w 0x20a61be856e8def 0x257643d88b386ea 0x118c0478ba718be 0x2f041c08b8e97ab) (w 0x118c5ea83eb171f 0x2a3a5eac08d174e 0x20ac2d085e30516 0x15ba547c7590b66))) (q (q (w 0x56425183b50da2 0x2cac39346d18b2e 0x165c1048a8f0da2 0x320459587408da3) (w 0x1b4662886d108a2 0x115c36885ed0eed 0x2e3a368cc49011a 0x3252547cba7083a)) (q (w 0x1b461048bd50da2 0x20a6499882906d1 0x123c2b7837d1285 0x2fcc0bb823105e2) (w 0x8245d388291556 0x2fca5c7c4590dee 0x123455582f10462 0x2e9c5c783eb13ba)))))) (q (q (q (q (q (w 0x1bdc36886f70412 0x1b4629d83f702b6 0x1bde2d082d912e1 0xfe23ddc7ad0f76) (w 0x5ec5c7c87b1836 0x165c2ea4bd58472 0x295a60dc5b30f76 0x1ecc3ef82d904ca)) (q (w 0xa2c60d87c10e6e 0x10bc22b846517aa 0x24bc26c4a5786f6 0x5dc2c2821f043a) (w 0x8e411a87af02f6 0xa2c2d0859d0a9a 0x124460d89710b1e 0x95a497c45717d6))) (q (q (w 0x1ecc3b485a10136 0x24bc12bc7c10e6e 0x161a497c42f14ae 0x79c35281ab0456) (w 0x250c0fa85690aa2 0xa4c15286630d4e 0x2f541b48bc10ce2 0x8ae1bd84650dfe)) (q (w 0x1f7a4a1c5ef17d5 0x8ac4a187c10bea 0xfb41f78a2d125e 0x168462a89308457) (w 0x306c22887aa925f 0x24be4978c530e82 0x9524a1c4510941 0xb641328a578b42)))) (q (q (q (w 0x1f0439b87b317ab 0x17bc2f687b897d7 0x2345f5892f1837 0x1d6a115c4570456) (w 0x16cc2f787a51182 0xbec2948a1c9183 0x1d64629815705a6 0x163c2d0854d0e4e)) (q (w 0xb4e5fb849112e2 0x115c3dd859712d2 0x8ac22f888704ae 0x1b4429d83f702b6) (w 0x95e013834a8457 0x2a84368c21f0c1d 0xfbc3438237061e 0x1eee5d5817d07da))) (q (q (w 0x14bc497c21d18d5 0x12a456e84210b0e 0xfe41ce8b2906d2 0x1fc04783070616) (w 0x5f45f987bb1556 0x10745a18446943b 0x1af450e83eb139a 0x23c03f8aab0c0e)) (q (w 0x5f45f987bb011a 0xfdc0ad853b0456 0x14ee34683f88457 0x161c1d084dd0d49) (w 0x1a9c5df83690316 0x164463a860f12ce 0xa4c0728077000e 0x8d45168ab5190e))))) (q (q (q (q (w 0xfb41f7837b0436 0x2e3a003c83102ee 0xdec003853b08ba 0x321c1f683ef145a) (w 0xb04644834a800f 0x1b341ce8399083e 0x161c21086cb08ce 0x1bb46398c770d3e)) (q (w 0x181c2c88aab011a 0x86c55a800700fe 0x64c594468d990e 0x28761fc824f0d4f) (w 0x1fc10d846518be 0x13740f485549543 0x263c3528193169a 0xd942108bb70b0e))) (q (q (w 0x2e3e378821b06ce 0x1a7c2c382850d99 0xa1610d888109ba 0x1a7c1198c790b0d) (w 0xd2c1428193034a 0xe741cc83a1083e 0xa16365821b08ce 0x1f7a20fcc1b0b1d)) (q (w 0x153420f87c11726 0x64c5a684dd057e 0x2edc2c3898f0d4a 0xa141b383650842) (w 0x1644555808d08ae 0xa1610d8aa100fe 0xfe4127831d0d4d 0x1fc3038aab0436)))) (q (q (q (w 0x1a3414283eb17ae 0x1c55586bd011a 0x86c55a8c8707ee 0xcb41fc42858456) (w 0xfac1818a1c863b 0xa1422e8b4313ba 0x1c03f8aab0c0e 0x86c55a8c8707ee)) (q (w 0x69c2d740078456 0xf140eb804b1886 0xa1630086650c3a 0x17543a684510fb5) (w 0x16cc2f185890b3a 0xf1c1058568883f 0x2c3402b82850ace 0x188c0be8aeb0316))) (q (q (w 0x51c183830b0c0a 0x184202bc6010c76 0x15a0e6c17d039a 0xda42108587095e) (w 0x73418586f10d66 0xaba02bc21b060e 0xe840eb804b04fe 0x62c02b83990746)) (q (w 0xc2c5508147039a 0x2340be821b060e 0x199431d861d1556 0x15e03f86010cea) (w 0x7364e6841d088d 0x5f40e6805707d5 0x15e55586bd011a 0x11745a189dd1379))))))) (q (q (q (q (q (q (w 0x16443038c7300ae 0x20c4119807f1556 0x321c55a800702fa 0xfdc0ad822b0436) (w 0x15e5d38538800f 0x30441fc41cd86d2 0x7b20ebc21f1432 0xfe20f6c1a9034a)) (q (w 0x8ae11a821f9896 0x110421d891303ae 0x75e1f78a2d07da 0x6bc0fa81f30795) (w 0x9c355818d0696 0x21ec33788390646 0x2fcc0bb821d1756 0x10ec48981d70456))) (q (q (w 0xfbc51683ed0882 0x76c6228a0e831b 0x6c42c2821d054e 0x3411b8239035a) (w 0x11040c6800102f6 0x5ee1f683ef145a 0xdf450c8c3f07f1 0x8b42c183e90b8e)) (q (w 0x8bc5f986050c9e 0x31620c6c07f011e 0x2fcc30381d79756 0x8b603f808f0457) (w 0x5ec117818d07d6 0x17241be81cc831b 0x1ac41e883c91566 0x161a0e6c6e3053a)))) (q (q (q (w 0x326c4c7822f8842 0x2d1a13fc07f07f2 0x178a142c59d0ab2 0x17221e5c5a105b2) (w 0x31ac18e45af8462 0x16bc1198295054e 0x9fc188836306fa 0x23c55586910d36)) (q (w 0x5ec1f4818d00fe 0x19bc62f8b0084ff 0x2eac311c08f10f6 0x8c41e4896b0ccb) (w 0x5ec1f4827f17e6 0x1a360ad83f7000e 0x9c37088a10a71 0xdf443d86730646))) (q (q (w 0x1a3422e84590b92 0x9fc5f981770462 0x1c0bd808f07d2 0xda213fc15b07ee) (w 0xd22346caab1756 0x1b6a013c323004e 0x1a9e22081f10412 0xbac178810908cd)) (q (w 0x10ec33786c10d4e 0x2eac353c441083a 0x7740a5810c8d57 0x16b441c80d703e6) (w 0x6c0d7869d0b0e 0xfe400c801d0652 0x119c1b486410c72 0x10ec62c866f0d82))))) (q (q (q (q (w 0x34a06bc441083a 0x2eac06b40d3859e 0x5dc118868d0d56 0xfac20e8441045a) (w 0x5ec03f818d04fe 0x1c48983f702b6 0x161c29b892e81af 0xfe459484a915ba)) (q (w 0x1a3444983670842 0x1eec047807f045a 0x35c0be8adf17e6 0x35e00383f702b6) (w 0x28b411a843b043d 0x321c48983ed07de 0x64c26e417b8436 0x22040ee8c40831b))) (q (q (w 0x5dc02589670316 0x87e300861d0436 0x16b410f85bd0465 0x51c0c6869f0b0e) (w 0xe842328347028a 0x31641ce83990746 0x244c21d83e90882 0x18ec30385911556)) (q (w 0x2ad40bd807f0c02 0x31fa0a2cc870436 0x1a7c1e481930462 0x16442108b8f0b0e) (w 0x2aac643807f0c0e 0x87e10d8ab502f6 0xa540ff8c830cc1 0x2acc2e481430462)))) (q (q (q (w 0x119c1ba837d0932 0x8b6365821b06d2 0x5dc0d480570b91 0x15e1b1821b0466) (w 0x62c44081dd0355 0x15c11882a70cc2 0x63434f85870b5a 0xe641d083110696)) (q (w 0x87c1168363073a 0x5141f581cd1542 0x181c34886e30c76 0x1fc55586010b22) (w 0x244c1fb815b02f6 0x86c55a8c87000e 0x774440405781ae 0x1644330818b0c22))) (q (q (w 0x8cc03f8295054e 0x2ad402b817d1062 0x1c06b821b190e 0x23cc1a08be0800f) (w 0x35e188805787f2 0x1e4a0a2c12108cd 0x1dc43908bd50292 0x5de61d87a08293)) (q (w 0x111c07881450291 0x1ae433786c1085e 0x2c7c10740f18ce2 0xfe4176806709aa) (w 0x117c245848d1026 0x71c143827b01e2 0x6b40d88bed038a 0x34007865f0502)))))) (q (q (q (q (q (w 0x1a2406b8003002a 0x19b432586550cd2 0xfbc1bd8a2d0ce6 0x2b32033cbab07da) (w 0xe6412b40d78c96 0x1a3c3398311073a 0x140008bf301ae 0xfbc516837b00ce)) (q (w 0x272c3cd406787da 0x35e3ef87ab0f72 0x1f7c3dc88190f35 0x1f7c60d8c5081e3) (w 0x51622b845d08ca 0x1c1fb815b00cd 0x336066807680cf 0x7f41e880cf1281))) (q (q (w 0x2fb40d681b1031e 0x183c00a800d001e 0x1b042338121019a 0x19bc1b48bc10caa) (w 0x2a3a007c37b0ce6 0x10bc22b89470412 0x312453e8c90819f 0xe641d0846515f2)) (q (w 0x6c2007c42f001e 0x56c007417b83aa 0xfdc5168067000e 0xfe2007c3ed07de) (w 0x2eac43d80678646 0x10bc0a441a98002 0xfb41bd81a9001e 0xfdc00383ef145a)))) (q (q (q (w 0xb74486400f82b6 0x1d5c2d985a1163e 0x2b020a4c7931916 0x230416941cd8412) (w 0x16cc58f854d039a 0x10e40a48599128e 0x10bc21e848b091a 0x116422e845707da)) (q (w 0x56c007845f15f2 0x2ea2007c00707ee 0xca45d04149857e 0x2fcc0138b1307f2) (w 0x1a5403e808b086e 0x19cc3378bc10c96 0x323c61a421f87d2 0x2a3a12bc42f045b))) (q (q (w 0x82410f827f8886 0x95e20e846504ae 0xbc2143cc911891 0x82406780ef01d2) (w 0x33e2178257050e 0x1e8c3f18c251525 0x11940d4887481d3 0x195402b40ef88c6)) (q (w 0x95e43d80578c96 0x119400986ff0352 0x31743b942cf88c6 0xb3c181877d0ef2) (w 0xb4e180807901d2 0xb4c10488b3059d 0x1e407480cf07d6 0x1d9c2ae837085a7))))) (q (q (q (w 0x111e2d089a710e6 0x23c226ecc0307f1 0x113422387b10b9e 0xc042d98c8f18a2) (w 0x1e407482871892 0x111c2248c50888f 0x1e40748287191e 0x111e5cf872e850f)) (q (w 0x2cac2f181490e71 0x18462f685b30b42 0x2d6c30ec4dd1431 0xafc46d859d0f5e) (w 0x1d043ac807d1752 0x111c2f688630c22 0x82445980130b66 0xfac1698be5050e))) (w 0x1e40748457019e 0x19f 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,756661917841793065),(7,415985333737669000997225439252),(17,756661917841694745),(19,3837314620635906121735),(21,454899300049461268),(43,549913586936638144860605915536202938761220),(44,8892371093253319286929),(49,637592980461590245677168128452737078112059404925704126468),(51,5839069191),(52,53332689723417),(64,29139138748441),(66,238708374114467845),(98,64987179156600257604927636),(99,554661821920322225003855773841),(100,64987179224159200287596694),(102,225197025745076243),(103,1382787776390835039044318267518000186131677205),(104,4665518777507808689520197888180360),(105,3546202345348808409149722696811402628002185234),(107,8264699844156526608436),(108,990912328638914717),(110,14161248411),(116,76167787430468789033402392),(117,1139536614571647133),(119,247616723055367682755097935876),(120,8265132205116064530484),(121,869294244153688188),(135,8412530502476195242009),(138,67102983767833649421140112),(141,67103426624799407204384910),(153,53328260309000),(162,67704421118839312410476598),(164,860223266177130517),(173,92365956767769),(179,1139543211641372853),(187,4645228933009739177300423441514548),(189,4021858608821228085256),(191,3837377657284981858309),(198,4058752127206894788649),(202,463926292795170823),(212,30226650777111534502453255),(224,8892235973168326844552),(228,220455974060076),(230,42041906573247772561218232999414669344),(233,125906699329684),(235,1783494178291556439),(239,220702222412144666),(246,33247747647359167246745609),(255,1783457341564592145),(271,1382787776390835034093465616506028887571243029),(275,30225949715258441121996806),(277,2535558720700049864171448290131972),(278,1139531659520802912),(279,53882445848626),(297,101167351980185),(299,36904076117483524625137144708316647552637340794884),(318,67131490230869530513710367312881778694),(319,307043285734533586578026635312),(320,14905252968024146075666),(321,68726725247027),(322,16175128805),(331,563009333223710749),(340,68723033915421),(359,141574081916102049135055947305786569646101),(362,37479061866046405432672284),(378,179776191578188),(386,4612154448320548937801),(390,30830818484962226461728793),(398,12027736551054610333702),(411,9076843046386605293767),(431,70125630574459423940616337),(436,224306412503116),(453,134155989721293),(455,8744770122914773704864),(468,77379554463061318557016224),(473,309521885453336990341870534662),(477,468396903785209861),(484,8389353532),(485,1153058958460068023),(487,9445818460806728720560),(488,1819489987478298665),(491,77380144799411770892746909),(510,8892199937772560294033),(512,999917878962077846),(515,3285287),(527,633901772863415482060831981596),(530,77380144655278989221634208),(532,67708074096648892068585630),(533,247606143699950350403966746630),(537,62128917159968),(539,3431445694425239535622),(547,8264956549334615441432),(572,68010194893607205894095007),(575,4169419059958408093734),(579,69823140833611887920095368),(584,106115690315806),(587,508960090515644448),(597,213861857525859),(600,4612176966318350024741),(622,17281728695599525741612817365694824454),(623,131407277523143),(624,130857454854342),(626,1071984270166859976),(666,3837386691975785865248),(669,2515266407878315379145049003753476),(673,77380587633871627650564301),(685,3837386668332527419400),(690,118210252169366),(700,633901471333153050184327495884),(703,77380144830940816776732848),(711,140753462083774),(712,222652312633348),(722,76473450421154808844435486),(727,4612172457768235868181),(728,1819522427433730106),(743,1139536614638780605),(747,1153060608667254972),(749,32988906012697),(754,1135032463845720133),(755,16040198287),(764,9335137998564367016093),(768,213856219611140),(769,6509797396),(770,216055242866692),(771,218254266122244),(772,3726571104149598183449),(773,213858904293420),(774,216057927548972),(775,224851335888900),(779,3252489),(780,3318025),(781,3350793),(782,1159774877727256866888128183395127503775383556),(784,3350797),(785,16617297293869210476906659959361937429),(786,17531416866987303042596868),(787,3350799),(789,3219733),(790,3252501),(792,3318037),(793,3350805),(794,3186971),(795,3219739),(796,3350811),(800,3350817),(802,3219749),(803,3252517),(804,3285285),(806,3350821),(808,3252519),(809,8744567407048492089396),(811,3350823),(812,14646976032994075500562),(813,14757656497436332810258),(814,217707194990636),(816,222105241501740),(817,224854020571180),(818,2028478673568018857043170033049621),(819,1139543211305844895),(821,3350833),(822,213861052039244),(823,216060075294796),(825,222657145061452),(827,3219773),(829,310765968152494085),(830,3350845),(833,436899746759057433),(834,3350847),(835,3984965149811403989012),(837,3252549),(838,28715309021635663198593030),(839,3318085),(841,3187015),(843,3252551),(844,3285319),(846,218259904036963),(847,224307217989731),(848,217709342736460),(849,216060880781411),(850,222108194734179),(851,2535548817179735540610048201162793),(854,8389271629),(855,463926292258414633),(856,68725651284027),(858,30226798351064124178899015),(861,42540427911501231769217060709513543708),(863,5132014198392055422232060360851604),(867,3318111),(868,9003042540045457915964),(870,1837536825943212090),(871,1769982831532654650),(872,1842001388075270148),(873,93545605664988381443473147135517283645217700151607301),(874,3252585),(875,3285359),(878,139104395755620),(882,3837377668281373466665),(884,3726634146296164982804),(885,1134992872366907445),(886,35737819299871),(889,1040457421293019305),(890,32989040254996),(891,139103120662711),(892,72846082639502610793832584),(893,8486403092793753395252),(894,77380587615845131224531102),(895,1824010081726464031),(943,40134926139417),(980,139102650900639),(999,7895931627206777421888),(1003,8254898231),(1013,292766964819157021),(1014,56631359103055),(1015,1080990366620786742),(1016,8302025743848535761056),(1017,32989040255001),(1018,1098984424098472089),(1019,972895731106570438),(1020,3557031961),(1021,9445858996502916497566),(1022,140753462083795),(1023,4161200181),(1024,626473225859254233787735212084),(1025,999917878962176150),(1026,972895731106177177),(1027,9297884160865784561694),(1028,68010047175512486482985096),(1029,833265447134036008),(1030,495453140528439366),(1031,1139544860908855484),(1032,3505286745255513260062),(1034,869283249036984350),(1035,218255809839129),(1036,139102986444981),(1037,8302025743849005523104),(1038,1013430876934512799),(1039,508967237945262128),(1040,468430992873758767),(1041,833201119059836952),(1042,9076811512392851906713),(1043,8006751703237483102272),(1044,1010193228048634083570570797104),(1045,1139544861244620988),(1046,77380144799410671112683673),(1047,8006589573650897764380),(1048,30240126828564),(1049,42041906573270440252408935167459459104),(1050,972895730300870806),(1051,833250047998459944),(1052,3320765255823988736044),(1053,9445872513898734166197),(1054,9445602261634255151257),(1055,7896075758893232537752),(1056,508942496181780497),(1057,9445872513898734067869),(1058,833250047327371304),(1059,9445872508949925167261),(1060,35737282273297),(1061,1139511323186667673),(1062,6641553030194527731764),(1063,725165861937872960),(1064,725165861937872926),(1065,1153060607592603709),(1066,7969961822626411634841),(1067,1139534415481462938),(1068,905324691513737328),(1069,77380587521269540660576461),(1070,100617461899414),(1071,77380587521266241588428957),(1072,9445746394416664535193),(1073,9445872513899069612189),(1074,84122773667870),(1075,118209849516185),(1076,454896551270359060),(1077,563012082607030332),(1078,64987179116064012466552977),(1079,508942496047562769),(1080,887266306565939270),(1081,1153060609338491102),(1083,2140029502323630850052),(1084,32989040255012),(1085,30226466255621554296102916),(1086,563007134804353069),(1087,139103792046285),(1088,34088551882790),(1089,29140413874201),(1090,1139545962031309010),(1091,6509994013),(1092,454903698095939604),(1093,68916077493439759892652096),(1094,8855464076159572877366),(1095,4169401060404647960601),(1096,563017031214440493),(1097,6778749001),(1098,98966515687445),(1099,77378373754336014710857885),(1100,1026930678283411508),(1101,563017029805154357),(1102,1026930678417629238),(1103,8389607501),(1105,30240126828569),(1106,134155989721157),(1107,54429986775078),(1108,4612172464368527114300),(1109,88512363921416),(1110,508962288599375942),(1111,1613844),(1112,72846340826363998915141768),(1114,7121298997546894991409),(1115,53332622442525),(1116,35737819201567),(1117,1153060609338491070),(1118,12818243622),(1119,9194176537),(1121,292764215905927199),(1122,1220700),(1123,563017031214735452),(1124,68009493773195773224362132),(1125,68010194889103605864071327),(1126,562985690770677785),(1127,810733703222796349),(1128,8388845588),(1129,8523409192380991725769),(1130,9445859000901164523710),(1131,1139534415212847287),(1132,1076487316615069748),(1133,9445859000901164318879),(1134,134156258156613),(1135,12079800341),(1136,77380587521266241387438240),(1137,1026919675986346004),(1138,869299743522979870),(1139,563017031214735420),(1140,3837386691973973729321),(1141,896273507364388902),(1142,12953518263),(1143,11732629165626513375262),(1144,9445872513900143747260),(1145,6912925769),(1146,4575224928076837388308),(1147,5131994383189664481317677265649692),(1148,130857387614406),(1149,15973810407),(1150,1013428677844189334),(1151,127558852731081),(1152,1085494519158988998),(1153,3837283095438514528273),(1154,131956697014313),(1155,495453140528439334),(1156,1013428677844287638),(1157,101167217672253),(1159,56631627399206),(1160,8254840870),(1161,8389042205),(1162,9445840982104407130316),(1163,100617461948569),(1164,633901773896676373164203933900),(1165,1085494516138713224),(1166,562985691240456221),(1167,16175128745),(1168,4612194980714644938793),(1169,563012082606710825),(1170,563005483657699353),(1171,4169432588350818648072),(1172,77380144799411771899830473),(1173,563012082607079492),(1174,103366442524693),(1176,1153060609338359998),(1177,1837530776884428881),(1178,8389402692),(1179,495452590638030889),(1180,53332421115935),(1181,3800308532600587206660),(1182,508942496047636512),(1183,6509797401),(1185,77380587521269540660183197),(1186,2147688467),(1187,76472749435847519725076510),(1188,4161200147),(1189,869295895300251796),(1190,12282224790),(1191,10804731924),(1192,6510305348),(1193,3691388975),(1194,5963285945831363328468749115490310),(1195,4612154448318535409700),(1196,1098984424299995164),(1197,4169450606599095320655),(1198,2292169806967276372622573484507140),(1199,468429891953041416),(1200,1098984424568447157),(1201,454907547728814105),(1202,1810452),(1204,17249050688),(1206,74356907868128919269482655),(1207,4462605536486921704839345655513116),(1208,1139545960554700990),(1209,486445941273698340),(1210,33853465129440271045066768),(1211,1139537714217492639),(1212,9999482905),(1213,19345063877848428137775132),(1214,20771479613851007104393243813638119452),(1215,10469187605),(1216,67076786446391),(1217,27203708975691972105781252),(1218,563012082607071292),(1219,4612194982366664204324),(1220,869298644079050780),(1221,33853243727977340482420752),(1222,68725651234845),(1224,54981420064788),(1225,1126030763626258622),(1226,53332689494036),(1227,1382787776556866801966525218232548181319950342),(1228,37480832969667857997201452),(1229,33852284393686771224117264),(1230,3984965149810598518789),(1231,13429788193594314162225),(1232,237713202851742565558676144132),(1233,1139545961830138078),(1234,277331515718272867916317237309),(1235,1153060607727427743),(1236,1630295),(1237,103908211408928),(1238,1139543211775811774),(1239,1139545961628680382),(1240,1139516820879220884),(1241,727939270727517390088096243718),(1242,1139544858291314836),(1243,7121271974299058536476),(1244,68725651152941),(1245,37782769240639187515318308),(1247,105007051849766),(1248,132506655056073),(1249,12953575454),(1250,11732683208822041722910),(1251,486445941273698372),(1252,139101174431925),(1254,468429892825489444),(1255,9335160520959879397580),(1256,307042983687456031321362907180),(1257,141295566585920),(1258,170159794680888893517021132847169688403996),(1259,27203708975695820664913924),(1260,57181383442509),(1261,106115557138556),(1262,224306882388046),(1263,1153054011261960382),(1264,328785314934104084),(1265,5132016674272133992992610159100052),(1266,77380587588827933520355534),(1267,66498484090639526938181777),(1268,4612140932571918204965),(1269,3837359659931050475552),(1270,14967037982),(1271,292768064330915872),(1272,364831706756415513),(1273,31435871794158843363450912),(1274,127555161366537),(1275,463906499438460975),(1276,56628540227591),(1277,468430992672694351),(1278,292766964148019217),(1279,120411020517574),(1280,55531511422981),(1281,563017030878896181),(1282,131407076196551),(1283,77379554490087314904653984),(1284,9445872513900143747292),(1285,37783101295547711215902773),(1286,468429891483254792),(1288,127558718357613),(1289,1080989266169634856),(1290,1139545961628442814),(1291,122602056810576),(1292,30225949719762040749342724),(1293,9334921800491338236064),(1295,1076457625304793192),(1296,6174449689),(1297,8117436686677362835496),(1298,4169459613797343305745),(1299,563000535318634528),(1300,77380144799411770624311449),(1301,77380144799411771564171424),(1302,6376087572),(1303,4563836953),(1304,2089303610390142339602944855695366),(1305,139104396026076),(1306,8892344075504718184593),(1307,76473450434700800018350225),(1308,846776247090618516),(1309,1153058959735447774),(1310,53880163885111),(1311,8302025743298712903840),(1312,35737685082141),(1313,41874596842751186963288375439537717276),(1314,5608368697541545656344),(1315,77380144655275689680035993),(1316,1139546510176297148),(1317,869298094323605652),(1318,1085478024068374697),(1319,77379738772829882695811100),(1320,77380587633871627650441309),(1321,139103321890973),(1322,722988418703555085364703068164),(1323,12752191671),(1324,68009493660596985775947921),(1325,563003286044024863),(1326,436884902143926289),(1327,77379554490089513994952861),(1328,1139544862318461157),(1329,77379554490089514531545245),(1330,67076786413621),(1331,58336906516562834594365576),(1332,62871263855890825760325768),(1333,1153054010657857726),(1334,76472860125378542650794137),(1335,68010268698602297154412704),(1336,9445818456958974894240),(1337,869294245227503764),(1338,292766964819157017),(1339,184665178586120209),(1340,9445746396616225120416),(1341,68010268680583500598075549),(1342,4169459613797343305769),(1343,1139543212245295132),(1344,436884902144081951),(1345,1108005919353659542),(1346,9076798003793396162710),(1347,508960088569397265),(1348,127558718480580),(1349,72846340934460285912645768),(1350,1067415241073754160),(1351,307043285734533586578026397724),(1352,1648379043718479911),(1353,125906430894228),(1354,14905527725537117085744),(1355,553978492321488928),(1356,1031424932129874068),(1357,127006345199799),(1358,591805464962424588981054767185),(1359,1040457420286271559),(1361,132506722296006),(1362,633901773896568260373860524053),(1363,1139514621720789020),(1364,711647912471830561),(1365,224853684822022),(1366,131956831232073),(1367,1013428126947401881),(1368,131957436235919),(1369,563000534513369133),(1370,47832447205383),(1371,562985691710226461),(1372,8388845593),(1373,851216067392167965),(1374,77378373754336013704224921),(1375,139104396042430),(1377,626473226744648405331644784657),(1378,9261373532570748764310),(1379,74357719556396108056346774),(1380,8389402644),(1381,141574580478012516496840492885108947304454),(1383,8892199942722040496288),(1384,131957302001805),(1385,544751650300133738586910736408),(1386,5192923331761019234943369325477916),(1387,77380144799411771630887057),(1388,1153056759436787835),(1389,138554573168781),(1390,59380540940324),(1391,8389435469),(1392,663629),(1393,454893802491289620),(1394,3837386693623442481193),(1395,463926291520200745),(1396,5192923328738667914020240177209492),(1397,56628540252201),(1398,1139545961628704990),(1399,633898146196781235403343790232),(1400,33539064520742),(1401,3837386668333064380454),(1402,9445818456958974501009),(1403,1139540462862344349),(1404,9297717489193711812632),(1405,118209782292633),(1406,139104060506341),(1407,255042852133805447216663412740),(1409,3542202753600092471326),(1410,999919528229519510),(1411,8389353540),(1412,309515235844869823108145528836),(1413,3691298835),(1414,1648378493358686247),(1415,15717068780756244143063044),(1416,468422195304538120),(1417,10773348927599706152964),(1418,831924723608170158329017245737),(1419,508963937866604583),(1420,9445859000901164343455),(1421,12953510057),(1422,9335065894779699314712),(1423,2515298598550983041090666382344268),(1424,563017029805154349),(1425,2292169807269803029477903456124964),(1426,2028481149447986697796929940766724),(1427,15053002574194771812358),(1428,30830486416546749686530052),(1429,139103321907359),(1430,35736208482312),(1431,9297992271997732044824),(1432,828759099802067089),(1433,3320765255823652986886),(1434,21761550277852453192908804),(1435,4169459613798484222000),(1436,14905261978522136944672),(1437,2292159902540267738383500297412612),(1438,495453140528062502),(1439,35736208482324),(1440,1098981675453817001),(1441,1783478785128718412),(1442,4612194982366663966756),(1444,30830929165428868883472390),(1445,3837386668332997222408),(1446,463904850171043881),(1447,56629010030633),(1448,17044108091400),(1449,134152566505533),(1450,1098978926540300436),(1451,1139511323186634900),(1452,468429893160902701),(1453,6912925703),(1454,4612176961917619044372),(1455,436884902143983641),(1456,161082346160172),(1457,8389492827),(1458,6936696433976766726237),(1459,279808000370424894123485380652),(1460,68726255525961),(1461,14905203422929881440260),(1462,68726255476809),(1463,12953510069),(1464,468429893160738821),(1465,463926292795146247),(1466,3837283095438514528281),(1467,68010268698602296885641361),(1468,143617668984422448746939432964),(1469,68726725271643),(1470,140753462083647),(1471,4021845109568224796722),(1472,563012082741321801),(1473,563012080190865453),(1474,279801652587471656092023791660),(1475,5838544903),(1476,1842011282874712068),(1477,10404369016175280226331),(1478,68726724984891),(1480,105007723020320),(1482,56628540153875),(1483,343044673413770864457645111736211406897193),(1484,1115661286357856176067371830755332),(1485,468430992672546863),(1486,92369178132567),(1488,807168341448865030987638505513),(1489,807168341448905566682886832169),(1490,2109623165751828967787132656943145),(1491,508963938873499696),(1492,292768063861006357),(1493,6376054863),(1494,1010196854752323958964562223110),(1495,1139545960756265150),(1496,1783460090947706924),(1497,1842028878281981956),(1498,563012082808234032),(1499,123314123377391768384897028),(1500,72846304040972138493558980),(1501,2535553770752728000226976734429188),(1502,1837524179479117902),(1504,37480242601799905253621788),(1505,594265624577617304826616905769),(1506,3542202753599958212638),(1507,3542202753600696451102),(1508,255042851801764045095341965316),(1509,35736074264596),(1510,38552277361872608571644550915801882760),(1511,623988276365172657641778036752),(1512,1085491220019667089),(1513,596757224529202736931106128008),(1514,12953510041),(1515,12839492374438441771036),(1516,13422600212),(1517,53330676228116),(1518,72846082666534654992187544),(1519,3837386693622771343398),(1520,400220582430492951235215441899464352120836),(1521,31132238179530104471863300),(1522,6641386365669414961182),(1523,3726535066004918345748),(1524,626464157476698031525408014364),(1526,727940178934492589958258294790),(1527,7379512865133846511646),(1528,106115020038268),(1529,468422192754098183),(1530,106113140752436),(1532,1576312652513779742),(1533,869295895300251801),(1534,436899746557763616),(1535,106115020071065),(1536,67076786462779),(1538,14905527711793221681202),(1539,17282032998601409581726821136954605572),(1540,66497561465179073204191284),(1541,1085494519158874310),(1542,4612172457768839995430),(1543,68726725025851),(1544,222855504012178968680335556614),(1545,6815169430293048153002001983479849),(1546,1031430429889437724),(1547,2089311044680134223620899460161575),(1548,8855252391033294995486),(1549,141304223498304),(1550,9335137989765655986204),(1551,8117436686674409259032),(1552,8412584591855708831772),(1553,468400752277233669),(1555,9334872255941459755036),(1556,152463782291859812992512113288832195100680),(1557,869298094323474580),(1558,76472675473252830457069592),(1559,508966138500735047),(1560,1098984424568430745),(1561,9334921795540850491416),(1564,4021858607171692167176),(1565,72846230253987597116801177),(1568,9500652770468108066127486679072313332726499426308),(1571,34156139369251540314693640),(1574,2515266406064705225736129496956978),(1577,9334903781686459678748),(1578,12819292224),(1579,1783487578738401321),(1580,217711691669582),(1581,9335047906772287815708),(1582,1139543212245459140),(1583,28715198278116977867481109),(1584,141569428867573553478963633728785825710084),(1585,4564032444321263321048973780254774),(1586,4016402432051002484603970919071768),(1587,139104396026052),(1588,633900865099094531538120245278),(1590,292768064599228445),(1591,1825632288867770111421064421892102),(1592,53880298102834),(1594,3689673084911405285380),(1595,56628540227625),(1597,441385202766725158),(1598,475406455328093235577469763608),(1600,8302030215556687446044),(1602,4415689118737930970432831653042667662799323140),(1606,1153060608197492848),(1607,141304223629408),(1611,8301759998481479745564),(1612,76472970805783603494436894),(1613,3320805786572240232466),(1616,12282224793)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1884193,get4 s1884193 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1884193 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e4c3ca85b30795 0xa1c6198770850f 0x115c07480cf1836 0x19cc02b40cf80f2) (w 0x15e00983030352 0x21ea074cc2312ba 0x28a2169c01300ae 0x1ce43a7874502b2)) (q (w 0x18ee51487a68c23 0x33a32fc07d086d 0x3c00383f702b6 0x122c07483ea819f) (w 0x15343d08a7d0412 0x25c42f485eb0f2a 0x16cc2d082dd134e 0x117c22b87930eae))) (q (q (w 0x1cd2334c45908ba 0x19c664c8a7f1832 0x4e4338820901d1 0x115c16983750932) (w 0xfa422c845d08be 0x16cc0e6894681d3 0xfac217848b091a 0x166422f845701d2)) (q (w 0x245c3ad40e98cd2 0x19c64d881cd8e52 0x124415a81571435 0x1c9c3ac87a504d6) (w 0x19a407486718ce2 0xa1a074c45f00f2 0x2be2334c7950bde 0x3c067845f01d2)))) (q (q (q (w 0x3e00383f702b6 0x64c1118c111691 0x119445c86ed07f2 0x17441da8a8c819f) (w 0x16cc2f682090946 0x1e742cb879b1812 0x115c067875702b2 0x28b40d4879b085e)) (q (w 0x3a61f683ef06f6 0x33607782230199 0x1e7c37d854d0319 0x2c6416d859d0b1e) (w 0x1d5c355c5fb0b66 0x1e5c184853b019a 0x3a43ca8a6d0822 0x28b422b879b0e4a))) (q (q (w 0xfb41f7837b085e 0x22e40c880ce81d3 0xfb41f7837b145a 0xc24565832c8a77) (w 0x19bc06686950006 0x11941fc81a91782 0xfb41f7837b145a 0x130e28784c2819b)) (q (w 0x2c0c1168209174d 0x1b6e40c87708d73 0x183c00a800d0359 0x1ae436d41ad9616) (w 0xdec2178a2d01d2 0x3a606683ed07de 0x1ae616d89db05f1 0x1f043ddc5f504d6))))) (q (q (q (q (w 0xe845cb87e914fa 0x115c581839d0732 0x204e3ef876902b2 0x33407487a30e6e) (w 0xfbc516842f06f6 0x2ea458740cd87da 0x1e82074c2091846 0x21d63ce879f050a)) (q (w 0x22860098c9b1651 0x2c3c47b80090699 0x10bc10f865f06ee 0x3a443a88a107d6) (w 0x22e44a481910326 0x3a61fc831b058e 0x1dc439082b51861 0x118c074876d0b32))) (q (q (w 0x1fa2074c0cd08ca 0x3a43bf421f850a 0x21d600c8a5481d3 0x21d41fc48b38322) (w 0x21d632286050322 0x15ba460c0070ed9 0xcfc11688f78412 0x1a4c0c9832c921b)) (q (w 0x193434488b3035a 0x24be1b28bb70622 0x16642e885291219 0x173c122490d8b66) (w 0xc042cc80790ef2 0x24bc3bb85ed121a 0x26fc2c745cf8026 0x63426d854d0b0a)))) (q (q (q (w 0x132c3bc490d8326 0x25762a284ca9283 0x1c1fb85cf07f1 0x2c0c181832c8b9f) (w 0x1458583f90326 0x1b0436288750d32 0x1c1fb85cf08ce 0x3a40668bab0026)) (q (w 0x56c1fb8007001e 0x9fc58145cf9182 0x8b413fc41d0412 0xfac1fc842f073a) (w 0x1c00785cf01d2 0x1f322e7c15b07ee 0x14442a68a7d067e 0xa1427384e90fd2))) (q (q (w 0x259e18d87e30b3a 0x23cc585892f1341 0x1f9c4b5c1930652 0x173c07483f912ce) (w 0x1c00780cd0026 0xfdc5d5815b07ee 0x20b448187cc92cf 0x9fc3f48bcf0be2)) (q (w 0x1074409836306ee 0x5644b383eb085e 0x1e8c39b87df0ed2 0x1c00780e90b9e) (w 0x1df213fc15b07ee 0x173e3bc877b050a 0x173c62b817b0ad5 0x8840c58b0d0cba)))))) (q (q (q (q (q (w 0x1a7c321858714aa 0xd0430786070c02 0x10844978323067e 0x21d436086e708ce) (w 0x1674553879e82f7 0xafc20fc931083e 0x115c0bd807d1292 0x4c4b58c1b0026)) (q (w 0x2bb42ac877c82f7 0x5ec1fc456b8b3a 0x1d5c355879482f7 0x5ee5d5817a8d57) (w 0x194c3d085970985 0x266a261c79d0f3e 0x191c4a981ff0396 0x2fcc4598ba10442))) (q (q (w 0x1a544508c9b156a 0x315a0ffc01310ea 0x22cc5d082210c8e 0x228464d8695156a) (w 0x2392329c01310ea 0x241a68c7d1032 0x107c15f894910ea 0x119c22183770d82)) (q (w 0x107460d84571606 0x3a40bd83eb085e 0x3c01183f7019a 0x68400385b904fe) (w 0x2b4c40c8c68883f 0x107c1ce8399068e 0xfac21785b31836 0x334074827f02f6)))) (q (q (q (w 0x3c01183f7000e 0xb4220fc1a10b72 0x8840048685188e 0x2c3c1c083770d96) (w 0x2c0c2338251049e 0x2c2c5ad839d086e 0x200420f8193121a 0x16cc1f5842f083a)) (q (w 0x3a422b8c1b02f6 0x16e400780cd04fe 0x68401183f7000e 0x107e51487a082f7) (w 0x7fa400c22118f5 0x3c00383f90ca6 0x5ec22c845d0b72 0x1e7a0ffc1a107ee))) (q (q (w 0x20b63ab879512ee 0x1a14459c9c50b0d 0x239634a869b0d46 0xc0c35a8c711899) (w 0xfe40c588e5065a 0x1403a8b0b1292 0x117c2dc800f03fe 0xfdc0bd845908ba)) (q (w 0x7a412541ff8342 0x63426d85550b0a 0x4dc24c46b58326 0xda41ba8303166a) (w 0xfdc0bd845908ba 0x29540d68b0f07d2 0x2c2c5ad86010c86 0x4c0c980070046))))) (q (q (q (q (w 0x7fc0d085b9001e 0x2c2c1dd8090826f 0x2c345f4882c83ff 0x18a40ff88e58326) (w 0x10e4339866d0dde 0xfac217843d0916 0x115c0118007026e 0x117422f85b9001e)) (q (w 0x6841fb817b08b2 0x1bbc47281ac826f 0x10e433981a913ba 0xfbc217843d0916) (w 0x115c003813707da 0x117422f85b9001e 0x6841fb817b08b2 0x4e45fe8368826f))) (q (q (w 0x23960098b0f0c1e 0xc0c24c82e51741 0x6a41fc825106ea 0x21d434a88e50322) (w 0x16e40078023000e 0x6841fb845908ba 0x4c1f4817b026e 0x1a8c3678586921b)) (q (w 0xcb41818c4c8d9f 0xfe416086cf0d2a 0x243400280751292 0x116422e85b9001e) (w 0x4dc0d083f702f6 0xbbc12485868d9f 0x243651e83d10b62 0x18cc3528b3903fe)))) (q (q (q (w 0x123421c89dd0ce6 0x1c36783eb087a 0x4dc22c845d0046 0xfdc2dc800f02f6) (w 0x24340d646cf8342 0x19cc0d486a51672 0xfbc246843913ba 0x16e400786cf07da)) (q (w 0x6841fb845908ba 0x2862367c17b026e 0x126452a8375068a 0x10f409c864307d6) (w 0xd161dd8b0f0c02 0xfbc21c81ad06d1 0x2c2c5ad834507da 0x116409b86cf0326))) (q (q (w 0x16e4007817b08ba 0x684011800707ee 0x1f3428884c8826f 0x5ee2cd83010606) (w 0x62c03a88b31291 0x1a1400981ad0c1e 0x2d0c34e81a9068b 0x116422e845f06d2)) (q (w 0x1f8c0bd87e68d9f 0x2c9c1fc417b8f46 0x160c2c08ab5068a 0x1c181817b113e) (w 0xfdc22e845f026e 0x5ee1fb86cf0342 0x70c4dc81d112a9 0x1a6c33b8657055a))))))) (q (q (q (q (q (q (w 0x19de1fc832d0d2a 0x18be31786490311 0x145f9809103a2 0x12642d680e70cee) (w 0xdd41be889f0b92 0x5ec007805705a6 0x116422e80070046 0x4c1f481a107ee)) (q (w 0x1b3e0ea818882f7 0x166c1f5843d12b1 0x1cdc3f187c104d6 0x1c0bd89350f46) (w 0x5ee09b81a10046 0x12ac2c3827b0cb5 0xf2436786430c92 0x3c169842116f6))) (q (q (w 0x2eac5f980050026 0x19260d083f7000e 0xfe42c38341180d 0x68400384dd00ea) (w 0x12ac2c344dd8026 0x2c2418880750d12 0xfdc169842109ba 0x4c0d0800f000e)) (q (w 0x12ae1fb8bab0c92 0x13765f98b131745 0x1b143228699063a 0xd9418184670d82) (w 0x1c1fb84ab06c6 0x432255c0130342 0x1c9a071c0e301ce 0x1722324c25d04d6)))) (q (q (q (w 0xa5c30581dd01c6 0x192c0e586310122 0x7452a81af0c86 0x2fcc1fc80190036) (w 0x19dc2e4401b800a 0x1a5435185870b5a 0x2284196807d00ea 0xc0c1be801b07f2)) (q (w 0x12ac2328463059e 0x3c1fb83e90026 0x684011800702f6 0x18a45d5866c8037) (w 0x14000865b8122 0x155c0fa856e8cef 0x28d438546898ace 0x173a459c725109a))) (q (q (w 0x2d242dd83430d12 0x2f8403a83f90b0e 0x243633986ef161e 0x2434004801117d9) (w 0x316432386510d3a 0x110433b8bc708ca 0x6c1f58445083a 0xfdc0118007001e)) (q (w 0x24ba00dc17b0342 0xfdc0d483f90646 0x30e2486c1a1000e 0x198415585c703aa) (w 0xfe41138a550316 0x190c21085870442 0x18042c8869f06d2 0x1c1fb890d0c1e))))) (q (q (q (q (w 0xfdc03e8bab0342 0x259e00983e90036 0x1a1416882790b89 0x2c0c21085870d3e) (w 0x1d458589490316 0xfe41ce890d161e 0x8c00383f712ce 0xfa400d817b0342)) (q (w 0x17d435c490d8026 0x1f7c40387ba8d73 0x1cdc3ddc7c10ed2 0x8c003890d0f46) (w 0x24360bd81370342 0x1a8c34c84dd0689 0x1b0436286cb0c8a 0xd94181801308ce))) (q (q (w 0x1c1fb890d06c6 0x137600d817b0342 0x19842e782010ad9 0xcfc586818b0596) (w 0x21ec3778b0b1292 0x119400986ff01de 0x13741fc83f708c6 0x1f432946998036)) (q (w 0xfe4231846512fa 0x3a434c837d06ea 0xfa41fb817b09ba 0x68401180070036) (w 0x1eec3d144dd8b9e 0x2c0c2218441148a 0x1c1fb8023083a 0xfac0bd81370342)))) (q (q (q (w 0x194e1fb8bab09ba 0x19843448b150ad1 0x25242c382cb0b76 0x260234cc6ef00ea) (w 0x2c541a646a38b5a 0x173a3ddc0091846 0x19843dd80910d32 0x6440c58b490d46)) (q (w 0x1bbc35481ff161a 0x1bfc336862d0d3a 0xfe4222844118b2 0x1c329846501d2) (w 0xfac20e817b0046 0x6841fb801b09ba 0x5ee479887a8037 0xdf424c80e70b91))) (q (q (w 0x116422e817b06ea 0x24d4009843b07ee 0x194e009817a89bb 0x2c3a34ccca10ead) (w 0x684011800716b6 0x1dc4324823c8f77 0x1c9434c8792921b 0x1eec5ca890d0d33)) (q (w 0x194c1be85c90516 0x10ec49a801309ba 0x6c03c80070046 0xfdc22c845d08be) (w 0x3cc3e044dd8342 0x1c26e87a30e6e 0x1e409b81a10046 0x7360e687a489bb)))))) (q (q (q (q (q (w 0x192411e828b0791 0xfdc58181a10046 0x2d6c302490d80f2 0x119c1b2890c92cf) (w 0x22c4b386c107ee 0x57c38f490d80fa 0x73240ac8150e5e 0x2eac26e801b121a)) (q (w 0x1a640d0802307ee 0x7360d080070046 0x17d4476863b0f61 0x2fca31dc77702e2) (w 0x315c32386070312 0x6840038bb51372 0x1c84324863a8d33 0x17c4514463b8ee2))) (q (q (w 0x1c944268797121b 0x1a6431d87a10f36 0xb3c181837d052e 0x115c0118007039a) (w 0x1f426e81a107ee 0x73622283eb0116 0x18ee0b181710e91 0x1dc42cd864912b1)) (q (w 0x2f543ca46498ef2 0x73432487250f26 0x7360d080070046 0x2634125855105a1) (w 0x136c1d085850d6a 0x119a324c193031a 0x19241ce8321125e 0x1b9c360867f09ba)))) (q (q (q (w 0x11141f583f710ea 0x1c01183bb161e 0x64c5858b5b0342 0x3102324c1cd0036) (w 0xdfc084810b00c6 0x94447983f906ea 0xeec58783f701de 0x2d6c0d080070046)) (q (w 0xfac32481931616 0x2d6c1dd8b0f088a 0x1c0e681931616 0x18e00d81a10046) (w 0x32c20888f30f99 0x18043218a55003e 0x9ac58583bb16b6 0x1f7c07488070326))) (q (q (w 0x3c3d187370f82 0x1e400d84dd00c6 0x684011800707ee 0x111c3cd401b826e) (w 0x326c5658b4880c7 0x3082074c3f70352 0x23443b8826b182a 0x68401187210036)) (q (w 0x3bc0d088c081df 0x2c3458f89d281df 0x6b417c86ef0326 0x27744c481a90ce6) (w 0xfbc21e848b0872 0x1da40ab82db07da 0x9ac22f845d08b2 0x3c3d18737019a))))) (q (q (q (q (w 0x8c00383f701de 0x1dc400d81370342 0x3362cd87f48037 0x3be3a089170e71) (w 0x1a4c085c18f1741 0xfe430a86130c1a 0x2fcc0d581b10072 0xfe408581ae839b)) (q (w 0x18c404880050072 0x192c349860b0c32 0xb9c0e681890c86 0x172409c81410542) (w 0x15c1ba837d0932 0x1174003802305a6 0x10ec35883f708b2 0x24d4009801b0342))) (q (q (w 0x42e5ca87ba80af 0x2524128819111c9 0x6c436785c8839b 0x191c1e883410542) (w 0x2d0c339887b1072 0x6c6358845908ba 0xdf424c82e30b91 0x73416281b106ea)) (q (w 0x24d4009805707f2 0xfdc22e84590876 0x6c0d08023000e 0xdf40d4861c80af) (w 0xa8c1f583c90b92 0xfdc03e808b088a 0x6c600d81a1000e 0x18340c4818f0355)))) (q (q (q (w 0x19141e885c90542 0x2c0c36086c706fa 0x1c1fb84ab08ce 0xfac00986b100ae) (w 0x902169c1a10036 0x1f643d5859b04c2 0x2f8442480388483 0x191430686570c36)) (q (w 0xcb619686950d36 0x145f9862f0121 0x8f41308c6286ff 0xc0403c87210482) (w 0x1c940bb879c8483 0x23dc12086fb0f36 0xc6c1bf832d099a 0x172414582a107f2))) (q (q (w 0xb3c1ba830306fa 0x15c011800707ee 0x4c18086b10362 0x5de0d0801b07d6) (w 0x198c36781f10355 0x161c5db84d30c9a 0x1d459083f911e6 0x1eec1b2842116f6)) (q (w 0xfdc0bb84ab05a6 0x1ac40d88057000e 0x68400d83eb0026 0xbc20bbc3f71756) (w 0x1a9c0fe82eb0212 0x6ac26986a48483 0x16f41e881890b0e 0x191c12082910542)))))))) (q (q (q (q (q (q (q (w 0xe7462c8b030ce6 0x1c587807507f2 0x107402b801b0046 0x90622081a107ee) (w 0x7f41048bab13a9 0x9040fecc2303e2 0x5dc20e84410cee 0x684011800707ee)) (q (w 0x5de0d880570036 0xf243608bab08cd 0x22c48e82a310ea 0x68400383f700fa) (w 0x6c60bb80570036 0x1b1434e822f08cd 0x2c2c0c581c90cba 0xe741bf8b0f00ea))) (q (q (w 0xdf4581422f87f2 0x8bc15083c90b92 0xe7408586b100ae 0x1c1f5801307f2) (w 0x6c0bb80230362 0x2e62117c1a107ee 0x8bc16388b91292 0x8c00383eb0026)) (q (w 0x6c40bb81a10036 0xfe445c8bc4845f 0x15c00d82410322 0xfdc20e81b102ee) (w 0x11040fe822f0882 0x6c1fb81b1045e 0x1bfc12b405780ae 0x1c0d48bc708ca)))) (q (q (q (w 0x2b241fb8a2d07de 0x68402b83ed0882 0x2b2436983f882ef 0x11041f781a911a2) (w 0x6c02b8a2d07da 0x19820bbc17707ee 0x28b45e341b1858a 0x14ec1f684411592)) (q (w 0xfdc02b801b02ee 0x1f40d488e480af 0x12641f683eb06ea 0x8c0038139087a) (w 0x9fc1fb845908ba 0x5de00d81a100ae 0x21ec07480751899 0x4c0e682c107f2))) (q (q (w 0x116422e83ed07d6 0x8c003827f07ee 0x6c0d08057001e 0x1f3460587e881d3) (w 0xdd4181837d11ee 0xfe43f3831b01d2 0xfb41f580130216 0x68400d87e3001e)) (q (w 0x3a60bb8057026e 0x2c343f38b1f043d 0x19cc37787e30326 0xfbc0d481ac8217) (w 0x2774319810b03fe 0x5dc074848b0872 0x3c13f845d08b2 0xfdc09b801b00ae))))) (q (q (q (q (w 0x3e0d08023000e 0x6e0fa81f31315 0x2e8a02bcbd50edd 0x172407384990036) (w 0x2fcc0bc84b71072 0x2d0c34b8607032a 0x6e4c6845d08b2 0x3a6295890b0b91)) (q (w 0x38c1fc81dd1741 0x1a5c3038053032a 0x14e3508b031072 0x12bc5f986250b0d) (w 0x38e2108b7b096e 0x5e425b80530b91 0x2634350860717e6 0x1c00d80e31756))) (q (q (w 0x22c03e81a107ee 0xfac007889315be 0x213420f401b931a 0x1ec2071c7251132) (w 0x2d64156410b8ab2 0x5de41081aa826f 0x5da0d4cc171072 0x6a45a44177982e)) (q (w 0x14dc5f983f9073a 0x17142e485ad096e 0x224c56f83f70792 0x4da0d4c00f07d6) (w 0x2d2425485870b5a 0xfe4048800500ea 0x1a841b4862d0cfa 0x161c03a8b0e835b)))) (q (q (q (w 0x2dec25b84af17e6 0x2eac0d641cd8842 0x1c01181a9039a 0x2b7c00d81a107ee) (w 0x3c1f5830f1126 0x2ffc3a4401b87da 0x6b6397879b0f72 0x6ac0f281e30219)) (q (w 0x83c4aa41df83be 0x2d24019814b03be 0x161c25884a917da 0x244002807500e6) (w 0x1944320866b07f2 0x2c0c35083690c5a 0x14ac29b85bb083a 0x1a0406941df9756))) (q (q (w 0x194431b860d0dfe 0x76c5f6864f0caa 0x2dc41dd85850952 0x4004801102fe) (w 0x16ec29b81df0006 0x11041fb841d1152 0x1c007843b088a 0x6c1f481a10046)) (q (w 0x52c02a810c81a7 0x184032810c80ab 0x1544818033035e 0xab40e382791366) (w 0x189c32b867d0c82 0xe745d68b491606 0x1074002807307f2 0x12a42c2844107ee)))))) (q (q (q (q (q (w 0x16fc25f81790972 0x6c21d844507d2 0x3c0d08023000e 0x34c2df899d0cb6) (w 0x111422083f7083a 0x6840118007001e 0xd0c2b740558036 0x12a45f64061835e)) (q (w 0x4004801116e2 0x5dc33040018122 0x16ec29b8587044a 0x1aa069c4a90976) (w 0x160c1e28077020a 0x170c01c855103d6 0x63c09b81af120e 0x12a400281c71042))) (q (q (w 0x16b46008b8c80d7 0x12dc025806b1072 0x2d2425480d302f2 0x19f431086a907f2) (w 0xda4339866d0c2e 0x1420e8b030d42 0x1e542fe80e280d7 0x41615982f881c7)) (q (w 0x11041fb8bab00d5 0x1541f78307061e 0x1c00d843b088a 0x1ae00781a10046) (w 0x18ec5148bff0e89 0x319407185f10e42 0xc0425681ad0efa 0x304c34440e3860e)))) (q (q (q (w 0xfe418d8ba101c6 0x1aa40ca8bf3096e 0x19b434b86070dde 0xfdc22b86a10ce6) (w 0xc3c0d08023000e 0x1ac5d5800f060e 0xfbc22083f7083a 0x6c21d844500aa)) (q (w 0x7a452e80388037 0x140c78907035e 0xa840488ba50cc6 0x6a430b862d07a2) (w 0x19cc44986b1061e 0x24d45648b4306d2 0xfdc22e84590876 0x3c56f8023000e))) (q (q (w 0xe40d740558342 0x185c1e880399092 0x1a8433988391606 0xfe41ce8b49182e) (w 0xa840e6865b000a 0xfac35881a9061e 0xfdc01183ed1126 0x6840078adf000e)) (q (w 0x305c01c406b80aa 0x185c33983d11072 0x12dc6078b490d42 0xfe45a480d302f2) (w 0x1420e86731606 0x1e9c48687b08073 0x2eac01c40e38e4e 0x68456f83f70046))))) (q (q (q (q (w 0xc3c00d806b00aa 0xf4201cc00f060e 0xfe425b8ba1181e 0x1a5c303819517e6) (w 0x4365d586a10ce6 0x2b7c18783070072 0x6c035841d001e 0x12c425c403987ee)) (q (w 0x31ba069c4a901a6 0x52e0d582eb03c6 0x9f41e881090511 0x16ec2df80330296) (w 0x194433984bf17da 0x2d241b486270d42 0x154a0a5c41d073a 0x1860d281ed00c2))) (q (q (w 0x6bc6148b0d0ad1 0x2124177810700c2 0xa4441c83d10592 0x52c0bc84b11152) (w 0x2c0c37780d31692 0x1cc1fc839d0ce6 0x18620e800500ea 0x75c31686510001)) (q (w 0x1c01c83ef00c2 0x1540078adf0046 0x6841fb801b00d6 0x6ac0f1865c8003) (w 0x2fcc63086071752 0x1f404584b70a6e 0x234444983eb0b92 0x422282a3131a)))) (q (q (q (w 0x68400d800f0046 0x12bc13c85c68003 0x1084342834505a2 0x64c5a48bad08c6) (w 0x1458589490316 0xfac44983ed15be 0xfdc1ce800f0002 0x5e45d881ae8037)) (q (w 0x2fcc00c822104a2 0x2c3c3168ab50322 0xc3c1fc801b0122 0x8c00383ed07d6) (w 0x6e00780010342 0xe641c82cb1605 0xc1c01c817912ad 0x62c0c9839d1692))) (q (q (w 0x14585894907f2 0x10ec007800115be 0xfda02ac3f7083a 0xc3c00d80550456) (w 0x160c2e14061801e 0x51c62081dd0496 0xe641d184650316 0x316432e804b026e)) (q (w 0x181c30f863f0cf2 0x1c21d8adf07ee 0x6c02a81a10046 0x12dc0bc8307061e) (w 0x3c03084b30d46 0xb34581404b8002 0xfe4128839d0072 0x1840bc804b0322))))))) (q (q (q (q (q (q (w 0x10ec007800115be 0x12e1fb801b083a 0x2b7c1fb80390499 0x1865d5800f0002) (w 0x161458783bb0316 0x12fc25e8bf30a6e 0x107421d8023000e 0x6c02a81a107ee)) (q (w 0x3c000804b07de 0x34e008865a80e7 0x15402583ef00e6 0x1c1fb801b083a) (w 0x3c56f81a10046 0x14dc3518c848037 0x3212025c607095e 0xaac2e340738c0e))) (q (q (w 0xa5c25d80730b02 0x1a82025cbf30096 0xfdc56f84b716f6 0x1f4045804b0c0e) (w 0x111444983eb11a2 0x3c0d080230036 0x11142e440738002 0x31040ee8c0c820f)) (q (w 0xe8c08380e701da 0x19740c580730732 0x1a8c0bc83f70c0e 0x22c02584b70966) (w 0x8c44988d100fa 0x6c22283eb0342 0x2ad2039c00f0002 0x12c25b80730506)))) (q (q (q (w 0x224c1f5807d0116 0x8c00d844511a2 0x6e00780010342 0x22c15189e90095) (w 0x224c1f5806b00fa 0x40d0802307da 0x432000c01b001e 0x3c56f830f060e)) (q (w 0x1541fb841d0036 0x7c4030404b8002 0x2fcc2c28b0f02fe 0x6c0118007097a) (w 0x6841fb841d0876 0x12c1f78055088a 0x34c000800f0a6e 0x107456f80070046))) (q (q (w 0x15422281a107ee 0x3c02583ef0002 0x6c4ce865a8037 0x111402a804b07de) (w 0xfdc0118001083a 0x3c56f81a1000e 0x6e15a823c8003 0x117c57c86710cd1)) (q (w 0xa1c3d1404b88ae 0x35c39085f501e6 0x1f045ab87a480ab 0x115c02a87950e52) (w 0x8c00383f70096 0xfb403c80010342 0x145e4831c8097 0x2e840ee866080ab))))) (q (q (q (q (w 0xfe4110825102f2 0x2ad40c88bf3032a 0x19cc34b80550c0e 0x15622e84591686) (w 0x9ac17c8c1b1485 0x20b43d140619312 0x291440a806100d7 0xe745a4846318fa)) (q (w 0x1f41fc8193057e 0x115c0028b0b1292 0x2004477825080c3 0x1ce25489370326) (w 0x34e3ef86b90ed1 0x1c8440a826b1392 0x115c039877100d6 0x119423186a081af))) (q (q (w 0x39e185868101ae 0x1834231867f01ad 0xe745d081dd0072 0xfe4110825102f2) (w 0x2ad40c88bf3032a 0x18407386970c0e 0xfac185830f00aa 0x12c00783ed1126)) (q (w 0x8c1fb80070002 0x19a43d1404b8342 0x1dc45f8872080c3 0x1c000845700c2) (w 0x1860d0802307ee 0x155c2a981f51065 0x25bc2cc8aa70b66 0x1cc0358c1f0f82)))) (q (q (q (w 0x277433986850dde 0x10f4245848d0872 0x8c003845f08ba 0x1074217800108ae) (w 0x1840d083f70096 0x197c1f7406b801e 0x10443e685e50646 0x17d423284a107f2)) (q (w 0x9ac22189c91026 0x10742568457183e 0x1c840b8800f07ee 0x10bc03580f10046) (w 0x68400380010096 0x1cfc15b8ae880e7 0x119445980790cbe 0x2264013890311c6))) (q (q (w 0x10441da87970d56 0x1e8c60d8a6d0946 0x8c390817100e6 0x18425683f708ae) (w 0x10bc03580f1001e 0x68400380010096 0x27645b88bc880c3 0x3c25486af032a)) (q (w 0x1e5436d87c080d7 0x10bc000800700c2 0x1d62025c1a10096 0x1762030c84b029a) (w 0xae407f816715a2 0x1ce2cc80ef0b66 0x2d242548a950b0d 0x23941fc8075132e)))))) (q (q (q (q (q (w 0xa3c54b40d78ce6 0xa0463640e78b62 0x4e407385870cb2 0x145f980910966) (w 0x2d0c339862d01ae 0x224c1f5830f0616 0x3c011800707da 0xfdc22c845d0002)) (q (w 0x1ca06bc04b0342 0x1c84077809300c2 0x17ac2a68bc280c3 0x16cc16e89a70bd2) (w 0x1843c987570b42 0x35c217843d0916 0x115c003802315f2 0x12c000800f095a))) (q (q (w 0x1860d083f708be 0xfac187830b00a9 0x18400783f71126 0xc3c183805480e7) (w 0x10e4030800f07ee 0x267c4ce40d780e6 0x76415840e782fe 0x25240d282c1097e)) (q (w 0x39c02a8091069a 0xfbc0ff8b0d14fa 0x1b843778b3901ae 0x277433986330cfa) (w 0x10f4245848d0872 0x1164030806b00e6 0x8c00383f708ba 0x6840258001001e)))) (q (q (q (w 0x186000877e80ab 0x17441ee83d30a8d 0x16642f685b3093a 0x2c745aa876e80e7) (w 0x522031c59900c6 0x8245d040d78412 0x6543d783f90ad6 0x115c613807d0c0e)) (q (w 0xc3c44983ed00aa 0xc2c23286a10d2e 0x118c007804b07d6 0xfb403c8b5507ee) (w 0x18c39087770b32 0x1e402a8023000e 0x18e03081a107da 0x39e1da83dd1785))) (q (q (w 0xba414f828f00a5 0x1c2c39f820700fa 0x129408e816f02ca 0x24c42a682bf01ce) (w 0x1194231841115da 0x2f943cb85a10bda 0x18c3cd87250f26 0x115c011800700c2)) (q (w 0xfb402a800107ee 0xfac185830f1126 0x14e00781a10096 0x29f40718307068d) (w 0xe741cc83a102b2 0x18e22b8b030eb2 0x12e444e841100e5 0x1bf42ce87af0952))))) (q (q (q (q (w 0x174429480630202 0x309c2f685b30886 0x10bc17084ad08ae 0x1282031c599083a) (w 0x90c42e80b3016e 0x1ce13085990bda 0x3c030877700c6 0x14c21787210096)) (q (w 0x8c1fb845700aa 0x23643cf40638342 0x2b842548a7d0167 0x127205bc54d13b2) (w 0x238a071c41101ce 0x1e5c44c80270cbe 0x153405b8bc101c6 0x17b42d0846515da))) (q (q (w 0x1e6c3d1879317ca 0x8c003872100c6 0x400784ad08ae 0x107421780550096) (w 0x9e0d083f700a6 0x2c0c5a481911171 0x224c013805500d6 0x3c02583eb0616)) (q (w 0x1b12029c3f7073a 0x119c16282c10392 0x5e42c286ed049a 0x3c5e089cd13b2) (w 0x9c02a804b0002 0x1c82031c3f7083a 0x2c3a05bc1a10046 0x38e0c981951616)))) (q (q (q (w 0x29f2073c0550eed 0x218457683b50a9a 0x1ce441786110b3a 0x17b42d98863149e) (w 0x3ce208894281db 0x1d5c3cb873f02b2 0x14c23185ed01da 0x8c00380e307f2)) (q (w 0x15400083f708ae 0x224c1f68061004e 0x68402583eb061e 0x607380b7001e) (w 0x64c2a68b7d04a1 0x1f92071c457126e 0x17b42b587c91452 0x29f42088a9c81db))) (q (q (w 0x16742a687c90a46 0x2ea415f88db0b1e 0x56407685630412 0x3b62d985ed0342) (w 0x167449880d70ad5 0x17b407180ed0eca 0xfdc256845707e6 0xc044498061004e)) (q (w 0x39c05b800f07d6 0x602583ed0002 0x4231805307f1 0x33c1f7400187ee) (w 0x25240c88443086e 0x119416388b900c6 0x420e80270096 0x16743bd405387ee))))))))) (q (q (q (q (q (q (q (q (w 0xe1c48c857115da 0x17b42e881590946 0x1bf2031c5b30b32 0x17b403187650b3a) (w 0x1ddc390824705c2 0x1ac02984ad00aa 0x184000842f083a 0x115c007804b004e)) (q (w 0x3e0d0802307ee 0xed42a685591785 0x5642ce84a315da 0x3c3ab879f0bda) (w 0x1ac02987770e42 0x184000842f083a 0xfdc22b80070046 0x9c02a81a10096))) (q (q (w 0xc2c5d983688003 0x28041f683eb00f6 0x1d041fe870c800f 0x3e4458b1b0f62) (w 0x261c2e481d10309 0x2c6c3d940238a56 0x4f400780230f82 0xfe418d8019015e)) (q (w 0xc2c35086470c0e 0xfac003808300f6 0x12b40008a0107da 0x3e22c845d0452) (w 0x3c3ad8b1b0eb1 0x12ea007cb9d0e42 0x17140c2856d1332 0x4dc0e181dd03d2)))) (q (q (q (w 0x161411082d1091e 0x191c342867d0b06 0xda455a8251015e 0x2d2400e80190d42) (w 0xfac00383f90616 0x265404180871126 0x117422c800f0e42 0x412007c2290002)) (q (w 0x54c13485f505b6 0x2c6c085858e804f 0xb7454d404b8922 0x15640380d280a7) (w 0x1861f5830b178d 0x189432a81c70335 0x203426c83290b22 0x2dcc31240638952))) (q (q (w 0x18c2aa81c703ce 0xfb403a8bb30de2 0x12a400085871402 0x12a4031858680d7) (w 0x2de114806a80c7 0x163c2fa88c70fbd 0x231c3e040cf8922 0x1d4031854d019e)) (q (w 0x42c38a0107da 0x18e11480b70952 0x14a025c5f50095 0x12c3ad87a504be) (w 0x152025c7770ef6 0x12c46387c104d2 0x1841b3842100c6 0x3c5ce872108ae))))) (q (q (q (q (w 0x1f7c01387508097 0x9245ef40278ed2 0x171c29b893b0cc2 0x16441108675026e) (w 0x12a419485870c02 0x17d42f987dc80a7 0xbf4109877c80ab 0x94408e82bf00aa)) (q (w 0x2eec5c3801d015e 0x8a4134802700a6 0x1ec04183f91402 0x1dc41f5830b07da) (w 0x18e01387c080c3 0xfb40418061118e 0xc2c1ce8b030842 0x12c39083eb07f2))) (q (q (w 0x181a007cb9d001e 0xfe4045807d0652 0x12e56f83ed0d42 0x1e4041894b0e81) (w 0x4041f9883f07da 0x1865ce82690e42 0x2de44980070619 0x1dc2067c5171545)) (q (w 0x119439080b700c2 0x1092007c00f08c6 0x1e840a882630be6 0x22444a87570f26) (w 0x2d0c323802280c3 0x1843d189350616 0x1c844ca8089010e 0x3c5ce80010922)))) (q (q (q (w 0x35e55a8b3280c3 0x24d4564821b0616 0x1712071c7370e4a 0x160c2c28221026e) (w 0x1c5a4867d156a 0x2b7c1fc830706d2 0x22404187a3126a 0x116422e80e3132a)) (q (w 0x1e54034872881cf 0x18600780e700c2 0xfb40448b1b0f25 0x39e5ce872100d3) (w 0x163c46380530165 0x2c0c16d85f50842 0xe743d187570f36 0x224041807b0616))) (q (q (w 0x28041f683eb07f2 0x3c22b80e70e42 0x2884394405380c2 0x23b439340618f2a) (w 0x2ccc1f640b39046 0x2cc10d8ab515be 0x18400087370e4a 0x2cc05b80688167)) (q (w 0x184029846508c6 0x1daa007cb9d001e 0x10c0e040538002 0x84c41e875d00c3) (w 0x1a65b4877d0be6 0x1da44e98a470fd1 0x1a6000880b00d2 0x2d0c32380230efd)))))) (q (q (q (q (q (w 0x1a41f5830f0616 0x3c00080530452 0x84c41e875280d3 0x34a059c0550efa) (w 0x20543b580b301d2 0x202c03488c5014e 0x2ad2034c00f0002 0x26c3d880b38436)) (q (w 0x2d0c02186070186 0xc2c03f81570f96 0x1e843b3830f060e 0x1e44e985f3126a) (w 0x181c059849081a7 0xc2c0b18b4305fa 0x23c03f89350e72 0x20f43ab8769011a))) (q (q (w 0x34e069877d0426 0x14ac4c385af0045 0x26c05987b28047 0x2aac0ab80430186) (w 0x8c3d187690f9a 0xc2c5a183690c8e 0x34c44983eb061e 0x1a4007800100a6)) (q (w 0x8e03c845908ba 0x1a610d8adf01ad 0x9bc41b88230f22 0x3c05380010046) (w 0x8e1f6845908ba 0x1d8446488930eb9 0x1543be8213107a 0x15603c80a7102a)))) (q (q (q (w 0x2dec581839912b5 0x23243e640c38a56 0xfac18580c30fbe 0x43b580551126) (w 0x3c0538023102a 0x28a43c7405580f2 0x17d444980c30f0e 0x9bc3c8878915be)) (q (w 0x29c40a84570002 0x34c02a83ec81a7 0xd1a011c00f0046 0x1ed202ac39d0732) (w 0x8c3b840d39126 0x35e0598aaa8047 0x1dca073c1710eed 0x1ddc076c8c91126))) (q (q (w 0x202c02980e7020b 0x39e1f680790002 0x117c42689130c75 0x1ddc03c80ec820f) (w 0x3b622f810707da 0x1e446488930f99 0x1f7c0b883ed0fbe 0x117c073805301da)) (q (w 0x14c137800f0046 0x148454540e7801e 0x209c18080ed8086 0x1ee444983eb0f6a) (w 0x10c4d486f8820f 0x41c3df410b8822 0x202c3e0878501d2 0x208a083c8c50002))))) (q (q (q (q (w 0x213c06988c900d2 0x29c03c808d0e86 0xfb43dc80010f0a 0x39c3e081070f2a) (w 0x8c22f846508c6 0x10cc59d400f801e 0x166c26440238932 0x1d22069c51d00d3)) (q (w 0x30543bc40e794e6 0x2e7413487210106 0x1c82083c3ed001e 0x41e1f6810711be) (w 0x326c0a180210695 0x20a443d86411556 0x1fc0468013176a 0x24d418080d28043))) (q (q (w 0x43622f87690ec6 0x1b2209bca930ef1 0x9bc09b41478602 0x2acc215414980f2) (w 0x2134046863a8297 0x1de428e81b882cf 0x14c137877d0426 0x50a0bbc00f020e)) (q (w 0xda441c864103f6 0x17244dc85ad06fa 0x4c01180210b8a 0x20a20bfc08d07d6) (w 0x8cc555842b0396 0x1fc000821b0166 0x5fc16d88b4831f 0x1db43bf87530042)))) (q (q (q (w 0x4c011811d091e 0x117c22e845907d6 0x14c0a4826f014e 0x860bb800f020e) (w 0xa2c62f89c305f1 0x2cc559842b07d6 0x23243b787730436 0x1ddc3bf8bd50bea)) (q (w 0x840b3876d00fe 0x9bc00780010292 0x3e03c810700a6 0xfb2010c28b0d91) (w 0x8411e400f801e 0x3c3b841078b36 0x1d646298896801f 0x20b20a4c7410922))) (q (q (w 0x6e03c80070036 0x6c13480071059 0x2ef2003cb9d0e42 0x1c9c00dc0b31556) (w 0x16cc1e580070112 0x117422c83ed0bde 0x1e22b800f08be 0x1db40bbc59912b1)) (q (w 0x118c05b417f8106 0x1e6c35f8894816f 0x9a40bf419180f2 0x115c1f987210322) (w 0x1c720bfc4ad173a 0x224046872f0d7e 0x115c1f9807902fe 0x3c00383ed095a))))))) (q (q (q (q (q (q (w 0x5fe1348136800f 0x163c17d8529143d 0xadc16d81510ba6 0x22543ab859715aa) (w 0x20c044817f0f3a 0x2e7422b80790e42 0xfb422f85ef0b66 0x22520a8c00f000e)) (q (w 0x1e43ce879b13c6 0xad4525417f8112 0xfb403c872102fe 0x3c22b83f302a2) (w 0x5da003c007173a 0x2aac03e8781106e 0xca45a183690c0e 0x1e34406830f0616))) (q (q (w 0x163c2ce854d07d6 0x43aa82db12e2 0x117422f85ef08ae 0x6c0a4415188b2) (w 0x9bc4e4876d011a 0x16cc1e5800702a2 0x117c22b800f0bde 0x6e1f6845908ba)) (q (w 0x1e44e481670209 0x9bc4e4410584de 0x14c08283ec8293 0x6e00780070036) (w 0x1d4c15b82db1579 0x1db444385ef0e76 0x1c22f80530292 0x11444074105801e)))) (q (q (q (w 0x1de439d8597056e 0xfb43b6808d0eee 0x6c08280530292 0x28f2003c007001e) (w 0x15c4574400f89a2 0x175c2c4859715da 0x6e25185b30baa 0x1c9a003c0070ee1)) (q (w 0x1cca082c7930112 0x2243ab414996b6 0x1ec5d941518e3e 0x181a0b3c7250f3e) (w 0x5de03d80af170e 0x5fe08280d70e4a 0x19820c8c2c513dd 0x14841b04195944e))) (q (q (w 0x1c04395804107c2 0x126439881411126 0x66e1f583010d06 0xda20d2c92d07d9) (w 0xdd42478b4302fe 0x5fe009845908ba 0x2cc03f821b0295 0x1cdc0718725053a)) (q (w 0x4082817f0d06 0xfac1f6845908ba 0x52e16e825481c7 0x54407181a98b42) (w 0xd820d6c3ed08be 0x22743938521117e 0xcf44c541af8602 0x198451382030bca))))) (q (q (q (q (w 0x64417882ed0582 0x7061f583750ce6 0x7040d78b9114ad 0x66c14583b5091e) (w 0x11740d680d3034a 0x158c1f5830108b2 0x10545ce82e10bfe 0xfe20d6c48907e6)) (q (w 0x1c9c256807b164a 0xfcc20a8013035e 0xdd424783b50912 0x6563588194835f) (w 0x6440ca81770e6d 0x123c5a18673035e 0x4c22c845d06ea 0x34c0cd417787d6))) (q (q (w 0xc041f6825f02ee 0xfcc20a8b9d07d6 0x52434641778912 0x4c48f81670112) (w 0xdd41b482e10bfe 0x2e741f5845908ba 0x12242ff817707da 0x17220a4c2e1035a)) (q (w 0x1c9428e829d1422 0x524341819b0e6e 0x2e7420a81ad02ee 0x17fc1f5830107e6) (w 0x6520a4c2e10912 0x1e443c181778322 0x6b602188588337 0xd6a0d7c563113a)))) (q (q (q (w 0x70602185211352 0x6bc0c881950bca 0x6be180819b01a6 0x43444981c117dd) (w 0x6bc12389170eaa 0xed41ba848f0ce6 0x116422e845f0002 0x12242ff83eb0602)) (q (w 0x22c2086c14905c2 0x22740d7c03d0a42 0x17220e0c3010e1a 0x194c2c385b10a6e) (w 0xb8c0ce84d30cc2 0x252458582c50582 0x194404880050446 0x11745a186730c5a))) (q (q (w 0x70e09c801308b2 0xc0c38b81af0f8d 0x1d4a0d7c3010616 0x6bc0e181c1122e) (w 0x1dac06983f90636 0x8a408684990282 0xfac180845f0002 0xb8424485ff07da)) (q (w 0x34e0038149014e 0x2acc32384b7030d 0xdf42c18b430466 0x43614e85c90b8a) (w 0xbb20d7c7910f02 0xa740ca82f103ba 0x71e3c987b30383 0x35c0c881950f45)))))) (q (q (q (q (q (w 0x1d5a0cac3ed038e 0x94c3b441c784a6 0x6540e381c10393 0xdd424783690ce6) (w 0xfac22c845d08be 0x70e0e183f88383 0xda43b781cd81ae 0x29c1f5845908ba)) (q (w 0x76614e85c883af 0x1f5a0edc7930f66 0x227c0efc5c905c6 0xfac1be87a303cb) (w 0x7640d687cc83d3 0xc0c1be81db03d2 0x12242ff856303ae 0xfac00981af05c2))) (q (q (w 0x1a345ad876483d7 0x76401e837d1236 0x71c12987691552 0x6bc0e0849903d6) (w 0x116422f800101a6 0x17fc1f683eb0026 0x1c0a482e10912 0x19cc0e1819a81a7)) (q (w 0x12620cdc45908ba 0xdd41be889f03be 0x21143c8819b8336 0xfac114826d04c2) (w 0x12dc29c41df814e 0x17142c18ab30466 0x211459781db053a 0x6540e68267014e)))) (q (q (q (w 0x11741b486730dc2 0x6bc13380a708b2 0xfac1f6801303be 0x2f320f5c001000e) (w 0x10c1f08215050a 0x1f8c3e6871b0a3a 0x4740a081e903b2 0xc0c1be849903b6)) (q (w 0x99c0f5830b06ea 0x52406981df035e 0x41f985ff0ac6 0x4c180848905c2) (w 0x34e00383ed07d6 0x1d54129819b0f05 0x40ad8791173a 0x1c1f683eb08be))) (q (q (w 0x56e5c3860e8293 0x66e09f807b015e 0x1cdc39381c302ed 0x11741b486730336) (w 0x7b61f5801308b2 0x1a0c39b81070e61 0x7ce180830b06ea 0x7cc1b4819b0e41)) (q (w 0x4c03c845908ba 0x7ce00383ed07d6 0x1dbc0e181770efd 0x116422e80010ce6) (w 0x8a400383ed07d6 0x1eb20e1c1f3014e 0x792083c7b3020e 0x1a20f2c3eb06fa))))) (q (q (q (q (w 0x1a63f187cd0a3e 0xc0c24c810703ca 0x1e40e1830b06ea 0x1c1f5830107da) (w 0x2fba0e1c2290292 0x1d8c44980e9035a 0x91c48b8a9915f2 0x5240f980a70386)) (q (w 0xfb403c845f0452 0x6b62c182328293 0x14ac29985c5030e 0x1ecc0ed87b1053a) (w 0x28c20e1c1cd0f26 0x93c45082c50582 0x2cc10d83f90ffe 0x76c0f481cd80fe))) (q (q (w 0x70424c81d706fa 0x52422c845d01c6 0x400383eb07da 0xfb40a581508383) (w 0x4343b4414b8b42 0x7040a581c704a6 0x4c22f80010292 0x43600383ed07d6)) (q (w 0x126439b81e50e4d 0x77c0f683750d06 0xfb41f580010452 0x158c0e14149800e) (w 0x19cc0f58647032a 0x11740008b4306d2 0xfb41f5801308b2 0x1c0a480e3014e)))) (q (q (q (w 0x20a4173818e8297 0x15645e6418f81ae 0x8541f081958afa 0xf428f818f0fd2) (w 0x76438d87e30f9a 0x76c08e814103d2 0xdd4181837d0932 0x6bc071814b0616)) (q (w 0x117400083f30292 0xfac009830108b2 0x434069800707da 0x98412f8b9c81c7) (w 0x1cdc44d87248293 0x66c1ba83688297 0xfb41f580130d06 0x38c0a4810c8383))) (q (q (w 0x34c2d08ad88387 0x115c0a8814b05ba 0x11640e083ed08be 0x70c071800708ba) (w 0x34c133810c81a7 0x4c07181c3035e 0x1c00083ed07d6 0x1ec0ad8b2c81a7)) (q (w 0x24448e873681c7 0x38c39382c71292 0x43658183690c66 0x17c41eb85590af1) (w 0x4320d7c51707ba 0xfac009810d9756 0xfb400380d30452 0x43608680068387)))))))) (w 0xd041d98be31651 0x2c8435883eb170e 0x1d787f2 0x0)))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,6980034601),(3,468426594223579200),(7,4095641088664204140583),(13,5192923324204974729536496257441940),(16,9003042540049753153628),(17,2292159902540341565892191311888388),(19,623980117149110595602885099548),(21,454899300049461268),(28,1947346557761733558664032065798188),(37,309516143387856828964939612189),(41,11275141207),(42,468426593351049284),(43,12953264182),(44,8892371093253319286929),(48,8892235973168326844569),(49,623976489928727216567789797404),(51,5839069191),(52,76169558574642981759647816),(53,166076406358984603948985512187691543199769),(57,76472860125378540436103321),(64,29139138748441),(66,238708374114467845),(89,47832447229959),(91,250092603318455428587305820185),(97,309519165813126865675851759646),(98,64987179156600257604927636),(99,554661821920322225003855773841),(100,64987179224159200287596694),(102,1031430429687914649),(103,132506654916777),(104,4665518777507808689520197888180360),(105,9297627440843550589015),(107,1842020080041762837),(108,990912328638914717),(110,14161248411),(113,123615875081815678462894084),(115,67706967156876136889974812),(116,55617266090229096805867612),(117,1139536614571647133),(118,72846082639502610659614873),(119,6678424000340991131676),(120,8265132205116064530484),(121,633901772974240068841883541657),(130,819754098428919829),(131,5111652548232923948251143220199478),(133,8892344063956423483479),(134,23020680362683748247636263924363019246634906329092),(135,8412530502476195242009),(138,67102983767833649421140112),(141,67103426624799407204384910),(153,53328260309000),(155,101167217672292),(162,67704421118839312410476598),(163,9003042501010580348988),(164,833266548525039703),(165,76168968148202393189228568),(168,810734804546076693),(173,1842020077558374404),(179,1012704472011581367556073758724),(187,14905532212092636422176),(189,255045874559084491679942090756),(191,3691844252221506995653370503012373),(198,4058752127206894788649),(199,10323015088528890935673450950803148429173312462869),(200,35737819275296),(202,348489191426462936432727600191883768373384),(205,123616244115795036153749508),(210,103366442524764),(212,12349530271),(214,67623992074276),(215,41875570499936545272640557351580205213),(216,14905261980171605827628),(224,29319845731936120498298905),(225,41874373713952951840290756100449034316),(227,6789226076823238377502),(228,9297987776096632799262),(230,222855504085947927277190160405),(233,125906699329684),(235,20771662115918220260985135359772925956),(236,563009333223759925),(237,76169042061271781012414518),(242,4612100391928666185761),(275,30225949715258441121996806),(278,1139531659520802912),(297,101167351980185),(321,68726725247027),(340,68723033915421),(362,37479061866046405432672284),(378,179776191578188),(386,4612154448320548937801),(411,9076843046386605293767),(431,70125630574459423940616337),(436,224306412503116),(453,134155989721293),(455,8744770122914773704864),(468,77379554463061318557016224),(473,309521885453336990341870534662),(484,8389353532),(485,1153058958460068023),(487,9445818460806728720560),(488,1819489987478298665),(491,77380144799411770892746909),(512,999917878962077846),(515,3285287),(532,67708074096648892068585630),(533,247606143699950350403966746630),(572,68010194893607205894095007),(575,4169419059958408093734),(579,69823140833611887920095368),(587,508960090515644448),(609,626456903884949910397247062068),(623,131407277523143),(624,130857454854342),(626,1071984270166859976),(666,3837386691975785865248),(673,77380587633871627650564301),(685,3837386668332527419400),(690,118210252169366),(703,77380144830940816776732848),(711,140753462083774),(712,222652312633348),(722,76473450421154808844435486),(743,7517028452),(747,1153060608667254972),(749,32988906012697),(754,1135032463845720133),(755,16040198287),(764,9335137998564367016093),(768,213856219611140),(769,6509797396),(770,216055242866692),(771,218254266122244),(772,3726571104149598183449),(773,213858904293420),(774,216057927548972),(775,224851335888900),(776,5192853998653645111529437982343196),(779,3252489),(785,16617297293869210476906659959361937429),(789,3219733),(790,3252501),(793,3350805),(794,3186971),(796,3350811),(797,869283249036984348),(803,3252517),(808,3252519),(809,255045874559084491679942090773),(814,217707194990636),(816,222105241501740),(817,224854020571180),(818,2028478673568018857043170033049621),(819,1139543211305844895),(822,213861052039244),(823,216060075294796),(825,222657145061452),(829,310765968152494085),(830,3350845),(835,3984965149811403989012),(837,3252549),(838,28715309021635663198593030),(839,3318085),(843,3252551),(847,224307217989731),(848,217709342736460),(854,8389271629),(855,463926292258414633),(856,68725651284027),(861,42540427911501231769217060709513543708),(867,3318111),(870,1837536825943212090),(872,1842001388075270148),(874,3252585),(875,3285359),(877,139102986346560),(878,139104395755620),(882,3837377668281373466665),(884,3726634146296164982804),(885,1134992872366907445),(886,35737819299871),(889,1040457421293019305),(890,32989040254996),(891,139103120662711),(892,72846082639502610793832584),(895,1824010081726464031),(943,40134926139417),(980,139102650900639),(999,7895931627206777421888),(1003,8254898231),(1013,292766964819157021),(1014,56631359103055),(1015,1080990366620786742),(1016,8302025743848535761056),(1017,32989040255001),(1018,1098984424098472089),(1019,972895731106570438),(1020,3557031961),(1021,9445858996502916497566),(1022,140753462083795),(1023,4161200181),(1024,53880029634598),(1025,999917878962176150),(1026,972895731106177177),(1028,68010047175512486482985096),(1030,495453140528439366),(1031,1139544860908855484),(1032,3505286745255513260062),(1035,218255809839129),(1036,139102986444981),(1037,8302025743849005523104),(1038,1013430876934512799),(1039,508967237945262128),(1040,468430992873758767),(1042,9076811512392851906713),(1045,1139544861244620988),(1048,30240126828564),(1049,42041906573270440252408935167459459104),(1050,972895730300870806),(1052,3320765255823988736044),(1053,9445872513898734166197),(1056,508942496181780497),(1057,9445872513898734067869),(1058,833250047327371304),(1059,9445872508949925167261),(1060,35737282273297),(1061,1139511323186667673),(1063,725165861937872960),(1064,725165861937872926),(1065,1153060607592603709),(1066,7969961822626411634841),(1067,1139534415481462938),(1069,77380587521269540660576461),(1071,77380587521266241588428957),(1073,9445872513899069612189),(1074,84122773667870),(1075,118209849516185),(1076,454896551270359060),(1077,563012082607030332),(1078,64987179116064012466552977),(1079,508942496047562769),(1080,887266306565939270),(1081,1153060609338491102),(1083,2140029502323630850052),(1084,32989040255012),(1085,30226466255621554296102916),(1086,563007134804353069),(1087,139103792046285),(1088,34088551882790),(1089,29140413874201),(1090,1139545962031309010),(1091,6509994013),(1092,454903698095939604),(1094,8855464076159572877366),(1095,4169401060404647960601),(1096,563017031214440493),(1097,6778749001),(1098,98966515687445),(1100,1026930678283411508),(1102,1026930678417629238),(1103,8389607501),(1105,30240126828569),(1106,134155989721157),(1107,54429986775078),(1108,4612172464368527114300),(1109,88512363921416),(1110,508962288599375942),(1111,1613844),(1115,53332622442525),(1116,35737819201567),(1117,1153060609338491070),(1118,12818243622),(1121,292764215905927199),(1122,1220700),(1123,563017031214735452),(1124,68009493773195773224362132),(1125,68010194889103605864071327),(1126,562985690770677785),(1127,810733703222796349),(1128,8388845588),(1129,8523409192380991725769),(1130,9445859000901164523710),(1131,1139534415212847287),(1133,9445859000901164318879),(1134,134156258156613),(1135,12079800341),(1136,77380587521266241387438240),(1138,132044846312885654187475298225167846752262),(1139,563017031214735420),(1140,3837386691973973729321),(1141,896273507364388902),(1144,9445872513900143747260),(1145,6912925769),(1146,4575224928076837388308),(1147,4169450606598088564777),(1148,130857387614406),(1149,15973810407),(1150,1013428677844189334),(1151,127558852731081),(1152,1085494519158988998),(1153,3837283095438514528273),(1154,131956697014313),(1156,1013428677844287638),(1157,101167217672253),(1159,56631627399206),(1160,8254840870),(1161,8389042205),(1162,9445840982104407130316),(1164,633901773896676373164203933900),(1166,562985691240456221),(1167,16175128745),(1168,4612194980714644938793),(1169,563012082606710825),(1170,563005483657699353),(1171,4169432588350818648072),(1172,77380144799411771899830473),(1173,563012082607079492),(1176,1153060609338359998),(1177,1837530776884428881),(1178,8389402692),(1179,495452590638030889),(1180,53332421115935),(1181,3800308532600587206660),(1182,508942496047636512),(1183,6509797401),(1184,134156257886308),(1186,2147688467),(1187,76472749435847519725076510),(1188,4161200147),(1190,12282224790),(1191,10804731924),(1192,6510305348),(1193,3691388975),(1196,1098984424299995164),(1197,4169450606599095320655),(1198,1139544861512933572),(1199,468429891953041416),(1200,1098984424568447157),(1201,454907547728814105),(1202,1810452),(1204,17249050688),(1206,74356907868128919269482655),(1208,1139545960554700990),(1209,486445941273698340),(1210,33853465129440271045066768),(1212,9999482905),(1213,19345063877848428137775132),(1215,10469187605),(1217,27203708975691972105781252),(1218,563012082607071292),(1219,4612194982366664204324),(1224,54981420064788),(1225,1126030763626258622),(1226,53332689494036),(1228,37480832969667857997201452),(1232,237713202851742565558676144132),(1233,1139545961830138078),(1234,277331515718272867916317237309),(1235,1153060607727427743),(1236,1630295),(1237,103908211408928),(1238,1139543211775811774),(1239,1139545961628680382),(1242,1139544858291314836),(1243,7121271974299058536476),(1245,37782769240639187515318308),(1248,132506655056073),(1249,12953575454),(1251,486445941273698372),(1252,139101174431925),(1255,9335160520959879397580),(1256,307042983687456031321362907180),(1259,27203708975695820664913924),(1260,57181383442509),(1261,106115557138556),(1262,224306882388046),(1263,1153054011261960382),(1264,328785314934104084),(1266,77380587588827933520355534),(1267,66498484090639526938181777),(1269,3837359659931050475552),(1270,14967037982),(1271,292768064330915872),(1272,364831706756415513),(1273,31435871794158843363450912),(1274,127555161366537),(1275,463906499438460975),(1276,56628540227591),(1277,468430992672694351),(1278,292766964148019217),(1279,120411020517574),(1280,55531511422981),(1281,563017030878896181),(1282,131407076196551),(1283,77379554490087314904653984),(1284,9445872513900143747292),(1285,37783101295547711215902773),(1286,468429891483254792),(1288,127558718357613),(1289,1080989266169634856),(1290,1139545961628442814),(1291,122602056810576),(1292,30225949719762040749342724),(1296,6174449689),(1297,8117436686677362835496),(1298,4169459613797343305745),(1299,563000535318634528),(1300,77380144799411770624311449),(1301,77380144799411771564171424),(1302,6376087572),(1303,4563836953),(1305,139104396026076),(1306,8892344075504718184593),(1307,76473450434700800018350225),(1308,846776247090618516),(1309,1153058959735447774),(1311,8302025743298712903840),(1312,35737685082141),(1314,5608368697541545656344),(1316,1139546510176297148),(1318,1085478024068374697),(1320,77380587633871627650441309),(1321,139103321890973),(1324,68009493660596985775947921),(1325,563003286044024863),(1327,77379554490089513994952861),(1328,1139544862318461157),(1329,77379554490089514531545245),(1330,67076786413621),(1331,58336906516562834594365576),(1332,62871263855890825760325768),(1333,1153054010657857726),(1335,68010268698602297154412704),(1336,9445818456958974894240),(1338,292766964819157017),(1339,184665178586120209),(1340,9445746396616225120416),(1341,68010268680583500598075549),(1342,4169459613797343305769),(1344,436884902144081951),(1345,1108005919353659542),(1346,9076798003793396162710),(1347,508960088569397265),(1348,127558718480580),(1349,72846340934460285912645768),(1351,307043285734533586578026397724),(1352,1648379043718479911),(1353,125906430894228),(1356,1031424932129874068),(1359,1040457420286271559),(1362,633901773896568260373860524053),(1363,1139514621720789020),(1364,711647912471830561),(1365,224853684822022),(1366,131956831232073),(1367,1013428126947401881),(1368,131957436235919),(1369,563000534513369133),(1371,562985691710226461),(1372,8388845593),(1373,851216067392167965),(1375,139104396042430),(1377,626473226744648405331644784657),(1378,9261373532570748764310),(1379,74357719556396108056346774),(1380,8389402644),(1383,8892199942722040496288),(1387,77380144799411771630887057),(1389,138554573168781),(1390,59380540940324),(1391,8389435469),(1393,454893802491289620),(1394,3837386693623442481193),(1395,463926291520200745),(1396,5192923328738667914020240177209492),(1397,56628540252201),(1398,1139545961628704990),(1399,633898146196781235403343790232),(1400,33539064520742),(1401,3837386668333064380454),(1402,9445818456958974501009),(1403,1139540462862344349),(1404,9297717489193711812632),(1405,118209782292633),(1406,139104060506341),(1407,255042852133805447216663412740),(1409,3542202753600092471326),(1410,999919528229519510),(1411,8389353540),(1413,3691298835),(1414,1648378493358686247),(1415,15717068780756244143063044),(1416,468422195304538120),(1419,508963937866604583),(1420,9445859000901164343455),(1421,12953510057),(1422,9335065894779699314712),(1423,2515298598550983041090666382344268),(1424,563017029805154349),(1425,2292169807269803029477903456124964),(1428,30830486416546749686530052),(1429,139103321907359),(1430,35736208482312),(1431,9297992271997732044824),(1432,828759099802067089),(1435,4169459613798484222000),(1438,495453140528062502),(1439,35736208482324),(1440,1098981675453817001),(1441,1783478785128718412),(1442,4612194982366663966756),(1444,30830929165428868883472390),(1445,3837386668332997222408),(1446,463904850171043881),(1447,56629010030633),(1448,17044108091400),(1449,134152566505533),(1452,468429893160902701),(1453,6912925703),(1454,4612176961917619044372),(1455,436884902143983641),(1456,161082346160172),(1457,8389492827),(1458,6936696433976766726237),(1459,279808000370424894123485380652),(1460,68726255525961),(1461,14905203422929881440260),(1462,68726255476809),(1463,12953510069),(1464,468429893160738821),(1466,3837283095438514528281),(1467,68010268698602296885641361),(1468,143617668984422448746939432964),(1469,68726725271643),(1471,4021845109568224796722),(1472,563012082741321801),(1473,563012080190865453),(1474,279801652587471656092023791660),(1475,5838544903),(1476,1842011282874712068),(1477,10404369016175280226331),(1485,468430992672546863),(1486,92369178132567),(1491,508963938873499696),(1493,6376054863),(1495,1139545960756265150),(1497,1842028878281981956),(1499,123314123377391768384897028),(1500,72846304040972138493558980),(1501,2535553770752728000226976734429188),(1504,37480242601799905253621788),(1506,3542202753599958212638),(1507,3542202753600696451102),(1509,35736074264596),(1512,1085491220019667089),(1513,596757224529202736931106128008),(1515,12839492374438441771036),(1516,13422600212),(1517,53330676228116),(1518,72846082666534654992187544),(1521,31132238179530104471863300),(1523,3726535066004918345748),(1530,106113140752436),(1532,1576312652513779742),(1533,869295895300251801),(1535,106115020071065),(1538,14905527711793221681202),(1549,141304223498304),(1550,9335137989765655986204),(1555,9334872255941459755036),(1556,152463782291859812992512113288832195100680),(1557,869298094323474580),(1558,76472675473252830457069592),(1559,508966138500735047),(1565,72846230253987597116801177),(1578,12819292224),(1580,217711691669582),(1581,9335047906772287815708),(1582,1139543212245459140),(1583,28715198278116977867481109),(1587,139104396026052),(1594,3689673084911405285380),(1595,56628540227625),(1600,8302030215556687446044),(1606,1153060608197492848),(1607,141304223629408),(1611,8301759998481479745564),(1612,76472970805783603494436894),(1613,3320805786572240232466)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1884193 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e40efc90b0b89 0x70e0e1842107da 0x1dfa0f4cbe30cb9 0x42c3d841c38386) (w 0x41c25680e9113a 0x1e400087830f56 0x7ae1f5830107da 0x247431989490121)) (q (w 0x7b65818369058e 0x7430582c504a1 0x7ce0488b0f0c52 0x12bc26986630d3d) (w 0x25245858587058a 0xfe40f981f580ea 0x2dec1e48b210546 0x7b65d581ed0842))) (q (q (w 0x34c00386b103d6 0xfb41f580130452 0x2e241fc41eb814e 0xda416388b91292) (w 0x2a4c2f241fb9606 0x118c3b481591192 0x1ecc3ef8bab03f6 0x40e181eb0f22)) (q (w 0x4c03c80d3000e 0x5da0e1c3ed07d6 0x1bb423381e50d8e 0xd941b1889f0b06) (w 0x1e4083806902ef 0xfac181830b0602 0x1e440bb878280d3 0x1c00081c300d2)))) (q (q (q (w 0x1eba034c3ed01a6 0x4c0864107835e 0x4361f680d307d6 0x2274446806b020d) (w 0xfac22b84ad0186 0x34c3d5875902a6 0x1ac0e987ac80d7 0x10845bd83c90516)) (q (w 0x1d04086836708c6 0x1e411487270106 0x15b2035cb9d07da 0x2ca45dd8539067e) (w 0xecc49d86df03ce 0xb9c128801d0c0e 0x30e0eb80af05c6 0xa8c1fc81f503e6))) (q (q (w 0x10845bd83c91642 0x34c0358bab03f6 0xfb41f580130452 0x30a035c0070d62) (w 0x10845bd83c91642 0x7b442240c383f6 0x34c000806b014e 0xfb41f580130452)) (q (w 0x1a600386b100d2 0x1724035c59b16a5 0xc2c1be81770f5a 0x1e4069800700d2) (w 0x1322034c3eb07da 0x1a43bf41078a26 0x43628f84c880d3 0x131c26b85130f5d))))) (q (q (q (q (w 0x188c3d6839d0742 0x160c2c08233096e 0xa7429485c50792 0x43c1879303b6) (w 0xfac18083ed01a6 0x10aa0d7c00700d2 0xa745598233096e 0x1fc059821b03b2)) (q (w 0xfe20e1c3eb07da 0x1c945d5807b0186 0x1ac41f683eb0026 0x29c0f640c3800e) (w 0x40d781c30186 0xfb41f5801301a6 0x30e00380690d62 0x30c1be817703b5))) (q (q (w 0x1c03483eb01a6 0x2fe45d581fa8187 0x5de365821b0dda 0xb140d7c4d30339) (w 0x19820e1c24d049e 0xfe20e9c28d0532 0x75e21085870386 0x86c2c8865502ee)) (q (w 0x1e8c03f80d70166 0x34c00080c30f66 0x1a41f683eb0026 0x38c1b44069800e) (w 0x5de5d580c39606 0xfac00980d3000e 0xc2c09b41db87da 0xfb403c872103b6)))) (q (q (q (w 0x76e034814907d6 0x14643a7804b0fc9 0x2324085835d02ca 0xfac18084110086) (w 0xc6c1ce87770ee6 0x224c0ed805301a6 0xfb403c814901d2 0x1e409b83f900d2)) (q (w 0x12e034814907da 0x77a0edc1651191 0x10841f680790292 0x1e6a025c0690096) (w 0x2dfa0efc72f0112 0x1c942c181d9053a 0x34c18581770296 0x1c1f683eb0026))) (q (q (w 0x144c39941e58096 0xe741d084d7098e 0x16040ec86230a52 0x34c0a587250e62) (w 0x1c1f5830107da 0x5dc0f28b9d0096 0xfb41f5801301a6 0x212401d4177800e)) (q (w 0x1804596865d0c26 0x1b2c1948bf90c0e 0xc6c37981670f3e 0xa841fc872500f6) (w 0xdf40ec85c90f3a 0x40f281770606 0x4c358806901a6 0x12c00383ed07d6)))))) (q (q (q (q (q (w 0x237c0a54167973a 0x1c1f681670842 0x6b42e2414b8096 0x76414e8167896e) (w 0x21aa0d6c78102ef 0x42c0b287a1119e 0x12b43cd88991192 0x5de0d6826702ee)) (q (w 0xa741be83c90cc9 0x5dc3c081ad83b2 0x1e41f5804b0296 0x1c069806907da) (w 0x2a7c3cf41e58002 0x7ae3ce865307f2 0x17244648165119d 0x7ac181837d0f2e))) (q (q (w 0x1e6c0e3846508c6 0x1e41f5804b02ee 0x400380d307da 0x1a40a581e504ce) (w 0x12c0a58177035a 0x41f6807907d6 0x12e03480d3000e 0xc6c19080cf0fcd)) (q (w 0x104402186f880d3 0x12e025877e819f 0x34e22e84590381 0x8144fe83c70add) (w 0x8840f48b590a5e 0x2d6c35985870c0e 0x236a0a5cbb30952 0x2ca42ce801d117a)))) (q (q (q (w 0x27f438141778e9a 0x2f4c0f4804116b2 0x181c3a782210a42 0x12a45ad814b0b0e) (w 0x218c39c874502ee 0x2dc21087770bda 0xfe418d839d03f6 0x12c1f985b3184e)) (q (w 0x20c5008893173a 0xc2c18083ed00f6 0x1c39080d307d6 0x147429f84c6816f) (w 0x16644da87488297 0x1d14086874a835b 0x326c0d685ed10c6 0xc041f680790b32))) (q (q (w 0x43602585b307d6 0xfe45db8bb302ed 0xc84083874c8383 0x218c3a587390382) (w 0xd9423181ad0bda 0x4341fc85b30b32 0x34c0258c2707f2 0x1ec041801300f2)) (q (w 0x1c1f5830107da 0x2e7405b87211756 0x43603c8242816f 0x2dc0a481ad87da) (w 0x301205bc04b0b32 0x25241fc81c30582 0x16048800500ea 0x90a048c5190379))))) (q (q (q (q (w 0xae451c41c18b32 0x119423181fa8387 0x1d140ac88c883cb 0x9b408641e98e72) (w 0x2dc029804b0b32 0x3b620880ec816f 0x12f205bc0b707d9 0x9b40e0410d8952)) (q (w 0x1cac62e873483d7 0xc2c1818731031e 0x126439280d706d2 0x117422c817f01a6) (w 0xfb408283eb0602 0x1cd404487a082ff 0x1c74046872483db 0xb1c0a841f3912a))) (q (q (w 0x128c08e815305da 0x174448c828b070e 0x11442f685b31056 0xf4c1b841f583e6) (w 0x12842518417079a 0x11442f6815301b2 0x54c57781f50b1a 0x12b418581e502a2)) (q (w 0x17b4009845707e6 0x7d60ef81f308a2 0x7ee3ce80890e61 0x105c1a983550379) (w 0x17b40a984a10946 0x1ffc39241fd88a2 0x5420ffc2c714ea 0x20ac14581ff03fa)))) (q (q (q (w 0xfcc0fa81fb0b2e 0x4145ce83eb08ae 0x7cc22882e104e2 0x2dc1f6817f03be) (w 0x151a0a8c04b000e 0x3fe07f85d9009a 0x18b432880d70009 0x11745a1867306d2)) (q (w 0x14840ca417f88b2 0x1f841f082150bd6 0x5040c780430e2e 0x1d8c24c87c7029a) (w 0xdd4181878b0f3a 0xfcc070817f0616 0x4c18085b90002 0x117c05383ed07d6))) (q (q (w 0x5443b7845908ba 0x656003804b016e 0xfe43cf831b090d 0x12640218b5b076a) (w 0x1f43c0889911ca 0xda40bf80d70272 0x12c2dc80010616 0xfb41f580130602)) (q (w 0x11740a880a7016e 0x1d2a0f9c00708b2 0x6540f9879d110e 0x1e020cac0b70ede) (w 0x7458741cd839a 0x15bc172894904a2 0xc6c1ad83e10f42 0x1c2c021851f07f2))))))) (q (q (q (q (q (q (w 0x1df20f9c0a70f2e 0x7cc0c781f58296 0xdf424c8141039a 0x3840bf83750606) (w 0x4c18085b90002 0x117405383ed07d6 0x2dc0a8876f08b2 0x65425680070096)) (q (w 0xdd40bd84c28283 0x1cfc09c84990046 0x5ee00983010b72 0x1d140c78c5d0e9d) (w 0x5fc1ba83030932 0x12b40a0817b110e 0x117422c876f032a 0xc0402585b90002))) (q (q (w 0x2dc1f683eb0026 0x5060a880a7000e 0x3ce2f6816501e5 0x1e1a0bdc79b1132) (w 0x2c0a079c78901e6 0x1bb45d5818f83ae 0x674400865c832b 0x20340fc8205095e)) (q (w 0xe641d08ba70ace 0x79c2b441cd873a 0x197416281f91102 0x12cc119828d0532) (w 0x2c0c2108587095e 0x6520e6c21b039a 0x35c3658bf90002 0x4c05985910caa)))) (q (q (q (w 0x1bb41f6807f07d6 0x504003876f0436 0x2dc1f5845702f6 0x5ee0a0804b02a2) (w 0x224c2f681cd0c21 0x1d2c3a48bf90caa 0x1b2c2c886070dda 0x2cc10d808d00fe)) (q (w 0x40bd876d01ae 0xfac009804b08ae 0x54400380b707da 0xda0bdc76f0282) (w 0x45d38b11041a 0x159c0fc8556832b 0x75e05b876c839b 0x79e4288c970e91))) (q (q (w 0x2fe40008195031d 0x86c37680d70d96 0x164432a86010c26 0x32320c7c07f0166) (w 0x52c3a7419588a2 0x63c6478777032a 0x1bb45fc8a1900a6 0x86c046807f0d96)) (q (w 0x12b40eb80d70166 0x12c0a0876f02f6 0xfb41f580130602 0x5060a880a7000e) (w 0x52e1238845038d 0x1e3a0a8c5a50ecd 0x5ee4d381f50bd6 0x5ec3b38c5d0eb9))))) (q (q (q (q (w 0x91c18583031932 0x99c129417b8602 0x269c2f5878f031f 0x6545ad8150832b) (w 0x40a5817b0d1a 0x116422f824708ae 0x34c39083eb07da 0x5340aa870282a3)) (q (w 0x1ce40b0870482f7 0x47424c83c302f6 0x31c133876a82f7 0x26c03c83f30bce) (w 0x26c16e81190bd2 0x12242d085b308ae 0x1d9402180908137 0x99c4498b5b0eba))) (q (q (w 0x104c01e80ca8123 0xc44011833d1552 0x2d0c346868b0122 0x116422e848907e6) (w 0x5ec1f5801300f2 0x1d5413383ed011a 0x6fa011c00108be 0x15bc021851f03de)) (q (w 0xc0c1be87630eba 0x99c011830b06ea 0x2340bd809b0eaa 0xfac39081510296) (w 0x422f80d307da 0x24604487208047 0x1d1204dc76d07da 0x59439e874f0216)))) (q (q (q (w 0x2340f38c5f0eee 0x1aec4498946818f 0x323c2dc87671902 0x42e13388c881a7) (w 0x1a320a5c78f0f96 0x8b4185880d0652 0x156451487c918b6 0x34c2318c5f0296)) (q (w 0x1e404680c70eee 0x15343b683ed07d6 0x464789a710e6 0x8c04d85a1048e) (w 0x1c02580b70282 0x2cac3a940c788ae 0x5bc420870281a7 0x1cf20a8c11d02ca))) (q (q (w 0x23243b940f381e6 0x317c0a880f304ce 0x17b449882bf01a6 0xfac0eb808d0eee) (w 0x26c06383ed00f2 0x115c00085a10046 0x50405b804b000e 0x2bc5c38982800f)) (q (w 0x12e39b8023810e 0x66a011c0230e51 0x1040dd409b810e 0x53c07f872b0a3e) (w 0x2438081ef124e 0xae42b188331586 0x1c7c38e8c2d02fe 0x2064011809b0e4e)))))) (q (q (q (q (q (w 0x2e7402585b30b32 0x117c20e842f0002 0x1234245843d0876 0x1e422e89dd0872) (w 0x1e12011c00707d2 0x12e40c8aa71472 0xae404dca390ed5 0x8c3bf873b00f2)) (q (w 0x1c21e843b0002 0x2de4ca87368047 0x92a063c9950e51 0xb042ab82ed001e) (w 0x14a433185670442 0x20cc2ec81f9040a 0x1c9c38e8c2d0572 0x166440c80c7132a))) (q (q (w 0x10ec21780b70b66 0x2774246848b087a 0x107422e86730dde 0x12a007c0070872) (w 0x12e40c87430126 0x1cec15c80930135 0x1c21e843b0efe 0x3e011800f0002)) (q (w 0x2d02011c1a90ed1 0x1c7204dc5990572 0x70403c809b132a 0x10ec22f8b9d0046) (w 0x8e0a48007087a 0x29c077884b15f1 0x10f400782470046 0x3e003845f0876)))) (q (q (q (w 0x1104011c41d178d 0x21c061409b800e 0x1194003841d167e 0x2514043815a816f) (w 0x2642061c0ab015e 0x181c04380c78dd2 0x4244a48251003a 0x30e00083f90186)) (q (w 0x1c82077c5bf0ad1 0xda4350876f0186 0x1c20e844108ca 0x73454740ff8136) (w 0x2f7436b8bb30fd2 0x54c3e086c50d96 0xfcc3b4802708ce 0x1d443ef842f08ae))) (q (q (w 0x10745e083770702 0x1f8c03582e8804f 0x161449d89d90406 0xc416386ed1652) (w 0x2bc3e0871b170e 0xfe408e816b02d2 0x50613489b680d7 0x159c37884d51619)) (q (w 0x5043e088b901c6 0x9c0358bdd0fd2 0xfbc03c808700f6 0x2f041c0837706f6) (w 0x1f7c3a883f9073a 0xfcc07f87b30e6e 0x1c20e842f08ae 0x47c5814027973a))))) (q (q (q (q (w 0x20c1fc80ab073a 0x9c22284430e6e 0x155a013c007083a 0x784043807b1766) (w 0x159c54783ef0dae 0xddc1bd86c50d96 0x14a41ce8bc108ce 0x29142ec8c8f07f2)) (q (w 0x10bc07082b91086 0x16e40078007083a 0x5da035c5990b66 0x1ec3038bb300ce) (w 0x1b2c36183ef010e 0xe745e0846706f6 0x1d2439c83f90bda 0x16e4003841d148a))) (q (q (w 0x110c5e340ff8b66 0x1dbc03580ff0283 0x3c0138007083a 0x1e9422180b680d7) (w 0x9c40c8727184e 0x155a05bc007085e 0x38c0f084d50de2 0x323c2b38a8f1172)) (q (w 0xddc1c083f91836 0x2f041bd83ef010e 0x1c2dc841d08ca 0x49c16389aa81c7) (w 0xfbc0718aa50baa 0x10745228bc106f6 0x16642d985b9001e 0x1194003842f1032)))) (q (q (q (w 0x1ca455d882a81c7 0x1a841b480c30e5e 0x119405b80e30886 0x9c2cc881900d6) (w 0x3c003841d085e 0x12c0318790804f 0x1f3413688c88097 0x1d22031c7910fbe)) (q (w 0x3cc0e1826d03d2 0x14004834d00c6 0x101c02583ef00f2 0x1b0436286c70c56) (w 0x119c220837706f6 0x10bc22b80011606 0x1dbc0538007083a 0x2eac013800f03ce))) (q (q (w 0x12e5118784800b 0x12031c6db0efd 0x3c003841d0282 0x21241508660800b) (w 0x1ae22086ff05da 0x1f7c2d98c8f1085 0x2104376822100d6 0x213c0b082c70e2a)) (q (w 0x39a05bc42f023a 0x1aa061c7490126 0x14840df406b8256 0x2c5c41c40e3842a) (w 0xcf43ee83c71122 0xf4065841301c6 0x1bb4110806b0e2a 0x1ee416387d71172)))))))) (q (q (q (q (q (q (q (w 0x110433686a90186 0x24c05b81c30fbe 0x119420e83f30e92 0x1eac000878904da) (w 0x10c28f81bc816f 0x326c18787c50fb2 0x25241fc808b07de 0x110c07882c703ca)) (q (w 0x1eac13680b7088a 0x107421780010f12 0x14013800f000e 0x30e14882ec816f) (w 0x1d0c38182c700d6 0x4740b8816502de 0x166c08340e3888a 0x9b45fd877081cf))) (q (q (w 0x65c5c1883881e3 0x3ce00e8b490f96 0x2417580ef1851 0x2c340ce83ef12a6) (w 0x107400083210612 0x1c62c86510882 0x3ca077c3f9003a 0x1ac0778711146a)) (q (w 0x22e437681e50442 0x232407882c707f2 0x14c136841d0126 0x1bbc3b780e3001e) (w 0x10bc23284410dfe 0x9c00280b708ae 0x1c222873b000e 0xa2c3f5873c80d7)))) (q (q (q (w 0x16642f6882b1086 0x43c8804b0b66 0x1bb2025c007085e 0x1d3c60e89d90b0a) (w 0x1d4438182c71082 0x38e2178bc10e86 0x1faa077c1710ee1 0x2d240cb8839053e)) (q (w 0x88404583ef1936 0x25240f283f9003a 0x3c616388b90dda 0x5bc071844301de) (w 0x107408e817102ca 0x1f02071c465000e 0x9b40498bfb0386 0x1d4440c874281df))) (q (q (w 0x7ac3e640ef81de 0x1e400488c9069a 0xfbc1fc801d161e 0x3bc16388b91292) (w 0x10bc5e0837706f6 0x18a077c26d014e 0x38c077844301e2 0x2dc035876f0096)) (q (w 0x10bc013800508ca 0x160078007083a 0x962013c00f0eed 0x26c080804b814a) (w 0x16840a4800f07e6 0x247c3be400f800a 0x22a4479852b0ef6 0x1dcc11e83070516))))) (q (q (q (q (w 0x24c0b288c9026e 0x14c007873b0292 0x9c0028007088a 0xfcc0d4804a801f) (w 0x1dfa025c1490b42 0x9c007804b00e6 0x1422b8007085e 0x6401d40058eda)) (q (w 0x2b40928307061e 0x185c055899107f2 0x10ec20e8c591606 0x20e2007c3ef0882) (w 0xbb40fb82030586 0xe2013c29d05e2 0x1ffc37a82cd054e 0x1dda01cc36901ae))) (q (q (w 0x1c9a01dc0070876 0x12e1148105132a 0x181c4a48b8b00ed 0x35c11b83ef002a) (w 0x14e31c80b30436 0x2c8a031c0910009 0x12bc0fc8237043a 0x2c7c2b3856d096e)) (q (w 0x17ac2a687290e6a 0x269c16e85e90bde 0x265439b871f0b66 0x117422f845707de) (w 0x14c02580630b42 0x122c21c8b4313ba 0x107422f845d087a 0x512025c005000e)))) (q (q (q (w 0x23d40408b031796 0x77c1f7837b018e 0x1074000804b0e5e 0xec0028229000e) (w 0x1e4459781c88077 0x14c3b7404b814e 0x11744ee84390d42 0x1c20e845f087a)) (q (w 0x63c3a94063800a 0xec22f80630ed6 0x834547403b8002 0x72c164883880c7) (w 0x8e417882ed043a 0x48414d808d1482 0x1b2c55583ee80d7 0x1074581846706f6))) (q (q (w 0x1af402986b680e7 0x2cc20e807317ae 0xee01d877680a7 0x1ce01d84890135) (w 0x1224002808911e9 0x2c7439b40818076 0x20601d80730102 0x4044800f11e9)) (q (w 0xec2448005000e 0x3e040872108ca 0x110c01d84890045 0x1ca2011c007001e) (w 0x20639387370dee 0x202048c11f0155 0x8c232809100d6 0x3c04684450886)))))) (q (q (q (q (q (w 0x14003841d08ae 0x1dac58d8770801f 0x1dc2011c0010ede 0x110401340818dee) (w 0x2460b2873a804f 0x2dda013c12b004d 0xc24368409b8822 0x19c34683ef046a)) (q (w 0x1e1a05bc46506d2 0x1f1a071c7090136 0x1f2c3e48a0b0de6 0xfe451a831b0652) (w 0xfa434688c90e22 0x2dc071826700f2 0x11940138441053a 0x422b842f083a))) (q (q (w 0x170c25b887a804f 0x8d411c8583002a 0x119405b802707de 0x1074220829d00e6) (w 0xec00780230122 0x9e3b78007000a 0x1fa2025c0d30095 0xf92031c06900c6)) (q (w 0x128c1d3877b123e 0x17c03185ed15da 0x18141908615006e 0x1dcc0338347069a) (w 0x1fc3b582671192 0xdec1f78079011e 0x11945e0837306ee 0x1dbc2d080270096)))) (q (q (q (w 0x107421784570002 0x8c04880a70912 0x1c002803b001e 0x8e232806a801f) (w 0x115c3b780810efd 0x9e003800f088a 0x110c0138023178d 0x14003841d001e)) (q (w 0xe2007c03b0912 0x1cc220841d08ca 0x3c01d8489000e 0x6bc2c34023800a) (w 0x35c30286cd0c9e 0xdec1f7808f00fe 0x93c1fc82cd0596 0x14c23287ff1782))) (q (q (w 0x1c20e80010046 0x86c059803b0912 0x61a011c005001e 0x1b3432185870966) (w 0xa9403b860f0c02 0xfbc00a829301ca 0x2342228831046a 0x3c059821b0046)) (q (w 0x1c20e8001000a 0x10ec3bf400187ee 0x1e2088808800b 0x8ca007c31b07e9) (w 0x2892011c2990302 0x16ac2c340278782 0xe662c83ea806f 0xee0b2816f0e05))))) (q (q (q (q (w 0x12e16281f905dd 0x14e03d80870c1d 0x61a003c043000d 0x24c0ed406383a2) (w 0x1a619b84e680cf 0x1ae39c80830e3d 0x1262039c9590ee1 0x20609f83f913e2)) (q (w 0x2822048c30107d5 0x147426240b78bee 0x21fc18a40d38a7e 0x7600e8b2881c7) (w 0x131a072c8a507d5 0xcea077c5410626 0x3c61ae8361074a 0x7b40a581650e9d))) (q (q (w 0xc0450840f380f2 0x46455885e881ff 0x5062c484c8820b 0xfdc127839d0039) (w 0x10d441c414587f2 0x12cc1f741498882 0x53e09d886e8297 0x2bfa0a8c47b14c5)) (q (w 0x541f7415b8652 0x190a0bdc23718ea 0x61c21880d50c6a 0xc03b8299051a) (w 0x5ec11a823707da 0x2ba2001c8870436 0xb040d8407788a6 0x5fe0e882d481ab)))) (q (q (q (w 0x1df2083c301020d 0xefc481418181a6 0x17841d78930830f 0x214c343418f8b66) (w 0x143c26241958472 0x13220cdc5970a7e 0x165c53041a98b2e 0x13ac3b585010ef2)) (q (w 0x6c64828a12835f 0x6fe3b585070b9d 0x6c60d781b1095a 0x1dcc0e0c0430379) (w 0x6c40e3c26f0387 0x6c6000872109d6 0x173a0e3c1c70e41 0x40d8850509fe))) (q (q (w 0x72613781c08363 0x1daa0e6c079115d 0x427581d7838e 0x23cc0d8800109ea) (w 0x6bc3be41b18362 0x40d7c5070342 0x77e13489c883b7 0x18e45180630fe5)) (q (w 0x78641884b507dd 0x178a0f2c269047d 0x288415f842f1492 0x1bdc3b785b30ffe) (w 0x6c41fb84570eda 0x16640f2876a83d3 0x1dba0f4c1db03d2 0x1db43f981eb9636))))))) (q (q (q (q (q (q (w 0x7a414582b50ed6 0x6c62f781b103b6 0x141427f84f30b9d 0x7860f0800083b7) (w 0x1dc2083c10707dd 0x13bc4b941b18362 0x7ce218899883d3 0x24620fac5611175)) (q (w 0x63c0fa41f7870e 0x7d60fb85d0831f 0x6a20fbc52911ed 0x153c5b340e381c6) (w 0x7f620588d283f7 0x3ba0ffc47d1609 0x17c457a40ef8a36 0x83e2fa8b188407))) (q (q (w 0x26a033c26d00cd 0x165c069409b82de 0x8760e789d081a7 0x2b9210fc4f51695) (w 0x14640e442238a06 0x8960cb8af28393 0x60200dc4510035 0x6411341818b2e)) (q (w 0x6e2f6801a844f 0x2c2115c30707dd 0x8be09d822d8062 0x128a120c97f0e41) (w 0x2343a6424982a6 0x7412842538f3e 0x764a4808707f2 0x95e39980830e99)))) (q (q (q (w 0xc520d7c1af0ed5 0x212cc34f0706 0x3c2704271835e 0xf3423c400f88ae) (w 0x6a645781a884fb 0x17ac2ac800f1475 0x3e00084eb0b66 0x9fe3bc84ed0ef5)) (q (w 0x60400782818002 0x23ea007c56304e2 0x2e1c59442858ab2 0xfdc1fc80af08ba) (w 0xa1e03d8087027e 0xa1c1ba84ed1431 0x20405784990032 0x403d813f07f2))) (q (q (w 0x4e1f683eb0026 0x1bb40f080b30005 0x13e43bc40038436 0xcf40a240818efa) (w 0x3c040800083c3 0x9c42cb81068513 0x264439941078512 0x21ec09f867a851f)) (q (w 0xa3c27887ed0e6a 0x40838431155a 0xdec14484ad001e 0x1ddc0d883ef07da) (w 0x9c44d486f2851f 0x22439942938512 0x7b427882930f3e 0xa3e0078001051e))))) (q (q (q (q (w 0xa5e3d084f10f3d 0x99c2758aad0385 0x4147829304e2 0x13c43ee428f801e) (w 0xa34215429f8fb6 0xc441f541c5838a 0xa9636683650862 0x29943be8505038a)) (q (w 0x2cc06b86910d3e 0x1fc047876f0436 0x9c40d080010b72 0x3c1478289095a) (w 0x1ddc08384cd0362 0x277407242ab8eda 0x39600084eb0fda 0x39434f82a514c9))) (q (q (w 0x23c06b81c50d22 0x2cc256800300fe 0xa5c3f7829f0436 0x16e414782ab155a) (w 0x9c40d081b10002 0xe1448597001e 0x1d92072c00f0ef9 0x13c40d88b3f1656)) (q (w 0xf3419d41c58002 0x1044021836106ba 0x13c43e481c50e66 0xfcc1f7830101ca) (w 0x2ab4001827109d6 0x716000800f0526 0x94c39981650215 0x23407984f10f92)))) (q (q (q (w 0xa5c0e280790112 0x6840008293155a 0x3ce001800f04e2 0x14143b7821b0289) (w 0x41c03f808f01ca 0x1db400084cd01e6 0xc4434780d48217 0x5414c837b1292)) (q (w 0x20c437a83ed02f6 0x5610d80b307de 0x542059c1e10f91 0x1d9c22884110bda) (w 0x13c43a781ed0f96 0x5403f808f0166 0x1fbc10d8a410dda 0x40858aad052e))) (q (q (w 0xc14484ad001e 0x6a2001c1b101e6 0x56000828909d6 0x2ce03c8a990edd) (w 0x133439082870eed 0x4007877d0a0a 0x70a079c1b1002a 0x1414079810b84da)) (q (w 0x4275800f0efa 0x2772079c00304e2 0x4c03d80871766 0x1f743f287350fda) (w 0x1f6c14387328027 0x4556801309e2 0x540798aad0216 0x3c00084eb0362)))))) (q (q (q (q (q (w 0x1aa009c2710006 0xae42e685cb02ee 0xe7400e8245058e 0x1ec041808707f2) (w 0x13ac26284cd07ee 0x39428280b30b2e 0xa2400180790362 0x4009810704e2)) (q (w 0x9b409b40138e42 0x9c408380790026 0x4e0018289095a 0x1cd404189b50e9d) (w 0xc00a80790b2e 0x95a00ec00f0512 0x165c00e84f1136a 0xa24001801500f2))) (q (q (w 0x2ab408580130002 0x9c400084eb0026 0x872001c003001e 0x5f40ca400f851a) (w 0x193c00b819e8027 0xa3414c81e30c1a 0x56104886905de 0x12f200ec5010d0d)) (q (w 0x1834327400d801a 0x2e1c0e88279033a 0x93c05686f503c6 0x1ae10d88310ffe) (w 0xa6411c81cb05e1 0x3961d384e88167 0x1dbc39d829b0de9 0x41e29488dc81e7)))) (q (q (q (w 0x5160d7818104fd 0xbda030c26f00c1 0x7920a8c21304de 0x8fc3b64177856a) (w 0x191c005818882f7 0x64c10f865d0356 0x81406a400b8aa2 0x1ba0c0c2f105da)) (q (w 0x41c2b7406f85e6 0x1dca0cac20b1206 0x8440db406180c2 0x67e0f782f0833b) (w 0x6020d4cb310e0d 0x320c0c67303a6 0x128a006c0850306 0x5dc3b6408582ba))) (q (q (w 0x3544fc859082ef 0x6be0b48b768307 0x6c63bc84ff0ee5 0xffa0e2c3ab0ac1) (w 0x128a0f0c4730816 0x146427341e582d2 0x17f452f41ed8666 0x8fe2c683fe843b)) (q (w 0x280a0c5c18b16f1 0x142459b42538a52 0x9c604f825a84af 0xa1e29584fd0ad1) (w 0xbc2144c5ed13c9 0x1f52147c5d50516 0x504542429390de 0x506200834f06a2))))) (q (q (q (q (w 0x5043db82930e25 0x47400183dd03ea 0x444145849d02ba 0x11242ea84a102be) (w 0x20c11641418b6a 0x7d63a3872d0f86 0x2a1420085a30671 0x7d4389429786de)) (q (w 0xc0888141052e 0x57408e815302b2 0x1dd20a0c4490942 0x506001814110ae) (w 0x7d414d83dd0525 0x1edc3a387130f32 0x166421681110806 0xc0a085890b1a))) (q (q (w 0x54c0af815902ba 0x128408e849d0b6a 0x151c2eb41118892 0x24642c6842d01ea) (w 0xa4a0a0c5b506da 0x175414580f510ae 0x4742da81410b2e 0xf7c0ba83dd0006)) (q (w 0x112425082e1093a 0x36c42b41418222 0x594149c11103eb 0x36a14bc4490942) (w 0x163414740db82ca 0x1f5410680db085a 0x4742da8141052e 0xf7400181110942)))) (q (q (q (w 0x1f3a06dc449093a 0x11242508489052e 0x5ac44a80aa8283 0x16d43db872d1076) (w 0xc22484a1023a 0x7f60fe89e4851f 0xdbc06d8141051e 0x112424e83dd0006)) (q (w 0x36c0fe871281b7 0x12741b783dd07be 0xfba06dc0030892 0x271c3e94141811a) (w 0x14a405b87d11476 0x5043cc85990ba2 0x1d1c3e884ff060e 0xf9405b82970f86))) (q (q (w 0xdb41b7816502de 0x1124250849d0b6a 0xce20a0c0db0006 0x15d42b883ff09ca) (w 0x3d42ea85d70b12 0x12841b783e710ae 0x3d622485b5093a 0x2243e1822d0e25)) (q (w 0x3d4001872d0f32 0x128408e81751086 0x16d40a080db0222 0x3d6224849d07c6) (w 0xc08881f50e59 0x112425080f502d6 0x5ac14941418282 0x257a0bac4490942))))))))) (q (q (q (q (q (q (q (q (w 0x1f443e1803109fe 0x3d40a081750e26 0xed42da80b707c6 0x36c0018449093a) (w 0x3d60018774816f 0x2dc1f2816903ea 0x12741b6836f01b6 0x2de08884490942)) (q (w 0x1c1206dc59f041d 0x1c3a088c13b024e 0x446088875b024a 0xffa0a0c46d0795) (w 0xc1c4e341758662 0xc46b877483eb 0x11c4205817483fb 0x102c2388a0682eb))) (q (q (w 0x8b60178b50841f 0xe9c147c59f15d9 0xa5e1d283388527 0x17ec206817114f1) (w 0x5c423984a48533 0xdc214fc5fb081a 0x1124226849b0526 0x2da149c29f0532)) (q (w 0x162411f40b788d6 0xa664a7820e847f 0x2605780090155 0xa7e51386b10cb9) (w 0xa962cf8473175d 0x2bc00b801909b5 0x88400b88768557 0x9341288009015e)))) (q (q (q (w 0x1dda004c94913de 0xa9200bc43b0406 0xb7c1524203857e 0x6561e08194855b) (w 0xac633186e30a79 0x8d42c18253098d 0x23fc3ba4253853a 0xb3e22583708593)) (q (w 0x1832168c2130371 0xb4e19586951002 0x5e40f481cf0355 0x93c110860c82f3) (w 0x9420e7c5550dce 0x231a0f4c1931736 0x1dc450a877f086a 0x88415f820903f6))) (q (q (w 0x93c128821f0b06 0x7a416981cf0032 0x12a400087750b3e 0x15340c9890f0d5e) (w 0x99442a41cf926e 0x7bc10681a885a7 0xb5614e82ea8353 0x217a130c26110cd)) (q (w 0x1ddc39d85ed081a 0x86c520811d076a 0x1db4177856d166e 0x6f40dd826d03de) (w 0x1dd457d803d0ede 0x141401387070006 0xbce20684a485d3 0x4743bb84730bda))))) (q (q (q (q (w 0x29f41778257076a 0x1dd4174876b0412 0xac212bc5050006 0xd1c45682050606) (w 0xb041de8b370ace 0xa943b78777058a 0x141412b82bf04e2 0xc6c2a685590efa)) (q (w 0x1dd42d184e709c6 0x95e3b9877f0006 0x2cdc21d82e50931 0x29ea158c505077a) (w 0x2a1406e837107b2 0xac43bb840d104a 0x9c3838155022e 0x21943be84850a0a))) (q (q (w 0x1dbc16382850ea6 0xcd41f982bf04e2 0x168c271854d09ce 0xac622782ce82ab) (w 0xc043b580e70ef1 0xfac3b682091126 0x1cec151891305d6 0x1de2073c42f0562)) (q (w 0x9644568549098e 0x39c24f83b507b2 0x16e4239840d02de 0x139c0aa83350636) (w 0x15343be80270e0e 0x1de20aac5a309c6 0x2da42b3834701fe 0x5543bb80ff877a)))) (q (q (q (w 0xa143be84e70636 0x14142d184e30a9a 0x1daa0aac2850efa 0x29f41a581ef13ea) (w 0x1dca162c3bd166e 0x5563bd825702aa 0x1dc40aa859d00d1 0x21f45c240698ef6)) (q (w 0x144c28b87790efa 0x19cc27583d10ed6 0x95e000877482ab 0x11a2167c06909d6) (w 0x2db424a86c713d6 0x173c17180d5060e 0x10ec2b185c51642 0x20943bf87770bfe))) (q (q (w 0x163c2c985a90b66 0xb1c3a984850bd2 0xfcc15f82710ede 0xb3c3bd85a30ee2) (w 0xb8e3b9806909d6 0x5ec3b680bf0489 0x200c2e2828b053a 0xba62c585930b52)) (q (w 0x17fc2b188930b9d 0x122421d82e90bbe 0xb3c3bd85a30ee2 0x2502174c5b90ee6) (w 0x127c1da8259115a 0x17c41c7877d01ce 0x2a142c687fd06e2 0x1ddc206882502b2)))))) (q (q (q (q (q (w 0x1214171831b05d2 0x1dc43a983f310ca 0x1dec2d188f9066a 0x1daa174c773059e) (w 0x144c2cb84cb03ee 0xd1c45683010ef2 0x17ac3bb877d077a 0xba43bf8873051e)) (q (w 0x23e418d8771090a 0x1a4275877b0b46 0x7de16787530ee6 0xef42b78107068d) (w 0x165c3b5877d0412 0x41e27585130a1e 0xdc2147c473051d 0x17ac51d884708fa))) (q (q (w 0x2a0424b828b0efa 0x16cc1478777025a 0x1db2174c8f9066a 0xb5426582f78b36) (w 0x1dac47b82090a52 0x1df445687790a26 0x127c2f883b504b2 0x10340b282b10942)) (q (w 0x1dfc52d877708e6 0xcd418d84eb05d2 0x22dc3bb42d591f2 0x48455b877f051e) (w 0x149a16ac2d50e76 0x17ac16f8afb020e 0xa3c43985e90eee 0x23e418d87710b66)))) (q (q (q (w 0x552083c7730b46 0x1ac417784990d5a 0x10ec096845b08c2 0xba6456877882ab) (w 0xed4122877d0b36 0x128424f80930be2 0xa740b282b10eda 0x2adc176873b0516)) (q (w 0x17a404f82de8617 0xf641b885b7150a 0x1cec38382b1093e 0xc2c08e81210256) (w 0x1dfc0aa8777081a 0x40416a8457020e 0xc6c19a82e303ee 0x1dc416785a311f2))) (q (q (w 0x41e03487730ef6 0xec07383d9093d 0x9c163891d0e0e 0x1df443283710ede) (w 0x23f44ff8aaf08e6 0xfcc2a685590abe 0x144c3bc403b881a 0x159c3b5852b01cf)) (q (w 0x1df43bb83bd14fa 0x153427585590076 0x1d4c09684968077 0x115c23984850eee) (w 0x5563ff876c8243 0x1294250838506e1 0x10340b780b703ef 0x1ffc3b7416f8bda))))) (q (q (q (q (w 0x9b43b68afb059f 0x29f43b58b370352 0x60216ac4eb077a 0x254416a82e513d6) (w 0x9b4183852d0eda 0x144c0d4876f0ef2 0x159c0fc876b15f6 0x1ddc1de8b3714fa)) (q (w 0x9c383812102de 0x1dfc2ac855f0efa 0x13ac3b987710076 0x1a408384df0a9a) (w 0x1a427582570ef6 0x1dac1048286804f 0x145428c87790efa 0x4164403b8a22))) (q (q (w 0x139a01dc03b00d3 0x13ac164859d1352 0x9c3bd87710076 0x1d4c43288348077) (w 0x9c43b782c7020f 0x1dd2090c775057e 0xa943bb4107820e 0x91c177812d05be)) (q (w 0x40400187750ee2 0x27c2ee84008303 0x41c0c0876f04e2 0x1dc400181210eea) (w 0x14543b5877d0412 0x168c207833303da 0x1dfc00187750592 0x1dec3b8854d0076)))) (q (q (q (w 0xccc47c403b804e 0x6a627580008303 0x6043ba859d09c6 0x9e3bd80270076) (w 0x60c08e8b651565 0xbc439d807f0022 0x1bd410d887905d6 0x1dbc027829d1226)) (q (w 0x7bc10a876d0576 0x70c0dd826d04ce 0x1df43b580ef0086 0x427884f504fe) (w 0xc3bf8027099a 0xee0d4833d0ee2 0x10c0e180bf01e1 0xfbc27a83010ed6))) (q (q (w 0xcf41f984cd0002 0x9c0d4803b00f2 0xec47987728077 0xd1a01dc721004e) (w 0x1daa021c9fb063e 0x8e43b7817d15f6 0xcc44e7404f8dea 0x3740b7811481e3)) (q (w 0x100414788050756 0xab404e847502b2 0x199c3be409d881a 0xbb449e8753057e) (w 0x2743bb81390fd6 0x1dbc3b8873b057a 0x24442e2409d8516 0xb0417541158876))))))) (q (q (q (q (q (q (w 0x22441048a7d0016 0x17c41da877d0a56 0x171421784a1093e 0x4820acc4f50b86) (w 0x160412584db0636 0x167c23981590b06 0x1dd420684f50326 0x1dfc08a877702ca)) (q (w 0x1dac0c9809d0572 0x914121828b04da 0xec3b88775004e 0x4563b7876d0e42) (w 0x17142c088eb020d 0x56622282a30fd6 0x45c26d82bf114d 0x1d4c08384850636))) (q (q (w 0x180c3bb416f8eea 0x5bc08082df054a 0x1dbc0ac877f0eea 0x165406e8771004e) (w 0x1dfc3ba859f0b66 0x9c3b7873b02b2 0x2fc05a80b90ee2 0x9c0c9809d02f6)) (q (w 0x24c03c876f0eea 0x1fac432409d8eda 0x67a05ac76f0ee2 0x2f43bb81b70272) (w 0x1c50240b9881a 0x41c3018777051e 0x133405a87eb0ea6 0x1dd405c80790ede)))) (q (q (q (w 0xa2c15e8771004e 0x2743b5826d02f6 0x1e3b680930e76 0x13cc27a810b0ed5) (w 0x103c402409d89d6 0x1fac44987530ee6 0x1dfc3bc84450546 0x1cec2c685990b36)) (q (w 0x1dc43ba8093000e 0x1dbc013876d013a 0x32c01f8706800f 0xb1c176811d0256) (w 0xfe20788050ea6 0x1d4c176812b0e0d 0x19cc41280d5002e 0x1df429b80430eee))) (q (q (w 0xc1c4498b69060a 0x1dcc5c081f516da 0x12a411e828b007e 0x1dc4013809d0efe) (w 0x8ac03a824a802f 0x1a84339860701aa 0x12a45b68305064a 0x484128403f921e)) (q (w 0xc6c01f8773081e 0x2dc4357890f02f2 0x5c136876b0326 0x166c3bf87790952) (w 0x4542c4858d0b32 0x1dc43ba876f000e 0x9c3b6809d0076 0x1c843b682610e42))))) (q (q (q (q (w 0xd7a003c03b0eea 0x68c28d84db0636 0x13c11c85850ef2 0x21b41f08079046a) (w 0x81c10487070efa 0xa7417682eb023a 0x169c13882bf013e 0x5e57d876b09ea)) (q (w 0xfe2cb831312b9 0x3c4027c3e706e1 0x1d601f85970662 0xf9c049c48106e1) (w 0xfc03a84050802 0xcc42408400807f 0x7c4104800e80eb 0x4b417782ed15ba))) (q (q (w 0x16342a1400f82fa 0x2424144844d0bda 0x1d4c007877708e6 0xafc26685b305ba) (w 0x2bec3b583730efe 0x5c3bf803f0ef2 0x103c03a80270ee2 0x1dd42d38271013e)) (q (w 0x3c5418370801f 0x27c2d3840f00ea 0x11f4049400f8eea 0x132c2b98524802f) (w 0x163454483ab0ff6 0x100440183390b26 0x16cc2f588f0807f 0xa74104877f0efa)))) (q (q (q (w 0x4b454082ef0516 0x5c01f840d0eee 0xafc3b884cd0ea6 0x149201fc0270ed6) (w 0xfa03ac0e318ce 0x9c404f8315129a 0x1dcc11187790b4e 0x2bec3b58027001e)) (q (w 0x2ec07d403f8eea 0x1b4038805d0226 0x1c1c3be804d07b6 0x4740f782070412) (w 0xaec17682eb0e76 0x1dc42dc829d1226 0x1b61b582bf0452 0x1d429283891465))) (q (q (w 0xfc036877f01c6 0x3c3b982230ef2 0x9c44338afb0ed6 0x1dd401384cd0b4e) (w 0xfe575876a801f 0x1b6007876f004e 0xb3a03ac44f14dd 0x1c0078093857e)) (q (w 0x211a04fc7210076 0x1dfc3be80b58bd6 0xb1c145829d150e 0x5843a987070dea) (w 0x2e63b780f3029a 0xa940b286eb0469 0x1dbc10d80b90eee 0x1dcc077877c8173)))))) (q (q (q (q (q (w 0x133427984f104fe 0x2a1c02687068177 0x1d4c06f82c701fa 0xa942f48777090a) (w 0x15842cf80b90b66 0x1cec22980b50efa 0xa2c14e829b0efe 0xdb41b584cd0dea)) (q (w 0x167c4d740b98ede 0x15844618753090a 0x1dfc2c880b50332 0x1334145829d03a6) (w 0x27e430340b586d6 0xce456240bd8cba 0x21940628485020a 0xbc4163811d0ea6))) (q (q (w 0x2fe3ba859f05d6 0x72c05e82c10ffd 0x290439d80b510f2 0x27dc05c807f011e) (w 0x1dd4013809f0436 0x1c007876f0ee2 0x2fc065c7210076 0x1e4036836b099a)) (q (w 0x23c520873b016a 0x86c4fb80b900fe 0x1c007876f013e 0x1c84013803b0eea) (w 0xf40dd40bf8ee2 0x1de402d851d042a 0x219401184850236 0xb0416380bd0ea6)))) (q (q (q (w 0x2d405f80cb05d6 0x290403f808f0e76 0x1b404f89f70172 0x1dd4013836b06da) (w 0x3c3b7821b0ee2 0x8e00387210076 0x167c1d683b1158d 0x7fc2078338807b)) (q (w 0x5c2cf8371150a 0xdbc01e811a80db 0x5e15f801700da 0x1ffa01ec03d0231) (w 0x8c3a98865002e 0x1dd4003800f0ede 0x1c8401384cd0076 0x1dbc10d87710dda))) (q (q (w 0x1c390803b001e 0x1dac00f8a66800f 0x1c3908187069a 0x120c01e400f877e) (w 0xafc003872102ae 0x5e39084cd00da 0x10ec4ee867d055d 0x9e40e8888707da)) (q (w 0x8e10d86f5046e 0x3c15b89e70e0d 0x10bc21d83e90efe 0x462007c079000e) (w 0x1c1c02d83bf142e 0x18f44fc86048077 0x304567403d8286 0xef43be821700e2))))) (q (q (q (q (w 0x100401e8499076a 0xec02f804d13da 0x13343b98339001e 0xdac15f81570436) (w 0x23439d808f00fe 0x219400b80bb0046 0xb843a987750e42 0x31401f400f800e)) (q (w 0xb840118079001e 0x1dd4003875302ae 0x262007c72110ca 0xce452c809b01f2) (w 0x45c20083ad00b6 0x5e20684750232 0xafc00b800f0eed 0x1d4c0ab8229099a))) (q (q (w 0x1c844328775000e 0x5e279834a801f 0x1ffa01dc3070ef1 0x13d40eb400f801e) (w 0x427584f3007b 0x3e007804d800e 0x16e24981090931 0x116c49c81030845)) (q (w 0x198c02d89330b56 0xb2c10d843b1566 0x31dc3b5405f859a 0x1bd4046873a80db) (w 0x54417e828b02c6 0x64c3b5826f0426 0x1c8415f85f3049e 0x86c126821b000e)))) (q (q (q (w 0x12941d382b08133 0x17d423984a10b1e 0x1ddc31d873b081a 0x1c390805f0552) (w 0x1df402687750436 0x3c3ff82bf0132 0x1dfc2f7818e801f 0x1ffc15f859f001e)) (q (w 0x1c02687750132 0x13ac01e400f899a 0x109c2ef403d800e 0x1dd202fc56106e2) (w 0x3c02b4099809a 0x1152007c0070e42 0xa5c4ff823f0fea 0x11cc25284a1070a))) (q (q (w 0x1c20681710bea 0x231409b409b8e42 0x26c3bb843b16d2 0x1c84003826b067a) (w 0x1db204dc77f0eda 0x1843b5409f835a 0x14dc3be81cf016b 0xa2c11d85c901d2)) (q (w 0x1343ba88670ede 0x166c3bc8adf0876 0x1c84003826b013a 0x26c21d809f034a) (w 0x1343ba84cd0efe 0x3c3b6800704d6 0xe1402f409d8e42 0x28ac10784a100bf)))))))) (q (q (q (q (q (w 0x5c42fa8473094a 0x1dcc207809d0eee 0x1dd4266859f0136 0x3c3908007009a) (w 0xad42cc817a813b 0x9ac04e80b98eda 0x1c390800f0eda 0x11844fd8492801f)) (q (w 0x20143bc87530952 0x103c04f858d0b36 0x1dfc21d804d0eea 0x1dcc007876d0172) (w 0x27601e80070e42 0xe5c3be818d0169 0x10ec24983b90736 0xf400780070e42))) (q (q (w 0x1dac0ab80c8816b 0x6343ba875310ca 0xe8422e8461073a 0xf43b9800f016a) (w 0xf6003872100ae 0x115c23089c312e1 0x2f615f824c816b 0x18401f40bf8436)) (q (w 0x1dd42cf80bf031e 0xf43bf80030bde 0x1c8402b84cd013a 0x153c40f403d800e) (w 0x6dc0f782130efa 0x17cc10b82fc807f 0xafc2a7816d0efa 0xcc5a6818d0e0e)))) (q (q (q (w 0x5c00f803f0ed6 0xf418f83b709e6 0x1c3908057001e 0x133404d8098802f) (w 0xf400380170172 0x128402f84a4802f 0x1dd42cf84731452 0x1dcc20885f5009a)) (q (w 0x5c40078395099a 0x1c8400380170eee 0x11cc4ff81f6807b 0x5c42fa8099081a) (w 0x1c8400380170eee 0xe5401e833d0672 0x1b2007c4cd001e 0x9943b7821b04de))) (q (q (w 0x1c007826b0eda 0x11cc179400f8e42 0xe2c2a440178bea 0x165c3bf403d898a) (w 0xfe29485bf0996 0xc2d989930ee9 0x115c2a6858f0bfe 0xb0c408404d857e)) (q (w 0x22b407340579072 0xe541ce8561058a 0x16cc2cf85e900ae 0x125c20e84570ac6) (w 0x29f43b582bf027e 0xe0459b81f9040a 0x223c1de85050ace 0xc3ba82e1000e))))) (q (q (w 0x12242b1804d000a 0x1c447813f092e 0x256c41c400585c2 0xbb4061843f0b7e) (w 0x7e4102841d027e 0x136170800716be 0x1db42cc89790489 0xb84003867303a6)) (q (w 0xfc17440578516 0xe7402a85670602 0x15a01fc3bd0742 0x1343bf803f0872) (w 0x223c20e8b5f03f2 0xef428282ed092e 0xfe1708007027e 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,852055),(1,2072663),(2,508960089106292799),(3,1572888),(4,2398355982998661496857),(5,153826074996331345846333935714113679622185),(6,31435797993665150559920133),(7,843800),(9,633901772789241148365995319316),(10,153824579553894761659204762691921489592329),(11,8302003221451345494169),(13,76472860125360946706358420),(14,486444288650321940),(16,9003042540049753153628),(17,29319329105995270636085268),(19,12886155366),(21,454899300049461268),(27,68726054150194),(28,217711691546692),(29,15301419077),(30,1135041262623981797),(31,508960089106292798),(33,3837386691974577856580),(37,508942495712141344),(39,118211661643980),(41,224851805773830),(42,468426593351049284),(44,8892371093253319286929),(45,436899746759041055),(49,88255274428409790911946756),(51,8301940156211544694937),(52,127558852616296),(53,30830818381368988665061396),(55,636364051456581888368847208584),(57,1098979476295385116),(58,68010268680581851062206621),(59,5192923328738667846466245766652052),(64,16107995241),(66,77379554490089513994674321),(72,1613916),(73,12819284021),(79,134152767373364),(89,292763115857379348),(90,9335160492914748678223),(91,9445872500154771898583),(92,139101174431796),(93,13758177383),(94,12818243634),(99,391843406835556372),(102,1031430429687914649),(103,8892344063958369771673),(104,4665518777507808689520197888180360),(105,139104396026025),(107,1842020080041762837),(108,990912328638914717),(109,1126023616330735775),(114,1108012515953598662),(116,55617266090229096805867612),(117,1139536614571647133),(118,8892344063958235553945),(119,132506520756425),(122,2072790),(127,574441961329739018513387429958),(134,468430992873914404),(135,8412530502476195242009),(136,864777999537676313),(153,53328260309000),(155,101167217672292),(160,9445858989355889598647),(162,139103656869993),(163,9003042501010580348988),(164,4612104896077579534380),(165,55531981283348),(167,508942496047505425),(170,12080103479),(173,31133160660864922755940356),(179,37782953708079374922121269),(186,9076811512392852299977),(187,1139544859096719412),(188,3837386693621563334694),(189,134153036562484),(191,37479061866046405432614940),(192,130857387614409),(197,17531453724441157293981700),(200,35737819275296),(202,73752924114242076028510225),(205,139104396042469),(206,869295894494847112),(215,68010268698602296885616785),(216,15302459497),(223,92366023999588),(224,1044945626817962137),(226,131957436235975),(227,1044941227764023320),(228,1040442027794571417),(230,1613973),(236,563009333223759925),(237,860233),(239,139101174407337),(240,9076811512392852250822),(242,77379554490089513994657937),(243,725163659088871452),(244,3837386691972967030825),(245,12953395254),(246,1108012516356202665),(249,307042983687550626156937576492),(250,486445941273698377),(253,34156250045217882449068076),(254,139103321989303),(257,139103322169407),(270,72846082666534654589804701),(271,463901001410486280),(274,468430989786751023),(275,3689691127350883926025),(277,6778593300),(278,22542068949009),(279,328798508603834385),(287,1103503968993730758),(288,10470227989),(292,77379554490089513994674333),(297,70126147029208501911461908),(299,1753192),(300,14027382981),(312,1108003718585311385),(318,68010194893606655735627935),(319,15436906601),(320,15436906583),(321,68726725247027),(322,16175136999),(323,4612194985665198686249),(329,1139534415212847257),(332,77379554458557169306640404),(335,14610384306913283522592),(338,139103322169534),(341,3837386691971423346695),(344,123709890871453),(356,127558852616278),(360,1085495066498629801),(361,7969961822627015614617),(378,179776191578188),(379,16443547700),(386,4612154448320548937801),(436,224306412503116),(453,134155989721293),(468,77379554463061318557016224),(484,8389353532),(487,9445818460806728720560),(491,77380144799411770892746909),(532,67708074096648892068585630),(575,4169419059958408093734),(623,131407277523143),(666,3837386691975785865248),(685,3837386668332527419400),(690,118210252169366),(703,77380144830940816776732848),(711,140753462083774),(712,222652312633348),(743,7517028452),(747,1153060608667254972),(749,32988906012697),(764,9335137998564367016093),(768,213856219611140),(771,218254266122244),(772,3726571104149598183449),(773,213858904293420),(776,5192853998653645111529437982343196),(803,3252517),(816,222105241501740),(817,224854020571180),(822,213861052039244),(823,216060075294796),(825,222657145061452),(843,3252551),(848,217709342736460),(855,463926292258414633),(856,68725651284027),(874,3252585),(878,139104395755620),(882,3837377668281373466665),(886,35737819299871),(890,32989040254996),(943,40134926139417),(980,139102650900639),(1016,8302025743848535761056),(1017,32989040255001),(1019,972895731106570438),(1020,3557031961),(1022,140753462083795),(1023,4161200181),(1030,495453140528439366),(1031,1139544860908855484),(1032,3505286745255513260062),(1035,218255809839129),(1036,139102986444981),(1037,8302025743849005523104),(1038,1013430876934512799),(1039,508967237945262128),(1040,468430992873758767),(1048,30240126828564),(1052,3320765255823988736044),(1069,77380587521269540660576461),(1074,84122773667870),(1075,118209849516185),(1077,563012082607030332),(1080,887266306565939270),(1083,2140029502323630850052),(1084,32989040255012),(1088,34088551882790),(1089,29140413874201),(1090,1139545962031309010),(1092,454903698095939604),(1097,6778749001),(1103,8389607501),(1105,30240126828569),(1108,4612172464368527114300),(1109,88512363921416),(1110,508962288599375942),(1111,1613844),(1116,35737819201567),(1122,1220700),(1123,563017031214735452),(1125,68010194889103605864071327),(1126,562985690770677785),(1128,8388845588),(1130,9445859000901164523710),(1131,1139534415212847287),(1136,77380587521266241387438240),(1139,563017031214735420),(1140,3837386691973973729321),(1148,130857387614406),(1152,1085494519158988998),(1159,56631627399206),(1161,8389042205),(1162,9445840982104407130316),(1168,4612194980714644938793),(1169,563012082606710825),(1170,563005483657699353),(1171,4169432588350818648072),(1172,77380144799411771899830473),(1173,563012082607079492),(1178,8389402692),(1183,6509797401),(1186,2147688467),(1190,12282224790),(1191,10804731924),(1192,6510305348),(1200,1098984424568447157),(1201,454907547728814105),(1202,1810452),(1204,17249050688),(1206,74356907868128919269482655),(1210,33853465129440271045066768),(1213,19345063877848428137775132),(1218,563012082607071292),(1219,4612194982366664204324),(1228,37480832969667857997201452),(1232,237713202851742565558676144132),(1233,1139545961830138078),(1234,277331515718272867916317237309),(1236,1630295),(1238,1139543211775811774),(1242,1139544858291314836),(1245,37782769240639187515318308),(1248,132506655056073),(1251,486445941273698372),(1255,9335160520959879397580),(1259,27203708975695820664913924),(1261,106115557138556),(1263,1153054011261960382),(1264,328785314934104084),(1273,31435871794158843363450912),(1276,56628540227591),(1279,120411020517574),(1280,55531511422981),(1286,468429891483254792),(1292,30225949719762040749342724),(1296,6174449689),(1299,563000535318634528),(1300,77380144799411770624311449),(1301,77380144799411771564171424),(1302,6376087572),(1303,4563836953),(1306,8892344075504718184593),(1307,76473450434700800018350225),(1311,8302025743298712903840),(1318,1085478024068374697),(1320,77380587633871627650441309),(1321,139103321890973),(1332,62871263855890825760325768),(1333,1153054010657857726),(1336,9445818456958974894240),(1338,292766964819157017),(1339,184665178586120209),(1341,68010268680583500598075549),(1349,72846340934460285912645768),(1352,1648379043718479911),(1356,1031424932129874068),(1365,224853684822022),(1372,8388845593),(1375,139104396042430),(1380,8389402644),(1387,77380144799411771630887057),(1389,138554573168781),(1391,8389435469),(1393,454893802491289620),(1395,463926291520200745),(1397,56628540252201),(1400,33539064520742),(1403,1139540462862344349),(1406,139104060506341),(1411,8389353540),(1413,3691298835),(1423,2515298598550983041090666382344268),(1438,495453140528062502),(1439,35736208482324),(1442,4612194982366663966756),(1446,463904850171043881),(1447,56629010030633),(1453,6912925703),(1454,4612176961917619044372),(1455,436884902143983641),(1456,161082346160172),(1457,8389492827),(1460,68726255525961),(1461,14905203422929881440260),(1462,68726255476809),(1463,12953510069),(1466,3837283095438514528281),(1469,68726725271643),(1485,468430992672546863),(1500,72846304040972138493558980),(1506,3542202753599958212638),(1512,1085491220019667089),(1516,13422600212),(1517,53330676228116),(1523,3726535066004918345748),(1530,106113140752436),(1535,106115020071065),(1557,869298094323474580),(1559,508966138500735047),(1565,72846230253987597116801177),(1578,12819292224),(1580,217711691669582),(1587,139104396026052)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1884193 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x13a419a804f139d 0x16002803e809b 0x1d4c3b581290ebd 0x954050872104c6) (w 0x1dc42d3856504e2 0x1414000403f800a 0xfe01f8775009f 0xfa02bc26510cd)) (q (w 0xfe002876f18aa 0x151418d88710995 0x1dfc075873a80bf 0x186217843b087a) (w 0x143b883bd0926 0x1354011888080db 0x13a41b4877b1556 0x8e18d854d073e))) (q (q (w 0x8c2b3852915ed 0x203c2c485990eda 0x1dfc39d8019056e 0x10e421e8431124e) (w 0x1dc41838b69115a 0x1de4249842f000a 0xef401f850500da 0x1b604488888047)) (q (w 0x275a04cc8930ef1 0x1a5c197800f005a 0x26424684390d42 0x22b402a834d0032) (w 0x13ec183800112a2 0x6601183bd0ef2 0xb6274805f0099 0x6400280610ee1)))) (q (q (q (w 0xb62cb802c809b 0x1dec007812908d1 0x19bc2a686c1005a 0x12b401183bd163e) (w 0xb63bf87750032 0xb402fc30307d5 0xef402684990002 0x1ea43a9402d8a0a)) (q (w 0xb204dc45b00c3 0x1dd43bf809b016a 0x1dc401185050002 0x43ba859f000a) (w 0x3340aa402d8a0a 0x16c09187210e76 0x204202dc4990252 0x17e282805f0002))) (q (q (w 0x27620488650831 0x16342f484df07fe 0x14a416d84cb0b16 0x1542b380ff0602) (w 0xcf424483a1073a 0x115c0028771077a 0x43ba80190046 0x102202ac7530a0a)) (q (w 0x163443285e909be 0x132c26387210b16 0x14a418080a905b6 0x17c5bd8951145a) (w 0x167c02d875300aa 0x424c8775005a 0x1dc41de833d0a0a 0x8c22b803f000a))))) (q (q (q (q (w 0x2042016c04d0032 0x27411f404d96f6 0x13429484cb0b1a 0x122421d859f00b6) (w 0x115c0028771067a 0xc0402787750032 0xe7418d834d0606 0x1414016803f0696)) (q (w 0x5da026c023077a 0x149400781a100c6 0x191c2a688f90ef6 0x26c26486a1163e) (w 0xe74026877f0b2e 0xc0418183090636 0x158c282834d0696 0x143b883bd067a))) (q (q (w 0x642568023007e 0x160278775005a 0x22412089b50ed9 0xcaa00cc0a700f2) (w 0x1843b8402385ea 0x1db2016c13f0252 0x22400c803f8b32 0xb4026c0ab0033)) (q (w 0xb60018775001e 0x4fc23f80150161 0xfb4217801312d2 0x64087876d15c6) (w 0x1de428c876b09d6 0x1dec00182c90a22 0x4e0028773005a 0x563b6826b0171)))) (q (q (q (w 0x17bc4ff807706e1 0xa2c39d81630abe 0x2b8c43c8079011a 0xb4c3b7801502fa) (w 0x4c3908007081e 0x1464288876b0ef2 0x1dec16483330302 0x158c0018775005a)) (q (w 0x1daa009c0050ee6 0x3c3bd81c91246 0x1a2016c721000e 0xb43b6404f8a22) (w 0x4c3bf828b1856 0x141c027877900f2 0x1c8400381c90ed6 0x143b9800f0ef6))) (q (q (w 0x9ac21d80e8805b 0x1de401689210eda 0x7243b58507009e 0x1c84003800f0ef6) (w 0x4c3bf80050ee6 0x26143bf400580f2 0x4fc025402d8026 0x190c3b8876f0c16)) (q (w 0x6142d6826904be 0x43c0e885c10ed6 0x10ec0008087130e 0x1db4016828b047a) (w 0x13e4256800500f2 0x224009877f0a56 0x51c1f5402d800a 0x166c122828b0876)))))) (q (q (q (q (q (w 0xb43bc80890eda 0x4c3bf8079000a 0x4c564877e800b 0xe0c0384005800a) (w 0x1c2009c315071a 0x132c2a48adb070e 0x912009c1690026 0x12e2cc802d812a)) (q (w 0x12c145820305d9 0xc3ba80050eee 0xb840038131014e 0x54016404b8e76) (w 0x8a4025877113b6 0x1cea00ac5990b72 0x12e00a877f1572 0x156275803d0101))) (q (q (w 0x12c390826b013d 0x1cec22282bd0452 0x782025c0150efe 0x16e2c685890666) (w 0x12c2cd886b0ef1 0x543bf873b088a 0x166c02a404b8516 0x5402ac0010102)) (q (w 0x16a406d405f8ac6 0x1860028777118e 0x1de42cd80a70059 0x17c3ba804b00c2) (w 0x47c3a980150efe 0x1dfc39d84450e76 0x1cec04180ab002a 0xfc401d8772805b)))) (q (q (q (w 0x1e402d859b088a 0x9ac615877b02f6 0x1ddc0168721001e 0x1dfc39d8229000a) (w 0x17c3ba804b002a 0xb455c8006805b 0x5639d80150efe 0x9d40da81b30025)) (q (w 0x16541fd894d005b 0x37c23a859f093e 0xdb41ec80fd0b52 0x14a42a48adb0b86) (w 0x166c26584c902f6 0x8ac383877902d2 0x1ddc2b18773029e 0x29c00a8229000a))) (q (q (w 0xfbc18082e10b72 0x9f403a83708077 0xf9c06c404b82a6 0x2cfc3a984750096) (w 0x143bb803b0816 0xee1f6842f002a 0x172202fc0a11299 0x1de429588a907d2)) (q (w 0xec03c82450b36 0x1d4c06c804a8077 0x1dcc59f84730816 0x1724183842f07d2) (w 0x166c3bc852b1152 0x5400287770b1a 0x16541f3804a80c3 0x167c239840b0ea6))))) (q (q (q (q (w 0x10bc1f48773167e 0x22a42e485a9060e 0x143bb852b11ce 0x3dc05e81168097) (w 0x53c383802d0486 0x29ec465876f07f6 0x29c00a815300be 0x1ddc239803d05c2)) (q (w 0x16e42a48387000a 0x18e18084cb0ac6 0x16540318b3f0ea5 0x160c2d483ef0b3e) (w 0x12c3bc803b0b86 0xfb4217801500c2 0x14a445784ca8077 0x18402587790076))) (q (q (w 0x124009403b802a 0x4e0168a990432 0x152421780910995 0x102c1ef8075093e) (w 0x53c38381690026 0xec03c813708e6 0x1840258779007a 0x143bb856305c2)) (q (w 0x4e2dc80a7002a 0x1e41f6842f0fe1 0x1fc201dc40b048a 0x16242c681750562) (w 0xacc20583df0076 0x143bb801502d6 0x14ac18388a88077 0x18601a80ac8097)))) (q (q (q (w 0x91413480790ed6 0x12c3bc859b02f6 0x1dcc00a82b30452 0xee00987710076) (w 0x1dcc217840b1035 0x1ddc295804b0b92 0x13c3bd4063800a 0xbc1058773043e)) (q (w 0x9a43b7876b032a 0x1de42cd817b12c2 0x5ac01d870700c6 0x1ddc00987710566) (w 0x4e00a8229000a 0xee100822512f5 0x6ac0e8800b1679 0x8a40c98af10076))) (q (q (w 0x1dca005c01501c2 0x2c3bd804f00c2 0x2584134876f0ed6 0x91403c84ad05c2) (w 0x4c145859b02f6 0x8bc383400b8452 0x9d428f8773005a 0x29da016c771014e)) (q (w 0x17c3a9403b8276 0xb4055812700bf 0x91403c800b0ee2 0x158c2cd803d02f6) (w 0x5411480050eee 0x2e009828b0b72 0x15bc1da88cb17b1 0x47409382e70ea6))))))) (q (q (q (q (q (q (w 0x10bc00287770156 0x1dc4016c52b07da 0xa0c1f4892a80c7 0xdc2034c52b0b0a) (w 0x25b403a82b101b2 0x11d418387730816 0x30bc506407582a6 0x18043368773004a)) (q (w 0x6143bd864300b6 0xfac5a289c7086a 0x1a4376875300ea 0x1ddc3b782750342) (w 0x29c00a8229000a 0x21c3b88adf0a56 0x1d62c6858900f6 0x162402d852709c5))) (q (q (w 0x7ec034803680b7 0x153402d877b0952 0x97c3b58209050e 0x18c03c824500ea) (w 0xa2c00287770ac6 0xa84148877915be 0x49c3a940378ee2 0x8f403c802c80b7)) (q (w 0x1de41458771006e 0x102c1ef87f0805b 0x6743b580350ee6 0x2ac00f81250e0e) (w 0x143bb8753015a 0x1e41f6842f01b6 0x8a40bd823d0b16 0x54016816b0516)))) (q (q (q (w 0x1dca01bc0050eee 0x128c20583b512c6 0x1ddc23a85f5103a 0x18e1f6842f000a) (w 0xf7c253805d00dd 0xd43b9840b147e 0x8b40568707003e 0xfb421780630ea6)) (q (w 0x2352031c0050eee 0x1be12682bf0bea 0x9142c480758b16 0x1dbc031807900d2) (w 0xdc134825d0ed6 0x143bb802d02d6 0x2c3bc828b002a 0x294c3bf400b8026))) (q (q (w 0x5400287770016 0x1dac2d181ec8017 0x1414283877b0ee6 0x2ffc003401389e2) (w 0x4c005402d8e42 0x152005c015005a 0x158c00587750006 0xa743f9876e8017)) (q (w 0xbb200ac0030efe 0xb615f82dd00b6 0xfe420e85311789 0x160c1fb85c50b86) (w 0xb412d80a50202 0x1dc414e80150b42 0x2c3b680030efe 0xfcc00380a7000a))))) (q (q (q (q (w 0x1dc4003829d0bb6 0x2c3b680030efe 0xde1d280e4802b 0x7ac0e3808900d5) (w 0x141427c8507037e 0x5400084eb09e2 0x1de200ac00b0eda 0x7b4027876b1246)) (q (w 0x167c009800b0eda 0x2d12027c0150eea 0xc1c025822b0462 0x1dd4009800b0eda) (w 0x1d401e4013802a 0x167c0f585130436 0x128401b82b0807b 0x11cc2cf840d002e))) (q (q (w 0x18200bc16b0bea 0x5c39080378112 0xf43b589130e76 0x13c3b980130ef2) (w 0x2c3b685630efe 0x143bb80150eea 0x235c04982a48027 0x163c0e28408802f)) (q (w 0x93403782bf0b26 0x17d4239859f0146 0x91c3bd800f014e 0x1dcc1e08706807b) (w 0x9cc14c881f0422 0xbe42a6856103de 0xf416d858f05f6 0x91c10d86f50516)))) (q (q (q (w 0x1ddc2fa84730ac6 0x1dec00780a7000a 0x543ba800b0eda 0xa6401a8772807b) (w 0x1dac2c78561015a 0xf43b781eb05b2 0x224489873b02d6 0x158c009877b001e)) (q (w 0x5c3bf85f508e6 0x2c3b680150eea 0x1dba009c0050eee 0x5e37a8b3f00be) (w 0x5a4177820d0e0d 0xa9400d82bf023a 0xa7414d877f0e76 0x22404b80170516))) (q (q (w 0x4c3b88007014e 0x1dd4239800b0eda 0x160028777002a 0x169c05082d704b5) (w 0x4e1ef88ca8017 0x5603d80870b21 0x6e2548b9b13e5 0xf625484ef0a69)) (q (w 0x62a025c0350ab5 0x4d4178404f852a 0x9a416840558546 0x17e1998bb880b7) (w 0x8ba030c0350265 0x5a4253406380a6 0x1ae1ea857e80d3 0x268a037c7fd0fed)))))) (q (q (q (q (q (w 0x1d62ae84810b3e 0x624184801107dd 0x1de2f989de8023 0x12a441082ab10ed) (w 0x140cd877c8103 0x142e7408d8efe 0x24e002877c8123 0x15204bc3e71109)) (q (w 0xde441c4055840e 0xbc417685c903ba 0x29a204dca270d62 0xcc1da8707042e) (w 0xc1c5068347003e 0xcd43b9876b00ba 0x270427585170636 0x173c142855911f2))) (q (q (w 0x1df4390800f0ef6 0x18243b54033800a 0x173c28b831b060e 0x176142855911f2) (w 0x276002877d099a 0x224c18f85370291 0x7c3bc8a0d03ea 0x16c3bf81b70a3a)) (q (w 0x1dac0ef821304d2 0x2d3c110876d032e 0x13cc12687ff04a2 0x143be809d0ef6) (w 0x1db4526876a813b 0x143be87ff169e 0x1dcc4e0877b013f 0xb6c15f8033013a)))) (q (q (q (w 0xb643b780050efa 0x1df428a82848067 0x27c3b9409d800a 0x13ac142877b09e6) (w 0xafc01987750002 0xb643b780050efa 0x1574198806e8067 0x11cc205849d0562)) (q (w 0x143be85f107ba 0x9140e684c880df 0x4275827f0b36 0x1de413f8080813f) (w 0x1ec04382450b36 0x4fc21d83ed00f2 0x1dd4037877716be 0xa843b6873b013e))) (q (q (w 0xa2c148829d0546 0xf3a04fc09d0ef6 0x1dd4158800109d6 0x1c1c2f8806f17a2) (w 0x4c409d87770e76 0xbb416f81ef027e 0xafc04f802d05d6 0x1c3b880050efa)) (q (w 0x27e0028144805b 0x28e29f851b15f9 0xfb2052c0050efa 0x1df404b837114a2) (w 0x25e0018775000a 0x4fc00689450101 0x1cec037877716be 0xac00b829b051a))))) (q (q (q (q (w 0x12a404b85990eda 0x1d404f80a50ef2 0x642f587750b3e 0xb43bf80030b66) (w 0x1df415f809d0ef6 0x360038771000a 0x1db43bc8307145d 0x1dcc04b85990b2e)) (q (w 0x1dd42cf80750032 0x1df42d980030bd6 0x1743bd4017800a 0x2032015c0050efa) (w 0x8aa016c90f1522 0x1b9c016832500a6 0x12a402183690cde 0xb61838adf16da))) (q (q (w 0x10bc021c3e303c9 0x23441f887070e76 0x10ec3bb8473045e 0x176002877d07e2) (w 0x10bc2398a350e0d 0xfac3bb811d0276 0x914145893505da 0x1e4044876d0b36)) (q (w 0xb43bc877d00ba 0x17600281db0056 0x1db42cd80210489 0xc0403c808907d2) (w 0x2060b48a348043 0x10bc21d877708e6 0x2344383873b07da 0x1de43be8021045e)))) (q (q (q (w 0x140ed802b005a 0x17c449a87768057 0x1df415f802b00ba 0x1dcc00b877f000a) (w 0x343b981db04ae 0x942006c0070ee2 0x24a015c3f9099e 0x319c049402d850a)) (q (w 0x25e168809280bb 0x4a04fc5b70281 0x146c035401382ba 0x17e205805e80d7) (w 0x12a054c4ef02f1 0x13b4155404b89ee 0x2b411383f88163 0x2d61f783ed06f6))) (q (q (w 0x286205cc8af04a5 0x11141f585c906fa 0x2e2045c2a30116 0x28a205cc00109d6) (w 0xfaa05ec5fd02e2 0x10d41e48b63134a 0x11bc12440bf86ca 0xca402940c18896)) (q (w 0x30e3de8369018e 0x93c062c583113d 0x1ef427a84cf0186 0xfdc1fc839d0002) (w 0x268404380b48187 0x133c19482c71616 0xfe41fb80010056 0x2615080088057)))))))) (q (q (q (q (q (q (q (w 0x1d9408e8a75058e 0x1d3422580c10946 0x12b41ee84890056 0x24c2f8841b013a) (w 0x87205acab908da 0x2d4061873b0896 0x27404983dd1572 0x1c8205ac46d0836)) (q (w 0x22a05ec46d017a 0x1f6468807d16b6 0x22e38f80c10e39 0xcf404580670c21) (w 0x22e426783f880cf 0x403e80670193 0x17c41ee8563067a 0x702033c46d0126))) (q (q (w 0x13ac033873304da 0x2d405e8771095a 0x19e0008093013a 0x28a403e81650e79) (w 0x32e19e87230f1a 0x1c640b280550e99 0x1ccc2088ad71452 0x35c05c405589ea)) (q (w 0x4286879f0db2 0x79c51440b9895a 0x17c41ee84890116 0x2e403e80c908da) (w 0x1dc402a80cb00ce 0xcf400080b5017a 0x17c404e84ad0ac6 0xc3bf846d0126)))) (q (q (q (w 0xc04303803880ab 0x7c014835b128a 0x2043868111015e 0x1d0422580c1043a) (w 0xf7400084eb1572 0xc3d980930be2 0xca423683f90636 0x2743d783f9064e)) (q (w 0x10bc1f5402980aa 0x3b424e83010073 0x1e0c01487270822 0x11b402a87af09ea) (w 0x24c1ee80010be2 0x342f14029813a 0x168404f85b708da 0xa604980290be2))) (q (q (w 0x24a001c0030efd 0xf3c1b840558be2 0x4275806b0052 0x1e9202ac0550126) (w 0x316414f40678186 0x143409d86d50322 0xfe4015839d0e32 0x1dbc05f800107ee)) (q (w 0x2fc04e848900ce 0x24c2b184ad0006 0x84c10a8721067a 0x56a015c09300aa) (w 0x21c03d824f018a 0x2fc1fc80c7099e 0x12b404e878d0002 0xc19e80930ac6))))) (q (q (q (q (w 0xae01587830e46 0x401584f50ef5 0x2743bd402b813a 0xdc40068a6a80ab) (w 0x91c3b580bb03d6 0x11dc1b8406789ea 0x32033c06701de 0x19c049406b8066)) (q (w 0x402a802b0052 0x1daa014c0930be2 0x24c1fa831b019e 0xae00084f50052) (w 0xf7421785f10939 0x115c01484110126 0xc044d48c3a80ab 0x24c015805507d6))) (q (q (w 0xa0404e877b0052 0x76c3b94029813a 0x156014802b8002 0x19e2d5841d0b89) (w 0x2bc01280530155 0x9ec13c824c804b 0x10d4220897480a7 0x2061c9854a80fb)) (q (w 0x1262045c125102d 0x49c004409b8136 0xad43b6400994ea 0x2d62fb885a813f) (w 0x5fa05cc0891591 0x93c126805303c6 0xa6014877480a7 0x2aa05dc0550ee9)))) (q (q (q (w 0x1c1a05ec11d0482 0x5ac0b9824114ee 0x17f45388721023a 0x145416440bf8ed6) (w 0x98c29080968183 0x24c0148057017e 0x2dbc3b640298ee6 0x2fe087876c812f)) (q (w 0x13a034c45100d1 0x86c1278233054e 0x30e159876c809f 0x2242c2814b1105) (w 0x261638008818b 0x1db2063c26b0ed9 0x9a43b640c9848a 0x33612f876c8197))) (q (q (w 0x9ca067c22904ed 0x90c3b640d58452 0x36640c876c81af 0x1db2039c0730ed9) (w 0x16c3b640db826e 0x11cc515809280b7 0x37e0a983d681bb 0x64c125858511d1)) (q (w 0xc1c4dd889281c3 0x2161f1808481c7 0x3960448b5d1441 0xa740ec81671269) (w 0x545b540e78876 0x47c0294015810e 0x86c41880ab046a 0x1d405a837080a7)))))) (q (q (q (q (q (w 0x102c05b83dd08e6 0x21e07a80930bf6 0x3d2055c26f0ed5 0xc5402e40b58526) (w 0x16e4029875281d3 0x1b72029c08905c2 0xfc43b98301060e 0x11c0dd40eb885e)) (q (w 0x15d42bb82ff01aa 0x3ac2eb84a3146e 0xa2c029815f08ea 0x17ec12387f30112) (w 0x2d407a8721010e 0x21e06c80538126 0xfc04f80950191 0x2d4043845100a6))) (q (q (w 0x21e07186e480a7 0x1dc04fc00f0ef5 0x24c05384730066 0x1dba03bc7750eee) (w 0x29c04f405780ae 0x3560608092816b 0x10ec46240b5816a 0x36a071c07701b3)) (q (w 0x38c3b980c716d2 0x1de5fa8077016a 0x205ac9350005 0x1da063c7790a02) (w 0x27404f402b8056 0x1daa015c0a70056 0xb840034077837a 0x49c4a68752813b)))) (q (q (q (w 0x28405d40e3813a 0x27409f80e30eee 0x27604e81270ea6 0x1652006c00d04a9) (w 0x1ac4d682a50852 0x169c01f80750b66 0x2bac05f406b81ea 0x1d61f9840b0eee)) (q (w 0x28605f817d1145 0x17dc00c88ab11c1 0x25406b40e38126 0x9d4068804500d2) (w 0x1d42fb83dd048e 0x14c1018b4d007e 0xfcc04980a10eee 0x1c843b587790ef6))) (q (q (w 0xfc18d80e0807f 0x1dec05087770406 0x1de4280872107e6 0x253c470403f8ed6) (w 0x1ddc2fb83190032 0x1de401f80750142 0x1dec39083f30ed6 0x24c05180931382)) (q (w 0x11ac2388370807f 0x131451782f6808b 0x27e203ac3010a36 0x7a401186630442) (w 0x2a4357890f06d2 0x1d43bc8adf0952 0xcf418084f5160e 0x24c060877b0326))))) (q (q (q (q (w 0x92011c76b07e6 0xdcc1b4897500ca 0x1dec10f8315160e 0xe5c18d83171202) (w 0xd42858b750692 0x1404980230ee6 0x8e24483010ed6 0x17c406e806f0179)) (q (w 0xfcc060809f014e 0x4743fc40258126 0xe0c1c584a305ee 0x11cc04985f10712) (w 0xea2032c025062a 0x17f40b8890104b2 0x1c84003809f081a 0xda2032c09300ca))) (q (q (w 0xfac583807d00c6 0x1dfc00c83ee80c7 0x14c3b7406380c6 0x2c3a9405383fa) (w 0x1f462c876f0116 0x1dc4029877f0046 0xe5c19283eb00c6 0xc541b98b750692)) (q (w 0x1dac04f877b006a 0x13ac28e850f0982 0xc04002809300ca 0xc5c01287730912) (w 0x2fa005c0bb004a 0x54564402395ce 0x4fc29a80b11332 0x754254805b0ee2)))) (q (q (q (w 0x1dac2908a2f0ed6 0x254408689c70046 0x30404f877b04fe 0xc5c18080050126) (w 0x1ddc18c83730ef2 0xc0405a40158016 0x5600a800b0eee 0x13ac0d882c904fd)) (q (w 0x4fc2fc8770804b 0x6403089e10e76 0x27c3b9876b0712 0x294069853f01d2) (w 0x1ddc049877f011a 0xc0449a80150016 0x1a005c00b0eee 0x4c0354015802e))) (q (q (w 0xdc439d844d17ce 0x102c14c8069016e 0x2c02e87790bee 0x1c01d870707c2) (w 0x7ca009c0930ee2 0xf400e80b306fa 0x4fc05f802307da 0x1dec3b780130eee)) (q (w 0x1dd400a80c1007e 0x24c3b580030032 0x2c02e8779000a 0x1c05387710efe) (w 0xcc40718370800b 0x2a2c05b8357003e 0x1ddc2fb840b07ba 0x24c290801917b6))))))) (q (q (q (q (q (q (w 0x1dc400280170016 0x1dfc07a877f000e 0x1ddc094804c800b 0x1dd43d4875300a6) (w 0x27c0198abe8027 0xc00940158126 0x163bf8005002a 0xa009c5210ed5)) (q (w 0x12a405840038172 0x5e109876a802b 0x1daa00cc51d0ed5 0x32c3b5401d8a2e) (w 0xee10a876a8047 0x1daa01ec0410ed5 0x6e43b5403f819a 0x1360dd876a8083))) (q (q (w 0x122029c1a104e9 0x68406740498342 0x17617b84c880b7 0x27c055801d0081) (w 0x5c053800f004e 0x172013c0a7000e 0xac00340618032 0x3c0484007814e)) (q (w 0xc1c043400f814e 0x1404f805f0ee6 0x1404053800b0126 0x31c3ba800702fa) (w 0x15a015c00f095a 0x1fc0738771009e 0x1ddc21d83ed011e 0x5f406387750056)))) (q (q (q (w 0x1c002800f095a 0xa2003c093004e 0x1dbc05c8777006e 0x1c3908771000a) (w 0x1414e8aeb001f 0xb8402d800c804f 0x86c3b7800f0b4e 0x1c840448027046a)) (q (w 0x27043b9400f800e 0x3c3bd809300da 0x3c04880070e42 0x1140218046801f) (w 0x5c3bb804d0bfa 0xfb43b8842f0876 0x1cec2a0808904a6 0x6400584c71226))) (q (q (w 0x1c3908093001e 0x17f44944027800a 0x10bc12980270ee2 0xfb421d8777008a) (w 0x1400387210112 0x6400584c70a82 0x92007c093001e 0x12dc517401987e6)) (q (w 0x1bc3b9402581ca 0x1cec56483070eee 0x31401289130972 0x1c8404480050032) (w 0x3e0078779000e 0x76049801d0059 0x1c8402a80030eed 0xe0078775000e))))) (q (q (q (q (w 0x1c82007c0dd0ee5 0x32012c007015e 0xd400185a7007e 0x9e0038721004a) (w 0xc145b6831f0ce5 0x12a400d880d0cc2 0x1dec2a68a270d62 0x2f4400e857b085e)) (q (w 0x20400c87790be2 0xf8c00f815d00e2 0x16e401887070076 0x9401a8061000a) (w 0x2c00180070e42 0x1dbc00487530126 0x1c840028771004e 0x30c0284009800e))) (q (q (w 0x128c17f80710722 0x242fe802302e6 0xec1f1801f0006 0x9401a80310e0e) (w 0x11cc04980070e42 0x1cec15881ae8013 0xa43b88473119a 0x136c47481a70ede)) (q (w 0xbc3bc87070952 0xcc427580130a36 0xd643bd83610636 0x1dcc02f83dd0816) (w 0x1c8400580930012 0x9400f8005000e 0x7e01982f88013 0x25439d892501b5)))) (q (q (q (w 0x1c84002801f0186 0x17f4004811d000e 0x2b200fc0030126 0xd4061873b0106) (w 0xc00387210046 0xe440284025803e 0xf8c10b8071010a 0x4bc3a9870708ea)) (q (w 0x474390873b023e 0x12404985fd0012 0xc003833d0046 0x259410e4027803e) (w 0x132c064857500f2 0x872014c2f70992 0xc1c4b183b50072 0xac01487788057))) (q (q (w 0x1c390800b0126 0x9400f80030046 0x17f40078473004e 0x3e004811d0126) (w 0x24c08e85f11455 0x1c84093875308ea 0x245200fc009000e 0x167c3bd855900b2)) (q (w 0x17c406f813b0e0e 0x11d404981310e76 0x3c3b881270ea6 0x9600480070e42) (w 0x72c008822516c1 0xd4025821f1126 0x18404c401189e6 0x10bc35880250022)))))) (q (q (q (q (w 0x1d4c00f877317a2 0x4ec093876f0e0e 0x24c0078771013a 0xc00387210016) (w 0x26a004c009000a 0x3e24c839900ce 0x169c00180970019 0x24d40108ac8801b)) (q (w 0xc006803f017e 0x243bb800507e6 0x322006c0070e42 0x14c17b80c301b2) (w 0x1cec1f98003017e 0x243bb800d127e 0x360038721000a 0x5400d8607053d))) (q (q (w 0x5600e877a8023 0x4fc1f6807b0022 0x1de400c87711402 0x24c00680610046) (w 0x1ddc001843b0016 0x1400387210012 0xfb403d8010801b 0x5c3838771027a)) (q (w 0x1dc020877b007a 0x28043b9801301aa 0x1de405f80191126 0xc21d83f30126) (w 0x1c39080090eee 0x1252008c00d000a 0x1cc145813f001e 0x3400882f702f6)))) (q (q (w 0x243bb843b127e 0x1400180070e42 0xc005805c800b 0x143ba800109d6) (w 0x31c27680148007 0x1dd400080030ef2 0xa 0x0)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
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
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3867 := (m.bitC 60 1 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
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
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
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
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h11 h28 h41 h44 h59 h60 h64 h81 h106 h127 h188
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u17 := (R u81 Z830 81)
  have u21 := Z1042
  have u85 := Z1043
  have u86 := (R u85 (R u81 Z1061 81) 85)
  have u87 := (R u85 (R u81 Z1065 81) 85)
  have u93 := (R u85 (R u81 Z1069 81) 85)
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
  have u33 := (R u81 Z3991 81)
  have u97 := (R u81 Z3992 81)
  have u42 := (R (R u81 Z3996 81) u106 106)
  have u53 := (R u81 Z4007 81)
  have u117 := (R u81 Z4008 81)
  have u82 := (R u85 (R u81 (R u65 Z862 65) 81) 85)
  have u83 := (R u85 (R u81 (R u65 Z868 65) 81) 85)
  have u89 := (R u85 (R u81 (R u65 Z873 65) 81) 85)
  have u113 := (R u85 (R u81 (R u65 Z875 65) 81) 85)
  have u58 := (R u60 (R u57 (R u42 Z2949 42) 57) 60)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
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
  have good : Claims4 f s1884193 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1195,Z2218,Z3317⟩,⟨Z471,(R u21 Z1458 21),(R u127 Z2425 127),Z3609⟩,⟨Z724,Z1712,(R u60 Z2662 60),Z3895⟩,⟨Z901,(R u37 Z1913 37),(R u57 Z2923 57),Z4017⟩⟩,⟨⟨Z148,(R u57 Z1248 57),(R u37 Z2290 37),Z3380⟩,⟨Z557,Z1515,Z2484,Z3665⟩,⟨Z780,Z1773,Z2692,(R u81 Z3921 81)⟩,⟨Z989,(R u37 Z1972 37),(R u127 (R u121 Z3038 121) 127),Z4046⟩⟩,⟨⟨Z186,(R Z1337 u89 89),(R u42 Z2346 42),Z3475⟩,⟨Z611,Z1554,Z2579,Z3752⟩,⟨Z797,Z1822,Z2791,Z3945⟩,⟨(R Z1041 u82 82),Z2030,(R (R (R Z3179 u58 58) u64 64) u190 190),Z4077⟩⟩,⟨⟨Z363,Z1423,Z2391,Z3524⟩,⟨Z671,Z1606,(R Z2641 u113 113),Z3816⟩,⟨Z814,Z1870,(R (R Z2855 u87 87) u117 117),Z3972⟩,⟨(R u21 Z1133 21),Z2056,(R u127 Z3259 127),Z4144⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1200,Z2222,Z3322⟩,⟨(R u42 Z475 42),(R Z1470 u157 157),Z2435,Z3632⟩,⟨Z734,(R u42 Z1727 42),Z2666,Z3900⟩,⟨(R Z908 u17 17),(R u101 Z1936 101),(R u121 Z2930 121),Z4025⟩⟩,⟨⟨Z152,Z1288,(R u101 Z2313 101),Z3412⟩,⟨Z576,Z1519,(R u57 Z2490 57),Z3689⟩,⟨Z784,Z1785,Z2753,Z3925⟩,⟨Z1001,(R u101 Z1995 101),Z3105,Z4055⟩⟩,⟨⟨(R (R Z191 u66 66) u67 67),Z1352,Z2358,Z3493⟩,⟨Z616,Z1561,(R (R Z2591 u82 82) u113 113),Z3756⟩,⟨Z801,(R (R Z1842 u44 44) u164 164),(R (R Z2803 u86 86) u117 117),Z3952⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2034,(R (R (R Z3184 u58 58) u64 64) u190 190),Z4107⟩⟩,⟨⟨(R Z376 u136 136),Z1431,(R Z2408 u63 63),Z3550⟩,⟨Z684,(R (R Z1627 u28 28) u160 160),(R (R Z2646 u83 83) u113 113),Z3821⟩,⟨Z818,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R Z2881 u64 64) u184 184),Z3979⟩,⟨(R u21 Z1144 21),(R u42 Z2135 42),(R u127 Z3263 127),Z4163⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1225,Z2267,Z3328⟩,⟨Z480,Z1504,Z2450,Z3641⟩,⟨Z751,(R Z1735 u33 33),Z2676,Z3906⟩,⟨Z944,(R u101 Z1940 101),(R u121 Z2937 121),Z4032⟩⟩,⟨⟨Z159,Z1305,(R u42 Z2330 42),Z3418⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1525,Z2548,Z3694⟩,⟨Z789,Z1796,Z2767,Z3932⟩,⟨(R (R Z1015 u28 28) u148 148),(R u101 Z2000 101),(R (R Z3129 u53 53) u63 63),Z4061⟩⟩,⟨⟨(R (R (R Z298 u66 66) u69 69) u86 86),(R (R (R (R Z1366 u11 11) u28 28) u59 59) u155 155),Z2371,Z3501⟩,⟨Z622,(R Z1577 u63 63),Z2607,Z3769⟩,⟨Z806,Z1850,Z2813,Z3959⟩,⟨(R u21 Z1081 21),Z2047,Z3205,Z4125⟩⟩,⟨⟨Z405,(R Z1443 u124 124),Z2413,Z3559⟩,⟨(R Z692 u142 142),(R (R (R Z1632 u28 28) u64 64) u160 160),(R u60 Z2652 60),Z3825⟩,⟨Z822,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2888,(R u81 Z3988 81)⟩,⟨Z1187,(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170),(R u127 Z3298 127),Z1187⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z1230 u86 86) u87 87),(R (R Z2275 u106 106) u124 124),Z3357⟩,⟨(R (R (R Z510 u66 66) u73 73) u106 106),Z1511,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3647⟩,⟨Z775,(R (R (R Z1763 u66 66) u97 97) u106 106),Z2683,Z3911⟩,⟨Z956,(R u37 Z1960 37),(R u121 Z2979 121),Z4040⟩⟩,⟨⟨Z163,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u42 Z2340 42),Z3449⟩,⟨Z603,Z1545,(R (R Z2562 u58 58) u178 178),Z3746⟩,⟨Z793,(R (R Z1814 u67 67) u97 97),(R Z2776 u53 53),Z3940⟩,⟨(R (R Z1037 u82 82) u83 83),Z2019,Z3158,Z4070⟩⟩,⟨⟨Z335,(R (R Z1391 u83 83) u89 89),Z2383,Z3517⟩,⟨Z648,(R u127 Z1586 127),(R (R Z2616 u59 59) u179 179),Z3800⟩,⟨Z810,Z1866,(R u127 Z2837 127),Z3965⟩,⟨(R u21 Z1085 21),Z2052,Z3209,Z4133⟩⟩,⟨⟨Z459,(R u21 Z1449 21),Z2417,Z3601⟩,⟨Z704,Z1655,(R u60 Z2658 60),Z3868⟩,⟨Z896,(R u37 Z1908 37),Z2906,(R u81 Z4002 81)⟩,⟨Z1191,(R (R (R (R (R Z2194 u11 11) u41 41) u44 44) u59 59) u171 171),Z3305,Z1191⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1196,Z2219,Z3318⟩,⟨(R u42 Z472 42),(R u21 Z1461 21),Z2426,Z3610⟩,⟨Z727,(R u42 Z1723 42),Z2663,Z3896⟩,⟨Z903,(R u101 Z1932 101),(R u57 Z2925 57),Z4018⟩⟩,⟨⟨Z149,(R u57 Z1251 57),(R (R Z2299 u41 41) u173 173),Z3384⟩,⟨(R (R Z559 u67 67) u73 73),Z1516,Z2485,Z3666⟩,⟨Z781,Z1774,(R Z2695 u124 124),Z3922⟩,⟨Z990,(R u37 Z1973 37),(R u121 Z3039 121),Z4048⟩⟩,⟨⟨Z187,(R (R Z1338 u82 82) u89 89),(R u42 Z2347 42),Z3488⟩,⟨Z612,Z1556,(R Z2588 u113 113),Z3753⟩,⟨Z798,Z1825,Z2793,Z3946⟩,⟨(R u21 Z1044 21),Z2031,(R (R (R Z3180 u58 58) u64 64) u190 190),Z4104⟩⟩,⟨⟨Z370,Z1425,Z2395,Z3525⟩,⟨Z677,Z1609,(R (R Z2642 u83 83) u113 113),Z3817⟩,⟨Z815,(R u37 Z1873 37),Z2859,Z3973⟩,⟨(R u21 Z1140 21),Z2057,(R u127 Z3260 127),Z4146⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1201,Z2254,Z3323⟩,⟨(R u42 Z477 42),Z1500,Z2437,Z3635⟩,⟨Z744,(R u42 Z1729 42),(R u60 Z2667 60),Z3901⟩,⟨Z941,(R u101 Z1937 101),(R u121 Z2931 121),Z4026⟩⟩,⟨⟨Z155,Z1293,(R u101 Z2320 101),Z3413⟩,⟨(R (R (R (R Z588 u11 11) u28 28) u44 44) u140 140),Z1520,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3690⟩,⟨Z785,(R Z1787 u33 33),Z2764,Z3928⟩,⟨(R (R Z1011 u28 28) u148 148),(R u101 Z1996 101),(R u57 Z3111 57),Z4056⟩⟩,⟨⟨(R Z272 u5 5),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2359,Z3495⟩,⟨Z617,Z1565,(R (R Z2592 u82 82) u113 113),Z3757⟩,⟨Z803,(R (R Z1843 u44 44) u164 164),(R (R Z2804 u86 86) u117 117),Z3953⟩,⟨(R u21 Z1077 21),Z2035,Z3193,Z4110⟩⟩,⟨⟨(R Z377 u136 136),Z1432,Z2409,Z3551⟩,⟨Z687,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2647,Z3822⟩,⟨Z819,(R u101 Z1889 101),(R Z2882 u184 184),(R u81 Z3982 81)⟩,⟨(R u21 Z1145 21),(R (R (R (R u42 (R Z2138 u41 41) 42) u44 44) u58 58) u170 170),(R u127 Z3292 127),(R u21 Z1145 21)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1226,(R (R Z2270 u106 106) u124 124),Z3351⟩,⟨Z497,Z1506,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3642⟩,⟨Z764,Z1750,Z2677,Z3908⟩,⟨Z945,(R u101 Z1941 101),(R u121 Z2940 121),Z4034⟩⟩,⟨⟨Z160,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2333,Z3420⟩,⟨Z592,Z1538,Z2551,Z3696⟩,⟨Z790,Z1799,Z2768,Z3933⟩,⟨Z1033,Z2009,(R u127 (R u121 Z3132 121) 127),Z4063⟩⟩,⟨⟨Z317,(R (R Z1388 u83 83) u89 89),Z2375,Z3503⟩,⟨(R Z640 u5 5),(R Z1578 u63 63),Z2610,Z3773⟩,⟨Z807,Z1861,(R (R Z2827 u53 53) u63 63),(R u81 Z3962 81)⟩,⟨(R u21 Z1082 21),Z2048,Z3206,Z4126⟩⟩,⟨⟨(R u1 Z411 1),(R Z1444 u124 124),(R u127 Z2414 127),Z3560⟩,⟨(R Z695 u142 142),Z1650,(R u60 Z2655 60),Z3854⟩,⟨Z823,Z1905,Z2896,(R u81 Z3994 81)⟩,⟨Z1188,Z2170,(R u127 Z3299 127),Z1188⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u57 Z1239 57),Z2276,Z3359⟩,⟨Z544,Z1512,Z2463,Z3651⟩,⟨Z776,Z1765,Z2685,Z3916⟩,⟨(R Z957 u17 17),(R u37 Z1961 37),(R u121 Z2981 121),Z4041⟩⟩,⟨⟨Z164,Z1333,(R u42 Z2341 42),Z3469⟩,⟨Z605,(R (R Z1548 u86 86) u93 93),(R (R Z2563 u58 58) u178 178),Z3747⟩,⟨Z794,(R (R Z1817 u67 67) u97 97),(R Z2777 u53 53),(R u81 Z3942 81)⟩,⟨(R (R Z1038 u82 82) u83 83),Z2025,Z3166,Z4071⟩⟩,⟨⟨(R (R (R Z349 u67 67) u69 69) u87 87),(R (R Z1393 u83 83) u89 89),Z2386,Z3519⟩,⟨(R (R (R Z665 u69 69) u73 73) u93 93),(R u127 Z1589 127),(R (R Z2618 u59 59) u179 179),Z3810⟩,⟨Z811,Z1867,Z2838,Z3966⟩,⟨(R u21 Z1130 21),Z2053,Z3210,Z4134⟩⟩,⟨⟨(R u42 Z463 42),(R u21 Z1452 21),(R u127 Z2418 127),Z3602⟩,⟨Z718,Z1656,Z2659,Z3870⟩,⟨Z897,(R u37 Z1910 37),Z2909,(R u81 Z4004 81)⟩,⟨Z1192,Z2200,Z3306,Z1192⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1197,Z2220,Z3319⟩,⟨Z473,(R u21 Z1462 21),(R u127 Z2427 127),Z3612⟩,⟨Z728,Z1724,(R u60 Z2664 60),Z3897⟩,⟨(R Z904 u17 17),(R u101 Z1933 101),(R u57 Z2927 57),Z4019⟩⟩,⟨⟨Z150,(R u57 Z1254 57),(R u101 Z2304 101),Z3385⟩,⟨(R (R Z560 u67 67) u73 73),Z1517,Z2486,Z3668⟩,⟨Z782,Z1775,(R Z2698 u124 124),Z3923⟩,⟨Z992,(R u101 Z1985 101),(R u121 Z3040 121),Z4050⟩⟩,⟨⟨(R (R Z188 u66 66) u67 67),(R (R Z1339 u82 82) u89 89),(R u42 Z2348 42),Z3489⟩,⟨Z613,Z1558,(R (R Z2589 u82 82) u113 113),Z3754⟩,⟨Z799,Z1831,Z2796,Z3949⟩,⟨(R u21 Z1046 21),Z2032,(R (R (R Z3181 u58 58) u64 64) u190 190),Z4105⟩⟩,⟨⟨Z373,Z1426,Z2400,Z3545⟩,⟨Z681,Z1614,(R (R Z2643 u83 83) u113 113),Z3818⟩,⟨Z816,(R u37 Z1875 37),Z2875,Z3974⟩,⟨(R u21 Z1141 21),Z2060,(R u127 Z3261 127),Z4150⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1202,Z2256,Z3325⟩,⟨(R u42 Z478 42),Z1501,Z2439,Z3637⟩,⟨(R (R Z745 u11 11) u143 143),(R u42 Z1730 42),Z2670,Z3902⟩,⟨Z942,(R u101 Z1938 101),(R u121 Z2933 121),Z4027⟩⟩,⟨⟨Z156,Z1294,Z2325,Z3415⟩,⟨(R (R (R (R Z589 u11 11) u28 28) u44 44) u140 140),Z1521,Z2541,Z3691⟩,⟨Z787,(R Z1788 u33 33),Z2765,Z3930⟩,⟨(R (R Z1013 u28 28) u148 148),(R u101 Z1997 101),(R u57 Z3112 57),Z4057⟩⟩,⟨⟨Z288,(R (R (R (R Z1364 u11 11) u28 28) u59 59) u155 155),Z2369,Z3496⟩,⟨Z619,Z1570,Z2594,Z3765⟩,⟨Z804,(R (R Z1844 u44 44) u164 164),Z2806,Z3954⟩,⟨(R u21 Z1078 21),Z2042,Z3199,Z4112⟩⟩,⟨⟨Z403,Z1434,(R u127 Z2411 127),Z3553⟩,⟨Z688,(R (R (R Z1629 u28 28) u64 64) u160 160),(R u60 Z2649 60),Z3823⟩,⟨Z820,(R u101 Z1891 101),(R (R Z2884 u64 64) u184 184),(R u81 Z3984 81)⟩,⟨(R Z1154 u151 151),(R (R (R (R u42 (R Z2140 u41 41) 42) u44 44) u58 58) u170 170),(R u127 Z3293 127),(R Z1154 u151 151)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1227,(R (R Z2272 u106 106) u124 124),Z3352⟩,⟨(R (R (R Z507 u66 66) u73 73) u106 106),Z1507,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3644⟩,⟨Z772,(R (R (R Z1760 u66 66) u97 97) u106 106),Z2679,Z3909⟩,⟨Z946,Z1958,(R u121 (R (R Z2945 u89 89) u113 113) 121),Z4035⟩⟩,⟨⟨Z161,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u42 Z2335 42),Z3441⟩,⟨Z594,Z1539,Z2557,Z3742⟩,⟨Z791,Z1808,Z2770,Z3936⟩,⟨Z1035,Z2011,(R u121 Z3137 121),Z4067⟩⟩,⟨⟨(R Z323 u5 5),(R (R Z1389 u83 83) u89 89),(R Z2380 u106 106),Z3505⟩,⟨(R Z642 u5 5),(R Z1579 u63 63),Z2613,Z3774⟩,⟨Z808,Z1862,(R (R Z2830 u53 53) u63 63),Z3963⟩,⟨(R u21 Z1083 21),Z2049,Z3207,Z4129⟩⟩,⟨⟨(R u1 Z414 1),(R Z1445 u124 124),Z2415,Z3598⟩,⟨Z700,Z1653,(R u60 Z2656 60),Z3866⟩,⟨Z824,(R u37 Z1906 37),Z2897,(R u81 Z3998 81)⟩,⟨Z1189,(R (R (R (R Z2191 u41 41) u44 44) u59 59) u171 171),(R u127 Z3300 127),Z1189⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u57 Z1242 57),(R u37 Z2278 37),Z3372⟩,⟨Z545,Z1513,Z2482,Z3661⟩,⟨Z777,Z1770,Z2686,Z3918⟩,⟨(R Z959 u17 17),(R u37 Z1969 37),(R u127 (R u121 Z3036 121) 127),Z4042⟩⟩,⟨⟨Z184,(R (R Z1335 u82 82) u89 89),(R u42 Z2342 42),Z3470⟩,⟨Z606,(R (R Z1550 u86 86) u93 93),(R (R Z2565 u58 58) u178 178),Z3749⟩,⟨Z795,Z1818,(R Z2778 u53 53),Z3943⟩,⟨(R (R Z1039 u82 82) u83 83),Z2028,Z3168,Z4072⟩⟩,⟨⟨(R (R (R Z352 u67 67) u69 69) u87 87),Z1421,Z2387,Z3521⟩,⟨(R (R (R Z669 u69 69) u73 73) u93 93),(R u127 Z1598 127),(R (R Z2619 u59 59) u179 179),Z3811⟩,⟨Z812,Z1868,(R u127 Z2840 127),Z3969⟩,⟨(R u21 Z1131 21),Z2054,(R u127 Z3257 127),Z4137⟩⟩,⟨⟨(R u42 Z466 42),(R u21 Z1455 21),(R u127 Z2420 127),Z3604⟩,⟨Z721,Z1657,Z2660,Z3871⟩,⟨Z898,(R u37 Z1911 37),Z2910,(R u81 Z4010 81)⟩,⟨Z1193,Z2209,Z3310,Z1193⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1199,Z2221,Z3321⟩,⟨(R u42 Z474 42),(R u21 Z1464 21),Z2430,Z3613⟩,⟨Z733,(R u42 Z1726 42),(R u60 Z2665 60),(R u81 Z3899 81)⟩,⟨(R Z906 u17 17),(R u101 Z1934 101),(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u185 185),Z4022⟩⟩,⟨⟨Z151,(R Z1256 u17 17),(R u101 Z2310 101),Z3390⟩,⟨Z565,Z1518,Z2487,Z3670⟩,⟨Z783,Z1782,(R Z2699 u124 124),Z3924⟩,⟨Z995,(R u101 Z1987 101),(R u121 Z3041 121),Z4053⟩⟩,⟨⟨(R (R Z189 u66 66) u67 67),Z1341,Z2353,Z3491⟩,⟨Z614,Z1559,(R (R Z2590 u82 82) u113 113),Z3755⟩,⟨Z800,(R (R Z1839 u44 44) u164 164),(R (R Z2802 u86 86) u117 117),Z3951⟩,⟨(R u21 Z1050 21),Z2033,(R (R Z3183 u58 58) u190 190),Z4106⟩⟩,⟨⟨(R Z375 u136 136),Z1428,(R Z2406 u63 63),Z3546⟩,⟨Z683,Z1620,(R (R Z2644 u83 83) u113 113),Z3820⟩,⟨Z817,(R u37 Z1879 37),(R (R Z2880 u64 64) u184 184),Z3977⟩,⟨(R u21 Z1142 21),(R u121 Z2102 121),(R u127 Z3262 127),Z4152⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1206,Z2258,Z3327⟩,⟨(R u42 Z479 42),Z1503,Z2444,Z3639⟩,⟨(R (R Z749 u11 11) u143 143),(R u42 Z1732 42),Z2674,Z3903⟩,⟨Z943,(R u101 Z1939 101),(R u121 Z2935 121),Z4030⟩⟩,⟨⟨Z158,Z1296,Z2329,Z3417⟩,⟨(R (R (R (R Z590 u11 11) u28 28) u44 44) u140 140),Z1524,Z2547,Z3692⟩,⟨Z788,(R Z1791 u33 33),Z2766,Z3931⟩,⟨(R (R Z1014 u28 28) u148 148),(R u101 Z1998 101),(R u57 Z3124 57),Z4058⟩⟩,⟨⟨(R (R (R Z296 u66 66) u69 69) u86 86),(R (R (R (R Z1365 u11 11) u28 28) u59 59) u155 155),Z2370,Z3500⟩,⟨Z621,(R Z1576 u63 63),Z2604,Z3767⟩,⟨Z805,Z1845,Z2812,Z3957⟩,⟨(R u21 Z1080 21),Z2043,Z3204,Z4124⟩⟩,⟨⟨Z404,Z1437,Z2412,Z3557⟩,⟨Z690,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2651,Z3824⟩,⟨Z821,(R u101 Z1895 101),(R (R Z2885 u64 64) u184 184),(R u81 Z3986 81)⟩,⟨Z1182,(R (R (R (R u42 (R Z2141 u41 41) 42) u44 44) u58 58) u170 170),(R u127 Z3294 127),Z1182⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1228,(R (R Z2273 u106 106) u124 124),Z3353⟩,⟨(R (R (R Z509 u66 66) u73 73) u106 106),Z1510,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3645⟩,⟨Z773,(R (R (R Z1762 u66 66) u97 97) u106 106),Z2680,Z3910⟩,⟨Z954,(R u37 Z1959 37),(R u121 Z2977 121),Z4038⟩⟩,⟨⟨Z162,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u42 Z2336 42),Z3443⟩,⟨Z595,Z1542,Z2560,Z3745⟩,⟨Z792,(R (R Z1813 u67 67) u97 97),Z2771,Z3938⟩,⟨(R (R Z1036 u82 82) u83 83),Z2016,(R u127 (R u121 Z3143 121) 127),Z4069⟩⟩,⟨⟨(R Z326 u5 5),(R Z1390 u89 89),Z2382,Z3506⟩,⟨(R Z643 u5 5),Z1585,(R (R Z2615 u59 59) u179 179),Z3795⟩,⟨Z809,Z1865,(R (R Z2832 u53 53) u63 63),Z3964⟩,⟨(R u21 Z1084 21),Z2051,Z3208,Z4131⟩⟩,⟨⟨(R (R (R Z429 u11 11) u41 41) u137 137),(R Z1446 u124 124),(R u127 Z2416 127),Z3599⟩,⟨Z703,Z1654,Z2657,Z3867⟩,⟨Z894,(R u37 Z1907 37),Z2901,(R u81 Z4000 81)⟩,⟨Z1190,(R (R (R (R (R Z2193 u11 11) u41 41) u44 44) u59 59) u171 171),Z3304,Z1190⟩⟩⟩,⟨⟨⟨Z141,(R u57 Z1245 57),(R u37 Z2284 37),Z3375⟩,⟨Z548,Z1514,Z2483,Z3663⟩,⟨Z778,Z1771,Z2689,Z3919⟩,⟨(R Z962 u17 17),(R u37 Z1970 37),(R u127 (R u121 Z3037 121) 127),Z4043⟩⟩,⟨⟨Z185,(R (R Z1336 u82 82) u89 89),Z2343,Z3471⟩,⟨Z607,Z1553,(R (R Z2567 u58 58) u178 178),Z3750⟩,⟨Z796,Z1819,Z2790,Z3944⟩,⟨(R Z1040 u83 83),Z2029,Z3178,Z4075⟩⟩,⟨⟨Z353,Z1422,Z2389,Z3522⟩,⟨(R (R (R Z670 u69 69) u73 73) u93 93),(R (R Z1600 u87 87) u93 93),Z2626,Z3813⟩,⟨Z813,Z1869,(R u127 Z2849 127),Z3971⟩,⟨(R u21 Z1132 21),Z2055,(R u127 Z3258 127),Z4139⟩⟩,⟨⟨(R u42 Z469 42),(R u21 Z1456 21),(R u127 Z2424 127),Z3608⟩,⟨Z723,Z1658,(R u60 Z2661 60),Z3872⟩,⟨Z899,(R u37 Z1912 37),Z2911,(R u81 Z4014 81)⟩,⟨Z1194,Z2217,(R Z3316 u124 124),Z1194⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
