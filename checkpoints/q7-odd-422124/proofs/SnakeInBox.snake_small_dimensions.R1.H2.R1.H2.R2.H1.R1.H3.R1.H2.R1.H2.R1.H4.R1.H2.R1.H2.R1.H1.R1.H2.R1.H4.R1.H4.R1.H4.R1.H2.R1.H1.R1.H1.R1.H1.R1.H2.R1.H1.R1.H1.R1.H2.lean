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
private def s1884193 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 126454441230366) (lf 57349) (lf 57349)) (lf 468396903785332744) (lf 15906480269) (lf 9445818464106941382832)) (node (node (lf 44533509529617) (lf 138553766936676) (lf 44533509529617) (lf 44533509529617)) (lf 3959873587) (lf 123709622395033) (lf 3187075)) (node (lf 972878684850651272) (lf 68723839311917) (lf 53332690051153) (lf 3260721)) (node (lf 35736342732825) (lf 15302459589) (lf 7584161865) (lf 3162479))) (node (node (node (lf 319495) (lf 105564391079976) (lf 319495) (lf 319495)) (lf 3288703013) (lf 13893165199) (lf 2023639)) (node (lf 1677893651) (lf 134153036538004) (lf 9224371956933029675162) (lf 3293453)) (node (lf 15944730714125) (lf 1564735) (lf 6913040483) (lf 3309887)) (node (lf 88521357631633) (lf 127008023109831) (lf 1080992018976014504) (lf 1179664))) (node (node (node (lf 79791760533807327459983364) (lf 105565330604086) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 7449468967) (lf 101553901350691461298487312) (lf 68726792364093)) (node (lf 3691192339) (lf 106115288719513) (lf 139103322218701) (lf 3162395)) (node (lf 1302559) (lf 12819292319) (lf 134155989721284) (lf 3244363)) (node (lf 123705863905425) (lf 119311039013001) (lf 139104127590605) (lf 98966247473176))) (node (node (node (lf 13691486349) (lf 123158724870216) (lf 13691486349) (lf 13691486349)) (lf 62126769446957) (lf 753732) (lf 1153058960070918334)) (node (lf 10256777031044749737990) (lf 4228341787) (lf 123710025195735) (lf 3326245)) (node (lf 999887088878043278) (lf 141300197630113) (lf 1108016365787996358) (lf 3162463)) (node (lf 56628003282983) (lf 5436448837) (lf 1974385) (lf 109961632350236)))) (node (node (node (node (lf 1409359877) (lf 1474612) (lf 1409359877) (lf 1409359877)) (lf 128105521225897) (lf 7449747535) (lf 8188084274)) (node (lf 2951695242168969052172) (lf 33538661834773) (lf 123159866572952) (lf 3260675)) (node (lf 32437673631771) (lf 68723570810909) (lf 53332622934096) (lf 3277107)) (node (lf 53330676293661) (lf 56630151028807) (lf 132506789404901) (lf 3309935))) (node (node (node (lf 40133315338247) (lf 126455112319016) (lf 40133315338247) (lf 40133315338247)) (lf 4094009381) (lf 1712209) (lf 16577650871)) (node (lf 29138736029701) (lf 3691405351) (lf 6241869853) (lf 3293455)) (node (lf 51129505521685) (lf 35738356211743) (lf 59930162520101) (lf 3195205)) (node (lf 106113677910169) (lf 1646665) (lf 62129722662957) (lf 105562780467216))) (node (node (node (lf 110511187435657) (lf 125356540198966) (lf 110511187435657) (lf 110511187435657)) (lf 4058562945784431820814) (lf 123709085556937) (lf 563017030879117372)) (node (lf 5838725145) (lf 101716973658265) (lf 1008927827197264028) (lf 3326235)) (node (lf 4228128799) (lf 35738356260897) (lf 61029808365607) (lf 3178833)) (node (lf 29140078370853) (lf 8560262138234951729288) (lf 1957999) (lf 117657945423896))) (node (node (node (lf 9961593105864873598982) (lf 138551887888456) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 62126769446929) (lf 1761367) (lf 17249050865)) (node (lf 1677893641) (lf 4501284810151336230938) (lf 15101321431) (lf 3260711)) (node (lf 1318945) (lf 9445602264933327044768) (lf 57731273498665) (lf 3318163)) (node (lf 56628540203047) (lf 7315497029) (lf 508967238281003056) (lf 126454307012636)))) (node (node (node (node (lf 4630618117) (lf 1753174) (lf 4630618117) (lf 4630618117)) (lf 127555161366664) (lf 5302181903) (lf 2056439)) (node (lf 7674638256168252850316) (lf 32988906012692) (lf 6241869851) (lf 3350935)) (node (lf 10404369013426366930962) (lf 95509714816837451367415836) (lf 53332488618016) (lf 3244349)) (node (lf 53330676293649) (lf 56630687948871) (lf 132506789404841) (lf 3187075))) (node (node (node (lf 13745036271621) (lf 105565196386356) (lf 13745036271621) (lf 13745036271621)) (lf 7315365933) (lf 62128917192781) (lf 8255135803)) (node (lf 3557007381) (lf 135252682408119) (lf 68725987057741) (lf 3277077)) (node (lf 2213753419977885646860) (lf 11732417495893935570990) (lf 486445941139456068) (lf 3342661)) (node (lf 123708011454623) (lf 44535120437257) (lf 68726792429613) (lf 125353990062096))) (node (node (node (lf 109961364504713) (lf 109964048269376) (lf 109961364504713) (lf 109961364504713)) (lf 62125695688745) (lf 132506252353737) (lf 9445872513900345131196)) (node (lf 3691241491) (lf 833265998702641304) (lf 53332690034719) (lf 3277089)) (node (lf 4228112411) (lf 35738289143856) (lf 495453140528414758) (lf 3293521)) (node (lf 55528088969221) (lf 745549) (lf 1648379043718676526) (lf 131951596797976))) (node (node (node (lf 1187857) (lf 131955757547606) (lf 1187857) (lf 1187857)) (lf 132504104607913) (lf 999917878962176198) (lf 17248952513)) (node (lf 101715631349909) (lf 68723839311931) (lf 15101321375) (lf 3195179)) (node (lf 53328528793629) (lf 55530505183301) (lf 7047274537) (lf 3309923)) (node (lf 10847144912192706764806) (lf 14027432133) (lf 508966138500743216) (lf 92369580261406)))) (node (node (node (node (lf 2508919334607006007301) (lf 1966192) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 385069) (lf 14027448519) (lf 16980549861)) (node (lf 3422724115) (lf 103366442524820) (lf 549490837760466970) (lf 3326217)) (node (lf 14631010459) (lf 139101174472861) (lf 9445746397716005191840) (lf 3162431)) (node (lf 87046201075363972919820304) (lf 12027736550504451858438) (lf 128108474212521) (lf 3342715))) (node (node (node (lf 40133852274697) (lf 125356405981236) (lf 40133852274697) (lf 40133852274697)) (lf 3288719375) (lf 62128917192721) (lf 2056411)) (node (lf 10470228117) (lf 106115288719541) (lf 105181121531399715726917660) (lf 3227927)) (node (lf 121506572230805) (lf 11732412989545260630046) (lf 130307766132933) (lf 3293511)) (node (lf 106113677893777) (lf 468418346611146760) (lf 13429788191944442740780) (lf 85772107743256))) (node (node (node (lf 9887797121270329483268) (lf 126456722931776) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 35737416605737) (lf 8855378520966094717072) (lf 9445872510601273245884)) (node (lf 5838725127) (lf 4094124083) (lf 52232909938719) (lf 3195173)) (node (lf 3468267126628559306766) (lf 106115691421881) (lf 1108016365787996358) (lf 3244381)) (node (lf 10773348923201055662084) (lf 1794253) (lf 132507192058063) (lf 92369446043676))) (node (node (node (lf 18143082815497) (lf 131956428636256) (lf 18143082815497) (lf 18143082815497)) (lf 131954281685136) (lf 1108007568553951430) (lf 141304224555201)) (node (lf 119309428007049) (lf 35738221977645) (lf 14967038159) (lf 3326251)) (node (lf 35736342749201) (lf 6778560517) (lf 62129454227497) (lf 3244397)) (node (lf 22542605918217) (lf 15906480325) (lf 132507057856721) (lf 109961766567966))))) (node (node (node (node (node (lf 155653) (lf 131951999451166) (lf 155653) (lf 155653)) (lf 468400752277372936) (lf 1695823) (lf 1007715)) (node (node (lf 1771031555610981269512) (lf 131956831289446) (lf 1771031555610981269512) (lf 1771031555610981269512)) (lf 11289668611578937106450) (lf 123159866687688) (lf 3195139)) (node (lf 972878685320454280) (lf 68723839311901) (lf 53332690051105) (lf 3309873)) (node (lf 53328528777241) (lf 15302492357) (lf 7584161833) (lf 3211631))) (node (node (node (lf 581639) (lf 109962437656616) (lf 581639) (lf 581639)) (lf 4094042157) (lf 16040845519) (lf 2023607)) (node (lf 1946329107) (lf 1499191) (lf 1810525) (lf 3326221)) (node (lf 33537051025429) (lf 35738356244535) (lf 194620404039779) (lf 3326271)) (node (lf 106113677910173) (lf 117661570236615) (lf 1941613) (lf 92368640737296))) (node (node (node (lf 79791760605864921497911300) (lf 109963377180726) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 4228243471) (lf 123709085573321) (lf 68727664902236)) (node (lf 5838675987) (lf 101717107875993) (lf 123709890863261) (lf 3195163)) (node (lf 2214846491) (lf 105565935550622) (lf 134156258156740) (lf 3260747)) (node (lf 123708011454617) (lf 8560262142083443769540) (lf 131957302001868) (lf 100065759117336))) (node (node (node (lf 25840603766799) (lf 125357748158536) (lf 25840603766799) (lf 25840603766799)) (lf 35737416572945) (lf 753684) (lf 1153058959534047422)) (node (lf 10256777044239291924486) (lf 8254906427) (lf 15101321435) (lf 3162407)) (node (lf 999903581619609754) (lf 7121298999747529801888) (lf 135255904018630) (lf 3211615)) (node (lf 30239321546759) (lf 6241787981) (lf 62129856946225) (lf 117658213859356)))) (node (node (node (node (lf 2483101701) (lf 1490998) (lf 2483101701) (lf 2483101701)) (lf 128105521160329) (lf 5436465167) (lf 2023669)) (node (lf 2951695242168969035784) (lf 29140480991253) (lf 1794139) (lf 3293443)) (node (lf 50029859676187) (lf 68723570745373) (lf 436900847076114464) (lf 3309875)) (node (lf 35736342700049) (lf 56630687899719) (lf 128108608659657) (lf 3342703))) (node (node (node (lf 22541666164743) (lf 131952670539816) (lf 22541666164743) (lf 22541666164743)) (lf 3020201997) (lf 53331750412361) (lf 2056315)) (node (lf 1677893637) (lf 4228309031) (lf 6510321741) (lf 3326223)) (node (lf 33537050976269) (lf 35738356146207) (lf 55531981545509) (lf 3227973)) (node (lf 123705863954585) (lf 44535120453701) (lf 68727060930637) (lf 109960827043856))) (node (node (node (lf 110512261177481) (lf 126456051843126) (lf 110512261177481) (lf 110512261177481)) (lf 1450033) (lf 132506252353741) (lf 68726725247036)) (node (lf 3691192327) (lf 106115288604825) (lf 1135028616763637916) (lf 3178785)) (node (lf 6375612447) (lf 35738356162593) (lf 56631493189671) (lf 3211601)) (node (lf 55528357437477) (lf 8560262142083443769480) (lf 62129856897103) (lf 123155503644696))) (node (node (node (lf 113810124972175) (lf 123159664394326) (lf 113810124972175) (lf 113810124972175)) (lf 91882494582086001678942224) (lf 6376054855) (lf 17249050849)) (node (lf 2214797321) (lf 1548349) (lf 123710025162911) (lf 3309863)) (node (lf 18144022470681) (lf 9445602263833815416992) (lf 7584161895) (lf 3342687)) (node (lf 56628540137479) (lf 5167947789) (lf 4169459615997977296944) (lf 131951865233436)))) (node (node (node (node (lf 2483200005) (lf 1835104) (lf 2483200005) (lf 2483200005)) (lf 127555698237576) (lf 7449862223) (lf 2023635)) (node (lf 7674638256168252850312) (lf 29140413874196) (lf 8255168603) (lf 3178761)) (node (lf 10404369013426501148690) (lf 95509714830349899516968988) (lf 123710025212113) (lf 3277117)) (node (lf 87045020344130017658339344) (lf 56630687883271) (lf 128108608430249) (lf 3219847))) (node (node (node (lf 22541666164741) (lf 109963242962996) (lf 22541666164741) (lf 22541666164741)) (lf 3984766962290204639244) (lf 62128917192777) (lf 1702428837122097210)) (node (lf 3556941829) (lf 135252682408119) (lf 8389369933) (lf 3293461)) (node (lf 3394471143134332141580) (lf 11732417495893935570974) (lf 486445941139456036) (lf 3162439)) (node (lf 88521223381137) (lf 468418346611163204) (lf 13429788193594314358860) (lf 126453501706256))) (node (node (node (lf 109962438312073) (lf 117660629778496) (lf 109962438312073) (lf 109962438312073)) (lf 35737416622097) (lf 123709085524113) (lf 9445872513900345000124)) (node (lf 5838725139) (lf 864792845495894168) (lf 53332690001999) (lf 3293473)) (node (lf 4228112399) (lf 35738289143840) (lf 468430992672604198) (lf 3342673)) (node (lf 55528894341157) (lf 745551) (lf 1648379043718479918) (lf 138548666662936))) (node (node (node (lf 9346855575561) (lf 138552827412566) (lf 9346855575561) (lf 9346855575561)) (lf 132503030800529) (lf 1108007568621101266) (lf 17248821441)) (node (lf 101715094446217) (lf 33539064504349) (lf 14967070935) (lf 3244331)) (node (lf 18144022437905) (lf 6778593349) (lf 57731273269289) (lf 3342691)) (node (lf 10847144912193109417990) (lf 14832771277) (lf 132507192107217) (lf 98966650126366)))) (node (node (node (node (lf 73735) (lf 2064508) (lf 73735) (lf 73735)) (lf 483373) (lf 14966989007) (lf 16980549813)) (node (lf 221203) (lf 134153036562613) (lf 14832853203) (lf 3178765)) (node (lf 14631026843) (lf 139100905971869) (lf 9445746397716005126304) (lf 3211583)) (node (lf 87046201075363972919787536) (lf 12027736550504854511622) (lf 132506789159081) (lf 83572547584016))) (node (node (node (lf 40134926016521) (lf 126455917625396) (lf 40134926016521) (lf 40134926016521)) (lf 7449485359) (lf 101553901350691461298487368) (lf 2072701)) (node (lf 12080840853) (lf 101717107974313) (lf 139103322218715) (lf 3277079)) (node (lf 6936696433977169445004) (lf 106115691372703) (lf 1099008067021611204) (lf 3342663)) (node (lf 123705863938193) (lf 114912455614661) (lf 139104396091621) (lf 86871619387416))) (node (node (node (lf 9887797121271134789636) (lf 131954281152576) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 26941055115281) (lf 14698602707) (lf 16040845503)) (node (lf 5838921759) (lf 4094124059) (lf 52232641437727) (lf 3227941)) (node (lf 105014032031887) (lf 106115691389105) (lf 135255904026855) (lf 3277149)) (node (lf 10773348927599370608644) (lf 1794255) (lf 16175194319) (lf 98966515908636))) (node (node (node (lf 44533509398541) (lf 138553498501216) (lf 44533509398541) (lf 44533509398541)) (lf 3691421747) (lf 123709622509769) (lf 141303419248833)) (node (lf 828750302635262088) (lf 35738221977629) (lf 122609976598687) (lf 3178801)) (node (lf 53328528793617) (lf 11953940561512800755716) (lf 7047258185) (lf 3260781)) (node (lf 26940786663433) (lf 13758931085) (lf 132507057660081) (lf 117658348077086))))) (node (node (node (node (node (lf 155655) (lf 138549069316126) (lf 155655) (lf 155655)) (lf 468400752277356552) (lf 5436465223) (lf 1007667)) (node (node (lf 2951623176328392572936) (lf 138553901154406) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 1482805) (lf 123159866687640) (lf 3227907)) (node (lf 7969822190145161560200) (lf 33538661785629) (lf 53332689952801) (lf 3162419)) (node (lf 35736342732817) (lf 1630279) (lf 62129453998121) (lf 3244399))) (node (node (node (lf 4765048839) (lf 123156577386536) (lf 4765048839) (lf 4765048839)) (lf 3288702989) (lf 16040714383) (lf 16577781975)) (node (lf 3556941843) (lf 34638307680295) (lf 6510321755) (lf 3211535)) (node (lf 51129237069845) (lf 35738356244511) (lf 1876069) (lf 3350935)) (node (lf 123705863954589) (lf 126457663258823) (lf 68727060930661) (lf 98965710602256))) (node (node (node (lf 79791760605869319544422404) (lf 117659958689846) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 7449600047) (lf 132505178595529) (lf 68727664902204)) (node (lf 2080579591) (lf 106115288703145) (lf 139103322218653) (lf 3244315)) (node (lf 34636831121435) (lf 1581121) (lf 1892455) (lf 3293515)) (node (lf 123708011454609) (lf 7969930299079227113608) (lf 138554573168844) (lf 105563317338136))) (node (node (node (lf 9961448981879765196806) (lf 126457259802696) (lf 9961448981879765196806) (lf 9961448981879765196806)) (lf 62126769446953) (lf 557076) (lf 1153056760510791870)) (node (lf 1253401) (lf 3959840795) (lf 123710025195679) (lf 3211559)) (node (lf 999903581619609742) (lf 9445602264933595545760) (lf 1908841) (lf 3277151)) (node (lf 56628540153895) (lf 7315529805) (lf 62129722499121) (lf 123155772080156)))) (node (node (node (node (lf 4630585349) (lf 1572928) (lf 4630585349) (lf 4630585349)) (lf 101166882300040) (lf 6375989319) (lf 2056437)) (node (lf 114910844559503) (lf 33538661720085) (lf 6376104027) (lf 3318163)) (node (lf 50031738740763) (lf 95507501207548606221221916) (lf 53332622934048) (lf 3178813)) (node (lf 53328528744465) (lf 47833655336967) (lf 128108608659625) (lf 3252619))) (node (node (node (lf 40133852209159) (lf 138549740404776) (lf 40133852209159) (lf 40133852209159)) (lf 7315234853) (lf 62128917192783) (lf 8389615707)) (node (lf 3556974613) (lf 34088551858214) (lf 8389402717) (lf 3178773)) (node (lf 51129237020685) (lf 34638576148511) (lf 57731139018789) (lf 3260741)) (node (lf 106113677910161) (lf 40136939708425) (lf 68727060930605) (lf 117657408552976))) (node (node (node (lf 110512261243017) (lf 131953610063926) (lf 110512261243017) (lf 110512261243017)) (lf 35737416622121) (lf 123709085556881) (lf 139104127525053)) (node (lf 5838675975) (lf 864792845495992488) (lf 1826911) (lf 3211553)) (node (lf 52231030448159) (lf 35738221944865) (lf 61029808136231) (lf 3244369)) (node (lf 29139809902597) (lf 8560262142083443753096) (lf 62129856897071) (lf 125354526933016))) (node (node (node (lf 13825605775) (lf 125358687682646) (lf 13825605775) (lf 13825605775)) (lf 91882494649641645491191824) (lf 6308945990) (lf 17249050817)) (node (lf 18143619751945) (lf 35738222026805) (lf 15101321423) (lf 3326247)) (node (lf 18144022470673) (lf 1613893) (lf 62129454243913) (lf 3162467)) (node (lf 10846928735012546469894) (lf 7315628109) (lf 508967238280806448) (lf 138548935098396)))) (node (node (node (node (lf 4630683653) (lf 1867876) (lf 4630683653) (lf 4630683653)) (lf 1044936280432255112) (lf 6375989263) (lf 2056403)) (node (lf 7674638256168252833928) (lf 32988905898004) (lf 6376087579) (lf 3211529)) (node (lf 120407194837147) (lf 106115557138589) (lf 9445746397716005191888) (lf 3309885)) (node (lf 87046200935750735069642768) (lf 12027664488512367419398) (lf 132506789388489) (lf 3277179))) (node (node (node (lf 40133852209157) (lf 117659824472116) (lf 40133852209157) (lf 40133852209157)) (lf 3288719399) (lf 53331750363153) (lf 2072827)) (node (lf 83417800140907063963435012) (lf 16510288055) (lf 6241755165) (lf 3326229)) (node (lf 103914654638235) (lf 11732417495893935505438) (lf 468429893160960036) (lf 3211591)) (node (lf 106113677893785) (lf 468414498119122952) (lf 13429734148748914294828) (lf 131951059927056))) (node (node (node (lf 1155085) (lf 123158187999296) (lf 1155085) (lf 1155085)) (lf 62126769446959) (lf 132505178546321) (lf 9445872513899808129212)) (node (lf 5838921747) (lf 864792845361676440) (lf 53332690001951) (lf 3326241)) (node (lf 6375596047) (lf 35738289045536) (lf 495453140528185382) (lf 3178845)) (node (lf 55528894275589) (lf 181425459019852) (lf 1648378493358686254) (lf 86871887822876))) (node (node (node (lf 26939175854089) (lf 125359358771296) (lf 26939175854089) (lf 26939175854089)) (lf 132504104607889) (lf 1108004270019068102) (lf 141304224686305)) (node (lf 119307280490633) (lf 68723570860085) (lf 122610245099679) (lf 3260715)) (node (lf 35736342749209) (lf 4899512325) (lf 7584161893) (lf 3178861)) (node (lf 1384489) (lf 15906513101) (lf 132507192107185) (lf 100066161770526)))) (node (node (node (node (lf 2617319431) (lf 98967321215016) (lf 2617319431) (lf 2617319431)) (lf 483375) (lf 16040730831) (lf 16443547829)) (node (lf 417811) (lf 1098981675520925844) (lf 16846135515) (lf 3244301)) (node (lf 1286173) (lf 138551351550132) (lf 9445746397715736690848) (lf 3244351)) (node (lf 87046201075363972785569808) (lf 118211393167559) (lf 1080992019110461608) (lf 85771570872336))) (node (node (node (lf 40134926082057) (lf 131953475846196) (lf 40134926082057) (lf 40134926082057)) (lf 4228243495) (lf 101553310987325458780586000) (lf 68727732019293)) (node (lf 12080873621) (lf 101717107974297) (lf 123709890977949) (lf 3293463)) (node (lf 8117414157133615939724) (lf 12953575607) (lf 134156258181349) (lf 3162443)) (node (lf 123708011454621) (lf 128107132035271) (lf 132507057823949) (lf 1245208))) (node (node (node (lf 112710479126669) (lf 138551351017536) (lf 112710479126669) (lf 112710479126669)) (lf 62125695672361) (lf 14631485651) (lf 1153058960071049438)) (node (lf 5838921735) (lf 8254890043) (lf 12913153249393756454942) (lf 3260709)) (node (lf 122608365592731) (lf 106115691323553) (lf 130857454854342) (lf 3293533)) (node (lf 30239724216359) (lf 14631420108) (lf 16040911055) (lf 100066027552796))) (node (node (node (lf 26940249612297) (lf 126459138850916) (lf 26940249612297) (lf 26940249612297)) (lf 3959857203) (lf 123709622509721) (lf 1157563658807279808)) (node (lf 972865490711117960) (lf 68723839311925) (lf 14967038111) (lf 3211569)) (node (lf 53330676293663) (lf 125907840344261) (lf 7047258153) (lf 3309933)) (node (lf 26940786647049) (lf 15906611405) (lf 9445818464107210014928) (lf 123155906297886))))) (node (node (node (node (node (lf 141838207991812) (lf 1376296) (lf 141838207991812) (lf 141838207991812)) (lf 101716705222793) (lf 6376005711) (lf 811059)) (node (node (lf 2951695233922430500872) (lf 138554572243056) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 33538661834789) (lf 119311374549144) (lf 3252619)) (node (lf 1269787) (lf 68723570810925) (lf 53332555735073) (lf 3227955)) (node (lf 53328528777233) (lf 47834058006599) (lf 7047028777) (lf 3285391))) (node (node (node (lf 1122313) (lf 125355600674856) (lf 1122313) (lf 1122313)) (lf 7315267629) (lf 8781650092566125265038) (lf 16577781943)) (node (lf 1946361877) (lf 4228309043) (lf 8389369947) (lf 3244303)) (node (lf 33537319477269) (lf 35738356211759) (lf 59930162520133) (lf 3178821)) (node (lf 88521357598865) (lf 126458200178887) (lf 62129722662989) (lf 100065222246416))) (node (node (node (lf 92919001391241) (lf 123157516910646) (lf 92919001391241) (lf 92919001391241)) (lf 7449468943) (lf 132505178595473) (lf 68727664771132)) (node (lf 3691241497) (lf 106115288703129) (lf 139103053652125) (lf 3277083)) (node (lf 2214846479) (lf 35738356260913) (lf 61029808365639) (lf 3342667)) (node (lf 7084274890716363292816) (lf 8560226109437932765320) (lf 138554371768524) (lf 109961363914776))) (node (node (node (lf 9961593105863934074886) (lf 131954818023496) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 62125695639569) (lf 6174572564) (lf 1126035162746568894)) (node (lf 2214797333) (lf 8254873627) (lf 123710025162959) (lf 3227943)) (node (lf 999903581552459918) (lf 9445602264933595480224) (lf 7047274597) (lf 3293535)) (node (lf 56627600613383) (lf 6241755205) (lf 508967238281003088) (lf 125354795368476)))) (node (node (node (node (lf 1409392645) (lf 1638472) (lf 1409392645) (lf 1409392645)) (lf 127555698294953) (lf 7449731143) (lf 2007251)) (node (lf 6493974569610265067656) (lf 32988906012708) (lf 8255152219) (lf 3326211)) (node (lf 10404368998033204142098) (lf 95509714830349899919622172) (lf 53332622835744) (lf 3195197)) (node (lf 53330676293657) (lf 56629748359175) (lf 132506789404873) (lf 3162491))) (node (node (node (lf 40134925950983) (lf 100067638165556) (lf 40134925950983) (lf 40134925950983)) (lf 4094009357) (lf 53331750395977) (lf 8389615675)) (node (lf 1946329093) (lf 12752191671) (lf 6510321693) (lf 3227925)) (node (lf 51131384569877) (lf 34638307647519) (lf 59930162274341) (lf 3293509)) (node (lf 123705863954577) (lf 44535120453641) (lf 68726792429645) (lf 123154966773776))) (node (node (node (lf 92369178460297) (lf 138550679928886) (lf 92369178460297) (lf 92369178460297)) (lf 26941189333009) (lf 132505178579089) (lf 9445872513900345131228)) (node (lf 5838921753) (lf 864792845495992472) (lf 53332690034775) (lf 3244321)) (node (lf 2080595983) (lf 292768064666468384) (lf 495453140528414790) (lf 3260753)) (node (lf 55528894308389) (lf 647245) (lf 1648379043718676558) (lf 126454038577176))) (node (node (node (lf 13825720463) (lf 126458199326806) (lf 13825720463) (lf 13825720463)) (lf 106114751733905) (lf 9076798002144061571270) (lf 17248952545)) (node (lf 17593863929864) (lf 35738222026781) (lf 123710025097375) (lf 3162411)) (node (lf 35736342749213) (lf 5167980613) (lf 7047274569) (lf 3228003)) (node (lf 10847144907794660253702) (lf 6241755149) (lf 508967238012370992) (lf 1294366)))) (node (node (node (node (lf 4630814725) (lf 1884262) (lf 4630814725) (lf 4630814725)) (lf 1044936280432255112) (lf 4058707078566841466894) (lf 137455464251602)) (node (lf 172051) (lf 134702859460757) (lf 8255135771) (lf 3293449)) (node (lf 10604478619) (lf 139101174472885) (lf 8302034753247350751392) (lf 3326269)) (node (lf 87046201075363972919820312) (lf 12027736546106405347334) (lf 132506789388457) (lf 3309947))) (node (node (node (lf 22541666230281) (lf 123157382692916) (lf 22541666230281) (lf 22541666230281)) (lf 4228259887) (lf 62127843385361) (lf 16980599003)) (node (lf 99516339658901) (lf 16510337207) (lf 8389369885) (lf 3211543)) (node (lf 103914386186389) (lf 11732417495893667069982) (lf 486445941139210276) (lf 3227975)) (node (lf 123705863938201) (lf 468418346611163144) (lf 13429788193594314162220) (lf 138548129792016))) (node (node (node (lf 9887797112474236461060) (lf 125357211287616) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 62125695688721) (lf 132506252353681) (lf 9335178535360133824700)) (node (lf 3691241479) (lf 4228358203) (lf 53332689936415) (lf 3178789)) (node (lf 6375858207) (lf 35738154827808) (lf 131407277777095) (lf 3195229)) (node (lf 10773132750418941878276) (lf 1695949) (lf 16175194343) (lf 1277980))) (node (node (node (lf 44531361898505) (lf 126458870415456) (lf 44531361898505) (lf 44531361898505)) (lf 131954281685160) (lf 1108007568621101254) (lf 141304224686273)) (node (lf 119309428007061) (lf 68723570860061) (lf 14967070879) (lf 3309867)) (node (lf 53328528793625) (lf 6778626117) (lf 62129454227529) (lf 3195245)) (node (lf 26940786663461) (lf 14832738501) (lf 141303419347177) (lf 105563719991326)))) (node (node (node (node (lf 4764803079) (lf 100066832859176) (lf 4764803079) (lf 4764803079)) (lf 163831125229612) (lf 16040714439) (lf 2023655)) (node (lf 1220629) (lf 134152768102548) (lf 14698569883) (lf 3260685)) (node (lf 18143888236565) (lf 138551351550108) (lf 9445746396616225063072) (lf 3277119)) (node (lf 88521357631641) (lf 127008023060679) (lf 1080992019110232232) (lf 86871082516496))) (node (node (node (lf 79790579942186610048679940) (lf 138550545711156) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 3154436111) (lf 101553901283135817486237712) (lf 68727731888189)) (node (lf 2080579603) (lf 106115288719529) (lf 139103053766813) (lf 3326231)) (node (lf 8117414157133615890572) (lf 12953575583) (lf 129757943210180) (lf 3195211)) (node (lf 106113677861009) (lf 128107668971721) (lf 139104396091597) (lf 92369177608216))) (node (node (node (lf 13691388045) (lf 117661166649416) (lf 13691388045) (lf 13691388045)) (lf 35737416605713) (lf 6241689621) (lf 1153058960071049406)) (node (lf 10256632915856673882118) (lf 4228341811) (lf 12913148743045081579550) (lf 3309861)) (node (lf 855771900802187406) (lf 141300197695665) (lf 135255501365446) (lf 3342685)) (node (lf 25841275035655) (lf 1679437) (lf 131957436235982) (lf 105563585773596))) (node (node (node (lf 44532435656713) (lf 131956697071716) (lf 44532435656713) (lf 44532435656713)) (lf 3557187603) (lf 119311441666201) (lf 3162371)) (node (lf 972878685320454292) (lf 35738221912093) (lf 1843297) (lf 3244337)) (node (lf 18143888220177) (lf 13691846853) (lf 57731139051561) (lf 3342701)) (node (lf 468400752277372964) (lf 14832738445) (lf 9445818464107209818288) (lf 125354929586206))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22260b7832906a5 0x11b2445c38b08d9 0x2132446c39109a6 0x147a447c84b0ad6) (w 0x183432a48918ce6 0x2b414846558cb2 0xa72449c27b0cb3 0x225e18a8895858e)) (q (w 0x226631084f908dd 0x197433186230685 0x184c30a865c9137 0x227e31a864e913b) (w 0x11da450c62108e5 0xe74238c4710c26 0x1e1c374447789ce 0x20fc2dd88388dd3))) (q (q (w 0x6c440248a3907a 0x40a452c87b10ba 0xb1c41048a78356 0x14842a748a98592) (w 0x18d433686529157 0x22be3c9873e915b 0x1ff23bdc7870ef5 0x194a458c1c30352)) (q (w 0xc5c45648b38c6a 0xc5c30d88ac916b 0x22e63398518916f 0x17ba45dc1b109e2) (w 0x175c32f48bd8ad6 0x200c3138635067a 0x22fe3fa8801100a 0x215a460c341055d)))) (q (q (q (w 0x230e41088510b32 0x231641082c31081 0x231416082cb103d 0x1efc15f87c4918b) (w 0x44a3dfc8c50f86 0x2102463c49705ce 0x13ac23948c99182 0x214424088549197)) (q (w 0x233e31a8650919b 0x1b0a468c66b1165 0x6d43ea46c38f26 0x57e0cf815e91a7) (w 0x2356121823f0559 0x1f9246bc4510a3d 0xa4a46cc7e10902 0x168c32b48db84f6))) (q (q (w 0x13f423848dd8946 0x1a3634686bc91bf 0x22a441882cb1039 0x1bdc3b487448d7b) (w 0x194a470c21f07aa 0xcfc1b448e3862e 0x1a4437c48e58352 0x188c15946f9843e)) (q (w 0x23a619f816491cf 0x194a475c6070a69 0x2282476c31b0c36 0x1e3435c48ef89fa) (w 0x2074161882e8d73 0xb2415e881e91e3 0xb0c3ee48f191e2 0xfc41e548f38fb2))))) (q (q (q (q (w 0x1a4435f48f58792 0x131c2df86548d7f 0x23e631a88ec91ef 0x20c247dc31b0539) (w 0x214a47ec8370386 0x85a435c86b0386 0x6d442a421784e2 0x67c3fe48ff836e)) (q (w 0x168c32a4901836e 0x241630982b49207 0x2062483c6370941 0x1452484c2130b36) (w 0x188c15a490b8982 0x1bde37b821e921b 0x1472487c4c50a3d 0x23b2488c1ab09e2))) (q (q (w 0x13c44744913898a 0x18a415a48e98362 0x23ea48bc80b122b 0x166c10b48fb8c36) (w 0x6d418c836a842f 0x246e0e782949233 0x3f248ec5a50c95 0x9a41ab491f8092)) (q (w 0x248e1b683b29243 0x1a12492c6350cb9 0x1c37989278f1a 0x1c49387409253) (w 0x9ec147492787aa 0x24b63c687409257 0x1282497c6030a65 0x14f225fc115097e)))) (q (q (q (w 0x9ec15649318b82 0x1a3e348868e9267 0x15e4348c1cf03fd 0x24de31b8616926b) (w 0x24e625780b108c5 0x24ee0e7857f0a69 0x24f642b837310a1 0x24fe42485a51099)) (q (w 0x17f24a0c4330a21 0x16b432245fd8b8e 0x251621c850e9287 0x1f6a4a3c37308c1) (w 0x68c1b24949814e 0x1a1c34280069297 0xf42bf83b48d0b 0x20cc1b988388d0f))) (q (q (w 0x253e17e8646929b 0x254642483731085 0x254e2198585076d 0x218a4aac0ad11b5) (w 0x87a4abc37906ea 0xdb42a049299252 0x1bce379821e92b3 0x14c24adc6070559)) (q (w 0x5a4077495d8c06 0x1d063a083d492bf 0x25861b985770765 0x18e427b81150941) (w 0x13de1328934822b 0x252249ac0ad0525 0xc643ea4949815a 0x25961b6846492c7)))))) (q (q (q (q (q (w 0x259e0c781830fbd 0x11824b4c4a5124d 0x19fc003496b8956 0x12bc231467f8d02) (w 0x92c17583628d03 0x25be257850c92db 0x1fd24b8c6350cbd 0xd0433349738192)) (q (w 0x2a605480ee92eb 0x25de28684cd08e5 0xa42360c7910d81 0x24ca4bcc3090162) (w 0x27c231497b8652 0x25fe2d2864292fb 0x137c1ea88af0ec5 0x26060268104915f))) (q (q (w 0x145a4c1c26306ad 0xfe429e498589d6 0x106428b43f98a82 0xc0c0c08356930f) (w 0xa4c30385329313 0x263601e82029317 0x23824c7c4b708c5 0x16724c8c1090216)) (q (w 0x11ec1e283c908a2 0x116c270846e9327 0xcf42748660932b 0x175c41e49978c52) (w 0x266e27886609333 0x1fda4cec36d0a85 0x1e4c39448c99192 0x267e06488c88e53)))) (q (q (q (w 0x268626084490a3d 0x11924d1c3af0bdd 0x14724d2c3a9129a 0xcfc3f949a789d6) (w 0x26ae2d286449353 0xa724d6c4370771 0x26c623289af813e 0xac24d9c3850aa5)) (q (w 0x26de31189b5867a 0x19424cbc673132d 0x19e448949b98b76 0x26f630f855e9377) (w 0x1a4dfc6250ac5 0x187c2ad468f8d1e 0x270e27484709383 0x16244e2c6250abd))) (q (q (w 0x272601d83b8938f 0x21fa4e5c4370be1 0x200a4e6c5830afa 0x15424e7c84d01b6) (w 0x13a445049d18a42 0x2756175829893a7 0x1ed24ebc5c90ccd 0x21624ecc26504c6)) (q (w 0x14842a949db8716 0x277e240883293bb 0xaba4f0c0b1131d 0x99c42d49e38676) (w 0xc0c4c149e58f52 0x260e40287d50f3e 0x279e32e863907b9 0xdec1ea892d0e55))))) (q (q (q (q (w 0x201406d884e925b 0x198c308866493d3 0x1fac4c788868c23 0x21a41b988808cc7) (w 0x27ae212806c8ccb 0x26da23bc47b08ed 0xaf446049ed8572 0x225e05b889693df)) (q (w 0x150a498c6191261 0x184c15b49f18c32 0x267e067899e8c27 0x1a4d8c61b1361) (w 0x1a0c003468b8d16 0x1e34480068d07 0x87a344c6ef043d 0x1bd410f46ef8de2))) (q (q (w 0x1bc63838282843f 0xa0a37ac7090505 0x1c1414147078e16 0x1c1639e83d48507) (w 0xf52384c73f07a9 0x1d141ea470b8e86 0xf563a383d48e7b 0x148a39fc76f0a45)) (q (w 0x1dc429147438ee6 0x148e3b685228e8b 0x18ca3a3c7950c65 0x1e5c319476d8f32) (w 0x18ce3c786328edf 0x1b8a38cc7910e31 0x1e4439946e38f22 0x1d863c887608e67)))) (q (q (q (w 0x1a223b8c7910f01 0x1e4414146898f22 0x1c163c887048507 0x18ca291c7910a45) (w 0x1e4c36c46338f22 0x1c3e3c9870e8db3 0x1dda3abc7930ead 0x1e4c34147738f26)) (q (w 0x1bbe3c986ee8d07 0x1aba384c7930e11 0x1e3436d46af8f1a 0x1b9e3c686e68db7) (w 0x1cda395c78d0e55 0x1e3437847378f1a 0x1cfe3c6873e8de3 0x1cb236ec7870db9))) (q (q (w 0x1e1c34f472d8f0e 0x1c063c387008d3f 0x1a3a7c7870e9d 0x1e1c10f40078f0e) (w 0x1c2e3c3870a843f 0x1a8234bc7690d2d 0x1da435446a18ed2 0x1ace3b486b28d53)) (q (w 0x1cba369c7690da5 0x1da439c472f8ed2 0x1d463b487508e73 0x1d9a3aec7690eb9) (w 0x1da434547678ed2 0x1cf63b4873c8d17 0x1aaa391c7250e45 0x1c9437046ab8e4a))))))) (q (q (q (q (q (q (w 0x1b2639286c88dc3 0x1a62376c7250dd9 0x1c9435a46998e4a 0x1c5e39287168d6b) (w 0x1b52351c7250d45 0x73c4c546d58e4a 0x192c2d185428e4b 0x1dde0e785368ed3)) (q (w 0x1e060e788eb051d 0x1e1e17d82fd0fd9 0x1e3613f827d1251 0x1e3e14a8291039a) (w 0xa423c8c6270abd 0xbec1ab479384f6 0x11442cd83ca8f2b 0x20cc1c5883a8f2f))) (q (q (w 0x18d41a186608f33 0x136c26c873c91d7 0x27ce13483549317 0x27d617e83030fb5) (w 0x84a4fbc5c30c9d 0xc0c44449f98b22 0x272e2c089ca93f7 0x165c4fec5d70ab5)) (q (w 0x73c14749ff8c46 0x2502500c9ab0c0a 0x180c3214941831e 0x29c2334a038a66) (w 0x281e21983b8940b 0x1442504c0a701dd 0x27c14c4a0b8862 0x7840f38928941b)))) (q (q (q (w 0x284631a8660941f 0x1682509c0c10d09 0xf5250ac563073e 0x43a50bc42d0862) (w 0x169c2f34a198136 0x28760f289d09437 0x237628888dd0be1 0xada50fc4d10a19)) (q (w 0xaac1014a218c52 0x7d450a855a9447 0x7441408928942b 0x2852512c201055a) (w 0xd5a50ac5e10b92 0x141c2314a2784ca 0x13d422d84be9453 0x1c35d44bf8c6e))) (q (q (w 0x84071c0e309eb 0x3bc10180ab0142 0x28b605384629457 0x6e43ee4a2f895e) (w 0x118a518ca2f0f4e 0x27c1504a3381ce 0x1cf43be85b8946b 0x284065868e946f)) (q (w 0x1a3a51cc0ef0156 0x30451c80330056 0xae419d82b29477 0x1a3a51fc629147b) (w 0x28ac05580a1018a 0x43c1744a4181de 0x14bc51a8464821f 0x1182521c61b040a))))) (q (q (q (q (w 0xae44054a45894a 0x7fa523c16906ca 0x13f45084a4983e6 0x29363ff86211497) (w 0x1334527c6211421 0x294650b84a50a1a 0x2942529c4a31205 0x87419b4a519476)) (q (w 0x28d451443338666 0xcf419f87f4866f 0x291e0bb8a4714ab 0x1a3a50fc4a5143d) (w 0xcc0158a57817e 0x290650f8a171482 0x170a52cc2b90535 0x18d4467865307fa))) (q (q (w 0x296e336861b0bc2 0x3b452ec4a308c5 0x17c42d18a430cae 0xcde31a861b066e) (w 0x215a521c341056d 0x182219bc18f066e 0x26bc2314a5f8a4e 0xb4c51d8a17094a)) (q (w 0x26be0fa80e50546 0x8f40f983950a9d 0x1a0c0ff86eb0e6a 0x28429785270d16) (w 0x195c251846308c2 0x1fd2530c5e90b46 0x172433384fd1442 0x28ac019802b14c2)))) (q (q (q (w 0x18d446e842d0866 0x205419086210c36 0x18d419b88dd1482 0xd544064a638c36) (w 0x1432531c33714c6 0x13343848a65894a 0x91419c86670e36 0xd0453082d70b92)) (q (w 0x21141aa83570c46 0x298c43688530ff6 0x290451580330056 0x10cc2168431135e) (w 0x186c31a833711ba 0x1c4a19bc58314b6 0x28ae18889af843e 0x293a505c4ab1415))) (q (q (w 0x296e33684fd067e 0x154a17fc2ff06ad 0x28bc3ef4a6183ca 0x259c175835714c7) (w 0xcde19b83170636 0xee2533c0eb0401 0x29ae01e8a6986e6 0x2844536c66d1019)) (q (w 0x19b41b34a6f89fa 0x2842539c7f714e3 0x29de3108a758cda 0x29e60b48a7112cd) (w 0x28a253dca3508c5 0x18845374a2981ce 0x29be132824b14e6 0x179a539c33f1019)))))) (q (q (q (q (q (w 0x28544678a7d8b46 0x1fdc40086210cda 0x3ac51281e514e6 0x29bc19080c10196) (w 0x944132861b0b06 0x29e250ac16904ba 0x60c4b387d5067e 0x28a450a4a2582ee)) (q (w 0xcfc1b34a1582ee 0x2932537c66d1453 0x215c3ff866d067e 0x28560bb8265142a) (w 0x1f72526c2b906c5 0x29ce0c18967147e 0x186c3fb8a590fe9 0x215c51f884894f3))) (q (q (w 0x20343368a4694ff 0x1fea50ac265142a 0x92c50a885314de 0x5dc0b4833704ca) (w 0xc5c18d8966942b 0xcec5264a15942a 0x50452a8a70948f 0x29c625188ac949b)) (q (w 0x202c15c866d06d5 0xde400c4a818496 0x660e880330156 0x2a061328a811019) (w 0x2a0e0d68a3f0f4d 0x28c2542c1b90f3d 0x2032518c26713da 0x28c65408a3104ca)))) (q (q (q (w 0x29c630d8a710a21 0x2946336833f14a1 0x28ec50b8a1f0fdd 0x179a528ca7114a2) (w 0x29444064a718826 0x285419b8a3104ca 0xc6c5314a159022 0xcdc1328a15062e)) (q (w 0x284e0658a12866f 0x6e60dc81a30f3d 0x1f5250ac5a50a61 0x28c60c1817714e6) (w 0x1a24528c70d0619 0x192c32182dd14c7 0x21242d284ad14e7 0x29541b182b9109e))) (q (q (w 0xa140b4818302ee 0xb7437c8a169503 0x192c32185110c5a 0x21242d284ad150f) (w 0x12b45014a89909e 0x27b45444a8b8b4a 0x974540825104ba 0xcdc125826504a2)) (q (w 0x14442f2864a9503 0x28c4175881b095a 0x2a0619b8a81062a 0x2a2640d84ad1465) (w 0x1794321862d142d 0x28ec40d84ad0a22 0x12b448e4a899512 0xcdc5448a80951b))))) (q (q (q (q (w 0xb740c18a629503 0x16943258643150e 0x2a0442e8857095a 0xa14132825104ba) (w 0x1c145284a81866e 0x10b4218862d05ba 0x72c2f8864b0c86 0x29462568a8b0b4a)) (q (w 0xa140c1881b102a 0x1ffa544c3450b06 0xdea520ca7f1482 0x1cc423184610156) (w 0x28bc5288a411476 0x12b428884330862 0xcdc1428a891036 0x29061a285831502))) (q (q (w 0x29fe299852103e5 0x60c0c78a5110ad 0xd541228a869513 0x169452881cb0bd2) (w 0x2054547c4ad1516 0xa1440d8a89145e 0x160c19b8a811482 0x191c31688ae9483)) (q (w 0x2a1c2f285109503 0x2a261408608950f 0xbdc548c62f0c8d 0x2a5634586de9527) (w 0x29ca54bc6210ccd 0x9742568a870306 0x1694142826504a2 0x63c5284a8790da)))) (q (q (q (w 0x12b423180a7151e 0x29044368873150e 0xcde19b8583050a 0x233a439ca4d14f1) (w 0xc5c5124a418cda 0xc6c537496792ce 0x20340bb81690fde 0x2a124b3c967031e)) (q (w 0x1c1450f88731506 0x10fc3a487531476 0x21ce1a2831b0496 0x802512c2b911f5) (w 0xba430482ab0a56 0x1c4c37b83130502 0x1c34584950926 0x68c52680cb115e))) (q (q (w 0xc6c08e82850282 0x3144934a4d868a 0x29be3fa8a1f14a3 0x29bc53cc0c70fdd) (w 0x27c0508a25149a 0xdc12d824f01de 0xde41bb824b10e6 0x1c243a54873880e)) (q (w 0x28d651a80ee944b 0x293601580210401 0x29be30d831b14f5 0x28ec50f8a5514ed) (w 0x1f5a53bc753144a 0xdc0778a7b814e 0x101c2668a77087e 0x2a0e512843e94ef)))))))) (q (q (q (q (q (q (q (w 0x98c07780a70fbd 0x2a1e5418a85806e 0x19a4547c341149d 0x1fac3ea87dd1533) (w 0x28ec5438a1f145e 0x29dc542843f0ea6 0x1434266840714de 0xea412589670a22)) (q (w 0x206c19b846106ee 0x16dc3b986fc92cf 0x296c3fc4a6f84da 0x2a160bb846106e6) (w 0x63c542893d08c1 0x2a143328460950b 0x1c143ba85b6950b 0x2a6e11383e5150f))) (q (q (w 0x1444230837310e5 0xddc53b48738a1a 0x1444230887306e6 0x2a643fc48738a1a) (w 0x289451d8a1f12a2 0x24f4131843f0ea6 0xddc43384cd10e6 0xdcc288850d080e)) (q (w 0x2a14230866508c2 0x802439c33712ce 0x89c54349678066 0x28a63388a289477) (w 0x29de13686890df5 0xab2542c0150a6d 0x14c429b860703ee 0x2a7611385b69533)))) (q (q (q (w 0x249214ec2b90539 0x18942eb8a9f8cd2 0x2842550c84d1096 0x175c4924aa38682) (w 0x2a9e00a80ee954b 0x2aa616f86f10de5 0x2162555c6350ccd 0x24942e485d7143a)) (q (w 0x2ab642d86690c42 0x1fd2528ca51115d 0xd8c15c884d1452 0x28c44068a55062a) (w 0x28c60bb818f02d2 0x10fa557c5210c11 0x190c2d78ab1928e 0x29dc381862f0ea2))) (q (q (w 0x192a381c40704da 0x2ad62d88ab38446 0x1c4c1b9874f087d 0x2a04517830d08c2) (w 0x11823a7c511080e 0x8743a74ab786ee 0x2adc2888ab50e06 0x1c143a48ab08e07)) (q (w 0x14442038703143e 0x1d4421f4703956e 0xbc423086f706e6 0x2a423a7c4071502) (w 0x287c4704a8185e2 0x2a0428884070e9e 0x2adc55a8703049a 0x38c15486088e07))))) (q (q (q (q (w 0x14bc2938a4d0402 0x29cc3168a1f08c2 0x6405380a114a2 0x98c03d824f01de) (w 0x2ad455b8703006e 0x28a203dc511080e 0x28cc03d41ad835a 0x1ee4398337050a)) (q (w 0x1432381c4fd0fed 0x213a03dc07b1466 0x28fc45f474f9542 0x22fe011855290e7) (w 0x21cc42e8a8f0fed 0x8d44e848738e9e 0x32c3414a3f8476 0xa82547c26d0dfa))) (q (q (w 0x2ab442e4a91862e 0xcc05580ee9543 0x2ac62908532955b 0x2ac255ac2b9122d) (w 0xf444e88a9d03ee 0x2ae651f84df0ba6 0x103455dc4130a9d 0x1d843b88ab9157b)) (q (w 0x9b437e86fb0ee6 0x2a9a3b0c521147e 0x25c34747718066 0x2a9e0fe81d101de) (w 0x2ae618b83150fd9 0x2afe30d83170539 0x14d245fc021117d 0x25c07181d1002a)))) (q (q (q (w 0x21cc29080ef117e 0x2b0e54e85329583 0x2a72562c4fd1009 0xc841564ac787ca) (w 0x27161cf89c49593 0xcfc3f74acb8b1e 0x14c2567ca4f159b 0x4440ac4ad18a42)) (q (w 0x2a160e88a8495a7 0x1dfc33f8aa712cd 0x2ad440649678eea 0x186c18b829a956b) (w 0x2a9a56bc2b915ab 0xfb429b4aa7818a 0x89c5374ad987ce 0x32c060868294df))) (q (q (w 0x2b76096805a95b7 0x28ea56fc61b1521 0x1be43bf4ae187da 0x2b740424ae3953a) (w 0x29bc3bf84150d46 0x12341f68a9d1476 0x19a4336885a8d47 0x21434e8adc95cb)) (q (w 0x25c0658a8f0d0a 0x27b442e4add81de 0x2b74560874f15ca 0x7440fb822113a2) (w 0x135c209841503fa 0x123428084cd14a2 0x7f4077809703a2 0x1d3a560c4ab0a06)))))) (q (q (q (q (q (w 0x181c2984add956a 0x259c54e82ad08be 0x3bc04b81f70196 0x8dc3b08add03fa) (w 0x294426b8ac1049e 0x74407780970956 0x140c266822103fa 0x2a145284ac1891a)) (q (w 0x2b7604b848d15c2 0x1a8c537800f0109 0x105422f8537044e 0x1a8e56c80ef15ba) (w 0x12344578a5707a9 0x2b9e18982e894af 0x30404d8333095e 0x1bec38786830e32))) (q (q (w 0x26e1368a770dfa 0x38c38e83350559 0x2b9440d4ae98d0a 0x304439c87315cb) (w 0x135c04d821b15d2 0x2ac4303860314ae 0xdc0fd8a6f0a66 0x133414286a30066)) (q (w 0x2b642818a4d0a02 0x259c561409b9582 0x21cc15680c10c0e 0xcc52b84d70ec2) (w 0x93c11b82350402 0x293456c809b0432 0x26e28184cd1582 0x25a2351c4a50e11)))) (q (q (q (w 0x92c51880c10196 0x2b6c37e476183a2 0x29ac1cc46fd84da 0x8e411d8761082e) (w 0x304347873b147e 0x63411086fd0196 0x74412585071462 0xf9c1f68a988ec3)) (q (w 0x74437e82370ec2 0x92c518818d0442 0x1d8625287408dfb 0x32c4b480110031) (w 0x2b8429b8ad90182 0xe6420b4019894a 0x1e1439d80650ba2 0x32c342868f0d4e))) (q (q (w 0x14dc55883790182 0x299a032cad914de 0x29ac00c8065046a 0x6342838a310dfa) (w 0x1ec04d824b02ee 0x2ae414c4019866e 0x2ad440540658572 0xe661f685308137)) (q (w 0x105e25284ab07a9 0x18422e8c61b0541 0x221456286fd8bae 0x1c0c5504785910e) (w 0x18442e48a1c8e07 0x2014562833f0f0a 0x27c3818adf10e7 0x7f404d80ef018e))))) (q (q (q (q (w 0x22dc40d496995ca 0x2a7422f853694cf 0x2b6452686850ef2 0x29be55680ef0182) (w 0x8dc19a821b151d 0x2a742998607055a 0x7ec00389670e3e 0x31c5378033006e)) (q (w 0x26c5268ad90182 0xcdc03d801912d2 0x26e56e80ee8033 0xa8418d86690fd5) (w 0xe7c2ac49678c36 0x221443485d70b1e 0x12bc4b38969910e 0x259e3a78629013e))) (q (q (w 0x1f5a537c521117d 0x2012547c5d10636 0x2a3a3c2c7850682 0x1d3c4b38785095e) (w 0x103407183b714de 0x1334280809b09ae 0x27c0e8807b066e 0x63c0fe80ef012e)) (q (w 0x1a8c3a5409b8032 0x19a442646a3887e 0x2a6627e8802951f 0xd4c1908a21151d) (w 0x2a3e30d82a105d6 0x38c011845f0d0d 0x12941ea4aa1812e 0x3bc0e88aa1154e)))) (q (q (q (w 0x1fd2550c18f03fa 0xada553c74f09fa 0xbac1a98ab58642 0x18a43c285d11583) (w 0x2b0e0718a6f154e 0x2a861318aa10d45 0x29bc5478ac512cd 0x259e04b809f01c6)) (q (w 0xc941a982db02b1 0x2a3e06286850de6 0x102c54789671585 0x26c2878aa10856) (w 0x964126807b066e 0x3bc04b809f03a2 0x12ac00c818f03fa 0x2b6452b409b80f6))) (q (q (w 0x1a8e56c86a292cf 0x1dfc3728a9d14fd 0x3bc04b868f0d06 0x1a8c2874a578402) (w 0x11541e346a392ce 0x2a86177813092cf 0x25a4561c6691031 0xd4a4b4c74f0c52)) (q (w 0x293c329832105d6 0x25a43c2861b0c6a 0x135c20689dd0e9e 0x38a3a7c4a3099a) (w 0x19a454c40e3951e 0x194a4b4c969158a 0x1e1430d86351582 0x2fc553862912d2))))))) (q (q (q (q (q (q (w 0x101420589dd01c6 0x7ec351874f0a1e 0x9642518a57007a 0x98c1268ad9149a) (w 0x1b8c0f940e3831e 0x14d454e85210eea 0xcc3b882010a6e 0x26c5268ad901c6)) (q (w 0x9340c7807b066e 0x19a4525409b8032 0xc8c37940e38c42 0x1a1414c82eb06a6) (w 0x3bc06080cb013e 0x96412681fd03a2 0x7ec22f80ee8817 0x181c37b8323055a))) (q (q (w 0x1dfc54e85370a66 0x964126868f0d16 0x29340608aad15b2 0x26c15182d30816) (w 0x1ec19b81f501ca 0x6600c818f068a 0x26e31a85a30c9d 0x1912205c03d076d)) (q (w 0x1822351c5b10446 0x19123a7c63d0a52 0x190429b477192ba 0x257601e80ee8f0b) (w 0x1a8a4b4c23915a5 0x62351c5b1125e 0x6640a807b095a 0x118a03dc0130401)))) (q (q (q (w 0xc6c150492f8142 0x2aca527c61b1497 0x293453f4a57844e 0x1ba40e5823103fe) (w 0x29fe38d871f0dde 0x2a3e0e880330409 0x1b9434180bf0671 0x7fc5588a4d03e6)) (q (w 0x29fc51581cb0462 0x12bc2568a8f05ae 0x163c1e34a4d850a 0x27445108aa694ff) (w 0x2934122832b047a 0x12b41ab83550642 0x7fa526c3370032 0xc440e58a998556))) (q (q (w 0x30406580070e26 0x2a3c25684af149a 0xa141ab835505ae 0xc5c40d47138032) (w 0x15862eb8560949b 0x1f7c42e8ae511f1 0x2a3e30d8a5891f3 0x2ae403285d1109d)) (q (w 0x174625188f880cb 0x23e655c88ad1035 0x2a9e47c861b1035 0x14c430182e90de5) (w 0x12bc55385d09567 0x128c19b8713095a 0x1c4e0c7880c8ba3 0x206c30d818311f1))))) (q (q (q (q (w 0x128c2e884ad0e26 0x1c4e26684708ba3 0x10fc05086850e99 0x23e6015803708c6) (w 0x25c323862d14a1 0x23e451a80ef05d6 0x29462038aad156e 0x2172553c3e108c1)) (q (w 0xbac1ab87df0636 0x28b455688f9146a 0x14342038a51154e 0x1c4a516c3370a22) (w 0x12241da850d070a 0x28b41d4803d06e6 0x174400c84ff01ca 0x124c29786428e27))) (q (q (w 0x84342874108c2 0x23e41028203125e 0x28aa516c407155a 0x80c16b823d0396) (w 0x28bc1ab8355040a 0x101c516885d11f2 0x2ab4288850d154e 0xea424489769457)) (q (w 0x182c307861b1456 0xa1427f80e50e26 0x12262e88019066e 0x2a9c2038aad11f1) (w 0x20a389c5110a1a 0x77402d843f00d2 0x1a74353874d018e 0x27c053868500ca)))) (q (q (q (w 0x3bc49781cb0042 0x1c4c55682050406 0x14345538407145a 0x174400c83370a22) (w 0x1962e889470912 0x20e42682750f4d 0x2882244ca551442 0x3b423147138682)) (q (w 0x1d36297864a81db 0x23e652a8a211015 0x774539852f08c1 0x24be10281cb0406) (w 0x6340bb84891461 0x122614280ed125e 0x1fba4bbc32b06a9 0x21cc5678a2b89fa))) (q (q (w 0x1c4e38987f690e7 0x210438180ed125d 0x5dc0c182850e26 0xcdc2e88019031e) (w 0xcdc24440ed80ca 0x1940c781830ba2 0x23e200cc01901da 0xcdc00c8ae510e6)) (q (w 0x3b40328177031e 0x17641d084268033 0x19627d806b088e 0x186c076c6691165) (w 0x6600c8814866f 0x2052213c7370e81 0x191a00cc0190afa 0x96437b44478c5a)))))) (q (q (q (q (q (w 0x644084489849a 0x174609184988033 0x154a2ecc1e50401 0x14842b48a1d081e) (w 0x2ab4342470383ca 0x80a389c0c5017e 0x107c333487383be 0x23e625684609167)) (q (w 0xa6a497c3150531 0x11ba516c7d7062a 0xf22518c39d09f6 0xf7247ac8f50706) (w 0x177c4924a35926e 0x2b0602e813e94a3 0x10ac1d9840d0a1d 0x25de1298976958b))) (q (q (w 0x14c2567ca3f06a9 0x143a1b8c3710b5e 0x941ca45af957a 0xdec397877c957b) (w 0x118c11880150b6a 0x2b6e013821095a7 0x2b7619381e90559 0x2b7e20484050a9d)) (q (w 0x13cc23745af8b5e 0x2ba611681d695c3 0x119a4fec59113f9 0x1542575c3790156) (w 0x18ac30186670b92 0xbf43224aed8c8e 0x2bc620f83a495df 0x1aec06f45578aae)))) (q (q (q (w 0x110c28e4af3800e 0x586036816095eb 0xed257bc5bb0c9d 0x11f44654af986e6) (w 0x2bee2d1853e9197 0x2bf641385751055 0x143a57fc66d12e1 0x241423a4b018866)) (q (w 0x2c0e2668508920b 0x2c1633f872706f5 0x143a583c66d06c9 0x2812584c17d09aa) (w 0x92c2f44a0586e6 0x118a586c5c91617 0x3343474b0f815a 0x2c4e1ea8b118186))) (q (q (w 0x17ba502c4b71409 0x295c1ab4b1584d2 0x114428e4b178602 0x118a58dc47b1633) (w 0x2b42324b1d891a 0x60e0c18a08963f 0x2826228847b0a29 0x146a590c6690c9d)) (q (w 0x2c9633a8b2388ae 0x1972593c2c90531 0x2a22594c61f0bae 0x139c4c34b2b85ba) (w 0x2c417d8290930f 0x2cbe18c8654965b 0x3fa598c27111c9 0x402599c2cb0352))))) (q (q (q (q (w 0x13a445c4101809a 0x2cd616282989173 0x128c2dfc5bf0c9d 0xc6c26288d0966f) (w 0x2cee18d88d09673 0x247a59ec1c306c9 0x11c07d4b3f834e 0x14325a1c1a71683)) (q (w 0x6f428d4b4582fa 0x2d262dd853c968f 0x18225a5c1a50a31 0xb2c07d4b4d84f6) (w 0x2d460df8092969f 0x2bda5a9c5db0c21 0x70c28c4af78c32 0x112428b4b558cf2))) (q (q (w 0x2d662748b1a96af 0xd4a59dc61b1675 0x146a5adc32902ea 0x16ec44f4b5d89e2) (w 0xdc077489f8c32 0x2d86274851896bf 0x145a5b1c09f01f9 0x13844834b6589de)) (q (w 0x238e33c88e2920f 0x250a4dcc6191371 0x69428b49438602 0x9942f74b678986) (w 0x2dae05b80fe96d3 0x2db631a831b1371 0xd4a222c4450c01 0x13cc2394b6f82fa)))) (q (q (q (w 0x116c2394b7188b6 0x2dd60c889f296e7 0x15024cbc635132d 0x11441e64b778c1e) (w 0x2dee2d185f096f3 0x2c825bec32106a1 0x2c8630c86350b76 0xa7a5bfc2410ba5)) (q (w 0x98c1a74b818c3a 0x2e1602681029707 0x7ca5c3c2e306a1 0x1d443754b898dce) (w 0xb8c1a94b8b8882 0x25d63118974971b 0x2e025c7c6231485 0x25c4944b918576))) (q (q (w 0x2e4e1568add0646 0x2e561e1841f074d 0xe8a2acc61f0ab1 0x2e5e2ad855d0c4a) (w 0x2e661f6848d07a9 0x1f7a5cdc5d70ab1 0x9040f64b9d8636 0x143a5cfc54f0aa6)) (q (w 0x5f43cf4ba181d6 0x6c45144ba38322 0xc6433b86549453 0x294059868e974b) (w 0x73c17e85b8974f 0x12ec22d89069753 0x15bc2c08882920f 0x1e363c682909757))))))))) (q (q (q (q (q (q (q (q (w 0x2b86310845b15c1 0x2eb621a817b0a1d 0x3ec07f80490905 0x9fc00b8af2975f) (w 0x117c148829504f6 0x1e462c687909763 0x2ece37b80dd0d15 0x177a5dac22d0c95)) (q (w 0x2ed41474bb7884a 0x10141cb4bb5860e 0x2eee39e876e9773 0xd4a5dec3730a69) (w 0x29c4c74bbf8606 0x2f0e22a83cc9783 0x25c25e2c1a906c9 0x195a5e3c5d70c3e))) (q (q (w 0xd5c25185a305d6 0x6445e4c5110be2 0x11e25e5c2690872 0x2f3e3338bcd8c2a) (w 0x19125e8c4ad08c5 0x187c3304bd38b6a 0x2f5e338836897ab 0x15762ae8419172d)) (q (w 0xe8a5cbc3ab0a11 0x11125ecc55b083e 0x10a45ca44458bb6 0x235e24088d6972b) (w 0x170a481c2eb1205 0x12044c04bdb8802 0x3ec02684829303 0xb2c5e24bdd81fe)))) (q (q (q (w 0x6ac2788518978b 0x2f8602680fc97bf 0x143a20dc41b0a3d 0xbac5294be38852) (w 0x2f9618c89b894a7 0x2f9e0e084570a39 0x19825f4c31911ed 0x10042e24beb8c56)) (q (w 0x2b1e2f28ac697db 0x2fa25e3c669178d 0x159c4ee46778cee 0x29be2b38a6e93bb) (w 0x27f20d6c2750359 0x186c47149fd8c3e 0x2db63348b6c91c7 0x2a6a5f4c5671561))) (q (q (w 0x12cc55b4a9b8bca 0x2416314890497df 0x29aa4bbc17912ed 0x18845284a6b8afe) (w 0x28562ba8a1494a3 0x1a8a5d4c2291751 0x15a450e46a38442 0x2fc61f18aa6943b)) (q (w 0x236a553c4b3154d 0x73c29a4bf3839e 0x2fde2b38bf58a42 0x19545fccbdb027d) (w 0x25c45f892897f7 0xa4c147823705ae 0x79413d893303fe 0x7fc111828e97fb))))) (q (q (q (q (w 0x2ff60f2827b17fa 0x9ec5fe80090525 0x7942b48bfd8402 0x7541494bff8a42) (w 0x300e33589249803 0x105a591c66f1645 0x30164a38465174e 0x146428d8451090d)) (q (w 0x2a8e3118aa2980f 0x302616b82d90559 0x8ec11b895b0aa1 0x18d43368bd49817) (w 0x13a423e8be697ab 0x3036010855497cf 0x2012607c66d165d 0x20fc3e9884f13de))) (q (q (w 0x304e16189149823 0xba260ac6070525 0x436318810d02a6 0x249a60bc3f50b85) (w 0x306623680c30722 0x1c2460dc76309b9 0x188422d8478983b 0x59c0cf8118983f)) (q (w 0x129c230416782ca 0x2c14611c3d51843 0x9042ea4c258d1e 0x19fc35680b4984f) (w 0x30ae1648bdc9853 0xe1c2368407076d 0x30be11081da985b 0x30c612e825b0881)))) (q (q (q (w 0x30a220dc41b0a31 0x30ce06780d501ba 0x146a61ac64108c5 0xaba225c44b0986) (w 0x17ba61bc33b057e 0x146a61cc2350482 0x266a61dc44309da 0xafc4db4c3d867e)) (q (w 0x31060568724987f 0x280c392845f0eed 0x310e0e7857d0b4a 0x179c2f78227146d) (w 0x311e1808646988b 0x3126156802101c1 0x14cc1f485a911c1 0xe7c4ca4c4b8a6a))) (q (q (w 0x1cec1cb49958c4a 0x9f432c4c4d8d1e 0x313e3358aa28cb3 0x314628783e30a19) (w 0x314e34586eb03dd 0x31563e982c3109d 0x83262bc06702b1 0x2e9c1ea4c59808e)) (q (w 0x14cc1f485b698b7 0x31760e7852117ea 0x10c62fc67f0d25 0x2a5654a81d898c3) (w 0x1a1437b86c512d1 0x11c08149698d16 0x10cc2f74c638366 0x118c2478bba98cb)))))) (q (q (q (q (q (w 0x1d1c3044bbb8c12 0x31a6202892698cf 0xd4c1ab83230911 0x31b6219892c98d7) (w 0xcfc3e180db0f75 0x195c3e94c6f867a 0x462638c4a3095a 0x4c54a4119893e)) (q (w 0x1d0a24fc28f0522 0x31ce1c5838d174e 0x33400582210f19 0xa6a63ac0ef052a) (w 0x11fc48f4c778576 0x31ee04b8c2898f3 0x31f626984cf0e81 0xff61fe83f50a2d))) (q (q (w 0x28c63fc36f124d 0xe1c4c78461015e 0x189c15a4c81871a 0x32162568b449907) (w 0x156a643c5a50a6d 0x1cdc1cb4c898b12 0x7941014c8b8e82 0x9ec0f282ac991b)) (q (w 0x32462d688e0991f 0xa82649c61f0cbd 0xaf414f4c9585d6 0x277264cc61b192f) (w 0x4c0eb4c9b88d6 0x8a41188532993b 0x328612288e0993f 0x1cea1e5c0490795)))) (q (q (q (w 0xf2a651c3950d1e 0xdcc5fa43cb88fe 0x329e0e68204994b 0xd5262fcc5f0081) (w 0x1b6c3794ca9831e 0x18b425386429957 0x2d8e5b18462995b 0x4fa657ca0f03fd)) (q (w 0x17344704cb18946 0x32d62a68c649967 0x1bca65bc0351425 0x12b44a34cb99426) (w 0x14d457485309977 0x32f613e828e95d3 0x308265fc6df03ad 0x9641024cc186e6))) (q (q (w 0x28942204cc38396 0x33162a68202944b 0x331e0e883790a69 0x79c664c39313b9) (w 0x333637886089997 0xee24c2c47b1309 0x114c28b4ccf807a 0x1bcc0f1868499a3)) (q (w 0x3356132835099a7 0x335e316848d0c85 0x285266cc52f051d 0xd4266dc52106e6) (w 0xba266ec30104c2 0x9544704cdf84fa 0x338e1f185f099c3 0x1842672c32106a5))))) (q (q (q (q (w 0x16942f34ce78ce6 0x19e42628b2e99d3 0x33ae05b8c2a965f 0x1542676c3730f01) (w 0xec1db4cef8c06 0x33ce06e868499e3 0x154267ac1f71265 0xa3a67bc23d048a)) (q (w 0x312267cc93303ee 0x11fc08044f589ea 0xdcc60a893a9893 0x14845fe493b839e) (w 0x11fc5c24bfd839e 0x33f623f8be099f7 0x1a1267fc6190a79 0x103c2f74d018166))) (q (q (w 0x1cd45dc83971a07 0x11b406180cd0d06 0x7c01282029a0b 0x12a43844d07872e) (w 0x341468387b90e6a 0x10146814d0988da 0x34262368d091a17 0x343620984070bdd)) (q (w 0x31ea687cb1d1626 0x344e2368d118046 0x1ad468ac0970169 0x7441024d1787aa) (w 0x343c68241d18012 0x3416231846507ce 0x1f4c687c4f1189d 0x1c2406984a70f76)))) (q (q (q (w 0x8c68387350d06 0x118c1f3846d1a16 0x342e23283791a0a 0x10f426e89770ba9) (w 0x12e42d285e90be2 0x1d243aa87650f12 0x3434382870b0e7a 0x34143e58d0b163a)) (q (w 0xde423183e704ca 0x2ee4681476588ca 0x8c347873b1a0e 0x49c1a84d0388da) (w 0x3546814d0b86aa 0x346e3358a109a33 0x8f416b82290ded 0xd5c10182050d16))) (q (q (w 0x39c07480cd06aa 0x347e58284609a3b 0x348605080ab1a39 0x16ac2f84d2384ca) (w 0x12342304d25954e 0x349e39883d506f6 0x79c694c01b0405 0xb7c16c83509a57)) (q (w 0xb9424c4d2d8e0e 0xddc1cc846085cb 0x1f745c787d48733 0x277420785d29a5f) (w 0x2a745f481f713a2 0x34c651f877f0f16 0x39c1a94d339622 0x18bc178860905be))))))) (q (q (q (q (q (q (w 0x284055868b0dee 0x1cc41bd8c229a6b 0x34de5c787fc9847 0x12e469cc48f0c11) (w 0x2c44345875f1a5a 0x12e438287549a77 0xa140618d3a9a7b 0x11941bc846307ce)) (q (w 0x2aea69dcccb0a42 0x2c441ea8c190722 0x148469fc4a71577 0x12a455d4d419996) (w 0x14846658d411a76 0x11941bc846307ce 0x212c5c788009a77 0x1fc269dc0c91a76))) (q (q (w 0xf9c6994d41971e 0x34fc232837908c6 0x118c1f385211996 0xe9a69fc46506f2) (w 0x24e1e380930842 0x6bc6a1c4f11645 0x1ecc43b88011a8b 0x9941318d3f1106)) (q (w 0x118c25180c91a76 0x2c743af84b88f67 0xf9c2368d3b9622 0x12126a3c46308ca) (w 0x35261e483c708a2 0x352e2eb861f1249 0x189c5524d4d8f6e 0x6bc5e38804954b)))) (q (q (q (w 0xc843378c071a9a 0x1eba6a6c46906aa 0xdc6a684851786 0x351c266818101de) (w 0x11a46a4838508da 0x118c25180c901ca 0x2f0e2c7846506da 0x341c6a6c3d30971)) (q (w 0x60439d875f1a8e 0x2f0c01380ef1622 0x1514231846507ce 0x8f431f83509787) (w 0x1b9469681f30c12 0x33429586830d16 0xde40618203040a 0x1bdc11e81fe9a9f))) (q (q (w 0x18fc18086090a56 0xd541ab8d2d05ae 0xac06180eb0d16 0xdcc2318bc31a9e) (w 0x2f0e2a2846506f2 0x353e4018b8f1099 0x3241428bc31a0a 0x1514232837906e6)) (q (w 0x12e41e983969787 0x2c440c0873b0ebe 0x352401380ef019a 0x35460728469070a) (w 0xbbc1a982e10261 0x19fc34d80590dee 0x30c06681810d16 0xf9c1b68d511a8e))))) (q (q (q (q (w 0x11941bc837308c6 0x93412c82630a8a 0x14bc3224d478b1e 0x1bdc0f9862f0402) (w 0xd34341868b0dca 0xde406180ef019a 0x18226a8c24d04b2 0x19141a9852705be)) (q (w 0x1a2c37b862f05e2 0x354401580c301d6 0x151423283791a8e 0x9946a7824d04b2) (w 0xae06487b31786 0x11943d9c373101d 0xce2015c02b1787 0xd5c16b83110432))) (q (q (w 0x11b26a3c18f1952 0x34fc63e850f1772 0xdcc1f380c91a8e 0x1a1423184af095a) (w 0x1a0c38d8b110e76 0x334061868b0e2a 0x34fe2328379031e 0x994682888d082d)) (q (w 0xdcc2318b111a7e 0xac682c46506f2 0x301a015c807050a 0x34d46994d3f8cde) (w 0x34841328259049a 0x2ac2908ccb0732 0x293c4424d338056 0x19bc3084d478fd2)))) (q (q (q (w 0x20142eb84f10682 0xd045e34d4f909e 0x293c3ee87d51aa3 0x21da527cd471a9e) (w 0x211c3fe887b1aa2 0x29c04f80c9149e 0x14a41788644949f 0x34d437982010c06)) (q (w 0x1a1434186e503e6 0x28405580e9019a 0x111a6a3c24d04b2 0x351c5274447894e) (w 0x351c4434a4f9a42 0x213440184f1189e 0x32468e826510f2 0x34cc52780a10156))) (q (q (w 0x10143b04a4f8056 0x143c2368c510a1a 0x105c5f885108ec3 0x1d842698c7d189f) (w 0x63c0668b110d0a 0xac05080ab149e 0xf5466083968057 0x186c59c4a4f8e76)) (q (w 0x31463478a4e9673 0xf52015c02b100d 0x3544934d21956e 0xae067802a9a67) (w 0x351e40282b913c5 0x2a3a6a9c84f10ba 0x2cec3ee87df1572 0x211c56b8854951f)))))) (q (q (q (q (q (w 0x12a42538d53151e 0xac23184a3094a 0xc5c5ce4a8f8192 0x181417287069677) (w 0x1f744f687de85cb 0x186c59d82a0973b 0x18226abc09f1aab 0x354c253862d05ca)) (q (w 0x2aec54780a71aae 0x148466383990d16 0x334061802b050a 0x29f442d4a8f8192) (w 0x186c31a83370cae 0x2cec30d88ad14fb 0x1fda6abc4a31577 0x356642a88411a1e))) (q (q (w 0x1c1a45ac61b116a 0x189c51e42df85be 0x355c25788b4947b 0x118c25180c90056) (w 0xde4626840f080a 0x30c066846506e6 0x27aa45ac46d151e 0x23a428d861108a6)) (q (w 0x355e0d884f10ce6 0x213c42e8a3d1009 0x355c4234a3d910a 0x29544f687f51086) (w 0x28f4256880d1ab7 0x11942518373116a 0x2a3c064802b08c6 0x81411a81f2916b)))) (q (q (q (w 0xac6aa4d5d8402 0x355645a80a7013e 0x6b449f85e71099 0xc544f687f50f4e) (w 0x10440428b9d101a 0x314402d8405081e 0x72c6aa8a3d17de 0x19fc372869b1aba)) (q (w 0x2ac07380e90d06 0x32454788b5014e 0x149423680c3019a 0x114c28d48b58056) (w 0x210c3d388470cf2 0x211c31a89ba947b 0x2cec6ac829d0fba 0xf9c69d429d8c36))) (q (q (w 0x105a4ddc46308ca 0x2a3e23184d31622 0x356a628c4db1ab1 0x34ee23184a309b6) (w 0xde44068a8f1626 0x119458e83e706e6 0x32414e4d5588c6 0xac4064d5b899e)) (q (w 0xa6418a8b9c9abf 0x29c04f880b0572 0xac45a8d5f1aaa 0x2f52015c807019e) (w 0x1d5425c48b5867e 0x76c10d870697ab 0x1b7c2478d5d0c12 0xf41c38b130dca))))) (q (q (q (q (w 0x2c14341868b0e86 0x33406180cf1622 0x1fda6aac3e708da 0x35864208d5f971e) (w 0x34da6b1c0c9019e 0x213269bc61b11a2 0x359642487dd16da 0x359469b831b1a5d)) (q (w 0x8140c7818104ca 0x2c140068017155a 0x60425c4d678716 0x1d5c39c839707a6) (w 0x35740c786e50dd6 0xdd40068017155a 0xa1431d8d671aaa 0x33406180cf08da))) (q (q (w 0x359e1f384a30192 0x1dd45e9c62f17a5 0x35a6253870511c2 0x213c6b5cb8f1009) (w 0x99412c8d691adb 0x804102834d03c2 0x2c140068017155a 0x35be1f3838b0722)) (q (w 0x12e46b8c62f0c89 0x16d41cb86ef07a6 0x9643ab87730e72 0x8d437286eb04ca) (w 0x8140c78181069a 0x5c55682011aba 0x35bc6aa8375001a 0x11941f38d631ace)))) (q (q (q (w 0x33c236828508c6 0x358e06480cd0186 0x76c101821903e5 0xd3a6b3cd5d185e) (w 0x86c10c82290672 0x1ff26b7cc2f03b6 0xc6c69b8b8f098a 0x35b2697cd651a5e)) (q (w 0x152c12c8d2f1a6a 0x35bc100820503c2 0x359c6b087611a46 0x1a14372871b0dbe) (w 0x39c07486830d16 0xa146b180a70156 0x33406180cf0056 0x1ff269ac46d0192))) (q (q (w 0xae4523836b0cf2 0x128c45b4a47862e 0x2c126b1c4631a6f 0x3340618d550716) (w 0x211a6aac3e708da 0xd9c1b186730572 0x2e7452a83151ae7 0xd146a984ad1aeb)) (q (w 0x351e6a3884e9aef 0x35da6bcc6ed1ab9 0x5a41258d47131e 0x3400b8aad040a) (w 0x118c2328d631aaa 0x358e06480cf050a 0x2c141f0850b0539 0xe2c1a28d3708c2)))))))) (q (q (q (q (q (q (q (w 0x1b9434586df1ace 0xa7623682850d06 0x1fd42f581ad1099 0x22c15c854d0f4e) (w 0xa1461782990406 0x2140dc8d729a6f 0x81411a824b00d2 0x295418a8d370402)) (q (w 0xfa41f5850b173a 0x3094259846107c2 0xe2c1c8829d1aa6 0x1a9437286df1ace) (w 0x39c07486830d16 0x358c04f80a70156 0x3340648d35068a 0xa1423680cf0186))) (q (q (w 0x101c1ea41b98056 0x30c5888b050816 0x3144382429d88d6 0x31441328d2e98a3) (w 0x140c31d84b90eaa 0x1c146b48bd498a3 0x34d650c82e897ab 0x16d43ba86c10d12)) (q (w 0x35b430386030c8a 0xd2c5ea84130a9e 0x35841a6826504b2 0x8d4281846b18a2) (w 0x34de6ac885c98a3 0x33c6288181131e 0x5c10282010192 0xa745568503001a)))) (q (q (q (w 0x119458e80cd07ce 0x31460dc84630056 0x35c40c08d2f1ad9 0x99412c85b50dde) (w 0x1b943b98d61069a 0x3240678c511aba 0x80411a8aad0a06 0xa740068017040a)) (q (w 0x2c74066846307ce 0x3146232802b0372 0x5a4697c3451ae9 0x358e102824b0a06) (w 0x5fc6a38a471479 0x92c6288d63131e 0x2ab410281690a06 0xa741ba800d002e))) (q (q (w 0x133401580cf0192 0x128c06681b9163a 0x28f6231846507ce 0x964523c2f117a5) (w 0x35846918d1d0912 0x3240538c7d0972 0x19fc3aa877d0d0a 0x33405580a10d16)) (q (w 0x13725e9c48d019e 0x12345e983cf0956 0x1a0c3b180c90372 0x33451e80ab0142) (w 0x9942204bd38056 0x35846b7820504c6 0x31f458283d30816 0x1a1423580c9053a))))) (q (q (q (q (w 0x1a2c36f874b0e36 0xa1406780cd0d06 0x1d8c06484dc8817 0x1fda628c0cd0d06) (w 0x314268ec8411546 0xf3c1e883e10a22 0xac5e984610816 0x39c05080ab0372)) (q (w 0x1ff2205ca3d01d2 0x20a5e9c1a3037a 0x8b414c85eb0572 0x154102808b03b6) (w 0x2f4c697813f0496 0x101c2098b9d062a 0xa14251848d07aa 0x8a43244055868a))) (q (q (w 0x92c10281db045a 0x2e746a98bd31a5e 0x118414e84931ab6 0x33c1428c7d00aa) (w 0x1561a280c9019a 0x1372041c3e908c1 0x1442628c3d1079e 0x313c6284d2387c2)) (q (w 0x1b7c2058055079e 0x1a2c34786850ec6 0x27c0dc802b0d06 0x33405080ab014e) (w 0x28f407480e70192 0x1563b786088057 0x1a2c37286df1acd 0x30bc10041b98d06)))) (q (q (q (w 0x313436f81e5191a 0x2db43eb440b8d16 0x313e45b884e947b 0x80a697c61d0541) (w 0x29ca6a3c201185e 0x29ce2f8825114ae 0x2c126a9c36f07a9 0x3ba6adc00d075a)) (q (w 0x2a3c2818d63801a 0x201a547c46508c6 0x327c187402b8056 0x20c40e7829504fa) (w 0xa5417c8c5c9ae7 0x23043f94d75839e 0xbe450784f69aef 0x73c14a827d1aea))) (q (q (w 0x35ee6bb882e9aeb 0x14843048d731aea 0x12e41e9848f189a 0xa526b9c68b0e2a) (w 0x31040e78d758c82 0x19bc2788c069afb 0x30640d28765107a 0x20c441787f3106e)) (q (w 0xdcc6b984a71afa 0x33406780e508d2 0x11941f384a30192 0x2c443bf875f08c6) (w 0x1d9608e80c308da 0x12244c6823d06a1 0x9f414386f7133e 0x1d7c25c848f0c12)))))) (q (q (q (q (q (w 0x1a2c3a2811d1622 0x2c141c58d5d0392 0x30c6ad86830dca 0x33c1f3846d019a) (w 0x263623284631aaa 0xe1c4c684a71625 0x3340618765160a 0x118c23283e708da)) (q (w 0x20fc68788368ecb 0xa524c6c82f0fe6 0x36060e78d7f85f6 0x33c6b98d37131a) (w 0x33423183e70192 0x11b4588877f0ebe 0x34de23283730186 0x34dc4c78d7d0fb5))) (q (q (w 0x1f9269bc76508c6 0x1f743ea87ed1a1e 0x360e2548b129ae7 0xf526c2c46d070e) (w 0xe1c6c28d73094e 0x2c443b28d37160a 0x32406680c3019e 0x118c23283e708da)) (q (w 0x26be4d7830e8ecb 0x20dc3d28d431079 0x9941a682950fe6 0x8140b488c90316) (w 0x1d940068017155a 0x33c23184650946 0x2b46bd47658192 0x32406782d50eca)))) (q (q (q (w 0x26323b2c0e50056 0x3422464c0c9019e 0x47425482511832 0x9f42db830f0dee) (w 0x73c49a82950462 0x3941b988c91882 0x1c54588877f068a 0xf9c06680c30d16)) (q (w 0x21a684c46308ca 0x1bdc1278203047e 0x664247860904fa 0x7246c184b900b6) (w 0xeac1c387451aba 0x356c58280ef0716 0x3240678d091aaa 0x2c443af868b068a))) (q (q (w 0x1a6c34186e50d9a 0x33423680c30cfe 0x3426231846507ce 0x253469bc33b1aad) (w 0x35f441787f3106e 0x2c4a6b9c4a30a4a 0x35cc6bdcb05070e 0x11941f38d09094e)) (q (w 0x33406180cf08c6 0x1fca684c46d0192 0x360e4178d73971e 0x3240678d09015a) (w 0x20dc69b88329a13 0x3616251882f0fe6 0xb446c3c623056d 0xa541758a5506c6))))) (q (q (q (q (w 0x5c102824b1b0a 0x118c232816906ea 0x34240558033155a 0xac06780c90eca) (w 0xbec4cf476581ca 0x23240e782951376 0xa76066829c9a13 0x118c23283e7163a)) (q (w 0x2c74684829c9b0b 0xa76231846507ce 0x33c41780c91aed 0xb5414e84631afa) (w 0xa76072802b0eca 0x3432684c0c91319 0x1dfc1ea85b704a2 0x327c588868b0dee))) (q (q (w 0x24d414a827f04fa 0x232462081cf0a4e 0x11941f38b1d019a 0x1fca464cd8508c6) (w 0x253441780c91a6e 0xa744648d7d106e 0x128c6c28525019e 0x1d94015846308ca)) (q (w 0x23263458706853b 0xac620c0ad1011 0x114c02f429d853a 0x4fc28c85c1090e) (w 0x131459783190a36 0x2022597c1bd0cf2 0x153c6ae4d378056 0x238437784130dca)))) (q (q (q (w 0x35f61008205046a 0xa54303827d0446 0x11ac1028d37126a 0x2c7406783e7002e) (w 0x2ac019846308ca 0xce3b2829d0002 0x168c41e824b0bd5 0x19b46078bc706ce)) (q (w 0x20c40d1833b0632 0xdcc41d8bb9081e 0x306439d84171a0a 0x11b40668b111aaa) (w 0x3243f980cf105e 0x12ac25284a308ca 0x12bc3ed84ad107e 0xc64456429d88c6))) (q (q (w 0x20e441887658c32 0xa745568379031e 0x12b4257883f0fb6 0xa7623184650946) (w 0x2c441ea84050a1d 0x11b414e80ab01ce 0x2ab41bb896a955b 0x25ae14e80e714ca)) (q (w 0x118428583e11609 0x359c1c58391082e 0x1a2c37286df12d6 0x39c0748b110d06) (w 0x30c067829d0156 0x3572073c46d019a 0x1b9460c84051742 0x73c5888683082e))))))) (q (q (q (q (q (q (w 0x33406180cf06f2 0x12ac252846508da 0x35ea14ec0ad08c6 0x26ba4b5c0cd0186) (w 0x81413e8223046a 0x5c49a82950402 0x356c077818f12d6 0x129425584ad053a)) (q (w 0x24e4056846308ca 0x11b406180cd01ce 0xa760c7851081cf 0x19b41b28aa305a1) (w 0x25ae19f81a30632 0xbac0c681ad0f49 0x29cc3258511107a 0xa74418896b107e))) (q (q (w 0x105c23083e107d2 0x29c0558b1107aa 0x13343f98a8f1292 0x39c26784d309aa) (w 0x6b6019802b01ca 0x39c0d680ad151d 0xa52015c02b0066 0x3522019c2f903a6)) (q (w 0xac40340e78b1e 0xacc3138816835b 0x19d446b42b3857a 0x1ee459c87d28c4f) (w 0x34c24b5c7c10f96 0x1a2c3478d2d04ca 0x26be2908609013a 0x8f4188c31106a1)))) (q (q (q (w 0x7fc0f9821d0432 0x14ac6ae804104c6 0x182438786ed0d32 0xe5c04e87350e76) (w 0x26be01189af189a 0xc42532c3e708da 0xa0424481ff0396 0x14840f28609054e)) (q (w 0x3543458c4d0e2a 0x11b4011880d14ca 0xf4c24784a9094e 0xc461b98379035a) (w 0x29963e18d0f0f75 0x29ce3e18b8f0f75 0x1fe2556c1ad0f79 0x27425d0c8431a1e))) (q (q (w 0x28ec2e98be903ee 0x27bc3fe4d0584ca 0x34141a84d2d908e 0x2eec10e82ef05c6) (w 0x30442908d590c12 0x27406983970972 0x1cdc3aa878301aa 0x1d0438287090d1e)) (q (w 0x8c23183e707aa 0x34de232837306f2 0xf0a6a4c2bd1219 0x12046aac58f08a2) (w 0x2544426884b1af7 0x2daa6c4cd491b0b 0x35243ee4b6b857a 0x19ac31a89131b17))))) (q (q (q (q (w 0xdb45b48d889b1b 0x14942368385101a 0x1fdc3358bde9b13 0x163c4004bdf919a) (w 0x235c22881ab0786 0xfd44884d8f8902 0x12046c789cf13ee 0x364633586350c9e)) (q (w 0x187c2eb84f11249 0x364443287f910ce 0x168c2f38d918cd6 0x186c33586350c9e) (w 0x364e1b9852506da 0x145c2288b690cc5 0x27a424081ab09e2 0x4746c9885d0cca))) (q (q (w 0x35433f87550972 0x128c6c482a301b6 0x1494011838507ce 0xe44207840506f2) (w 0x11941888aad1a6e 0x204c23681ad08c6 0x34de5b4883c8cc7 0x103c1c8883b1aaa)) (q (w 0x26326c4c385080a 0xf5434780d501a6 0x253441884811b12 0xf9c1b68663106e) (w 0xde4292846d0046 0x2ab423184650622 0x78412289d08cc7 0x18fc24483510672)))) (q (q (q (w 0x34c3048d610c5e 0x1cf4391868f013a 0x8c290839107aa 0x2dae0db8b6a9b27) (w 0x365646687df1082 0x365e42189ef0ff1 0x1fa26c7c66f1b1d 0x120446b8d55036e)) (q (w 0x366e6a488429b33 0x1faa6ccc66f1b31 0x12046cc884d16d6 0x10142078b691b36) (w 0x128c6c98d951916 0x8c1c283e706da 0x216a5b5c37306f2 0x279a6cac8511b1e))) (q (q (w 0x187c2eb84f10896 0x1f8443287f9036e 0x20646ccc66f1b1e 0x1014207839119d2) (w 0x35434783d50806 0xdb42518b6b01b6 0x11b4011838507ce 0x2eda5b5c37306f2)) (q (w 0x14640b286670cde 0x188c31584f10682 0x34c41786090fe6 0x15142908d33013a) (w 0x36241ea8c8b0d1e 0x20c43ed8481036e 0xdb42518b6b129a 0x1494236802307ce)))))) (q (q (q (q (w 0x2dae188837306f2 0x8c1c88d331b25 0x21e42c785609b13 0x1014207861f19d2) (w 0x21846c48c8b10ee 0x2ab4331898f16d6 0xe1423183e70622 0xdcc1bc846d0046)) (q (w 0x2b5440d431188ca 0x22dc43d4561858e 0x2dae2b088088cc7 0x355a6c4c1ad0f7a) (w 0x36c3dd8d93867e 0x1f043e589ed0f86 0x2dc4974d9b8f8e 0x1f526cec2c7125f))) (q (q (w 0x19cc06d851909e2 0x70c6ce8b9d11b2 0x24bc3f24d9f868a 0xf726cfc2c71b3e) (w 0x224428c844909c6 0x23f424086731876 0x366c6cf8837129a 0xc441a28d89131e)) (q (w 0x149423184a3035a 0x359a188c46506e6 0x1c143a086d70dce 0x355c24385189877) (w 0x2dc15e88fa9b43 0x18241548d4691f7 0x1b5c3768d669b47 0x229a6d2c5230e86)))) (q (q (q (w 0x9c3ee87d5057a 0x152c4688d470636 0x24b424784a90c12 0x1cc437084a30722) (w 0x120430d83e706f6 0x8745244ba19742 0x98c0c286331ade 0xf4c02086091b1a)) (q (w 0x2e841cb8d670e8a 0x30444c6872f013a 0x8c58280d501a6 0x1c9c39986e30e32) (w 0xdec39886990dc2 0x34c4c68d2d07ce 0x8c1f38b0501aa 0x18242478c3a9493))) (q (q (w 0x2e860dc809d1b4a 0x1d0c36f848f1b45 0x1a3c34583d51877 0xeb41c58ba101aa) (w 0xf9c4068a49070e 0x35944274a498046 0x19ac44f4d679a92 0x35be41f8839107a)) (q (w 0x5626b3c4a91acd 0x19c0b78991064a 0x1ae435584b901be 0x1d041ea88e10eaa) (w 0x6ab8e0a 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(12,8412530502476195242009),(21,756661917841694745),(25,454899300049461268),(42,14905527711793221681202),(50,8892371093253319286929),(61,3837107435808439205893),(65,7315619917),(73,38552277361872608571644550915801882760),(77,1153060609204125805),(84,238708374114467845),(113,1139543211305844895),(115,596756922297747833273812451464),(118,1139544862318362812),(128,7969898764534040174740),(134,3357577669831729340431),(135,46857761528237877659098425386554589202),(138,990912328638914717),(140,14161248411),(175,7010478906672380321934),(176,8191282198221881032848),(179,8191336257910083887246),(193,53328260309000),(214,92365956767769),(220,17282032998587809092419628023616159748),(232,3837377657284981858309),(267,8892235973168326844552),(271,220455974060076),(321,14351828127814722674706),(334,436899746759057433),(345,855784546662293606),(367,14905252968024146075666),(370,1000283964893958972723050209298),(383,292760367078309917),(392,3407702335470571133838053347762196),(409,1432179870104207390),(411,1139543211641372853),(440,4612154448320548937801),(460,57181383442509),(485,70125630574459423940616337),(490,224306412503116),(508,134155989721293),(510,8744770122914773704864),(517,1159774876231794246943745608293071878906494980),(523,224306882388046),(525,9445746396616225054880),(531,179776191578188),(546,9445818460806728720560),(547,8389353532),(549,77380144799411770892746909),(568,122060287959238),(571,123709488226505),(580,1819489987478298665),(591,247606143699950350403966746630),(607,1139531116677685405),(634,1744440747103489872843257378029572),(635,4169419059958408093734),(657,213861857525859),(683,131407277523143),(684,130857454854342),(686,1071984270166859976),(688,106115020038268),(727,3837386691975785865248),(735,77380587633871627650564301),(744,36875705900513244815269909),(748,3837386668332527419400),(766,633901471333153050184327495884),(776,140753462083774),(777,14161526967),(787,76473450434699699231654041),(793,1751968433023172666),(810,1153060608667254972),(812,32989308690457),(817,8265132243054920433760),(818,1135032463845720133),(827,1139543210634780829),(831,213856219611140),(832,6509797396),(833,216055242866692),(834,218254266122244),(835,3726571104149598183449),(836,213858904293420),(837,222652312633348),(838,3318039),(839,224851335888900),(840,3837377660034230853670),(843,3318025),(844,3350793),(847,3285261),(848,3318029),(849,563007134804353069),(852,3318031),(853,760189632585318188771375597527009010331303496144413392902),(855,3252501),(857,3318037),(858,3350805),(862,833250047998459944),(863,3350807),(864,3186971),(865,3219739),(868,3350811),(873,3318049),(874,3350817),(876,3219749),(877,3252517),(878,3285285),(880,3350821),(881,3186983),(883,3252519),(884,3285287),(886,3350823),(887,216057927548972),(888,14646976032994075500562),(889,217707194990636),(890,14757656497436332810258),(891,222105241501740),(892,224854020571180),(894,1153054011261960382),(896,3285297),(897,463926292258414633),(898,213861052039244),(899,14905230450026009223186),(900,216060075294796),(901,220458121805900),(903,3219773),(905,1787951594202193945),(907,3350845),(908,3187007),(913,3350847),(914,3984965149811403989012),(916,3219781),(917,3252549),(918,3285317),(919,3318085),(921,3187015),(923,3252551),(924,3318087),(926,222657145061452),(927,218259904036963),(928,217709342736460),(929,224307217989731),(930,222108194734179),(931,1801508028924248122),(934,4612140932571918204965),(935,4612176966318350024741),(936,3318097),(939,3219805),(942,3318109),(944,1783478785061609504),(946,1139536614571647133),(947,3318111),(948,9003042540045457915964),(950,1837536825943212090),(951,1819522427433730106),(952,4612172464368527114300),(953,3219821),(955,3984965149812410720297),(957,3285357),(960,3837377668281373466665),(962,37782769240639187515318308),(963,1134992872366907445),(966,18135842856281024290144260),(967,18135842856281025699545094),(968,1040457421293019305),(969,32989040254996),(970,292763116058705949),(971,72846082639502610793832584),(972,8486403092793753395252),(985,13422600261),(991,833201119059836952),(1077,7895931627206777421888),(1081,3837138965954975301639),(1092,292766964819157021),(1093,56631157776457),(1094,56631359103055),(1095,1080990366620786742),(1096,8302025743848535761056),(1097,32989040255001),(1098,9002880406064584663188),(1099,1098984424098472089),(1100,972895731106570438),(1101,9445858996502916497566),(1102,140753462083795),(1103,1153060609002873052),(1104,122060287959250),(1105,8744567407048492089396),(1106,9297884160865784561694),(1107,8302007711854551572616),(1108,833265447134036008),(1109,495453140528439366),(1110,1139544860908855484),(1111,3505286745255513260062),(1112,869283249036984350),(1113,9224480044422792798398),(1114,1139537714217492639),(1115,139102986444981),(1116,8302025743849005523104),(1117,1013430876934512799),(1118,508967237945262128),(1119,57181517660167),(1120,12349530271),(1121,8597047484457519939624),(1122,833250047998476328),(1123,1270082716897075218),(1124,17531416866987303042596868),(1125,9076811512392851906713),(1126,8006751703237483102272),(1127,1153060609204256956),(1128,1139544861244620988),(1129,7121168378863580069916),(1130,30239925592079),(1131,77380144799410671112683673),(1132,8006589573650897764380),(1133,30240126828564),(1134,42041906573270440252408935167459459104),(1135,118761685827743),(1136,3320765255823988736044),(1137,9335178524913699397813),(1138,9445602261634255151257),(1139,12752191671),(1140,123708011438222),(1141,77380587615845131224531102),(1142,9445872513898734067869),(1143,118761685926047),(1144,833250047327371304),(1145,6825997952930667626524),(1146,8560316189677018726536),(1147,9445872508949925167261),(1148,8389402692),(1149,1139511323186667673),(1150,6641553030194527731764),(1151,725165861937872960),(1152,725165861937872926),(1153,1153060607592603709),(1154,972895730301075639),(1155,1139534415481462938),(1156,905324691513737328),(1157,77380587521269540660576461),(1158,1507511),(1159,77380587521266241588428957),(1160,9445746394416664535193),(1161,9445872513899069612189),(1162,14429913271),(1163,14429913142),(1164,77380587377133459179020441),(1165,454896551270359060),(1166,563012082607030332),(1167,7969898751338826858641),(1168,508942496047562769),(1169,887266306565939270),(1170,1153060609338491102),(1171,3320765255821304053764),(1172,2140029502323630850052),(1173,32989040255012),(1174,30226466255621554296102916),(1175,869295895300251801),(1176,139103792046285),(1177,34088551882790),(1178,29140413874201),(1179,1139545962031309010),(1180,6509994013),(1181,454903698095939604),(1182,1026930679088717888),(1183,8855464076159572877366),(1184,4169401060404647960601),(1185,563017031214440493),(1186,508960090515308561),(1187,6778749001),(1188,98966515687445),(1189,77378373754336014710857885),(1190,1026930678283411508),(1191,563017029805154357),(1192,1026930678417629238),(1193,4169401049959085973512),(1194,30240126828569),(1195,125357747904517),(1196,134155989721157),(1197,54429986775078),(1198,328785314934104084),(1199,88512363921416),(1200,508962288599375942),(1201,9334921799939567894556),(1202,1613844),(1203,72846340826363998915141768),(1204,1048257536285724293920558600276517646350991364),(1205,5608368697541545656344),(1206,7121298997546894991409),(1207,53332622442525),(1208,1153060609338491070),(1209,819741999438938137),(1210,1126030763625996447),(1211,35737282273297),(1212,68723033915421),(1213,292764215905927199),(1214,1220700),(1215,563017031214735452),(1216,68009493773195773224362132),(1217,623969538125739141482160586782),(1218,68010194889103605864071327),(1219,68010194893611054185111712),(1220,562985690770677785),(1221,1824010081726464031),(1222,6641386365669414961182),(1223,8388845588),(1224,23576857594774246954082331),(1225,4665518777507808689520197888180360),(1226,8523409192380991725769),(1227,1139534415212847287),(1228,1076487316615069748),(1229,9445859000901164318879),(1230,134156258156613),(1231,864792289363886105),(1232,77380587521266241387438240),(1233,34156213156223988472872969),(1234,1026919675986346004),(1235,77379554463065167451390111),(1236,869299743522979870),(1237,563017031214735420),(1238,4169432575156343152648),(1239,6227632857158795655002072441082676982898763994895118881718276),(1240,1139514072167260228),(1241,896273507364388902),(1242,135252883734711),(1243,12953518263),(1244,9445872513900143747260),(1245,307038147467718261842412470276),(1246,15571148998),(1247,130857387614406),(1248,15973810407),(1249,123709555400902),(1250,127558852731081),(1251,1085494519158988998),(1252,3837283095438514528273),(1253,508966136420106257),(1254,131956697014313),(1255,1080963976731164759),(1256,495453140528439334),(1257,123709555400914),(1258,101167217672253),(1259,1126035161672564847),(1260,1080943079768596521),(1261,8486367012868504215616),(1262,56631627399206),(1263,8302012213254752370740),(1264,8389042205),(1265,106115221610655),(1266,8855301925678172479529),(1267,9445840982104407130316),(1268,1135007172259709015),(1269,16040198287),(1270,12953510069),(1271,100617461948569),(1272,139104060481732),(1273,508942496181780497),(1274,810733703222796349),(1275,633901773896676373164203933900),(1276,1085494516138713224),(1277,562985691240456221),(1278,16175128745),(1279,1085494519158726825),(1280,4612194980714644938793),(1281,4612172464368527310884),(1282,563005483657699353),(1283,4169432588350818648072),(1284,77380144799411771899830473),(1285,62128917159968),(1286,103366442524693),(1287,31131979875570177766735876),(1288,1153060609338359998),(1289,218256749305860),(1290,563012082607079492),(1291,1837530776884428881),(1292,1270064574955225115),(1293,4169459613798752714829),(1294,495452590638030889),(1295,53332421115935),(1296,14429962423),(1297,3837206524347902402568),(1298,33853465129440271045066768),(1299,508942496047636512),(1300,8892344059559652229279),(1301,14967037982),(1302,1098984424299995164),(1303,6509797401),(1304,74356907868128919269482655),(1305,6174285849),(1306,9335160520959879397580),(1307,37480722248671019093557292),(1308,1842002486311985160),(1309,37480832969667857997201457),(1310,1139543212245295132),(1311,468430992873758767),(1312,1139544861982597308),(1313,16510279839),(1314,6510305348),(1315,901258131664140871547753029676),(1316,143685433948371833621085390624112667225594218020012036),(1317,1139544858291314836),(1318,106115557138556),(1319,1010196854752323958964562223110),(1320,77380587588827933520355534),(1321,1153060600143388733),(1322,106115690315806),(1323,68725651152941),(1324,1098984424568447157),(1325,139102650900639),(1326,1810452),(1327,549499084701474866),(1328,3837386691973973729321),(1329,19345063877848428137775132),(1330,9335065894779699314712),(1331,120959232548988),(1332,468429891953041416),(1333,454907547728814105),(1334,17249050688),(1335,6913040391),(1336,4169450606599095320655),(1337,83566507835416),(1338,1139545960554700990),(1339,33852284393686771224117264),(1340,10603651097),(1341,10469187605),(1342,5131994381376534317065538040889408),(1343,72846303964402698289709192),(1344,68725651284027),(1345,33853243727977340482420752),(1346,3984965149810598518789),(1347,37480832969667857997201452),(1348,67076786446391),(1349,4612194982366664204324),(1350,563012082607071292),(1351,436901396495933460),(1352,1139544859096817812),(1353,68725651234845),(1354,30224768984008543076139012),(1355,1126030763626258622),(1356,3837206524347902402596),(1357,4575283472122811891761),(1358,13429788193594314162225),(1359,1139545961830138078),(1360,19647221428669554555518988),(1361,1153060607727427743),(1362,9445872508951670276279),(1363,8389271629),(1364,19042574141505591390339090),(1365,1139545961628680382),(1366,92369178132567),(1367,67077122334770),(1368,486445941273698340),(1369,539025215890330305712005550430582863134746),(1370,16510279743),(1371,6778749005),(1372,869298644079050780),(1373,626464157476698031525408014364),(1374,12027664488512367419431),(1375,1139516820879220884),(1376,66498484090639526938181777),(1377,17249050736),(1378,3837359659931050475552),(1379,1639378441399312433),(1380,105007051849766),(1381,132506655056073),(1382,12953575454),(1383,31435871794158843363450912),(1384,486445941273698372),(1385,277331515718272867916317237309),(1386,139101174431925),(1387,139101174423733),(1388,468429892825489444),(1389,127555161366537),(1390,463906499438460975),(1391,468430992672694351),(1392,120411020517574),(1393,307042983687456031321362907180),(1394,141295566585920),(1395,430137517296613330724794987242062411431962),(1396,722988418740655753939327975428),(1397,55531511422981),(1398,4990022465304342219277384483831846),(1399,563017030878896181),(1400,131407076196551),(1401,1992383481144800231428),(1402,77379554490087314904653984),(1403,9445872513900143747292),(1404,468429891483254792),(1405,127558718357613),(1406,1080989266169634856),(1407,1139545961628442814),(1408,508960090515644448),(1409,122602056810576),(1410,30225949719762040749342724),(1411,9334921800491338236064),(1412,436896997979987999),(1413,797199263834407016),(1414,1076457625304793192),(1415,6174449689),(1416,224855966556164),(1417,3320805789321354485764),(1418,4169459613797343305745),(1419,563000535318634528),(1420,77380144799411771631280288),(1421,77380144799411771564171424),(1422,6376087572),(1423,4563836953),(1424,139104396026076),(1425,8892344075504718184593),(1426,76473450434700800018350225),(1427,846776247090618516),(1428,1153058959735447774),(1429,53880163885111),(1430,35737685082141),(1431,5132016674272133992992610159100052),(1432,77380144655275689680035993),(1433,7969862727490012913812),(1434,869298094323605652),(1435,77380587633871627650441309),(1436,139103321890973),(1437,1139514621720789020),(1438,77379554359468630784540825),(1439,7969898750789071044753),(1440,6789163015433339699345),(1441,6789163014883583885457),(1442,436900847075991583),(1443,77379554490089513994952861),(1444,1139544862318461157),(1445,77379554490089514531545245),(1446,67076786413621),(1447,7121204408760111628424),(1448,62871263855890825760325768),(1449,1153054010657857726),(1450,76472860125378542650794137),(1451,68010268698602297154412704),(1452,9445818456958974894240),(1453,292766964819157017),(1454,9445746396615687798943),(1455,184665178586120209),(1456,9445746396616225120416),(1457,972865490711019612),(1458,68010194893607205894095007),(1459,68010268680583500598075549),(1460,4169459613797343305769),(1461,106113140752436),(1462,1139543212245295261),(1463,436884902144081951),(1464,135254628827351),(1465,1108007568822436055),(1466,508960088569397265),(1467,127558718480580),(1468,72846340934460285912645768),(1469,1067415241073754160),(1470,105007723020336),(1471,1648379043718479911),(1472,125906430894228),(1473,2398355985747239239697),(1474,7969898764534040232089),(1475,553978492321488944),(1476,14647174191377277050886),(1477,89162411699641512257749008),(1478,553978492321488928),(1479,1499295),(1480,1031424932129874068),(1481,2089249138005804045390101610545156),(1482,591805464962424588981054767185),(1483,3579091739247060246597),(1484,1837528577726980174),(1485,132506722296006),(1486,815237298756435996),(1487,727940178971584252433408524294),(1488,1159777602146532550799156135239132827978088452),(1489,711647912471830561),(1490,9335137998564367016093),(1491,224853684822022),(1492,901253294632539205489865859109),(1493,131956831232073),(1494,436900845800644625),(1495,67707741933633084106899601),(1496,28110071226967416943869958),(1497,26296276646654006083600388),(1498,563000534513369133),(1499,131957436235919),(1500,12027736547755672788998),(1501,37480316321214507757486100),(1502,468429893161000996),(1503,562985691710226461),(1504,8388845593),(1505,13422600212),(1506,77378373754336013704224921),(1507,139104396042430),(1508,42041906573247772561218232999414726688),(1509,626473226744648405331644784657),(1510,1130538761300140230),(1511,9076870063036634284222),(1512,8389402644),(1513,869283249305419806),(1514,152463117677869349081579538858968260902940),(1515,8892199942722040496288),(1516,9076843046386605293767),(1517,131957302001805),(1518,67707741933638032379027604),(1519,5132006769239555356014792636104734),(1520,7969898756287098986644),(1521,114905475432480),(1522,77380587633869977577595037),(1523,9445818456958974501009),(1524,59380540940324),(1525,1153056759436787835),(1526,138554573168781),(1527,8389435469),(1528,663629),(1529,454893802491289620),(1530,3837386693623106936873),(1531,463926291520200745),(1532,594282856124500891624589729940),(1533,5192923328738667914020240177209492),(1534,31435871794153345201283110),(1535,3800484172986658922532),(1536,454892702778163205),(1537,1139545961628704990),(1538,30528955964940593987493894),(1539,633898146196781235403343790232),(1540,33539064520742),(1541,3837386668333064380454),(1542,495453140528185351),(1543,1139540462862344349),(1544,9297717489193711812632),(1545,118209782292633),(1546,54429382639636),(1547,131957302001873),(1548,255044061170355068633245335556),(1549,14462679751585358790686),(1550,3542202753600092471326),(1551,122060489285830),(1552,8389353540),(1553,123315045737113451999330308),(1554,309515235844869823108145528836),(1555,1648378493358686247),(1556,15717068780756244143063044),(1557,67707741920127233496916116),(1558,468422195304538120),(1559,10773348927599706152964),(1560,831924723608170158329017245737),(1561,3209981195394148900868),(1562,68726792101908),(1563,106115154387103),(1564,508963937866604583),(1565,4549901934087224356029840899055852980759756804),(1566,9445859000901164343455),(1567,12953510057),(1568,12079800341),(1569,563012082606710825),(1570,2515298598550983041090666382344268),(1571,563017029805154349),(1572,7933005276386621071508),(1573,2292169807269803029477903456124964),(1574,30830486416546749686530052),(1575,8117436687227991064630),(1576,1576312652513779742),(1577,30829305680793252013326340),(1578,9297992271997732044824),(1579,44863351597381040143491275976083636230),(1580,828759099802067089),(1581,3320765255823652986886),(1582,7383104138712711144528213442920489),(1583,21761550277852453192908804),(1584,21762140573662811898560516),(1585,7969822195093232361617),(1586,4169459613798484222000),(1587,14757953759203545268274),(1588,27203819656181702929203204),(1589,14905261978522136944672),(1590,2292159902540267738383500297412612),(1591,869299741644218392),(1592,619043772825396592919467237400),(1593,30226798337545628379684885),(1594,215419702678525960755936960532),(1595,1098981675453817001),(1596,7933005263191407755409),(1597,1918587497650908610564),(1598,1783478785128718412),(1599,27203708962205362278154244),(1600,37782326469238524385746973),(1601,15503655095),(1602,563003286044024863),(1603,4612194982366663966756),(1604,1108018015458091237),(1605,30830929165428868883472390),(1606,3837386668332997222408),(1607,463904850171043881),(1608,309519165997544756920166334510),(1609,1153058959534121150),(1610,134152566505533),(1611,1098978926540300436),(1612,1139511323186634900),(1613,463926293332418598),(1614,10773132750418941878293),(1615,468429893160902701),(1616,33551012259561783922475052),(1617,25994783138088232987705348),(1618,3837386693623442481193),(1619,3837161484502867968005),(1620,436884902143983641),(1621,161082346160172),(1622,8389492827),(1623,2109625631959061982451268512268292),(1624,6936696433976766726237),(1625,279808000370424894123485380652),(1626,279805884750272090970706542631),(1627,1787969187931693065),(1628,2140070035821533798404),(1629,68726255525961),(1630,32989308690468),(1631,14905203422929881440260),(1632,68726255476809),(1633,3837377666631099293704),(1634,33551528880983088688341000),(1635,468429893160738821),(1636,463926292795146247),(1637,463926292795170823),(1638,119990389043690583664001042),(1639,3837283095438514528281),(1640,68010268698602296885641361),(1641,143617668984422448746939432964),(1642,508942496182009897),(1643,68726725271643),(1644,4021845109568224796722),(1645,563012082741321801),(1646,563012080190865453),(1647,4501284810151336255514),(1648,279801652587471656092023791660),(1649,4169450606598961078320),(1650,105007723020320),(1651,1071980421272051902),(1652,4612194985665400447056),(1653,67707741920127233496948889),(1654,3837377671030152536105),(1655,554003234286264358),(1656,3837283095438648746001),(1657,1787976884513030148),(1658,2287643992259836583973),(1659,468430992672546863),(1660,18740564061042717273497641),(1661,7933005276386621128857),(1662,7933005268139679883412),(1663,139104060506341),(1664,1787958190533656582),(1665,18777455063628897459526639495283884036),(1666,4081205168667150103863088392125624156995043369),(1667,807168341448865030987638505513),(1668,54406237107581989438259225),(1669,292768063861006357),(1670,508963938873499696),(1671,139103321907359),(1672,2619671861042153168900),(1673,28412966728615186464415748),(1674,10182836931263069331460),(1675,222852783928990236529997815812),(1676,18777455063628897459526643344044531716),(1677,1139545960756265150),(1678,77380587507742238902239262),(1679,30226540033588447231918084),(1680,1837524179479117902),(1681,436899746557763616),(1682,563012082808234032),(1683,123314123377391768384897028),(1684,468400752277372935),(1685,468430989316923399),(1686,8264956580673515601950),(1687,125906699329684),(1688,8275530161273384643181894043050025),(1689,27204041026120537960660996),(1690,5719941592802475300182913255194652),(1691,594265624577617304826616905769),(1692,53882311630898),(1693,3914953216816718643463041111736340),(1694,37480242601799905253621788),(1695,72846082666534654992187544),(1696,100616588558366),(1697,8892344074401180016785),(1698,1085491220019667089),(1699,722988418703555085364703068164),(1700,12282405017),(1701,1153060609002889438),(1702,105181121531399714988720156),(1703,76171219006820383313018910),(1704,1139543212379529375),(1705,1837518131225501765),(1706,72846304040972138493558980),(1707,8302025735601191895199),(1708,9334917245206341795870),(1709,30225949715258441121996806),(1710,727940178934492589958258294790),(1711,105565397712926),(1712,105557411676190),(1713,310765968152494085),(1714,76471273520681237493497884),(1715,448180540209204907499473035318),(1716,2535578529251835664260979562496044),(1717,138550747037726),(1718,138546787041310),(1719,68010194731431433444556852),(1720,68726724984891),(1721,100617393963038),(1722,4612176961917619044372),(1723,828762948830134302),(1724,1012666387970130053185056866310),(1725,72846304040963891955007641),(1726,9500853508487851755403542096947454462464077398022),(1727,292763115253374996),(1728,3726535066004918345748),(1729,98959670804510),(1730,37887561912314423641079550191904268342),(1731,1556663),(1732,7121199885365986123828),(1733,815237304729124892),(1735,4888617853996067555037716641792030),(1736,189339366535856380002441293950840986247117329620598814),(1737,1013430875927879839),(1738,306290688015131134356057164040059010678814),(1739,7379512865133846511646),(1740,328069590711806333486231494787309867614236),(1741,544751953564606318618813562904),(1742,106115020071065),(1743,544751954634774185021536796700),(1744,42539859956990005817630623460444332184),(1746,17282032998601409581726821136954605572)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1884193,get4 s1884193 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1884193 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d0a35ccd6f106d 0x35be100854b1af2 0x5bc192810902b1 0x1bbc34684b901be) (w 0x357437286eb0eae 0x359c35584110722 0x98c10082350046 0x1aae102826504b2)) (q (w 0xe5c30487390e89 0x244239cc3d3091e 0x27644e7848108a6 0x19ac6c88af710ce) (w 0x221a3abc2650c36 0x1d5a6b3c8691b1e 0x1d5e1328d670c6a 0x21e46b3c58b1735))) (q (q (w 0x35e643a886110ee 0xa8c06d81e50eae 0x203413286b90d56 0x3400b82050402) (w 0x128c524800306ea 0x11b41c283e706da 0x1d5e0ed81fe8d57 0xd4419c8219047a)) (q (w 0x1824317863f0912 0x1cbc38c85230dc2 0x27406987270e62 0x24b4582837b0722) (w 0x2f5238cc02307ce 0x292625388e105e2 0x1dce3b98a470ddd 0x29241c88d5d0dca)))) (q (q (q (w 0x80411a825904ca 0xf9c0068017040a 0xeb41c58ba0948f 0x20345238719070e) (w 0x1c66253802307ce 0x79458280170401 0x17ba523cd5b0716 0x2cfc202840f13ca)) (q (w 0x23346458d951b1e 0x1fdc42a838510a2 0xdd41c3892693cb 0x1f7c05b89e497ab) (w 0x120459f49e59062 0x27644e780b7167f 0x27666cc87eb10ce 0x35e44ec8d991079))) (q (q (w 0x103c10289e516d2 0x322c00b8403080a 0x356c5238bd5160a 0x1c6415180db01aa) (w 0x128c355898f094e 0x118c23283e706da 0x1ef42368023070a 0x10f2355c1ad0622)) (q (w 0x1a2c61d471984ce 0x356c1ba8bd50d1e 0xf9c01180d5148e 0x27964f68c4e93b3) (w 0x20bc61dc2c1136d 0x128c4f2c9e5189f 0xc5c33c836a9b1b 0x364633988e49b1f))))) (q (q (q (q (w 0xb1c0e18d8f100a 0x2d526cac6631b1f 0x20fc3f9848109e2 0x92c6ca88371066) (w 0x356c5828017040a 0x363406d80d513b2 0x11b401183e70946 0xb1c4978b9c9b1b)) (q (w 0x26f2627cc4f068a 0x187451649bd8b16 0x1fcc6c988329b33 0x27646c9cd9f106e) (w 0x11b42518c4f01b6 0x1ef43558d8d131e 0xc442318465035a 0x322c2a2859c8623))) (q (q (w 0x17c421484050786 0x31c43e885a304ca 0x186c18d8635066e 0x1f4c3dc87c50f8e) (w 0x6b423487c1090a 0x11b401183850946 0x12bc25684a509fe 0x23ec42046ab8a4a)) (q (w 0x23826c6c85d0fbe 0x1bca6d1c39103c2 0x72c0ff4b899712 0x1e246824da78de6) (w 0x3416126873d1916 0x362e33488ed1b15 0x36a642689ef1005 0x362e6d486351b15)))) (q (q (q (w 0x10145848dab9822 0x2e1a6d6c2651a0a 0x1cf44d7876f05ba 0x2c245b48daa935f) (w 0x36b44d78405081e 0x29f25c3c0231b1a 0x14ca53ec85d1676 0xba4156860303ee)) (q (w 0x12241a5834d0502 0x36b616e86089b57 0xaa429586f706a2 0x80c10281dd0556) (w 0x36ae66185b71b56 0x1d845b4819118be 0x10142078a1914fa 0x1a2c3bf84170d8a))) (q (q (w 0x36c06a868f0d0a 0x8c1f384a3170e 0x12bc25684a508da 0x20ea5c3c37306f2) (w 0x2234024845514fe 0x99468287a5107a 0x20f253fc38504c6 0x2c245b487f31aa2)) (q (w 0x2234202840f1076 0x26be41f882f135e 0x6440208d191b55 0x1d8434a888d1432) (w 0x1a2c3bf84170d8a 0x35434786850d06 0x253453f89af01b6 0xdcc3558b871062)))))) (q (q (q (q (q (w 0xdb40d6852506f2 0x1294236802307ce 0x37a355c4af095a 0x105c49686bf0006) (w 0xeb44ec8ba08d7f 0xf9c4458375070e 0x9c66249af8046 0x10a420283c51916)) (q (w 0x168c13285f10bd2 0x18d45b68c710fa2 0x1f1430e831b0f8e 0x1f3424287d30f72) (w 0xf9c1b684690f82 0x129427f8023070a 0x11b44d784af095a 0x12941f386be93b3))) (q (q (w 0x98c132843e8d7f 0x3400b8b09040a 0x1c1449686bf0e92 0x1f523a4c4a507ce) (w 0x30446b289ef11f6 0x10142078b0916d2 0x12bc25680230e92 0x227c47687e694ff)) (q (w 0x220a5b6c6350cd2 0x26f643f8867137a 0x2e1e4348d671109 0x2db64de8b6d1102) (w 0x322c202840f16d2 0x128c53f80d5148e 0x1294011838507ce 0x14ea53fc4af095a)))) (q (q (q (w 0x20ec5b4858b1146 0x18644468405081e 0x291a5d0c83f1072 0x24b464587490006) (w 0x203453f88331742 0x6b435589af13b2 0x11b401183e706da 0x26d2355c4ad094a)) (q (w 0x22dc3f649af8582 0x179c41e49b59b3a 0xd9c202840f0bea 0x1a3c19f841715fe) (w 0x20bc06d80d50fe6 0x194c2d1860b135e 0x19b460781b50632 0x26d441f87db0c6a))) (q (q (w 0x128c0d683790f7a 0x12bc256846d0046 0x1dec36845f58d56 0x1b462f381930b72) (w 0x12bc25684a31369 0x20e43b287da8ef7 0x17d43de877b107e 0x12b425181ad0d56)) (q (w 0x118c2328311095e 0x17d66c687c48623 0x1f9a355c9b50f79 0x12d4493477b9b3a) (w 0x1ea4d7c0af0952 0x4c102407b8012 0xaf442749b58012 0x19ac48949d98fa6))))) (q (q (q (q (w 0x291e31a88470fba 0x29fe31d896b1a92 0xee25d0cd49109d 0x210c638c387144a) (w 0x21340db866f11ae 0x129c6a488470fba 0x29fc3de8ba10966 0x244da826304ca)) (q (w 0x11b422f84a31a26 0x80c044804094ff 0xcac19281f30912 0x10441c3839102b2) (w 0x1a5437289af080a 0x49457986830d16 0x29fc0578129025a 0x29fe2368023012e))) (q (q (w 0x1fac662c1ab1a85 0x34163f287d50f3a 0xc6c468833710f1 0x18ec30d896b1a0a) (w 0x1eec0dd8d429a33 0x1f2c3dc879b0fa2 0x1edc66288869aa3 0x1eaa6b3c80510f6)) (q (w 0x19bc46b87f91a86 0x273c59f88669a87 0x1ed60db8d430f6a 0x21846c6c58f1735) (w 0x31c43da887710f2 0x34146b384b3094e 0x9940f28d191aa2 0x4c4da820104c6)))) (q (q (q (w 0x128c04f8d130012 0xa8c236838508be 0x1e7a638ca7f01b6 0x1d0a6d7c1ab0382) (w 0x26bc37981cb0722 0xaac3b781ff0c12 0xd3c1918327054e 0x12dc254812f0252)) (q (w 0x2bc34586850d1e 0x31aa6d8c023012e 0x2bc345812f0252 0x31c42368023012e) (w 0xc440d6880d14fe 0x1f4433488ec9b67 0x362c6dac6350f72 0x2a146a48d649b17))) (q (q (w 0x362c58484051536 0x1f4a584c2651b6a 0x1fb2584cb091742 0x103c2f34ba19b3a) (w 0x23345b14d65880a 0x11b42308027075a 0x1f0c163829a9b17 0x36de55f83170c36)) (q (w 0x22526dcc24f0de5 0xa5244ac61b062e 0xa526ddc1c905f2 0xc3a6dec1c90446) (w 0x36fe29b87810462 0x6e26e0cac70409 0x36226e1c01506e6 0x16541e14d898c76))))))) (q (q (q (q (q (q (w 0x16da6e2c48108a2 0x73c39282950462 0xb0424089509b8f 0x37260e180fb01fa) (w 0x11843bb8a530f01 0x372e1c58d5c94a7 0x22462f4dcd875a 0x8bc6e8c2051b9f)) (q (w 0xb044f1422f8446 0x278e3e9884f100a 0x12040138dcb10d1 0x70c16080ff01f6) (w 0x372e43d87d3109e 0x25bc057817115e5 0x17d44184dd3812e 0x37563738d5c8beb))) (q (q (w 0x375e10086f31b46 0x222e446888b1259 0x2e8641f8ba10fa5 0x20626ecc8d110f1) (w 0xdb440a89f10b76 0x80c12085ea93e3 0x343c3ff4ddb84a2 0xd426eec84910ea)) (q (w 0xa1c37984890656 0x1d14247860904fa 0x1a2c582838b17aa 0x7340e78af30d0a) (w 0x8126efc02307ce 0x12244bb8dcd18be 0x1a0c34586f30dca 0x25de0118af30d0a)))) (q (q (q (w 0xf4c2488c5701bd 0xd346eb86a90d1a 0x8d42448263068e 0x25dc0068201040a) (w 0x377c149829504fa 0xd1e01183e71b76 0x213c3e98c3b10b9 0x1bcc6ed89f10d53)) (q (w 0x129c30485b904fa 0x2f541d58745091e 0x356c582877f0716 0x72434786850d16) (w 0x376e1f381cd039e 0x12a40ff8da31a05 0x16dc379830f04a2 0x2c143928c9f0c82))) (q (q (w 0x1dfc38886e51b9a 0xf9c34786850d06 0x11b4011846308ca 0xa4c13e8607052a) (w 0x12a4253830e9b47 0x8d43448dd70e1a 0x3410082051b7a 0xa4c14a827d1b46)) (q (w 0x11941f383471bb6 0x368e236802308c6 0x27c61d585f113e1 0x1ce42a385e91bb1) (w 0x150c2d185bb13e2 0xdb42518ddd0c32 0x221a4f8c48f0c12 0x22141018c391a9e))))) (q (q (q (q (w 0x353e1c583ad0756 0x1df44438ba90bd1 0x21a42a3872f1b8a 0x22046a7873906f6) (w 0x18244f8887b0fa6 0xe141f3836d091e 0x93417e82eb039e 0x1cb41c3837a8e73)) (q (w 0x12e43aa875b0e0a 0xe2c1bd49f187ce 0x1824379873f0e56 0xbf44f8848f0e72) (w 0x73c1f38b2d05da 0x1cf43a247398392 0x148a5d4c3870716 0xdec49687270722))) (q (q (w 0x27c431f86091752 0x10ec04449f187ce 0x353e10185e90082 0x35646ee86191159) (w 0x37644f1885c9bb3 0xbac25189f1094e 0x2ea439e805493c7 0x1d143044055870e)) (q (w 0x1c9c39783910c66 0xbcc02a837b125a 0x1ce44f189e10952 0x34c1498291039e) (w 0xf9c6d1800304fe 0x11b4011846308ca 0xd3a319c1ad0622 0x80c1958c5f02f2)))) (q (q (q (w 0x1a2c34284890de6 0x1ce419282e88e73 0x182463987450a96 0x294345848f0922) (w 0xa2c0e481cf0166 0x283c39c49e3851a 0x218c313887e8e73 0x1f9c0db88750f9a)) (q (w 0x227c313c8750f9a 0x37660db88d69b47 0x1824176848f0ed9 0xc644204ddb851e) (w 0x120407f4ddf8fba 0xcf44064de18582 0x97412886f29bc7 0x379e1f685b89bcb))) (q (q (w 0x37a625984a70e81 0x36e26f5cde31b0d 0x13143f3425b84b6 0x13143f04db990ea) (w 0x165429f4ded90c2 0x13143f54def8b76 0x8cc39c4df190f2 0x1a2c13e82890912)) (q (w 0x1f346e488569be7 0xb0407d4df590ea 0x37de3e3884310a2 0xb526fcc19d18ad) (w 0x361c15a833d1b16 0x372442042b58c46 0x1f7a6fdc7c3108e 0xcf415a87c511fe)))))) (q (q (q (q (q (w 0x81414281ad056e 0x362c3e242b58c46 0x8d462f82009b17 0x37f634286f304b6) (w 0x7ca65ec2f51979 0x37fe10e82dd155e 0x1ae2700cc5f1ab9 0x1bca6d9c4a31b66)) (q (w 0x80a701c3250656 0x564031823f18be 0xd3c17781230de6 0x38163428e0302de) (w 0x27b415782c10f81 0xeb46e142af9bc6 0x27944b54dc38716 0x35243e24e078bea))) (q (q (w 0x1bca704c8311082 0x53c099830b05ee 0x317c0f0816d0112 0x382e342820503fe) (w 0xbde31782f70c91 0x214442c88cd1aa9 0x383642a87c510b6 0x20f44a68d7b1075)) (q (w 0x211a6bdc36d106e 0xdb46bd89ed1b0a 0x1f044f687c29b0b 0x36161b68e0d1b0a) (w 0xd441f181fd0771 0xa344f18e030972 0x2e9c3af80b10392 0xcac0f94e0f88be)))) (q (q (q (w 0xa2424481ff06a2 0x383c6ed8e1184fa 0x376e639838b174e 0x33be2e98cef05d1) (w 0x9342448143189a 0xd441a983cf03ee 0xa344f18e030972 0x1a2c34281c90516)) (q (w 0x1d7c3c580970166 0x278e0588023174e 0xd5a6a6c3cf1a99 0x152c0bc86090512) (w 0x383e10281ff18be 0x122470182ed19bd 0x123c2488e0f04b2 0x32ba66fc68b0d0a))) (q (q (w 0xa3c17c82ed0912 0x12e41f783ed1be6 0x3534626868b19be 0x278c7018cd4995f) (w 0x376c65781c9051a 0x1a2c3428af30162 0x1a0c3728ba70ebe 0x278e04b80230166)) (q (w 0x16d41a88d710911 0x38441474cd59c06 0xe445b48cd50392 0x12cc1ea8405081e) (w 0x2bcc4f182fd088e 0x2e9c3bf868b0d0a 0x8c05986830dca 0x30e427b49e3812e))))) (q (q (q (q (w 0x32bc2db86f3075e 0x357417e82f905da 0x1ddc5fa878115b2 0x2c422f89e3039e) (w 0x1dfc3af868515e6 0x2cc34186e5174e 0xd421d7c0970046 0x2f5470186310912)) (q (w 0x724145828d0c12 0x1a14639836f1b9a 0x2cc34186e50d16 0x9940a18cee93c7) (w 0xd441a9821d03ee 0xa2c1468e030e72 0x1ce604b86850392 0x25de17c82ed12ed))) (q (q (w 0x313439c8df3051e 0x2c141e783e907d6 0x25c0598af313c6 0x1ce60118ba70f16) (w 0x9f470884891c1d 0x251c4bb828f0c0a 0xebc2308739039e 0x1a0c372868b15e6)) (q (w 0xebe04b80230166 0xf8c1dc803b1bf1 0xb9c25c821d05c6 0x1ce63af848f0eda) (w 0x25de11e823f02b1 0x7fc11c823702b1 0xcc462b49e392ee 0x12440884c5793c6)))) (q (q (q (w 0x357401d819d18ae 0x1ce4304827d0516 0xe1c1c58c731bd2 0x1a9c38e8ba708da) (w 0x1b9434286cf0d8a 0x117c05880b30d06 0x353c0a482488e73 0x1a541018c5f00c6)) (q (w 0x6740ac4caf8d06 0x8e612d8239046e 0x16c36786f3195e 0x9b2657c6850d3a) (w 0x337e21d8cd5810a 0x1c6666f87190bcd 0xba40a48d4f03fa 0x151c657821d021a))) (q (q (w 0x123c24886090a96 0x1a7425c85b900b6 0x1a0c34a86850dfe 0x4360118d4d189a) (w 0x18c12481490111 0x8e4031c20318be 0x1bcc08886090a8e 0x1b3c362876d141e)) (q (w 0x80a657c0230d0a 0x53c0a18cdf9b9e 0x8c30482e90a96 0x6740a3808699df) (w 0x5640458066828f 0xb9c2a881f9028e 0x1b3c3538cef0c06 0x8740118c4d0d0a)))))))) (q (q (q (q (q (q (q (w 0x317c2a5820280cf 0x54c17180890c12 0x17c42e980670292 0x19e10e8023189a) (w 0xb8c2e982671bf1 0x874304855105ce 0x5240a182e88117 0x54c0a782e88287)) (q (w 0x179c1368143010a 0x7f404586030a8e 0x32bc10e806703ee 0xfbc1f683e300cf) (w 0xa2c146810d07a2 0x1e2c3bf87530392 0x1a1437f86cf0d4e 0x8c3af8d4d189a))) (q (q (w 0x37f40ff408b812e 0x16cc119410d941e 0x1fc03c81438bde 0x1cc03b814280f3) (w 0x317c2a6807902b2 0x315a039c20503fe 0x1cc03cc25b033a 0xa2408682190662)) (q (w 0x1b3c353871d04fa 0x562039cc4d0d0a 0x1f403a825b05ae 0x35bc2a58c5f03fe) (w 0x1244039828f0c12 0x313434284b9091e 0x1e411940739a9a 0x9f41448111021a)))) (q (q (q (w 0x1b3c36286a70e3a 0x152c0ff40798d0a 0xc3c3b682230c12 0x1f403a815880ff) (w 0x152c62f81ff0287 0xb5c16d86091ade 0xa3c03f814985ba 0xf441f783ed00f2)) (q (w 0x3534626808b00e6 0x1c443bf875f15e6 0x1ce01180970d0a 0x7e4045c14712ed) (w 0x18e34286cf00c6 0x96c11b819d12d1 0x18bc08886f300c6 0x724145805b0c12))) (q (q (w 0x1a1436786c50d3a 0x2e6c3e74063812e 0x19bc6fb88d70b2a 0x25dc6bc89bd02d2) (w 0x96c0ff8d0303e6 0x1b1457983850222 0x317c01388150d0a 0x8c34186e51aba)) (q (w 0x1d140318cbd08da 0x37a4202840f0722 0x1ce403984b3094e 0x2bcc5d3809f0946) (w 0x25c059868b0d0a 0x2c423683af0046 0x8e4045820280c7 0x182424b86310de6))))) (q (q (q (q (w 0x2f540e4828b00b6 0xeac639836f1b9a 0x1a7457980b1075a 0x1a0c37286850d9e) (w 0x1ce04b80230166 0xa2c146864b00cd 0x1b3c353878b0392 0x8c62686850dfe)) (q (w 0xc1c03f4067812e 0x5243428711021a 0x31340338079051e 0xf441f083e907d6) (w 0x11840398b05079e 0x2cc5798ba700c6 0x11b41d780970046 0xb5c6fc40638162))) (q (q (w 0x36fc01d8491043a 0x37a46ae8ad90972 0xe2c1b9894719da 0x1c4436786a7070e) (w 0x19046a64067839e 0x1ddc5fa8781189a 0x1d7c05980b108be 0x96c15a4073974e)) (q (w 0x35740138c5f1bf6 0x118404f81cf0a4a 0x1b941d7806700e6 0x1a145d3875f0d06) (w 0x18c05880b315e6 0x18cc04b846d0046 0x9c6fd4079835a 0x4341138205056a)))) (q (q (q (w 0x27c0e7852517d2 0xebc033807308c2 0x2e9c3af86830dca 0x2c40598af30d0a) (w 0x25c236802300c6 0x1e603c81ad0c66 0x1a44100814318bd 0xa3c6ff82d705b6)) (q (w 0x73c033807904fa 0x1d7c37283af00c6 0x2e9c57986850d06 0x25c0d680b10166) (w 0x18e23680230c66 0x98c13283e31715 0x4c4da83b91aba 0x11844d78d130012))) (q (q (w 0x19e1c3838b1b86 0x122403cc2ef06a5 0x1a2c3428e051c06 0x96417f407f82de) (w 0x344c579816f00fe 0x1fe2368023012e 0x1e9424081c1123d 0x29fc41b87c11066)) (q (w 0x544da846104c6 0x27c0d6806700fe 0x11b40118633012e 0x26bc230406780c6) (w 0x22e1c38dc300ff 0x2140a1c5e704d9 0x5260fe8529028f 0x12dc0a9c9e50f79)))))) (q (q (q (q (q (w 0x67668984a3101a 0x5b4044814f0265 0x18242a5820318be 0x1c1c3258c4d0eda) (w 0x8ac1e783d107c2 0x2c1410d8229045a 0x1b7c3478af303b6 0x56211cc0230d16)) (q (w 0x317c122824702da 0x3134507820313a2 0x1a1437983d30216 0xe442f88d848217) (w 0x182215ac385080a 0xb9408582db8c62 0xddc29782b507aa 0x8e429281cb0a56))) (q (q (w 0x8c345868f15e6 0xbac45188ce8217 0x372c0998db70c32 0x2247058ae5029e) (w 0xfa41f58c4d0be2 0x2c146fa83cf07c2 0x5b401386830dca 0x8c579820518be)) (q (w 0x37243e0414f9c12 0x14946fd89ed106e 0x8140138e09029e 0xb6c379410b8216) (w 0x31341ea8a3f05ca 0x53e34586850d1e 0x103c1c885e71b09 0xddc297814f080a)))) (q (q (q (w 0x88461785250a56 0x8e634586df070a 0x317c3b68d6f0c11 0x1c1c6fe825b14ae) (w 0xad634586850d1e 0x9b46a3854d0bcd 0x1b7c34286ff18be 0x1d46b742e58d16)) (q (w 0xb6416e81590c12 0xb940b6813305ae 0xad410d821d0212 0xf841f483eb189a) (w 0x1d658283cf07a2 0x37943518d311b09 0x1494342868f1bfa 0x99c62f410986ee))) (q (q (w 0x1a0c3728d851aba 0xe44290814e82db 0xddc084821b02da 0x42c11c80750a4a) (w 0x2bcc045819d08c2 0xe1404b809f1a26 0x7ca03ac46d0046 0xe1c1c583d50dda)) (q (w 0x20f433988d68117 0x22c6278d9a8213 0x203470384b3094e 0x80423082350946) (w 0x2400a8013136a 0x18cc0d68075015e 0x19c031846d0046 0x2f543a28d3880c7))))) (q (q (q (q (w 0x118c23281cf07ce 0x19e1c5827b11b6 0x1d649981f90771 0x1db425c832307c6) (w 0x73c6398609091e 0x22e22f875f04f6 0x7fc085c1dd0de5 0x77446a8248829f)) (q (w 0x18c45d98489064e 0x1184304836f17aa 0x173c033808b18e6 0x1e2c34583870716) (w 0x73c13d8b2d0d1e 0xf9c582416d8392 0x2e4a0cec46308ca 0x353468f423983ca))) (q (q (w 0xb743b642b5879e 0x217217fc48f05cb 0xebe42a87c517be 0x120446c831910d1) (w 0x125e0e180fd06ce 0x146427889631009 0x125c1b3836901f2 0x13141d744978386)) (q (w 0x16ce42a87df10ba 0x18ce30c864d0a85 0x19366048de503fd 0x1bb640284c50fa9) (w 0x53a383c1dd03fd 0x73446d47399bfa 0x19c0ce48a38166 0x2366451868b17e6)))) (q (q (q (w 0x11841a883ad1445 0x5b4146808b04ca 0x236405888a30d1e 0x53a045c0d501ba) (w 0xa3c17c82ed0912 0x20c1ea414f84f6 0x22c2238de90c96 0x1a14347814f051a)) (q (w 0x37446c88a30d16 0x24ca041c38701aa 0xb8c03a408b83f2 0x123c25c876d07c6) (w 0x1d6058875f08be 0x77449982370405 0xdbc1ea86311766 0x72403a8461075a))) (q (q (w 0xeb41024075870e 0xbfc18784610446 0x9ec03a828f05ba 0x354c23040758162) (w 0x182403a8de90c5a 0xe1c388827b18e6 0x5b64d1820480eb 0x5b40fd8ac70771)) (q (w 0x16dc10e8c090baa 0x37a456c82311b7e 0xdcc4a38ced0eee 0xe2c0418075039e) (w 0x1a3c3c5877f070e 0x2c445186850e22 0x1d606a80dd11b2 0x20e347875f0569))))))) (q (q (q (q (q (q (w 0x337a0b6c05b1a9d 0x5b415ac3ef07c6 0x1a3c3a988d5048a 0x1a0c34a86850d3a) (w 0x18242a3816c91ab 0x2ecc03482e3056a 0x1a74347875311aa 0x1a0c34a86850d4e)) (q (w 0x1c620b6cc4d03ca 0xf8c0a342b580b6 0x18242a382b507de 0x7f45d9806905c6) (w 0x1d4c6f3816d1816 0x1a9c34e868f0efe 0x65c62681e50dfe 0x1a20a3c6850d9e))) (q (q (w 0x151c2f3416d8486 0x214171826d0c12 0x337c60581fd1766 0x2c141f083e907d6) (w 0x8e40cb814708c2 0x1bfc367827b0392 0x3134647816d03ca 0x1a1435380b10106)) (q (w 0x88c6048dfc828f 0x51c0ff828f02db 0x9ec0418c4d03ca 0x7ec66a41478162) (w 0x149c2f382439ba2 0x30241f7c2dd0c12 0x8bc02d830f043a 0x65c1bb840f0822)))) (q (q (q (w 0x53c2308c4d1772 0x73c0398bff051e 0x1cec345827b028e 0x1bfc367869d0d1e) (w 0x51e05886850e22 0xd4417183270de5 0x6543a282630c12 0xbf40e48c6b0472)) (q (w 0x151e367827b029e 0x16c317810b19bd 0x1d141e784110c12 0x1cec3458c4d1772) (w 0x42e342869d0d1e 0x118438cc3e90c95 0x23563428de9184a 0x18bc49982370de5))) (q (q (w 0x1d14085860903ee 0x72414688d50722 0x2c4345868504f6 0x37f4086810a92c7) (w 0x258c14782f5060e 0x1a2c13d8547032e 0x42e05886850d9e 0x65c2088dfd1ba1)) (q (w 0x31345dc805b05ea 0x2fbc147814f176a 0x42c0e7807317fe 0x23640588075028e) (w 0x1a2c39d869d0d9e 0x9ec451868f0d0a 0x37406d80d5035a 0x201444f880280e7))))) (q (q (q (q (w 0x18642dd854280eb 0x8141d6807e8217 0x51e4d7894680ff 0x44c62f81850265) (w 0x2c141e783d10816 0x1b1406d8db108c2 0x258e06e80d50d0a 0xb1c41b84810f31)) (q (w 0x362c3de80fb16c6 0x2c141f08cdf02d2 0x15140f2802708c2 0x31342058069135e) (w 0x344c04f846d01b6 0x37406a86850d4e 0x25de30f8c3c92d3 0x268e41b87f31076))) (q (q (w 0xa9c24c8123069d 0x48e11c81850c0a 0x1734379828105b5 0xaa412486f285b7) (w 0x1eda4f2c281054e 0x27a443487d3167e 0x1fcc3058c3c9447 0x238e51188e30c9e)) (q (w 0x18ac4718663106d 0x118430484a3101a 0x317c102852f0a52 0x222294c5a3013e) (w 0x20fa331c12d0252 0x1ef407d82c71b12 0xc4404f81ad1b16 0x9c031846d00e6)))) (q (q (q (w 0x31342e98a1c91c7 0x182253fc68f0f16 0x14ac563c2ad05c6 0x20325b1c28103ee) (w 0xa8c0d68a231b12 0x11b40398311013e 0x225443d4a2380c6 0x22563e58855106e)) (q (w 0x1cc188809f1446 0x288e0d6806308da 0x18b429785d10c91 0x31340f28d3303fe) (w 0xbdc3794b8b88da 0x80c0e5852f03ba 0xb1c07d4bdf840a 0x1f42612c8b11af6))) (q (q (w 0x30943e387cf01ce 0xe447068bdf004e 0xe1406d84691716 0x354342809f08da) (w 0xdb45f7852501ba 0x39e68984b708c2 0x2e2e6268a3f14fd 0x28a63dd8a290fa1)) (q (w 0x18240cd88c70265 0x21c15582a906a2 0x11841d683ab1a8e 0x8ac10c8069135e) (w 0x1a9c03f81db0452 0x1b7c34286cf0d8a 0x18c45ea407f8d16 0x351c15486090912)))))) (q (q (q (q (q (w 0x36cc23083ad06de 0x1fc36f834504ca 0xe1c345838b0e8a 0x11b403983111a26) (w 0x18c06a80db01ba 0x66c09946a7835a 0x1bcc12d8223044a 0xaa430488c70c62)) (q (w 0xdbc5ea8d4703ba 0x1a9c4d78461075a 0xe1c1c5874500fe 0x1cc1888d1301b6) (w 0x1a1436786c508da 0x6b406a868b0dbe 0x258a03fc06301ba 0x7fc37983eb0452))) (q (q (w 0xaac1938323160a 0x1a146d88d0b08c2 0x1d5a112c0dd01aa 0x31344b481e50432) (w 0x11b458283cf07d6 0x37406a868b0dbe 0x182410d876c875b 0x37443a282a903b6)) (q (w 0x1014208839119be 0x4b42548129135e 0x11b411283ad08c2 0x1a2c36f868f1a26) (w 0x2c12112c0dd01aa 0x36cc2058461079e 0xd14131826518be 0x1fc11280dd01aa)))) (q (q (q (w 0x18c23680730622 0xb8409943ad835a 0x96c1408c09055a 0x102c0f28c5f00fa) (w 0x2c141e783eb189a 0x25da03ec68508be 0x20ec41f86350ce6 0x1ef46c783910fe6)) (q (w 0x1f4230880d135e 0x89412583ad112a 0x37406d80d500fe 0xc440d68d13013e) (w 0x1fe031846d00e6 0x12dc223862d0ba1 0x7941858756844b 0x1f41e78d0711aa))) (q (q (w 0x11841128c81160a 0xc44689807f096e 0x1a3c39d846d00e6 0x6b406a868b0dbe) (w 0x51a03ec06301ba 0x48424c407f870e 0x91c1568cdf0c0a 0x1d4c53f843b048a)) (q (w 0x313450e81e50d1e 0x48c471816905b6 0x34cc0ff8c5f0396 0x79450e8521191a) (w 0x344c03f8685189a 0x117c0d680d501ba 0x18c23680730622 0x369a090c07d06ee))))) (q (q (q (q (w 0x342c15583270646 0xb1c52682988247 0x38343de8d7b028f 0x103c1c885ef0246) (w 0xe141b68121080a 0x1fc2928685013e 0x1cc1888d1300fa 0x18c06a80dd08da)) (q (w 0x14a45594121835a 0x77415582a90396 0x198c66f8dd115ca 0x101420784110bde) (w 0x4940948db1135e 0x484230812f025a 0x1fc34280db0546 0x1cc1888d1300fa))) (q (q (w 0x18c06a80dd08da 0x2d8c5f44121835a 0x28fc12e85e30de6 0x1a146268b8b143a) (w 0xd4c08f8daa824b 0x122462f832305de 0x1dfc345826304ca 0x363c6bd411f8d1e)) (q (w 0x288c1338e0d0f7a 0x4941c8811f112a 0xe1406d836d06ee 0x1f403f8525013e) (w 0x11b403983111a26 0x6b403180d501ba 0x146208fc1210496 0x20cc33984f10902)))) (q (q (q (w 0x1ef46c788b10fe6 0x4a4635880d112a 0x47c23084a3025e 0x27c06d81210496) (w 0x344c03e807f0d16 0x37423680730622 0x47e0d6806301aa 0x1a1409185ef01cd)) (q (w 0xf54207840500fe 0x89406a80dd0d1e 0x39e2368bef1a26 0xab4090c6050c85) (w 0x77411b852f0247 0x96c2448a771bfa 0x2a4c0738a571bca 0x1fc08f84b708c2))) (q (q (w 0x344c342868b00fa 0xc4406e80d5035a 0x1f6031846d00e6 0x26d41a282651b65) (w 0xc4403e801508c2 0x1fe031846d00e6 0x36543f9867316b9 0x1fc40688951162)) (q (w 0x27c06d81ad12d6 0x128c4da824b015e 0xc4403e801508c2 0x1fe031846d00e6) (w 0x1d2c3178c310df1 0x1cfc1ea87090c12 0xf8c03f8de9094e 0x26d41c383b90852))))))))) (q (q (q (q (q (q (q (q (w 0x7940ee801508c2 0x4c00482010552 0x11b4039831100fa 0x331441e407f80c6) (w 0x35446bc80e78fe6 0x98c1328c710f4a 0x47e251846d070a 0x47c4068d931b35)) (q (w 0x2bc06d81ad00fe 0x2410081e5136a 0x5423084a30026 0x11b4039831100fa) (w 0x98c189407f80c6 0x1c5c3a882e90882 0x2a6c3bf877d0922 0x179411385b715c6))) (q (q (w 0x23843648d34823f 0x47c6608a4f0c82 0x89c23083870772 0x1e940738836823f) (w 0x128c131826518e2 0x19cc19f849681cf 0x16cc44a8d950fe6 0x92c04f896b01ce)) (q (w 0x39c6a8412d8946 0x20ca073c4a304c6 0x22c46cf88370212 0x1694073880d1b36) (w 0x2b64301811f025a 0x128c03f8cc7150a 0x77415581e50552 0x26d4057820108c2)))) (q (q (q (w 0x1f400480150026 0x37423680730622 0x18e0d6806301b6 0xa42039cb9708c1) (w 0x2f5413f80551b5a 0x2e9c232807d9752 0xe1c25284ab082e 0x11b4011807300ff)) (q (w 0x39c256807281cf 0x148c633407388da 0xa44393872d05da 0xc13f888d06f6) (w 0x11b401183470e92 0x39e22f84ab094a 0x39c01180d511b1 0x39e22f807308da))) (q (q (w 0x4265828d5b194d 0xb74304888b0e89 0x1cbc0e48717061e 0xdec14882930e62) (w 0x375a08fc00304fe 0xa4c100827d046a 0x4240e688a31b7a 0x39c08f8b051ab6)) (q (w 0x11b4011893908be 0x39e25584a500e6 0x80c14682ab06a1 0x6445798c5f029e) (w 0x1a2c342876102fa 0x11b401180970166 0xa3c67a8af28213 0x9f4176817d0696))))) (q (q (q (q (w 0x1a2c34284890ec2 0x11b401180970166 0x39c23280730212 0x7fc4f181f28213) (w 0x44613e828b0222 0x1db417382e302b1 0x319a088c1110c12 0x8140f9828b043a)) (q (w 0x4440bd8c5f0406 0x1a14362800715e6 0x44604b86830dca 0x47e4318d8d10f9) (w 0x26f408f8af7170d 0x86c6f385eb15ca 0x9ec304862b0eda 0x103c20887450222))) (q (q (w 0x128c1c2888d080a 0x8c04b877f0d16 0x96c700411188da 0x1b94342827d0516) (w 0x5ec0a1411f8d06 0x86c10e81591bce 0x18243b682e705c6 0x1bfc3bf8af3023e)) (q (w 0x25c34587450d0a 0xbfc1718cf8823f 0x47c13d86090eda 0x103c20881110e8a) (w 0x42420b888d080a 0x25c0598ba70d16 0x24e425280e708ca 0x39e039846d0046)))) (q (q (q (w 0x4264288def10b5 0x37bc4dc83190fc1 0x2c141f085088223 0x118c23080970166) (w 0x1cc236802301ce 0x308a073c1ad00c6 0x2cc5d3840507c2 0x12b423184610a12)) (q (w 0x11b4011807301ce 0x2c8441e407380c6 0x31aa073c839107e 0x1cf4283860905ba) (w 0xe1c1dc80551752 0x2c2415481e516da 0x11b4132838501ce 0x2400982050402))) (q (q (w 0x129425181ad1a26 0x18c25784ad0956 0x156039831108be 0x2e8445b82af105d) (w 0x6d43f6411f8bea 0x1ef4163836b1362 0x2b94073880d1572 0x2400982050496)) (q (w 0x1b44287412d9a26 0x281c6458405081e 0x794096825d04ce 0x804236811f01b6) (w 0x40048013040a 0x12ac25281ad1a26 0x154039831108be 0x18c25784ad0946)))))) (q (q (q (q (q (w 0x540c48d1280ab 0x142a08fc4610a1a 0x2bcc582817107c2 0x8c00a80971b86) (w 0x142c0c38c5e825b 0x2c141e783e10816 0x8c689812d172e 0x25c230846d002a)) (q (w 0x1cc1888063035a 0x2e743ed405580aa 0x1f6c5f2883c80e7 0x11b400a8d10825b) (w 0x8c6e9414388c2 0x30e46e3417188da 0x1cec3bf86911772 0x1a2c08686f71bfa))) (q (q (w 0x8c413f827d0d1e 0x12ac256837906e6 0x11943928293052a 0x2bca123c1cf08c6) (w 0x53c3b082af82fa 0x11b4011868b0d0a 0x64c06d8d5c85b7 0x143c2f7826718be)) (q (w 0x103c1c382310b6e 0x1ddc5fa8781080a 0x24e4255845f082e 0x1a143678ba70efe) (w 0x29416d86830dca 0x11b401182470166 0x34c46ae42e1839e 0x37ac42042e7840a)))) (q (q (q (w 0x4ec33b805e868f 0x1f744268ddf036a 0x37ac4278deb0f86 0xcc41a38159020e) (w 0x1dc62e821b0432 0x1c40bd850b1772 0x73c57982e718be 0x1a1438e877f0e76)) (q (w 0x1de01186830dca 0x216c49e8d8d10b1 0x5ee6c6881682b3 0x21943fc833f178d) (w 0x2212173c81902f6 0xb9c44386651b1a 0x1dc06d8bff02b2 0x27c1c289390a4a))) (q (q (w 0x2cc05282db174e 0x73c2368023048e 0xb842308377128e 0x1de02a81ad00c6) (w 0x2ee462f8dc117d1 0x251c03b85090872 0x29405981cf05c2 0x91c5d3877f0e76)) (q (w 0x8c0d6806300aa 0xbd4223407788da 0x10145dc810d07aa 0x280c4a385090b62) (w 0x1cec03b84ad17de 0x91c0598ba7014a 0x6b40e7846d0046 0x143a03bc05500c6))))) (q (q (q (q (w 0x28641748313069a 0x1c5c0f980db0556 0x1dd43bf86c10dc6 0x28ec54e8ae3080a) (w 0x56611382350046 0x1cc2fa8c0f1741 0x1bbc50c8ae6848f 0x64c36686c30e1e)) (q (w 0x143c12380db0556 0x56413282670bca 0x181c30185210b46 0x2a141008235044e) (w 0x2400981d1198e 0x129425584af1a26 0x15403181ad0946 0x56623680770622))) (q (q (w 0x3232123c2c70531 0x10145dc8c5f024a 0x5c42868509030e 0xde4689868f0e76) (w 0x6b40ac894708c2 0xc4404b805500c6 0x496236802300ee 0x14241bc822518d1)) (q (w 0x12b45f784610286 0x25c2368023024a 0xc4402a8063035a 0x35fc25c405580ee) (w 0x1c2c347875b039a 0x136c06980d907aa 0x2bdc40c40639bba 0x19a443c40778c6a)))) (q (q (q (w 0x56603b81258cd6 0x33c2031c4a300c6 0x146c3db88690852 0x5c63378b2311ae) (w 0x1e1c3db81571705 0x6dc0e081ab1306 0x1f4c443817102d2 0x1334235806310f6)) (q (w 0x9f424440638946 0xbec596816f069e 0x1d6c50884b90642 0x19ac39e870b0c46) (w 0x56443a8ddd1092 0xe3403e42258946 0x2c74031407d90d2 0x18e232846307ce))) (q (q (w 0x21fc3ff86691545 0x2b0c03b42db9092 0xb9e40d82e185b6 0x18c26a84a3099a) (w 0xedc1bd406388c6 0xec59187b08623 0x189c3f383b9036e 0x1dc43a87cd10fe)) (q (w 0x136c11283e3024a 0x117c24682e109aa 0x89605884cd0946 0x2f52189cdef1bd9) (w 0x42a198c36f071a 0x1dc6f8834786da 0xd3e0588125102a 0xeb63fc8aa31085))))))) (q (q (q (q (q (q (w 0x135416d83471031 0x13341128461069e 0xf5406c8ba6844b 0x2c62205c36f069f) (w 0x136420544918902 0x10a44e4440b89b6 0x128c591851b0f6e 0x2e3c402840b08c2)) (q (w 0x19bc0db849110d2 0x125e05887ed099a 0x125c43d84d51ad5 0x142e3e9884f110e) (w 0x6b402a8063044a 0x134c3ae8d4c80c7 0x16dc54382fb0efa 0x2c746dd829515b2))) (q (q (w 0x8960e784630e4a 0x1ff2294c4c51bb1 0x1f522e8c8471546 0x124429485e38356) (w 0xd3a1d6c3ad0ba2 0x1eea1a7c4db09b2 0xd3c1d687c31546 0x2c4266837306ee)) (q (w 0x213455188028a53 0xddc294834f0bcb 0x14a6266812514a6 0x19a43fa8aa51001) (w 0x2a8c6a5884a8beb 0x31f43428ccb0bea 0x13343348a5306ee 0x2cc294881909aa)))) (q (q (q (w 0x6c1004529814a 0x175c2c7855a8c4f 0x31f43428ccb110a 0x21ec29283770cca) (w 0x2b6417c8a868cc7 0x198c23087770f02 0x125c43d84d3099e 0x1f4c42788870c46)) (q (w 0x29405981cf0a52 0x8960d68055044a 0x18a313c0210c4d 0x42c40a4063844a) (w 0x124403e8170844b 0x21743e9887b0386 0x1f61b68ae5044a 0x198e443807710fd))) (q (q (w 0x198c03e84d505cd 0x119458e84a307ce 0x1f657284cd08c6 0x284446786231bbd) (w 0x377452a86190b76 0xc4c6dc42e79ab2 0x1334173840b1b46 0x21ea173c36d0162)) (q (w 0xc4e3e9884f092e 0x2052173cae505ce 0x128c189849780ee 0x2b9440c82e708c2) (w 0x11841a385e485cf 0x133417082db0946 0x1f417384d51ada 0x1a143bc407d95ca))))) (q (q (q (q (w 0x2b641bc827f1b8e 0x73c23184650526 0xb9c294850a85cf 0x18c03e81cf0c4e) (w 0xd42031c1ad00aa 0xbec3ca84dd029a 0x17c43b185011a7a 0x36ec1f38a370e12)) (q (w 0x34342318465163a 0xfa42f8407d84ca 0x24b4189c3e105cf 0x2cc686840b068f) (w 0xfb4671450b89b2 0x142c23085299a7a 0x142e0588d0d09b2 0x188c33082eb16f9))) (q (q (w 0x17963fa863511a2 0x146c214809b0be1 0x1f0a04dc6190356 0x9942f2809b1a1e) (w 0x343c3ee409b8c32 0x174404d84c50dda 0x26c33588128137 0x26e6ee80b1099a)) (q (w 0x14a6686848d0a51 0x994285809b1ad9 0x285c17383d48137 0x17c41f48a3685cf) (w 0x72414683570a0a 0x34341738ba70c4e 0x142e267807d04ca 0x2e9c1ab828d0c4d)))) (q (q (q (w 0x142c23084170a06 0x142e03e82651a1a 0x1540d6807d0136 0xcf453a407d80c6) (w 0x212442b809b8c46 0x9fc06c868e8bcb 0xf5414a8291039a 0x179430c86528cc7)) (q (w 0xb0459e46a78c6a 0x1f4c427887b067a 0x198c17586a710ba 0xf9c25184cd09b6) (w 0x9f450785508da3 0x7340e4860704fe 0x172414a82911096 0x184417586230c3e))) (q (q (w 0x356452a86a714ea 0x128c36886a9099a 0x7fc14386088da3 0x17a42e682410e8a) (w 0x1be43a38a3704a2 0x34f438582f3060a 0x136c4c5866307aa 0x19b46ac428787ce)) (q (w 0x2174339887a8cc7 0x2c7436882870cc6 0x2842143c46308ca 0x211a331c6231bc6) (w 0x377c3ee86a7098a 0x131428c46638cc6 0x19b433588548d4f 0x2c435486630da3)))))) (q (q (q (q (q (w 0x1fda143c4cd050e 0x18d4336884112ea 0xd9c2d18b0a8cc7 0x1fd46ef81a91482) (w 0x184431185c90f86 0x1c2e68e8a5514ea 0x13342f2861914da 0xa1c26a89390d52)) (q (w 0x1f40318055035a 0x1f613f868e80c7 0x1c9414983791732 0xa1e0e7846308ca) (w 0x9fc2f2c4db15e5 0x1194149828706f2 0xd3c5794287839e 0x2940598377069f))) (q (q (w 0x1aa60e78627050e 0x2b642468c7d0971 0x1a143af86a908c2 0x2c405980a5174e) (w 0x18c0e78627050e 0x19fa031c055035a 0xf9c25c875501aa 0x104c2aa87448d53)) (q (w 0x19c1ea81dd0c12 0x6743478bb30e8e 0xbcc06a80070d16 0xa4458e80dd1146) (w 0x118c23283e704f6 0x1a12033c8db0392 0x1aa463e870f81aa 0x119458e83e700ce)))) (q (q (q (w 0x19e06e88a308c6 0x20c191808b076d 0x13743b6840d080e 0x1d0c30484930ed6) (w 0x36c0a781c90472 0x1a143458ba70162 0x9ec06e8067014a 0x9142e9408b9146)) (q (w 0x1d140f28c8f0aaa 0x124c693860918e6 0x1e2c13d83d307a2 0x1824171876c8d53) (w 0x9ec49985550e86 0xa3c17286088e5b 0x1cb40f281f90e86 0x101c2098083076e))) (q (q (w 0x1dac13d84dd081a 0xb9636886108107 0xb9442e8ce710f5 0x323c2aa83210b92) (w 0x1824639874503ca 0xf4c1e884931a4e 0x2e9c05884cd0106 0x9ec06d80a50d16)) (q (w 0x228c02a80670116 0xd42041c06301ba 0x173c39682ab03ee 0x7241468239072e) (w 0x1cec345850b029e 0x11841b784cf0f16 0x31f45d384d3082e 0x228c03380a50d0a))))) (q (q (q (q (w 0x215a045c27b01ba 0x22d444141098212 0x42440a8111139e 0xcfc2eb8c928223) (w 0x217444389e9110a 0x7dc2f58ae50222 0xb8c2ea828f1266 0x18ac3b6821d05ba)) (q (w 0x9ec15187430c12 0x99c0c941118f16 0x9142e98a0b0be2 0x4440f28c8f0aaa) (w 0xf841f4808b08d6 0x105c230836d06de 0x135426984cf18fa 0x1a143c586cb0106))) (q (q (w 0x2c40528ba70cfe 0x15426681ad00ce 0x19e03180dd1146 0x16c6e881fb0569) (w 0x1bec34d843b045e 0x131443b40838cfe 0x182c30f86530fd2 0x17a2045c6350cc2)) (q (w 0x20c2f3843d04ce 0x2ffc0ee8c2700d2 0xddc34186a5039e 0x19fc365819706e6) (w 0x73c0b6869080d3 0x182429380688107 0x1e2c3a983d50926 0x9ec1b9808306ee)))) (q (q (q (w 0x16c1f7830e80d3 0x101c20a8413045e 0x65c04181dd00d2 0x9ec1b9837701b6) (w 0x1a6c5d380b1039e 0x19fc38686fb0d96 0x123425c4069814a 0x1a4230408395b2)) (q (w 0x1d7c05881cf0106 0x105c55b4069974e 0x53c03484d318fa 0x2945d3868b0d0a) (w 0x19c0e788db051e 0x18c13d88a301ba 0x16d2031c055035a 0x1a61ea80679a1a))) (q (q (w 0x19fc347824d0eea 0xa540e68dbb0f1e 0x21ca041c29104fe 0x1cf4470802f0912) (w 0x9343444111925a 0x842da82030eea 0x101c2098b690036 0x191404181118222)) (q (w 0xa440e6860504fa 0x20e17e8dbb052a 0x1a3c0a7c5e507a9 0x34c26e416d84fe) (w 0xf54384868f0ec6 0x15540fc83b6856b 0xb76398874306f6 0x7e60fe81f90491)))))))) (q (q (q (w 0x1c9c29181e10aa9 0xccc0fc83b706f6 0x136c16e87230df2 0xad420384150826) (w 0xbd431f89f10c12 0x5b414982910392 0x12cc04184ad13c2 0x5b62328b1d08c6)) (q (w 0x80c128824f0881 0xbc3a581df076e 0x24b438488e1071a 0x211c61d885483f3) (w 0x354468288ff1a86 0x1cac6f2825b1032 0x841db820306f6 0x103420384db0036))) (q (q (w 0x189c0e4827d03f2 0xdec397874485c7 0x6c01083b70aaa 0x7e430484070826) (w 0xa4417a863f13e2 0x5b431381c905c6 0x20c25684a313c2 0x119458e84630966)) (w 0x107 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,220453289377796),(12,8412530502476195242009),(21,756661917841694745),(25,454899300049461268),(42,756661918311833641),(49,6198664512300646834217),(50,8892371093253319286929),(51,7383066998093533333897228340035628),(52,67798010852028803051428063349951561772),(57,702596729866190876),(58,77379702055000813918355486),(59,1153060608197492848),(60,292768064599228445),(61,468396903785209861),(62,1842001388075270148),(63,2515266408180546820530210968346630),(65,170158465452890630906795381546090743627780),(69,633901772863415482060831981596),(73,38552277361872608571644550915801882760),(77,139103120662711),(84,238708374114467845),(113,1139543211305844895),(115,8117378108542367334452),(118,1139544862318362812),(128,7969898764534040174740),(132,76471790079054897262166080),(133,139104396026052),(134,141574579910033237399801658761354114285572),(135,46857761528237877659098425386554589202),(136,9957639679195832899096346112560873739695647940612),(138,990912328638914717),(140,14161248411),(143,240188780772717475583792185365),(144,68726725247027),(145,4612172457768839995430),(146,141304223629408),(150,5192923331761019234943369325477916),(161,28413151353695104925892629),(163,869294244153688188),(164,1863596898966022293264608860182180866821342892512690421772),(167,67792554836798560438877809508639358980),(169,8117436655333630443544),(172,1139536614570983520),(175,7010478906672380321934),(176,8191282198221881032848),(179,8191336257910083887246),(184,343044673413770864457645111736211406897193),(189,132504641650790),(193,53328260309000),(206,3689673084911405285380),(214,92365956767769),(220,17282032998587809092419628023616159748),(232,3837377657284981858309),(267,8892235973168326844552),(271,220455974060076),(274,139104395755620),(279,9500652770470268142757704431429170540243304103940),(284,2089249138005804045391750877986820),(289,1024524052702368402263965270482673906770268912863078198956494864564228),(291,869298094323474580),(301,1783457341564592145),(321,14351828127814722674706),(323,17282012703808778759748254153889185798),(334,436899746759057433),(343,240180014658329502998201417732),(345,855784546662293606),(346,237713202851814649544885452804),(365,76472970805783603494436894),(366,4549501762023684765097791026357398361197551620),(367,14905252968024146075666),(368,76472749435847519725076510),(371,1010193228048634083570570797104),(379,563009333223710749),(383,1837536825943236669),(392,6571758233337409888185670548127748),(393,508963937665458224),(408,3320805786572240232466),(409,1432179870104207390),(411,1139543211641372853),(419,2292169806967276372622573484507140),(423,15786347207764602111465161280565854212),(440,4612154448320548937801),(460,57181383442509),(470,42540427911501231769217060709513543708),(471,544751650300133738586910736408),(485,70125630574459423940616337),(490,224306412503116),(508,134155989721293),(510,8744770122914773704864),(517,28715198278116977867481109),(523,224306882388046),(525,9445746396616225054880),(531,179776191578188),(546,9445818460806728720560),(547,8389353532),(549,77380144799411770892746909),(568,122060287959238),(571,123709488226505),(580,1819489987478298665),(584,77380144799411770624311449),(587,1153060607592628324),(591,247606143699950350403966746630),(607,1139531116677685405),(634,1744440747103489872843257378029572),(635,4169419059958408093734),(657,213861857525859),(660,307043285734533586578026397724),(675,20290020375252089461657287828024264153279353507423578610515972),(683,131407277523143),(684,130857454854342),(686,1071984270166859976),(688,106115020038268),(727,3837386691975785865248),(729,475406455328093235577469763608),(735,77380587633871627650564301),(744,77380587516765932978880542),(748,3837386668332527419400),(753,8301759998481479745564),(762,76473450421154808844435486),(766,633901471333153050184327495884),(776,140753462083774),(777,14161526967),(787,57177356402695),(793,1139536614638780605),(806,980482667105622808142469709860),(810,1153060608667254972),(812,32989308690457),(817,77682819034719982908260382),(818,1135032463845720133),(827,1139543210634780829),(831,213856219611140),(832,6509797396),(833,216055242866692),(834,218254266122244),(835,3726571104149598183449),(836,213858904293420),(837,222652312633348),(838,3318039),(839,224851335888900),(840,3837377660034230853670),(843,3318025),(844,3350793),(847,3285261),(848,3318029),(849,563007134804353069),(851,77380587521269540660183197),(852,37272796654931909973070385466199507667180755001348),(853,8117436686674409259032),(855,3252501),(857,3318037),(858,3350805),(860,66497561465179073204191284),(862,833250047998459944),(863,16617317571323426640533852214314336262),(864,3186971),(865,3219739),(868,3350811),(872,141304223498304),(873,3318049),(874,3350817),(876,3219749),(877,3252517),(878,3285285),(880,3350821),(881,3186983),(883,3252519),(884,3285287),(886,8302030215556687446044),(887,216057927548972),(888,14646976032994075500562),(889,217707194990636),(890,14757656497436332810258),(891,222105241501740),(892,224854020571180),(894,1153054011261960382),(896,3285297),(897,463926292258414633),(898,213861052039244),(899,3837170491702525632548),(900,216060075294796),(901,348491185511865307375418088334267290714136),(903,1787976884512931844),(905,1787951594202193945),(907,3350845),(908,563000536124137532),(914,3984965149811403989012),(916,3219781),(917,3252549),(918,67793143076199806729074547564778790950),(919,3318085),(921,3187015),(923,3252551),(924,4415689118737930970432831653042667662799323140),(926,222657145061452),(927,218259904036963),(928,217709342736460),(929,224307217989731),(930,222108194734179),(934,4612140932571918204965),(935,4612176966318350024741),(944,1783478785061609504),(946,1139536614571647133),(947,3318111),(948,9003042540045457915964),(950,1837536825943212090),(951,1819522427433730106),(952,4612172464368527114300),(953,973058653942692927491902128172),(957,8412584591855708831772),(960,3837377668281373466665),(962,37782769240639187515318308),(963,1134992872366907445),(966,18135842856281024290144260),(968,1040457421293019305),(969,32989040254996),(970,292763116058705949),(971,72846082639502610793832584),(972,8486403092793753395252),(985,13422600261),(986,306290687690516009587354968903842972024848),(991,833201119059836952),(1077,7895931627206777421888),(1092,292766964819157021),(1094,56631359103055),(1095,1080990366620786742),(1096,8302025743848535761056),(1097,32989040255001),(1099,1098984424098472089),(1100,972895731106570438),(1101,9445858996502916497566),(1102,140753462083795),(1103,1153060609002873052),(1104,122060287959250),(1105,30240126869509),(1106,9297884160865784561694),(1107,8302007711854551572616),(1108,833265447134036008),(1109,495453140528439366),(1110,1139544860908855484),(1111,3505286745255513260062),(1112,869283249036984350),(1113,9224480044422792798398),(1114,1139537714217492639),(1115,139102986444981),(1116,8302025743849005523104),(1117,1013430876934512799),(1118,508967237945262128),(1119,57181517660167),(1120,12349530271),(1121,8597047484457519939624),(1122,833250047998476328),(1124,17531416866987303042596868),(1125,9076811512392851906713),(1126,8006751703237483102272),(1129,7121168378863580069916),(1131,77380144799410671112683673),(1133,30240126828564),(1134,42041906573270440252408935167459459104),(1135,118761685827743),(1136,3320765255823988736044),(1138,9445602261634255151257),(1139,12752191671),(1140,123708011438222),(1141,77380587615845131224531102),(1142,9445872513898734067869),(1143,118761685926047),(1144,833250047327371304),(1145,6825997952930667626524),(1146,8560316189677018726536),(1147,9445872508949925167261),(1148,8389402692),(1149,1139511323186667673),(1150,6641553030194527731764),(1151,725165861937872960),(1152,725165861937872926),(1153,1153060607592603709),(1154,972895730301075639),(1155,1139534415481462938),(1156,905324691513737328),(1157,77380587521269540660576461),(1158,1507511),(1159,77380587521266241588428957),(1160,9445746394416664535193),(1161,9445872513899069612189),(1162,14429913271),(1163,14429913142),(1164,77380587377133459179020441),(1165,454896551270359060),(1166,563012082607030332),(1167,7969898751338826858641),(1168,508942496047562769),(1169,887266306565939270),(1170,1153060609338491102),(1171,3320765255821304053764),(1172,2140029502323630850052),(1173,32989040255012),(1174,30226466255621554296102916),(1175,869295895300251801),(1176,139103792046285),(1177,34088551882790),(1178,29140413874201),(1179,1139545962031309010),(1180,6509994013),(1181,454903698095939604),(1182,1026930679088717888),(1183,8855464076159572877366),(1184,4169401060404647960601),(1185,563017031214440493),(1186,508960090515308561),(1187,6778749001),(1188,98966515687445),(1189,77378373754336014710857885),(1190,1026930678283411508),(1191,563017029805154357),(1192,1026930678417629238),(1193,4169401049959085973512),(1194,30240126828569),(1195,125357747904517),(1196,134155989721157),(1197,54429986775078),(1198,328785314934104084),(1199,88512363921416),(1200,508962288599375942),(1202,1613844),(1203,72846340826363998915141768),(1205,5608368697541545656344),(1206,7121298997546894991409),(1207,53332622442525),(1208,1153060609338491070),(1209,819741999438938137),(1212,68723033915421),(1213,292764215905927199),(1214,1220700),(1215,563017031214735452),(1216,68009493773195773224362132),(1218,68010194889103605864071327),(1219,68010194893611054185111712),(1220,562985690770677785),(1221,1824010081726464031),(1222,6641386365669414961182),(1223,8388845588),(1224,23576857594774246954082331),(1225,4665518777507808689520197888180360),(1226,8523409192380991725769),(1227,1139534415212847287),(1228,1076487316615069748),(1229,9445859000901164318879),(1230,134156258156613),(1231,864792289363886105),(1232,77380587521266241387438240),(1233,633900865099094531538120245278),(1234,1026919675986346004),(1235,77379554463065167451390111),(1236,869299743522979870),(1237,563017031214735420),(1238,4169432575156343152648),(1239,3431445694425239535622),(1241,896273507364388902),(1242,468400752277233669),(1243,12953518263),(1244,9445872513900143747260),(1245,307038147467718261842412470276),(1247,130857387614406),(1248,15973810407),(1249,123709555400902),(1250,127558852731081),(1251,1085494519158988998),(1252,3837283095438514528273),(1253,508966136420106257),(1254,131956697014313),(1256,495453140528439334),(1257,123709555400914),(1258,101167217672253),(1259,1126035161672564847),(1260,9297992278594801811480),(1261,8486367012868504215616),(1262,56631627399206),(1263,8302012213254752370740),(1264,8389042205),(1266,119687714673270524670738446),(1267,9445840982104407130316),(1268,1135007172259709015),(1269,16040198287),(1270,12953510069),(1271,100617461948569),(1272,136128899390811753019257731592570915749892),(1273,508942496181780497),(1274,810733703222796349),(1275,633901773896676373164203933900),(1276,1085494516138713224),(1277,562985691240456221),(1278,16175128745),(1279,1085494519158726825),(1280,4612194980714644938793),(1281,4612172464368527310884),(1282,563005483657699353),(1283,4169432588350818648072),(1284,77380144799411771899830473),(1285,62128917159968),(1286,103366442524693),(1288,1153060609338359998),(1289,218256749305860),(1290,563012082607079492),(1291,1837530776884428881),(1292,1270064574955225115),(1293,4169459613798752714829),(1295,53332421115935),(1296,14429962423),(1298,33853465129440271045066768),(1299,508942496047636512),(1300,557131355285986018381894238232),(1301,14967037982),(1302,1098984424299995164),(1303,6509797401),(1304,74356907868128919269482655),(1305,6174285849),(1306,9335160520959879397580),(1308,1842002486311985160),(1310,1139543212245295132),(1311,468430992873758767),(1313,16510279839),(1314,6510305348),(1315,9334872255941459755036),(1316,170159794680888893517021132847169688403996),(1317,1139544858291314836),(1318,106115557138556),(1320,77380587588827933520355534),(1322,106115690315806),(1323,68725651152941),(1324,1098984424568447157),(1325,139102650900639),(1326,1810452),(1327,549499084701474866),(1328,3837386691973973729321),(1329,19345063877848428137775132),(1330,9335065894779699314712),(1331,120959232548988),(1332,468429891953041416),(1333,454907547728814105),(1334,17249050688),(1335,6913040391),(1336,4169450606599095320655),(1337,83566507835416),(1338,1139545960554700990),(1339,33852284393686771224117264),(1340,10603651097),(1341,10469187605),(1342,4462605536486921704839345655513116),(1344,68725651284027),(1345,33853243727977340482420752),(1346,3984965149810598518789),(1347,37480832969667857997201452),(1348,67076786446391),(1349,4612194982366664204324),(1350,563012082607071292),(1351,436901396495933460),(1352,1139544859096817812),(1353,68725651234845),(1354,30224768984008543076139012),(1355,1126030763626258622),(1356,3837206524347902402596),(1358,13429788193594314162225),(1359,1139545961830138078),(1360,19647221428669554555518988),(1361,1153060607727427743),(1363,8389271629),(1364,19042574141505591390339090),(1365,1139545961628680382),(1366,92369178132567),(1367,67077122334770),(1368,486445941273698340),(1370,16510279743),(1372,869298644079050780),(1373,626464157476698031525408014364),(1374,12027664488512367419431),(1375,1139516820879220884),(1376,66498484090639526938181777),(1378,3837359659931050475552),(1379,441385202766725158),(1380,105007051849766),(1381,132506655056073),(1382,12953575454),(1383,31435871794158843363450912),(1384,486445941273698372),(1385,277331515718272867916317237309),(1386,139101174431925),(1387,139101174423733),(1389,127555161366537),(1390,463906499438460975),(1391,468430992672694351),(1392,120411020517574),(1393,307042983687456031321362907180),(1394,141295566585920),(1396,722988418740655753939327975428),(1397,55531511422981),(1398,4990022465304342219277384483831846),(1399,563017030878896181),(1400,131407076196551),(1401,1992383481144800231428),(1402,77379554490087314904653984),(1403,9445872513900143747292),(1404,468429891483254792),(1405,127558718357613),(1406,1080989266169634856),(1407,1139545961628442814),(1408,508960090515644448),(1409,122602056810576),(1410,30225949719762040749342724),(1411,9334921800491338236064),(1414,1076457625304793192),(1415,6174449689),(1416,224855966556164),(1417,3320805789321354485764),(1418,4169459613797343305745),(1419,563000535318634528),(1421,77380144799411771564171424),(1422,6376087572),(1423,4563836953),(1424,139104396026076),(1425,8892344075504718184593),(1426,76473450434700800018350225),(1427,846776247090618516),(1428,1153058959735447774),(1429,53880163885111),(1430,35737685082141),(1431,5132016674272133992992610159100052),(1432,77380144655275689680035993),(1433,7969862727490012913812),(1434,869298094323605652),(1435,77380587633871627650441309),(1436,139103321890973),(1437,1139514621720789020),(1439,8301940144115842973841),(1440,6789163015433339699345),(1441,6789163014883583885457),(1442,436900847075991583),(1443,77379554490089513994952861),(1444,1139544862318461157),(1445,77379554490089514531545245),(1446,67076786413621),(1447,7121204408760111628424),(1448,62871263855890825760325768),(1449,1153054010657857726),(1450,76472860125378542650794137),(1451,68010268698602297154412704),(1452,9445818456958974894240),(1453,292766964819157017),(1455,184665178586120209),(1456,9445746396616225120416),(1458,68010194893607205894095007),(1459,68010268680583500598075549),(1460,4169459613797343305769),(1461,106113140752436),(1463,436884902144081951),(1464,135254628827351),(1465,1108007568822436055),(1466,508960088569397265),(1467,127558718480580),(1468,72846340934460285912645768),(1469,1067415241073754160),(1471,1648379043718479911),(1472,125906430894228),(1474,7969898764534040232089),(1476,30829748465705265861550086),(1478,553978492321488928),(1479,1499295),(1480,1031424932129874068),(1481,2089249138005804045390101610545156),(1482,591805464962424588981054767185),(1485,132506722296006),(1487,727940178971584252433408524294),(1489,711647912471830561),(1490,9335137998564367016093),(1491,224853684822022),(1493,131956831232073),(1494,436900845800644625),(1495,67707741933633084106899601),(1496,28110071226967416943869958),(1497,26296276646654006083600388),(1498,563000534513369133),(1499,131957436235919),(1500,12027736547755672788998),(1501,37480316321214507757486100),(1502,468429893161000996),(1503,562985691710226461),(1504,8388845593),(1505,13422600212),(1506,77378373754336013704224921),(1507,139104396042430),(1508,42041906573247772561218232999414726688),(1509,626473226744648405331644784657),(1510,1130538761300140230),(1511,9076870063036634284222),(1512,8389402644),(1513,869283249305419806),(1514,222855504012178968680335556614),(1515,8892199942722040496288),(1516,9076843046386605293767),(1517,131957302001805),(1518,67707741933638032379027604),(1520,7969898756287098986644),(1521,114905475432480),(1523,9445818456958974501009),(1524,59380540940324),(1525,1153056759436787835),(1526,138554573168781),(1527,8389435469),(1528,663629),(1529,454893802491289620),(1531,463926291520200745),(1532,594282856124500891624589729940),(1533,5192923328738667914020240177209492),(1534,31435871794153345201283110),(1535,3800484172986658922532),(1536,454892702778163205),(1537,1139545961628704990),(1538,30528955964940593987493894),(1539,633898146196781235403343790232),(1540,33539064520742),(1541,3837386668333064380454),(1542,495453140528185351),(1543,1139540462862344349),(1544,9297717489193711812632),(1545,118209782292633),(1546,54429382639636),(1547,131957302001873),(1548,255044061170355068633245335556),(1549,14462679751585358790686),(1550,3542202753600092471326),(1551,122060489285830),(1552,8389353540),(1555,1648378493358686247),(1556,15717068780756244143063044),(1557,67707741920127233496916116),(1558,468422195304538120),(1559,10773348927599706152964),(1561,3209981195394148900868),(1562,68726792101908),(1563,106115154387103),(1565,12953510041),(1566,9445859000901164343455),(1567,12953510057),(1568,12079800341),(1569,563012082606710825),(1570,2515298598550983041090666382344268),(1571,563017029805154349),(1572,7933005276386621071508),(1573,2292169807269803029477903456124964),(1574,30830486416546749686530052),(1576,1576312652513779742),(1577,30829305680793252013326340),(1578,9297992271997732044824),(1580,828759099802067089),(1581,3320765255823652986886),(1583,21761550277852453192908804),(1584,21762140573662811898560516),(1585,7969822195093232361617),(1586,4169459613798484222000),(1589,14905261978522136944672),(1590,2292159902540267738383500297412612),(1591,869299741644218392),(1593,30226798337545628379684885),(1594,215419702678525960755936960532),(1595,1098981675453817001),(1596,7933005263191407755409),(1597,1918587497650908610564),(1598,1783478785128718412),(1599,27203708962205362278154244),(1601,15503655095),(1602,563003286044024863),(1603,4612194982366663966756),(1604,1108018015458091237),(1605,30830929165428868883472390),(1606,3837386668332997222408),(1607,463904850171043881),(1608,309519165997544756920166334510),(1610,134152566505533),(1611,1098978926540300436),(1612,1139511323186634900),(1613,463926293332418598),(1614,10773132750418941878293),(1615,468429893160902701),(1616,33551012259561783922475052),(1617,25994783138088232987705348),(1618,3837386693623442481193),(1620,436884902143983641),(1621,161082346160172),(1622,8389492827),(1624,6936696433976766726237),(1625,279808000370424894123485380652),(1626,279805884750272090970706542631),(1627,1787969187931693065),(1628,2140070035821533798404),(1629,68726255525961),(1631,14905203422929881440260),(1632,68726255476809),(1633,3837377666631099293704),(1635,468429893160738821),(1636,463926292795146247),(1637,463926292795170823),(1638,119990389043690583664001042),(1639,3837283095438514528281),(1640,68010268698602296885641361),(1641,143617668984422448746939432964),(1642,413801968990553399821884927436806659604488),(1643,68726725271643),(1644,4021845109568224796722),(1645,563012082741321801),(1646,563012080190865453),(1647,9500652770468108066127486679072313332726499426308),(1648,279801652587471656092023791660),(1650,105007723020320),(1652,4612194985665400447056),(1653,67707741920127233496948889),(1656,3837283095438648746001),(1657,1787976884513030148),(1659,468430992672546863),(1661,7933005276386621128857),(1662,7933005268139679883412),(1663,139104060506341),(1664,1787958190533656582),(1668,54406237107581989438259225),(1669,292768063861006357),(1670,508963938873499696),(1671,139103321907359),(1674,10182836931263069331460),(1675,222852783928990236529997815812),(1676,42041297944978915534342101634434400272),(1677,1139545960756265150),(1680,1837524179479117902),(1681,436899746557763616),(1682,563012082808234032),(1683,123314123377391768384897028),(1684,468400752277372935),(1685,468430989316923399),(1686,8264956580673515601950),(1687,125906699329684),(1689,27204041026120537960660996),(1690,5719941592802475300182913255194652),(1691,594265624577617304826616905769),(1693,3914953216816718643463041111736340),(1694,37480242601799905253621788),(1695,72846082666534654992187544),(1696,100616588558366),(1698,1085491220019667089),(1699,722988418703555085364703068164),(1700,12282405017),(1701,1153060609002889438),(1702,12839492374438441771036),(1706,72846304040972138493558980),(1707,8302025735601191895199),(1708,9334917245206341795870),(1710,727940178934492589958258294790),(1711,105565397712926),(1712,105557411676190),(1713,310765968152494085),(1714,508966138500735047),(1715,623988276365172657641778036752),(1716,2535578529251835664260979562496044),(1717,138550747037726),(1720,68726724984891),(1721,100617393963038),(1722,4612176961917619044372),(1723,828762948830134302),(1726,9500853508487851755403542096947454462464077398022),(1728,3726535066004918345748),(1729,98959670804510),(1730,310370419296673999740329628941962766090264),(1731,1556663),(1736,8301904129064262951065),(1739,7379512865133846511646),(1740,1031430429889437724),(1742,106115020071065),(1744,42539859956990005817630623460444332184),(1746,17282032998601409581726821136954605572),(1748,8855252391033294995486),(1751,1013398437112299536),(1754,76472675473252830457069592),(1755,9334921795540850491416),(1762,72846230253987597116801177),(1770,982955827027280926587477884934),(1771,9500764294615695641006561732046626002703617163270),(1774,9335079376994097872926),(1775,9334903781686459678748),(1776,68009493813735866452091028),(1777,12819292224),(1778,1783487578738401321),(1780,217711691669582),(1781,1499200),(1782,9335047906772287815708),(1783,1139543212245459140),(1790,141569428867573553478963633728785825710084),(1793,1783461190794838047)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1884193 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc1c11a8dd71af9 0x804102860704fa 0x7340068293052a 0x2c7425980830002) (w 0xd3a041c46308ca 0x181422f864907d2 0x2cc14586270512 0x189c1a7416d814a)) (q (w 0x73625980a50166 0x20c145816d08c2 0x192c1f4806882db 0x2a042448447176a) (w 0x2bca034c77f05fa 0x7e605280b30816 0x215442888ff0921 0x3222144c7c50fbe))) (q (q (w 0x1982145c61f0bae 0x192a171c623067a 0x52c04442e5851a 0x35740ff8041047e) (w 0xc1c37b810d1bfa 0x1374172828f05ea 0x1b9433f86930d16 0x1354579410d8d06)) (q (w 0xf841f483eb021a 0x7e41bd83cf07a2 0x2cc5d387310ed6 0x20c22f816d014a) (w 0x192c1f48110821b 0x306a088ca81088e 0x2cc49687090816 0x198430f884a83f3)))) (q (q (q (w 0x8fe1448a5505c6 0x18bc6f285b50c95 0x1cac291877d0c12 0x15541bd87270e5e) (w 0x6c01083b70406 0x7e420684070826 0xa340e4845f0166 0xa3422387190c4e)) (q (w 0x5b422f810d0c4e 0x6b402a80630106 0x1df44a985b48513 0x24b439e838d005e) (w 0x134c267864b07d2 0x189c0e4828d0512 0x20c059845f021a 0x4360d6805500c6))) (q (q (w 0x2940598ba7029d 0xe3401783b4829f 0x9341328d688513 0x53426e43ef8966) (w 0x1d8c1f7835106ae 0x12cc24684ad0e12 0x65419c835287df 0x1bdc10f86d30e3e)) (q (w 0x16d439f87788877 0x18bc6b88609087b 0x1554131824d0876 0x2da400d80210406) (w 0x1034203841309b6 0x110625984ad07de 0x1c243b180d909b9 0x12cc24684ad0a17))))) (q (q (q (q (w 0x182421e86448bcb 0x215433882e2887b 0x19bc11f46a5908e 0x206421e862b0d4a) (w 0xcce199810e847f 0x1cfc38e86c50de6 0x179c128863d0c12 0x841018555047e)) (q (w 0x101c20984db0036 0xa2422085e5081a 0x7340e4828d029e 0x1184256848d0966) (w 0x20c052816d021a 0x278402a84cd035a 0x2941a7408380c6 0x2fbc31382870166))) (q (q (w 0x1540d68083039e 0x1a3c16e408380c6 0xad406a84070826 0x12cc31f89f10c12) (w 0x236c58e8291095a 0x228c4f0846308ca 0x1552086c27b01ba 0x8dc66f416d83ca)) (q (w 0x16c5d981dd1266 0x73633f869b0392 0x18bc0e6863f051d 0x65c0b687430c12) (w 0x104c26d83b30a8e 0x37a42068407082a 0x2784256845f0966 0x1b2c342868b174e)))) (q (q (q (w 0x37408680a50cfe 0x19320e6c8a304f6 0x1d0c22381e5051a 0x1a2c24986a90c12) (w 0x2e9c45180a50d0a 0x8fe13d80dd021a 0xbd412d87070ded 0x2ed43258193051a)) (q (w 0x13741f083e90a22 0xa1e3b5827b07aa 0x7240fe80670c95 0x19e1e7827b051e) (w 0x774499823703fd 0x19c14683070dee 0x5b43a186090c5e 0x101c209837b076e))) (q (q (w 0x8fc14383cf081a 0x734230806901b6 0x1a14398877f0d96 0x2945d3867f0d16) (w 0x278402a81ad021a 0x9ec06e88a300c6 0x8dc49940678106 0x1a2c37b81dd0d22)) (q (w 0xa3c05282f5060e 0x37403381cf11b6 0x18c041827b1146 0x19e0a9880c80c7) (w 0x1a63e58c070fa1 0x20da041c6e91ab9 0x21ec423885515ae 0x215445b8836821b)))))) (q (q (q (q (q (w 0x1b442e8415390f6 0x133426984db10f6 0x12244c88aa0839b 0x80410281e104b2) (w 0x5c00680111aba 0x13740b780d30d1e 0xf5469e86eb0ec6 0x7f61f3873d0e12)) (q (w 0x133417082650a51 0x2da40ac423f8946 0x104c26d8c111bba 0x6b425181fd080e) (w 0x119402a8b1d00c6 0x1cbc36f41fd88c6 0x841db8d4706f6 0x420684070036))) (q (q (w 0xbc0108d46850f 0xa1c39e892d0dbe 0x128c03342b58002 0x118c1f382b503fa) (w 0x1540318465163a 0xd044eb4067835a 0x1fcc31a8623188a 0x2f22073c82f01ce)) (q (w 0x198c38541fd84ca 0x18d462285c903fa 0x12ac073861b05c2 0x128c25785010a06) (w 0x133c26984cd08c6 0x6b403384d51822 0x342a033c06300aa 0x3644d740e78642)))) (q (q (q (w 0x125a16ecd3d0146 0x1106251834f824a 0xb7424bc4b50a51 0x123426d844104ca) (w 0x11060ac8ddc85bb 0x8fc097812906ad 0x128c16e844104ca 0x22044ec8b808253)) (q (w 0xad4493412f907e 0x25c11fc4d909b6 0x37bc40742dd802a 0xb741b78819102a) (w 0x151e1b6809f025e 0x151c132831305b9 0x27c097812908c2 0x200c2ed83dc8627))) (q (q (w 0x151e3118aa3124a 0x26e22f2c01515e5 0x13042a3884d0c66 0xdb431a81250ba2) (w 0x27c09784411bba 0x151c25d85d08a8f 0x27c0978441024a 0x151e69687ca8883)) (q (w 0x343c33080e70fa9 0x193633586350c46 0x187c4258d2b0bc9 0x28c68583211336) (w 0x244c32687dd0fea 0x99431a85470cd6 0x1184189898d0882 0x27c09784cd0252))))) (q (q (q (q (w 0x20c431a82e28253 0x36dc4064313905e 0x4bc09486d10626 0x1792094c09f099a) (w 0xdbc15a812f812e 0xd1e4da83470883 0x110600a84411259 0x1fac3f081ab0921)) (q (w 0x1244421464d8faa 0x1a4605189ae8cc7 0x18c02a81ad0251 0xd1c230412980ce) (w 0x20f45b482650a02 0x199c33488310b92 0x188c1a08aa314ea 0x133441787f30c6a))) (q (q (w 0x1a6e26784d309aa 0xb6c51e8da90fa1 0x1a9413283468d4b 0x11041f085110312) (w 0x133c26984d5099a 0x7f4170434788be 0x128c28085030c6a 0x1354266834708c2)) (q (w 0x1fda0fec69b0c36 0x2afc1a3c7c513de 0xc5c0d48b068d4b 0x1fd442082c714aa) (w 0x7f4352c6a50f86 0x7f626a809f0d36 0x1a6e418866d0625 0x4a426a81fd1821)))) (q (q (q (w 0x18c02a81ad00ce 0x193c2148b7a80cf 0x18d433582650a36 0x20e430c88370d72) (w 0x133406d87f30356 0x4a623188370946 0x5b20fec0d3047d 0x184441d87990b92)) (q (w 0x18d461e833f0c3e 0x7f43f9823f8cf2 0x2d54240883306ea 0x20dc3e081291062) (w 0x11941f384a3099a 0x994686412988c6 0x1ae660e86a9869e 0x802374c8b71019))) (q (q (w 0x3543478017001a 0x4a435c86e88df7 0x11941f384a3163a 0xd92094c0db08c6) (w 0xb1c35cc33f149a 0x2da442e87078ce6 0x101c2098171110e 0x6ac2668c1d081a)) (q (w 0x1f4c0b8c87b100a 0x36c094870b907e 0x119458e84a307ce 0x342c614412988c6) (w 0x221a386c265136a 0x7c6a347198516 0x37434141e383c6 0x1d1e03188088e47))))))) (q (q (q (q (q (q (w 0xd3c3a4c2650be1 0x7941cb474b8756 0x1c9c0f186fb0e66 0xf44693837b0dc2) (w 0x193c2d1874a83c7 0xa821cbc6350c36 0x27c319c8150c66 0x19ac1cb836d0c36)) (q (w 0xe5e00a81e31026 0xd3c30482a70e19 0x1842393c0970e86 0x154c2e486071592) (w 0x2052399c1e502da 0x18cc393474b8a86 0x186c04f866b0e66 0x5404b868f06da))) (q (q (w 0x17c411681fe8c67 0x181c1d882650472 0x1ccc2a98d47024a 0x150a11cc01503ca) (w 0x1c9c26487518b82 0x133431988750472 0x1a3c1b6861b00aa 0x1b5c0318c33023a)) (q (w 0x6b406e80970cfe 0x25c06e8b05002a 0xf442458493072e 0x8e600a806300aa) (w 0x13743b180d50e45 0x8e600a80550472 0xe5e26084bb07b9 0x120c3d781a701f9)))) (q (q (q (w 0xe5c245c7cb0ffa 0xea461680270076 0xa1c3548097160a 0x5411c8403079e) (w 0x36c094809f08d2 0x6b402a806300ce 0x125c60e42398e8e 0x346224bc48d04ca)) (q (w 0x1c8c05789b504c6 0x128c26e84970ec6 0x36c2308097091a 0x118425186a90252) (w 0x15403180670472 0x150211cc747035a 0xa9c38688870b12 0x187444287430c12))) (q (q (w 0xa9e04b883f1102 0x167c1328b7b0a75 0x351c33783b1110e 0xa9c2a281e50e66) (w 0xf44249837b0752 0x1d8c39886d709ba 0x374391868f0cfe 0x36c266846b012e)) (q (w 0x20fc440861d10f6 0x4a400a836d0472 0x6b402a806300ce 0xa9c315865c8993) (w 0x1a3c30f866f0bae 0x2da404b8885110e 0x101c209828702da 0x5426483cf081a))))) (q (q (q (q (w 0x21ec09484cd06da 0x15403180670472 0x272443442a7835a 0x221c6b3866f11ae) (w 0x5c41e783e3092e 0xa9c23084a3091a 0x1f4c43d88050356 0x19c06d8239107e)) (q (w 0x6b60d6805500c6 0x205440b828b1031 0x187c59d883a8473 0x2062045ca110116) (w 0xa9e30f8c030bae 0x8a40994497902e 0x37940ff81db0456 0xec245819b092e))) (q (q (w 0xa041548d47004e 0x125458286090752 0x1b5c26e83d10926 0x19fc36687630e86) (w 0x30cc391868f0d0a 0x11ac399809701ba 0x5422f84cd08d2 0x20c2099c09f0da2)) (q (w 0x1ba20cdc7f3047e 0xec245819b072e 0x2c141d48c2d004e 0x100c1e78287012e) (w 0x27c26684690266 0x22dc4d44133802a 0x1c8c00483b90b66 0xf8c3b1808b01aa)))) (q (q (q (w 0x133460e84dd096a 0x1184251848d0da2 0x15409480db0266 0x18ec0d680670056) (w 0x268a045c1f500c6 0x101c1d983af116e 0x18d4368808b081a 0x6b409984610946)) (q (w 0x154031812901b6 0x7d431d80670056 0x22c23587328117 0x19c0d684cd0da2) (w 0x22e0fa80550c76 0x42630d8a910211 0x2b1a099c4911079 0x8ec2ea423f8502))) (q (q (w 0xfa408485e70be2 0x1a3c1ea83e106de 0x15404584cf09a6 0x1c8c3c1836d013e) (w 0x7d431d8067002a 0x7d431d806701ba 0x20c445a883a8213 0x354084423b8fe6)) (q (w 0x19c26680630476 0x15404584d50c76 0x914156410983ea 0x5b42a985d30c0e) (w 0x61c288424583ca 0xf541f0836f18be 0x15404584cf09a6 0x351c37d8c2908be)))))) (q (q (q (q (q (w 0x35406e867f0dae 0x540f280630056 0x4240fa863b00ce 0x35403d80b48213) (w 0x309c55d823a830f 0x1ab40c3839783ca 0x12ac39e87050f12 0x118425184af0a02)) (q (w 0x133401580630212 0x134c26a863b00ce 0x7d402a808b099e 0x1e241cb86fa8213) (w 0x12ac39e82b5082e 0x119425184af0a02 0x1334031810908c6 0x134c26a863b00ce))) (q (q (w 0x7d402a808b099e 0x62469183d48213 0xe5e00a8c290d1e 0xac03183af81ba) (w 0x133c269863b00ce 0x22c08481f500aa 0x18ec03380d508be 0xa94304448b83ea)) (q (w 0x2cac244876f06aa 0x1d146358187054b 0x12ac20b873d0d6a 0x122c23084af0a06) (w 0x133c269802b00c6 0x18ec033808b0212 0x1bea245c1f500aa 0xad43a28c6b054a)))) (q (q (q (w 0x140c25584170e7a 0x18c245846308ca 0x133c269863b00ce 0x22c08481f500aa) (w 0xf841d88b04854b 0x1b5c23085111a8e 0x30a433f84af0312 0x1bec1ea448b80f6)) (q (w 0x122c23184650956 0xa940f280d501ba 0x22c26984cf0212 0x18c02a863b00ce) (w 0x1502045c1f50056 0xdb41b788690b16 0x35434741098c3a 0xf5415a82a5802a))) (q (q (w 0x2212245c4cf09a6 0x42641f88810212 0x192c28881271865 0x18c1f083e90212) (w 0x5422f81f50116 0x7d403180550916 0x1ac436e81da8213 0x1431380b50452)) (q (w 0x192c288812718f6 0x19c22083e107d2 0x1354031802b0212 0x7d402a84cf09a6) (w 0x76a084c01508be 0x12bc516448b845a 0x2174163861d08c2 0x23e441f87d31102))))) (q (q (q (q (w 0x7d401580630212 0xb6437a41098116 0x1b5c36e85230c12 0x124c66b84470916) (w 0x54033802b0882 0x18c1438627000a 0x4ba16cc1f500aa 0x4be16c81f50056)) (q (w 0x351a16cc09715e5 0x125e01084958036 0x13743b186d905b2 0xac09783cf07a2) (w 0x540fa806300aa 0xae416387c2825f 0x317c12d80888993 0x31ec0dc868505ee))) (q (q (w 0x36404b814b02aa 0xf841b783e907d6 0x117c00a812f05ba 0x18c084806700aa) (w 0x125a0aac1f50056 0x405a86b10dba 0x1a3406f41b9800a 0x240098d5d0dd6)) (q (w 0x96e0dc82d90006 0x179c2ea82510be1 0x23f459187a487d7 0x4c6ae45238f82) (w 0x37a43738c7b0012 0x12dc0dc825b09b6 0x18c033815508c2 0x5560fa80550056)))) (q (q (q (w 0x190c22382310b69 0xb1c45880fa84b7 0xfac24581fe8a77 0x351c1d8825b1bca) (w 0x15424980630552 0x124c304828103ea 0x1dfc3a183d50dae 0x1a3c342867f160a)) (q (w 0x1c8c3c1805501ba 0x2a4c6f2425b83ea 0xa1c34282391a1a 0x15403180a304b6) (w 0x5422f815503ea 0x5540fa80631866 0x19cc35c425b802a 0x21ec45287068763))) (q (q (w 0x1f4c1f5c85d100a 0xac031825b107e 0x96e084808b03ea 0x1dac36c84970549) (w 0xf4400a84dd0ec6 0x18c02a825b079e 0x36c0aa810903ea 0xfac41f425b82aa)) (q (w 0x307425a84b312d6 0x18c02a802b091a 0x1184084808b03ea 0x34d437c42a584b6) (w 0x190430487430d92 0x8e412e85e70c7a 0x1ec0ee82a90556 0x18c25b8c33136a)))))))) (q (q (q (q (q (q (q (w 0x96c2098461091a 0x7d402a82a5080e 0xa941e7870b02aa 0x424045802b00c6) (w 0x96c230848d0946 0x2a22084c1f500aa 0x36c084425b8c5e 0xc2c2da410982aa)) (q (w 0x254c30186430c8e 0xe2c0178775117e 0xf5449687050d1e 0x1444093864a805f) (w 0x28c01783e107d2 0x7d402a84cf09a6 0xbe47c8015095a 0x30ba0aac0151a2d))) (q (q (w 0x1ac43138d2b0dba 0xac03180b51852 0x132414c42a583ea 0xa9406a8d83101a) (w 0x5541f4864b05d6 0x12b447c8015005e 0x42404f80630056 0x15426784d309aa)) (q (w 0x51c42e402f83ea 0x18c017883f0fa6 0x27c04581f50056 0x5561a38840805f) (w 0x132414c82eb088d 0x15460e81f50056 0x12521a3c09f03ea 0x79e36c868303ce)))) (q (q (q (w 0x15426e83d1068d 0x28c05781e70ec6 0x1eea0f3c1f500c6 0xd1e45887cb0362) (w 0xa1e1e7828705b1 0xbc08481e702a9 0x2bc25b8461050e 0x7d4015805500c6)) (q (w 0x79e0fa80631b06 0x19cc4db86631099 0x189a143c8130386 0x379436d868503b6) (w 0x7d40318d2514ae 0x1ef42648286879f 0x19bc2484287901a 0x1f0447e883307d7))) (q (q (w 0xf3c143883d106e 0xb741b783e905ee 0x1334015806303ce 0x28c01781f500aa) (w 0x79e25b8461015e 0xa1e0da81c30fc9 0x203430e84c91459 0x30ec41843cf902a)) (q (w 0x79c1e787c1105e 0x79e0fa80630056 0x2a4c15685cd0669 0x154c2098607048a) (w 0x1372122c1e502da 0x914206838b03c6 0x1e0c3b1871b005e 0x12dc23080550e46))))) (q (q (q (q (w 0x18c015807b1852 0x79406a80dd03ea 0x79c06d81e70212 0x351c01380fa83c7) (w 0x1ec06e867f0dae 0x22940f282c701aa 0x20fc3e9885d01b6 0x42401781e300ce)) (q (w 0x7d40158063013e 0x151c41b402f8116 0xb1c6cc877a8213 0x1ef4017898f101a) (w 0x1d1a0f1c1f50056 0x2b920f1c1e303ea 0x1e240f28c27188a 0xad439e86fb06ca))) (q (q (w 0x140425584171572 0xcfc2318465095e 0x134c26788050352 0x1f4c09482c709aa) (w 0x1540f18067107e 0x22c0fa802b00c6 0x1f52017c80d005e 0xb62094c7dd13de)) (q (w 0x1acc68a41e38c4e 0xc040f181db0dbe 0xfa4288864b0312 0x18c015844107c2) (w 0x15426784d309aa 0x5401781f5095a 0x2c5c08841e391f2 0x28c0c48303072e)))) (q (q (q (w 0x133c269802b00c6 0x7d401784ad00aa 0x78c61988f9002a 0x7d403188f9002a) (w 0xb7415a85e48223 0x1184223864b07d2 0x15405184b70606 0xbc0fa802b00c6)) (q (w 0x79e06c8c7a83c7 0x540f1802b00c6 0xa92122c1f508c2 0x444122812f012e) (w 0x4be230801503c6 0x9641a8814d06ad 0x18c63d424587de 0x1ada152c1f50056))) (q (q (w 0x292426d80df0ee6 0xb76126825904ca 0x6e41528003136a 0x18c02a812f0966) (w 0x44401781f50056 0x2a64685412f83c6 0x1a2c36b84890916 0xc0c32580dd0cfe)) (q (w 0x28c05784b71526 0x4bc01781f500c6 0x118400a8c328373 0x4bc0dc806303c7) (w 0x18c61942a583ea 0x7d40dc812f066b 0x1bcc39f8608879f 0x12221f7c2f10c7e)))))) (q (q (q (q (q (w 0xd4c31781950da6 0xaa415583ef087a 0x79452484db0553 0x93412c826304ca) (w 0x12cc1e789b500f6 0xac02a81b9054a 0x4bc088802f03ea 0x4be0ca83548223)) (q (w 0xdec0ff803b047a 0x1b8436a872f03b6 0xfbc3a18745049a 0x18fc30483011b4a) (w 0xec0fd812e8373 0x1c7c1bd8339076e 0x1bdc10f87310da6 0x6e42aa81e10df2))) (q (q (w 0x101c2098af3013a 0xbc415a8c1d081a 0x10ea097c1fd0602 0xdea0dcc24d04c6) (w 0x1b4c39781950076 0x7fc10181db0dbe 0x78411e8b8883c3 0x18bc0dc835106ae)) (q (w 0x6541ab41e1887a 0xedc01d81fb03fb 0x1df436a872f06f6 0x180c32285b50efe) (w 0x7860f0854f0aaa 0x1b4c1bd8cf10329 0xce438d87210e52 0x86412c835106ae)))) (q (q (q (w 0x2bcc04e81e10436 0x1034203841316d2 0x9120f0c2b5183a 0x18c09781e109b6) (w 0x15458e84650056 0x118c259898f17a2 0x4be0fa802f0222 0x5c00682dd0409)) (q (w 0xad44c78bd10006 0x2c7423184b308ca 0x154031802f0222 0x4be09781f50056) (w 0xc040f0c3270ded 0x6542448c6b06aa 0x1b343a2803b04b6 0x674391868b185a))) (q (q (w 0x5b403182b5131e 0x307420680d50826 0x36c5e88b1d08ca 0xac08884630966) (w 0x4bc0fa802f00aa 0x96413182a88433 0x341028201049a 0x5b45b48219002e)) (q (w 0x307420684070826 0x263c5e88b1d08ca 0x4bc06d84630966 0xac02a8111005e) (w 0xad41cb411183ea 0x118c23083e10146 0x18c0c484af0a22 0x15426784d30056))))) (q (q (q (q (w 0xbc0fa8111035a 0x18c0f18462825f 0x4bc08881f500ce 0x221462287188433) (w 0x1e2444081e5184e 0xad437d421f8e7a 0x1ad410f818708ca 0x86428084ab082e)) (q (w 0x6b426984cf025e 0x22c017811100ce 0x7d4015806300aa 0x9441278a82805f) (w 0x22e61d880a80cf 0x49c28880671a51 0x14bc470864b03be 0x31f434286270396))) (q (q (w 0x19e54984d3099e 0x4462d289d50c95 0x3074097c0d90d09 0x232430441ad8e82) (w 0x335c29785270c4e 0xb1c51442198926 0x378210fc1550532 0x1f04417883111fa)) (q (w 0xbac6c283a3043e 0x80c32585e70496 0x189c010801b0a5e 0x136c08482d91996) (w 0x6b420184070826 0x18c23480670432 0x14940fa80550056 0x2fbc05780a3013e)))) (q (q (q (w 0x2a4c230802f128e 0x253447e813280cf 0x327c18641338f82 0x31f43578d148433) (w 0x18c47c837906ee 0xbc0fa80550056 0x189c63d421f80ce 0xac031864b0a5e)) (q (w 0xbc230837903ea 0x93e3178218848b 0x30a212cc1e71839 0x149c31386090132) (w 0xa962498cd70a5e 0x14bc38a824f0c85 0x2d431386b30a56 0x96426d809705b2))) (q (q (w 0x18c0158245054a 0x87c03381f500aa 0xbc230837917de 0x36743f2406788c6) (w 0x87e3e5883710aa 0x3352127c48d04b1 0xa0c02d8197043a 0x1d3c34f87010d9e)) (q (w 0x80c35686b10d5e 0x8400d80b50c4e 0x105426d809705b2 0x16942d8824f080e) (w 0x262c38e8332849f 0x1bac37386c30dde 0x148411a8d5d0dca 0x744663807b0c0e))))))) (q (q (q (q (q (q (w 0xc00080090026 0x1dc431e85b1049e 0x12dc2598055091a 0xac031802f095a) (w 0xe033845f03ea 0x8740a480211a51 0x136c02d830d032e 0x1b3c20384150826)) (q (w 0x1c1434f87010e2a 0x1ab435886b30d5e 0x72c04b80b51852 0x190454285310a6e) (w 0x12cc02a848d0006 0x18c01784ad096e 0x19c22f81f50056 0x331c2908d5c8007))) (q (q (w 0x2d400080090026 0x12340698c1c8293 0x93e31e8a5e81a7 0x96626d8d3b02a9) (w 0x4ce418867b0265 0xd1c141c31506c9 0x554264867b14aa 0x93c2f388190266)) (q (w 0x104c26d809d00e6 0x15426680d3080e 0x87c00184650966 0x149403384ad096e) (w 0xbc0fa802b00c6 0x7d40d680548267 0x36420aac02f06f2 0x20bc41887f30582)))) (q (q (q (w 0x80c12c824b0f82 0x136c57980210036 0x154246813302aa 0x11941b983790966) (w 0x12b425b821f0006 0x7d4015806300ce 0xde468b4003805e 0x134c26788f917a2)) (q (w 0x2fbc015806300aa 0x34a2033c1f5005e 0x1acc344848903be 0x4ce05a8c290d5a) (w 0x9141bc8301012e 0xac23184611502 0x5560fa802f00c6 0x3f415e84811085))) (q (q (w 0x29cc09480b70532 0xd540efc1691b06 0x35740ff8027047a 0x87e37584890dee) (w 0x9c02081df0111 0x1046ea4089840a 0x22412682630de6 0x87c34b86a100b6)) (q (w 0x191417582f10602 0xdcc1bc85330c06 0x210c1f5884c8083 0x19bc03440898f86) (w 0xacc6b941df8fa2 0xc840b4808903be 0x18fc0dc835106ae 0x72c29586090c5e))))) (q (q (q (q (w 0x27412788ab0082 0x104c26d8ce90212 0x34c2068407082a 0x18c0158469000a) (w 0x7d45f78055099a 0xc0aa84a300ce 0x6e2020c02f06e6 0x333437940d39ae2)) (q (w 0x93406982f10c7e 0x330c101852b0a5e 0x2bcc010801b0c4e 0xde402081ad09b6) (w 0xbc5f7802b00c6 0xc0aa848d00ce 0x522020c1f500aa 0x1aea069c6af0dce))) (q (q (w 0x30a406f80090106 0x2aa41a940838c4e 0x1dc4131874f032a 0x6c10e82f10406) (w 0x72c61481330042 0x136c45580830026 0x1b3c6f4840d0826 0x104232809701a6)) (q (w 0x19c017802b00c6 0x7d402a800302aa 0x7fc11e86f28083 0x189c6fe86851a16) (w 0x28c057852f0b62 0x263c4a384610c96 0x10425b83031526 0x7d4001802f0056)))) (q (q (q (w 0x11841bc8c328007 0xc0fa806308c6 0x3540014041805e 0x96c6fe89e480cf) (w 0x1a1429385b1049e 0x8741218c088107 0x1914117830d00b6 0x1c4437f869d0bce)) (q (w 0x20c29986030d0a 0x105420984db032e 0x1a143678de9080e 0xc5f780550c4e) (w 0x7d40158063095a 0xdcc1bc804100ce 0x18143224083805e 0x65c66f8237055a))) (q (q (w 0x101c20a84db03ba 0x37a4379805b0432 0x1a1434e86cf0e22 0x18c2568bef00aa) (w 0x10403381f50056 0x14bc0e5837306f2 0xbc041852b04b6 0x16e00180dd0006)) (q (w 0x154041c0db1839 0xbc0018bef03ea 0x2160cb808481a7 0x37e37b8a770da6) (w 0x1c04365808504d9 0xba450c86c70d82 0x105426d82ab01be 0x1ec0ee80d3080e)))))) (q (q (q (q (q (w 0x30a4004800f03a2 0x16c42d286410c0e 0x14dc29a86270c7a 0x1234256802b00c6) (w 0x10403381f500aa 0xbc001805b08ca 0x3c0098c32801f 0x7d4031805b08ca)) (q (w 0x96c39c400f8006 0x10634285270b62 0x192202dc6850e71 0x14cc02d86030616) (w 0x216313804105ee 0x2fbc2978cd70e81 0x2bc042868500aa 0x251c230898f0146))) (q (q (w 0x7d4015800f096e 0x192a069c003005e 0x8dc09140df896e 0x37c093812b19be) (w 0x7740698407082a 0x72c02a86850de6 0x214297852b04b6 0x251c4c780a3015e)) (q (w 0x12dc23081f50056 0x3740178003001e 0x1d34042400f8006 0x55405180af0606) (w 0xac231894708c2 0x3c017800303ea 0x14bc3138040810b 0xbc4180805a8083)))) (q (q (q (w 0x189c29986030c8a 0x774193824880b7 0x1bcc24484150826 0x374342868b1bd2) (w 0x16c0e5852b04b6 0xac1bc83730082 0x154007802f0006 0x106042806703ea)) (q (w 0x1b34361810f0ddd 0x98c1558353032a 0x36c0e8807b049a 0x14d431386071852) (w 0x12b4007802b00c6 0x12dc0fa8055091a 0xc020846500ce 0x190401785b10c7a))) (q (q (w 0xa04099405b810a 0x16c402d80130e9e 0x7d400780630056 0x11940428067096e) (w 0xe01780030082 0x2a1417883010265 0x10423280030ee2 0xac04284b700ce)) (q (w 0x3c01781f500c6 0x3044352869a8007 0x20fa007c4cd09aa 0x1ef433981470626) (w 0x32644204041821a 0x10441887c510ba 0x18c02a800f099a 0x27c00181f50056))))) (q (q (q (q (w 0x354679400f88c6 0x20fa02dcc7d0083 0x79464d40678476 0x21ec1d8880480f7) (w 0xd1c1638ad5010b 0x1ec40680670f7a 0x13643a040d3899a 0x33cc1bb80d309b6)) (q (w 0xddc1bc805b01aa 0xc007802f08c2 0x7d4015805500c6 0x34e34d883e801f) (w 0x34c40685610f79 0x1540318003099a 0x2372069c1f50056 0x18d42ea85cf04a2))) (q (q (w 0x217453e861b1676 0x1e2403d80670d56 0x140428184ab0e7a 0x18c26a84d3095e) (w 0x128c00184cd0056 0x7d402a800f091a 0x5c2033c02f01a6 0xb1c25a8ad501b6)) (q (w 0x34c02a848d0d56 0x128c033802b0f7a 0x37e0fa8003001e 0x1a443ed831917f5) (w 0x269426d8523013e 0x66c4a682891392 0x146c24084291066 0x37c41f86d116aa)))) (q (q (q (w 0x133401587bd0386 0xbc069852500aa 0x3c251806702a6 0x19e0fa80630006) (w 0x332c1cc8cc71a65 0x34e01785210e06 0x19c41886e910b9 0x3c251800300c6)) (q (w 0x67c3fa400f83ea 0x2f6c32b406791f6 0xc6c06fc13f066e 0x43630d81290c6a) (w 0x43e3b782ef1719 0x182437882df00f1 0x2d42958189021e 0x1abc16c80050c4e))) (q (q (w 0xde41bb8c7d0e7a 0xac031846308c2 0x134c26a8003005e 0x3c0fa8055099e) (w 0x2dc033810c800b 0x34da033c7bd0252 0x2a8c33386690b92 0x1fcc31186350682)) (q (w 0x12bc2808067105e 0xac60880050946 0xbc29284cd00c6 0x15426a800f0006) (w 0xddc02d400583ea 0xbc02a846106f2 0x16a033c00503ea 0xbc0fa805506f2))))))))) (q (q (q (q (q (q (q (q (w 0x1e603384ab000a 0x4360e88a9d1509 0x16a087c0d50169 0x61c6138b69021a) (w 0x1df43c4807908ca 0x12ac20b873d0d6a 0x34c03384af0a02 0x15426984cf000a)) (q (w 0xc017802b00c6 0x206a002c1f5001e 0x11242e1405b8006 0x18d428a864f08a2) (w 0x202a033c61b0cd6 0x186c0848a65192e 0x39e13280e680f3 0x1452380a3025d))) (q (q (w 0x136c3a0837908c6 0x1364017846106ee 0x27c64b81f500aa 0x1e43de861b08c6) (w 0x27c002802b00c6 0x1e602d81f508c6 0x42621484511a6d 0x6dc3ed80a30359)) (q (w 0x300c2e481090a3a 0x19ac26d84d90902 0x20bc4c688330c46 0x16c03c88370f82) (w 0x154266802b00c6 0x251c23180050006 0x3c230837706f2 0xeca03cc02f03ea)))) (q (q (q (w 0x6ac5b4808906e6 0x1fd420684070826 0x19a044c4cd183a 0x148429889510902) (w 0x504475861f1096 0x12d432785a30112 0x1334523866b0c6a 0x123425183450a4a)) (q (w 0x16c4098d490c36 0x1e43de800f005e 0x7d40158055000a 0x2da44cc883a80cf) (w 0x17241cc8bf10a42 0x120408485148113 0xa2434889a48213 0x34f40848833129a))) (q (q (w 0x136c60185c90112 0x20bc4c6866b0c46 0x1ef40338837107e 0x1494266802b00c6) (w 0x140078003005e 0x15403c848d0946 0xac3de400383ea 0x186c06f406783ea)) (q (w 0x204a03cc31b0c6a 0x12043534089800a 0x118c19a800281bf 0xbc0fa846106f2) (w 0x219424888828213 0x2e52086c66b054e 0x21942ce8b690902 0x266c308861f0b92))))) (q (q (q (q (w 0x17841328d0b0642 0x19ac0fa81ab021a 0x39c153410d8c6a 0x434400861f1422) (w 0x1334234866b00f6 0x16c00180550a4a 0xbc230836d128e 0x118c084808900ce)) (q (w 0xc06d81f5001e 0x2dc0cf807880cf 0x1ee06d800280f3 0x17cc601861f102d) (w 0x6ac28d83f513ee 0x18d430d866b0c9e 0x200430f88ea8113 0xa8c1a2866b0112))) (q (q (w 0x149400288130f7a 0x128c24680d300f6 0x3c001805b00ce 0xac02a84cd005e) (w 0x175c69b402f83ea 0x146c60184290b92 0x20ec33581ab0c3e 0x204c3de802f0fe6)) (q (w 0x128c24680d300f6 0x18c015805b00ce 0x7d40078055099a 0x2c4a001c003000a) (w 0x16575846106ee 0x2a2c325822903ad 0x134c002400f8b4a 0x30fc3fa4005899e)))) (q (q (q (w 0x143de402b8fee 0xbe06787bc800b 0x307420684131155 0xa0a02ac46106ee) (w 0xb143398a5517a6 0xa1403988131ac2 0x7b202dc463014e 0x1a2c46486eb043a)) (q (w 0x148445585510726 0x90466488c880c7 0x1e2c03185d3043a 0x2bac23180991622) (w 0x18e29080030c12 0x14556805b0f79 0x19cc3388878800b 0x16017800480b7))) (q (q (w 0x1ef2033c5911735 0x1600280738192 0xddc03dc0dd18b5 0x1f4c3e088f917a2) (w 0x2b461f882e81a7 0xbc55687bd08c6 0x2c3c3e240e7800a 0x1407381099062)) (q (w 0x4360018806800b 0x1fe4091c04d042d 0x2064338827111ca 0x2cc444341279976) (w 0x22a4093880515ca 0x3c40d41278006 0xde41bb8c7d0db6 0x434142812708c2)))))) (q (q (q (q (q (w 0x1fba093c0050006 0x16c40c827111ca 0x4ac08880848257 0x25f40728347100e) (w 0x1400188a9024e 0x49e02680fa810b 0x200c1b981a910ce 0x27c572867111f2)) (q (w 0x1a1406e8a548257 0xddc0da8c7d06d2 0x2cc05288f90faa 0x23943f988050162) (w 0x4ae095881904e2 0x169454582e5001d 0x21a40d48126801f 0x31f436d800f100a))) (q (q (w 0x251c230837906ee 0x14001810d0256 0x1ea007c09f010a 0x1efc416807b97de) (w 0xc00782cb0d7a 0x133c269800501ca 0x251c3fc400f88c6 0x9c447287fd1302)) (q (w 0x3941a3805b1032 0x101c538405b813e 0x2162d28cd7183a 0x21443d898110d1) (w 0x16c4a3846106ee 0x3c1a38003100e 0x16e04f800501ca 0x21441184911055)))) (q (q (q (w 0x20945f78673128e 0x133400182cb105a 0x118a093c0e5068e 0x14007812700b6) (w 0x103420383b2801f 0x49e4a3885080b7 0x2e9a007c00f1019 0x70c409412b81ba)) (q (w 0x26044a3880e825f 0x4bc0a3c8130267 0x27c00188a9021a 0x2784143412f88c6) (w 0x4ca0a4c4d511fa 0x5242318813013e 0x251c434413389aa 0x118c43d809f1302))) (q (q (w 0x434099887b0386 0x1400784d5025e 0x4be002810d0596 0x4ce026859b16f1) (w 0x118442888cd06da 0x4020a4c855128e 0x52442d41018902 0x22a442e88210222)) (q (w 0x1efa0a4c97d0006 0x23fc093898100f6 0x39404f80b10fbe 0x118c42a80031042) (w 0x4bc42e81491062 0x3c26a84db09b2 0x282c6364005800a 0x18742a0400f8a22))))) (q (q (q (q (w 0x2052093c59700f7 0xb143de80a71b32 0x4be2318005155a 0x118c0978c410f79) (w 0x64c01483b6825f 0x24b436a8ba70662 0x2c400a8d2505ce 0xdb40934029814a)) (q (w 0x135440287ff11f2 0x54e5c088148293 0x54a0aac36d0ed1 0x127a0b8c09f0596) (w 0x2c41434187976a 0x165c107419791fa 0xb2c40c8271102a 0x66e002812f021a))) (q (q (w 0x238436a82570325 0x295c31783e907aa 0x3c01486470c96 0x6b60588461002a) (w 0x2e9c24f822105cd 0xc13d80dd051e 0xcfc4b641b9814a 0x206c3f78029035a)) (q (w 0x3c0b485051012 0x134c2678461002a 0x5c416580e509aa 0x66c002812f021a) (w 0x66e56683648053 0x127c23082eb0816 0x203c13d80dd176a 0x30ec33989811016)))) (q (q (q (w 0x202405288131036 0xc0b88029032e 0x4bc08682cb000a 0xbac3b44005813e) (w 0x4be00d83b68053 0xa62002c00508c5 0x20320b8c61d0052 0x17342aa4005800a)) (q (w 0x6b6639874503d2 0x29543fa8ddf1295 0x2e9c69041d18fba 0x186c51641ed81ba) (w 0x81616281528407 0x18441b385a31619 0xc6419f81a30ca2 0x25243f98619025a))) (q (q (w 0x29c05682051072 0x2ab4266809f0f7a 0x118c26a866d0c6a 0x2522096c00501ce) (w 0x27c41c8837165e 0xc5c59a41a3815a 0x118c04f87bd0346 0x142668469025a)) (q (w 0x80a073c0e7155a 0x2e9c051881d0d7a 0xe4c63e83d50d0a 0x20a4455837906ee) (w 0x184430f85c908c2 0xc3f8833f14ea 0x134c26a866d099a 0x7b40e8412d899e))))))) (q (q (q (q (q (q (w 0xb2c56a88090162 0x18d417180e7025a 0x135426680050cda 0x4b623184cf09a6) (w 0x27c56a8197028d 0xb2c56a41478596 0x4340a38462832f 0x4b600280e7025a)) (q (w 0x2f120a3c1a911a5 0x1f5c3f78319067e 0x202449c81a38cda 0x39c26a810d032e) (w 0x131445641d1800a 0x20543eb86190632 0x118c40480b11026 0x4b40e8810d032e))) (q (q (w 0x2caa002c0e7000a 0x17cc5fd40e78a92 0x195430586191806 0x4b628d86350ca6) (w 0x1f0a002c0051019 0x1f3a0cbc82f015a 0x1fca0e8c7cd14de 0x1f020f6c7bb015a)) (q (w 0x284c3e042039622 0x1bda102c1970256 0x166c1e64217962e 0x1e6c3e3804b08aa) (w 0x14443e68191128e 0x866230836d053a 0xf5210fca0d08c5 0x134c1f08c7d040a)))) (q (q (q (w 0x61a102c015099e 0xbf406e80a504f6 0xa743e980d30f82 0x134c0018197040a) (w 0x34e2308463099e 0x118c26a81ed1182 0x8be58887c2830f 0x118423180150081)) (q (w 0x8bc67288e68477 0x141463e83d50476 0x87c10c82eb07c2 0x133c2698187024e) (w 0x118c230801506da 0x121455683450cfa 0x8ba0c3c4ff08d2 0x133c1f083d5002a))) (q (q (w 0x2a0410b422f89a6 0x31f4020822e842f 0x8be230801507c2 0xaec11781270431) (w 0x2ab4230836d08c6 0x8be27f8469090a 0x80c05681d1029d 0xd1433e801513fa)) (q (w 0xbf457641d18546 0x53c3e987cf0042 0x7444ff8203015a 0x134c26683e107aa) (w 0x2ab42308015099e 0x7b41a086230546 0x8bc16784d508c6 0xd140c384ff0cfa))))) (q (q (q (q (w 0xbf457d864a83a3 0x1f4c3e085970487 0x8bc0e8829d0432 0x11a45568485030e) (w 0x13fc33e846106da 0x10440f4187868a 0x866026890883a3 0xeba117c5e112a2)) (q (w 0x744093822f012e 0xa14072801506da 0x148445f8b9e824f 0x27e41e38801070a) (w 0x251c6cb804d0b36 0xa8c4f787f10292 0xf8463e86e7024e 0x134c26a80030852))) (q (q (w 0x11841b68463099e 0x61c1a284ff0cfa 0x11c2cd8966824f 0x5261b687a712a2) (w 0x14440b48c2b100d 0x27c0018469024e 0x140c384ff08c6 0x1b6c29781d8824f)) (q (w 0x181463e828f176a 0xbf4325864707d2 0x916416881d045f 0x85c1ab823706a5) (w 0x213c127c2fd042f 0x118400a8041105e 0x2304402425188c6 0x9446bb824f04af)))) (q (q (q (w 0xf842828c7d0e7a 0x118426784d309aa 0x9660958c32849f 0x133c26983d51016) (w 0x9b60c48461002a 0x213c141c2fd0c95 0x8644344289905e 0xfa414481e30506)) (q (w 0x19f42f0826d06de 0x54122834509fe 0x2e8a152c18908c2 0x5a415288c1175e) (w 0x11a4093824f0a22 0x13fc231809f0006 0x30ca093c005030e 0x74463e42a58312))) (q (q (w 0xa9428841d1802a 0x23c40e8c1d107c2 0x5414282c9057a 0x14bc2da42a788c2) (w 0x191c3028bb5051e 0x23c462a828905fa 0x62412c82c301ca 0xf5439e877d04a2)) (q (w 0xb0c26784d318fa 0x118c00a82a7048a 0xaa6001800508c2 0x1154139828b0125) (w 0x21a43db8597009a 0x6440f182831102 0x144414481690312 0xddc1f0836f07d2)))))) (q (q (q (q (q (w 0xa9c12282c30552 0x19f42f08187024e 0x13fc1a2800308d2 0x118c230801506da) (w 0x74440f4127800a 0x135400187f11182 0x142318461002a 0x2c4402087c2830f)) (q (w 0x133c2698c7d07aa 0x1f320e8c461002a 0xf8414e87d302e2 0x1ef2159c36d06ee) (w 0x134c15983d51622 0x118400a809f099e 0x202a159c00508c6 0x212211dcc7d0476))) (q (q (w 0x1ea0b8c84f02e2 0x1ee44088690b32 0xf8428881691855 0x27c27f84690476) (w 0xa140c3846108c6 0x8646cb423b8566 0x30443ff89470222 0x8ec15189ef1722)) (q (w 0xa140c382b301ca 0x61e231809f09aa 0x76411dc605051d 0xbf42d285ad0c8e) (w 0x20bc4278289109a 0x2d0c3db42b384b2 0xa240f18283100a 0x6240c8826d07d2)))) (q (q (q (w 0x1354069824f0a22 0x540c38245013e 0xc002846108c6 0x23041178804849f) (w 0xc0c3824f1aee 0x118c230801509aa 0xa943e14187800a 0x7441f0829d0a22)) (q (w 0x540018285054e 0x746002846308c2 0x9442f081890565 0xf5439e82a90db6) (w 0x133c269800318fa 0x34c2318461002a 0x6e2117c00503a2 0x6e609582e7069a))) (q (q (w 0x24e30085d70125 0x6e4443827308aa 0x220443480470b32 0x6440f182830f6e) (w 0x144414481690312 0xddc1f0836f07d2 0x74412280d3045e 0x133c269800308d2)) (q (w 0x118c230801506da 0x34e0c38127000a 0x74615e82bb1559 0x78e3e9894f0f81) (w 0xa7458883e107a9 0x8be2318461002a 0x93e06981d1030d 0xd04093862317d5))))) (q (q (q (q (w 0x135426681ed03c6 0x134c267822f08c6 0x49e12780d3000a 0x91409382c3030d) (w 0x118400a80d3049e 0x34e002800308c6 0x35405a89fb0fa5 0xf5435a80c90f86)) (q (w 0x175c2fe40b5983a 0x1644228866f0896 0x254442681a5024f 0x149408887dd1096) (w 0x1fd40b880a700aa 0x34c26688470f86 0x11841b68463013e 0x2d426d802f155a))) (q (q (w 0x34c1428461002a 0x213a0c3c463000a 0x61c122c7d3019e 0x93e4ea8646830f) (w 0x61c2498463013e 0x4044a841879036 0x207c42381710a4a 0xdb4231809f0006)) (q (w 0x1ad4087425188c2 0x43e60e83d513f6 0x12040138c2d1045 0x1fc40d580ff01f6) (w 0x1eaa07fc003104a 0x3ec6168981008e 0x3fc0b4803f1856 0x1a2c3498217030a)))) (q (q (q (w 0x30cc06e83030cfe 0xc23484db012e 0x118400a809f050a 0x30ca136c0e508c6) (w 0x43c223829d8606 0x14128826d021f 0x118400a828501a6 0x21a2128c0e508c6)) (q (w 0x3ec4c08027185a 0x20b426d88050356 0x2e04332426d8006 0x136440281ab1302) (w 0x213c43d826d0106 0xc0c38251105a 0x118c230809f01a6 0x5414e864a830f))) (q (q (w 0x1ec128c46107d2 0xdb404f828502e2 0x1ee230836f06ee 0x1ec4168251103d) (w 0x140018187050a 0x49c425407b88c6 0x21402a884d024f 0xedc1bd88430a4a)) (q (w 0x2c4407481a50e62 0x103420384db0fea 0x5400284cd016a 0x34c4238aad08c2) (w 0x118c3e180a70fba 0x24fc0318126816b 0x1334292808512a2 0x211c3fa81a508c2)))))))) (q (q (w 0x34bc424406381a6 0x335c22382eb00c6 0x2d41e984d90926 0xa143e180a70fba) (w 0xbc5568463013e 0x30b459f882280c7 0x85c0c287a3007e 0xc0c33f868b0d26)) (q (w 0x1fc404b8c3301ba 0x5404f800309b6 0x43c072846308c2 0x39447882c9104a) (w 0xa14069800300c6 0x1ec2318461002a 0x63800a 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,6980034601),(2,468426594223579200),(3,220453289377796),(7,2292159902540341565892191311888388),(12,8412530502476195242009),(20,9003042540049753153628),(21,761195202739617822),(23,10201260087),(25,454899300049461268),(32,218258897035268),(42,257522661737888874566800588830),(45,468426593351049284),(49,5111617885003026317261762372231244),(50,8892371093253319286929),(51,132506654916777),(52,5192846570411086343300214617276440),(57,10201260063),(58,77379702055000813918355486),(59,1153060608197492848),(60,76472970796814341351121049),(62,1842001388075270148),(63,2515266408180546820530210968346630),(65,29017724957496905462022199),(66,309519165813126865675851759646),(68,5132014198392055449247061189533798),(69,12953264182),(73,348489191426462936432727600191883768373384),(77,139103120662711),(84,238708374114467845),(105,9297627440843550589015),(111,633901772974240068841883541657),(113,1139543211305844895),(115,4095641088664204140583),(118,1139544862318362812),(127,3732379361171980550711187945938974),(128,8301940157860812103828),(132,864790094702936128),(133,139104396026052),(134,11275141207),(135,1393927259123408799438964131365825634050940932),(136,55617266090229096805867612),(138,990912328638914717),(140,14161248411),(143,240188780772717475583792185365),(144,68726725247027),(145,8892235973168326844569),(146,141304223629408),(148,6678424000340991131676),(149,1842020080041762837),(150,5192923324204974729536496257441940),(151,468418346611163143),(153,72846082639502610659614873),(161,28413151353695104925892629),(163,869283249036443676),(164,4888625274986510152536070281412624),(167,1927051767850920783665377663164422),(169,101167217672292),(170,9003042501010580348988),(172,1139536614570983520),(175,7010478906672380321934),(176,8191282198221881032848),(179,8191336257910083887246),(182,4058752127206894788649),(189,132504641650790),(193,53328260309000),(203,819754098428919829),(205,9445602263833815285790),(206,3689673084911405285380),(209,9334921788944116072476),(214,549915082399295235605273029753868309094421),(220,10323015088528890935673450950803148429173312462869),(230,67704421118839312410476598),(232,833266548525039703),(239,4564091872697884560157849827409944),(240,14905261980171605827628),(241,76168968148202393189228568),(243,26296055177628833565286404),(246,810734804546076693),(252,16617297293869210476906659959361937429),(254,5841571669986482269325434904838160),(257,15090247383796062519300),(258,3691844252221506995653370503012373),(267,14905532212092636463136),(268,905324691513876592),(271,103366442524764),(274,139104395755620),(279,29319845731936120498298905),(284,7517028452),(285,67623992074276),(287,53880029634598),(289,70126147029208503723499573),(290,1135007171857055831),(291,869298094323474580),(295,6789217052029919117404),(296,309512818325276486930388123669),(299,1135008273449058334),(300,15089828495700443439108),(301,68726053888055),(310,41875245864993852952730260611982352463),(321,563009333223759925),(323,869283249036984348),(324,76169042061271781012414518),(325,16175128805),(343,240180014658329502998201417732),(364,1992383481145001558020),(365,76472970805783603494436894),(368,76472749435847519725076510),(369,1153058958460068023),(383,1837536825943236669),(392,6571758233337409888185670548127748),(408,3320805786572240232466),(411,1139543211641372853),(423,1139531659520802912),(440,4612154448320548937801),(470,42540427911501231769217060709513543708),(471,1081711380995341843074360620805824650944880658),(485,70125630574459423940616337),(490,224306412503116),(508,134155989721293),(510,8744770122914773704864),(517,28715198278116977867481109),(523,224306882388046),(525,9445746396616225054880),(531,179776191578188),(546,9445818460806728720560),(547,8389353532),(549,77380144799411770892746909),(568,122060287959238),(571,123709488226505),(580,1819489987478298665),(584,77380144799411770624311449),(591,247606143699950350403966746630),(607,1139531116677685405),(634,1744440747103489872843257378029572),(635,4169419059958408093734),(645,29017724957496905462022151),(660,307043285734533586578026397724),(669,58337349206892656512991262),(683,131407277523143),(684,130857454854342),(686,1071984270166859976),(727,3837386691975785865248),(735,77380587633871627650564301),(744,77380587516765932978880542),(748,3837386668332527419400),(753,8301759998481479745564),(762,76473450421154808844435486),(776,140753462083774),(777,14161526967),(806,5192853998653645111529437982343196),(810,1153060608667254972),(812,32989308690457),(818,1135032463845720133),(827,1139543210634780829),(831,213856219611140),(832,6509797396),(833,216055242866692),(834,218254266122244),(835,3726571104149598183449),(836,213858904293420),(837,222652312633348),(839,224851335888900),(844,3350793),(849,563007134804353069),(862,833250047998459944),(863,16617317571323426640533852214314336262),(874,3350817),(877,3252517),(881,3186983),(886,8302030215556687446044),(887,216057927548972),(889,217707194990636),(891,222105241501740),(892,224854020571180),(894,1153054011261960382),(897,463926292258414633),(898,213861052039244),(900,216060075294796),(903,1787976884512931844),(905,1787951594202193945),(907,3350845),(914,3984965149811403989012),(917,3252549),(918,67793143076199806729074547564778790950),(919,3318085),(923,3252551),(926,222657145061452),(928,217709342736460),(929,224307217989731),(930,222108194734179),(932,4169450606598088564777),(933,134156257886308),(935,4612176966318350024741),(936,1139544861512933572),(944,1783478785061609504),(946,1139536614571647133),(947,3318111),(950,1837536825943212090),(951,1819522427433730106),(952,4612172464368527114300),(960,3837377668281373466665),(962,37782769240639187515318308),(963,1134992872366907445),(966,18135842856281024290144260),(968,1040457421293019305),(969,32989040254996),(970,292763116058705949),(971,72846082639502610793832584),(985,13422600261),(986,306290687690516009587354968903842972024848),(991,833201119059836952),(1077,7895931627206777421888),(1092,292766964819157021),(1094,56631359103055),(1095,1080990366620786742),(1096,8302025743848535761056),(1097,32989040255001),(1099,1098984424098472089),(1100,972895731106570438),(1101,9445858996502916497566),(1102,140753462083795),(1103,1153060609002873052),(1104,122060287959250),(1106,9297884160865784561694),(1107,8302007711854551572616),(1109,495453140528439366),(1110,1139544860908855484),(1111,3505286745255513260062),(1113,9224480044422792798398),(1115,139102986444981),(1116,8302025743849005523104),(1117,1013430876934512799),(1118,508967237945262128),(1119,57181517660167),(1120,12349530271),(1121,8597047484457519939624),(1122,833250047998476328),(1125,9076811512392851906713),(1126,8006751703237483102272),(1131,77380144799410671112683673),(1133,30240126828564),(1134,42041906573270440252408935167459459104),(1135,118761685827743),(1136,3320765255823988736044),(1138,9445602261634255151257),(1139,12752191671),(1140,123708011438222),(1141,77380587615845131224531102),(1142,9445872513898734067869),(1143,118761685926047),(1144,833250047327371304),(1145,6825997952930667626524),(1146,8560316189677018726536),(1147,9445872508949925167261),(1148,8389402692),(1149,1139511323186667673),(1152,725165861937872926),(1153,1153060607592603709),(1154,972895730301075639),(1155,1139534415481462938),(1157,77380587521269540660576461),(1158,1507511),(1159,77380587521266241588428957),(1160,9445746394416664535193),(1161,9445872513899069612189),(1162,14429913271),(1163,14429913142),(1164,77380587377133459179020441),(1165,454896551270359060),(1166,563012082607030332),(1167,7969898751338826858641),(1168,508942496047562769),(1169,887266306565939270),(1170,1153060609338491102),(1172,2140029502323630850052),(1173,32989040255012),(1174,30226466255621554296102916),(1175,869295895300251801),(1176,139103792046285),(1177,34088551882790),(1178,29140413874201),(1179,1139545962031309010),(1180,6509994013),(1181,454903698095939604),(1182,1026930679088717888),(1184,4169401060404647960601),(1185,563017031214440493),(1186,508960090515308561),(1187,6778749001),(1188,98966515687445),(1189,77378373754336014710857885),(1190,1026930678283411508),(1194,30240126828569),(1195,125357747904517),(1196,134155989721157),(1197,54429986775078),(1198,328785314934104084),(1199,88512363921416),(1200,508962288599375942),(1202,1613844),(1207,53332622442525),(1208,1153060609338491070),(1209,819741999438938137),(1212,68723033915421),(1213,292764215905927199),(1214,1220700),(1215,563017031214735452),(1216,68009493773195773224362132),(1218,68010194889103605864071327),(1219,68010194893611054185111712),(1220,562985690770677785),(1223,8388845588),(1225,4665518777507808689520197888180360),(1226,8523409192380991725769),(1227,1139534415212847287),(1229,9445859000901164318879),(1230,134156258156613),(1231,864792289363886105),(1232,77380587521266241387438240),(1235,77379554463065167451390111),(1237,563017031214735420),(1238,4169432575156343152648),(1241,896273507364388902),(1243,12953518263),(1244,9445872513900143747260),(1245,307038147467718261842412470276),(1247,130857387614406),(1248,15973810407),(1249,123709555400902),(1250,127558852731081),(1251,1085494519158988998),(1252,3837283095438514528273),(1253,508966136420106257),(1254,131956697014313),(1256,495453140528439334),(1257,123709555400914),(1261,8486367012868504215616),(1262,56631627399206),(1263,8302012213254752370740),(1264,8389042205),(1267,9445840982104407130316),(1268,1135007172259709015),(1269,16040198287),(1270,12953510069),(1272,136128899390811753019257731592570915749892),(1273,508942496181780497),(1274,810733703222796349),(1275,633901773896676373164203933900),(1278,16175128745),(1280,4612194980714644938793),(1281,4612172464368527310884),(1282,563005483657699353),(1283,4169432588350818648072),(1284,77380144799411771899830473),(1285,62128917159968),(1288,1153060609338359998),(1289,218256749305860),(1290,563012082607079492),(1291,1837530776884428881),(1293,4169459613798752714829),(1295,53332421115935),(1296,14429962423),(1298,33853465129440271045066768),(1299,508942496047636512),(1301,14967037982),(1302,1098984424299995164),(1303,6509797401),(1304,74356907868128919269482655),(1305,6174285849),(1306,9335160520959879397580),(1308,1842002486311985160),(1311,468430992873758767),(1313,16510279839),(1314,6510305348),(1315,9334872255941459755036),(1317,1139544858291314836),(1318,106115557138556),(1320,77380587588827933520355534),(1322,106115690315806),(1324,1098984424568447157),(1325,139102650900639),(1326,1810452),(1328,3837386691973973729321),(1329,19345063877848428137775132),(1330,9335065894779699314712),(1331,120959232548988),(1332,468429891953041416),(1333,454907547728814105),(1334,17249050688),(1335,6913040391),(1336,4169450606599095320655),(1338,1139545960554700990),(1340,10603651097),(1341,10469187605),(1344,68725651284027),(1347,37480832969667857997201452),(1349,4612194982366664204324),(1350,563012082607071292),(1351,436901396495933460),(1354,30224768984008543076139012),(1355,1126030763626258622),(1359,1139545961830138078),(1361,1153060607727427743),(1363,8389271629),(1365,1139545961628680382),(1366,92369178132567),(1367,67077122334770),(1368,486445941273698340),(1370,16510279743),(1374,12027664488512367419431),(1376,66498484090639526938181777),(1378,3837359659931050475552),(1381,132506655056073),(1382,12953575454),(1383,31435871794158843363450912),(1384,486445941273698372),(1385,277331515718272867916317237309),(1389,127555161366537),(1390,463906499438460975),(1391,468430992672694351),(1392,120411020517574),(1393,307042983687456031321362907180),(1396,722988418740655753939327975428),(1397,55531511422981),(1399,563017030878896181),(1400,131407076196551),(1402,77379554490087314904653984),(1403,9445872513900143747292),(1404,468429891483254792),(1405,127558718357613),(1406,1080989266169634856),(1407,1139545961628442814),(1408,508960090515644448),(1409,122602056810576),(1410,30225949719762040749342724),(1415,6174449689),(1416,224855966556164),(1418,4169459613797343305745),(1419,563000535318634528),(1421,77380144799411771564171424),(1422,6376087572),(1423,4563836953),(1424,139104396026076),(1425,8892344075504718184593),(1426,76473450434700800018350225),(1427,846776247090618516),(1428,1153058959735447774),(1429,53880163885111),(1430,35737685082141),(1433,7969862727490012913812),(1435,77380587633871627650441309),(1436,139103321890973),(1439,8301940144115842973841),(1440,6789163015433339699345),(1442,436900847075991583),(1443,77379554490089513994952861),(1444,1139544862318461157),(1445,77379554490089514531545245),(1446,67076786413621),(1447,7121204408760111628424),(1448,62871263855890825760325768),(1449,1153054010657857726),(1451,68010268698602297154412704),(1452,9445818456958974894240),(1453,292766964819157017),(1455,184665178586120209),(1456,9445746396616225120416),(1458,68010194893607205894095007),(1459,68010268680583500598075549),(1460,4169459613797343305769),(1461,106113140752436),(1463,436884902144081951),(1464,135254628827351),(1465,1108007568822436055),(1466,508960088569397265),(1467,127558718480580),(1468,72846340934460285912645768),(1471,1648379043718479911),(1474,7969898764534040232089),(1479,1499295),(1480,1031424932129874068),(1481,2089249138005804045390101610545156),(1489,711647912471830561),(1490,9335137998564367016093),(1491,224853684822022),(1493,131956831232073),(1494,436900845800644625),(1495,67707741933633084106899601),(1496,28110071226967416943869958),(1498,563000534513369133),(1499,131957436235919),(1500,12027736547755672788998),(1501,37480316321214507757486100),(1502,468429893161000996),(1503,562985691710226461),(1504,8388845593),(1505,13422600212),(1507,139104396042430),(1509,626473226744648405331644784657),(1510,1130538761300140230),(1511,9076870063036634284222),(1512,8389402644),(1514,222855504012178968680335556614),(1515,8892199942722040496288),(1516,9076843046386605293767),(1518,67707741933638032379027604),(1520,7969898756287098986644),(1521,114905475432480),(1523,9445818456958974501009),(1524,59380540940324),(1526,138554573168781),(1527,8389435469),(1529,454893802491289620),(1531,463926291520200745),(1532,594282856124500891624589729940),(1533,5192923328738667914020240177209492),(1534,31435871794153345201283110),(1535,3800484172986658922532),(1536,454892702778163205),(1537,1139545961628704990),(1538,30528955964940593987493894),(1540,33539064520742),(1541,3837386668333064380454),(1542,495453140528185351),(1543,1139540462862344349),(1544,9297717489193711812632),(1545,118209782292633),(1546,54429382639636),(1547,131957302001873),(1548,255044061170355068633245335556),(1550,3542202753600092471326),(1551,122060489285830),(1552,8389353540),(1555,1648378493358686247),(1557,67707741920127233496916116),(1558,468422195304538120),(1561,3209981195394148900868),(1562,68726792101908),(1563,106115154387103),(1566,9445859000901164343455),(1567,12953510057),(1568,12079800341),(1569,563012082606710825),(1570,2515298598550983041090666382344268),(1571,563017029805154349),(1572,7933005276386621071508),(1573,2292169807269803029477903456124964),(1574,30830486416546749686530052),(1576,1576312652513779742),(1577,30829305680793252013326340),(1578,9297992271997732044824),(1580,828759099802067089),(1584,21762140573662811898560516),(1585,7969822195093232361617),(1586,4169459613798484222000),(1591,869299741644218392),(1593,30226798337545628379684885),(1594,215419702678525960755936960532),(1595,1098981675453817001),(1596,7933005263191407755409),(1597,1918587497650908610564),(1598,1783478785128718412),(1599,27203708962205362278154244),(1601,15503655095),(1602,563003286044024863),(1603,4612194982366663966756),(1605,30830929165428868883472390),(1606,3837386668332997222408),(1607,463904850171043881),(1608,309519165997544756920166334510),(1610,134152566505533),(1614,10773132750418941878293),(1615,468429893160902701),(1616,33551012259561783922475052),(1617,25994783138088232987705348),(1618,3837386693623442481193),(1620,436884902143983641),(1621,161082346160172),(1622,8389492827),(1624,6936696433976766726237),(1625,279808000370424894123485380652),(1626,279805884750272090970706542631),(1627,1787969187931693065),(1628,2140070035821533798404),(1629,68726255525961),(1631,14905203422929881440260),(1632,68726255476809),(1635,468429893160738821),(1639,3837283095438514528281),(1640,68010268698602296885641361),(1641,143617668984422448746939432964),(1643,68726725271643),(1644,4021845109568224796722),(1645,563012082741321801),(1646,563012080190865453),(1648,279801652587471656092023791660),(1653,67707741920127233496948889),(1659,468430992672546863),(1661,7933005276386621128857),(1662,7933005268139679883412),(1663,139104060506341),(1664,1787958190533656582),(1668,54406237107581989438259225),(1669,292768063861006357),(1670,508963938873499696),(1671,139103321907359),(1677,1139545960756265150),(1694,37480242601799905253621788),(1695,72846082666534654992187544),(1696,100616588558366),(1698,1085491220019667089),(1700,12282405017),(1701,1153060609002889438),(1702,12839492374438441771036),(1706,72846304040972138493558980),(1707,8302025735601191895199),(1708,9334917245206341795870),(1711,105565397712926),(1713,310765968152494085),(1714,508966138500735047),(1717,138550747037726),(1720,68726724984891),(1722,4612176961917619044372),(1723,828762948830134302),(1728,3726535066004918345748),(1731,1556663),(1742,106115020071065),(1744,42539859956990005817630623460444332184),(1751,1013398437112299536),(1754,76472675473252830457069592),(1762,72846230253987597116801177),(1777,12819292224),(1780,217711691669582),(1781,1499200),(1782,9335047906772287815708),(1783,1139543212245459140),(1793,1783461190794838047)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1884193 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2124325861d1929 0x18c1bb83e904a2 0x118c04f8285000a 0x16342a0406388c2) (w 0x2d61c5888500f7 0x212a031c0631035 0x104c29f854f0b1a 0x14bc0fc8849081a)) (q (w 0x111c3028603051e 0xa2417e85a30c8e 0x34c001881f105e 0x18c230836d08c6) (w 0x14bc24f4127800a 0xa0c17e8bb5051e 0x118c05280dd04f6 0x33c3e0417188c2))) (q (q (w 0x30b44ef80fc830f 0x6143d2803f008e 0x19fc3458693042e 0x30cc06e81ab0606) (w 0x27c26d87f3012e 0x43c0728003103a 0x5c441b818701ca 0x540698003024e)) (q (w 0x14031846308c2 0xa241418250821f 0x1184231810f07d2 0x2f82087c00500c6) (w 0x8841a841278902 0x1d120c2c28f093e 0x1dbc379860903d2 0xaac0c282ed05f2)))) (q (q (q (w 0x49c33285250e5a 0x20b4041840d0826 0x1a2c342887b0006 0x1dac13d80db18a2) (w 0x6544e585d28107 0x8b415583570aaa 0xa3c24f81850442 0xbe437b418584f6)) (q (w 0x2b740c2818785da 0x199443485250e8a 0x124c304846b024e 0x6dc367808307a6) (w 0x1e2c342868b01b6 0x37413d87d30fda 0x2b405880a50256 0x20b4427883f10f6))) (q (q (w 0x27c0698003021e 0x18c2318461002a 0x32460e4063800a 0x15446088008107) (w 0x320c39883b706f6 0x101c26d8b1101d2 0x540698083081a 0x18c0e8846308c2)) (q (w 0x1541bb815280ab 0x1184231809f0f7a 0x18c6a4806303a2 0x27c0e8824e80ab) (w 0x18c02a849308c6 0x1f2c056883680ab 0xa0c17e8cd8821f 0x93e0f187c10c0a))))) (q (q (q (q (w 0x20c26d8a4303d9 0x11840698377049e 0x154311800508c6 0x16343e7424f80c6) (w 0x1034209854f0a7e 0x180c14181f90b46 0x34c0f187c10f9a 0x14230836d08c6)) (q (w 0x9461278aad00aa 0x3a406683b71609 0x284041840d080e 0x118400a80d304a2) (w 0x3142041c24f08c6 0x1f04101876b0192 0x34c04183e90506 0x142318461002a))) (q (q (w 0x31040f1408380aa 0x1423180830926 0x8ec323408380aa 0xbf40f1c52f01d3) (w 0x8ee40e82038506 0x149441b81011299 0x80e11d82c30406 0x20a42c583b71045)) (q (w 0x104c2a7853f0036 0x180c0fc840d080e 0xfa43238447029e 0x209c14182fd0b46) (w 0x3941b682a3103a 0x118402a80830406 0x34c0318463013e 0x1a1211dc003000a)))) (q (q (q (w 0x543a0850b012e 0x26040db89f4849f 0xdbc1f488330c96 0x35dc26d84d9049e) (w 0x27c2308055106e 0xb0c00280d308c6 0x8ee03180830476 0x1b7c00d872f0621)) (q (w 0xa3c206840703b2 0x53c30281f9176a 0xbf41f48647088e 0x394101823b0506) (w 0x118400a80550106 0x140018463013e 0x15603182a301a6 0xe141c580671109))) (q (q (w 0x1204026879680c7 0x15602a881a80cf 0x20e26984cf045d 0x29c02a80cf148d) (w 0x143de808308c6 0x165c2dd853e81a7 0x80e04f829e83f3 0x34c0e8822f88c6)) (q (w 0x84a069c0550c36 0x186c14f423b8b26 0x94618d8b26849f 0x1f543f081ab1301) (w 0x186c16482028513 0x34e069810d00aa 0x118a099c4810265 0x148429a40d381a6)))))) (q (q (q (q (q (w 0xa76164824e8407 0x6e43e38def0fa1 0xf541bb836f0f9a 0x20c28887c10256) (w 0xdb426984cf040a 0x816231819708c2 0xa963e880ad1079 0x25243dc80b10f81)) (q (w 0xefc1e08212854f 0x69428c851b090e 0x36c0f684c50cd6 0x65c55684cd08d2) (w 0x43c1538345059e 0x140698463040a 0x1742e1420580aa 0xf52153c13f0cae))) (q (q (w 0x96626784d304b2 0x9cc334859b0125 0x1343d8887f08aa 0x218c0cf81910372) (w 0x209c41c87ff0a22 0x9641bb83e106de 0xdb40018469023a 0x13542318461002a)) (q (w 0x81440584cf09a6 0x24e002805501a6 0x4ac154c0a3075d 0x541bb83d504b2) (w 0x814072846308c2 0xace00284cf09a6 0xacc41c89390fcd 0x24e069880b0126)))) (q (q (q (w 0x11a41668baf0f45 0x5a427f809f068a 0x7e440c42b38322 0xacc61981b9056b) (w 0x47412c83e10a22 0x118400a836d0006 0x202c26784d308c6 0x1402a80d3040a)) (q (w 0x1f6a159c0930a4a 0x37bc3f542a98552 0xdbc28887e10372 0xaa449c825907c2) (w 0x202c04985250566 0xdb402a84d3099e 0x34c2318461002a 0x24e10280e5000a))) (q (q (w 0x37e33581b701bd 0x208a0dcc837129a 0x21da06fc82501be 0xaa609388791a96) (w 0x133420684131156 0x148415442b3824a 0xacc60e84930c12 0xaa606d84cd024a)) (q (w 0x149c0f7823f0de5 0x179c455825504c2 0x103420384131a1a 0x24cc12085e88567) (w 0xbe4379832704aa 0x149c295828f05da 0xacc60e84930c12 0x22ac0f7424184f6))))) (q (q (q (q (w 0x87411f840d0826 0x1824249876f183a 0x37b4096421d8dd6 0x90409282a910c2) (w 0x874295828f05d6 0x1334001894701be 0x47404f80550c76 0x4ac3b58c510d0a)) (q (w 0x5406e868b0dd6 0x240423180a508c2 0x14405827b01b6 0x6e440a82050126) (w 0x8140698461099a 0x19320dcc09300aa 0x1bac4a3866b0482 0x36c3f387e518a2))) (q (q (w 0x2943b5868b0d0a 0x202409580dd0162 0x15426680030372 0x34c2318461002a) (w 0x202c0498205000a 0x30b4134803e8373 0x202210ec0031a1a 0x178c3f2424181a6)) (q (w 0xbe437942a99202 0x1d140d6818505da 0x3074249860908d6 0x1e2c0588003043a) (w 0x4ac3b58c510d0a 0x1b2c349827b01b6 0x29406e868b0cfe 0x1de2628076830b)))) (q (q (q (w 0x204c03b81f90fd5 0x2c140868185024a 0x2943b580db18a2 0x90409580dd0162) (w 0x24c40581b90a4a 0x118400a836d00aa 0x814072800508c6 0xa8c4788d7680ef)) (q (w 0x6162fa88028127 0x2a8c15a86691055 0x200c6f787f8835b 0xddc1b782db035a) (w 0x23020d6c36d0546 0x19a441581b98586 0x172460642059546 0x6143348393124a))) (q (q (w 0x6b40a782051006 0xa8c26680030126 0x118c26784d50c46 0x61604187bd08c2) (w 0x6b60cf81a70f39 0x6b43ea81b30f3d 0x6b60b485110872 0x27ac5d782c3100d)) (q (w 0x594333809f08d2 0x188c31a84cd0682 0x13411d420589fe 0x251c53787f91002) (w 0x11c082421d8586 0x3c1d48ba30906 0x53c395821d06f6 0x13fc151846918fa))))))) (q (q (q (q (q (q (w 0x27c04184cf09a6 0x2c40d68461002a 0x13543f882c308c6 0x92c10a400f8006) (w 0x1fe42f8804d0b32 0xf841b783e90ffe 0x1fc4161800f06ee 0x24c05881ad040a)) (q (w 0x118c23087bd030a 0x3e00184d50106 0x118c041c0ad0f79 0x1f820c2c8090127) (w 0x6dc47987d90202 0xa8c154840b1026 0xb820d6c0b1013e 0x200c37683ad128e))) (q (q (w 0x2602102c1250c76 0x20ac43382158586 0x22ac1c9814e843b 0x21946f6834f06ee) (w 0x102c10e85d70922 0x6b4409820509b2 0x118c230809f0162 0x2a8c49285c91012)) (q (w 0x188c1518003024a 0x1dc007818501ca 0x1334002805501a6 0x81668787ee835b) (w 0x6dc0e089f30f39 0x37c3ec423b82d2 0xb0c4c0880e81bf 0x814205823b01be)))) (q (q (q (w 0x204c3358a110642 0x27c23082410162 0x3c0c281ad08c6 0x1426680030c46) (w 0x1603b80d300aa 0x3e42080cf0f89 0x84202ac0ab1621 0xa9c3e385990096)) (q (w 0x1e6c1258a070342 0x178446e8bcb0012 0x1ee46da82590636 0x3c02a87c30f76) (w 0x91431a861b116e 0x12b426a84a3155a 0x12ac2818501095e 0x117c04f84d3082e))) (q (q (w 0x2f2c401400f800a 0x67c0d983370f3e 0x1de30d86350636 0xc6c069cb27100d) (w 0x3c40d87d7013e 0x1425784ad0006 0x61654787d2801f 0xab20d0ca8f0f89)) (q (w 0xc8c2ea835301ce 0x168c37c85e70502 0x237432b825504c2 0x1f0c3dc8db50636) (w 0x186c45b81a1151e 0x12b425181850c6a 0x105c2818501095e 0x1234269873d0f12))))) (q (q (q (q (w 0x34a073c0050956 0x206c3eb831b016e 0xc00284af095a 0x31da007c00f01ce) (w 0x1ee2069c61b0636 0x93c04f80d3151e 0x12b426a8aad04ae 0x39e0e88005095e)) (q (w 0x39409488fb1821 0x12bc00782a301ce 0x3e00284d5095a 0x202a073c0db1015) (w 0xb244c04129805e 0x616416887b10d2 0x94416482890fc9 0x241dc818501be))) (q (q (w 0xf9c232809f1866 0xc60e84b307c6 0x202c002848d099a 0x26094800f0552) (w 0x203a06fcc2b1049 0x260407d8027185a 0x2dc06f810d0592 0x1f5c154800308d2)) (q (w 0x26094800f0012 0x1ffc15589f300e9 0x187c40088ab0aaa 0x20143fb866b11d6) (w 0x5a40e181ab1b5e 0xb24127826c80eb 0x206206fc003100e 0x8342fc824b0bd6)))) (q (q (q (w 0x146407a85a30426 0x186c335864f0a36 0xb2406f881b0c6a 0x104c4098075100e) (w 0x12d460e840d080e 0xc4058009096e 0x1424684a3099a 0xd4a004c129001e)) (q (w 0x187403d400f85e2 0x37e1b6893d00eb 0x2432004c0e70011 0x26404800903a2) (w 0x39e00284ad1025 0xa140cb8a8f0f85 0x119400b870e830b 0x37413d812b0526))) (q (q (w 0x6860418008832f 0x954149827d1895 0x179c2f7852f0a4e 0x17243e287d1188a) (w 0xd04333866d0cd2 0x1f4c3dd86351546 0x13542668465151e 0x6140d0862309a6)) (q (w 0x12ac63e8417032e 0x1424684d30a02 0xd3429441858012 0x21d4077829502b2) (w 0xde40068017039a 0x123425189bb1a7a 0x33c23283e710f6 0x1e5412a8c7482b3)))))) (q (q (q (q (q (w 0x734092818105f6 0x21ec2668c1d0ba2 0xf9c06781590192 0x6143e5810f08ca) (w 0x241428005091a 0x315412b40e781ce 0x2eea092c0e5105a 0x1a1413f829105da)) (q (w 0x56623283790a42 0x12ac3a081971015 0x1424684d3082e 0x22c40641858012) (w 0x201c0dc87ee8343 0xc07384d5030a 0x616134852881cf 0x9f4110832b11c1))) (q (q (w 0x2cb414a835706a6 0x6b60b782fb0162 0xf9c3b58ba708c9 0x7362468c1d09ba) (w 0x35343af81970eb1 0x204a0cbc0dd039a 0x19cc6d040e781ce 0x1f7442081a5067e)) (q (w 0x30fc6af423b8fea 0x1334234823b155a 0x8ee07380050946 0x1eec0f6823718e9) (w 0x5a40d2835306ae 0x1b5c0ec41ed850a 0x19fc297822d0483 0xa5430280170c8a)))) (q (q (q (w 0x3340618b1f0522 0xbf43de8003015a 0x8ee004823b048b 0x9f40438223061d) (w 0xa5438b86d50332 0x443af80ef0526 0x10546a6800d002e 0x40e68465080e)) (q (w 0x2400280ad1376 0x1f4a008c0e709fe 0x7c4124419994ca 0xd2417c86e30d12) (w 0x1d5413e854f069a 0xa5420684150826 0x12e40778293182a 0x3400b80011a7a))) (q (q (w 0x119400889bb07ce 0xc11d8199015a 0x13fc0048005091a 0x1fd2000c07301ce) (w 0x19ac6ac82e30362 0x4627f88a50c6a 0x29d4308861f176d 0x210419f866b11d2)) (q (w 0x2172039c7f5109e 0x35620f8c805186e 0x34fc03981f10136 0x1e52008c4ff0022) (w 0x8ac3c6805904a6 0x1a7436281130262 0x196414a80170d0a 0x30c00882fb0302))))) (q (q (q (q (w 0x11a40cc8465019a 0x39c24684a3099a 0x12dc00480b1155a 0x1660028001096a) (w 0x1f0c3e9809b0f89 0x16426d80c9035a 0x133400084b7096a 0x60048005091a)) (q (w 0x1660e181b70fbd 0x1ce4668b8510a1 0x202c4038c3f1019 0x26c40641138006) (w 0x4c60db87d68137 0xee41d9801f0399 0x16c3fc419980b6 0x27c22f81b9024e))) (q (q (w 0x320c2a788008373 0xa4430388c1039b 0x104c6a082c30372 0x12340018c1d081a) (w 0x39c000813109fe 0xbf400284b31016 0x33420dcc1130012 0xdd403e41f18902)) (q (w 0x3640a784650522 0x53a03ec4db07aa 0x123407284b301b2 0x1914297892c829f) (w 0xa4414a8605002e 0x136c03e814f08ca 0x123425982fd0372 0x24000811301ca)))) (q (q (q (w 0x814092407d800a 0x18c0c28886824b 0x205c4fe845880c7 0x19ac601851b083a) (w 0x1a5401f807100c6 0xecc1dc86830716 0xb0c4c0880f01b2 0x27c05980a5100e)) (q (w 0xf7c1f183e708ca 0x1f409284db1a7a 0x1334001880b0c46 0x39427f848d0946) (w 0x39c00081130262 0x6b201fc0050012 0xc3f8806389b6 0x202c04d881a80fb))) (q (q (w 0x1401f84b7099a 0x207c687807c8137 0x73203ec003105a 0x18c60e840d0826) (w 0x1f440582c31182 0x12d404d8b2d0c0e 0x1234000803f096e 0x39c27f8009000a)) (q (w 0x1e4c052849e8003 0x17bc32082270b4a 0x184421485c90bce 0x6f463780690a36) (w 0x11a43dc87c50ce6 0x37427f84a30006 0x214582403f84f6 0x236c232885b002e)))))))) (q (q (q (q (q (q (q (w 0x146404f82cb0cde 0x13424081270206 0x18e27f84cd0752 0x2394308826f13d5) (w 0xb2c33988e9067e 0x902034c8510ff2 0x2ec446d867f060e 0x66422f837306ea)) (q (w 0x12cc2468c1d080e 0xc06a806300d2 0x12cc06e84ff0946 0x4067803f00b2) (w 0x39c26680050012 0x98424f403f821a 0x18e17e80851a1a 0x11a43dc81ed03bd))) (q (q (w 0xbf406784a3099a 0x307401f80d500c6 0x1425980db091a 0x13fc00080dd04f6) (w 0x1f6001800901ce 0x21615182cd01fd 0x21a04dc74f0ee1 0x26c24f822b0442)) (q (w 0x21409387e10f6a 0x114031807d0552 0x2cc02d867f0d26 0xa3c5d880d5013e) (w 0x10541a282fd0f26 0x36c60e803f080e 0x128c00184b3019e 0x13fc1428005091a)))) (q (q (q (w 0xa8c13d80dd01ce 0x65a01fc0090002 0x13fc002803f01b6 0xfe004800101ce) (w 0x1b5c304852b03b1 0x354347867f0eda 0x119400b82f3060a 0x2c425b88db0522)) (q (w 0x406e827b007e 0x1424680030012 0x1612b884e8003 0x260e882c51081) (w 0x2441782bf0211 0x324002403f955a 0x202c4f6899e800b 0xfc031c7bd1012))) (q (q (w 0x8c51982ae807f 0x1184236850d002a 0xfe01f8463012e 0x22dc42080d30fbd) (w 0x12b42518aad000a 0x30fc4184005895e 0x1ef45568005105e 0xafc4184005807e)) (q (w 0x14004c009105e 0x34c3dc4005955a 0x358c232407d8f86 0x1f4a02ac0551622) (w 0x1f655687c100fa 0x1542878405082d 0x11b403e818f00ab 0xfc25684af000a))))) (q (q (q (q (w 0x2ee428740058002 0x345888c190e76 0x3345ea816901de 0x267c52a88e6807f) (w 0x1ef403ec0c91016 0x1efc061803e810b 0x81c47a403f88da 0x22b41b386190412)) (q (w 0x213c42183190cda 0x36652a82bf0fba 0x164c1bc8c1910b1 0x1ea2073c8511186) (w 0x9c02580ef031a 0x36442880e70792 0xdb41988385007e 0x334061846508da))) (q (q (w 0x2143df80ad0192 0x129425684af0956 0x400180930946 0x13fc2348485155a) (w 0x2cc16c403f800a 0x8c2318b45010b 0xdcc03f409388da 0x63c02a8b0e81b3)) (q (w 0x1401f846d0f7a 0x47c23140058002 0x160178004807f 0x27c286816917b9) (w 0xb2c27f846908c6 0x14ac17f860880ab 0x5c0ce80e78d1e 0x3fe46d879308ca)))) (q (q (q (w 0xea402680fb013e 0x364602410984f6 0x21a403fc07f070e 0x1fb4675883f0212) (w 0x3740d1814708da 0x13fc23480db01aa 0x15425784ad0596 0x400281a1021a)) (q (w 0x1fe256807e80ab 0x203206cc27b01fd 0x3004073405580aa 0x39e23282930522) (w 0x16a40e982610465 0x182431886f305f2 0x10fc56e852100ae 0x31341ea827b0d3a))) (q (q (w 0x24c3428b050ea6 0x2e9c1f084050756 0x6240c88097002a 0x118c2848461007e) (w 0xfe23680230a1a 0x207c3ec88fb1039 0x143c21c87a680af 0x19a40b481b3109a)) (q (w 0x11a406988ed19d6 0x1f5c404863509fe 0x33aa02bc81b00ae 0x27a43f6883f033e) (w 0x33aa049c469105a 0x11a440484ff00ee 0x13fc1518093100e 0x12bc256805701b6)))))) (q (q (q (q (q (w 0x4072803f0946 0x1f5c001800500aa 0x39402a803f095e 0x24ca02bc001000a) (w 0x17bc12a834b03de 0x24e256881a80ef 0x3940008055007e 0x6444a240d3800a)) (q (w 0xf1c0c88be281ff 0x166c026836d0292 0x1a140be87608213 0x8c04b80b3010a) (w 0x227c084408588da 0x426421884d0cd2 0x322a08fc2c30431 0x143c3b0840502b2))) (q (q (w 0x227c3d588630322 0x120c4338c630cd2 0x119408482c3023e 0x39427f8469010a) (w 0x4262368023070a 0x3f208fc17b1031 0x120c3d58125808e 0x22340b48191023e)) (q (w 0x2e9c34284170ec2 0x35406c809f0166 0xe1427f84690212 0x12ac25684a50946) (w 0x15c236802300fe 0x3940008055007e 0x34e08680d3000a 0x322c3a081590d7d)))) (q (q (q (w 0x2ec41a685ef081e 0x1294011817d0a0e 0x42623284ab095a 0x1341e385991029) (w 0x10a4232836d070a 0x10143b08c8b02b2 0x318a08fc46d0a1e 0x210c24187ab0586)) (q (w 0x11a40428109023e 0x12ac25684a509fe 0x15c236802300fe 0x43400280e5007e) (w 0x402a80d301fe 0x22342078076810b 0x105c50b87610dca 0x2cc5d386850d06))) (q (q (w 0x34c04280d501b2 0x1fc25684a50006 0xfc02b846d0046 0x14072800100aa) (w 0x15401f84af0fae 0x1600280e50002 0x26556800900c5 0x2201fcd090f81)) (q (w 0x1ecc0a94009805e 0x27c29d8461009a 0x37c4ed405588c6 0x1cc1d4846108da) (w 0x15442a87f70356 0x12dc3eb405581b6 0x2034251892f14ce 0x43400186bd00aa))))) (q (q (q (q (w 0x400280090342 0x243440540099012 0x15e316849880ab 0x15440481d11015) (w 0x85a039c02f00c7 0x2bc34582d902de 0x118c181809701ca 0x342c11a82ac80ef)) (q (w 0x16c43798077064e 0x18143168bd5160a 0x1a14325864707d2 0x25c0a180af0606) (w 0x39423184611502 0x15203bc46d0046 0x1f5a03fc00311e2 0x2ca440b4085816e))) (q (q (w 0x183433784f10716 0xa7c40c87ef101e 0x321c0a940d38202 0x117c63d801301a6) (w 0x34e25b802301ca 0x34c2328bd5101d 0x129c25980230202 0x21403f80d501b6)) (q (w 0x201a03fc4b7021a 0xc409807f0592 0x229a03bc07708da 0x1dc404407f8902) (w 0x21a430e80b480ef 0x404127836d0cca 0x11b404f88070592 0xc409846308c2)))) (q (q (q (w 0x14004807300ee 0x11b2042c8090002 0xe443a040b5870a 0x13c43eb80890952) (w 0x19ac31a8af71226 0x12a419840898946 0x224069c7d50ff2 0x2bdc09989570d0a)) (q (w 0x19ac31a89130946 0x305a044c3e706da 0x12041e483c50b32 0x92c10640d9809a) (w 0x146c07a84290be2 0x34c27881ab0a32 0xdb4044881901b2 0x168c14e809f08ca))) (q (q (w 0x186c335864f1226 0x201c164881b0c6a 0x35406e846d070a 0xc409806301b6) (w 0x14004807300ee 0x202404284a30002 0x18e00288128013 0x129c304852b13e1)) (q (w 0x119423680170c7e 0x236c14889e108c6 0x1914297819c80e7 0x181413f80170662) (w 0x111c148829508ca 0x88404381fc80ef 0x74c14740858456 0x10dc58a408785f2))))))) (q (q (q (q (q (q (w 0x1fd452a8d568113 0xafc6af40d39082 0xafc42140d381a6 0xcc403e80d310a2) (w 0x129c3de80c90186 0x20c23284630946 0x1f60048063155a 0x32400884f10055)) (q (w 0x128c03e84690f7a 0x18c556808308c6 0xbc000846d0012 0x9141028d6a8023) (w 0x443de880b0192 0x46017800900c6 0x205a015cc3f10a1 0x37a44a388150f22))) (q (q (w 0xe2c1c3838d0d0a 0x2604015846d070a 0xc462880b100e 0x2cc052809f0002) (w 0x4400480b100b2 0x13c4034402b80c6 0x18b430440698ff2 0x251c1988c7300fb)) (q (w 0x1a41c38de908c2 0x36c2368807024e 0xac13d80dd0d0a 0x29404f80010006) (w 0x2405880590166 0x206a015c0630022 0x36c403880d0346 0xc058802b0342)))) (q (q (q (w 0x1ca015c0110012 0x14000811304f6 0x2a5202cc02b0012 0x119400b822901ce) (w 0x35446d829108c6 0x1640d0827b01ba 0x4400480030056 0xcc46f484608057)) (q (w 0x97c7014059870e 0x1a60bc835706a6 0x1e8c0db8481123d 0x1e72039c7d91046) (w 0x2d02069c1b70382 0x49c42187ab0586 0xb64034807301a6 0x127a034c09f01ca))) (q (q (w 0x26c2028411010a 0x5c41478bb11bd2 0x114034827b01b6 0x1a1434a86cd00b2) (w 0x1dc05280b30d06 0xc4f082fd088e 0x152022c02301ca 0xc403880b0586)) (q (w 0x309c193893280ab 0x2240ca40598baa 0xbac40c832106a6 0x187c0968b290cc2) (w 0x1643f7881709e2 0x1314407838b070e 0x1e2c40d86350cd6 0x2cc34186cd174e))))) (q (q (q (q (w 0x49c05280e50046 0x27c0018045100e 0x11b402a80db0552 0x2c4000802b00c6) (w 0x1f5c00880050012 0x42034c0090162 0xbe454a405580aa 0x236c14880e7002e)) (q (w 0x119402a827b01aa 0x8c022806908c6 0x18c008802b08da 0x400180050012) (w 0xc9c12a83548003 0x161ba8c7e8007 0x2605080ab0d1d 0x206a008c04d00fd))) (q (q (w 0x157a015c81903f2 0x28b4406404597b2 0x18e1b6846080ab 0x14f2034c67515ed) (w 0x31f2039c5bb0b2e 0x24c41bf40778d0a 0x2162d58c9080ff 0x14fa04dc95908c1)) (q (w 0xe9a069c5bd06fa 0x3661e483cd0832 0xa9410e81b70fd5 0xdb457d40df813e) (w 0x3fe5db866681cf 0x182c2a0410182ca 0x43629584648213 0x2d2a089c18b1241)))) (q (q (q (w 0x5c232411f89e2 0x9ec06a8293033a 0x50e2638bfa8263 0x1ea0a3c32303c1) (w 0x1cc40c407b86da 0x53e21a89c88293 0x18d432f84231421 0xa54481872482b3)) (q (w 0x16ec2c4853c82e3 0x18642a0417b8c32 0x205430c8b48830b 0x6462b288070afa) (w 0x8e20cac9cd15f9 0x14940cbc8070b06 0x84a0cac191032a 0x6764078199809a))) (q (q (w 0x15940ca81a18596 0x1ef20cac0010f7a 0x15ec11c41a18342 0x65600081950b02) (w 0x25920ccc2cb0331 0x68440341a3813e 0x15c40008565035b 0x20dcc1950002)) (q (w 0x6540dc81cd8ade 0x7d40c88818832b 0x6e600081918b06 0x7462328d631609) (w 0x83c15f80cf1015 0x42b2880704e2 0x126c22e41df9032 0x187c30c86530c2e)))))) (q (q (q (q (q (w 0x15d440b88150c6a 0x423481df0ad6 0x14b423241df8372 0x77c0ca41e191b6) (w 0x7b661f880a83bf 0xc5c40388091126 0x6540dc81df05d6 0x15bc11c41958cda)) (q (w 0x20dcc5810af6 0x1ec23241df83c2 0x6560ca880c80f7 0x2a1a0f0c5691561) (w 0x177c4b841f9894a 0x8161fa89f683fb 0x193a0acc15903f9 0x168c3a441fd840a))) (q (q (w 0x1fe03f8184840b 0x2652103c5cb1965 0x13cc60f421788f6 0x34e2ca80d28433) (w 0x30f210ec66f17cd 0x7040f842238ce6 0x1ce30c807283e3 0x3232115c22715c5)) (q (w 0x15fc65242338ae2 0x79e06481e6846b 0x302a0ccc5930331 0x1314096423b83d2) (w 0x9060e78bfe825b 0x4b20a4c6190291 0xdcc232412d8cd6 0x92601c80ee848b)))) (q (q (q (w 0xc84647424f8316 0x94e53d87bc84a3 0x1fa212bc1a50a35 0x74212cc83b0162) (w 0x64440340c38186 0xeec1f8837e8323 0x97e0c8800083a3 0x1594058895908c9)) (q (w 0x2d42ac426d8002 0x110c5b240b5899a 0x6164b2818484fb 0x19a42eb80b51651) (w 0x2d600085650c6a 0x9fe40a8567102d 0x52405a82818002 0x270205ac5e104be))) (q (q (w 0x37409842898bae 0x20520efc1df0263 0x49a14ec8190aea 0x49e27f80db0552) (w 0xa9e05a829d0001 0xa9c12f861900f5 0x63c06680c280f7 0x119423183e70f9e)) (q (w 0x24b40c78d628187 0x30c2b5888d0fa2 0x403d84a51756 0xf9c1538525016a) (w 0x204c0ca846508c6 0x2ac50580768187 0x25c3de818f019a 0x97c3c8838508da))))) (q (q (q (q (w 0x2d41528195054e 0x20ec05687ce80ef 0xa94087856b00ee 0x1de05a80010186) (w 0x30e41e856b1075 0x33612f82c31905 0xb0c2b28bab0339 0x403b80cd04be)) (q (w 0x15ac43c4077816a 0xbb424f410f90ee 0xdec230421b8436 0xaae3b683d1094a) (w 0x2d3440c85810436 0x37409587310e86 0x294059880b04f6 0x97c0fa80010c76))) (q (q (w 0x2d403b82a70a4a 0x204c03d8545032a 0x105c04d42af9012 0x26e0008565111a) (w 0x26c3a182ab1699 0x2cc095821b0e62 0x37429281df014a 0x30c447810f04f6)) (q (w 0x18ec03b82af1756 0x97c0fa81950002 0x1de1538619016a 0xfc066808300f5) (w 0x1dc27f863b019a 0x2d440c403f8546 0x32468788008107 0xe9a04dc0010ad6)))) (q (q (q (w 0x1341e683c90886 0x219404d87cf0902 0x11941b680830ad6 0x1dc12f856508d2) (w 0x405a803f1756 0x1f3c0db82148137 0x37c2b5886504b2 0x26c04f80ad0162)) (q (w 0x401f8bab0186 0x1dc05a825f03ea 0x202c093880e807f 0x2b404185810f7a) (w 0x1864136807b013e 0xa9c12f803f00ee 0x1f3a03dc8090002 0x47a041c865024e))) (q (q (w 0x200c26284810cd6 0x15ac3f582a510ce 0x4c404f80ad0106 0x223c13d8b2d01b6) (w 0x403d8bab0186 0xa9c29280b504be 0xfe0ca803f00ee 0x415385650309)) (q (w 0x27c5c8880a80ef 0xbc153825f007e 0xb240ce402f80ee 0x20642c0802f00ef) (w 0x97c0008565016a 0xbb4115402f807e 0x1ee0e78170807f 0x1bbc372801d03e5))))))))) (q (q (q (q (q (q (q (q (w 0xd5417682f9047a 0x1c9200ec2651236 0x1ac0b240838afa 0x3429a406b89de) (w 0xa5411083568137 0x285c2f640b585f2 0x1e2c26984cf00b2 0x30e20e856280b3)) (q (w 0x1e4a064c0cf12e5 0x33640587d705f6 0x9fa06fc5a31339 0x48a087c1910292) (w 0x7945fe411f8596 0x49e14d88088247 0x7fc36d800b03b5 0x17340f282330de6))) (q (q (w 0xd4c13081468257 0x37c2f8413186ae 0x203a0a4c2671392 0x92c1ab4171823e) (w 0x64662c87a0830b 0x4c639e81870261 0x26e05481d50135 0x2e005800d0a6d)) (q (w 0x1bca054c1af0a35 0x3342020c3230082 0x15ec40741958376 0xbb414741df902a) (w 0x314c37281d50dde 0x11ba0f7c08703de 0x146a0f9c4e908f6 0x164c2af42158376)))) (q (q (q (w 0x19ec5a3421b873e 0x8f6307846e8457 0x2bba0eec1dd19a5 0x161463242598b46) (w 0x16942bc85e884bf 0xa3e3358a5084db 0xa6e32982eb06ad 0x2dca152c92110e1)) (q (w 0x11c41dd83bd0212 0x214c15287ac8213 0xbc22881fd0212 0xbac28a81af02d2) (w 0x12ec32985190362 0x29c12441098c6e 0x7f63f187c910be 0x2dcc23886250749))) (q (q (w 0x7f43d642a787b6 0x6ac0178109054e 0x14640d78169034a 0x114415241098976) (w 0x1eb441a81fd05f6 0x186c23988530fc6 0xbc084860b0c1e 0x6940d881ab035e)) (q (w 0x12ec28c81690a2a 0x4d42e186548213 0xf644fb860f0942 0x241c15241fd8c6e) (w 0x186432982eb026a 0xbc0b4863703fa 0x145422981c708a2 0x42425d8519068a))))) (q (q (q (q (w 0xa9608b890683fb 0x14640db82a78212 0x6dc08b42ab8976 0x1284307829a822f) (w 0xaac4388269022e 0x14640b4863703fa 0x1454228802f0212 0xaac43541178976)) (q (w 0x7f625d851909fe 0x1fec17180c71089 0x42442987c90c6e 0x85c528429b805e) (w 0x45c0fe829b042f 0x1454228802f07b6 0x85c3d641178976 0xf6c2288453022e))) (q (q (w 0x45e01784bb0a2a 0x21ba0fec0b108c9 0x1a44368b2915a2 0x20d430d864f0b46) (w 0x21b42bd837303fa 0x1a4155885f0fc6 0xf6c0db81c108b2 0x146428a863707b2)) (q (w 0x7f608b802f0976 0x17cc237855d0749 0x194c32a860b0bf2 0xf6c22d8907026a) (w 0x12ec31b85150a32 0x217c12487ac826b 0xbc3e48835015a 0x5a40e388ed026a)))) (q (q (q (w 0x7f408b81090a32 0x12ec28a84570c6e 0x42415287c8826b 0x146409a81bd005e) (w 0xa9a0e3c1fd0976 0x7f625d8519037a 0x217c01c857b14d1 0x71c0fe87ad10da)) (q (w 0x18dc0348457026a 0xbc25d85150852 0xbc4084069822e 0x11640dd82a5026b) (w 0xf641ed811700d2 0x42425d85190a2a 0x426310822280d3 0x11ba08bc4e305c5))) (q (q (w 0xdcc56841c7873a 0xbc4cb881083fb 0x139c23d81c6842f 0x11ec2738af4838f) (w 0x9263108c028447 0x10641d2429b883a 0x11f40e18b60854b 0x13a428e42a78cf2)) (q (w 0xaae33c847d0386 0x1304289829b07b9 0xa6e15582a70976 0x8f2034c4e100d1) (w 0xe842ac423d8c16 0x169424f42a78bba 0x2a0437942ab8b5a 0x13a468d42af962e)))))) (q (q (q (q (q (w 0x87440942b38c42 0xc84159421d895a 0xb3e1a182b2856b 0x16e20a4c4370291) (w 0x286a16cc6f90efe 0x18b404242db8862 0x96429f40858c5e 0x96617e82910c0a)) (q (w 0xf7216ec9c51021 0x9c410742df897a 0x1cd411f86ee85c3 0x89c0ff423f872a) (w 0x8fa0e5c1cb03c2 0x328a0f0c001117e 0x8cc156801f013a 0x7840f2823b19ee))) (q (q (w 0x277438185210002 0xb04482409d83ca 0x92c134819083c3 0x89e17e835083ff) (w 0x243a11fc2bd1229 0x204c3eb866b08fa 0x9ec59681690852 0x20241aa85ef18ca)) (q (w 0x84c10882c90496 0x204460980471016 0x160404487a1005e 0xb8e23e851c857b) (w 0x5a440984e90cd6 0x2da41aa825f0852 0x204415e880704ca 0xb6212fc581005e)))) (q (q (q (w 0xecc4b0826106de 0xc8c2198c650bce 0xacc4058813064e 0x160412f8321056e) (w 0xe142e485d71032 0x2044312855f0ab6 0x97e407881b005e 0x3194256834b0a21)) (q (w 0x2d9a15ec5810866 0x2dcc08c83dd089a 0xaf4409847d1196 0x2243d081a702c6) (w 0x1fbc40c84fd0b02 0xadc40583290512 0x17242af83a10642 0xb7a0d3c6250ab6))) (q (q (w 0x1d440a42bd8986 0x9944a3836d100e 0x27841a884611012 0x128c15e87d70606) (w 0x171429f881480eb 0x10a422681d112c2 0x11f40e080750a2e 0xe841c2863b09d2)) (q (w 0x2243d0855f034e 0x18942ad85c91032 0xecc0738814834f 0x39e2198cbb0bce) (w 0x157c1c281a71026 0x156c2e482891032 0xa2440c85810c4a 0x92c56d8806834f))))) (q (q (q (q (w 0x10cc6328b69076e 0x97c0d3880e85b3 0x187c02241a7902e 0x11640b880d034e) (w 0x205440c86a319c1 0x1224403858d0b22 0x20420d3c73d0aca 0x1142b2825f8002)) (q (w 0x1d9c56284de85bf 0x51c1b98cc10a1a 0x191c62382390692 0x204c33e84ad0bc2) (w 0x18ac31a88cb1036 0x13f433386110c2a 0xadc40583290fde 0x189440684690642))) (q (q (w 0x1142b282df102e 0x3dc15042e5901e 0xbac17e81271012 0x185431588a10c8e) (w 0x251c11c42e78c1a 0xb9c32e867d0bc2 0x189440684ff095a 0x18ec40782df102e)) (q (w 0x7444b0874a85cf 0x206403a85170852 0x22741ee866f07fa 0x232c0d58b730c1e) (w 0xe14173881308fa 0x20343f784fd05ca 0x205c31289bf0742 0x201a03ac80f05be)))) (q (q (q (w 0x163430c8543040a 0xecc4b0836d102a 0x19a440988190866 0x1d440d89250492) (w 0x26fc1c2880d09fa 0x1142b288170c4a 0x1d616f87ef101e 0x10cc2f880df0765)) (q (w 0x1864403881904ca 0x37e2b2858d0b12 0xf72102c4e90491 0x19a459488f709e6) (w 0x2dbc58082eb1032 0x18d4102881302fa 0x2022124c9bf0742 0x89c2a182e78c3a))) (q (q (w 0x201c3a482650b46 0x20644b088150b1a 0x145c337842903a2 0x11f40db82bd0a32) (w 0x206c642881309d2 0xe841c285650492 0x25bc40941d1937e 0x5bc5df881b040a)) (q (w 0x16820e8c1d10fae 0x19a41a18c1301be 0x81449286671026 0x26fc1c2880d0c6a) (w 0x69a06fc80f0c4a 0x2a041aa8511154e 0x12b40be84d109ae 0x9264b08814834f))))))) (q (q (q (q (q (q (w 0x10a415088190c3a 0x146428b80b70cde 0xbf40db82bd1012 0x2efc1a987d705d6) (w 0x11345b983dc85d3 0x1f5c3d082bd0a2e 0xba40b4816f02f2 0x206c0d3881308fa)) (q (w 0x5040e884cd01be 0xe141d082e500ea 0x203416f8625137e 0x1d6022880f102e) (w 0x205206fc47d1385 0x201c2d2816f8b1a 0x204c2198b690bce 0x15942eb80df1032))) (q (q (w 0x5f458040df8b92 0x13a427e88130fde 0x25c0f741a7899a 0x9ec15687930042) (w 0x1e440588151012 0x1f5c3f78c130b1a 0x5f41a688070946 0x2da428482550312)) (q (w 0x205c2198c651602 0xfcc1ee40218aca 0x1a403cc51d0a32 0x25e335847d0382) (w 0x16c098814b115d 0x202c12a84690042 0x163440a85a71826 0xb2440485e7102e)))) (q (q (q (w 0x2da44038c6503fe 0x4c2010c5650866 0x2914010834b158a 0xb241b985a71012) (w 0x16340ff880b102a 0x179c12a88071826 0x204c2198c6516d2 0x2243d081a7012e)) (q (w 0x206c2eb85dd1032 0x1594407880d01be 0x11403a85570b92 0x1142b2825f102e) (w 0x201c132826c8043 0x163c2c988151032 0x416e40458b16 0xa72022c04500eb))) (q (q (w 0x2262b285250512 0xb2412582271011 0x65c026819d0422 0x1142b283a90112) (w 0x16440940df902e 0x27c5d382ab167e 0xa4406e80d50fde 0x11b419482fd04f6)) (q (w 0x92c13c880b1012 0x84416182c9070a 0x7d4026819d0abe 0xa240cb82390c3e) (w 0x159416e808901be 0xea440b880d008a 0x237c3f740458042 0xadc405832900b3))))) (q (q (q (q (w 0x2042044c8110642 0xacc409405980b2 0xa8c1aa817d0686 0x5040178811101a) (w 0xadc32d847081ab 0x204402c80d51016 0x994406802f0112 0x86c2c788071032)) (q (w 0xb74312847f073e 0x11440d802f1022 0x8440b880d0b92 0x3561cf89be808b) (w 0x156c06fc5650001 0x11406a88110c3e 0x2ed2010c8170042 0x4c02081691962))) (q (q (w 0x24ac1a883570fae 0x27843c9827b15ba 0xc74405805f05fa 0xb0c12582731012) (w 0x1340ce82110592 0x9fc40c880701a6 0x1514000856b0ae2 0x2034017881b0042)) (q (w 0x362020c0df0752 0x201c026819d01ee 0x4232857106da 0x27c1d484690a8a) (w 0x10601080df0082 0x8402081cd101d 0xe241d940418f7a 0x304c403404595be)))) (q (q (q (w 0x1e4c14a880b039e 0x3661ce8a3480bf 0x107c08c809702c1 0x6ac238820511de) (w 0x25e23e82cf09d6 0x1fbc19080e31031 0x6244448353144e 0x1f5c18f80971026)) (q (w 0x25e175880b101a 0x180c00a88bf18f5 0x12b432388f908c6 0x4ac191835081bf) (w 0x16944a1826516d2 0x145c33784291032 0x191432384a30a32 0xe1404440e38ae2))) (q (q (w 0x181430182ad0aa6 0x79431084e901c6 0x6dc408847d0ae2 0xc6c40d80df1026) (w 0x201c2b88097023a 0xa8414f82eb0592 0x10440688110042 0x37e40588090f7a)) (q (w 0x191c30189b300b1 0x38e25b83031112 0x58c2a9832112b5 0x1fbc02c84fd070a) (w 0x1a04409412b9022 0x4ac0a083430566 0x202c071881b1022 0x185c08c880d0042)))))) (q (q (q (q (q (w 0x206c40886210c6a 0x8440587d701c6 0x49c07b80f1101a 0x204401081e5012e) (w 0x202405b809f1016 0x8340c48184812f 0x38e23e80f51026 0x204c102801115e1)) (q (w 0x22243f780590d02 0x38c04f880b0a8a 0xc7c40680211022 0x201c164812705d6) (w 0x202405b87d7012e 0x15c403b88068023 0x23ba02cc5650ade 0x251c3f7880f08fe))) (q (q (w 0x205425b83031112 0x183c30d861d1036 0x204405b80110fae 0x844048059101a) (w 0x1243d040119016 0xd4c0b48179020a 0x11fc47787ef0652 0xd4c0bc87a08093)) (q (w 0x232c0a3821d0fde 0x16c402288130e7a 0x251c65d83711032 0x336c0fe8cc106e6) (w 0xa641758049101e 0x8402c881b0a42 0x2641564049901a 0x1cf43428147048a)))) (q (q (q (w 0x33041b8838f0e82 0x11d203bc9dd0a42 0xe1403b880f08fe 0x331c38189dd0396) (w 0x124164880703ca 0x187440d88150a42 0x37c305860f0c36 0x2034408880b0022)) (q (w 0x8440480590082 0x1ef4404823f0f7a 0xf2a008c0411022 0x7dc2ca8553070a) (w 0x17c14a8607102a 0x31e422a809f0522 0x98c13287a11032 0xbf41a9835102d2))) (q (q (w 0x15c431482b70642 0x1d42024cc13100e 0xf7202fc61906fa 0xe7406c807788b6) (w 0xf7204bc05f0c32 0x11c422d809989f2 0x25e02f809708ea 0x2de1ce84f908e1)) (q (w 0x2fa41268265007d 0x73c0be835506a6 0x19ac30785be807f 0x13a44e9828f0982) (w 0xd043f7803f1026 0x206c19085450c6a 0x2054609880707be 0x2034024881b012e))))) (q (q (q (q (w 0xadc23f80b70042 0xf7201fc8110c52 0x11fc05b803f16e2 0x26201fc8110c52) (w 0x17dc2cf404989e6 0x2ddc20f889b0a86 0x22841d286150c1e 0x19a44dc409788e2)) (q (w 0x99440d88190c6a 0x2dbc1aa82eb05fa 0x25c23e881302fa 0x20342a287ef0092) (w 0x25e01088070642 0x26603f810b0b3d 0xadc1bf8b8f012d 0x203c11a88150c52))) (q (q (w 0x304c4038021007e 0x3cc09d40979022 0x24404a806f02b6 0x1e8440c805d089e) (w 0x5a4125826304ca 0xc741a983510fae 0x203431d82fd13c2 0x2461eb8321050a)) (q (w 0x2642cf83f71641 0x25c048881b00fe 0xfc4078235102a 0xadc48a8c13100e) (w 0x204401085450c52 0x1fe128880a807f 0x13f40b38b2101fd 0x1fbc40a86210c6a)))) (q (q (q (w 0x20442a2897b0246 0x1f5c263807f03ca 0x203417e82fb1036 0x15c41ec803f1016) (w 0x10242e9407f8042 0x5b44078265076e 0x8c3c58c790466 0x2e4c37c806d004e)) (q (w 0x13f40b3819f01f6 0x24ac19187ef0392 0x1f5c6478add12f6 0x1e4c04f80b10166) (w 0xf641eb827b1022 0x1fc12881e50ae2 0x20340108807059a 0x8e01f880b050a))) (q (q (w 0xdea03fc4c316ad 0x1cbc37c876d155e 0xbb417c8017094a 0x1194231818705fa) (w 0x204c46d8add0f26 0x33f404f80bd00fe 0x151423883a50752 0xf7c1eb827b050a)) (q (w 0xac1038c64802f 0xbe41b684a50496 0x83440a82fd05da 0x9143c9846508c6) (w 0x15bc04f80f701ea 0x195c2e08bf88057 0x13d2048c4c701da 0x25e13d80a50166)))))))) (q (q (q (q (q (w 0xbac17e80911035 0x1f5c01580970f26 0x183c1568b2d03d6 0xe9440984790c2a) (w 0x5c23f847d101e 0x202c13d80210a8a 0xc8401183df07ae 0xd0c27e81410c42)) (q (w 0x1044088011007e 0x33200bc7bd101a 0x5c0cf87d70162 0x4401f880d0686) (w 0x23da00bc7bd0082 0x206c40c802b8cd2 0xca417582fd16ea 0x6cc3f787a10f26))) (q (q (w 0x24640580cd033e 0xacc0db87870521 0x202c13d80911026 0x26606988188123) (w 0x15bc2b5827f101e 0x1743d040b78a8a 0x46c194813d16ea 0x199c40984fd0fde)) (q (w 0x188404886350566 0x131c01588190bbe 0xbf417d881b0fae 0xf5c2a2879305d6) (w 0x2aaa048c80b07b2 0x25ec3f784fd0c42 0x1a2c01581eb0bbe 0xbac17e81871036)))) (q (q (q (w 0x762015c3d70a8a 0x1bcc36d868514de 0x4041d28bcc819b 0x5a43f78cfd09fa) (w 0x18841a883570652 0x50404b40d99022 0x24cc04781eb00de 0xc8c0d9804700ba)) (q (w 0x88413480cd0f42 0x8c0fa83d70496 0x2cb43eb802b1256 0x2b7404880a50166) (w 0x2044010801704f6 0x4401f880b101a 0x206406c87bd0082 0x27c01183d70a8a))) (q (q (w 0x2cc59687d70056 0x9ec56e8091014a 0x4401f880b002e 0x1ef401080411022) (w 0x1bfc135408f901a 0x7ac04b868502f2 0x334191893306a6 0x24ac01181f50442)) (q (w 0x2cc59687d70056 0x9ec56e8091014a 0x20344088021002e 0x104008803f1016) (w 0x36604785e10f7a 0x165c13980470421 0x13f40b3881500da 0xca406687ef010e))))) (q (w 0x23c06c83510646 0x2cc3eb802b1256 0x2b740488b2d014a 0xf6401181f5002e) (w 0x2034408802107ae 0x10401f880b04f6 0xbc0110f7a 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,852055),(1,508942495712141344),(2,3320765254175459262470),(3,220453289377796),(4,224851805773830),(5,486445941138726917),(7,562985691710447648),(8,12885327896),(11,13758890008),(12,8412530502476195242009),(14,153824579553894761659204762691921489592329),(16,12886155366),(20,9003042540049753153628),(23,2072663),(25,454899300049461268),(31,864791744037437493),(32,12885614616),(34,3837386691974577856580),(36,14967038156),(42,1098979476295385116),(43,563001636642578458),(44,99516070830183),(45,468426593351049284),(47,139103590523081),(49,1613916),(50,8892371093253319286929),(51,8892344063958369771673),(52,9445872500154771898583),(53,8301967182756507279505),(57,139104396026025),(58,127558852616296),(59,118211661643980),(60,77379554490088415020302496),(61,633901772789241148365995319316),(62,68726054150194),(63,68010268680581851062206621),(65,486444288650321940),(66,4612240023311276949550),(68,9076770970642034466879),(69,12953264182),(73,16912228445),(75,212944427136669989417443827718),(76,125907840344176),(77,31435797993665150559920133),(78,257522661737780766182289514500),(84,77379554490089513994674321),(90,292763115857379348),(91,13758177383),(97,1108012515953598662),(100,100066162040857),(102,255033179214471383909851611140),(105,132506520756425),(106,130857387614409),(115,574441961329739018513387429958),(116,563000534983155748),(132,1126023616330735775),(133,139104396026052),(134,55531981283348),(135,139103656869993),(136,55617266090229096805867612),(137,508942496047505425),(138,990912328638914717),(139,9445858989355889598647),(143,1085478024068276377),(144,68726725247027),(145,3837386693622234521641),(146,7969754636150751002769),(147,134153036562484),(148,12215058519),(150,76472860125360946706358420),(151,468418346611163143),(153,8892344063958235553945),(154,2072790),(161,5192923328738667846466245766652052),(164,73752924114242076028510225),(167,3837359656632179826705),(169,101167217672292),(170,9003042501010580348988),(172,9445872511701053391038),(175,7010478906672380321934),(179,8191336257910083887246),(182,4058752127206894788649),(183,128108608168036),(184,1085473624411021384),(189,139104396042469),(193,53328260309000),(195,1819489987679658030),(200,828759099802066960),(202,68010268698602296885616785),(203,92366023999588),(204,1040442027794571417),(205,9445602263833815285790),(208,1044941227764023320),(209,1613973),(214,1044941221254201368),(220,860233),(227,9076811512392852299977),(238,17531453724441157293981700),(239,15302459497),(240,7969961822627015614617),(241,37782953708079374922121269),(243,3209967673050394697732),(246,12953395254),(248,8302034753246343667857),(249,9076811512392852250822),(252,307042983687550626156937576492),(254,486445941273698377),(257,468430992873914404),(259,34156250045217882449068076),(266,77379554490089513994657937),(267,139103321989303),(268,14698602694),(269,1108012516356202665),(271,103366442524764),(273,9445746393866841956512),(274,139104395755620),(277,72846082666534654589804701),(279,134152768102492),(281,463901001410486280),(284,7517028452),(285,468430989786751023),(286,1103503968993730758),(288,463926290647785513),(289,70126147029208503723499573),(290,6778593300),(291,869298094323474580),(292,1026882842816749638),(295,328798508603834385),(297,10470227989),(299,77379554490089513994674333),(300,70126147029208501911461908),(301,68726053888055),(303,1753192),(310,4612194985665198686249),(318,68010194893606655735627935),(319,15436906601),(320,15436906583),(321,563009333223759925),(323,869283249036984348),(324,16175136999),(325,16175128805),(333,1139534415212847257),(334,16107995241),(338,126457864585415),(339,127558852731087),(340,725163659088871452),(343,14610384306913283522592),(345,139103322169534),(346,139103322169407),(350,123709890871453),(364,574438334441572684735940444225),(365,4169459613798752854093),(366,127558852616278),(368,1085495066498629801),(369,77379554490086765215613081),(371,16443547700),(440,4612154448320548937801),(490,224306412503116),(508,134155989721293),(523,224306882388046),(525,9445746396616225054880),(531,179776191578188),(546,9445818460806728720560),(547,8389353532),(549,77380144799411770892746909),(568,122060287959238),(571,123709488226505),(580,1819489987478298665),(584,77380144799411770624311449),(607,1139531116677685405),(635,4169419059958408093734),(683,131407277523143),(727,3837386691975785865248),(748,3837386668332527419400),(776,140753462083774),(777,14161526967),(810,1153060608667254972),(812,32989308690457),(827,1139543210634780829),(831,213856219611140),(833,216055242866692),(834,218254266122244),(835,3726571104149598183449),(836,213858904293420),(837,222652312633348),(839,224851335888900),(844,3350793),(889,217707194990636),(891,222105241501740),(892,224854020571180),(894,1153054011261960382),(897,463926292258414633),(898,213861052039244),(900,216060075294796),(905,1787951594202193945),(907,3350845),(923,3252551),(926,222657145061452),(928,217709342736460),(932,4169450606598088564777),(946,1139536614571647133),(952,4612172464368527114300),(960,3837377668281373466665),(962,37782769240639187515318308),(969,32989040254996),(1096,8302025743848535761056),(1097,32989040255001),(1099,1098984424098472089),(1100,972895731106570438),(1102,140753462083795),(1109,495453140528439366),(1110,1139544860908855484),(1111,3505286745255513260062),(1113,9224480044422792798398),(1115,139102986444981),(1116,8302025743849005523104),(1117,1013430876934512799),(1118,508967237945262128),(1119,57181517660167),(1131,77380144799410671112683673),(1133,30240126828564),(1136,3320765255823988736044),(1143,118761685926047),(1147,9445872508949925167261),(1148,8389402692),(1157,77380587521269540660576461),(1160,9445746394416664535193),(1162,14429913271),(1163,14429913142),(1164,77380587377133459179020441),(1166,563012082607030332),(1169,887266306565939270),(1170,1153060609338491102),(1172,2140029502323630850052),(1173,32989040255012),(1174,30226466255621554296102916),(1177,34088551882790),(1178,29140413874201),(1179,1139545962031309010),(1180,6509994013),(1181,454903698095939604),(1184,4169401060404647960601),(1187,6778749001),(1189,77378373754336014710857885),(1194,30240126828569),(1198,328785314934104084),(1199,88512363921416),(1200,508962288599375942),(1202,1613844),(1212,68723033915421),(1214,1220700),(1215,563017031214735452),(1218,68010194889103605864071327),(1219,68010194893611054185111712),(1220,562985690770677785),(1223,8388845588),(1225,4665518777507808689520197888180360),(1227,1139534415212847287),(1229,9445859000901164318879),(1232,77380587521266241387438240),(1235,77379554463065167451390111),(1237,563017031214735420),(1238,4169432575156343152648),(1243,12953518263),(1247,130857387614406),(1249,123709555400902),(1251,1085494519158988998),(1253,508966136420106257),(1256,495453140528439334),(1257,123709555400914),(1262,56631627399206),(1264,8389042205),(1267,9445840982104407130316),(1280,4612194980714644938793),(1281,4612172464368527310884),(1282,563005483657699353),(1283,4169432588350818648072),(1284,77380144799411771899830473),(1285,62128917159968),(1289,218256749305860),(1290,563012082607079492),(1291,1837530776884428881),(1295,53332421115935),(1296,14429962423),(1298,33853465129440271045066768),(1301,14967037982),(1303,6509797401),(1304,74356907868128919269482655),(1306,9335160520959879397580),(1308,1842002486311985160),(1311,468430992873758767),(1314,6510305348),(1317,1139544858291314836),(1318,106115557138556),(1324,1098984424568447157),(1325,139102650900639),(1326,1810452),(1328,3837386691973973729321),(1329,19345063877848428137775132),(1333,454907547728814105),(1334,17249050688),(1335,6913040391),(1336,4169450606599095320655),(1338,1139545960554700990),(1340,10603651097),(1344,68725651284027),(1347,37480832969667857997201452),(1349,4612194982366664204324),(1350,563012082607071292),(1355,1126030763626258622),(1359,1139545961830138078),(1370,16510279743),(1374,12027664488512367419431),(1376,66498484090639526938181777),(1381,132506655056073),(1382,12953575454),(1383,31435871794158843363450912),(1384,486445941273698372),(1385,277331515718272867916317237309),(1390,463906499438460975),(1391,468430992672694351),(1392,120411020517574),(1396,722988418740655753939327975428),(1397,55531511422981),(1404,468429891483254792),(1407,1139545961628442814),(1408,508960090515644448),(1409,122602056810576),(1410,30225949719762040749342724),(1415,6174449689),(1419,563000535318634528),(1421,77380144799411771564171424),(1422,6376087572),(1423,4563836953),(1425,8892344075504718184593),(1426,76473450434700800018350225),(1429,53880163885111),(1433,7969862727490012913812),(1435,77380587633871627650441309),(1436,139103321890973),(1439,8301940144115842973841),(1446,67076786413621),(1447,7121204408760111628424),(1448,62871263855890825760325768),(1449,1153054010657857726),(1452,9445818456958974894240),(1453,292766964819157017),(1455,184665178586120209),(1460,4169459613797343305769),(1461,106113140752436),(1465,1108007568822436055),(1468,72846340934460285912645768),(1471,1648379043718479911),(1479,1499295),(1480,1031424932129874068),(1490,9335137998564367016093),(1491,224853684822022),(1494,436900845800644625),(1498,563000534513369133),(1502,468429893161000996),(1504,8388845593),(1505,13422600212),(1507,139104396042430),(1509,626473226744648405331644784657),(1511,9076870063036634284222),(1512,8389402644),(1515,8892199942722040496288),(1526,138554573168781),(1527,8389435469),(1529,454893802491289620),(1531,463926291520200745),(1540,33539064520742),(1543,1139540462862344349),(1552,8389353540),(1562,68726792101908),(1569,563012082606710825),(1570,2515298598550983041090666382344268),(1572,7933005276386621071508),(1584,21762140573662811898560516),(1586,4169459613798484222000),(1595,1098981675453817001),(1596,7933005263191407755409),(1603,4612194982366663966756),(1607,463904850171043881),(1614,10773132750418941878293),(1615,468429893160902701),(1616,33551012259561783922475052),(1620,436884902143983641),(1621,161082346160172),(1622,8389492827),(1626,279805884750272090970706542631),(1627,1787969187931693065),(1628,2140070035821533798404),(1629,68726255525961),(1631,14905203422929881440260),(1632,68726255476809),(1639,3837283095438514528281),(1643,68726725271643),(1646,563012080190865453),(1659,468430992672546863),(1661,7933005276386621128857),(1662,7933005268139679883412),(1663,139104060506341),(1664,1787958190533656582),(1698,1085491220019667089),(1706,72846304040972138493558980),(1713,310765968152494085),(1714,508966138500735047),(1720,68726724984891),(1722,4612176961917619044372),(1728,3726535066004918345748),(1731,1556663),(1742,106115020071065),(1762,72846230253987597116801177),(1777,12819292224),(1780,217711691669582),(1781,1499200)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s1884193 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18842108425179d 0x86423f83a48047 0x12431083dd16e6 0xf6c01181668057) (w 0x21e19080490056 0x25a011c02302c9 0x21c3c9893303d6 0xfc40580170fde)) (q (w 0x151402088110022 0x201a047c7bd0042 0x1e4c04f8c8f024a 0x5e440987a108fa) (w 0xca41a9816902fa 0x20344088021011e 0x1ef4020803f1016 0x19ac034408f8022))) (q (q (w 0x106a048c47d07ba 0x13140db80910cd6 0x294680409188fa 0x36649981eb08c6) (w 0x36419088b30111 0x105c31080490c6a 0x2b7437c86f30806 0xbec3eb80911026)) (q (w 0x9ec01082fd1036 0xbb417c803f1016 0x1044088017011e 0x22640680110f7a) (w 0x5c01085450055 0x3663de80411022 0x287c288842f11c1 0x37e37c841702fa)))) (q (q (q (w 0x24cc0f5809708c5 0x203c06f86f9082e 0x364201808908fe 0x84405827b15ba) (w 0xbec3eb80911026 0xbe401f82fd1036 0x5c008808f05da 0x20343de80411022)) (q (w 0x203c06f87ef010e 0x364201808908fe 0x1f5c048881315ba 0xbec17682f91036) (w 0x9ec00b808f05fa 0x2044008803f1016 0x203401085450082 0x9c5a740118f7a))) (q (q (w 0x1ef40a783b9100e 0x8a00bc4350022 0x443de81a909f6 0x1ef42a2802b0642) (w 0x105c38b830e8047 0x8a449c8463095a 0x9ec3c9829305ae 0xc6456087a0807f)) (q (w 0x12b422f881b002e 0x10604f80110946 0x131c09f8401181d 0x592043c0110632) (w 0x1e8403684351606 0x1b3402b87088113 0x441a2850d0326 0x1a0c1c7812e811f))))) (q (q (q (q (w 0x2460c985050d9a 0x9d404a80f917ad 0x144421484331032 0x11c4083808f0122) (w 0x1c402e8a2b02c6 0x104043881b0112 0x6a42a2880f074a 0x29404f83d70642)) (q (w 0xfc05887d70166 0x1ef401183df016e 0x441a287ef1022 0x99c04c88148083) (w 0x201c01382330246 0x31e467e80fd0f42 0xfc04f804108fe 0x6a41a28023016e))) (q (q (w 0x1ef440880110fde 0x7c409c80bc8047 0x108403683a5167e 0x13ac0b2816308e2) (w 0x13ec036404188fa 0x204a02ec15f02c6 0x151419080410046 0x443f781a9050a)) (q (w 0xeda011c7bd1022 0x10d440c856d196a 0xd8c409824b04e2 0x33ec40785450082) (w 0x6a41658103004e 0xeda020c0110f7a 0xdcc40a406d8ade 0x204c21a806c810f)))) (q (q (q (w 0x11c41c283a5130e 0x4e409b804102ba 0x2f467d880f0a8a 0x6a41658103004e) (w 0x172020c0110f7a 0x6a44088041067e 0x1e843de80110fde 0x2bfa020c285017a)) (q (w 0x30d440d8621067e 0x31944e587930b92 0x15bc12582711032 0x11f407a8813041a) (w 0xb2c67d880f0082 0x443f781a91022 0x1a22020c7a10f7a 0xdcc0ec86d71656))) (q (q (w 0xa4c00b822906ea 0x10d4036854b0f26 0x11f401388130ade 0x1e840208b3301f6) (w 0x33ec40781e904f6 0x6a440888070596 0x5e3de80110fde 0x5c038826f0321)) (q (w 0x201c0f582cb012e 0x1ef40118c8f1266 0x15c40d640178022 0x42b2856f0047) (w 0x5e00b80418022 0x9c02389ad0f41 0x33ec1b0820c808f 0x323c40382cb009a)))))) (q (q (q (q (q (w 0x144202ec0110f7a 0x1262038c509029a 0x18b42688a1f028a 0x2ed437c8071142e) (w 0x204c40c8071895a 0x19b433986711036 0x4402e832d065e 0x104408801704f6)) (q (w 0xcb413d807080bb 0xaf428c4071865e 0x1c4409822309d2 0x206c4bc87d7036a) (w 0x44190862102b2 0x11fc00b827b0a8a 0x1743de80411022 0x6d405e40899032))) (q (q (w 0x201c1658c4919f6 0x443de8089191e 0x2260208811050a 0x34c015804916a5) (w 0x323c0918321102a 0x22408f88070ae2 0x151400887bd00ba 0x11e202ec0411022)) (q (w 0x184430a85db074a 0x206a044c6210cc2 0x105c1ea867700ae 0xfc0588ba70fae) (w 0x13a4024881307be 0x35c0a881570112 0x19c41908545068a 0x23e05887d680af)))) (q (q (q (w 0x204400b80570021 0x16da02bc05d0082 0x334345877d04b6 0xee41f281d303aa) (w 0x14841b981fd177a 0x165c1068815004e 0x7a416582e104e2 0x24cc40380d101ae)) (q (w 0x1ef42f08057191e 0x203c2b780170022 0x2464047405780ba 0x123c40d84630cda) (w 0x142a58b4d0c5a 0x10dc013804700da 0x15c40c8191041a 0x5c06b80d11266))) (q (q (w 0x15bc64788070596 0x1ef4008805d101e 0x18843368924800b 0x2eb463284cd0b92) (w 0x443de829b1026 0x15240428608808f 0x11c40d85ef1396 0x92c13787a1086e)) (q (w 0x24cc40381e9000a 0x5c13d8011191e 0x203c2b780411022 0x1602b881900ba) (w 0x184428e841d0579 0x11f433984e90a32 0x25e440982870fae 0x9ec00887bd00e2))))) (q (q (q (q (w 0x15c40c80411022 0x5e00b80050642 0x5c40d866d02b1 0x15c00283210c42) (w 0x151400880411022 0x442b28022800b 0xf7424e865c802f 0x10440840238bbe)) (q (w 0x1ef4002808a808f 0x225c26540058022 0xfcc1528ae1047a 0x19cc274851d0a32) (w 0x1ef4008847d0386 0x32ec4be815280af 0xea402b8813095a 0x20243de8011058e))) (q (q (w 0x8bc40440579036 0x1c60b8880680bb 0xde42d88819013a 0xa5c47c864b0222) (w 0x204448a880b05d6 0x187440a84ad0082 0x1ef400882c700b2 0x15c256805d043e)) (q (w 0x10440885451036 0x144048011058e 0xfcc01140598f7a 0x2c6c11185190047) (w 0x70c33984e90a3a 0x203c23f80591026 0x20442a2862100ae 0x143de80110082)))) (q (q (q (w 0xc5c30d812680b3 0xb1c02c80859012 0x443de80051012 0x135c56f8508800b) (w 0x23bc40a87ef0a42 0x11fc02e860f0c3a 0x206c25680411022 0x203c0028809010a)) (q (w 0x16600b80110f7a 0x101440c816d00e1 0x12b4284842d0812 0x5c00280110f7a) (w 0x201c0d48cfa80e3 0x10340b688110fde 0x1c420984d309ae 0x22c00b880f000a))) (q (q (w 0x29d2047c0110f7a 0x24626684d7159a 0x13467d835d0419 0x1ef41908c8f100e) (w 0x48c40a404d8022 0x1240b8805f100e 0x18840268a7502b2 0x206c017866d1022)) (q (w 0x151400b8059011e 0x443de808b101e 0x20642e588bc802f 0x126106824b04e2) (w 0x2064338827506d1 0x1e8419085cb037e 0x201c01d8c8f02da 0x15bc03680270092))))))) (q (q (q (q (q (q (w 0x1400b83890856 0x12600887bd0116 0x2142a28057008d 0x5e00b80110092) (w 0x124428c80230a39 0x104408862109d2 0x151440784810ce6 0x204c0e180050806)) (q (w 0x8e3de8011002e 0x11f42748ae100f1 0x204c0e18673008e 0xe943de8011002e) (w 0x1420180230752 0x1c440d40178a8a 0x270c015881300be 0xe44206881108fe))) (q (q (w 0x203c2018545070a 0xb2c4038703102a 0x4400b82c11016 0x11a011c0050f7a) (w 0x172c40c80d30056 0x1c0c40a80230aaa 0x79400284030a8a 0x202c16588070ae2)) (q (w 0x1ef400880170582 0x16f42ff4023901e 0x1e840158275089e 0x11b4338803b1022) (w 0x10242098819076e 0x155440a85c90b96 0x15c401183890e06 0xb04403880b03ca)))) (q (q (q (w 0x1420180170596 0x1600887bd0a8a 0x5e33984e905c5 0x8e29e83f90b89) (w 0x19042a186191035 0x2a5c408402b8b46 0x184433e802f0c6a 0x10619084cd0b92)) (q (w 0x11e4708325115d 0x177c16c896102dd 0x199c0238403081a 0x13342f086350c42) (w 0xc840c78b01091a 0x9541308b69100e 0x16042f383ed18ca 0xd1400889410866))) (q (q (w 0x104049802f1022 0x63c58084ff0bc2 0x1061a280111282 0x12c43208a7111c1) (w 0x12340c78353001e 0x44654825504c2 0x32dc077400f868a 0xa8463b809f1016)) (q (w 0x1d040c388090c36 0xbac1a280110e7a 0xdb40158248808f 0x104c206805b0bce) (w 0x12ac023402b8866 0x201c007881b0056 0x1234654826504aa 0x16041a98b011282))))) (q (q (q (q (w 0xd14008818f0866 0xe8403b8a34801f 0x104007402b8ac6 0x20442c08000801f) (w 0xb0448a40419442 0x202c6f18040808f 0x248c2a14041801e 0x1f5a024c5c1070a)) (q (w 0x12b4257881b0eca 0x10cc284804d8946 0x24ca02bc00f101a 0x205c5d3854d007e) (w 0x1724207856307aa 0x168c607403f870a 0x186c404803f0bce 0x7c18c88ad0c16))) (q (q (w 0x1294503881b0fae 0x32ec4b084ab095e 0x128c007880d06e6 0x160402b88150a12) (w 0x24ea01fc4330082 0x251c40a4057815a 0xe6c65b800480b3 0x16425587410e6e)) (q (w 0x258402d83b9003e 0x15dc1b98001148a 0xfc0208433102a 0x158c024802a803f) (w 0x3c026880c8057 0x18640154041803e 0x140bb84de8057 0x17243b1802b102e)))) (q (q (q (w 0xfc2198c450e12 0x206c408801f0a4a 0x1261b784608057 0x10428880010056) (w 0x1fba015c5810866 0x1b6268804d94b6 0x206c03680910055 0xfc2c080011022)) (q (w 0x2044310800f101a 0x1442015c5810002 0x4457406d8296 0x11e2024c5810092) (w 0x183430786670aae 0x168c19f854300e3 0x16c2f380e706da 0x10cc1d48413081a))) (q (q (w 0xfc266800f101a 0x16040008811003e 0x1c429f405b8fde 0x168c1b6833f0a86) (w 0x16c0248cd7148a 0xac310806d0fde 0xea42c080011022 0x1334007880d0866)) (q (w 0x3e020801f007e 0x2c7200fc60f08f1 0x1cd439d87090012 0x2744012840d072a) (w 0x1400788ab05b6 0x94c5258808804b 0xae072809f015a 0x2c7428084ab1889)))))) (q (q (q (q (q (w 0xf74201802b08c6 0x17c30c861708b6 0x3c4078025102a 0x9600288110c76) (w 0x311449685071ac5 0x11941ee84ab0806 0x186430b845b08c6 0x3c407852500be)) (q (w 0x18842b580050c76 0xfe31a802f1022 0x2032020c4270729 0x1260c78177009a) (w 0x1362a88abd0a9d 0x205430c802b007d 0x1d0439b804d0a42 0x143c2168a0b001e))) (q (q (w 0x18d401280050092 0xbc2b588110c42 0x15ac012850d094a 0x1402486350c42) (w 0x2022012c02f1022 0x2b4015803f8c36 0x10c29280188057 0x2f2c232800d125a)) (q (w 0x3c30d88b7101a 0x6c25284a30c6a 0x118c20b869901de 0x140248a0b0056) (w 0x172c2b5802f1022 0x19641034043804a 0x173400280b5030e 0x202a026c5cb0e7a)))) (q (q (q (w 0x37ac52d805b94f2 0x10c404804d101a 0x940158463094a 0x204400280491416) (w 0x740774025805e 0x1ec536818f09ee 0x20245f984630946 0x201c2b2802b0032)) (q (w 0xb742c588150b26 0x203c0128817005e 0xb1c042401d801e 0x50c1ee40439012) (w 0x6d42ee866d15c2 0x27c05882eb0fae 0x10c0e78bf31256 0x4423f81e11016))) (q (q (w 0x201c40a801d0f7a 0xe7c06a85930b16 0x2044012881705ba 0x3c40785e1005e) (w 0x6646218806803b 0x1ef40088005102e 0x1262c58074804b 0xbac12380251011)) (q (w 0x205404f801d1036 0x66440385830092 0x1440b87bd0022 0x442012c00f101e) (w 0x280440482c7095a 0x160c0248815004a 0x1440b8199100e 0x3c40787bd0022))))) (q (q (q (q (w 0x3e04f801d1036 0x9600e8a8d1035 0x202c344818f0005 0xb1415d86d7101a) (w 0x190c40381d70c5e 0x2ac54580190452 0xbac14c84ad0002 0x3c04f8809004a)) (q (w 0x206c2d285750a4a 0x9600780ad003a 0xbac256815508c1 0x2b4404861d0542) (w 0x27c0078025102a 0x206a007c01d1036 0x3e007801d17a2 0x25200ec1b1134d))) (q (q (w 0x961bf83fb07e2 0x17145f683f50129 0x960dd80250a86 0x186c026c0b90541) (w 0xbac15a835280bf 0x2044007881300be 0x440c080e5005e 0x13202fc7d7068a)) (q (w 0x17c4068a4d0086 0x10e30d863b050a 0x10c40d8bc10fad 0x1594011829c80bf) (w 0x1ef4163805c80db 0x12dc18f828500be 0x176021881b0fae 0x183c305839f03e5)))) (q (q (q (w 0x187448e881480bf 0x206c3eb84b700ba 0x1b202ec2eb0086 0x1b6000829d0c3a) (w 0x422038c5e10086 0x3c409897f0c56 0x1874072804c80eb 0x204402e8075102a)) (q (w 0x1fbc021881b00e2 0x1f5c25b87d702d6 0x269a026c0431036 0x11ec22981c50ce6) (w 0x31c40787a10fde 0x204c077895d006e 0x2e414c4075801e 0xae403a880a80ef))) (q (q (w 0x1dc1628807009a 0x1743eb80e5014e 0x203a026c0711022 0x187425b8467010e) (w 0x205c093809f00be 0x1ef400282c7048e 0xa140078813009a 0x174021881b0fae)) (q (w 0x42026c0711022 0x10c40d804d1782 0x82401240438fae 0x2e3c026c2d30416) (w 0x2fb41ec813d0236 0x150c2a081270b8a 0x1e8440a81bb0c3a 0x17844078113048a)))))))) (q (q (q (q (q (q (q (w 0x10c142800f1026 0xdb41a2863b01ca 0x1fc1ee405d88ca 0x3182038c1a504fa) (w 0x3141348265001a 0x5d405f835701de 0x1c422d8114801b 0x11ec00687ef09d6)) (q (w 0x204c232805d0752 0x118c2518043001e 0x1dc422f864a80bb 0xa8430e88150b4a) (w 0x1c202ec05d013e 0x13a423d87ef022a 0x128c22f880f001a 0x16943b8864b06e6))) (q (q (w 0x204c307861d102a 0x1c203bc043001e 0x11ec3f7861708b6 0x203c006862109d2) (w 0x18ac1b984a308be 0x16944d587710c96 0x32e2006c00f1026 0xc841a88cdd04aa)) (q (w 0x13414f813702c6 0x203c08983750f42 0x6945c789851016 0x8c1a280e50086) (w 0xfd4007881309d2 0x150c2f0863b0b8a 0xc846c3407186da 0x5d45ad83531016)))) (q (q (q (w 0x119403887ef00f3 0x3440a805d1ae2 0x118c251804300ee 0x168c4b2854280bb) (w 0x1dc006881500ba 0x14c012405d8086 0x1c60268b9104ee 0x171425180630a85)) (q (w 0x11ec229807f0a2e 0x44c3d081bb00e2 0x17404f815309d2 0x1dc00688150046) (w 0x3c40985e1068a 0x3631d80e50086 0x27c23184a31121 0x224202ec47b0542))) (q (q (w 0x182c30781c7057a 0xc5423d845300ba 0x3c4098043037a 0x16941b9877080bb) (w 0x1c6046851a80c7 0x31c3f784eb02ca 0x94251835b06be 0x27c405805308c6)) (q (w 0x49c1508a59058a 0x178403188150c3a 0xc5431d80e5050a 0x1744078043037a) (w 0x34406800f1026 0x128c23d88b880bb 0x1694031864b101e 0x205a03bc00f1026))))) (q (q (q (q (w 0x99c40782330092 0x202c4038149006e 0x18740938a59058a 0x1743d08077102a) (w 0x344068315037a 0x10c142800f1026 0x97411d8a62801b 0x174075823280bb)) (q (w 0x47414281e51812 0xaf4038405d8086 0x1fbc275806b02ca 0x94063835b06be) (w 0x203c02981490f42 0x1d402e88170092 0x2964162880b100e 0x204c2f08345037a))) (q (q (w 0x18ec0728043001e 0x187409382a1013e 0x96142800d05d6 0x203c026824f0f41) (w 0x203407282d30b32 0x1760c58b5e809b 0x5d4035cb8f0fdd 0x1c455a835480e3)) (q (w 0x31dc314880704ca 0x27c012880d009a 0x187401181270542 0xa1400788130bc2) (w 0x34175863b0086 0x10246508354804b 0x1d24169826d00e2 0x2fbc07281f504ca)))) (q (q (q (w 0x129c406830105e2 0x24a2026c5a508c6 0xc06580c10016 0x26145e1400381de) (w 0xd343f785f10852 0x204c001816902ea 0x128c18082f1001e 0x202a001c5a508c6)) (q (w 0x13440380030576 0x117c50a400b901a 0x1362d286070242 0x1fc15e811507b9) (w 0xdcc407847b1462 0x2be203ac1a509d6 0x1c14407802d1aca 0x205c36b805f0cfe))) (q (q (w 0x321c56884a703ae 0x31c3f7807508c2 0x204c40582d303ea 0x3940218285001e) (w 0x2840558bef0b4a 0x156a03ac60f0c16 0x17e305805f0b42 0x1484103804d00f9)) (q (w 0x9b42e4805f102e 0x1d415d880704ca 0x1784005809f0542 0x2fbc175800f1026) (w 0x203418082f1102a 0x1360ba87ee8017 0xa6404f8003122d 0x2054175880d0016)))))) (q (q (q (q (q (w 0x26dc084805a8007 0xbac14281270c1a 0x2e00788130006 0x11ec2148a6b101d) (w 0x13ac33988bb0a36 0x118c251800f1026 0x4243f7405f94f2 0x27c150860d018e)) (q (w 0xae4403880b00be 0xc0de800b058a 0xbac021800f1026 0xe0068025102a) (w 0x204c0018b391035 0x86a001c043001e 0x205c40788070c4a 0x2e2b585810b06))) (q (q (w 0x363de8d9d0021 0x10c006800b0005 0x2044017806c8007 0x202a001c5e10006) (w 0xbc40d82fd1126 0xd040268352801b 0x188c15b80258642 0x206c40682fd001a)) (q (w 0x440018809005e 0x10e20c80c2801b 0x65c0f680cf0341 0x15942b585810aea) (w 0x2052006c00d0002 0x86c02488071886 0x188400580031012 0x321a024c00d1022)))) (q (q (q (w 0xdcc0318245051a 0x204400580031012 0x11f43de400b801a 0xaf43f78519018e) (w 0x18343eb8109037a 0x9ec01182a712f2 0x19cc27481ed0b1a 0x10c15e40239036)) (q (w 0x188423e80170a32 0x5e0de867309d2 0x224c17580c70335 0x1ef440482a305a2) (w 0x1366f5880a8087 0x1f5c0de80170086 0x2c40a802313c2 0x178440d8049101e))) (q (q (w 0x3440880031012 0x3c4098673068a 0x296c02d87bc8017 0x1200bc29b132e) (w 0x1e82011c81714f2 0x22f4137880f086e 0x177c12582d108ee 0x18441b383650b92)) (q (w 0x1e4c1758023067e 0x19cc27485e10546 0x14072800f1026 0x20440018809102e) (w 0x1f5c0de804d001a 0x205c00280ad13c2 0x5c40d83450016 0xc404800d1022))))) (q (q (q (q (w 0x202a005c00f1026 0x5e3c9807900d6 0x6ec1aa82690f41 0xacc096832102d2) (w 0xbf417d881b0fae 0x2b405d801705d6 0x2c406801101ca 0x204427480031012)) (q (w 0xe0078813001a 0x2e314833b056d 0x3605080ab0d15 0x3e2908cf7159d) (w 0x8e29085690b5d 0x772021c03d0bb1 0x13845b9404985ea 0x17e16282e080b7))) (q (q (w 0x60a031c39f1aa9 0x24127406b807a 0x1d60dd851e80db 0x24b203bc89d1131) (w 0x1e62308463002a 0x176c27c8621153d 0xdd4009846480f7 0x19c437e407d83b6)) (q (w 0x28fc537892880ff 0xc0bd8818810b 0xc11c40879036 0x23600188188117) (w 0x2382047c45b126d 0xd4c325823707ca 0x24658b8a8106ae 0x10a43d0827516a1)))) (q (q (q (w 0x2be41d980270076 0x203c403806f06e6 0x15942c883850742 0xa242eb89bf1596) (w 0x1ef400288170472 0x201a01dc0031032 0x16441c283730d0e 0xa242eb89bf0472)) (q (w 0x1fbc063803a80df 0xee19e880b067e 0xc40c858f0511 0x205c06380048127) (w 0x204400085650512 0x1fbc00188190076 0xee19e880b067e 0xaf42ed839d00ed))) (q (q (w 0x1144274847b0a2a 0x1de00188190cde 0x187415081a30a81 0x25e000856504fe) (w 0x187440a827f0109 0x27c05080ab0542 0x204c65484ad08c6 0x1f5c04b881100ee)) (q (w 0xbf418183011012 0x24c40b82eb05e2 0x42b28444812f 0x1dc6a28811057a) (w 0x204c3eb87a10cde 0x92c0c781810316 0x941a883530686 0xc40c8321012e))))))) (q (q (q (q (q (q (w 0x43a012c011101a 0x165467f40978006 0xc40c80998b76 0xf7459b8462813b) (w 0x20440018819011e 0x2fc042408f805e 0x32a40c787ef0136 0x1dc1ee8813097e)) (q (w 0xbac17687d711ee 0x2024019801705f6 0x2054290808f0c36 0x188403d8097013a) (w 0x18d401586691022 0x205c012881b005e 0xc40c83210126 0x2c7a00bc011101a))) (q (q (w 0x1864404881506e6 0xac407808f0c36 0x19a4408862100f6 0xc40c8635005e) (w 0x20640378816804b 0x2dfc45540338006 0x24122406f93ba 0x1c243c1806f071e)) (q (w 0x3304290804507aa 0x852004c37317de 0x1f5c251804588ae 0x93c4c784670f42) (w 0x119c256881309d2 0x1e82037c0031032 0x62c25184e91646 0xd4c230881302d2)))) (q (q (q (w 0x187415082eb11f2 0x1bc04f80ad1012 0xcc00488151032 0xa82037c0030372) (w 0x117c404861d0052 0xa61b6809f015a 0x204c27481bb1645 0x1f5c23184a3095a)) (q (w 0xa4127898f0f42 0xcc00488151032 0x204a004c0030372 0x24037866f11f2) (w 0x206c00188190642 0x6e412f880f004a 0x444068017101e 0x5e144808c8013))) (q (q (w 0x232014c10b0119 0x18e408b403385c2 0x18e23d806280df 0x2c12021c5730085) (w 0x12dc230864b07d2 0x90a042c303015e 0x1242047c36d08be 0x118204bc67b0386)) (q (w 0x129c2238cad15a6 0x139412b409b87a2 0x25c3de40a7897a 0x37404240af89c6) (w 0x1ee2042c98f0146 0x1242051c7bb014e 0x114427f80a30552 0x21406d84e30cde))))) (q (q (q (q (w 0xea406780af101a 0xbc40d808d0a4a 0x29c5e087dc810b 0x23433784510192) (w 0x28e0178085109e 0xdb4053c4a308c1 0x1f0c24081330a2a 0x212c2b8881f0146)) (q (w 0x433784e3010a 0x216049808d08a2 0x28e42c85711041 0x18e427180090cc1) (w 0x214337862300de 0xbc40d406f811a 0x2160498816805f 0x7b41ee800916a5))) (q (q (w 0x15c41518807016e 0x34c27683dc815f 0xec00440af815e 0x1bc057808c8163) (w 0x19bc00080850252 0xdb46e2406f811a 0x128c2368461070a 0x70c04b88d7099a)) (q (w 0x19c40340858cf6 0x1bc046846d070a 0x1452033c0010ae2 0x23422884a30cde) (w 0x25e266806f0902 0x19bc48881e70fe1 0x1e41f4864b0606 0x28c04783a70806)))) (q (q (q (w 0xdb400a81331b8a 0x19c04b846308c2 0x1594234809b010a 0x23422885e10752) (w 0x120401780930a4a 0x205c000857100de 0x5604982810126 0x19e00081b9101d)) (q (w 0x1234323406f802a 0x30434740798c5a 0xb651c8035005a 0x2ba436b80c10cfd) (w 0x4e29082030026 0xd625384b31449 0x1c4a042c4010b8d 0x244288408f82e6))) (q (q (w 0x25e18b88088123 0x2f4204dc6751215 0x5440840a3815a 0x2be0378810802b) (w 0x1e8202dc05b07b9 0x6f40e2825316be 0x19ec5ac87bd02d2 0x163c16e40b7900e)) (q (w 0xafc2cd80328177 0x23400a8047016e 0x644044015901e 0xce26280748033) (w 0x29405983070091 0x1d618a88088093 0x2b4303810d1269 0x2f61638808816f)))))) (q (q (q (q (q (w 0x202205fc2a11011 0xaec40440c1858a 0x31614282d48187 0x2022064c28505a1) (w 0x22dc40440cd853e 0x15602a8808819f 0x2022068c1531011 0x124100405f80be)) (q (w 0xcbc37b40d391b6 0x1a2c35d80e1065a 0x2c6c0464007800e 0x19ec00e40d589d2) (w 0x112a00ec47b08a2 0x181c53040d7834a 0x251a06cc1e5055a 0x2a206dc3730f0a))) (q (q (w 0x35d458740a988ae 0x78c47c40dd815a 0x37e25682fd0506 0x2ae055800d197d) (w 0x13a403d809b07b9 0x19e423d806908a2 0x201a03dc135011a 0xa6c09a40e18596)) (q (w 0x39e1bf802881c7 0x203c1b683730449 0x842075c4a308ce 0x17ec1b580c900a2) (w 0x195428d8b250bf2 0x29e40d884eb01d6 0xa8c44980ad05d6 0x4d43de807b0cf2)))) (q (q (q (w 0x33c03dc08d01c6 0x25c05c80be819f 0x33c262807b007e 0x36c3c0407b81c6) (w 0x33e0028816812f 0x394274803b00fe 0x36e4088813011a 0x33a023c0471015)) (q (w 0x2ec04640e381ca 0x25f2071c0e301d7 0x3c606d80ed895a 0x203c05e8cbb01a1) (w 0x2dac06d80e301e2 0x36e47c802e817b 0x38e40a857d0001 0x33a033c0670179))) (q (q (w 0x19e07280670126 0x42049c213100d 0xac2038c071068a 0x184c30b40098012) (w 0x18a401f86350162 0x90400c40bd826a 0x2054234847b1026 0x640e7895481e3)) (q (w 0xac4af89a081e7 0x33207ac08d0cea 0x264c02780330172 0x19d422882a305a6) (w 0xad4647803f01e2 0x234079881300f6 0x201c40a881708d2 0xe1406c403f8f7a))))) (q (q (q (q (w 0x3cc40982b5007e 0x15f43de8469102e 0x29e201fc807102a 0x11441c1809b09d6) (w 0xfc07880f31026 0x1ef42348807102a 0x2640468acb102e 0x139c1ee403f811a)) (q (w 0x19bc504404f89c2 0x14f458f82e68133 0x10204dc36d0b2a 0x148438189dd117e) (w 0x308404d881517de 0x7941d4836d0ae2 0x11a404680bb102e 0x2040164041900e))) (q (q (w 0x30841ef83d5144a 0x271c40b823306fe 0xed420283850702 0x203c01e8587199e) (w 0x201c001808d0082 0x16a016c4ff06da 0x262020c47b08ee 0x2341c183f709d2)) (q (w 0xdf4310804080b7 0xe9400f404180b6 0x188402083d707f2 0xa2c020837f09d2) (w 0x1b41ea401f811a 0x16e2308c21006a 0x16c40d802b08c9 0x85c03d880a80b7)))) (q (q (q (w 0x23c00587ee80db 0xb401a8de91016 0x16c406806d1036 0xed4202838f08c2) (w 0xf41bf83df199e 0x14e440380cf102e 0x7c2b285970b12 0x13fc1b68003011a)) (q (w 0x1041c08041101e 0x2fdc00c400b815e 0x2a1c0558bd0803f 0x20340c785af14de) (w 0x201c116852100be 0x7c403859b163e 0x9fc522820315a2 0x23405d80cf102e))) (q (q (w 0x20541c0836d0006 0x2c409838307be 0x204c1b680da805b 0x9fa016c02d0016) (w 0xd62b281df05ba 0x1f5c0c78ba51019 0xfdc015806b12ba 0x39c067880f100e)) (q (w 0x21c04e80730b76 0x2c409808d1036 0x204c1b688f9005a 0x94008400b8016) (w 0x1f5c6c080bc805b 0x205433a847b0066 0x1e8422a800b0052 0x234406801100ba))))))))) (q (q (q (q (q (q (w 0x2d41f481f88067 0x7c23180230106 0xcc409818f0032 0x2ec01f88171016) (w 0xbc0158811005a 0x2054001808d100e 0x203440d800b0052 0x202a001c01101ca)) (q (w 0xc43798a211426 0x1e8464f832105ae 0x92c13983571952 0x23407780270422) (w 0x14840c7800f031e 0xe7407a83dc803f 0x2de403483c3004e 0x204c33a847b08a2))) (q (q (w 0x205c01a802b003e 0x205404680bb0b36 0x94234800b0052 0x206c008880d0006) (w 0x132001c81b026a 0x296c3f78345018e 0xec5e3401f9022 0x7a011c08d019e)) (q (w 0x206c0018023005e 0x7e2cd88068007 0x201a011c0a3005d 0x165c403402584e2) (w 0xae2c888068053 0x201a016c0c1100d 0x12c403402f84e6 0xce06188068063)))) (q (q (q (w 0x201a01fc20f100d 0x7d416940418422 0x14e0fa80528097 0x32202dc1f50189) (w 0xb9c2a0405d83ea 0x384015803e80bf 0x3940028021019e 0x860728011004a)) (q (w 0x42034c02900bd 0x22a008c0e500ce 0x25a002c0e5000a 0x33c031880f06e6) (w 0x394005808d0006 0x204400881cf0afa 0x19e002852501c6 0x124499801b000d))) (q (q (w 0x2034118804701a6 0x29406f8a0301d2 0x204c25684630166 0x73c071881100ce) (w 0xc00285250afa 0x234010801101ca 0x19c44a587ee800b 0x323c02e80c70642)) (q (w 0x1ef4046804d0546 0xbf440682eb000a 0x1e00183090fae 0x18a41a2805b0011) (w 0xa4413d880b009a 0x143de80ad000e 0x15c565880e800f 0x1ef40038817011a))))) (q (q (q (q (w 0x1e003808b000a 0x19ec027804500a1 0x12b401288130082 0x964231880d0946) (w 0x27843eb85bd015a 0x1c014800b0a7e 0xc00287bd011a 0x203433d8a088023)) (q (w 0x13c25182590022 0x2b423184ad1026 0x16f400180050f7a 0x1c014800b0a7e) (w 0x11a401a4007811a 0x3742978b1e8023 0x204c03b880e8037 0x14c43eb8bd106e6))) (q (q (w 0x4405b801b13c2 0x143de80ad0006 0x5a003c007102a 0x204a00bc08d0056) (w 0x143de806f0046 0x274a003c0071022 0x175c30a808908f6 0x188433786111336)) (q (w 0xc8406387ef09d6 0x6e00287bd011a 0x19bc010c0d5101d 0x327440a8011177a) (w 0x3436f848900d2 0xc0430387d7034a 0xab407782f10606 0x2c046835506a6)))) (q (q (q (w 0x1fbc0658003000e 0x143de801b018e 0x6e03f8088801b 0x203433d801d067e) (w 0x31c3f784eb001a 0x3600287bd011a 0x3bc40a83730025 0x7940f5856f00d2)) (q (w 0x143de800b011a 0x1842009c00d000e 0x4c40b85d70162 0x4e046866f09d2) (w 0xaf43f781a51309 0x3bc1ce8253018e 0x205c0f2801f0786 0x203c031845108f6))) (q (q (w 0x2c046800d0026 0x2882006c0050f7a 0x3440580138162 0x18a40198008801b) (w 0x1ef4006803d000e 0xe2439e4009800a 0x22ac37b83711982 0x2c5c5408521001e)) (q (w 0x17fc25188170b92 0x20543378d45002e 0x6bc04a80850022 0x1e840178457004e) (w 0x1a4001863b0072 0x143de800d007a 0x1fbc046800b000e 0x2034004880b018e)))))) (q (q (q (q (q (w 0x182004c0050f7a 0xdac04a83ff00ea 0x19ec01681c50a36 0x115c01380070012) (w 0xf401c87a1005e 0x23400287bd001a 0xaf40ca400989d2 0x203427489890fae)) (q (w 0x29840fd880b002a 0x20543d085210aa6 0x159400f8595006e 0x205c1e68385073a) (w 0x18c228847b078a 0x2c0468009101e 0x9c00180050f7a 0xec1b24009801a))) (q (q (w 0x1f5c50280d0801b 0xc00680750172 0x240b480050f7a 0x36003808d0cf6) (w 0x19ec1ac84e90035 0x5600683a9011a 0x25405483ff00c1 0x1e84275845704ea)) (q (w 0x1f5c0b5817f0fde 0x19ec00481690f7a 0xea40168053011a 0x6e0068007000a) (w 0x17e404f8a5d0455 0xb9c2a08543017e 0x10a4053822a803b 0x2052011c37314d6)))) (q (q (q (w 0x2c0468023003a 0x1c01680050f7a 0x13a400d8015001a 0x5a4046867b0042) (w 0x19bc58d400d8012 0x1fbc275808d02d2 0x2400287bd02ea 0x175c03289e6802b)) (q (w 0x62c3d08621102e 0x6043eb866f01ae 0x5d43f784eb011a 0x143de800d101a) (w 0x8ec655401b8012 0x8cc4a3822100fa 0x762b7803d0086 0x6c00e806900b1))) (q (q (w 0x203c6a284a31502 0x202c3d087ef002a 0x2034038818b02ea 0x1ef4005808d001a) (w 0x240018007000a 0x101c03c80908013 0x3b405f400d8a22 0x6402582e700ea)) (q (w 0x28bc3eb8469000e 0xc00488130026 0xaba009c0050f7a 0x3e537800f0d0a) (w 0x3c00ac017102d 0x2bac0c784630142 0xb440a8011101a 0x2c046801300d2))))) (q (q (q (w 0x244098007095a 0x4e00180050f7a 0x63423180a1001d 0xc401287a1101a) (w 0x3ac049803f102e 0x251c575880f003e 0x23440a80190022 0x204c00384ad08d2)) (q (w 0xc00287bd0012 0x34286400f8026 0x49c02a82eb031e 0x28bc009800f05ce) (w 0x1ef40048813095a 0xe0018007000a 0x1594003800b00bd 0x1600188110002))) (w 0x205407185670029 0xc4088001000a 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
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
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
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
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h11 h28 h41 h44 h59 h60 h64 h81 h106 h127 h188
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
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
  have u75 := (R u11 Z512 11)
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
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s1884193 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3974,(R u1 Z3 1),(R u1 Z3 1)⟩,(R (R Z1013 u28 28) u148 148),(R u101 Z1941 101),Z2910⟩,⟨⟨Z373,Z4146,Z373,Z373⟩,(R u57 Z1248 57),Z2267,Z3318⟩,⟨(R Z615 u75 75),Z1515,Z2437,Z3548⟩,⟨Z789,(R (R (R Z1762 u66 66) u97 97) u106 106),(R u60 Z2664 60),Z3818⟩⟩,⟨⟨⟨(R u11 (R u1 Z102 1) 11),Z4019,(R u11 (R u1 Z102 1) 11),(R u11 (R u1 Z102 1) 11)⟩,(R u21 Z1077 21),(R u101 Z1997 101),(R u127 (R u121 Z3037 121) 127)⟩,⟨(R u42 Z463 42),(R (R Z1339 u82 82) u89 89),Z2325,Z3378⟩,⟨Z676,Z1553,(R u57 Z2490 57),Z3611⟩,⟨Z805,Z1808,(R Z2699 u124 124),(R u81 Z3899 81)⟩⟩,⟨⟨⟨Z163,Z4050,Z163,Z163⟩,(R u21 Z1142 21),Z2035,Z3178⟩,⟨(R u11 Z515 11),Z1426,Z2369,Z3441⟩,⟨Z724,(R u127 Z1598 127),(R (R Z2591 u82 82) u113 113),Z3665⟩,⟨Z821,Z1862,Z2796,Z3923⟩⟩,⟨⟨⟨(R (R (R Z298 u66 66) u69 69) u86 86),Z4105,(R (R (R Z298 u66 66) u69 69) u86 86),(R (R (R Z298 u66 66) u69 69) u86 86)⟩,Z1197,(R (R (R (R u42 (R Z2138 u41 41) 42) u44 44) u58 58) u170 170),(R u127 Z3260 127)⟩,⟨(R u11 Z534 11),(R u21 Z1461 21),Z2409,Z3496⟩,⟨(R Z772 u75 75),Z1652,(R Z2645 u83 83),Z3750⟩,⟨Z943,(R u37 Z1906 37),Z2859,Z3949⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R u81 Z3984 81),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1033,(R u37 Z1961 37),(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u185 185)⟩,⟨(R Z377 u136 136),Z1294,(R (R Z2275 u106 106) u124 124),Z3323⟩,⟨Z621,Z1519,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3559⟩,⟨Z793,Z1771,Z2674,Z3824⟩⟩,⟨⟨⟨Z148,Z4027,Z148,Z148⟩,(R u21 Z1081 21),Z2011,(R u121 Z3041 121)⟩,⟨Z473,(R u11 Z1355 11),(R u42 Z2336 42),Z3388⟩,⟨Z684,Z1559,Z2548,Z3633⟩,⟨Z809,Z1818,Z2766,Z3903⟩⟩,⟨⟨⟨Z185,Z4057,Z185,Z185⟩,(R Z1154 u151 151),Z2048,(R (R Z3183 u58 58) u190 190)⟩,⟨(R u11 Z519 11),Z1434,(R Z2377 u106 106),Z3449⟩,⟨(R u11 Z730 11),Z1609,Z2607,Z3689⟩,⟨Z894,Z1868,Z2806,Z3930⟩⟩,⟨⟨⟨(R Z326 u5 5),Z4112,(R Z326 u5 5),(R Z326 u5 5)⟩,Z1202,Z2170,(R u127 Z3292 127)⟩,⟨(R u11 Z567 11),(R Z1470 u157 157),(R u127 Z2414 127),Z3503⟩,⟨Z777,Z1657,Z2651,Z3756⟩,⟨Z954,(R u37 Z1911 37),(R (R Z2881 u64 64) u184 184),Z3954⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R u81 Z3998 81),(R u1 Z42 1),(R u1 Z42 1)⟩,(R (R Z1038 u82 82) u83 83),(R u37 Z1971 37),(R u121 Z2935 121)⟩,⟨Z403,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u37 Z2285 37),Z3328⟩,⟨(R Z643 u5 5),Z1525,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3601⟩,⟨Z797,Z1782,Z2680,Z3866⟩⟩,⟨⟨⟨Z152,Z4035,Z152,Z152⟩,(R u21 Z1085 21),Z2025,(R u57 Z3124 57)⟩,⟨(R u42 Z478 42),(R (R Z1389 u83 83) u89 89),Z2343,Z3417⟩,⟨(R Z692 u142 142),(R Z1575 u63 63),(R (R Z2562 u58 58) u178 178),Z3641⟩,⟨Z813,Z1831,Z2771,Z3910⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4067,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,Z1189,Z2054,Z3206⟩,⟨(R u11 Z524 11),(R Z1444 u124 124),Z2386,Z3472⟩,⟨(R u11 Z736 11),(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R Z2616 u59 59) u179 179),Z3694⟩,⟨Z899,(R u37 Z1875 37),(R (R Z2828 u53 53) u63 63),Z3936⟩⟩,⟨⟨⟨Z353,Z4129,Z353,Z353⟩,Z1226,(R Z2218 u75 75),(R u127 Z3299 127)⟩,⟨Z603,Z1504,(R u127 Z2418 127),Z3519⟩,⟨Z781,Z1724,(R u60 Z2656 60),Z3773⟩,⟨(R Z960 u17 17),(R u101 Z1932 101),(R (R Z2885 u64 64) u184 184),Z3963⟩⟩⟩,⟨⟨⟨⟨(R Z61 u130 130),(R u81 Z4010 81),(R Z61 u130 130),(R Z61 u130 130)⟩,(R u21 Z1044 21),(R u101 Z1985 101),(R u121 Z2977 121)⟩,⟨(R u1 Z414 1),(R (R Z1335 u82 82) u89 89),(R (R Z2299 u41 41) u173 173),Z3359⟩,⟨(R (R (R Z669 u69 69) u73 73) u93 93),Z1542,Z2484,Z3606⟩,⟨Z801,(R Z1789 u33 33),Z2689,Z3872⟩⟩,⟨⟨⟨Z159,Z4042,Z159,Z159⟩,(R u21 Z1132 21),Z2031,(R u127 (R u121 Z3143 121) 127)⟩,⟨(R (R (R Z507 u66 66) u73 73) u106 106),Z1421,Z2353,Z3425⟩,⟨Z704,(R Z1579 u63 63),Z2579,Z3649⟩,⟨Z817,(R (R Z1844 u44 44) u164 164),(R Z2778 u53 53),Z3918⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4072,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1193,Z2060,Z3210⟩,⟨(R u11 Z530 11),(R u21 Z1452 21),Z2395,Z3489⟩,⟨(R Z748 u143 143),Z1633,(R Z2641 u113 113),Z3745⟩,⟨(R Z906 u17 17),(R u101 Z1891 101),Z2838,Z3943⟩⟩,⟨⟨⟨Z364,Z4137,Z364,Z364⟩,(R (R Z1232 u86 86) u87 87),(R Z2222 u75 75),Z3306⟩,⟨Z611,Z1511,(R u127 Z2425 127),Z3525⟩,⟨Z785,(R u42 Z1732 42),Z2660,Z3813⟩,⟨Z992,(R u101 Z1937 101),Z2897,Z3969⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3977,(R u1 Z5 1),(R u1 Z5 1)⟩,(R (R Z1014 u28 28) u148 148),Z1958,(R u57 Z2923 57)⟩,⟨⟨(R Z374 u136 136),Z4150,(R Z374 u136 136),(R Z374 u136 136)⟩,(R Z1256 u17 17),(R (R Z2270 u106 106) u124 124),Z3319⟩,⟨(R Z616 u75 75),Z1516,Z2439,Z3550⟩,⟨Z790,(R (R (R Z1763 u66 66) u97 97) u106 106),(R u60 Z2665 60),Z3820⟩⟩,⟨⟨⟨(R u11 (R u1 Z103 1) 11),Z4022,(R u11 (R u1 Z103 1) 11),(R u11 (R u1 Z103 1) 11)⟩,(R u21 Z1078 21),(R u101 Z1998 101),(R u127 (R u121 Z3038 121) 127)⟩,⟨(R u42 Z466 42),Z1341,Z2329,Z3380⟩,⟨Z677,Z1554,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3612⟩,⟨Z806,(R (R Z1813 u67 67) u97 97),Z2753,Z3900⟩⟩,⟨⟨⟨Z164,Z4053,Z164,Z164⟩,(R u21 Z1143 21),Z2042,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u11 Z516 11),Z1428,Z2370,Z3443⟩,⟨(R u11 Z725 11),(R (R Z1600 u87 87) u93 93),(R (R Z2592 u82 82) u113 113),Z3666⟩,⟨Z822,Z1865,(R (R Z2802 u86 86) u117 117),Z3924⟩⟩,⟨⟨⟨Z308,Z4106,Z308,Z308⟩,Z1199,(R (R (R (R u42 (R Z2140 u41 41) 42) u44 44) u58 58) u170 170),(R u127 Z3261 127)⟩,⟨(R u11 Z538 11),(R u21 Z1462 21),(R u127 Z2411 127),Z3498⟩,⟨(R Z773 u75 75),Z1653,(R (R Z2646 u83 83) u113 113),Z3752⟩,⟨Z944,(R u37 Z1907 37),Z2863,Z3951⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R u81 Z3986 81),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1035,(R u37 Z1962 37),(R u121 Z2930 121)⟩,⟨(R Z379 u136 136),Z1296,Z2276,Z3325⟩,⟨Z622,Z1520,(R (R Z2457 u44 44) u176 176),Z3560⟩,⟨Z794,Z1773,Z2676,Z3825⟩⟩,⟨⟨⟨Z149,Z4030,Z149,Z149⟩,(R u21 Z1082 21),Z2016,Z3105⟩,⟨(R u42 Z474 42),(R u11 Z1358 11),(R u42 Z2340 42),Z3390⟩,⟨Z688,Z1561,Z2551,Z3635⟩,⟨Z810,Z1819,Z2767,Z3906⟩⟩,⟨⟨⟨Z186,Z4058,Z186,Z186⟩,Z1182,Z2051,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u11 Z520 11),Z1437,(R Z2380 u106 106),Z3469⟩,⟨(R u11 Z731 11),Z1614,Z2610,Z3690⟩,⟨Z896,Z1869,Z2812,Z3931⟩⟩,⟨⟨⟨Z335,Z4124,Z335,Z335⟩,Z1205,(R u11 Z2188 11),(R u127 Z3293 127)⟩,⟨(R u11 Z570 11),Z1500,Z2415,Z3505⟩,⟨Z778,Z1658,(R u60 Z2652 60),Z3757⟩,⟨Z956,(R u37 Z1912 37),(R Z2882 u184 184),Z3957⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R u81 Z4000 81),(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R Z1039 u82 82) u83 83),(R u37 Z1972 37),(R u121 Z2937 121)⟩,⟨Z404,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u37 Z2290 37),Z3351⟩,⟨(R Z644 u5 5),Z1526,Z2463,Z3602⟩,⟨Z798,Z1785,Z2683,Z3868⟩⟩,⟨⟨⟨Z155,Z4038,Z155,Z155⟩,(R Z1102 u150 150),Z2028,(R (R Z3129 u53 53) u63 63)⟩,⟨(R u42 Z479 42),(R (R Z1390 u75 75) u89 89),(R u42 Z2346 42),Z3418⟩,⟨(R Z695 u142 142),(R Z1576 u63 63),(R (R Z2563 u58 58) u178 178),Z3642⟩,⟨Z814,(R (R Z1839 u44 44) u164 164),(R Z2774 u53 53),Z3911⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4069,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,Z1190,Z2055,Z3207⟩,⟨(R u11 Z525 11),(R Z1445 u124 124),Z2387,Z3473⟩,⟨(R u11 Z741 11),(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R Z2618 u59 59) u179 179),Z3696⟩,⟨Z901,(R u37 Z1879 37),(R (R Z2830 u53 53) u63 63),Z3938⟩⟩,⟨⟨⟨Z354,Z4131,Z354,Z354⟩,Z1227,(R Z2219 u75 75),(R u127 Z3300 127)⟩,⟨Z605,Z1506,(R u127 Z2420 127),Z3521⟩,⟨Z782,(R u42 Z1726 42),Z2657,Z3774⟩,⟨(R Z962 u17 17),(R u101 Z1933 101),Z2888,Z3964⟩⟩⟩,⟨⟨⟨⟨(R u11 (R u1 Z90 1) 11),(R u81 Z4014 81),(R u11 (R u1 Z90 1) 11),(R u11 (R u1 Z90 1) 11)⟩,(R u21 Z1046 21),(R u101 Z1986 101),(R u121 Z2979 121)⟩,⟨(R u11 (R u1 Z417 1) 11),(R (R Z1336 u82 82) u89 89),(R u101 Z2307 101),Z3372⟩,⟨(R (R (R Z670 u69 69) u73 73) u93 93),Z1545,Z2485,Z3608⟩,⟨Z802,(R Z1791 u33 33),Z2692,Z3895⟩⟩,⟨⟨⟨Z160,Z4043,Z160,Z160⟩,(R u21 Z1133 21),Z2032,Z3158⟩,⟨(R (R (R Z509 u66 66) u73 73) u106 106),Z1422,Z2358,Z3427⟩,⟨Z718,Z1585,(R Z2588 u113 113),Z3651⟩,⟨Z818,Z1845,Z2790,Z3919⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4075,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1194,(R u121 Z2102 121),(R u127 Z3257 127)⟩,⟨(R u11 Z531 11),(R u21 Z1455 21),Z2400,Z3491⟩,⟨Z764,Z1637,(R (R Z2642 u83 83) u113 113),Z3746⟩,⟨(R Z908 u17 17),(R u101 Z1895 101),(R u127 Z2840 127),Z3944⟩⟩,⟨⟨⟨Z369,Z4139,Z369,Z369⟩,(R u57 Z1239 57),Z2254,Z3310⟩,⟨(R Z612 u75 75),Z1512,Z2426,Z3545⟩,⟨Z786,(R Z1735 u33 33),(R u60 Z2661 60),Z3814⟩,⟨Z995,(R u101 Z1938 101),Z2901,Z3971⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3979,(R u1 Z9 1),(R u1 Z9 1)⟩,(R (R Z1015 u28 28) u148 148),(R u37 Z1959 37),(R u57 Z2925 57)⟩,⟨⟨(R Z375 u136 136),Z4152,(R Z375 u136 136),(R Z375 u136 136)⟩,Z1288,(R (R Z2272 u106 106) u124 124),Z3321⟩,⟨Z617,Z1517,Z2444,Z3553⟩,⟨Z791,Z1765,Z2666,Z3821⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4025,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1079 21),(R u101 Z2000 101),(R u121 Z3039 121)⟩,⟨(R u42 Z469 42),Z1352,(R u42 Z2330 42),Z3384⟩,⟨Z678,Z1556,Z2541,Z3613⟩,⟨Z807,(R (R Z1814 u67 67) u97 97),Z2764,Z3901⟩⟩,⟨⟨⟨Z165,Z4055,Z165,Z165⟩,(R u21 Z1144 21),Z2043,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u11 Z517 11),Z1431,Z2371,Z3445⟩,⟨Z727,Z1606,Z2594,Z3668⟩,⟨Z823,Z1866,(R (R Z2803 u86 86) u117 117),Z3925⟩⟩,⟨⟨⟨(R Z321 u5 5),Z4107,(R Z321 u5 5),(R Z321 u5 5)⟩,Z1200,(R (R (R (R u42 (R Z2141 u41 41) 42) u44 44) u58 58) u170 170),(R u127 Z3262 127)⟩,⟨Z565,(R u21 Z1464 21),Z2412,Z3500⟩,⟨(R Z775 u75 75),Z1655,Z2647,Z3754⟩,⟨Z945,(R u37 Z1908 37),Z2875,Z3952⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R u81 Z3988 81),(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R Z1036 u82 82) u83 83),(R u37 Z1969 37),(R u121 Z2931 121)⟩,⟨Z389,Z1305,(R u37 Z2278 37),Z3326⟩,⟨Z634,Z1521,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3598⟩,⟨Z795,Z1774,Z2677,Z3854⟩⟩,⟨⟨⟨Z150,Z4032,Z150,Z150⟩,(R u21 Z1083 21),Z2019,(R u57 Z3111 57)⟩,⟨(R u42 Z475 42),(R (R (R Z1363 u28 28) u59 59) u155 155),(R u42 Z2341 42),Z3412⟩,⟨Z689,Z1565,Z2557,Z3637⟩,⟨Z811,Z1822,Z2768,Z3908⟩⟩,⟨⟨⟨Z187,Z4061,Z187,Z187⟩,Z1187,Z2052,Z3204⟩,⟨(R u11 Z521 11),(R Z1442 u124 124),Z2382,Z3470⟩,⟨Z734,Z1620,Z2613,Z3691⟩,⟨Z897,Z1870,Z2813,Z3932⟩⟩,⟨⟨⟨(R (R (R Z349 u67 67) u69 69) u87 87),Z4125,(R (R (R Z349 u67 67) u69 69) u87 87),(R (R (R Z349 u67 67) u69 69) u87 87)⟩,Z1206,(R (R (R (R Z2191 u41 41) u44 44) u59 59) u171 171),(R u127 Z3294 127)⟩,⟨Z576,Z1501,(R u127 Z2416 127),Z3506⟩,⟨Z779,Z1712,Z2653,Z3765⟩,⟨(R Z957 u17 17),(R u37 Z1913 37),(R (R Z2883 u64 64) u184 184),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R u81 Z4002 81),(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1040 u83 83),(R u37 Z1973 37),(R u121 Z2940 121)⟩,⟨Z405,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u37 Z2291 37),Z3352⟩,⟨Z648,Z1538,Z2482,Z3603⟩,⟨Z799,(R Z1787 u33 33),Z2685,Z3870⟩⟩,⟨⟨⟨Z156,Z4040,Z156,Z156⟩,(R u21 Z1130 21),Z2029,(R u127 (R u121 Z3132 121) 127)⟩,⟨Z480,(R (R (R Z1391 u75 75) u83 83) u89 89),(R u42 Z2347 42),Z3420⟩,⟨Z700,(R Z1577 u63 63),(R (R Z2565 u58 58) u178 178),Z3644⟩,⟨Z815,(R (R Z1842 u44 44) u164 164),(R Z2776 u53 53),Z3914⟩⟩,⟨⟨⟨Z247,Z4070,Z247,Z247⟩,Z1191,Z2056,Z3208⟩,⟨(R u11 Z528 11),(R Z1446 u124 124),Z2389,Z3475⟩,⟨(R u11 Z742 11),(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R Z2619 u59 59) u179 179),Z3742⟩,⟨Z903,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R Z2832 u53 53) u63 63),Z3940⟩⟩,⟨⟨⟨Z359,Z4133,Z359,Z359⟩,Z1228,(R Z2220 u75 75),Z3304⟩,⟨Z606,Z1507,Z2421,Z3522⟩,⟨Z783,(R u42 Z1727 42),(R u60 Z2658 60),Z3810⟩,⟨Z989,(R u101 Z1934 101),Z2889,Z3965⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4017,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1050 21),(R u101 Z1987 101),(R u121 Z2981 121)⟩,⟨(R u11 (R u1 Z420 1) 11),(R Z1337 u89 89),(R u101 Z2310 101),Z3375⟩,⟨Z671,(R (R Z1548 u86 86) u93 93),Z2486,Z3609⟩,⟨Z803,Z1796,(R Z2695 u124 124),Z3896⟩⟩,⟨⟨⟨Z161,Z4046,Z161,Z161⟩,(R u21 Z1140 21),Z2033,Z3166⟩,⟨(R (R (R Z510 u66 66) u73 73) u106 106),Z1423,Z2359,Z3428⟩,⟨Z721,(R u127 Z1586 127),(R (R Z2589 u82 82) u113 113),Z3661⟩,⟨Z819,Z1850,Z2791,(R u81 Z3921 81)⟩⟩,⟨⟨⟨Z288,Z4077,Z288,Z288⟩,Z1195,(R (R (R Z2112 u73 73) u97 97) u106 106),(R u127 Z3258 127)⟩,⟨(R u11 Z532 11),(R u21 Z1456 21),(R Z2406 u63 63),Z3493⟩,⟨Z766,Z1640,(R (R Z2643 u83 83) u113 113),Z3747⟩,⟨Z941,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u127 Z2849 127),Z3945⟩⟩,⟨⟨⟨Z370,Z4141,Z370,Z370⟩,(R u57 Z1242 57),Z2256,(R Z3316 u124 124)⟩,⟨(R Z613 u75 75),Z1513,(R u127 Z2427 127),Z3546⟩,⟨Z787,Z1750,(R u60 Z2662 60),Z3816⟩,⟨Z1001,(R u101 Z1939 101),Z2906,Z3972⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u81 Z3982 81),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z1032,(R u37 Z1960 37),(R u57 Z2927 57)⟩,⟨⟨(R Z376 u136 136),Z4163,(R Z376 u136 136),(R Z376 u136 136)⟩,Z1293,(R (R Z2273 u106 106) u124 124),Z3322⟩,⟨Z618,Z1518,Z2450,Z3557⟩,⟨Z792,Z1770,(R u60 Z2667 60),Z3823⟩⟩,⟨⟨⟨Z141,Z4026,Z141,Z141⟩,(R u21 Z1080 21),Z2009,(R u121 Z3040 121)⟩,⟨(R u42 Z472 42),(R u11 Z1353 11),(R u42 Z2335 42),Z3385⟩,⟨Z683,Z1558,Z2547,Z3632⟩,⟨Z808,(R (R Z1817 u67 67) u97 97),Z2765,Z3902⟩⟩,⟨⟨⟨Z184,Z4056,Z184,Z184⟩,(R u21 Z1145 21),Z2047,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u11 Z518 11),Z1432,Z2375,Z3446⟩,⟨(R u11 Z729 11),Z1608,Z2606,Z3670⟩,⟨Z824,Z1867,(R (R Z2804 u86 86) u117 117),Z3928⟩⟩,⟨⟨⟨(R Z323 u5 5),Z4110,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1201,(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170),(R u127 Z3263 127)⟩,⟨(R u11 Z566 11),(R u21 Z1467 21),Z2413,Z3501⟩,⟨(R Z776 u75 75),Z1656,(R u60 Z2649 60),Z3755⟩,⟨Z946,(R u37 Z1910 37),(R (R Z2880 u64 64) u184 184),Z3953⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R u81 Z3994 81),(R u1 Z40 1),(R u1 Z40 1)⟩,(R (R Z1037 u82 82) u83 83),(R u37 Z1970 37),(R u121 Z2933 121)⟩,⟨Z400,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u37 Z2284 37),Z3327⟩,⟨(R Z640 u5 5),Z1524,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3599⟩,⟨Z796,Z1775,Z2679,Z3865⟩⟩,⟨⟨⟨Z151,Z4034,Z151,Z151⟩,(R u21 Z1084 21),Z2022,(R u57 Z3112 57)⟩,⟨(R u42 Z477 42),(R (R (R Z1388 u75 75) u83 83) u89 89),(R u42 Z2342 42),Z3415⟩,⟨Z690,Z1570,Z2560,Z3639⟩,⟨Z812,Z1825,Z2770,Z3909⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4063,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,Z1188,Z2053,Z3205⟩,⟨(R u11 Z522 11),(R Z1443 u124 124),Z2383,Z3471⟩,⟨(R u11 Z735 11),(R (R Z1627 u28 28) u160 160),(R (R Z2615 u59 59) u179 179),Z3692⟩,⟨Z898,(R u37 Z1873 37),(R (R Z2827 u53 53) u63 63),Z3933⟩⟩,⟨⟨⟨(R (R (R Z352 u67 67) u69 69) u87 87),Z4126,(R (R (R Z352 u67 67) u69 69) u87 87),(R (R (R Z352 u67 67) u69 69) u87 87)⟩,Z1225,Z2217,(R u127 Z3298 127)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1503,Z2417,Z3517⟩,⟨Z780,(R u42 Z1723 42),(R u60 Z2655 60),Z3769⟩,⟨(R Z959 u17 17),(R u37 Z1914 37),(R (R Z2884 u64 64) u184 184),(R u81 Z3962 81)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R u81 Z4004 81),(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1041 u82 82),(R Z1983 u167 167),(R u121 (R (R Z2945 u89 89) u113 113) 121)⟩,⟨(R u11 (R u1 Z408 1) 11),Z1333,(R u37 Z2296 37),Z3357⟩,⟨(R (R (R Z665 u69 69) u73 73) u93 93),Z1539,Z2483,Z3604⟩,⟨Z800,(R Z1788 u33 33),Z2686,Z3871⟩⟩,⟨⟨⟨Z158,Z4041,Z158,Z158⟩,(R u21 Z1131 21),Z2030,(R u121 Z3137 121)⟩,⟨Z497,(R (R (R Z1393 u75 75) u83 83) u89 89),(R u42 Z2348 42),Z3424⟩,⟨Z703,(R Z1578 u63 63),(R (R Z2567 u58 58) u178 178),Z3645⟩,⟨Z816,(R (R Z1843 u44 44) u164 164),(R Z2777 u53 53),Z3916⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4071,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1192,Z2057,Z3209⟩,⟨(R u11 Z529 11),(R u21 Z1449 21),Z2391,Z3488⟩,⟨(R u11 Z743 11),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2626,Z3743⟩,⟨(R Z904 u17 17),(R u101 Z1889 101),(R u127 Z2837 127),(R u81 Z3942 81)⟩⟩,⟨⟨⟨Z360,Z4134,Z360,Z360⟩,(R (R Z1230 u86 86) u87 87),(R Z2221 u75 75),Z3305⟩,⟨Z607,Z1510,(R u127 Z2424 127),Z3524⟩,⟨Z784,(R u42 Z1729 42),Z2659,Z3811⟩,⟨Z990,(R u101 Z1936 101),Z2896,Z3966⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4018,(R u1 Z92 1),(R u1 Z92 1)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z1996 101),(R u127 (R u121 Z3036 121) 127)⟩,⟨Z459,(R (R Z1338 u82 82) u89 89),(R u101 Z2320 101),Z3376⟩,⟨Z672,(R (R Z1550 u86 86) u93 93),Z2487,Z3610⟩,⟨Z804,Z1799,(R Z2698 u124 124),Z3897⟩⟩,⟨⟨⟨Z162,Z4048,Z162,Z162⟩,(R u21 Z1141 21),Z2034,Z3168⟩,⟨(R u11 Z513 11),Z1425,Z2365,Z3430⟩,⟨Z723,(R u127 Z1589 127),(R (R Z2590 u82 82) u113 113),Z3663⟩,⟨Z820,Z1861,Z2793,Z3922⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u69 69) u86 86),Z4104,(R (R (R Z296 u66 66) u69 69) u86 86),(R (R (R Z296 u66 66) u69 69) u86 86)⟩,Z1196,(R u42 Z2135 42),(R u127 Z3259 127)⟩,⟨(R u11 Z533 11),(R u21 Z1458 21),(R Z2408 u63 63),Z3495⟩,⟨(R Z771 u75 75),Z1650,(R (R Z2644 u83 83) u113 113),Z3749⟩,⟨Z942,Z1905,(R (R Z2855 u87 87) u117 117),Z3946⟩⟩,⟨⟨⟨Z371,Z4144,Z371,Z371⟩,(R u57 Z1245 57),Z2258,Z3317⟩,⟨(R Z614 u75 75),Z1514,Z2435,Z3547⟩,⟨Z788,(R (R (R Z1760 u66 66) u97 97) u106 106),Z2663,Z3817⟩,⟨(R (R Z1011 u28 28) u148 148),(R u101 Z1940 101),Z2909,Z3973⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
